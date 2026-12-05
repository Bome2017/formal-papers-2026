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

public import Papers.arxiv_2601_18455.StructuralLemmas

import Mathlib.Tactic.FinCases

/-!
# Minimum Degree Bounds for $3$-Uniform Berge-$K_4$ Saturation

This module formalizes Claim 3.3.1 and Lemma 3.3 from Section 3.1 of `arXiv:2601.18455v1`,
re-exporting Fact 3.1 and Lemma 3.2 from `Papers.«arxiv-2601.18455».StructuralLemmas` and proving
the exclusion of tight $5$-cycles with a degree-$1$ vertex and the minimum degree bound
$\delta(\mathcal{H}) \ge 2$ for Berge-$K_4$-saturated $3$-graphs on $n \ge 7$ vertices with at
most $n$ hyperedges under standard Lean axioms.

## Main declarations

- **Minimum degree bounds (Claim 3.3.1 & Lemma 3.3)**:
  `degree_pos_of_card_edges_le`, `minDegree_ge_one_of_card_edges_le`,
  `not_exists_deg_one_of_six`, `claim_no_tightCycle5_of_degree_one`,
  `degree_ge_two_of_card_edges_le`, `lem2_delta_ge_two_of_card_edges_le`.

## Source correspondence

- `saturation_numbers_for_Berge_K4-260126.tex`, Section 3.1:
  - Claim 3.3.1 (`\label{no C_5^3}`) & Lemma 3.3 (`\label{lem2:delta(H) geq 2}`):
    `minDegree_ge_one_of_card_edges_le`, `not_exists_deg_one_of_six`,
    `claim_no_tightCycle5_of_degree_one`, `lem2_delta_ge_two_of_card_edges_le`.

-/

public section

namespace Papers.arxiv_2601_18455

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### Minimum degree bounds $\delta(\mathcal{H}) \ge 1$ and $\delta(\mathcal{H}) \ge 2$ -/

section MinDegree

variable {V : Type*}

private lemma set3_rot {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {b, c, a} := by ext x; simp [or_comm, or_left_comm]

private lemma set3_swap12 {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {b, a, c} := insert_comm a b {c}

private lemma card_triple_eq {α : Type*} [DecidableEq α] {a b c : α} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : #({a, b, c} : Finset α) = 3 := by
  rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]

private lemma erase_triple_self {α : Type*} [DecidableEq α] {u x y : α} (hx : x ≠ u)
    (hy : y ≠ u) : ({u, x, y} : Finset α).erase u = {x, y} := by
  ext z; simp only [mem_erase, mem_insert, mem_singleton]
  exact ⟨fun ⟨hzu, hz⟩ ↦ hz.elim (absurd · hzu) id,
    fun hz ↦ hz.elim (fun h ↦ ⟨h ▸ hx, Or.inr (Or.inl h)⟩) (fun h ↦ ⟨h ▸ hy, Or.inr (Or.inr h)⟩)⟩

private lemma triple_ne_of_notMem {α : Type*} [DecidableEq α] {x a b c d e f : α}
    (hx : x ∈ ({a, b, c} : Finset α)) (hxd : x ≠ d) (hxe : x ≠ e) (hxf : x ≠ f) :
    ({a, b, c} : Finset α) ≠ {d, e, f} := fun h ↦ by
  have hm := h ▸ hx; simp [hxd, hxe, hxf] at hm

private lemma card_inter_incEdges_le_two [DecidableEq V] {H : UniformHypergraph 3 V}
    (hfree : H.IsBergeFree bergeK4Graph) {a b : V} (hab : IsGoodPair H a b) :
    #(H.incEdges a ∩ H.incEdges b) ≤ 2 := by
  have hEq : H.incEdges a ∩ H.incEdges b = H.edges.filter ({a, b} ⊆ ·) := by
    ext e; simp only [mem_inter, mem_incEdges_iff, mem_filter]
    exact ⟨fun ⟨⟨he, ha⟩, ⟨_, hb⟩⟩ ↦ ⟨he, fun z hz ↦
        (mem_insert.mp hz).elim (fun h ↦ h ▸ ha) (fun h ↦ (mem_singleton.mp h) ▸ hb)⟩,
      fun ⟨he, hsub⟩ ↦ ⟨⟨he, hsub (by simp)⟩, ⟨he, hsub (by simp)⟩⟩⟩
  rw [hEq, ← codegree_def]; exact (fact1_part1_pairNeighbors_card_le_two hfree hab).2

private lemma c5_edges_arc {n : ℕ} {H : UniformHypergraph 3 (Fin n)} {w₁ w₂ w₃ w₄ w₅ : Fin n}
    (hC : HasTightCycle5On H w₁ w₂ w₃ w₄ w₅) :
    ∀ i : Fin 5, (cyclicArcFinset 5 3 i).image ![w₁, w₂, w₃, w₄, w₅] ∈ H.edges := fun i ↦ by
  rcases hasTightCycle5On_iff.mp hC with ⟨_, he₁, he₂, he₃, he₄, he₅⟩
  rcases cyclicArc53_eq with ⟨c0, c1, c2, c3, c4⟩
  fin_cases i
  · simpa [c0, image_insert, image_singleton] using he₁
  · simpa [c1, image_insert, image_singleton] using he₂
  · simpa [c2, image_insert, image_singleton] using he₃
  · simpa [c3, image_insert, image_singleton] using he₄
  · simpa [c4, image_insert, image_singleton] using he₅

private lemma c5_inc_tools {n : ℕ} {H : UniformHypergraph 3 (Fin n)} {fC : Fin 5 → Fin n}
    (hC_arc : ∀ i : Fin 5, (cyclicArcFinset 5 3 i).image fC ∈ H.edges)
    (hEdeg3 : ∀ i : Fin 5,
      #((univ.image (fun j : Fin 5 ↦ (cyclicArcFinset 5 3 j).image fC)).filter (fC i ∈ ·)) = 3) :
    let W := univ.image fC
    let Cedges := univ.image (fun i : Fin 5 ↦ (cyclicArcFinset 5 3 i).image fC)
    (∀ {w : Fin n}, w ∈ W → Cedges.filter (w ∈ ·) ⊆ H.incEdges w) ∧
      (∀ {u : Fin n} {g : Finset (Fin n)}, u ∉ W → u ∈ g → g ∉ Cedges) ∧
      (∀ {z : Fin n} {e : Finset (Fin n)}, z ∈ W → e ∈ H.edges → z ∈ e → e ∉ Cedges →
        4 ≤ H.degree z) ∧
      (∀ w ∈ W, H.degree w = 3 → incNeighbors H w = W.erase w) := by
  intro W Cedges
  have hEsub : Cedges ⊆ H.edges := fun _ he ↦ by
    rcases mem_image.mp he with ⟨i, _, rfl⟩; exact hC_arc i
  have hCmem : ∀ {w : Fin n}, w ∈ W → Cedges.filter (w ∈ ·) ⊆ H.incEdges w := fun _ _ he ↦
    mem_incEdges_iff.mpr ⟨hEsub (mem_filter.mp he).1, (mem_filter.mp he).2⟩
  have hnotC : ∀ {u : Fin n} {g : Finset (Fin n)}, u ∉ W → u ∈ g → g ∉ Cedges := fun huW hug hm ↦ by
    rcases mem_image.mp hm with ⟨_, _, rfl⟩; rcases mem_image.mp hug with ⟨k, _, rfl⟩
    exact huW (mem_image_of_mem fC (mem_univ k))
  have hgt3 : ∀ {z : Fin n} {e : Finset (Fin n)}, z ∈ W → e ∈ H.edges → z ∈ e → e ∉ Cedges →
      4 ≤ H.degree z := fun {z _} hz heH hze heC ↦ by
    rcases mem_image.mp hz with ⟨iz, _, rfl⟩
    have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hCmem hz, fun hEq ↦ heC (mem_filter.mp (hEq ▸ mem_incEdges_iff.mpr ⟨heH, hze⟩)).1⟩)
    rw [hEdeg3 iz, ← degree_def] at hlt; omega
  refine ⟨hCmem, hnotC, hgt3, fun w hw hdw ↦ ?_⟩
  rcases mem_image.mp hw with ⟨i, _, rfl⟩
  have hCE_eq : Cedges.filter (fC i ∈ ·) = H.incEdges (fC i) :=
    eq_of_subset_of_card_le (hCmem hw) (by rw [← degree_def, hdw, hEdeg3 i])
  ext z; rw [mem_incNeighbors_iff, mem_erase]; constructor
  · rintro ⟨hzw, e, heH, hfe, hze⟩
    rcases mem_image.mp (mem_filter.mp (hCE_eq ▸ mem_incEdges_iff.mpr ⟨heH, hfe⟩)).1
      with ⟨_, _, rfl⟩
    rcases mem_image.mp hze with ⟨k, _, rfl⟩; exact ⟨hzw, mem_image_of_mem fC (mem_univ k)⟩
  · rintro ⟨hzw, hzW⟩; rcases mem_image.mp hzW with ⟨k, _, rfl⟩
    have hex_p : ∀ a b : Fin 5, a ≠ b → ∃ p : Fin 5,
        c5ArcMemBool a p = true ∧ c5ArcMemBool b p = true := by decide
    rcases hex_p i k (fun h ↦ hzw (congrArg fC h.symm)) with ⟨p, hap, hbp⟩
    exact ⟨hzw, (cyclicArcFinset 5 3 p).image fC, hC_arc p,
      mem_image_of_mem fC (c5MemArc hap), mem_image_of_mem fC (c5MemArc hbp)⟩

private lemma deg_zero_setup {n : ℕ} (hn : 5 ≤ n) {H : UniformHypergraph 3 (Fin n)}
    (hsat : H.IsBergeSaturated bergeK4Graph) (hEdges : #H.edges ≤ n)
    {v₀ : Fin n} (hd₀ : H.degree v₀ = 0) :
    (∀ {e : Finset (Fin n)}, e ∈ H.edges → v₀ ∉ e) ∧
      (∀ x y : Fin n, x ≠ v₀ → y ≠ v₀ → x ≠ y → IsGoodPair H x y) ∧
      (∀ v ∈ (univ : Finset (Fin n)).erase v₀, 3 ≤ H.degree v) ∧
      ∃ v₁ ∈ (univ : Finset (Fin n)).erase v₀, H.degree v₁ = 3 := by
  have hnot_v₀ : ∀ {e : Finset (Fin n)}, e ∈ H.edges → v₀ ∉ e := fun {e} he hv ↦ by
    have hpos : 0 < H.degree v₀ :=
      degree_def H v₀ ▸ card_pos.mpr ⟨e, mem_incEdges_iff.mpr ⟨he, hv⟩⟩
    omega
  have hgood₀ : ∀ x y : Fin n, x ≠ v₀ → y ≠ v₀ → x ≠ y → IsGoodPair H x y := fun x y hx hy hxy ↦ by
    have hnot : {v₀, x, y} ∉ H.edges := fun he ↦ hnot_v₀ he (by simp)
    rcases exists_isGoodPair_of_notMem_saturated hsat hx.symm hxy hy.symm hnot with hg | hg | hg
    · exact absurd hg.degree_ge_two.1 (by omega)
    · exact hg
    · exact absurd hg.degree_ge_two.1 (by omega)
  let V₀ : Finset (Fin n) := univ.erase v₀
  have hV₀_card : #V₀ = n - 1 := by
    rw [card_erase_of_mem (mem_univ v₀), card_univ, Fintype.card_fin]
  have hdeg3 : ∀ v ∈ V₀, 3 ≤ H.degree v := fun v hv ↦ by
    have hv₀ := (mem_erase.mp hv).1
    rcases exists_mem_ne (by omega : 1 < #V₀) v with ⟨w, hw, hwv⟩
    have h2 := (hgood₀ v w hv₀ (mem_erase.mp hw).1 hwv.symm).degree_ge_two.1
    rw [degree_def] at h2
    rcases card_pos.mp (by omega : 0 < #(H.incEdges v)) with ⟨e, he⟩
    rcases mem_incEdges_iff.mp he with ⟨heH, hve⟩
    rcases edge_split_pair heH hve with ⟨x, y, hxy, hxv, hyv, he_eq⟩
    exact fact1_part1_degree_ge_three (isBergeSaturated_iff.mp hsat).1
      (hgood₀ x y (fun h ↦ hnot_v₀ heH (he_eq ▸ h ▸ by simp))
        (fun h ↦ hnot_v₀ heH (he_eq ▸ h ▸ by simp)) hxy)
      (mem_pairNeighbors_iff.mpr
        ⟨hxy, hxv.symm, hyv.symm, ((set3_rot v x y).symm.trans he_eq) ▸ heH⟩)
  refine ⟨hnot_v₀, hgood₀, hdeg3, ?_⟩
  by_contra hno; push Not at hno
  have hsum_V₀ : 4 * (n - 1) ≤ ∑ v ∈ V₀, H.degree v :=
    (by rw [sum_const, smul_eq_mul, hV₀_card, mul_comm] : 4 * (n - 1) = ∑ _ ∈ V₀, 4).trans_le
      (sum_le_sum fun v hv ↦ by have := hdeg3 v hv; have := hno v hv; omega)
  have hle_univ : ∑ v ∈ V₀, H.degree v ≤ ∑ v : Fin n, H.degree v :=
    sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have hsum := sum_degree_eq_mul_card_edges H; omega

/-- In a Berge-$K_4$-saturated $3$-graph `H` on `Fin n` with `7 ≤ n` and `#H.edges ≤ n`, every
vertex has positive degree. -/
theorem degree_pos_of_card_edges_le {n : ℕ} (hn : 7 ≤ n) {H : UniformHypergraph 3 (Fin n)}
    (hsat : H.IsBergeSaturated bergeK4Graph) (hEdges : #H.edges ≤ n) (v₀ : Fin n) :
    1 ≤ H.degree v₀ := by
  by_contra hlt; have hd₀ : H.degree v₀ = 0 := by omega
  have hfree := (isBergeSaturated_iff.mp hsat).1
  let V₀ : Finset (Fin n) := univ.erase v₀
  have hV₀_card : #V₀ = n - 1 := by
    rw [card_erase_of_mem (mem_univ v₀), card_univ, Fintype.card_fin]
  rcases deg_zero_setup (by omega) hsat hEdges hd₀ with
    ⟨hnot_v₀, hgood₀, hdeg_ge3, ⟨v₁, hv₁_V₀, hv₁_deg3⟩⟩
  have hv₁₀ := (mem_erase.mp hv₁_V₀).1
  have hlink₁ : ∀ x y, s(x, y) ∈ linkPairs H v₁ → IsGoodPair H x y := fun x y hxy ↦ by
    rcases mem_linkPairs_iff.mp hxy with ⟨hne, _, _, heH⟩
    exact hgood₀ x y (fun h ↦ hnot_v₀ heH (h ▸ by simp)) (fun h ↦ hnot_v₀ heH (h ▸ by simp)) hne
  have hnei₁ : ∀ w ∈ incNeighbors H v₁, IsGoodPair H v₁ w := fun w hw ↦ by
    rcases mem_incNeighbors_iff.mp hw with ⟨hw₁, e, heH, _, hwe⟩
    exact hgood₀ v₁ w hv₁₀ (fun h ↦ hnot_v₀ heH (h ▸ hwe)) hw₁.symm
  rcases lem1_tight_C5_aux hfree hv₁_deg3 hlink₁ hnei₁ with ⟨v₂, v₃, v₄, v₅, _, hC⟩
  have hinj := (hasTightCycle5On_iff.mp hC).1; let fC : Fin 5 → Fin n := ![v₁, v₂, v₃, v₄, v₅]
  have hC_arc := c5_edges_arc hC
  rcases c5_map_props hinj hC_arc with ⟨hW5, hE5, hEsub, hEdeg3, _⟩
  let Cverts : Finset (Fin n) := univ.image fC
  let Cedges : Finset (Finset (Fin n)) :=
    univ.image (fun i : Fin 5 ↦ (cyclicArcFinset 5 3 i).image fC)
  have hv₀_not_C : v₀ ∉ Cverts := fun hv ↦ by
    rcases mem_image.mp hv with ⟨i, _, rfl⟩
    exact hnot_v₀ (hC_arc i) (mem_image_of_mem fC (mem_cyclicArcFinset_self (by decide) i))
  have hC_sub_V₀ : Cverts ⊆ V₀ := fun _ hx ↦ mem_erase.mpr ⟨fun h ↦ hv₀_not_C (h ▸ hx), mem_univ _⟩
  let R : Finset (Fin n) := V₀ \ Cverts
  have hR_card : #R = n - 6 := by rw [card_sdiff_of_subset hC_sub_V₀, hV₀_card, hW5]; omega
  have notMem_Cedges_R : ∀ {u : Fin n}, u ∈ R → ∀ e ∈ Cedges, u ∉ e := fun hu e he hue ↦ by
    rcases mem_image.mp he with ⟨_, _, rfl⟩; rcases mem_image.mp hue with ⟨j, _, rfl⟩
    exact (mem_sdiff.mp hu).2 (mem_image_of_mem fC (mem_univ j))
  have hdisj_R : ∀ u ∈ R, Disjoint Cedges (H.incEdges u) := fun u hu ↦
    disjoint_left.mpr fun e heC heu ↦ notMem_Cedges_R hu e heC (mem_incEdges_iff.mp heu).2
  by_cases hn7 : n = 7
  · subst hn7; rcases card_pos.mp (by omega : 0 < #R) with ⟨v₆, hv₆⟩
    have hd6 := hdeg_ge3 v₆ (mem_sdiff.mp hv₆).1
    have hle := card_le_card (union_subset hEsub fun _ he ↦
      (mem_incEdges_iff.mp he).1 : Cedges ∪ H.incEdges v₆ ⊆ H.edges)
    rw [card_union_of_disjoint (hdisj_R v₆ hv₆), hE5, ← degree_def] at hle; omega
  · by_cases hn8 : n = 8
    · subst hn8; rcases card_eq_two.mp (by omega : #R = 2) with ⟨v₆, v₇, h67, hR_eq⟩
      have hv₆ : v₆ ∈ R := by rw [hR_eq]; simp
      have hv₇ : v₇ ∈ R := by rw [hR_eq]; simp
      have hd6 := hdeg_ge3 v₆ (mem_sdiff.mp hv₆).1; have hd7 := hdeg_ge3 v₇ (mem_sdiff.mp hv₇).1
      have hcod := card_inter_incEdges_le_two hfree (hgood₀ v₆ v₇
        (mem_erase.mp (mem_sdiff.mp hv₆).1).1 (mem_erase.mp (mem_sdiff.mp hv₇).1).1 h67)
      have hu := card_union_add_card_inter (H.incEdges v₆) (H.incEdges v₇)
      rw [← degree_def, ← degree_def] at hu
      have hle := card_le_card (union_subset hEsub (union_subset
        (fun _ he ↦ (mem_incEdges_iff.mp he).1) (fun _ he ↦ (mem_incEdges_iff.mp he).1)) :
        Cedges ∪ (H.incEdges v₆ ∪ H.incEdges v₇) ⊆ H.edges)
      rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨hdisj_R v₆ hv₆, hdisj_R v₇ hv₇⟩),
        hE5] at hle; omega
    · by_cases hn9 : n = 9
      · subst hn9
        rcases card_eq_three.mp (by omega : #R = 3) with ⟨v₆, v₇, v₈, h67, h68, h78, hR_eq⟩
        have hv₆ : v₆ ∈ R := by rw [hR_eq]; simp
        have hv₇ : v₇ ∈ R := by rw [hR_eq]; simp
        have hv₈ : v₈ ∈ R := by rw [hR_eq]; simp
        have h6₀ := (mem_erase.mp (mem_sdiff.mp hv₆).1).1
        have h7₀ := (mem_erase.mp (mem_sdiff.mp hv₇).1).1
        have hd6 := hdeg_ge3 v₆ (mem_sdiff.mp hv₆).1
        have hd7 := hdeg_ge3 v₇ (mem_sdiff.mp hv₇).1; have hd8 := hdeg_ge3 v₈ (mem_sdiff.mp hv₈).1
        let U := H.incEdges v₆ ∪ H.incEdges v₇ ∪ H.incEdges v₈
        have hU_le4 : #U ≤ 4 := by
          have hU_sub : U ⊆ H.edges := union_subset (union_subset
            (fun _ he ↦ (mem_incEdges_iff.mp he).1) (fun _ he ↦ (mem_incEdges_iff.mp he).1))
            (fun _ he ↦ (mem_incEdges_iff.mp he).1)
          have hle := card_le_card (union_subset hEsub hU_sub : Cedges ∪ U ⊆ H.edges)
          dsimp only [U] at hle ⊢
          rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨disjoint_union_right.mpr
            ⟨hdisj_R v₆ hv₆, hdisj_R v₇ hv₇⟩, hdisj_R v₈ hv₈⟩), hE5] at hle; omega
        have hi67 : #(H.incEdges v₆ ∩ H.incEdges v₇) = 2 := by
          have hcod := card_inter_incEdges_le_two hfree (hgood₀ v₆ v₇ h6₀ h7₀ h67)
          have hsub : #(H.incEdges v₆ ∪ H.incEdges v₇) ≤ 4 :=
            (card_le_card subset_union_left).trans hU_le4
          have hu := card_union_add_card_inter (H.incEdges v₆) (H.incEdges v₇)
          rw [← degree_def, ← degree_def] at hu; omega
        have he678 : {v₆, v₇, v₈} ∈ H.edges := by_contra fun hnot ↦ by
          have hle := card_le_card (union_subset
            ((inter_subset_left.trans subset_union_left).trans subset_union_left)
            subset_union_right : (H.incEdges v₆ ∩ H.incEdges v₇) ∪ H.incEdges v₈ ⊆ U)
          rw [card_union_of_disjoint (disjoint_left.mpr fun e he1 he2 ↦ by
            rcases mem_inter.mp he1 with ⟨he6, he7⟩; rcases mem_incEdges_iff.mp he6 with ⟨heH, hv6⟩
            exact hnot (edge_eq_triple_of_mem heH h67 h68 h78 hv6
              (mem_incEdges_iff.mp he7).2 (mem_incEdges_iff.mp he2).2 ▸ heH)),
            hi67, ← degree_def] at hle; omega
        rcases isGoodPair_iff.mp (hgood₀ v₆ v₇ h6₀ h7₀ h67) with ⟨b67, hb0, hb1⟩
        have hcore8 := (fact1_part1_mem_berges_and_core hfree b67
          (hb0 ▸ hb1 ▸ mem_pairNeighbors_iff.mpr ⟨h67, h68.symm, h78.symm, he678⟩)).2
        have hSU : univ.image (fun q : bergeK4MinusEdge.edgeSet ↦ (b67.toEdge q).1) ⊆ U :=
          fun _ he ↦ by
            rcases mem_image.mp he with ⟨q, _, rfl⟩
            rcases k4Minus_edge_cases q with rfl | rfl | rfl | rfl | rfl
            · exact mem_union_left _ (mem_union_left _ (hb0 ▸ bIncL b67 0 2))
            · exact mem_union_left _ (mem_union_left _ (hb0 ▸ bIncL b67 0 3))
            · exact mem_union_left _ (mem_union_right _ (hb1 ▸ bIncL b67 1 2))
            · exact mem_union_left _ (mem_union_right _ (hb1 ▸ bIncL b67 1 3))
            · exact hcore8.elim (fun h ↦ mem_union_right _ (h ▸ bIncL b67 2 3))
                (fun h ↦ mem_union_right _ (h ▸ bIncR b67 2 3))
        have hS5 : #(univ.image (fun q : bergeK4MinusEdge.edgeSet ↦ (b67.toEdge q).1)) = 5 := by
          rw [card_image_of_injective _ (fun _ _ hEq ↦ b67.toEdge.injective (Subtype.ext hEq)),
            card_univ, bergeK4MinusEdge_card_edgeSet]
        have h5le4 := hS5 ▸ card_le_card hSU; omega
      · have hn10 : 10 ≤ n := by omega
        let C' : Finset (Fin n) := Cverts.erase v₁
        have hv₁_Cverts : v₁ ∈ Cverts := mem_image.mpr ⟨0, mem_univ _, rfl⟩
        have hC'_card : #C' = 4 := by rw [card_erase_of_mem hv₁_Cverts, hW5]
        have hC'_sub : C' ⊆ V₀ := (erase_subset _ _).trans hC_sub_V₀
        have hv₁_inc_sub : H.incEdges v₁ ⊆ Cedges := by
          have h0 : #(Cedges.filter (v₁ ∈ ·)) = 3 := hEdeg3 0
          have hEq : Cedges.filter (v₁ ∈ ·) = H.incEdges v₁ := eq_of_subset_of_card_le
            (fun _ he ↦ mem_incEdges_iff.mpr ⟨hEsub (mem_filter.mp he).1, (mem_filter.mp he).2⟩)
            (by rw [← degree_def, hv₁_deg3, h0])
          rw [← hEq]; exact filter_subset _ _
        let F : Finset (Finset (Fin n)) := H.edges \ Cedges
        let P : Finset (Fin n × Fin n) := (R ×ˢ C').filter (fun p ↦ ∃ e ∈ F, p.1 ∈ e ∧ p.2 ∈ e)
        have hP_ge : 2 * #R ≤ #P := by
          have hfor : ∀ u ∈ R, 2 ≤ #(C'.filter (fun c ↦ ∃ e ∈ F, u ∈ e ∧ c ∈ e)) := fun u hu ↦ by
            have hu₀ := (mem_erase.mp (mem_sdiff.mp hu).1).1
            have hu₁ : u ≠ v₁ := fun h ↦ (mem_sdiff.mp hu).2 (h ▸ hv₁_Cverts)
            rcases isGoodPair_iff.mp (hgood₀ v₁ u hv₁₀ hu₀ hu₁.symm) with ⟨b, hb0, hb1⟩
            have hN_sub : incNeighbors H v₁ ⊆ C' := fun _ hz ↦ by
              rcases mem_incNeighbors_iff.mp hz with ⟨hz₁, e, heH, hv₁e, hze⟩
              rcases mem_image.mp (hv₁_inc_sub (mem_incEdges_iff.mpr ⟨heH, hv₁e⟩)) with ⟨_, _, rfl⟩
              rcases mem_image.mp hze with ⟨j, _, rfl⟩
              exact mem_erase.mpr ⟨hz₁, mem_image_of_mem fC (mem_univ j)⟩
            have hF : ∀ {q}, q = k4ME 1 2 ∨ q = k4ME 1 3 → (b.toEdge q).1 ∈ F := fun hq ↦
              mem_sdiff.mpr ⟨(b.toEdge _).2, fun hC ↦ notMem_Cedges_R hu _ hC
                (hq.elim (fun h ↦ h ▸ hb1 ▸ bMemL b 1 2) (fun h ↦ h ▸ hb1 ▸ bMemL b 1 3))⟩
            exact (card_pair (bVNe b 2 3)).symm.le.trans (card_le_card fun _ hc ↦
              (mem_insert.mp hc).elim
                (fun h ↦ mem_filter.mpr ⟨h ▸ hN_sub (hb0 ▸ bNei b 0 2),
                  _, hF (Or.inl rfl), hb1 ▸ bMemL b 1 2, h ▸ bMemR b 1 2⟩)
                (fun h ↦ mem_filter.mpr ⟨(mem_singleton.mp h) ▸ hN_sub (hb0 ▸ bNei b 0 3),
                  _, hF (Or.inr rfl), hb1 ▸ bMemL b 1 3, (mem_singleton.mp h) ▸ bMemR b 1 3⟩))
          rw [show #P = ∑ u ∈ R, #(C'.filter (fun c ↦ ∃ e ∈ F, u ∈ e ∧ c ∈ e)) by
            simp only [P, Finset.card_filter, Finset.sum_product]]
          exact (by rw [sum_const, smul_eq_mul, mul_comm] : 2 * #R = ∑ _ ∈ R, 2).trans_le
            (sum_le_sum hfor)
        have hP_le : #P ≤ 2 * ∑ c ∈ C', #(F.filter (c ∈ ·)) := by
          have hsub_u : P ⊆ F.biUnion fun e ↦ (e ∩ R) ×ˢ (e ∩ C') := fun ⟨u, c⟩ hp ↦ by
            simp only [P, mem_filter, mem_product] at hp
            rcases hp with ⟨⟨hu, hc⟩, e, heF, hue, hce⟩
            exact mem_biUnion.mpr ⟨e, heF,
              mem_product.mpr ⟨mem_inter.mpr ⟨hue, hu⟩, mem_inter.mpr ⟨hce, hc⟩⟩⟩
          have hdisj_RC : Disjoint R C' := disjoint_left.mpr fun _ hxR hxC' ↦
            (mem_sdiff.mp hxR).2 (erase_subset _ _ hxC')
          have hbound_e : ∀ e ∈ F, #((e ∩ R) ×ˢ (e ∩ C')) ≤ 2 * #(e ∩ C') := fun e heF ↦ by
            rw [card_product]
            have hsum3 : #(e ∩ R) + #(e ∩ C') ≤ 3 := by
              rw [← card_union_of_disjoint
                (Disjoint.mono inter_subset_right inter_subset_right hdisj_RC)]
              exact (card_le_card (union_subset inter_subset_left inter_subset_left)).trans_eq
                (H.edge_card e (mem_sdiff.mp heF).1)
            rcases Nat.eq_zero_or_pos #(e ∩ C') with h0 | _
            · simp [h0]
            · exact Nat.mul_le_mul_right _ (by omega)
          have hsum_F : ∑ e ∈ F, #(e ∩ C') = ∑ c ∈ C', #(F.filter (c ∈ ·)) := by
            simp_rw [inter_comm _ C', ← filter_mem_eq_inter, Finset.card_filter]; exact sum_comm
          exact (card_le_card hsub_u).trans (card_biUnion_le.trans ((sum_le_sum hbound_e).trans
            (by rw [← mul_sum, hsum_F])))
        have hC'_deg_sum : 3 * #C' + (n - 6) ≤ ∑ c ∈ C', H.degree c := by
          have hsplit : ∀ c ∈ C', H.degree c = 3 + #(F.filter (c ∈ ·)) := fun c hc ↦ by
            rcases mem_image.mp (erase_subset _ _ hc) with ⟨i, _, hi⟩
            have hpart : H.incEdges c = Cedges.filter (c ∈ ·) ∪ F.filter (c ∈ ·) := by
              ext e; simp only [mem_incEdges_iff, mem_union, mem_filter, F, mem_sdiff]
              exact ⟨fun ⟨heH, hce⟩ ↦ if heC : e ∈ Cedges then Or.inl ⟨heC, hce⟩
                  else Or.inr ⟨⟨heH, heC⟩, hce⟩,
                fun h ↦ h.elim (fun ⟨heC, hce⟩ ↦ ⟨hEsub heC, hce⟩)
                  (fun ⟨⟨heH, _⟩, hce⟩ ↦ ⟨heH, hce⟩)⟩
            rw [degree_def, hpart, card_union_of_disjoint
              (Disjoint.mono (filter_subset _ Cedges) (filter_subset _ F) sdiff_disjoint.symm),
              ← hi, hEdeg3 i]
          have hsum : ∑ c ∈ C', H.degree c = 3 * #C' + ∑ c ∈ C', #(F.filter (c ∈ ·)) := by
            rw [sum_congr rfl hsplit, sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
          omega
        have hV₀_C' : 3 * #(V₀ \ C') ≤ ∑ v ∈ V₀ \ C', H.degree v :=
          (by rw [sum_const, smul_eq_mul, mul_comm] : 3 * #(V₀ \ C') = _).trans_le
            (sum_le_sum fun v hv ↦ hdeg_ge3 v (sdiff_subset hv))
        have hV₀_split := (sum_sdiff hC'_sub (f := H.degree)).symm
        have hV₀C'_card : #(V₀ \ C') = n - 5 := by
          rw [card_sdiff_of_subset hC'_sub, hV₀_card, hC'_card]; omega
        have hle_univ : ∑ v ∈ V₀, H.degree v ≤ ∑ v : Fin n, H.degree v :=
          sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        have hsum := sum_degree_eq_mul_card_edges H; omega

/-- In a Berge-$K_4$-saturated $3$-graph `H` on `Fin n` with `7 ≤ n` and `#H.edges ≤ n`,
`1 ≤ H.minDegree`. -/
theorem minDegree_ge_one_of_card_edges_le {n : ℕ} [NeZero n] (hn : 7 ≤ n)
    {H : UniformHypergraph 3 (Fin n)} (hsat : H.IsBergeSaturated bergeK4Graph)
    (hEdges : #H.edges ≤ n) : 1 ≤ H.minDegree :=
  le_minDegree_of_forall_le_degree (degree_pos_of_card_edges_le hn hsat hEdges)

private lemma deg_one_setup {n : ℕ} (hn : 6 ≤ n) {H : UniformHypergraph 3 (Fin n)}
    (hsat : H.IsBergeSaturated bergeK4Graph) (hEdges : #H.edges ≤ n)
    {u₁ : Fin n} (hd₁ : H.degree u₁ = 1) :
    ∃ u₂ u₃ : Fin n, u₂ ≠ u₁ ∧ u₃ ≠ u₁ ∧ u₂ ≠ u₃ ∧
      H.incEdges u₁ = {{u₁, u₂, u₃}} ∧ {u₁, u₂, u₃} ∈ H.edges ∧
      (∀ v : Fin n, v ≠ u₁ → IsBadPair H u₁ v) ∧
      (∀ x y : Fin n, x ≠ u₁ → y ≠ u₁ → x ≠ y →
        ({x, y} : Finset (Fin n)) ≠ {u₂, u₃} → IsGoodPair H x y) ∧
      (∀ v : Fin n, v ≠ u₁ → 3 ≤ H.degree v) ∧
      #((univ : Finset (Fin n)).filter (fun v ↦ 4 ≤ H.degree v)) ≤ 2 ∧
      (∀ x y : Fin n, x ≠ u₁ → y ≠ u₁ → x ≠ y → H.degree x + H.degree y ≤ 8) := by
  have hfree := (isBergeSaturated_iff.mp hsat).1
  rcases card_eq_one.mp (degree_def H u₁ ▸ hd₁) with ⟨e, he_eq⟩
  rcases mem_incEdges_iff.mp (he_eq ▸ mem_singleton_self e) with ⟨heH, hu₁e⟩
  rcases edge_split_pair heH hu₁e with ⟨u₂, u₃, h23, h21, h31, he_eq3⟩
  have hinc₁ : H.incEdges u₁ = {{u₁, u₂, u₃}} := by rwa [he_eq3]
  have he₂₃H : {u₁, u₂, u₃} ∈ H.edges := he_eq3 ▸ heH
  have hbad₁ : ∀ v : Fin n, v ≠ u₁ → IsBadPair H u₁ v := fun v hv₁ ↦
    isBadPair_iff.mpr ⟨hv₁.symm, fun hg ↦ by have := hg.degree_ge_two.1; omega⟩
  have hgood : ∀ x y : Fin n, x ≠ u₁ → y ≠ u₁ → x ≠ y →
      ({x, y} : Finset (Fin n)) ≠ {u₂, u₃} → IsGoodPair H x y := fun x y hx₁ hy₁ hxy hp ↦ by
    have hnot : {u₁, x, y} ∉ H.edges := fun hm ↦ by
      have hinc := hinc₁ ▸ mem_incEdges_iff.mpr ⟨hm, by simp⟩
      exact hp ((erase_triple_self hx₁ hy₁).symm.trans
        ((congrArg (·.erase u₁) (mem_singleton.mp hinc)).trans (erase_triple_self h21 h31)))
    rcases exists_isGoodPair_of_notMem_saturated hsat hx₁.symm hxy hy₁.symm hnot with hg | hg | hg
    · exact absurd hg (hbad₁ x hx₁).not_isGoodPair
    · exact hg
    · exact absurd hg (hbad₁ y hy₁).not_isGoodPair
  have hdeg3 : ∀ v : Fin n, v ≠ u₁ → 3 ≤ H.degree v := fun v hv₁ ↦ by
    have hlt_w : 1 ≤ #((univ : Finset (Fin n)) \ {u₁, v, u₂, u₃}) := by
      have := card_sdiff_add_card_inter (univ : Finset (Fin n)) {u₁, v, u₂, u₃}
      have hi : #((univ : Finset (Fin n)) ∩ {u₁, v, u₂, u₃}) ≤ 4 :=
        (card_le_card inter_subset_right).trans ((card_insert_le _ _).trans
          (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ (card_insert_le _ _)))))
      rw [card_univ, Fintype.card_fin] at this; omega
    rcases card_pos.mp hlt_w with ⟨w, hw⟩
    have hw_not := (mem_sdiff.mp hw).2; simp only [mem_insert, mem_singleton, not_or] at hw_not
    have hvw : ({v, w} : Finset (Fin n)) ≠ {u₂, u₃} := fun hEq ↦ by
      have hm : w ∈ ({u₂, u₃} : Finset (Fin n)) := hEq ▸ by simp
      simp [hw_not.2.2.1, hw_not.2.2.2] at hm
    have h2 := (hgood v w hv₁ hw_not.1 (Ne.symm hw_not.2.1) hvw).degree_ge_two.1
    rw [degree_def] at h2
    have hlt_pairs : ∃ e ∈ H.incEdges v, e.erase v ≠ {u₂, u₃} ∧ u₁ ∉ e := by
      by_cases hv23 : v = u₂ ∨ v = u₃
      · rcases exists_mem_ne (by omega : 1 < #(H.incEdges v)) {u₁, u₂, u₃} with ⟨e, he, hne⟩
        refine ⟨e, he, fun hp ↦ ?_, fun hm ↦ hne <| mem_singleton.mp <| hinc₁ ▸
            mem_incEdges_iff.mpr ⟨(mem_incEdges_iff.mp he).1, hm⟩⟩
        have hcard2 : #(insert v ({u₂, u₃} : Finset (Fin n))) = 2 := by
          rcases hv23 with rfl | rfl <;> simp [h23]
        have h3 := H.edge_card e (mem_incEdges_iff.mp he).1
        rw [← insert_erase (mem_incEdges_iff.mp he).2, hp, hcard2] at h3; omega
      · rcases exists_mem_ne (by omega : 1 < #(H.incEdges v)) (insert v {u₂, u₃})
          with ⟨e, he, hne⟩
        refine ⟨e, he, fun hp ↦ hne ((insert_erase (mem_incEdges_iff.mp he).2).symm.trans
            (congrArg (insert v) hp)), fun hm ↦ ?_⟩
        have heq := mem_singleton.mp (hinc₁ ▸ mem_incEdges_iff.mpr ⟨(mem_incEdges_iff.mp he).1, hm⟩)
        have hvm := heq ▸ (mem_incEdges_iff.mp he).2
        simp only [mem_insert, mem_singleton, hv₁, false_or] at hvm; exact hv23 hvm
    rcases hlt_pairs with ⟨e', he', hp_ne, hu₁_not⟩
    rcases mem_incEdges_iff.mp he' with ⟨he'H, hve'⟩
    rcases edge_split_pair he'H hve' with ⟨x, y, hxy, hxv, hyv, he'_eq⟩
    exact fact1_part1_degree_ge_three hfree (hgood x y (fun h ↦ hu₁_not (he'_eq ▸ h ▸ by simp))
      (fun h ↦ hu₁_not (he'_eq ▸ h ▸ by simp)) hxy (((erase_triple_self hxv hyv).symm.trans
        (congrArg (·.erase v) he'_eq)).symm ▸ hp_ne))
      (mem_pairNeighbors_iff.mpr
        ⟨hxy, hxv.symm, hyv.symm, ((set3_rot v x y).symm.trans he'_eq) ▸ he'H⟩)
  have hexcess : ∑ v ∈ (univ : Finset (Fin n)).erase u₁, (H.degree v - 3) ≤ 2 := by
    have h1 := add_sum_erase (univ : Finset (Fin n)) H.degree (mem_univ u₁)
    have hsum := sum_degree_eq_mul_card_edges H
    have h3 : ∑ v ∈ (univ : Finset (Fin n)).erase u₁, H.degree v =
        ∑ v ∈ (univ : Finset (Fin n)).erase u₁, (3 + (H.degree v - 3)) :=
      sum_congr rfl fun v hv ↦ (Nat.add_sub_cancel' (hdeg3 v (mem_erase.mp hv).1)).symm
    rw [sum_add_distrib, sum_const, card_erase_of_mem (mem_univ u₁), card_univ,
      Fintype.card_fin, smul_eq_mul, mul_comm] at h3; omega
  have hS4_le2 : #((univ : Finset (Fin n)).filter (fun v ↦ 4 ≤ H.degree v)) ≤ 2 := by
    let S4 := (univ : Finset (Fin n)).filter (fun v ↦ 4 ≤ H.degree v)
    have hsub : S4 ⊆ (univ : Finset (Fin n)).erase u₁ := fun v hv ↦
      mem_erase.mpr ⟨fun h ↦ by
        have h4 := (mem_filter.mp hv).2; rw [h, hd₁] at h4; omega, mem_univ _⟩
    have hle : #S4 ≤ ∑ v ∈ S4, (H.degree v - 3) := (by rw [sum_const, smul_eq_mul, mul_one] :
      #S4 = ∑ _ ∈ S4, 1).trans_le (sum_le_sum fun v hv ↦ by have := (mem_filter.mp hv).2; omega)
    exact hle.trans ((sum_le_sum_of_subset hsub).trans hexcess)
  have hsum2_le8 : ∀ x y : Fin n, x ≠ u₁ → y ≠ u₁ → x ≠ y → H.degree x + H.degree y ≤ 8 :=
    fun x y hx₁ hy₁ hxy ↦ by
      have hsub : {x, y} ⊆ (univ : Finset (Fin n)).erase u₁ :=
        insert_subset_iff.mpr ⟨mem_erase.mpr ⟨hx₁, mem_univ _⟩,
          singleton_subset_iff.mpr (mem_erase.mpr ⟨hy₁, mem_univ _⟩)⟩
      have hle := (sum_pair hxy : ∑ z ∈ {x, y}, (H.degree z - 3) = _).symm.le.trans
        ((sum_le_sum_of_subset hsub).trans hexcess)
      have hx3 := hdeg3 x hx₁; have hy3 := hdeg3 y hy₁; omega
  exact ⟨u₂, u₃, h21, h31, h23, hinc₁, he₂₃H, hbad₁, hgood, hdeg3, hS4_le2, hsum2_le8⟩

/-- In a Berge-$K_4$-saturated $3$-graph `H` on `Fin 6` with `#H.edges ≤ 5`, no vertex has
degree `1`. -/
theorem not_exists_deg_one_of_six {H : UniformHypergraph 3 (Fin 6)}
    (hsat : H.IsBergeSaturated bergeK4Graph) (hEdges : #H.edges ≤ 5) (u₁ : Fin 6) :
    H.degree u₁ ≠ 1 := by
  intro hd₁
  rcases deg_one_setup (by decide) hsat (by omega) hd₁ with ⟨_, _, _, _, _, _, _, _, _, hdeg3, _, _⟩
  have h1 := add_sum_erase (univ : Finset (Fin 6)) H.degree (mem_univ u₁)
  have hc : #((univ : Finset (Fin 6)).erase u₁) = 5 := by
    rw [card_erase_of_mem (mem_univ u₁), card_univ, Fintype.card_fin]
  have hR_sum : 3 * 5 ≤ ∑ v ∈ (univ : Finset (Fin 6)).erase u₁, H.degree v :=
    (by rw [← hc, sum_const, smul_eq_mul, mul_comm] : 3 * 5 = _).trans_le
      (sum_le_sum fun v hv ↦ hdeg3 v (mem_erase.mp hv).1)
  have hsum := sum_degree_eq_mul_card_edges H; omega

private lemma core_partner_ne_deg_one [DecidableEq V] {H : UniformHypergraph 3 V} {u₁ : V}
    (hd₁ : H.degree u₁ = 1) (b : BergeCopy bergeK4MinusEdge H) {k : Fin 4}
    (hk : k = 2 ∨ k = 3) : b.toVert k ≠ u₁ := by
  have h3 := isGoodPair_core_partner_degree_ge_three b
  rcases hk with rfl | rfl <;> intro hEq <;> rw [hEq, hd₁] at h3 <;> omega

/-- **Claim 3.3.1**: if `H` is Berge-$K_4$-saturated on `Fin n` (`6 ≤ n`) with `#H.edges ≤ n` and
contains a vertex `u₁` of degree `1`, then `H` contains no tight $5$-cycle `tightCycle 3 5`. -/
theorem claim_no_tightCycle5_of_degree_one {n : ℕ} (hn : 6 ≤ n)
    {H : UniformHypergraph 3 (Fin n)} (hsat : H.IsBergeSaturated bergeK4Graph)
    (hEdges : #H.edges ≤ n) {u₁ : Fin n} (hd₁ : H.degree u₁ = 1) :
    ¬ (tightCycle 3 5 (by decide)).Embeds H := by
  intro hemb; rcases embeds_tightCycle5_iff.mp hemb with ⟨w₁, w₂, w₃, w₄, w₅, hC⟩
  rcases deg_one_setup hn hsat hEdges hd₁ with
    ⟨u₂, u₃, h21, h31, h23, _, he₂₃H, _, hgood, hdeg3, hS4_le2, hsum2_le8⟩
  have hfree := (isBergeSaturated_iff.mp hsat).1
  let fC : Fin 5 → Fin n := ![w₁, w₂, w₃, w₄, w₅]; have hinj := (hasTightCycle5On_iff.mp hC).1
  have hC_arc := c5_edges_arc hC
  rcases c5_map_props hinj hC_arc with ⟨hW5, _, _, hEdeg3, hC_good⟩
  let W : Finset (Fin n) := univ.image fC
  let Cedges : Finset (Finset (Fin n)) :=
    univ.image (fun i : Fin 5 ↦ (cyclicArcFinset 5 3 i).image fC)
  rcases c5_inc_tools hC_arc hEdeg3 with ⟨hCedges_mem, hnotC, hgt3_of_nonC, hN_W_deg3⟩
  have hu₁_not_W : u₁ ∉ W := fun hm ↦ by
    rcases mem_image.mp hm with ⟨i, _, rfl⟩
    have h3 : 3 ≤ H.degree (fC i) := by
      rw [degree_def]
      exact (hEdeg3 i).symm.le.trans (card_le_card (hCedges_mem (mem_image_of_mem fC (mem_univ i))))
    omega
  have hW_deg3 : ∀ w ∈ W, 3 ≤ H.degree w := fun w hw ↦ hdeg3 w (fun h ↦ hu₁_not_W (h ▸ hw))
  let S4 := (univ : Finset (Fin n)).filter (fun v ↦ 4 ≤ H.degree v)
  have hdeg3_in_W : ∀ S : Finset (Fin n), S ⊆ W → 3 ≤ #S → ∃ w ∈ S, H.degree w = 3 := by
    intro S hSW hS3; by_contra hno; push Not at hno
    have := (card_le_card (fun v hv ↦ mem_filter.mpr ⟨mem_univ v, by
      have := hW_deg3 v (hSW hv); have := hno v hv; omega⟩ : S ⊆ S4)).trans hS4_le2; omega
  have hpair_S4_all : ∀ {a b : Fin n}, a ≠ b → 4 ≤ H.degree a → 4 ≤ H.degree b →
      S4 = {a, b} ∧ H.degree a = 4 ∧ H.degree b = 4 ∧
        ∀ v : Fin n, v ≠ u₁ → v ≠ a → v ≠ b → H.degree v = 3 := fun {a b} hab ha4 hb4 ↦ by
    have hsum8 := hsum2_le8 a b (fun h ↦ by rw [h, hd₁] at ha4; omega)
      (fun h ↦ by rw [h, hd₁] at hb4; omega) hab
    have hsub_S4 : ({a, b} : Finset (Fin n)) ⊆ S4 := insert_subset_iff.mpr
      ⟨mem_filter.mpr ⟨mem_univ a, ha4⟩,
        singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ b, hb4⟩)⟩
    have hS4_eq : S4 = {a, b} :=
      (eq_of_subset_of_card_le hsub_S4 (by rw [card_pair hab]; exact hS4_le2)).symm
    refine ⟨hS4_eq, by omega, by omega, fun v hv₁ hva hvb ↦ ?_⟩; by_contra hne3
    have hv3 := hdeg3 v hv₁
    have hm : v ∈ S4 := mem_filter.mpr ⟨mem_univ v, by omega⟩
    rw [hS4_eq, mem_insert, mem_singleton] at hm; exact hm.elim hva hvb
  have huniq_nonC : ∀ {z : Fin n}, z ∈ W → H.degree z = 4 →
      ∀ {e₁ e₂ : Finset (Fin n)}, e₁ ∈ H.edges → e₂ ∈ H.edges →
        z ∈ e₁ → z ∈ e₂ → e₁ ∉ Cedges → e₂ ∉ Cedges → e₁ = e₂ := by
    intro z hz hdz4 e₁ e₂ h1 h2 m1 m2 nC1 nC2; rcases mem_image.mp hz with ⟨iz, _, rfl⟩
    have hinc_eq : H.incEdges (fC iz) = insert e₁ (Cedges.filter (fC iz ∈ ·)) :=
      (eq_of_subset_of_card_le
        (insert_subset_iff.mpr ⟨mem_incEdges_iff.mpr ⟨h1, m1⟩, hCedges_mem hz⟩)
        (by rw [card_insert_of_notMem (fun hm ↦ nC1 (mem_filter.mp hm).1),
          hEdeg3 iz, ← degree_def, hdz4])).symm
    have hm2 : e₂ ∈ insert e₁ (Cedges.filter (fC iz ∈ ·)) := hinc_eq ▸ mem_incEdges_iff.mpr ⟨h2, m2⟩
    exact (mem_insert.mp hm2).elim (·.symm) fun hm ↦ absurd (mem_filter.mp hm).1 nC2
  have not_both_in_W : ¬ (u₂ ∈ W ∧ u₃ ∈ W) := by
    rintro ⟨hu₂W, hu₃W⟩; rcases mem_image.mp hu₂W with ⟨i, _, rfl⟩
    rcases mem_image.mp hu₃W with ⟨j, _, rfl⟩
    rcases isGoodPair_iff.mp (hC_good i j fun h ↦ h23 (congrArg fC h)) with ⟨bW, hb0, hb1⟩
    let b : BergeCopy bergeK4MinusEdge H :=
      { toVert := bW.toVert
        toEdge := ⟨fun p ↦ ⟨(bW.toEdge p).1, (mem_induce_edges_iff.mp (bW.toEdge p).2).1⟩,
          fun _ _ hEq ↦ bW.toEdge.injective (Subtype.ext (Subtype.mk.inj hEq))⟩
        mem_toEdge := bW.mem_toEdge }
    have hpN : u₁ ∈ pairNeighbors H (b.toVert 0) (b.toVert 1) := by
      change u₁ ∈ pairNeighbors H (bW.toVert 0) (bW.toVert 1)
      rw [hb0, hb1, mem_pairNeighbors_iff]
      exact ⟨h23, h21.symm, h31.symm, set3_rot u₁ (fC i) (fC j) ▸ he₂₃H⟩
    rcases (fact1_part1_mem_berges_and_core hfree b hpN).1 with ⟨q, hq⟩
    have hq' : (b.toEdge q).1 = {b.toVert 0, b.toVert 1, u₁} := hq
    exact hu₁_not_W ((mem_induce_edges_iff.mp (bW.toEdge q).2).2 (hq' ▸ by simp))
  have hex_S4_out : ∀ {w u : Fin n}, w ∈ W → H.degree w = 3 → u ≠ u₁ → u ∉ W →
      ({w, u} : Finset (Fin n)) ≠ {u₂, u₃} →
      ∃ a b : Fin n, a ≠ b ∧ a ∈ W ∧ b ∈ W ∧ 4 ≤ H.degree a ∧ 4 ≤ H.degree b ∧
        (∃ ea ∈ H.edges, a ∈ ea ∧ u ∈ ea) ∧ (∃ eb ∈ H.edges, b ∈ eb ∧ u ∈ eb) := by
    intro w u hw hdw hu₁ huW hwu_pair
    rcases isGoodPair_iff.mp (hgood w u (fun h ↦ hu₁_not_W (h ▸ hw)) hu₁ (fun h ↦ huW (h ▸ hw))
      hwu_pair) with ⟨b, hb0, hb1⟩
    have ha_nei := hb0 ▸ bNei b 0 2; have hb_nei := hb0 ▸ bNei b 0 3
    rw [hN_W_deg3 w hw hdw, mem_erase] at ha_nei hb_nei
    refine ⟨b.toVert 2, b.toVert 3, bVNe b 2 3, ha_nei.2, hb_nei.2,
      hgt3_of_nonC ha_nei.2 (b.toEdge (k4ME 1 2)).2 (bMemR b 1 2) (hnotC huW (hb1 ▸ bMemL b 1 2)),
      hgt3_of_nonC hb_nei.2 (b.toEdge (k4ME 1 3)).2 (bMemR b 1 3) (hnotC huW (hb1 ▸ bMemL b 1 3)),
      ⟨_, (b.toEdge (k4ME 1 2)).2, bMemR b 1 2, hb1 ▸ bMemL b 1 2⟩,
      ⟨_, (b.toEdge (k4ME 1 3)).2, bMemR b 1 3, hb1 ▸ bMemL b 1 3⟩⟩
  have not_both_out : ¬ (u₂ ∉ W ∧ u₃ ∉ W) := by
    rintro ⟨hu₂_out, hu₃_out⟩
    rcases hdeg3_in_W W Subset.rfl (by rw [hW5]; omega) with ⟨w, hw, hdw⟩
    have hwu_pair : ∀ {u : Fin n}, ({w, u} : Finset (Fin n)) ≠ {u₂, u₃} := fun hp ↦ by
      have hm : w ∈ ({u₂, u₃} : Finset (Fin n)) := hp ▸ by simp
      exact (mem_insert.mp hm).elim (fun h ↦ hu₂_out (h ▸ hw))
        (fun h ↦ hu₃_out ((mem_singleton.mp h) ▸ hw))
    rcases hex_S4_out hw hdw h21 hu₂_out hwu_pair with
      ⟨a, b, hab, haW, hbW, ha4, hb4, ⟨e3, he3, ma3, mu2_3⟩, ⟨e4, he4, mb4, mu2_4⟩⟩
    rcases hex_S4_out hw hdw h31 hu₃_out hwu_pair with
      ⟨a', b', ha'b', _, _, ha'4, hb'4, ⟨e5, he5, ma5, mu3_5⟩, ⟨e6, he6, mb6, mu3_6⟩⟩
    rcases hpair_S4_all hab ha4 hb4 with ⟨hS4_eq, ha4_eq, hb4_eq, hdeg_all⟩
    have mem_S4_ab : ∀ x, 4 ≤ H.degree x → x = a ∨ x = b := fun x hx ↦ by
      have hm : x ∈ S4 := mem_filter.mpr ⟨mem_univ x, hx⟩
      rwa [hS4_eq, mem_insert, mem_singleton] at hm
    have hga_gb : (∃ g ∈ H.edges, a ∈ g ∧ u₃ ∈ g ∧ g ∉ Cedges) ∧
        (∃ g ∈ H.edges, b ∈ g ∧ u₃ ∈ g ∧ g ∉ Cedges) := by
      rcases mem_S4_ab a' ha'4 with rfl | rfl <;> rcases mem_S4_ab b' hb'4 with rfl | rfl
      · exact absurd rfl ha'b'
      · exact ⟨⟨e5, he5, ma5, mu3_5, hnotC hu₃_out mu3_5⟩,
          ⟨e6, he6, mb6, mu3_6, hnotC hu₃_out mu3_6⟩⟩
      · exact ⟨⟨e6, he6, mb6, mu3_6, hnotC hu₃_out mu3_6⟩,
          ⟨e5, he5, ma5, mu3_5, hnotC hu₃_out mu3_5⟩⟩
      · exact absurd rfl ha'b'
    rcases hga_gb with ⟨⟨ga3, hga3, maa3, mu3a3, nCa3⟩, ⟨gb3, hgb3, mbb3, mu3b3, nCb3⟩⟩
    have he3_eq := huniq_nonC haW ha4_eq he3 hga3 ma3 maa3 (hnotC hu₂_out mu2_3) nCa3
    have he4_eq := huniq_nonC hbW hb4_eq he4 hgb3 mb4 mbb3 (hnotC hu₂_out mu2_4) nCb3
    have hd_u2 : H.degree u₂ = 3 :=
      hdeg_all u₂ h21 (fun h ↦ hu₂_out (h ▸ haW)) (fun h ↦ hu₂_out (h ▸ hbW))
    have ha₁ : a ≠ u₁ := fun h ↦ hu₁_not_W (h ▸ haW)
    have hb₁ : b ≠ u₁ := fun h ↦ hu₁_not_W (h ▸ hbW)
    have ha_u2 : a ≠ u₂ := fun h ↦ hu₂_out (h ▸ haW)
    have hb_u2 : b ≠ u₂ := fun h ↦ hu₂_out (h ▸ hbW)
    have ha_u3 : a ≠ u₃ := fun h ↦ hu₃_out (h ▸ haW)
    have hb_u3 : b ≠ u₃ := fun h ↦ hu₃_out (h ▸ hbW)
    have he3_eq' : e3 = {u₂, a, u₃} :=
      (edge_eq_triple_of_mem he3 ha_u2.symm h23 ha_u3 mu2_3 ma3 (he3_eq ▸ mu3a3)).symm
    have he4_eq' : e4 = {u₂, b, u₃} :=
      (edge_eq_triple_of_mem he4 hb_u2.symm h23 hb_u3 mu2_4 mb4 (he4_eq ▸ mu3b3)).symm
    have hinc_u2 : H.incEdges u₂ = {{u₂, u₁, u₃}, {u₂, a, u₃}, {u₂, b, u₃}} :=
      (eq_of_subset_of_card_le (fun _ hx ↦ by
        simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl
        · exact mem_incEdges_iff.mpr ⟨set3_swap12 u₁ u₂ u₃ ▸ he₂₃H, by simp⟩
        · exact mem_incEdges_iff.mpr ⟨he3_eq' ▸ he3, by simp⟩
        · exact mem_incEdges_iff.mpr ⟨he4_eq' ▸ he4, by simp⟩)
        (by rw [← degree_def, hd_u2, card_triple_eq
          (triple_ne_of_notMem (by simp) ha_u2 ha₁ ha_u3).symm
          (triple_ne_of_notMem (by simp) hb_u2 hb₁ hb_u3).symm
          (triple_ne_of_notMem (by simp) ha_u2 hab ha_u3)])).symm
    have hga_pair : ({a, u₂} : Finset (Fin n)) ≠ {u₂, u₃} := fun hEq ↦ by
      have hm : a ∈ ({u₂, u₃} : Finset (Fin n)) := hEq ▸ by simp
      simp [ha_u2, ha_u3] at hm
    rcases isGoodPair_iff.mp (hgood a u₂ ha₁ h21 ha_u2 hga_pair) with ⟨bau2, bau0, bau1⟩
    have hcore_mem : ∀ {k : Fin 4}, k = 2 ∨ k = 3 → bau2.toVert k = u₃ ∨ bau2.toVert k = b :=
      fun {k} hk ↦ by
        have hnei : bau2.toVert k ∈ incNeighbors H u₂ := hk.elim
          (fun h ↦ h ▸ bau1 ▸ bNei bau2 1 2) (fun h ↦ h ▸ bau1 ▸ bNei bau2 1 3)
        have hm := incNeighbors_subset_of_incEdges_triples hinc_u2 hnei
        have hne_a := bau0 ▸ bVNe bau2 k 0 (by rcases hk with rfl | rfl <;> decide)
        simp only [mem_insert, mem_singleton, core_partner_ne_deg_one hd₁ bau2 hk,
          hne_a, false_or] at hm
        rcases hm with rfl | rfl | rfl | rfl <;> simp
    have hb_only : ∀ g ∈ H.edges, b ∈ g → (u₂ ∈ g ∨ u₃ ∈ g) → g = e4 := fun g hgH mbg mu23 ↦
      huniq_nonC hbW hb4_eq hgH he4 mbg mb4 (mu23.elim (hnotC hu₂_out) (hnotC hu₃_out))
        (hnotC hu₂_out mu2_4)
    have hb_e23 := hb_only _ (bau2.toEdge (k4ME 2 3)).2
    rcases hcore_mem (Or.inl rfl) with h2 | h2 <;> rcases hcore_mem (Or.inr rfl) with h3 | h3
    · exact absurd (h2.trans h3.symm) (bVNe bau2 2 3)
    · have he23 := hb_e23 (h3 ▸ bMemR bau2 2 3) (Or.inr (h2 ▸ bMemL bau2 2 3))
      exact absurd ((hb_only _ (bau2.toEdge (k4ME 1 3)).2 (h3 ▸ bMemR bau2 1 3)
        (Or.inl (bau1 ▸ bMemL bau2 1 3))).trans he23.symm) (bENe bau2 (k4ME 1 3) (k4ME 2 3))
    · have he23 := hb_e23 (h2 ▸ bMemL bau2 2 3) (Or.inr (h3 ▸ bMemR bau2 2 3))
      exact absurd ((hb_only _ (bau2.toEdge (k4ME 1 2)).2 (h2 ▸ bMemR bau2 1 2)
        (Or.inl (bau1 ▸ bMemL bau2 1 2))).trans he23.symm) (bENe bau2 (k4ME 1 2) (k4ME 2 3))
    · exact absurd (h2.trans h3.symm) (bVNe bau2 2 3)
  have one_in_W : ∀ {u_in u_out : Fin n}, u_in ∈ W → u_out ∉ W → u_in ≠ u₁ → u_out ≠ u₁ →
      u_in ≠ u_out → ({u_in, u_out} : Finset (Fin n)) = {u₂, u₃} → False := by
    intro u_in u_out hin hout _ h_out1 _ hpair_eq
    have hm_e : {u₁, u_in, u_out} ∈ H.edges := hpair_eq ▸ he₂₃H
    have hdeg_in : 4 ≤ H.degree u_in := hgt3_of_nonC hin hm_e (by simp) (hnotC hout (by simp))
    have hW_erase : #(W.erase u_in) = 4 := by rw [card_erase_of_mem hin, hW5]
    rcases hdeg3_in_W (W.erase u_in) (erase_subset _ _) (by omega) with ⟨w, hw, hdw⟩
    have hw_W := (mem_erase.mp hw).2; have hwu_in := (mem_erase.mp hw).1
    have hwu_out_pair : ({w, u_out} : Finset (Fin n)) ≠ {u₂, u₃} := fun hp ↦ by
      have hm : w ∈ ({u_in, u_out} : Finset (Fin n)) := (hp.trans hpair_eq.symm) ▸ by simp
      exact (mem_insert.mp hm).elim hwu_in (fun h ↦ hout ((mem_singleton.mp h) ▸ hw_W))
    rcases hex_S4_out hw_W hdw h_out1 hout hwu_out_pair with ⟨a, b, hab, haW, hbW, ha4, hb4, _, _⟩
    rcases (if ha_in : a = u_in then ⟨b, hbW, ha_in ▸ hab.symm, hb4⟩ else ⟨a, haW, ha_in, ha4⟩ :
        ∃ z ∈ W, z ≠ u_in ∧ 4 ≤ H.degree z) with ⟨z, hzW, hzu_in, hz4⟩
    rcases hpair_S4_all hzu_in.symm hdeg_in hz4 with ⟨_, hdeg_in4, hdeg_z4, hdeg_other⟩
    have hz_in_nonC : ∃ ez ∈ H.edges, z ∈ ez ∧ ez ∉ Cedges := by
      rcases mem_image.mp hzW with ⟨iz, _, hiz⟩; by_contra hno; push Not at hno
      have hle := card_le_card (fun e he ↦ mem_filter.mpr
        ⟨hno e (mem_incEdges_iff.mp he).1 (mem_incEdges_iff.mp he).2,
          (mem_incEdges_iff.mp he).2⟩ : H.incEdges z ⊆ Cedges.filter (z ∈ ·))
      rw [← hiz, hEdeg3 iz, ← degree_def, hiz, hdeg_z4] at hle; omega
    rcases hz_in_nonC with ⟨ez, hez, hzez, hnezC⟩
    have hzu_out : z ≠ u_out := fun h ↦ hout (h ▸ hzW)
    have hz_pair : ({z, u_out} : Finset (Fin n)) ≠ {u₂, u₃} := fun hp ↦ by
      have hm : z ∈ ({u_in, u_out} : Finset (Fin n)) := (hp.trans hpair_eq.symm) ▸ by simp
      exact (mem_insert.mp hm).elim hzu_in (fun h ↦ hzu_out (mem_singleton.mp h))
    rcases isGoodPair_iff.mp (hgood z u_out (fun h ↦ hu₁_not_W (h ▸ hzW)) h_out1 hzu_out hz_pair)
      with ⟨bz, bz0, bz1⟩
    have hk_loc : ∀ {k : Fin 4}, k = 2 ∨ k = 3 →
        bz.toVert k = u_in ∨ (bz.toVert k ∈ ez ∧ bz.toVert k ∉ W) := fun {k} hk ↦ by
      have hnei_z := bz0 ▸ (hk.elim (fun h ↦ h ▸ bNei bz 0 2) (fun h ↦ h ▸ bNei bz 0 3))
      have hnei_out := bz1 ▸ (hk.elim (fun h ↦ h ▸ bNei bz 1 2) (fun h ↦ h ▸ bNei bz 1 3))
      by_cases hpW : bz.toVert k ∈ W
      · left; by_contra hne_in
        have hdp3 := hdeg_other (bz.toVert k) (core_partner_ne_deg_one hd₁ bz hk) hne_in
          (bz0 ▸ bVNe bz k 0 (by rcases hk with rfl | rfl <;> decide))
        rw [mem_incNeighbors_comm, hN_W_deg3 (bz.toVert k) hpW hdp3, mem_erase] at hnei_out
        exact hout hnei_out.2
      · right; rcases mem_incNeighbors_iff.mp hnei_z with ⟨_, e, heH, hze, hpe⟩
        exact ⟨(huniq_nonC hzW hdeg_z4 heH hez hze hzez (hnotC hpW hpe) hnezC) ▸ hpe, hpW⟩
    have hu_in_core : bz.toVert 2 = u_in ∨ bz.toVert 3 = u_in := by
      rcases hk_loc (Or.inl rfl) with h2 | ⟨_, h2W⟩
      · exact Or.inl h2
      · rcases hk_loc (Or.inr rfl) with h3 | ⟨_, h3W⟩
        · exact Or.inr h3
        · have e02 := huniq_nonC hzW hdeg_z4 (bz.toEdge (k4ME 0 2)).2 hez
            (bz0 ▸ bMemL bz 0 2) hzez (hnotC h2W (bMemR bz 0 2)) hnezC
          have e03 := huniq_nonC hzW hdeg_z4 (bz.toEdge (k4ME 0 3)).2 hez
            (bz0 ▸ bMemL bz 0 3) hzez (hnotC h3W (bMemR bz 0 3)) hnezC
          exact absurd (e02.trans e03.symm) (bENe bz (k4ME 0 2) (k4ME 0 3))
    have hq_adj : ∀ {k q : Fin 4}, (k = 2 ∧ q = 3) ∨ (k = 3 ∧ q = 2) →
        bz.toVert k = u_in → False := fun {k q} hkq hkin ↦ by
      have hq_loc : q = 2 ∨ q = 3 := by rcases hkq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
      have hqW : bz.toVert q ∉ W := (hk_loc hq_loc).elim
        (fun h ↦ absurd h
          (hkin ▸ bVNe bz q k (by rcases hkq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)))
        (·.2)
      have hnei_in : bz.toVert q ∈ incNeighbors H u_in := by
        rcases hkq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hkin ▸ bNei bz 2 3
        · exact hkin ▸ bNei bz 3 2
      have hq_out := bz1 ▸ bVNe bz q 1 (by rcases hkq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide)
      rcases mem_incNeighbors_iff.mp hnei_in with ⟨_, g, hgH, hgin, hgq⟩
      have hg_eq := huniq_nonC hin hdeg_in4 hgH hm_e hgin (by simp) (hnotC hqW hgq)
        (hnotC hout (by simp))
      rw [hg_eq] at hgq
      simp only [mem_insert, mem_singleton, core_partner_ne_deg_one hd₁ bz hq_loc,
        hq_out, or_false, false_or] at hgq
      exact hqW (hgq ▸ hin)
    exact hu_in_core.elim (hq_adj (Or.inl ⟨rfl, rfl⟩)) (hq_adj (Or.inr ⟨rfl, rfl⟩))
  by_cases hu2W : u₂ ∈ W <;> by_cases hu3W : u₃ ∈ W
  · exact not_both_in_W ⟨hu2W, hu3W⟩
  · exact one_in_W hu2W hu3W h21 h31 h23 rfl
  · exact one_in_W hu3W hu2W h31 h21 h23.symm (Finset.pair_comm u₃ u₂)
  · exact not_both_out ⟨hu2W, hu3W⟩

/-- In a Berge-$K_4$-saturated $3$-graph `H` on `Fin n` with `7 ≤ n` and `#H.edges ≤ n`, every
vertex has degree at least `2`. -/
theorem degree_ge_two_of_card_edges_le {n : ℕ} (hn : 7 ≤ n) {H : UniformHypergraph 3 (Fin n)}
    (hsat : H.IsBergeSaturated bergeK4Graph) (hEdges : #H.edges ≤ n) (v : Fin n) :
    2 ≤ H.degree v := by
  have h1 := degree_pos_of_card_edges_le hn hsat hEdges v; by_contra hlt
  have hd₁ : H.degree v = 1 := by omega
  rcases deg_one_setup (by omega) hsat hEdges hd₁ with
    ⟨u₂, u₃, h21, h31, h23, hinc₁, he₂₃H, _, hgood, hdeg3, hS4_le2, hsum2_le8⟩
  have hfree := (isBergeSaturated_iff.mp hsat).1
  have hnoC5 := claim_no_tightCycle5_of_degree_one (by omega) hsat hEdges hd₁
  let S4 := (univ : Finset (Fin n)).filter (4 ≤ H.degree ·)
  have hS4_le : #S4 ≤ 2 := hS4_le2
  have no_w_deg3 : ∀ w : Fin n, w ≠ v → w ≠ u₂ → w ≠ u₃ →
      H.degree w = 3 → {w, u₂, u₃} ∈ H.edges := fun w hwv hw2 hw3 hdw ↦ by_contra fun hnot ↦ by
    have hlink : ∀ x y, s(x, y) ∈ linkPairs H w → IsGoodPair H x y := fun x y hxy ↦ by
      rcases mem_linkPairs_iff.mp hxy with ⟨hne, _, _, heH⟩
      have hnv : ∀ {z : Fin n}, z ∈ ({w, x, y} : Finset (Fin n)) → z ≠ v := fun hzw hzv ↦ by
        have hm : w ∈ ({v, u₂, u₃} : Finset (Fin n)) :=
          (mem_singleton.mp (hinc₁ ▸ mem_incEdges_iff.mpr ⟨heH, hzv ▸ hzw⟩)) ▸ by simp
        simp [hwv, hw2, hw3] at hm
      exact hgood x y (hnv (by simp)) (hnv (by simp)) hne fun hp ↦ hnot <| by
        change insert w {x, y} ∈ H.edges at heH; rwa [hp] at heH
    have hnei : ∀ z ∈ incNeighbors H w, IsGoodPair H w z := fun z hz ↦ by
      rcases mem_incNeighbors_iff.mp hz with ⟨hzw, e, heH, hwe, hze⟩
      have hz₁ : z ≠ v := fun h ↦ by
        have hm : w ∈ ({v, u₂, u₃} : Finset (Fin n)) :=
          (mem_singleton.mp (hinc₁ ▸ mem_incEdges_iff.mpr ⟨heH, h ▸ hze⟩)) ▸ hwe
        simp [hwv, hw2, hw3] at hm
      refine hgood w z hwv hz₁ hzw.symm fun hp ↦ ?_
      have hm : w ∈ ({u₂, u₃} : Finset (Fin n)) := hp ▸ by simp
      simp [hw2, hw3] at hm
    rcases lem1_tight_C5_aux hfree hdw hlink hnei with ⟨v₂, v₃, v₄, v₅, _, hC⟩
    exact hnoC5 (embeds_tightCycle5_iff.mpr ⟨w, v₂, v₃, v₄, v₅, hC⟩)
  have hv_P : v ∈ pairNeighbors H u₂ u₃ :=
    mem_pairNeighbors_iff.mpr ⟨h23, h21.symm, h31.symm, set3_rot v u₂ u₃ ▸ he₂₃H⟩
  let P' := (pairNeighbors H u₂ u₃).erase v
  have hcod_deg : H.codegree {u₂, u₃} ≤ H.degree u₂ ∧ H.codegree {u₂, u₃} ≤ H.degree u₃ := by
    have hle : ∀ x ∈ ({u₂, u₃} : Finset (Fin n)), H.codegree {u₂, u₃} ≤ H.degree x := fun x hx ↦ by
      rw [codegree_def, degree_def]
      exact card_le_card fun e he ↦
        mem_incEdges_iff.mpr ⟨(mem_filter.mp he).1, (mem_filter.mp he).2 hx⟩
    exact ⟨hle u₂ (by simp), hle u₃ (by simp)⟩
  have hcod_le4 : H.codegree {u₂, u₃} ≤ 4 := by
    have := hsum2_le8 u₂ u₃ h21 h31 h23; omega
  have hP'_card_eq : #P' + 1 = H.codegree {u₂, u₃} := by
    rw [← card_pairNeighbors_eq_codegree (H := H) h23, ← insert_erase hv_P,
      card_insert_of_notMem (notMem_erase _ _), add_comm]
  let R := (((univ : Finset (Fin n)).erase v).erase u₂).erase u₃
  have hR_card : #R = n - 3 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨h23.symm, mem_erase.mpr ⟨h31, mem_univ _⟩⟩),
      card_erase_of_mem (mem_erase.mpr ⟨h21, mem_univ _⟩),
      card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]; omega
  have hR_sub : R ⊆ S4 ∪ P' := fun w hw ↦ by
    by_cases hw4 : 4 ≤ H.degree w
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ w, hw4⟩)
    · have hw3 := (mem_erase.mp hw).1; have hw2 := (mem_erase.mp (mem_erase.mp hw).2).1
      have hwv := (mem_erase.mp (mem_erase.mp (mem_erase.mp hw).2).2).1
      have hdw : H.degree w = 3 := by have := hdeg3 w hwv; omega
      exact mem_union_right _ (mem_erase.mpr ⟨hwv, mem_pairNeighbors_iff.mpr
        ⟨h23, hw2, hw3, set3_rot w u₂ u₃ ▸ no_w_deg3 w hwv hw2 hw3 hdw⟩⟩)
  have hP'_le2 : #P' ≤ 2 := by
    by_contra hgt; have hcod4 : H.codegree {u₂, u₃} = 4 := by omega
    have hS4_eq23 : S4 = {u₂, u₃} := (eq_of_subset_of_card_le (fun w hw ↦ by
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by omega⟩)
      (by rw [card_pair h23]; exact hS4_le)).symm
    have hRP' : R ⊆ P' := fun w hw ↦ (mem_union.mp (hR_sub hw)).elim (fun hS ↦ by
      rw [hS4_eq23, mem_insert, mem_singleton] at hS
      rcases hS with rfl | rfl
      · exact absurd hw (fun h ↦ (mem_erase.mp (mem_erase.mp h).2).1 rfl)
      · exact absurd hw (fun h ↦ (mem_erase.mp h).1 rfl)) id
    have := (card_le_card hRP').trans (by omega : #P' ≤ 3); rw [hR_card] at this; omega
  have hn7 : n = 7 := by
    have := (card_le_card hR_sub).trans (card_union_le S4 P'); rw [hR_card] at this; omega
  subst hn7; have hR4 : #R = 4 := hR_card
  have hR_sdiff_sub : R \ S4 ⊆ P' := fun w hw ↦
    (mem_union.mp (hR_sub (mem_sdiff.mp hw).1)).resolve_left (mem_sdiff.mp hw).2
  have h2_le_sdiff : 2 ≤ #(R \ S4) := by
    have := card_sdiff_add_card_inter R S4
    have hi : #(R ∩ S4) ≤ 2 := (card_le_card inter_subset_right).trans hS4_le; omega
  have hP'_eq2 : #P' = 2 := by have := card_le_card hR_sdiff_sub; omega
  have hRS4_eq2 : #(R \ S4) = 2 := by have := card_le_card hR_sdiff_sub; omega
  have hS4_eq2 : #S4 = 2 := by
    have := card_sdiff_add_card_inter R S4
    have hi : #(R ∩ S4) ≤ #S4 := card_le_card inter_subset_right; omega
  have hS4_sub_R : S4 ⊆ R := by
    have hEq : R ∩ S4 = S4 := eq_of_subset_of_card_le inter_subset_right (by
      have := card_sdiff_add_card_inter R S4; omega)
    exact hEq ▸ inter_subset_left
  have hP'_eq_sdiff : R \ S4 = P' := eq_of_subset_of_card_le hR_sdiff_sub (by omega)
  have hP'_sub_R : P' ⊆ R := hP'_eq_sdiff ▸ sdiff_subset
  rcases card_eq_two.mp hS4_eq2 with ⟨u₆, u₇, _, hS4_eq⟩
  rcases card_eq_two.mp hP'_eq2 with ⟨u₄, u₅, h45, hP'_eq⟩
  have hu6_R : u₆ ∈ R := hS4_sub_R (hS4_eq ▸ by simp)
  have hu7_R : u₇ ∈ R := hS4_sub_R (hS4_eq ▸ by simp)
  have hu4_mem : u₄ ∈ P' := by rw [hP'_eq]; simp
  have hu5_mem : u₅ ∈ P' := by rw [hP'_eq]; simp
  have hu4_R := hP'_sub_R hu4_mem; have hu5_R := hP'_sub_R hu5_mem
  have hu6_not_P' : u₆ ∉ P' := fun hm ↦ (mem_sdiff.mp (hP'_eq_sdiff.symm ▸ hm)).2 (hS4_eq ▸ by simp)
  have h6v : u₆ ≠ v := (mem_erase.mp (mem_erase.mp (mem_erase.mp hu6_R).2).2).1
  have h623 : u₆ ≠ u₂ ∧ u₆ ≠ u₃ :=
    ⟨(mem_erase.mp (mem_erase.mp hu6_R).2).1, (mem_erase.mp hu6_R).1⟩
  have h645 : u₆ ≠ u₄ ∧ u₆ ≠ u₅ :=
    ⟨fun h ↦ hu6_not_P' (h ▸ hu4_mem), fun h ↦ hu6_not_P' (h ▸ hu5_mem)⟩
  have hdeg_23 : H.degree u₂ = 3 ∧ H.degree u₃ = 3 := by
    have aux : ∀ {x : Fin 7}, x ≠ v → x ∉ R → H.degree x = 3 := fun {x} hx hxR ↦ by
      by_contra hne3; have hx3 := hdeg3 x hx
      exact hxR (hS4_sub_R (mem_filter.mpr ⟨mem_univ _, by omega⟩))
    exact ⟨aux h21 fun h ↦ (mem_erase.mp (mem_erase.mp h).2).1 rfl,
      aux h31 fun h ↦ (mem_erase.mp h).1 rfl⟩
  have he4_in : {u₂, u₃, u₄} ∈ H.edges := (mem_pairNeighbors_iff.mp (mem_erase.mp hu4_mem).2).2.2.2
  have he5_in : {u₂, u₃, u₅} ∈ H.edges := (mem_pairNeighbors_iff.mp (mem_erase.mp hu5_mem).2).2.2.2
  have hinc_23 : ∀ {x : Fin 7}, x = u₂ ∨ x = u₃ →
      H.incEdges x = {{v, u₂, u₃}, {u₂, u₃, u₄}, {u₂, u₃, u₅}} := fun {x} hx ↦ by
    have h41 : u₄ ≠ v := (mem_erase.mp (mem_erase.mp (mem_erase.mp hu4_R).2).2).1
    have h51 : u₅ ≠ v := (mem_erase.mp (mem_erase.mp (mem_erase.mp hu5_R).2).2).1
    have h423 : u₄ ≠ u₂ ∧ u₄ ≠ u₃ :=
      ⟨(mem_erase.mp (mem_erase.mp hu4_R).2).1, (mem_erase.mp hu4_R).1⟩
    have hdx : H.degree x = 3 := hx.elim (· ▸ hdeg_23.1) (· ▸ hdeg_23.2)
    exact (eq_of_subset_of_card_le (fun _ hf ↦ by
      simp only [mem_insert, mem_singleton] at hf; rcases hf with rfl | rfl | rfl
      · exact mem_incEdges_iff.mpr ⟨he₂₃H, by rcases hx with rfl | rfl <;> simp⟩
      · exact mem_incEdges_iff.mpr ⟨he4_in, by rcases hx with rfl | rfl <;> simp⟩
      · exact mem_incEdges_iff.mpr ⟨he5_in, by rcases hx with rfl | rfl <;> simp⟩)
      (by rw [← degree_def, hdx,
        card_triple_eq (triple_ne_of_notMem (by simp) h21.symm h31.symm h41.symm)
          (triple_ne_of_notMem (by simp) h21.symm h31.symm h51.symm)
          (triple_ne_of_notMem (by simp) h423.1 h423.2 h45)])).symm
  have hinc6_sub : H.incEdges u₆ ⊆
      (({u₄, u₅, u₇} : Finset (Fin 7)).powersetCard 2).image (insert u₆) := fun e he ↦ by
    rcases mem_incEdges_iff.mp he with ⟨heH, h6e⟩
    refine mem_image.mpr ⟨e.erase u₆, mem_powersetCard.mpr ⟨fun w hw ↦ ?_,
      by rw [card_erase_of_mem h6e, H.edge_card e heH]⟩, insert_erase h6e⟩
    rcases mem_erase.mp hw with ⟨hw6, hwe⟩
    have hw_v : w ≠ v := fun h ↦ by
      have hm : u₆ ∈ ({v, u₂, u₃} : Finset (Fin 7)) :=
        (mem_singleton.mp (hinc₁ ▸ mem_incEdges_iff.mpr ⟨heH, h ▸ hwe⟩)) ▸ h6e
      simp [h6v, h623.1, h623.2] at hm
    have hnot23 : ∀ {x : Fin 7}, x = u₂ ∨ x = u₃ → w ≠ x := fun {x} hx hwx ↦ by
      have hm := hinc_23 hx ▸ mem_incEdges_iff.mpr ⟨heH, hwx ▸ hwe⟩
      simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl | rfl
      · simp [h6v, h623.1, h623.2] at h6e
      · simp [h623.1, h623.2, h645.1] at h6e
      · simp [h623.1, h623.2, h645.2] at h6e
    have hwR : w ∈ R := mem_erase.mpr ⟨hnot23 (Or.inr rfl),
      mem_erase.mpr ⟨hnot23 (Or.inl rfl), mem_erase.mpr ⟨hw_v, mem_univ _⟩⟩⟩
    rcases mem_union.mp (hR_sub hwR) with hS | hP
    · rw [hS4_eq, mem_insert, mem_singleton] at hS
      rcases hS with rfl | rfl
      · exact absurd rfl hw6
      · simp
    · rw [hP'_eq, mem_insert, mem_singleton] at hP; rcases hP with rfl | rfl <;> simp
  have h6_deg4 : 4 ≤ H.degree u₆ := (mem_filter.mp (hS4_eq ▸ by simp : u₆ ∈ S4)).2
  have hcard3 : #({u₄, u₅, u₇} : Finset (Fin 7)) ≤ 3 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ (card_insert_le _ _))
  have hle : #(H.incEdges u₆) ≤ 3 := (card_le_card hinc6_sub).trans (card_image_le.trans (by
    rw [card_powersetCard]; exact (Nat.choose_le_choose 2 hcard3).trans (by decide)))
  rw [← degree_def] at hle; omega

/-- **Lemma 3.3**: in a Berge-$K_4$-saturated $3$-graph `H` on `Fin n` with `7 ≤ n` and
`#H.edges ≤ n`, `2 ≤ H.minDegree`. -/
theorem lem2_delta_ge_two_of_card_edges_le {n : ℕ} [NeZero n] (hn : 7 ≤ n)
    {H : UniformHypergraph 3 (Fin n)} (hsat : H.IsBergeSaturated bergeK4Graph)
    (hEdges : #H.edges ≤ n) : 2 ≤ H.minDegree :=
  le_minDegree_of_forall_le_degree (degree_ge_two_of_card_edges_le hn hsat hEdges)

end MinDegree

end Papers.arxiv_2601_18455
