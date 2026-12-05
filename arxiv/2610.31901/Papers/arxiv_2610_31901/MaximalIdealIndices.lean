module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trung Chau, Tai Huy Ha, Thanh Vu,
   "Associated primes and v-numbers of integral closures of powers of edge ideals",
   arXiv:2610.31901, https://arxiv.org/abs/2610.31901. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_31901.GLHall
public import Papers.arxiv_2610_31901.GLOrdinaryLower

import Mathlib.Data.Finset.Card

/-!
# Integral-Closure Maximal-Ideal Index of `G_L` and Arbitrary Index Gaps (`arXiv:2610.31901`)

This module computes the exact integral-closure maximal-ideal appearance index
`\iota_{\mathrm{int}}(G_L) = \lceil (L + 6) / 2 \rceil` for `L ≥ 3` (`lem_int_GL`), and proves
`thm_counterexample`: for every
`r ≥ 1`, there exists a finite simple graph `G` with
`ordinaryMaximalIndex G = integralMaximalIndex G + r`, from Section 3 of Chau–Hà–Vu (*Associated
primes and v-numbers of integral closures of powers of edge ideals*, `arXiv:2610.31901`).

## Main declarations

- `lem_int_GL`: for `L ≥ 3`,
  `integralMaximalIndex (graphGL L) = (L + 7) / 2`.
- `thm_counterexample`: for every `r ≥ 1`, there exists a finite
  simple graph `G` with `ordinaryMaximalIndex G = integralMaximalIndex G + r`.

## Source correspondence

Formalizes Section 3 (`VnumberIntegralClosures.tex:526-576`) of
`VnumberIntegralClosures.tex` (`arXiv:2610.31901`):
- `\label{lem:int_GL}` (`526-561`): `lem_int_GL`.
- `\label{thm:counterexample}` (`563-576`): `thm_counterexample`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_31901

open MvPolynomial SimpleGraph

/-! ### 1. Integral-Closure Maximal-Ideal Index of `G_L` -/

section IntegralIndexGL

private def glCoordM (L : ℕ) : GLVert L → ℕ
  | .leftOuter _ => 0
  | .path i => i.1
  | .rightOuter _ => L

private lemma glCoordM_le_L {L : ℕ} (v : GLVert L) : glCoordM L v ≤ L := by
  cases v <;> simp [glCoordM]; omega

private lemma subsetDegree_inter_support {V : Type*} [Finite V] (a : V →₀ ℕ) (X : Set V) :
    subsetDegree a X = subsetDegree a (X ∩ (a.support : Set V)) := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  rw [subsetDegree_eq_sum, subsetDegree_eq_sum]
  symm
  refine Finset.sum_subset (fun v hv ↦ ?_) (fun v hv hn ↦ ?_)
  · rw [Finset.mem_filter] at hv ⊢; exact ⟨hv.1, hv.2.1⟩
  · rw [Finset.mem_filter] at hv hn
    by_contra h0
    exact hn ⟨hv.1, hv.2, Finsupp.mem_support_iff.mpr h0⟩

private lemma lem_int_GL_upper {k : Type*} [Field k] {L : ℕ} (hL : 3 ≤ L) :
    idealOfVars (GLVert L) k ∈ associatedPrimes (MvPolynomial (GLVert L) k)
      (MvPolynomial (GLVert L) k ⧸
        ((graphGL L).edgeIdeal k ^ ((L + 7) / 2)).integralClosureIdeal) := by
  classical
  by_cases hLev : Even L
  · have hcard : Nat.card (GLVert L) + 1 = 2 * ((L + 7) / 2) := by
      rw [natCard_glVert]
      obtain ⟨m, rfl⟩ := hLev
      omega
    exact lem_stricthall hcard fun U hUne hUind ↦ (lem_GLhall (by omega) hUne hUind).1
  · have hLodd : Odd L := Nat.not_even_iff_odd.mp hLev
    let a : GLVert L →₀ ℕ := Finsupp.single (.path 0) 1 + ∑ v : GLVert L, Finsupp.single v 1
    have ha_apply : ∀ v : GLVert L, a v = if v = .path 0 then 2 else 1 := fun v ↦ by
      have hsum : (∑ u : GLVert L, (Finsupp.single u 1 : GLVert L →₀ ℕ)) v = 1 := by
        rw [finsupp_sum_apply_eq, Finset.sum_eq_single v (fun _ _ huv ↦ by simp [huv])
          (fun h ↦ False.elim (h (Finset.mem_univ _)))]
        simp
      rw [Finsupp.add_apply, hsum]
      by_cases hv : v = .path 0
      · subst hv; simp
      · simp [hv]
    have ha_deg : a.degree + 1 = 2 * ((L + 7) / 2) := by
      rw [Finsupp.degree_eq_sum]
      have hsum : ∑ v : GLVert L, a v = Fintype.card (GLVert L) + 1 := by
        have hsplit : ∑ v : GLVert L, a v =
            ∑ v : GLVert L, (1 + if v = .path 0 then 1 else 0) :=
          Finset.sum_congr rfl fun v _ ↦ by rw [ha_apply v]; split_ifs <;> omega
        rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
          Finset.card_univ, Finset.sum_eq_single (.path 0) (fun _ _ hv ↦ by simp [hv])
            (fun h ↦ False.elim (h (Finset.mem_univ _)))]
        simp
      rw [hsum, card_glVert]
      obtain ⟨m, rfl⟩ := hLodd
      omega
    have ha_sub : ∀ X : Set (GLVert L),
        subsetDegree a X = X.ncard + if GLVert.path 0 ∈ X then 1 else 0 := fun X ↦ by
      rw [subsetDegree_eq_sum, Set.ncard_eq_toFinset_card']
      let Xf := Finset.univ.filter (· ∈ X)
      have hXf : X.toFinset = Xf := by ext x; simp [Xf]
      rw [hXf]
      have hsum_eq : ∑ v ∈ Xf, a v = ∑ v ∈ Xf, (1 + if v = .path 0 then 1 else 0) :=
        Finset.sum_congr rfl fun v _ ↦ by rw [ha_apply v]; split_ifs <;> omega
      rw [hsum_eq, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1
      by_cases h0X : GLVert.path 0 ∈ X
      · have h0Xf : GLVert.path (L := L) 0 ∈ Xf :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0X⟩
        simp only [h0X, ↓reduceIte]
        rw [Finset.sum_eq_single (.path 0) (fun _ _ hv ↦ by simp [hv])
          (fun h ↦ False.elim (h h0Xf))]
        simp
      · simp only [h0X, ↓reduceIte]
        rw [Finset.sum_eq_zero]
        intro v hv
        have hne : v ≠ .path 0 := fun h ↦ h0X (h ▸ (Finset.mem_filter.mp hv).2)
        simp [hne]
    have hHall : ∀ U : Set (GLVert L), U.Nonempty → (graphGL L).IsIndepSet U →
        subsetDegree a U + 1 ≤ subsetDegree a ((graphGL L).setNeighborSet U) := by
      intro U hUne hUind
      have hgl := lem_GLhall (by omega : 1 ≤ L) hUne hUind
      rw [ha_sub U, ha_sub ((graphGL L).setNeighborSet U)]
      by_cases h0U : GLVert.path 0 ∈ U
      · have h0N : GLVert.path 0 ∉ (graphGL L).setNeighborSet U :=
          (Set.disjoint_left.mp hUind.disjoint_setNeighborSet) h0U
        have h2 := hgl.2 h0U
        simp only [h0U, h0N, ↓reduceIte]
        omega
      · have h1 := hgl.1
        simp only [h0U, ↓reduceIte, add_zero]
        split_ifs <;> omega
    exact mem_associatedPrimes_of_colon_eq_gl ((lem_capacity).mpr ⟨ha_deg, hHall⟩)

private lemma dom_of_weighted_hall {V : Type*} [Finite V] {G : SimpleGraph V} {a : V →₀ ℕ}
    (hHall : ∀ U : Set V, U.Nonempty → G.IsIndepSet U →
      subsetDegree a U + 1 ≤ subsetDegree a (G.setNeighborSet U))
    (w : V) : ∃ u ∈ a.support, G.Adj w u := by
  classical
  have h1 := hHall {w} ⟨w, rfl⟩ (Set.pairwise_singleton _ _)
  rw [subsetDegree_inter_support a {w},
    subsetDegree_inter_support a (G.setNeighborSet {w})] at h1
  have hne : (G.setNeighborSet {w} ∩ (a.support : Set V)).Nonempty := by
    by_contra! hemp
    have h0 : subsetDegree a (G.setNeighborSet {w} ∩ (a.support : Set V)) = 0 := by
      rw [hemp, subsetDegree_empty]
    omega
  obtain ⟨u, huN, hu⟩ := hne
  obtain ⟨w', hw', had⟩ := (G.mem_setNeighborSet {w} u).mp huN
  have hww : w' = w := Set.mem_singleton_iff.mp hw'
  exact ⟨u, Finset.mem_coe.mp hu, hww ▸ had⟩

private lemma comp_not_isBipartite_hall {L : ℕ} {a : GLVert L →₀ ℕ}
    (hHall : ∀ U : Set (GLVert L), U.Nonempty → (graphGL L).IsIndepSet U →
      subsetDegree a U + 1 ≤ subsetDegree a ((graphGL L).setNeighborSet U))
    (hdom : ∀ w : GLVert L, ∃ u ∈ a.support, (graphGL L).Adj w u)
    (C : ((graphGL L).induce (a.support : Set (GLVert L))).ConnectedComponent)
    (CV : Finset (GLVert L))
    (hCV : ∀ v : GLVert L, v ∈ CV ↔ ∃ hv : v ∈ (a.support : Set (GLVert L)),
      ((graphGL L).induce (a.support : Set (GLVert L))).connectedComponentMk ⟨v, hv⟩ = C) :
    ¬ ((graphGL L).induce (CV : Set (GLVert L))).IsBipartite := by
  let G_U := (graphGL L).induce (a.support : Set (GLVert L))
  intro hbip
  obtain ⟨A, B, hAB⟩ := hbip.exists_isBipartiteWith
  let A' : Set (GLVert L) := Subtype.val '' A
  let B' : Set (GLVert L) := Subtype.val '' B
  have hA'_ne : A'.Nonempty := by
    obtain ⟨⟨v, hv⟩, hCv⟩ := C.nonempty_supp
    have hvCV : v ∈ CV := (hCV v).mpr ⟨hv, (ConnectedComponent.mem_supp_iff C ⟨v, hv⟩).mp hCv⟩
    obtain ⟨u, hu, hadj⟩ := hdom v
    have hu_supp : u ∈ (a.support : Set (GLVert L)) := Finset.mem_coe.mpr hu
    have hGu : G_U.Adj ⟨v, hv⟩ ⟨u, hu_supp⟩ := hadj
    have huCV : u ∈ CV := (hCV u).mpr ⟨hu_supp,
      (ConnectedComponent.eq.mpr (Adj.reachable hGu)).symm.trans
        ((ConnectedComponent.mem_supp_iff C ⟨v, hv⟩).mp hCv)⟩
    have hv_ind : ((graphGL L).induce (CV : Set (GLVert L))).Adj
        ⟨v, Finset.mem_coe.mpr hvCV⟩ ⟨u, Finset.mem_coe.mpr huCV⟩ :=
      SimpleGraph.induce_adj.mpr hadj
    rcases hAB.mem_of_adj hv_ind with ⟨hvA, _⟩ | ⟨_, huA⟩
    · exact ⟨v, _, hvA, rfl⟩
    · exact ⟨u, _, huA, rfl⟩
  have hB'_ne : B'.Nonempty := by
    obtain ⟨⟨v, hv⟩, hCv⟩ := C.nonempty_supp
    have hvCV : v ∈ CV := (hCV v).mpr ⟨hv, (ConnectedComponent.mem_supp_iff C ⟨v, hv⟩).mp hCv⟩
    obtain ⟨u, hu, hadj⟩ := hdom v
    have hu_supp : u ∈ (a.support : Set (GLVert L)) := Finset.mem_coe.mpr hu
    have hGu : G_U.Adj ⟨v, hv⟩ ⟨u, hu_supp⟩ := hadj
    have huCV : u ∈ CV := (hCV u).mpr ⟨hu_supp,
      (ConnectedComponent.eq.mpr (Adj.reachable hGu)).symm.trans
        ((ConnectedComponent.mem_supp_iff C ⟨v, hv⟩).mp hCv)⟩
    have hv_ind : ((graphGL L).induce (CV : Set (GLVert L))).Adj
        ⟨v, Finset.mem_coe.mpr hvCV⟩ ⟨u, Finset.mem_coe.mpr huCV⟩ :=
      SimpleGraph.induce_adj.mpr hadj
    rcases hAB.mem_of_adj hv_ind with ⟨_, huB⟩ | ⟨hvB, _⟩
    · exact ⟨u, _, huB, rfl⟩
    · exact ⟨v, _, hvB, rfl⟩
  have hA'_ind : (graphGL L).IsIndepSet A' := by
    rintro x ⟨⟨x', hx'⟩, hxA, rfl⟩ y ⟨⟨y', hy'⟩, hyA, rfl⟩ _ hadj
    have hxy_ind : ((graphGL L).induce (CV : Set (GLVert L))).Adj
        ⟨x', hx'⟩ ⟨y', hy'⟩ := SimpleGraph.induce_adj.mpr hadj
    rcases hAB.mem_of_adj hxy_ind with ⟨_, hyB⟩ | ⟨hxB, _⟩
    · exact Set.disjoint_left.mp hAB.disjoint hyA hyB
    · exact Set.disjoint_left.mp hAB.disjoint hxA hxB
  have hB'_ind : (graphGL L).IsIndepSet B' := by
    rintro x ⟨⟨x', hx'⟩, hxB, rfl⟩ y ⟨⟨y', hy'⟩, hyB, rfl⟩ _ hadj
    have hxy_ind : ((graphGL L).induce (CV : Set (GLVert L))).Adj
        ⟨x', hx'⟩ ⟨y', hy'⟩ := SimpleGraph.induce_adj.mpr hadj
    rcases hAB.mem_of_adj hxy_ind with ⟨hxA, _⟩ | ⟨_, hyA⟩
    · exact Set.disjoint_left.mp hAB.disjoint hxA hxB
    · exact Set.disjoint_left.mp hAB.disjoint hyA hyB
  have hNA : (graphGL L).setNeighborSet A' ∩ (a.support : Set (GLVert L)) ⊆ B' := by
    rintro v ⟨hvN, hv_supp⟩
    obtain ⟨u, ⟨⟨u', hu'⟩, huA, rfl⟩, hadj⟩ := ((graphGL L).mem_setNeighborSet A' v).mp hvN
    obtain ⟨hu_supp, hCu⟩ := (hCV u').mp (Finset.mem_coe.mp hu')
    have hGu : G_U.Adj ⟨u', hu_supp⟩ ⟨v, hv_supp⟩ := hadj
    have hvCV : v ∈ CV := (hCV v).mpr ⟨hv_supp,
      (ConnectedComponent.eq.mpr (Adj.reachable hGu)).symm.trans hCu⟩
    have huv_ind : ((graphGL L).induce (CV : Set (GLVert L))).Adj
        ⟨u', hu'⟩ ⟨v, Finset.mem_coe.mpr hvCV⟩ := SimpleGraph.induce_adj.mpr hadj
    rcases hAB.mem_of_adj huv_ind with ⟨_, hvB⟩ | ⟨huB, _⟩
    · exact ⟨_, hvB, rfl⟩
    · exact False.elim (Set.disjoint_left.mp hAB.disjoint huA huB)
  have hNB : (graphGL L).setNeighborSet B' ∩ (a.support : Set (GLVert L)) ⊆ A' := by
    rintro v ⟨hvN, hv_supp⟩
    obtain ⟨u, ⟨⟨u', hu'⟩, huB, rfl⟩, hadj⟩ := ((graphGL L).mem_setNeighborSet B' v).mp hvN
    obtain ⟨hu_supp, hCu⟩ := (hCV u').mp (Finset.mem_coe.mp hu')
    have hGu : G_U.Adj ⟨u', hu_supp⟩ ⟨v, hv_supp⟩ := hadj
    have hvCV : v ∈ CV := (hCV v).mpr ⟨hv_supp,
      (ConnectedComponent.eq.mpr (Adj.reachable hGu)).symm.trans hCu⟩
    have huv_ind : ((graphGL L).induce (CV : Set (GLVert L))).Adj
        ⟨u', hu'⟩ ⟨v, Finset.mem_coe.mpr hvCV⟩ := SimpleGraph.induce_adj.mpr hadj
    rcases hAB.mem_of_adj huv_ind with ⟨huA, _⟩ | ⟨_, hvA⟩
    · exact False.elim (Set.disjoint_left.mp hAB.disjoint huA huB)
    · exact ⟨_, hvA, rfl⟩
  have h1 := hHall A' hA'_ne hA'_ind
  have h2 := hHall B' hB'_ne hB'_ind
  rw [subsetDegree_inter_support a ((graphGL L).setNeighborSet A')] at h1
  rw [subsetDegree_inter_support a ((graphGL L).setNeighborSet B')] at h2
  have h1' := h1.trans (subsetDegree_mono a hNA)
  have h2' := h2.trans (subsetDegree_mono a hNB)
  omega

private lemma left_comp_weight_ge {L : ℕ} {a : GLVert L →₀ ℕ}
    (hHall : ∀ U : Set (GLVert L), U.Nonempty → (graphGL L).IsIndepSet U →
      subsetDegree a U + 1 ≤ subsetDegree a ((graphGL L).setNeighborSet U))
    {CV : Finset (GLVert L)} (hCV_sub : CV ⊆ a.support)
    (hCV_closed : ∀ u ∈ CV, ∀ v ∈ a.support, (graphGL L).Adj u v → v ∈ CV)
    (hconn : ((graphGL L).induce (CV : Set (GLVert L))).Connected)
    (h0 : GLVert.path 0 ∈ CV) (hL0 : GLVert.leftOuter 0 ∈ CV) (hL1 : GLVert.leftOuter 1 ∈ CV)
    (p : ℕ) (hpL : p ≤ L) (hp_mem : GLVert.path ⟨p, by omega⟩ ∈ CV)
    (hp_max : ∀ v ∈ CV, glCoordM L v ≤ p)
    (hnoR : ∀ j : Fin 2, GLVert.rightOuter j ∉ CV) :
    2 * p + 3 ≤ ∑ v ∈ CV, a v := by
  classical
  have hpath_mem : ∀ k : ℕ, (hk : k ≤ p) → GLVert.path ⟨k, by omega⟩ ∈ CV := fun k hk ↦ by
    obtain ⟨_, hmem⟩ := graphGL_induce_path_mem_of_le hconn h0 hp_mem k
      (by simp only [glCoord_path]; exact hk)
    exact Finset.mem_coe.mp hmem
  have ha_ge1 : ∀ v ∈ CV, 1 ≤ a v := fun v hv ↦
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (hCV_sub hv))
  let P : Finset (GLVert L) :=
    (Finset.range (p + 1)).attach.image fun k ↦ GLVert.path ⟨k.1, by
      have hk := Finset.mem_range.mp k.2; omega⟩
  have hP_sub : insert (.leftOuter 0) (insert (.leftOuter 1) P) ⊆ CV := by
    refine Finset.insert_subset_iff.mpr ⟨hL0, Finset.insert_subset_iff.mpr ⟨hL1, ?_⟩⟩
    intro v hv
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv
    exact hpath_mem k.1 (by have := Finset.mem_range.mp k.2; omega)
  have hL0_nP : GLVert.leftOuter (L := L) 0 ∉ P := fun h ↦ by
    obtain ⟨k, _, heq⟩ := Finset.mem_image.mp h; cases heq
  have hL1_nP : GLVert.leftOuter (L := L) 1 ∉ P := fun h ↦ by
    obtain ⟨k, _, heq⟩ := Finset.mem_image.mp h; cases heq
  have hsum_ge : a (.leftOuter 0) + a (.leftOuter 1) +
      (∑ k ∈ Finset.range (p + 1), if hk : k ≤ p then a (.path ⟨k, by omega⟩) else 0) ≤
      ∑ v ∈ CV, a v := by
    have hP_eq : ∑ v ∈ P, a v =
        ∑ k ∈ Finset.range (p + 1), if hk : k ≤ p then a (.path ⟨k, by omega⟩) else 0 := by
      have hinj : Function.Injective (fun k : {x // x ∈ Finset.range (p + 1)} ↦
          GLVert.path (L := L) ⟨k.1, by have hk := Finset.mem_range.mp k.2; omega⟩) :=
        fun k₁ k₂ h ↦ Subtype.ext (congrArg Fin.val (GLVert.path.inj h))
      rw [Finset.sum_image (fun k₁ _ k₂ _ h ↦ hinj h), ← Finset.sum_attach (Finset.range (p + 1))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk : k.1 ≤ p := by have := Finset.mem_range.mp k.2; omega
      simp [hk]
    have hsplit := Finset.sum_le_sum_of_subset (f := a) hP_sub
    rw [Finset.sum_insert (by simp [hL0_nP]), Finset.sum_insert hL1_nP,
      hP_eq, ← add_assoc] at hsplit
    exact hsplit
  rcases Nat.eq_zero_or_pos p with rfl | hp_pos
  · have h1 := ha_ge1 _ hL0
    have h2 := ha_ge1 _ hL1
    have h3 := ha_ge1 _ h0
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, le_refl,
      ↓reduceDIte] at hsum_ge
    have h0eq : (⟨0, by omega⟩ : Fin (L + 1)) = 0 := rfl
    rw [h0eq] at hsum_ge
    omega
  · let b : ℕ → ℤ := fun i ↦
      ∑ k ∈ Finset.Ico i (p + 1), (-1 : ℤ) ^ (k - i) *
        if hk : k ≤ p then (a (.path ⟨k, by omega⟩) : ℤ) else 0
    have hb_ge1 : ∀ i : ℕ, i ≤ p → (1 : ℤ) ≤ b i := fun i hi ↦ by
      rcases eq_or_lt_of_le hi with hi_eq | hilt
      · have hIcc : Finset.Ico i (p + 1) = {p} := by rw [hi_eq, Nat.Ico_succ_singleton]
        dsimp only [b]
        rw [hIcc, Finset.sum_singleton, hi_eq, Nat.sub_self, pow_zero, one_mul]
        simp only [le_refl, ↓reduceDIte]
        exact_mod_cast ha_ge1 _ hp_mem
      · let OddK := (Finset.Ico i (p + 1)).filter fun k ↦ Odd (k - i)
        let EvenK := (Finset.Ico i (p + 1)).filter fun k ↦ Even (k - i)
        let Oi : Set (GLVert L) :=
          {v | ∃ k : ℕ, ∃ (hk : k ∈ OddK), v = .path ⟨k, by
            have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1).2; omega⟩}
        let Ei : Set (GLVert L) :=
          {v | ∃ k : ℕ, ∃ (hk : k ∈ EvenK), v = .path ⟨k, by
            have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1).2; omega⟩}
        have hOi_ne : Oi.Nonempty := by
          have hi1 : i + 1 ∈ OddK := Finset.mem_filter.mpr
            ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ⟨0, by omega⟩⟩
          exact ⟨_, i + 1, hi1, rfl⟩
        have hOi_ind : (graphGL L).IsIndepSet Oi := by
          rintro _ ⟨k₁, hk₁, rfl⟩ _ ⟨k₂, hk₂, rfl⟩ _ hadj
          rw [graphGL_adj_path_path] at hadj
          obtain ⟨r₁, hr₁⟩ := (Finset.mem_filter.mp hk₁).2
          obtain ⟨r₂, hr₂⟩ := (Finset.mem_filter.mp hk₂).2
          have hi1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk₁).1).1
          have hi2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk₂).1).1
          dsimp only at hadj
          omega
        have hNOi : (graphGL L).setNeighborSet Oi ∩ (a.support : Set (GLVert L)) ⊆ Ei := by
          rintro v ⟨hvN, hv_supp⟩
          obtain ⟨u, ⟨k, hk, rfl⟩, hadj⟩ := ((graphGL L).mem_setNeighborSet Oi v).mp hvN
          have hkI := (Finset.mem_filter.mp hk).1
          have hkOdd := (Finset.mem_filter.mp hk).2
          have hk_ge : i + 1 ≤ k := by
            have h1 := (Finset.mem_Ico.mp hkI).1
            obtain ⟨r, hr⟩ := hkOdd
            omega
          have hk_le : k ≤ p := by have := (Finset.mem_Ico.mp hkI).2; omega
          have huCV : GLVert.path ⟨k, by omega⟩ ∈ CV := hpath_mem k hk_le
          have hvCV : v ∈ CV := hCV_closed _ huCV v (Finset.mem_coe.mp hv_supp) hadj
          rcases v with s | q | q
          · rw [graphGL_adj_path_path] at hadj
            dsimp only at hadj
            have hs_le : s.1 ≤ p := by simpa [glCoordM] using hp_max _ hvCV
            have hs_ev : Even (s.1 - i) := by
              obtain ⟨r, hr⟩ := hkOdd
              rcases hadj with h | h <;> exact ⟨(s.1 - i) / 2, by omega⟩
            have hs_in : s.1 ∈ EvenK := Finset.mem_filter.mpr
              ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hs_ev⟩
            exact ⟨s.1, hs_in, congrArg GLVert.path (Fin.ext rfl)⟩
          · rw [graphGL_adj_path_leftOuter] at hadj; dsimp only at hadj; omega
          · exact False.elim (hnoR q hvCV)
        have hsum_O : subsetDegree a Oi =
            ∑ k ∈ OddK, if hk : k ≤ p then a (.path ⟨k, by omega⟩) else 0 := by
          rw [subsetDegree_eq_sum]
          let Of : Finset (GLVert L) :=
            OddK.attach.image fun k ↦ GLVert.path ⟨k.1, by
              have := (Finset.mem_Ico.mp (Finset.mem_filter.mp k.2).1).2; omega⟩
          have hOf_eq : Finset.univ.filter (· ∈ Oi) = Of := by
            ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Of, Finset.mem_image,
              Finset.mem_attach, Subtype.exists, Oi]
            exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨k, hk, h.symm⟩, fun ⟨k, hk, h⟩ ↦ ⟨k, hk, h.symm⟩⟩
          have hinj : Function.Injective (fun k : {x // x ∈ OddK} ↦
              GLVert.path (L := L) ⟨k.1, by
                have := (Finset.mem_Ico.mp (Finset.mem_filter.mp k.2).1).2; omega⟩) :=
            fun k₁ k₂ h ↦ Subtype.ext (congrArg Fin.val (GLVert.path.inj h))
          rw [hOf_eq, Finset.sum_image (fun k₁ _ k₂ _ h ↦ hinj h), ← Finset.sum_attach OddK]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hk_le : k.1 ≤ p := by
            have := (Finset.mem_Ico.mp (Finset.mem_filter.mp k.2).1).2; omega
          simp [hk_le]
        have hsum_E : subsetDegree a Ei =
            ∑ k ∈ EvenK, if hk : k ≤ p then a (.path ⟨k, by omega⟩) else 0 := by
          rw [subsetDegree_eq_sum]
          let Ef : Finset (GLVert L) :=
            EvenK.attach.image fun k ↦ GLVert.path ⟨k.1, by
              have := (Finset.mem_Ico.mp (Finset.mem_filter.mp k.2).1).2; omega⟩
          have hEf_eq : Finset.univ.filter (· ∈ Ei) = Ef := by
            ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Ef, Finset.mem_image,
              Finset.mem_attach, Subtype.exists, Ei]
            exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨k, hk, h.symm⟩, fun ⟨k, hk, h⟩ ↦ ⟨k, hk, h.symm⟩⟩
          have hinj : Function.Injective (fun k : {x // x ∈ EvenK} ↦
              GLVert.path (L := L) ⟨k.1, by
                have := (Finset.mem_Ico.mp (Finset.mem_filter.mp k.2).1).2; omega⟩) :=
            fun k₁ k₂ h ↦ Subtype.ext (congrArg Fin.val (GLVert.path.inj h))
          rw [hEf_eq, Finset.sum_image (fun k₁ _ k₂ _ h ↦ hinj h), ← Finset.sum_attach EvenK]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hk_le : k.1 ≤ p := by
            have := (Finset.mem_Ico.mp (Finset.mem_filter.mp k.2).1).2; omega
          simp [hk_le]
        have hHall_i := hHall Oi hOi_ne hOi_ind
        rw [subsetDegree_inter_support a ((graphGL L).setNeighborSet Oi)] at hHall_i
        have hEO_nat : subsetDegree a Oi + 1 ≤ subsetDegree a Ei :=
          hHall_i.trans (subsetDegree_mono a hNOi)
        have hdisjK : Disjoint EvenK OddK := Finset.disjoint_left.mpr fun k h1 h2 ↦
          (Nat.not_odd_iff_even.mpr (Finset.mem_filter.mp h1).2) (Finset.mem_filter.mp h2).2
        have hunionK : EvenK ∪ OddK = Finset.Ico i (p + 1) := by
          ext k; simp only [EvenK, OddK, Finset.mem_union, Finset.mem_filter]
          refine ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun h ↦ ?_⟩
          rcases Nat.even_or_odd (k - i) with hev | hodd
          · exact Or.inl ⟨h, hev⟩
          · exact Or.inr ⟨h, hodd⟩
        have hb_eq : b i = (subsetDegree a Ei : ℤ) - (subsetDegree a Oi : ℤ) := by
          rw [hsum_E, hsum_O]
          dsimp only [b]
          rw [← hunionK, Finset.sum_union hdisjK]
          push_cast
          have h1 : ∑ k ∈ EvenK, (-1 : ℤ) ^ (k - i) *
              (if hk : k ≤ p then (a (.path ⟨k, by omega⟩) : ℤ) else 0) =
              ∑ k ∈ EvenK, ↑(if hk : k ≤ p then a (.path ⟨k, by omega⟩) else 0) :=
            Finset.sum_congr rfl fun k hk ↦ by
              rw [Even.neg_one_pow (Finset.mem_filter.mp hk).2, one_mul]
              split_ifs <;> rfl
          have h2 : ∑ k ∈ OddK, (-1 : ℤ) ^ (k - i) *
              (if hk : k ≤ p then (a (.path ⟨k, by omega⟩) : ℤ) else 0) =
              - ∑ k ∈ OddK, ↑(if hk : k ≤ p then a (.path ⟨k, by omega⟩) else 0) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [Odd.neg_one_pow (Finset.mem_filter.mp hk).2, neg_one_mul]
            split_ifs <;> simp
          rw [h1, h2, sub_eq_add_neg]
        omega
    have hb_step : ∀ (i : ℕ) (hi : i < p),
        b i + b (i + 1) = (a (.path ⟨i, by omega⟩) : ℤ) := by
      intro i hi
      dsimp only [b]
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : i < p + 1)]
      have hfirst : (-1 : ℤ) ^ (i - i) *
          (if hk : i ≤ p then (a (.path ⟨i, by omega⟩) : ℤ) else 0) =
          (a (.path ⟨i, by omega⟩) : ℤ) := by
        simp [show i ≤ p by omega]
      rw [hfirst, add_assoc]
      have hrest : ∑ k ∈ Finset.Ico (i + 1) (p + 1), (-1 : ℤ) ^ (k - i) *
            (if hk : k ≤ p then (a (.path ⟨k, by omega⟩) : ℤ) else 0) +
          ∑ k ∈ Finset.Ico (i + 1) (p + 1), (-1 : ℤ) ^ (k - (i + 1)) *
            (if hk : k ≤ p then (a (.path ⟨k, by omega⟩) : ℤ) else 0) = 0 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero fun k hk ↦ by
          have hk1 := (Finset.mem_Ico.mp hk).1
          have hpow : k - i = k - (i + 1) + 1 := by omega
          rw [hpow, pow_succ]
          ring
      linarith
    have ha_path_sum : 2 * p + 1 ≤
        ∑ k ∈ Finset.range (p + 1), if hk : k ≤ p then a (.path ⟨k, by omega⟩) else 0 := by
      rw [Finset.sum_range_succ]
      simp only [le_refl, ↓reduceDIte]
      have hlt_sum : (∑ _k ∈ Finset.range p, 2) ≤
          ∑ k ∈ Finset.range p, if hk : k ≤ p then a (.path ⟨k, by omega⟩) else 0 :=
        Finset.sum_le_sum fun k hk ↦ by
          have hkp := Finset.mem_range.mp hk
          simp only [hkp.le, ↓reduceDIte]
          have h1 := hb_ge1 k hkp.le
          have h2 := hb_ge1 (k + 1) hkp
          have h3 := hb_step k hkp
          omega
      have hp1 : 1 ≤ a (.path ⟨p, by omega⟩) := ha_ge1 _ hp_mem
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hlt_sum
      omega
    have hL01 := ha_ge1 _ hL0
    have hL11 := ha_ge1 _ hL1
    omega

private lemma right_comp_weight_ge {L : ℕ} {a : GLVert L →₀ ℕ}
    (hHall : ∀ U : Set (GLVert L), U.Nonempty → (graphGL L).IsIndepSet U →
      subsetDegree a U + 1 ≤ subsetDegree a ((graphGL L).setNeighborSet U))
    {CV : Finset (GLVert L)} (hCV_sub : CV ⊆ a.support)
    (hCV_closed : ∀ u ∈ CV, ∀ v ∈ a.support, (graphGL L).Adj u v → v ∈ CV)
    (hconn : ((graphGL L).induce (CV : Set (GLVert L))).Connected)
    (hLmem : GLVert.path ⟨L, Nat.lt_succ_self L⟩ ∈ CV)
    (hR0 : GLVert.rightOuter 0 ∈ CV) (hR1 : GLVert.rightOuter 1 ∈ CV)
    (q : ℕ) (hqL : q ≤ L) (hq_mem : GLVert.path ⟨q, by omega⟩ ∈ CV)
    (hq_min : ∀ v ∈ CV, q ≤ glCoordM L v)
    (hnoL : ∀ j : Fin 2, GLVert.leftOuter j ∉ CV) :
    2 * (L - q) + 3 ≤ ∑ v ∈ CV, a v := by
  classical
  have hpath_mem : ∀ k : ℕ, (hk1 : q ≤ k) → (hk2 : k ≤ L) →
      GLVert.path ⟨k, by omega⟩ ∈ CV := fun k hk1 hk2 ↦ by
    obtain ⟨_, hmem⟩ := graphGL_induce_path_mem_of_ge hconn hLmem hq_mem k
      (by simp only [glCoord_path]; exact hk1) hk2
    exact Finset.mem_coe.mp hmem
  have ha_ge1 : ∀ v ∈ CV, 1 ≤ a v := fun v hv ↦
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (hCV_sub hv))
  let d := L - q
  let P : Finset (GLVert L) :=
    (Finset.range (d + 1)).attach.image fun k ↦ GLVert.path ⟨L - k.1, by omega⟩
  have hP_sub : insert (.rightOuter 0) (insert (.rightOuter 1) P) ⊆ CV := by
    refine Finset.insert_subset_iff.mpr ⟨hR0, Finset.insert_subset_iff.mpr ⟨hR1, ?_⟩⟩
    intro v hv
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv
    exact hpath_mem (L - k.1) (by have := Finset.mem_range.mp k.2; omega) (by omega)
  have hR0_nP : GLVert.rightOuter (L := L) 0 ∉ P := fun h ↦ by
    obtain ⟨k, _, heq⟩ := Finset.mem_image.mp h; cases heq
  have hR1_nP : GLVert.rightOuter (L := L) 1 ∉ P := fun h ↦ by
    obtain ⟨k, _, heq⟩ := Finset.mem_image.mp h; cases heq
  have hsum_ge : a (.rightOuter 0) + a (.rightOuter 1) +
      (∑ k ∈ Finset.range (d + 1), if hk : k ≤ d then a (.path ⟨L - k, by omega⟩) else 0) ≤
      ∑ v ∈ CV, a v := by
    have hP_eq : ∑ v ∈ P, a v =
        ∑ k ∈ Finset.range (d + 1), if hk : k ≤ d then a (.path ⟨L - k, by omega⟩) else 0 := by
      have hinj : Function.Injective (fun k : {x // x ∈ Finset.range (d + 1)} ↦
          GLVert.path (L := L) ⟨L - k.1, by omega⟩) := fun k₁ k₂ h ↦ by
        have hk1 := Finset.mem_range.mp k₁.2
        have hk2 := Finset.mem_range.mp k₂.2
        have hv := congrArg Fin.val (GLVert.path.inj h)
        dsimp only at hv
        exact Subtype.ext (by omega)
      rw [Finset.sum_image (fun k₁ _ k₂ _ h ↦ hinj h), ← Finset.sum_attach (Finset.range (d + 1))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk : k.1 ≤ d := by have := Finset.mem_range.mp k.2; omega
      simp [hk]
    have hsplit := Finset.sum_le_sum_of_subset (f := a) hP_sub
    rw [Finset.sum_insert (by simp [hR0_nP]), Finset.sum_insert hR1_nP,
      hP_eq, ← add_assoc] at hsplit
    exact hsplit
  rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
  · have hqL' : q = L := by omega
    have h1 := ha_ge1 _ hR0
    have h2 := ha_ge1 _ hR1
    have h3 := ha_ge1 _ hLmem
    simp only [hd0, Nat.zero_add, Finset.range_one, Finset.sum_singleton, le_refl, ↓reduceDIte,
      Nat.sub_zero] at hsum_ge
    change 2 * d + 3 ≤ _
    rw [hd0]
    omega
  · let b : ℕ → ℤ := fun i ↦
      ∑ k ∈ Finset.Ico i (d + 1), (-1 : ℤ) ^ (k - i) *
        if hk : k ≤ d then (a (.path ⟨L - k, by omega⟩) : ℤ) else 0
    have hb_ge1 : ∀ i : ℕ, i ≤ d → (1 : ℤ) ≤ b i := fun i hi ↦ by
      rcases eq_or_lt_of_le hi with hi_eq | hilt
      · have hIcc : Finset.Ico i (d + 1) = {d} := by rw [hi_eq, Nat.Ico_succ_singleton]
        dsimp only [b]
        rw [hIcc, Finset.sum_singleton, hi_eq, Nat.sub_self, pow_zero, one_mul]
        simp only [le_refl, ↓reduceDIte]
        have hqd : L - d = q := by omega
        have := ha_ge1 _ hq_mem
        have hqeq : GLVert.path (L := L) ⟨L - d, by omega⟩ = GLVert.path ⟨q, by omega⟩ :=
          congrArg GLVert.path (Fin.ext hqd)
        rw [hqeq]
        exact_mod_cast this
      · let OddK := (Finset.Ico i (d + 1)).filter fun k ↦ Odd (k - i)
        let EvenK := (Finset.Ico i (d + 1)).filter fun k ↦ Even (k - i)
        let Oi : Set (GLVert L) :=
          {v | ∃ k : ℕ, ∃ (_hk : k ∈ OddK), v = .path ⟨L - k, by omega⟩}
        let Ei : Set (GLVert L) :=
          {v | ∃ k : ℕ, ∃ (_hk : k ∈ EvenK), v = .path ⟨L - k, by omega⟩}
        have hOi_ne : Oi.Nonempty := by
          have hi1 : i + 1 ∈ OddK := Finset.mem_filter.mpr
            ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ⟨0, by omega⟩⟩
          exact ⟨_, i + 1, hi1, rfl⟩
        have hOi_ind : (graphGL L).IsIndepSet Oi := by
          rintro _ ⟨k₁, hk₁, rfl⟩ _ ⟨k₂, hk₂, rfl⟩ _ hadj
          rw [graphGL_adj_path_path] at hadj
          obtain ⟨r₁, hr₁⟩ := (Finset.mem_filter.mp hk₁).2
          obtain ⟨r₂, hr₂⟩ := (Finset.mem_filter.mp hk₂).2
          have hk1_le : k₁ ≤ d := by
            have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk₁).1).2; omega
          have hk2_le : k₂ ≤ d := by
            have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk₂).1).2; omega
          dsimp only at hadj
          omega
        have hNOi : (graphGL L).setNeighborSet Oi ∩ (a.support : Set (GLVert L)) ⊆ Ei := by
          rintro v ⟨hvN, hv_supp⟩
          obtain ⟨u, ⟨k, hk, rfl⟩, hadj⟩ := ((graphGL L).mem_setNeighborSet Oi v).mp hvN
          have hkI := (Finset.mem_filter.mp hk).1
          have hkOdd := (Finset.mem_filter.mp hk).2
          have hk_ge : i + 1 ≤ k := by
            have h1 := (Finset.mem_Ico.mp hkI).1
            obtain ⟨r, hr⟩ := hkOdd
            omega
          have hk_le : k ≤ d := by have := (Finset.mem_Ico.mp hkI).2; omega
          have huCV : GLVert.path ⟨L - k, by omega⟩ ∈ CV := hpath_mem (L - k) (by omega) (by omega)
          have hvCV : v ∈ CV := hCV_closed _ huCV v (Finset.mem_coe.mp hv_supp) hadj
          rcases v with s | j | j
          · rw [graphGL_adj_path_path] at hadj
            dsimp only at hadj
            have hs_ge : q ≤ s.1 := by simpa [glCoordM] using hq_min _ hvCV
            have hs_ev : Even (L - s.1 - i) := by
              obtain ⟨r, hr⟩ := hkOdd
              rcases hadj with h | h <;> exact ⟨(L - s.1 - i) / 2, by omega⟩
            have hs_in : L - s.1 ∈ EvenK := Finset.mem_filter.mpr
              ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hs_ev⟩
            exact ⟨L - s.1, hs_in,
              congrArg GLVert.path (Fin.ext (by dsimp only; have := s.2; omega))⟩
          · exact False.elim (hnoL j hvCV)
          · rw [graphGL_adj_path_rightOuter] at hadj; dsimp only at hadj; omega
        have hsum_O : subsetDegree a Oi =
            ∑ k ∈ OddK, if hk : k ≤ d then a (.path ⟨L - k, by omega⟩) else 0 := by
          rw [subsetDegree_eq_sum]
          let Of : Finset (GLVert L) :=
            OddK.attach.image fun k ↦ GLVert.path ⟨L - k.1, by omega⟩
          have hOf_eq : Finset.univ.filter (· ∈ Oi) = Of := by
            ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Of, Finset.mem_image,
              Finset.mem_attach, Subtype.exists, Oi]
            exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨k, hk, h.symm⟩, fun ⟨k, hk, h⟩ ↦ ⟨k, hk, h.symm⟩⟩
          have hinj : Function.Injective (fun k : {x // x ∈ OddK} ↦
              GLVert.path (L := L) ⟨L - k.1, by omega⟩) := fun k₁ k₂ h ↦ by
            have hk1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp k₁.2).1).2
            have hk2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp k₂.2).1).2
            have hv := congrArg Fin.val (GLVert.path.inj h)
            dsimp only at hv
            exact Subtype.ext (by omega)
          rw [hOf_eq, Finset.sum_image (fun k₁ _ k₂ _ h ↦ hinj h), ← Finset.sum_attach OddK]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hk_le : k.1 ≤ d := by
            have := (Finset.mem_Ico.mp (Finset.mem_filter.mp k.2).1).2; omega
          simp [hk_le]
        have hsum_E : subsetDegree a Ei =
            ∑ k ∈ EvenK, if hk : k ≤ d then a (.path ⟨L - k, by omega⟩) else 0 := by
          rw [subsetDegree_eq_sum]
          let Ef : Finset (GLVert L) :=
            EvenK.attach.image fun k ↦ GLVert.path ⟨L - k.1, by omega⟩
          have hEf_eq : Finset.univ.filter (· ∈ Ei) = Ef := by
            ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Ef, Finset.mem_image,
              Finset.mem_attach, Subtype.exists, Ei]
            exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨k, hk, h.symm⟩, fun ⟨k, hk, h⟩ ↦ ⟨k, hk, h.symm⟩⟩
          have hinj : Function.Injective (fun k : {x // x ∈ EvenK} ↦
              GLVert.path (L := L) ⟨L - k.1, by omega⟩) := fun k₁ k₂ h ↦ by
            have hk1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp k₁.2).1).2
            have hk2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp k₂.2).1).2
            have hv := congrArg Fin.val (GLVert.path.inj h)
            dsimp only at hv
            exact Subtype.ext (by omega)
          rw [hEf_eq, Finset.sum_image (fun k₁ _ k₂ _ h ↦ hinj h), ← Finset.sum_attach EvenK]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hk_le : k.1 ≤ d := by
            have := (Finset.mem_Ico.mp (Finset.mem_filter.mp k.2).1).2; omega
          simp [hk_le]
        have hHall_i := hHall Oi hOi_ne hOi_ind
        rw [subsetDegree_inter_support a ((graphGL L).setNeighborSet Oi)] at hHall_i
        have hEO_nat : subsetDegree a Oi + 1 ≤ subsetDegree a Ei :=
          hHall_i.trans (subsetDegree_mono a hNOi)
        have hdisjK : Disjoint EvenK OddK := Finset.disjoint_left.mpr fun k h1 h2 ↦
          (Nat.not_odd_iff_even.mpr (Finset.mem_filter.mp h1).2) (Finset.mem_filter.mp h2).2
        have hunionK : EvenK ∪ OddK = Finset.Ico i (d + 1) := by
          ext k; simp only [EvenK, OddK, Finset.mem_union, Finset.mem_filter]
          refine ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun h ↦ ?_⟩
          rcases Nat.even_or_odd (k - i) with hev | hodd
          · exact Or.inl ⟨h, hev⟩
          · exact Or.inr ⟨h, hodd⟩
        have hb_eq : b i = (subsetDegree a Ei : ℤ) - (subsetDegree a Oi : ℤ) := by
          rw [hsum_E, hsum_O]
          dsimp only [b]
          rw [← hunionK, Finset.sum_union hdisjK]
          push_cast
          have h1 : ∑ k ∈ EvenK, (-1 : ℤ) ^ (k - i) *
              (if hk : k ≤ d then (a (.path ⟨L - k, by omega⟩) : ℤ) else 0) =
              ∑ k ∈ EvenK, ↑(if hk : k ≤ d then a (.path ⟨L - k, by omega⟩) else 0) :=
            Finset.sum_congr rfl fun k hk ↦ by
              rw [Even.neg_one_pow (Finset.mem_filter.mp hk).2, one_mul]
              split_ifs <;> rfl
          have h2 : ∑ k ∈ OddK, (-1 : ℤ) ^ (k - i) *
              (if hk : k ≤ d then (a (.path ⟨L - k, by omega⟩) : ℤ) else 0) =
              - ∑ k ∈ OddK, ↑(if hk : k ≤ d then a (.path ⟨L - k, by omega⟩) else 0) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [Odd.neg_one_pow (Finset.mem_filter.mp hk).2, neg_one_mul]
            split_ifs <;> simp
          rw [h1, h2, sub_eq_add_neg]
        omega
    have hb_step : ∀ i : ℕ, i < d → b i + b (i + 1) = (a (.path ⟨L - i, by omega⟩) : ℤ) := by
      intro i hi
      dsimp only [b]
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : i < d + 1)]
      have hfirst : (-1 : ℤ) ^ (i - i) *
          (if hk : i ≤ d then (a (.path ⟨L - i, by omega⟩) : ℤ) else 0) =
          (a (.path ⟨L - i, by omega⟩) : ℤ) := by
        simp [show i ≤ d by omega]
      rw [hfirst, add_assoc]
      have hrest : ∑ k ∈ Finset.Ico (i + 1) (d + 1), (-1 : ℤ) ^ (k - i) *
            (if hk : k ≤ d then (a (.path ⟨L - k, by omega⟩) : ℤ) else 0) +
          ∑ k ∈ Finset.Ico (i + 1) (d + 1), (-1 : ℤ) ^ (k - (i + 1)) *
            (if hk : k ≤ d then (a (.path ⟨L - k, by omega⟩) : ℤ) else 0) = 0 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero fun k hk ↦ by
          have hk1 := (Finset.mem_Ico.mp hk).1
          have hpow : k - i = k - (i + 1) + 1 := by omega
          rw [hpow, pow_succ]
          ring
      linarith
    have ha_path_sum : 2 * d + 1 ≤
        ∑ k ∈ Finset.range (d + 1), if hk : k ≤ d then a (.path ⟨L - k, by omega⟩) else 0 := by
      rw [Finset.sum_range_succ]
      simp only [le_refl, ↓reduceDIte]
      have hlt_sum : (∑ _k ∈ Finset.range d, 2) ≤
          ∑ k ∈ Finset.range d, if hk : k ≤ d then a (.path ⟨L - k, by omega⟩) else 0 :=
        Finset.sum_le_sum fun k hk ↦ by
          have hkd := Finset.mem_range.mp hk
          simp only [hkd.le, ↓reduceDIte]
          have h1 := hb_ge1 k hkd.le
          have h2 := hb_ge1 (k + 1) hkd
          have h3 := hb_step k hkd
          omega
      have hd_eq : GLVert.path (L := L) ⟨L - d, by omega⟩ = GLVert.path ⟨q, by omega⟩ :=
        congrArg GLVert.path (Fin.ext (show L - d = q by omega))
      have hd1 : 1 ≤ a (.path ⟨L - d, by omega⟩) := by rw [hd_eq]; exact ha_ge1 _ hq_mem
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hlt_sum
      omega
    have hR01 := ha_ge1 _ hR0
    have hR11 := ha_ge1 _ hR1
    change 2 * d + 3 ≤ _
    omega

private lemma triangle_weight_ne_four {V : Type*} [Finite V] {G : SimpleGraph V} {a : V →₀ ℕ}
    (hHall : ∀ U : Set V, U.Nonempty → G.IsIndepSet U →
      subsetDegree a U + 1 ≤ subsetDegree a (G.setNeighborSet U))
    {x y z : V} (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x)
    (hxN : ∀ w ∈ a.support, G.Adj x w → w = y ∨ w = z)
    (hyN : ∀ w ∈ a.support, G.Adj y w → w = x ∨ w = z)
    (hzN : ∀ w ∈ a.support, G.Adj z w → w = x ∨ w = y)
    (_hax : 1 ≤ a x) (_hay : 1 ≤ a y) (_haz : 1 ≤ a z) :
    a x + a y + a z ≠ 4 := by
  have hbnd : ∀ p q r : V, G.Adj p q → G.Adj p r →
      (∀ w ∈ a.support, G.Adj p w → w = q ∨ w = r) → q ≠ r → a p + 1 ≤ a q + a r := by
    intro p q r hpq hpr hpN hqr
    have h1 := hHall {p} ⟨p, rfl⟩ (Set.pairwise_singleton _ _)
    rw [subsetDegree_inter_support a (G.setNeighborSet {p})] at h1
    have hsub : G.setNeighborSet {p} ∩ (a.support : Set V) ⊆ {q, r} := by
      rintro w ⟨hwN, hw_supp⟩
      obtain ⟨p', hp', hadj⟩ := (G.mem_setNeighborSet {p} w).mp hwN
      rw [Set.mem_singleton_iff.mp hp'] at hadj
      simpa using hpN w (Finset.mem_coe.mp hw_supp) hadj
    have h2 := h1.trans (subsetDegree_mono a hsub)
    classical
    have _ : Fintype V := Fintype.ofFinite V
    rw [subsetDegree_eq_sum, subsetDegree_eq_sum] at h2
    have hf1 : Finset.univ.filter (· ∈ ({p} : Set V)) = {p} := by ext; simp
    have hf2 : Finset.univ.filter (· ∈ ({q, r} : Set V)) = {q, r} := by ext; simp
    rw [hf1, hf2, Finset.sum_singleton, Finset.sum_pair hqr] at h2
    exact h2
  have hbx := hbnd x y z hxy hzx.symm hxN (G.ne_of_adj hyz)
  have hby := hbnd y x z hxy.symm hyz hyN (G.ne_of_adj hzx).symm
  have hbz := hbnd z x y hzx hyz.symm hzN (G.ne_of_adj hxy)
  omega

private lemma lem_int_GL_lower {k : Type*} [Field k] {L : ℕ} (hL : 3 ≤ L) :
    (L + 7) / 2 ≤ integralMaximalIndex (k := k) (graphGL L) := by
  classical
  refine le_integralMaximalIndex ⟨(L + 7) / 2, by omega, lem_int_GL_upper hL⟩ ?_
  intro s hs hass
  have hmon :=
    (isMonomialIdeal_edgeIdeal (R := k) (graphGL L)).isMonomialIdeal_integralClosureIdeal_pow s
  obtain ⟨a, _, hcol⟩ := hmon.isAssociatedPrime_idealOfVars_iff.mp hass
  obtain ⟨hdeg, hHall⟩ := (lem_capacity (G := graphGL L) (k := k) (t := s) (a := a)).mp hcol
  have hdom := dom_of_weighted_hall hHall
  let G_U := (graphGL L).induce (a.support : Set (GLVert L))
  let CV : G_U.ConnectedComponent → Finset (GLVert L) := fun C ↦
    a.support.filter fun v ↦
      ∃ hv : v ∈ (a.support : Set (GLVert L)), G_U.connectedComponentMk ⟨v, hv⟩ = C
  let Comps : Finset G_U.ConnectedComponent := Finset.univ
  have hCV_sub : ∀ C, CV C ⊆ a.support := fun C ↦ Finset.filter_subset _ _
  have hCV_closed : ∀ C, ∀ u ∈ CV C, ∀ v ∈ a.support, (graphGL L).Adj u v → v ∈ CV C := by
    intro C u hu v hv hadj
    obtain ⟨hu_supp, hCu⟩ := (Finset.mem_filter.mp hu).2
    have hv_supp : v ∈ (a.support : Set (GLVert L)) := Finset.mem_coe.mpr hv
    have hGu : G_U.Adj ⟨u, hu_supp⟩ ⟨v, hv_supp⟩ := hadj
    exact Finset.mem_filter.mpr
      ⟨hv, hv_supp, (ConnectedComponent.eq.mpr (Adj.reachable hGu)).symm.trans hCu⟩
  have hCV_conn : ∀ C, ((graphGL L).induce (CV C : Set (GLVert L))).Connected := fun C ↦ by
    obtain ⟨⟨x₀, hx₀⟩, hCx₀⟩ := C.nonempty_supp
    have hx₀CV : x₀ ∈ CV C := Finset.mem_filter.mpr
      ⟨Finset.mem_coe.mp hx₀, hx₀, (ConnectedComponent.mem_supp_iff C ⟨x₀, hx₀⟩).mp hCx₀⟩
    have _ : Nonempty (CV C : Set (GLVert L)) := ⟨⟨x₀, Finset.mem_coe.mpr hx₀CV⟩⟩
    refine Connected.mk fun u v ↦ ?_
    obtain ⟨hu_supp, hCu⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp u.2)).2
    obtain ⟨hv_supp, hCv⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp v.2)).2
    have hreach : G_U.Reachable ⟨u.1, hu_supp⟩ ⟨v.1, hv_supp⟩ :=
      ConnectedComponent.eq.mp (hCu.trans hCv.symm)
    obtain ⟨w⟩ := hreach
    let hw : ∀ z ∈ w.support, z.1 ∈ CV C := fun z hz ↦ by
      have hz_reach : G_U.Reachable ⟨u.1, hu_supp⟩ z :=
        Walk.reachable (w.takeUntil z hz)
      exact Finset.mem_filter.mpr ⟨Finset.mem_coe.mp z.2, z.2,
        (ConnectedComponent.eq.mpr hz_reach).symm.trans hCu⟩
    have hWalk : ∀ {x y : ↑(a.support : Set (GLVert L))} (w' : G_U.Walk x y)
        (hx : x.1 ∈ CV C) (hsup : ∀ z ∈ w'.support, z.1 ∈ CV C),
        Nonempty (((graphGL L).induce (CV C : Set (GLVert L))).Walk
          ⟨x.1, Finset.mem_coe.mpr hx⟩
          ⟨y.1, Finset.mem_coe.mpr (hsup y w'.end_mem_support)⟩) := by
      intro x y w' hx hsup
      induction w' with
      | nil => exact ⟨Walk.nil⟩
      | @cons a₁ b₁ c₁ hab w'' ih =>
        have hb : b₁.1 ∈ CV C := hsup b₁ (Walk.support_cons _ _ ▸ List.mem_cons_of_mem a₁
          w''.start_mem_support)
        obtain ⟨w_tail⟩ := ih hb fun z hz ↦
          hsup z (Walk.support_cons _ _ ▸ List.mem_cons_of_mem a₁ hz)
        have hab' : (graphGL L).Adj a₁.1 b₁.1 := SimpleGraph.induce_adj.mp hab
        exact ⟨Walk.cons (SimpleGraph.induce_adj.mpr hab') w_tail⟩
    exact hWalk w (Finset.mem_coe.mp u.2) hw
  have hCV_disj : ∀ C₁ C₂, C₁ ≠ C₂ → Disjoint (CV C₁) (CV C₂) := fun C₁ C₂ hne ↦
    Finset.disjoint_left.mpr fun v hv1 hv2 ↦ by
      obtain ⟨hv1', h1⟩ := (Finset.mem_filter.mp hv1).2
      obtain ⟨hv2', h2⟩ := (Finset.mem_filter.mp hv2).2
      exact hne (h1.symm.trans h2)
  have hCV_noEdge : ∀ C₁ C₂, C₁ ≠ C₂ → ∀ u ∈ CV C₁, ∀ v ∈ CV C₂, ¬ (graphGL L).Adj u v :=
    fun C₁ C₂ hne u hu v hv hadj ↦
      Finset.disjoint_left.mp (hCV_disj C₁ C₂ hne) hu
        (hCV_closed C₂ v hv u (hCV_sub C₁ hu) hadj.symm)
  have hCV_tri : ∀ C : G_U.ConnectedComponent,
      (GLVert.path 0 ∈ CV C ∧ GLVert.leftOuter 0 ∈ CV C ∧ GLVert.leftOuter 1 ∈ CV C) ∨
      (GLVert.path ⟨L, Nat.lt_succ_self L⟩ ∈ CV C ∧
        GLVert.rightOuter 0 ∈ CV C ∧ GLVert.rightOuter 1 ∈ CV C) := fun C ↦ by
    have hnb := comp_not_isBipartite_hall hHall hdom C (CV C) fun v ↦
      ⟨fun hv ↦ (Finset.mem_filter.mp hv).2,
       fun ⟨hv, hc⟩ ↦ Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hv, hv, hc⟩⟩
    simpa using exists_triangle_of_not_isBipartite_graphGL_induce hnb
  have hpart : Finset.univ.biUnion CV = a.support := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, CV, Finset.mem_filter]
    exact ⟨fun ⟨_, hv, _⟩ ↦ hv, fun hv ↦ ⟨G_U.connectedComponentMk ⟨v, hv⟩, hv, hv, rfl⟩⟩
  have hdeg_eq : a.degree = ∑ C : G_U.ConnectedComponent, ∑ v ∈ CV C, a v := by
    rw [Finsupp.degree_eq_sum, ← Finset.sum_subset (Finset.subset_univ a.support)
      (fun v _ hv ↦ Finsupp.notMem_support_iff.mp hv)]
    conv_lhs => rw [← hpart, Finset.sum_biUnion fun C₁ _ C₂ _ hne ↦ hCV_disj C₁ C₂ hne]
  have hC_ge1 : 1 ≤ Comps.card := by
    obtain ⟨u, hu, _⟩ := hdom (.path 0)
    exact Finset.card_pos.mpr ⟨G_U.connectedComponentMk ⟨u, hu⟩, Finset.mem_univ _⟩
  have hC_le2 : Comps.card ≤ 2 := by
    let tag : G_U.ConnectedComponent → Fin 2 := fun C ↦
      if GLVert.path 0 ∈ CV C then 0 else 1
    have hinj : Set.InjOn tag (Comps : Set G_U.ConnectedComponent) := fun C₁ _ C₂ _ heq ↦ by
      by_contra hne
      rcases hCV_tri C₁ with h1L | h1R <;> rcases hCV_tri C₂ with h2L | h2R
      · exact Finset.disjoint_left.mp (hCV_disj C₁ C₂ hne) h1L.1 h2L.1
      · have h0n : GLVert.path 0 ∉ CV C₂ := fun h ↦
          Finset.disjoint_left.mp (hCV_disj C₁ C₂ hne) h1L.1 h
        have h1 : tag C₁ = 0 := by simp only [tag, h1L.1, ↓reduceIte]
        have h2 : tag C₂ = 1 := by simp only [tag, h0n, ↓reduceIte]
        rw [h1, h2] at heq; cases heq
      · have h0n : GLVert.path 0 ∉ CV C₁ := fun h ↦
          Finset.disjoint_left.mp (hCV_disj C₁ C₂ hne) h h2L.1
        have h1 : tag C₁ = 1 := by simp only [tag, h0n, ↓reduceIte]
        have h2 : tag C₂ = 0 := by simp only [tag, h2L.1, ↓reduceIte]
        rw [h1, h2] at heq; cases heq
      · exact Finset.disjoint_left.mp (hCV_disj C₁ C₂ hne) h1R.1 h2R.1
    calc Comps.card = (Comps.image tag).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin 2)).card := Finset.card_le_univ _
      _ = 2 := Fintype.card_fin 2
  rcases Nat.lt_or_eq_of_le hC_le2 with hC1_lt | hC2
  · have hC1 : Comps.card = 1 := by omega
    obtain ⟨C, hCeq⟩ := Finset.card_eq_one.mp hC1
    have hC_univ : CV C = a.support := by
      rw [← hpart, show Finset.univ = Comps from rfl, hCeq, Finset.singleton_biUnion]
    have ha_ge1 : ∀ v ∈ CV C, 1 ≤ a v := fun v hv ↦
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (hCV_sub C hv))
    have hdeg_C : a.degree = ∑ v ∈ CV C, a v := by
      rw [hdeg_eq, show (Finset.univ : Finset G_U.ConnectedComponent) = {C} from hCeq,
        Finset.sum_singleton]
    have hcard_le : (CV C).card ≤ a.degree := by
      rw [hdeg_C]
      calc (CV C).card = ∑ _v ∈ CV C, 1 := by simp
        _ ≤ ∑ v ∈ CV C, a v := Finset.sum_le_sum fun v hv ↦ ha_ge1 v hv
    rcases hCV_tri C with ⟨h0, hL0, hL1⟩ | ⟨hLmem, hR0, hR1⟩
    · by_cases hR0_in : GLVert.rightOuter 0 ∈ CV C <;>
        by_cases hR1_in : GLVert.rightOuter 1 ∈ CV C
      · have hpath : ∀ k : ℕ, (hk : k ≤ L) → GLVert.path ⟨k, by omega⟩ ∈ CV C := fun k hk ↦ by
          have hL_in : GLVert.path ⟨L, Nat.lt_succ_self L⟩ ∈ CV C := by
            obtain ⟨_, hmem⟩ := graphGL_induce_path_mem_of_le (hCV_conn C) h0 hR0_in L
              (by simp only [glCoord_rightOuter, le_refl])
            exact Finset.mem_coe.mp hmem
          obtain ⟨_, hmem⟩ := graphGL_induce_path_mem_of_le (hCV_conn C) h0 hL_in k
            (by simp only [glCoord_path]; exact hk)
          exact Finset.mem_coe.mp hmem
        have hall : CV C = Finset.univ := Finset.eq_univ_iff_forall.mpr fun v ↦ by
          rcases v with i | j | j
          · exact hpath i.1 (by omega)
          · fin_cases j <;> assumption
          · fin_cases j <;> assumption
        have hdeg_ge : L + 5 ≤ a.degree := by
          rw [hall, Finset.card_univ, card_glVert] at hcard_le; exact hcard_le
        omega
      · have hL_in : GLVert.path ⟨L, Nat.lt_succ_self L⟩ ∈ CV C := by
          obtain ⟨_, hmem⟩ := graphGL_induce_path_mem_of_le (hCV_conn C) h0 hR0_in L
            (by simp only [glCoord_rightOuter, le_refl])
          exact Finset.mem_coe.mp hmem
        have h2pL : 2 ≤ a (.path ⟨L, Nat.lt_succ_self L⟩) := by
          have h1 := hHall {.rightOuter 0} ⟨.rightOuter 0, rfl⟩ (Set.pairwise_singleton _ _)
          rw [subsetDegree_inter_support a ((graphGL L).setNeighborSet {.rightOuter 0})] at h1
          have hsub : (graphGL L).setNeighborSet {.rightOuter 0} ∩
              (a.support : Set (GLVert L)) ⊆ {.path ⟨L, Nat.lt_succ_self L⟩} := by
            rintro v ⟨hvN, hv⟩
            obtain ⟨w, hw, hadj⟩ := ((graphGL L).mem_setNeighborSet {.rightOuter 0} v).mp hvN
            rw [Set.mem_singleton_iff.mp hw] at hadj
            rcases v with i | q | q
            · rw [graphGL_adj_rightOuter_path] at hadj
              exact Set.mem_singleton_iff.mpr (congrArg GLVert.path (Fin.ext hadj))
            · simp at hadj
            · rw [graphGL_adj_rightOuter_rightOuter] at hadj
              have hq1 : q = 1 := by omega
              exfalso; apply hR1_in; rw [hC_univ, ← hq1]; exact Finset.mem_coe.mp hv
          have h2 := h1.trans (subsetDegree_mono a hsub)
          rw [subsetDegree_eq_sum, subsetDegree_eq_sum] at h2
          have hf1 : Finset.univ.filter (· ∈ ({GLVert.rightOuter 0} : Set (GLVert L))) =
              {.rightOuter 0} := by ext; simp
          have hf2 : Finset.univ.filter (· ∈ ({GLVert.path ⟨L, Nat.lt_succ_self L⟩} :
              Set (GLVert L))) = {.path ⟨L, Nat.lt_succ_self L⟩} := by ext; simp
          rw [hf1, hf2, Finset.sum_singleton, Finset.sum_singleton] at h2
          have := ha_ge1 _ hR0_in
          omega
        have hpath : ∀ k : ℕ, (hk : k ≤ L) → GLVert.path ⟨k, by omega⟩ ∈ CV C := fun k hk ↦ by
          obtain ⟨_, hmem⟩ := graphGL_induce_path_mem_of_le (hCV_conn C) h0 hL_in k
            (by simp only [glCoord_path]; exact hk)
          exact Finset.mem_coe.mp hmem
        let Sub := Finset.univ.erase (GLVert.rightOuter (L := L) 1)
        have hSub_sub : Sub ⊆ CV C := fun v hv ↦ by
          have hne := (Finset.mem_erase.mp hv).1
          rcases v with i | j | j
          · exact hpath i.1 (by omega)
          · fin_cases j <;> assumption
          · fin_cases j
            · exact hR0_in
            · exact False.elim (hne rfl)
        have hdeg_ge : L + 5 ≤ a.degree := by
          rw [hdeg_C]
          have hSub_sum : ∑ v ∈ Sub, a v ≤ ∑ v ∈ CV C, a v := Finset.sum_le_sum_of_subset hSub_sub
          have hvL_in : GLVert.path ⟨L, Nat.lt_succ_self L⟩ ∈ Sub := by simp [Sub]
          rw [← Finset.add_sum_erase _ _ hvL_in] at hSub_sum
          have hrest : (Sub.erase (.path ⟨L, Nat.lt_succ_self L⟩)).card ≤
              ∑ v ∈ Sub.erase (.path ⟨L, Nat.lt_succ_self L⟩), a v := by
            calc _ = ∑ _v ∈ Sub.erase (.path ⟨L, Nat.lt_succ_self L⟩), 1 := by simp
              _ ≤ _ := Finset.sum_le_sum fun v hv ↦ ha_ge1 v (hSub_sub (Finset.mem_of_mem_erase hv))
          have hcard_sub : (Sub.erase (.path ⟨L, Nat.lt_succ_self L⟩)).card = L + 3 := by
            rw [Finset.card_erase_of_mem hvL_in, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, card_glVert]
            omega
          omega
        omega
      · have hL_in : GLVert.path ⟨L, Nat.lt_succ_self L⟩ ∈ CV C := by
          obtain ⟨_, hmem⟩ := graphGL_induce_path_mem_of_le (hCV_conn C) h0 hR1_in L
            (by simp only [glCoord_rightOuter, le_refl])
          exact Finset.mem_coe.mp hmem
        have h2pL : 2 ≤ a (.path ⟨L, Nat.lt_succ_self L⟩) := by
          have h1 := hHall {.rightOuter 1} ⟨.rightOuter 1, rfl⟩ (Set.pairwise_singleton _ _)
          rw [subsetDegree_inter_support a ((graphGL L).setNeighborSet {.rightOuter 1})] at h1
          have hsub : (graphGL L).setNeighborSet {.rightOuter 1} ∩
              (a.support : Set (GLVert L)) ⊆ {.path ⟨L, Nat.lt_succ_self L⟩} := by
            rintro v ⟨hvN, hv⟩
            obtain ⟨w, hw, hadj⟩ := ((graphGL L).mem_setNeighborSet {.rightOuter 1} v).mp hvN
            rw [Set.mem_singleton_iff.mp hw] at hadj
            rcases v with i | q | q
            · rw [graphGL_adj_rightOuter_path] at hadj
              exact Set.mem_singleton_iff.mpr (congrArg GLVert.path (Fin.ext hadj))
            · simp at hadj
            · rw [graphGL_adj_rightOuter_rightOuter] at hadj
              have hq0 : q = 0 := by fin_cases q <;> simp_all
              exfalso; apply hR0_in; rw [hC_univ, ← hq0]; exact Finset.mem_coe.mp hv
          have h2 := h1.trans (subsetDegree_mono a hsub)
          rw [subsetDegree_eq_sum, subsetDegree_eq_sum] at h2
          have hf1 : Finset.univ.filter (· ∈ ({GLVert.rightOuter 1} : Set (GLVert L))) =
              {.rightOuter 1} := by ext; simp
          have hf2 : Finset.univ.filter (· ∈ ({GLVert.path ⟨L, Nat.lt_succ_self L⟩} :
              Set (GLVert L))) = {.path ⟨L, Nat.lt_succ_self L⟩} := by ext; simp
          rw [hf1, hf2, Finset.sum_singleton, Finset.sum_singleton] at h2
          have := ha_ge1 _ hR1_in
          omega
        have hpath : ∀ k : ℕ, (hk : k ≤ L) → GLVert.path ⟨k, by omega⟩ ∈ CV C := fun k hk ↦ by
          obtain ⟨_, hmem⟩ := graphGL_induce_path_mem_of_le (hCV_conn C) h0 hL_in k
            (by simp only [glCoord_path]; exact hk)
          exact Finset.mem_coe.mp hmem
        let Sub := Finset.univ.erase (GLVert.rightOuter (L := L) 0)
        have hSub_sub : Sub ⊆ CV C := fun v hv ↦ by
          have hne := (Finset.mem_erase.mp hv).1
          rcases v with i | j | j
          · exact hpath i.1 (by omega)
          · fin_cases j <;> assumption
          · fin_cases j
            · exact False.elim (hne rfl)
            · exact hR1_in
        have hdeg_ge : L + 5 ≤ a.degree := by
          rw [hdeg_C]
          have hSub_sum : ∑ v ∈ Sub, a v ≤ ∑ v ∈ CV C, a v := Finset.sum_le_sum_of_subset hSub_sub
          have hvL_in : GLVert.path ⟨L, Nat.lt_succ_self L⟩ ∈ Sub := by simp [Sub]
          rw [← Finset.add_sum_erase _ _ hvL_in] at hSub_sum
          have hrest : (Sub.erase (.path ⟨L, Nat.lt_succ_self L⟩)).card ≤
              ∑ v ∈ Sub.erase (.path ⟨L, Nat.lt_succ_self L⟩), a v := by
            calc _ = ∑ _v ∈ Sub.erase (.path ⟨L, Nat.lt_succ_self L⟩), 1 := by simp
              _ ≤ _ := Finset.sum_le_sum fun v hv ↦ ha_ge1 v (hSub_sub (Finset.mem_of_mem_erase hv))
          have hcard_sub : (Sub.erase (.path ⟨L, Nat.lt_succ_self L⟩)).card = L + 3 := by
            rw [Finset.card_erase_of_mem hvL_in, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, card_glVert]
            omega
          omega
        omega
      · obtain ⟨u, hu, hadj⟩ := hdom (.rightOuter 0)
        have huCV : u ∈ CV C := hC_univ ▸ hu
        have hL_in : GLVert.path ⟨L, Nat.lt_succ_self L⟩ ∈ CV C := by
          rcases u with i | j | j
          · rw [graphGL_adj_rightOuter_path] at hadj
            have hiL : i = ⟨L, Nat.lt_succ_self L⟩ := Fin.ext hadj
            exact hiL ▸ huCV
          · simp at hadj
          · fin_cases j
            · simp at hadj
            · exact False.elim (hR1_in huCV)
        have hw := left_comp_weight_ge hHall (hCV_sub C) (hCV_closed C) (hCV_conn C)
          h0 hL0 hL1 L le_rfl hL_in (fun v _ ↦ glCoordM_le_L v) fun j hj ↦ by
            fin_cases j <;> contradiction
        omega
    · by_cases hL0_in : GLVert.leftOuter 0 ∈ CV C <;>
        by_cases hL1_in : GLVert.leftOuter 1 ∈ CV C
      · have h0_in : GLVert.path 0 ∈ CV C := by
          obtain ⟨_, hmem⟩ := graphGL_induce_path_mem_of_ge (hCV_conn C) hLmem hL0_in 0
            (by simp only [glCoord_leftOuter, le_refl]) (Nat.zero_le L)
          exact Finset.mem_coe.mp hmem
        have hpath : ∀ k : ℕ, (hk : k ≤ L) → GLVert.path ⟨k, by omega⟩ ∈ CV C := fun k hk ↦ by
          obtain ⟨_, hmem⟩ := graphGL_induce_path_mem_of_ge (hCV_conn C) hLmem h0_in k
            (by simp only [glCoord_path, Fin.val_zero, Nat.zero_le]) hk
          exact Finset.mem_coe.mp hmem
        have hall : CV C = Finset.univ := Finset.eq_univ_iff_forall.mpr fun v ↦ by
          rcases v with i | j | j
          · exact hpath i.1 (by omega)
          · fin_cases j <;> assumption
          · fin_cases j <;> assumption
        have hdeg_ge : L + 5 ≤ a.degree := by
          rw [hall, Finset.card_univ, card_glVert] at hcard_le; exact hcard_le
        omega
      · have h0_in : GLVert.path 0 ∈ CV C := by
          obtain ⟨_, hmem⟩ := graphGL_induce_path_mem_of_ge (hCV_conn C) hLmem hL0_in 0
            (by simp only [glCoord_leftOuter, le_refl]) (Nat.zero_le L)
          exact Finset.mem_coe.mp hmem
        have h2p0 : 2 ≤ a (.path 0) := by
          have h1 := hHall {.leftOuter 0} ⟨.leftOuter 0, rfl⟩ (Set.pairwise_singleton _ _)
          rw [subsetDegree_inter_support a ((graphGL L).setNeighborSet {.leftOuter 0})] at h1
          have hsub : (graphGL L).setNeighborSet {.leftOuter 0} ∩
              (a.support : Set (GLVert L)) ⊆ {.path 0} := by
            rintro v ⟨hvN, hv⟩
            obtain ⟨w, hw, hadj⟩ := ((graphGL L).mem_setNeighborSet {.leftOuter 0} v).mp hvN
            rw [Set.mem_singleton_iff.mp hw] at hadj
            rcases v with i | q | q
            · rw [graphGL_adj_leftOuter_path] at hadj
              exact Set.mem_singleton_iff.mpr (congrArg GLVert.path (Fin.ext hadj))
            · rw [graphGL_adj_leftOuter_leftOuter] at hadj
              have hq1 : q = 1 := by omega
              exfalso; apply hL1_in; rw [hC_univ, ← hq1]; exact Finset.mem_coe.mp hv
            · simp at hadj
          have h2 := h1.trans (subsetDegree_mono a hsub)
          rw [subsetDegree_eq_sum, subsetDegree_eq_sum] at h2
          have hf1 : Finset.univ.filter (· ∈ ({GLVert.leftOuter 0} : Set (GLVert L))) =
              {.leftOuter 0} := by ext; simp
          have hf2 : Finset.univ.filter (· ∈ ({GLVert.path 0} : Set (GLVert L))) =
              {.path 0} := by ext; simp
          rw [hf1, hf2, Finset.sum_singleton, Finset.sum_singleton] at h2
          have := ha_ge1 _ hL0_in
          omega
        have hpath : ∀ k : ℕ, (hk : k ≤ L) → GLVert.path ⟨k, by omega⟩ ∈ CV C := fun k hk ↦ by
          obtain ⟨_, hmem⟩ := graphGL_induce_path_mem_of_ge (hCV_conn C) hLmem h0_in k
            (by simp only [glCoord_path, Fin.val_zero, Nat.zero_le]) hk
          exact Finset.mem_coe.mp hmem
        let Sub := Finset.univ.erase (GLVert.leftOuter (L := L) 1)
        have hSub_sub : Sub ⊆ CV C := fun v hv ↦ by
          have hne := (Finset.mem_erase.mp hv).1
          rcases v with i | j | j
          · exact hpath i.1 (by omega)
          · fin_cases j
            · exact hL0_in
            · exact False.elim (hne rfl)
          · fin_cases j <;> assumption
        have hdeg_ge : L + 5 ≤ a.degree := by
          rw [hdeg_C]
          have hSub_sum : ∑ v ∈ Sub, a v ≤ ∑ v ∈ CV C, a v := Finset.sum_le_sum_of_subset hSub_sub
          have hv0_in : GLVert.path (L := L) 0 ∈ Sub := by simp [Sub]
          rw [← Finset.add_sum_erase _ _ hv0_in] at hSub_sum
          have hrest : (Sub.erase (.path 0)).card ≤ ∑ v ∈ Sub.erase (.path 0), a v := by
            calc _ = ∑ _v ∈ Sub.erase (.path 0), 1 := by simp
              _ ≤ _ := Finset.sum_le_sum fun v hv ↦ ha_ge1 v (hSub_sub (Finset.mem_of_mem_erase hv))
          have hcard_sub : (Sub.erase (.path (L := L) 0)).card = L + 3 := by
            rw [Finset.card_erase_of_mem hv0_in, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, card_glVert]
            omega
          omega
        omega
      · have h0_in : GLVert.path 0 ∈ CV C := by
          obtain ⟨_, hmem⟩ := graphGL_induce_path_mem_of_ge (hCV_conn C) hLmem hL1_in 0
            (by simp only [glCoord_leftOuter, le_refl]) (Nat.zero_le L)
          exact Finset.mem_coe.mp hmem
        have h2p0 : 2 ≤ a (.path 0) := by
          have h1 := hHall {.leftOuter 1} ⟨.leftOuter 1, rfl⟩ (Set.pairwise_singleton _ _)
          rw [subsetDegree_inter_support a ((graphGL L).setNeighborSet {.leftOuter 1})] at h1
          have hsub : (graphGL L).setNeighborSet {.leftOuter 1} ∩
              (a.support : Set (GLVert L)) ⊆ {.path 0} := by
            rintro v ⟨hvN, hv⟩
            obtain ⟨w, hw, hadj⟩ := ((graphGL L).mem_setNeighborSet {.leftOuter 1} v).mp hvN
            rw [Set.mem_singleton_iff.mp hw] at hadj
            rcases v with i | q | q
            · rw [graphGL_adj_leftOuter_path] at hadj
              exact Set.mem_singleton_iff.mpr (congrArg GLVert.path (Fin.ext hadj))
            · rw [graphGL_adj_leftOuter_leftOuter] at hadj
              have hq0 : q = 0 := by fin_cases q <;> simp_all
              exfalso; apply hL0_in; rw [hC_univ, ← hq0]; exact Finset.mem_coe.mp hv
            · simp at hadj
          have h2 := h1.trans (subsetDegree_mono a hsub)
          rw [subsetDegree_eq_sum, subsetDegree_eq_sum] at h2
          have hf1 : Finset.univ.filter (· ∈ ({GLVert.leftOuter 1} : Set (GLVert L))) =
              {.leftOuter 1} := by ext; simp
          have hf2 : Finset.univ.filter (· ∈ ({GLVert.path 0} : Set (GLVert L))) =
              {.path 0} := by ext; simp
          rw [hf1, hf2, Finset.sum_singleton, Finset.sum_singleton] at h2
          have := ha_ge1 _ hL1_in
          omega
        have hpath : ∀ k : ℕ, (hk : k ≤ L) → GLVert.path ⟨k, by omega⟩ ∈ CV C := fun k hk ↦ by
          obtain ⟨_, hmem⟩ := graphGL_induce_path_mem_of_ge (hCV_conn C) hLmem h0_in k
            (by simp only [glCoord_path, Fin.val_zero, Nat.zero_le]) hk
          exact Finset.mem_coe.mp hmem
        let Sub := Finset.univ.erase (GLVert.leftOuter (L := L) 0)
        have hSub_sub : Sub ⊆ CV C := fun v hv ↦ by
          have hne := (Finset.mem_erase.mp hv).1
          rcases v with i | j | j
          · exact hpath i.1 (by omega)
          · fin_cases j
            · exact False.elim (hne rfl)
            · exact hL1_in
          · fin_cases j <;> assumption
        have hdeg_ge : L + 5 ≤ a.degree := by
          rw [hdeg_C]
          have hSub_sum : ∑ v ∈ Sub, a v ≤ ∑ v ∈ CV C, a v := Finset.sum_le_sum_of_subset hSub_sub
          have hv0_in : GLVert.path (L := L) 0 ∈ Sub := by simp [Sub]
          rw [← Finset.add_sum_erase _ _ hv0_in] at hSub_sum
          have hrest : (Sub.erase (.path 0)).card ≤ ∑ v ∈ Sub.erase (.path 0), a v := by
            calc _ = ∑ _v ∈ Sub.erase (.path 0), 1 := by simp
              _ ≤ _ := Finset.sum_le_sum fun v hv ↦ ha_ge1 v (hSub_sub (Finset.mem_of_mem_erase hv))
          have hcard_sub : (Sub.erase (.path (L := L) 0)).card = L + 3 := by
            rw [Finset.card_erase_of_mem hv0_in, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, card_glVert]
            omega
          omega
        omega
      · obtain ⟨u, hu, hadj⟩ := hdom (.leftOuter 0)
        have huCV : u ∈ CV C := hC_univ ▸ hu
        have h0_in : GLVert.path 0 ∈ CV C := by
          rcases u with i | j | j
          · rw [graphGL_adj_leftOuter_path] at hadj
            have hi0 : i = 0 := Fin.ext hadj
            exact hi0 ▸ huCV
          · fin_cases j
            · simp at hadj
            · exact False.elim (hL1_in huCV)
          · simp at hadj
        have hw := right_comp_weight_ge hHall (hCV_sub C) (hCV_closed C) (hCV_conn C)
          hLmem hR0 hR1 0 (Nat.zero_le L) h0_in (fun _ _ ↦ Nat.zero_le _) fun j hj ↦ by
            fin_cases j <;> contradiction
        omega
  · obtain ⟨C₁, C₂, hne, hCeq⟩ := Finset.card_eq_two.mp hC2
    have htri1 := hCV_tri C₁
    have htri2 := hCV_tri C₂
    suffices hpair : ∀ (CL CR : G_U.ConnectedComponent),
        CL ≠ CR → Comps = {CL, CR} →
        (GLVert.path 0 ∈ CV CL ∧ GLVert.leftOuter 0 ∈ CV CL ∧ GLVert.leftOuter 1 ∈ CV CL) →
        (GLVert.path ⟨L, Nat.lt_succ_self L⟩ ∈ CV CR ∧
          GLVert.rightOuter 0 ∈ CV CR ∧ GLVert.rightOuter 1 ∈ CV CR) →
        (L + 7) / 2 ≤ s by
      rcases htri1 with h1L | h1R <;> rcases htri2 with h2L | h2R
      · exact False.elim (Finset.disjoint_left.mp (hCV_disj C₁ C₂ hne) h1L.1 h2L.1)
      · exact hpair C₁ C₂ hne hCeq h1L h2R
      · exact hpair C₂ C₁ hne.symm (by rw [hCeq, Finset.pair_comm]) h2L h1R
      · exact False.elim (Finset.disjoint_left.mp (hCV_disj C₁ C₂ hne) h1R.1 h2R.1)
    intro CL CR hneLR hCLR ⟨h0L, hL0L, hL1L⟩ ⟨hLmemR, hR0R, hR1R⟩
    have hpart2 : CV CL ∪ CV CR = a.support := by
      rw [← hpart, show Finset.univ = Comps from rfl, hCLR, Finset.biUnion_insert,
        Finset.singleton_biUnion]
    have hdeg_2 : a.degree = ∑ v ∈ CV CL, a v + ∑ v ∈ CV CR, a v := by
      rw [hdeg_eq, show (Finset.univ : Finset G_U.ConnectedComponent) = {CL, CR} from hCLR,
        Finset.sum_pair hneLR]
    let p : ℕ := (CV CL).sup (glCoordM L)
    let q : ℕ := ((CV CR).image (glCoordM L)).min' (Finset.image_nonempty.mpr ⟨_, hLmemR⟩)
    have hp_max : ∀ v ∈ CV CL, glCoordM L v ≤ p := fun v hv ↦ Finset.le_sup hv
    have hp_mem_and_le : p ≤ L ∧ ∃ hp : p < L + 1, GLVert.path ⟨p, hp⟩ ∈ CV CL := by
      obtain ⟨v, hv, hvp⟩ := Finset.exists_mem_eq_sup (CV CL) ⟨_, h0L⟩ (glCoordM L)
      have hvL : glCoordM L v ≤ L := glCoordM_le_L v
      have hpL : p ≤ L := by change (CV CL).sup (glCoordM L) ≤ L; rw [hvp]; exact hvL
      have hcoord : p ≤ glCoord L v := by
        change (CV CL).sup (glCoordM L) ≤ glCoord L v
        rw [hvp]
        cases v <;> simp [glCoordM]
      obtain ⟨hp, hmem⟩ := graphGL_induce_path_mem_of_le (hCV_conn CL) h0L hv p hcoord
      exact ⟨hpL, hp, Finset.mem_coe.mp hmem⟩
    obtain ⟨hpL, _, hp_mem⟩ := hp_mem_and_le
    have hq_min : ∀ v ∈ CV CR, q ≤ glCoordM L v := fun v hv ↦
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ hv)
    have hq_mem_and_le : q ≤ L ∧ ∃ hq : q < L + 1, GLVert.path ⟨q, hq⟩ ∈ CV CR := by
      have hc := Finset.min'_mem ((CV CR).image (glCoordM L))
        (Finset.image_nonempty.mpr ⟨_, hLmemR⟩)
      obtain ⟨v, hv, hvq⟩ := Finset.mem_image.mp hc
      have hqv : q = glCoordM L v := hvq.symm
      have hvL : glCoordM L v ≤ L := glCoordM_le_L v
      have hqL : q ≤ L := hqv ▸ hvL
      have hcoord : glCoord L v ≤ q := by
        rw [hqv]
        cases v <;> simp [glCoordM]
      obtain ⟨hq, hmem⟩ := graphGL_induce_path_mem_of_ge (hCV_conn CR) hLmemR hv q hcoord hqL
      exact ⟨hqL, hq, Finset.mem_coe.mp hmem⟩
    obtain ⟨hqL, _, hq_mem⟩ := hq_mem_and_le
    have hp_lt_q : p < q := by
      by_contra! hqp
      obtain ⟨_, hmem⟩ := graphGL_induce_path_mem_of_ge (hCV_conn CR) hLmemR hq_mem p
        (by simpa only [glCoord_path] using hqp) hpL
      exact Finset.disjoint_left.mp (hCV_disj CL CR hneLR) hp_mem (Finset.mem_coe.mp hmem)
    have hp_no_adj : p + 2 ≤ q := by
      by_contra! hlt
      have hqp1 : q = p + 1 := by omega
      have hadj : (graphGL L).Adj (.path ⟨p, by omega⟩) (.path ⟨q, by omega⟩) :=
        (graphGL_adj_path_path L _ _).mpr (Or.inl (by simp [hqp1]))
      exact hCV_noEdge CL CR hneLR _ hp_mem _ hq_mem hadj
    have hq_le_p3 : q ≤ p + 3 := by
      by_contra! hgt
      obtain ⟨u, hu, hadj⟩ := hdom (.path ⟨p + 2, by omega⟩)
      have hu_union : u ∈ CV CL ∨ u ∈ CV CR := by rw [← hpart2] at hu; exact Finset.mem_union.mp hu
      have hu_eq : u = .path ⟨p + 1, by omega⟩ ∨ u = .path ⟨p + 3, by omega⟩ := by
        rcases u with i | r | r
        · rw [graphGL_adj_path_path] at hadj
          dsimp only at hadj
          rcases hadj with h | h
          · right; exact congrArg GLVert.path (Fin.ext (by dsimp only; omega))
          · left; exact congrArg GLVert.path (Fin.ext (by dsimp only; omega))
        · rw [graphGL_adj_path_leftOuter] at hadj; dsimp only at hadj; omega
        · rw [graphGL_adj_path_rightOuter] at hadj; dsimp only at hadj; omega
      rcases hu_union with huL | huR
      · have hle := hp_max u huL
        rcases hu_eq with rfl | rfl <;> simp [glCoordM] at hle
      · have hge := hq_min u huR
        rcases hu_eq with rfl | rfl <;> simp [glCoordM] at hge <;> omega
    have hnoR_CL : ∀ j : Fin 2, GLVert.rightOuter j ∉ CV CL := fun j hj ↦ by
      fin_cases j
      · exact Finset.disjoint_left.mp (hCV_disj CL CR hneLR) hj hR0R
      · exact Finset.disjoint_left.mp (hCV_disj CL CR hneLR) hj hR1R
    have hnoL_CR : ∀ j : Fin 2, GLVert.leftOuter j ∉ CV CR := fun j hj ↦ by
      fin_cases j
      · exact Finset.disjoint_left.mp (hCV_disj CL CR hneLR) hL0L hj
      · exact Finset.disjoint_left.mp (hCV_disj CL CR hneLR) hL1L hj
    have hwL := left_comp_weight_ge hHall (hCV_sub CL) (hCV_closed CL) (hCV_conn CL)
      h0L hL0L hL1L p hpL hp_mem hp_max hnoR_CL
    have hwR := right_comp_weight_ge hHall (hCV_sub CR) (hCV_closed CR) (hCV_conn CR)
      hLmemR hR0R hR1R q hqL hq_mem hq_min hnoL_CR
    by_cases hL3 : L = 3 ∧ q = p + 3
    · obtain ⟨rfl, hq3⟩ := hL3
      have hp0 : p = 0 := by omega
      have hq3' : q = 3 := by omega
      have hCV_L_eq : CV CL = {.path 0, .leftOuter 0, .leftOuter 1} := by
        ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun hv ↦ ?_, ?_⟩
        · rcases v with i | j | j
          · have hle := hp_max (.path i) hv
            simp only [glCoordM, hp0, Nat.le_zero_eq, Fin.val_eq_zero_iff] at hle
            exact Or.inl (congrArg GLVert.path hle)
          · fin_cases j <;> simp
          · exfalso; exact hnoR_CL j hv
        · rintro (rfl | rfl | rfl) <;> assumption
      have hCV_R_eq : CV CR = {.path ⟨3, by omega⟩, .rightOuter 0, .rightOuter 1} := by
        ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun hv ↦ ?_, ?_⟩
        · rcases v with i | j | j
          · have hge := hq_min (.path i) hv
            simp [glCoordM, hq3'] at hge
            have hi3 : i.1 = 3 := by have := i.2; omega
            exact Or.inl (congrArg GLVert.path (Fin.ext hi3))
          · exfalso; exact hnoL_CR j hv
          · fin_cases j <;> simp
        · rintro (rfl | rfl | rfl) <;> assumption
      have ha_ge1 : ∀ v ∈ a.support, 1 ≤ a v := fun v hv ↦
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
      have hwL_ne4 : ∑ v ∈ CV CL, a v ≠ 4 := by
        rw [hCV_L_eq, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
          Finset.sum_singleton, ← add_assoc]
        refine triangle_weight_ne_four hHall
          (by simp : (graphGL 3).Adj (.path 0) (.leftOuter 0))
          (by simp : (graphGL 3).Adj (.leftOuter 0) (.leftOuter 1))
          (by simp : (graphGL 3).Adj (.leftOuter 1) (.path 0))
          (fun w hw hadj ↦ by
            have hwC : w ∈ CV CL ∨ w ∈ CV CR := by
              rw [← hpart2] at hw; exact Finset.mem_union.mp hw
            rcases w with i | j | j
            · simp only [graphGL_adj_path_path, Fin.val_zero, zero_add] at hadj
              have hi1 : i.1 = 1 := by omega
              rcases hwC with hwL | hwR
              · have := hp_max _ hwL; simp [glCoordM, hp0, hi1] at this
              · have := hq_min _ hwR; simp [glCoordM, hq3', hi1] at this
            · fin_cases j <;> simp
            · simp at hadj)
          (fun w hw hadj ↦ by
            rcases w with i | j | j
            · rw [graphGL_adj_leftOuter_path] at hadj
              left; exact congrArg GLVert.path (Fin.ext hadj)
            · fin_cases j <;> simp at hadj ⊢
            · simp at hadj)
          (fun w hw hadj ↦ by
            rcases w with i | j | j
            · rw [graphGL_adj_leftOuter_path] at hadj
              left; exact congrArg GLVert.path (Fin.ext hadj)
            · fin_cases j <;> simp at hadj ⊢
            · simp at hadj)
          (ha_ge1 _ (hCV_sub CL h0L)) (ha_ge1 _ (hCV_sub CL hL0L)) (ha_ge1 _ (hCV_sub CL hL1L))
      have hwR_ne4 : ∑ v ∈ CV CR, a v ≠ 4 := by
        rw [hCV_R_eq, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
          Finset.sum_singleton, ← add_assoc]
        refine triangle_weight_ne_four hHall
          (by simp : (graphGL 3).Adj (.path ⟨3, by omega⟩) (.rightOuter 0))
          (by simp : (graphGL 3).Adj (.rightOuter 0) (.rightOuter 1))
          (by simp : (graphGL 3).Adj (.rightOuter 1) (.path ⟨3, by omega⟩))
          (fun w hw hadj ↦ by
            have hwC : w ∈ CV CL ∨ w ∈ CV CR := by
              rw [← hpart2] at hw; exact Finset.mem_union.mp hw
            rcases w with i | j | j
            · rw [graphGL_adj_path_path] at hadj; dsimp only at hadj
              have hi2 : i.1 = 2 := by have := i.2; omega
              rcases hwC with hwL | hwR
              · have := hp_max _ hwL; simp [glCoordM, hp0, hi2] at this
              · have := hq_min _ hwR; simp [glCoordM, hq3', hi2] at this
            · simp at hadj
            · fin_cases j <;> simp)
          (fun w hw hadj ↦ by
            rcases w with i | j | j
            · rw [graphGL_adj_rightOuter_path] at hadj
              left; exact congrArg GLVert.path (Fin.ext hadj)
            · simp at hadj
            · fin_cases j <;> simp at hadj ⊢)
          (fun w hw hadj ↦ by
            rcases w with i | j | j
            · rw [graphGL_adj_rightOuter_path] at hadj
              left; exact congrArg GLVert.path (Fin.ext hadj)
            · simp at hadj
            · fin_cases j <;> simp at hadj ⊢)
          (ha_ge1 _ (hCV_sub CR hLmemR)) (ha_ge1 _ (hCV_sub CR hR0R)) (ha_ge1 _ (hCV_sub CR hR1R))
      omega
    · have hw_sum : 2 * L ≤ ∑ v ∈ CV CL, a v + ∑ v ∈ CV CR, a v := by omega
      rcases eq_or_lt_of_le hL with rfl | hL4
      · have : q ≤ p + 2 := by
          by_contra! hgt; exact hL3 ⟨rfl, by omega⟩
        omega
      · omega

/-- Exact value of `\iota_{\mathrm{int}}(G_L)`: for `L ≥ 3`,
`integralMaximalIndex (graphGL L) = (L + 7) / 2` (equals `\lceil (L + 6) / 2 \rceil`). -/
theorem lem_int_GL {k : Type*} [Field k] {L : ℕ} (hL : 3 ≤ L) :
    integralMaximalIndex (k := k) (graphGL L) = (L + 7) / 2 :=
  le_antisymm (integralMaximalIndex_le (by omega) (lem_int_GL_upper hL)) (lem_int_GL_lower hL)

end IntegralIndexGL

/-! ### 2. Arbitrary Ordinary vs Integral Index Gap -/

section Counterexample

/-- **Arbitrary ordinary vs integral-closure index gap**:
for every integer `r ≥ 1`, there exists a finite simple graph `G` such that
`ordinaryMaximalIndex (k := k) G = integralMaximalIndex (k := k) G + r`. -/
theorem thm_counterexample {k : Type*} [Field k] {r : ℕ} (hr : 1 ≤ r) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      ordinaryMaximalIndex (k := k) G = integralMaximalIndex (k := k) G + r := by
  let L := 2 * r + 6
  let e : GLVert L ≃ Fin (Fintype.card (GLVert L)) := Fintype.equivFin (GLVert L)
  let G : SimpleGraph (Fin (Fintype.card (GLVert L))) := (graphGL L).map e.toEmbedding
  have hiso : graphGL L ≃g G := ⟨e, fun {u v} ↦ SimpleGraph.map_adj_apply⟩
  refine ⟨Fintype.card (GLVert L), G, ?_⟩
  rw [← ordinaryMaximalIndex_eq_of_iso hiso, ← integralMaximalIndex_eq_of_iso hiso,
    lem_sGL (by omega), lem_int_GL (by omega)]
  omega

end Counterexample

end Papers.arxiv_2610_31901
