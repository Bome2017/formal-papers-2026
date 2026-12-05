module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jozef Kratica, Mirjana Čangalović, Vera
   Kovačević-Vujčić, "The strong and doubly metric dimensions of Johnson and Kneser graphs",
   arXiv:2605.06837 (v1), https://arxiv.org/abs/2605.06837v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06837.Basic
public import Papers.arxiv_2605_06837.JohnsonKneserPrelim

import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Metric Dimension of `J_{n,2}` and `K_{n,2}` (Bailey–Cameron Theorem)

This module proves the Bailey–Cameron lower bound and exact metric dimension theorem
(Theorem `mjk` in Subsection 1.2 of Kratica, Čangalović, and Kovačević-Vujčić,
`arXiv:2605.06837v1`) under standard Lean axioms:

1. **Graph-of-pairs lower bound**:
   `card_ge_ceil_two_mul_div_three_of_isMetricGenerator_johnsonGraph_two` and
   `card_ge_ceil_two_mul_div_three_of_isMetricGenerator_kneserGraph_two` prove that for `n ≥ 6`,
   every resolving set of `J_{n,2}` or `K_{n,2}` has cardinality at least `⌈2n / 3⌉` by analyzing
   the connected components of the graph `H` on `Fin n` whose edges are the pairs in `S`
   (excluding two isolated vertices, any `K₂` component, and an isolated vertex together with a
   `P₃` component).
2. **Exact metric dimension of `J_{n,2}` and `K_{n,2}`**:
   `metricDim_johnsonGraph_two_fin`, `metricDim_kneserGraph_two_fin`,
   `metricDim_johnsonGraph_two`, and `metricDim_kneserGraph_two` establish
   $\beta(J_{n,2}) = \beta(K_{n,2}) = \lceil 2n / 3 \rceil$ for `n ≥ 6`.
3. **Small benchmark values**:
   `metricDim_johnsonGraph_fin_four_two` (`β(J_{4,2}) = 3`),
   `metricDim_johnsonGraph_fin_five_two` (`β(J_{5,2}) = 3`), and
   `metricDim_kneserGraph_fin_five_two` (`β(K_{5,2}) = 3`).

## Main declarations

* `Papers.arxiv_2605_06837.card_ge_ceil_two_mul_div_three_of_isMetricGenerator_johnsonGraph_two`
* `Papers.arxiv_2605_06837.card_ge_ceil_two_mul_div_three_of_isMetricGenerator_kneserGraph_two`
* `Papers.arxiv_2605_06837.metricDim_johnsonGraph_two_fin`
* `Papers.arxiv_2605_06837.metricDim_kneserGraph_two_fin`
* `Papers.arxiv_2605_06837.metricDim_johnsonGraph_two`
* `Papers.arxiv_2605_06837.metricDim_kneserGraph_two`
* `Papers.arxiv_2605_06837.metricDim_johnsonGraph_fin_four_two`
* `Papers.arxiv_2605_06837.metricDim_johnsonGraph_fin_five_two`
* `Papers.arxiv_2605_06837.metricDim_kneserGraph_fin_five_two`

## Source correspondence

* `paper.tex` (`arXiv:2605.06837v1`), Subsection 1.2:
  * Theorem `\ref{mjk}`: `metricDim_johnsonGraph_two_fin`, `metricDim_kneserGraph_two_fin`,
    `metricDim_johnsonGraph_two`, `metricDim_kneserGraph_two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_06837

open Finset

section MetricDimensionJohnsonKneser

private lemma degree_pos_of_adj {V : Type*} [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {u v : V} (h : H.Adj u v) : 0 < H.degree u := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨v, (H.mem_neighborFinset u v).mpr h⟩

private def pairsGraph {n : ℕ} (S : Finset {s : Finset (Fin n) // s.card = 2}) :
    SimpleGraph (Fin n) where
  Adj u v := ∃ h : u ≠ v, ⟨{u, v}, Finset.card_pair h⟩ ∈ S
  symm := ⟨fun _ _ ⟨h, hs⟩ ↦ ⟨h.symm, by convert hs using 2; exact Finset.pair_comm _ _⟩⟩
  loopless := ⟨fun u ⟨h, _⟩ ↦ h rfl⟩

private lemma card_pairsGraph_edgeSet {n : ℕ}
    (S : Finset {s : Finset (Fin n) // s.card = 2}) :
    S.card = (pairsGraph S).edgeSet.ncard := by
  classical
  let H := pairsGraph S
  let emb : H.edgeFinset → {s : Finset (Fin n) // s.card = 2} :=
    fun e ↦ ⟨e.1.toFinset, by
      rcases e with ⟨s, hs⟩
      induction s using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := (H.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp hs)).ne
        simp [Sym2.toFinset_mk_eq, Finset.card_pair huv]⟩
  have hemb_inj : Function.Injective emb := by
    intro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ heq
    apply Subtype.ext
    induction s₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction s₂ using Sym2.ind with
      | _ u₂ v₂ =>
        have hval : ({u₁, v₁} : Finset (Fin n)) = {u₂, v₂} := by
          simpa [emb, Sym2.toFinset_mk_eq] using congrArg Subtype.val heq
        have h1 : u₁ ∈ ({u₂, v₂} : Finset (Fin n)) := hval ▸ Finset.mem_insert_self _ _
        have h2 : v₁ ∈ ({u₂, v₂} : Finset (Fin n)) :=
          hval ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have huv₁ : u₁ ≠ v₁ := (H.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp hs₁)).ne
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · exact (huv₁ rfl).elim
        · rfl
        · exact Sym2.eq_swap
        · exact (huv₁ rfl).elim
  have hbij : H.edgeFinset.attach.image emb = S := by
    ext X
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨s, hs, rfl⟩
      induction s using Sym2.ind with
      | _ u v =>
        have hadj : H.Adj u v := H.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp hs)
        rcases hadj with ⟨_, hmem⟩
        convert hmem using 1
        ext x
        simp [emb, Sym2.toFinset_mk_eq]
    · intro hX
      obtain ⟨u, v, huv, hXeq⟩ := Finset.card_eq_two.mp X.2
      have hadj : H.Adj u v := ⟨huv, by convert hX using 1; exact Subtype.ext hXeq.symm⟩
      refine ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr hadj, Subtype.ext ?_⟩
      simp [emb, Sym2.toFinset_mk_eq, hXeq]
  have hcard_H : S.card = H.edgeFinset.card := by
    rw [← hbij, Finset.card_image_of_injective _ hemb_inj, Finset.card_attach]
  rw [hcard_H, SimpleGraph.edgeFinset_card, Set.ncard_def]
  exact (Nat.card_eq_fintype_card (α := H.edgeSet)).symm

private lemma pairsGraph_adj_of_mem {n : ℕ}
    {S : Finset {s : Finset (Fin n) // s.card = 2}} {e : {s : Finset (Fin n) // s.card = 2}}
    (heS : e ∈ S) {a b : Fin n} (hab : a ≠ b) (he_eq : e.1 = {a, b}) :
    (pairsGraph S).Adj a b :=
  ⟨hab, by convert heS using 1; exact Subtype.ext he_eq.symm⟩

private lemma not_two_isolated_of_resolves {n : ℕ} (hn : 3 ≤ n)
    {S : Finset {s : Finset (Fin n) // s.card = 2}}
    (hS_res : ∀ ⦃A B : {s : Finset (Fin n) // s.card = 2}⦄, A ≠ B →
      ∃ e ∈ S, (A.1 ∩ e.1).card ≠ (B.1 ∩ e.1).card) :
    ¬ ∃ u v : Fin n, u ≠ v ∧
      (∀ x, ¬ (pairsGraph S).Adj u x) ∧ (∀ x, ¬ (pairsGraph S).Adj v x) := by
  rintro ⟨u, v, huv, hu, hv⟩
  obtain ⟨z, hzu, hzv⟩ : ∃ z : Fin n, z ≠ u ∧ z ≠ v := by
    have hpos : 0 < (Finset.univ \ {u, v}).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, Finset.card_pair huv]; omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      not_or, true_and] at hz
    exact ⟨z, hz.1, hz.2⟩
  let A : {s : Finset (Fin n) // s.card = 2} := ⟨{u, z}, Finset.card_pair hzu.symm⟩
  let B : {s : Finset (Fin n) // s.card = 2} := ⟨{v, z}, Finset.card_pair hzv.symm⟩
  have hAB : A ≠ B := fun h ↦ by
    have huB : u ∈ B.1 := (congrArg Subtype.val h) ▸ Finset.mem_insert_self u _
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at huB
    rcases huB with rfl | rfl <;> contradiction
  obtain ⟨e, heS, hdiff⟩ := hS_res hAB
  obtain ⟨a, b, hab, he_eq⟩ := Finset.card_eq_two.mp e.2
  have hadj := pairsGraph_adj_of_mem heS hab he_eq
  have hu_not : u ∉ e.1 := fun hu_in ↦ by
    rw [he_eq, Finset.mem_insert, Finset.mem_singleton] at hu_in
    rcases hu_in with rfl | rfl
    · exact hu b hadj
    · exact hu a hadj.symm
  have hv_not : v ∉ e.1 := fun hv_in ↦ by
    rw [he_eq, Finset.mem_insert, Finset.mem_singleton] at hv_in
    rcases hv_in with rfl | rfl
    · exact hv b hadj
    · exact hv a hadj.symm
  have hsame : A.1 ∩ e.1 = B.1 ∩ e.1 := by
    ext x
    simp only [A, B, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hxe⟩
      · exact (hu_not hxe).elim
      · exact ⟨Or.inr rfl, hxe⟩
    · rintro ⟨rfl | rfl, hxe⟩
      · exact (hv_not hxe).elim
      · exact ⟨Or.inr rfl, hxe⟩
  exact hdiff (congrArg Finset.card hsame)

private lemma connectedComponent_ncard_ne_two_of_resolves {n : ℕ} (hn : 3 ≤ n)
    {S : Finset {s : Finset (Fin n) // s.card = 2}}
    (hS_res : ∀ ⦃A B : {s : Finset (Fin n) // s.card = 2}⦄, A ≠ B →
      ∃ e ∈ S, (A.1 ∩ e.1).card ≠ (B.1 ∩ e.1).card)
    (C : (pairsGraph S).ConnectedComponent) : C.supp.ncard ≠ 2 := by
  intro hC2
  let H := pairsGraph S
  have hC_fin : C.supp.Finite := Set.toFinite C.supp
  have hC_card : hC_fin.toFinset.card = 2 := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]; exact hC2
  obtain ⟨u, v, huv, hCeq⟩ := Finset.card_eq_two.mp hC_card
  have huC : H.connectedComponentMk u = C :=
    (C.mem_supp_iff u).mp (hC_fin.mem_toFinset.mp (hCeq ▸ Finset.mem_insert_self u _))
  have hvC : H.connectedComponentMk v = C :=
    (C.mem_supp_iff v).mp (hC_fin.mem_toFinset.mp
      (hCeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)))
  have hadj_uv : H.Adj u v := by
    obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.eq.mp (huC.trans hvC.symm)
    cases w with
    | nil => exact (huv rfl).elim
    | @cons _ x _ hux _ =>
      have hxC : x ∈ hC_fin.toFinset := hC_fin.mem_toFinset.mpr ((C.mem_supp_iff x).mpr
        (huC.symm ▸ (SimpleGraph.ConnectedComponent.sound hux.reachable).symm))
      rw [hCeq, Finset.mem_insert, Finset.mem_singleton] at hxC
      rcases hxC with rfl | rfl
      · exact (H.ne_of_adj hux rfl).elim
      · exact hux
  have hnb_uv : ∀ x : Fin n, H.Adj u x → x = v := fun x hux ↦ by
    have hxC : x ∈ hC_fin.toFinset := hC_fin.mem_toFinset.mpr ((C.mem_supp_iff x).mpr
      (huC.symm ▸ (SimpleGraph.ConnectedComponent.sound hux.reachable).symm))
    rw [hCeq, Finset.mem_insert, Finset.mem_singleton] at hxC
    rcases hxC with rfl | rfl
    · exact (H.ne_of_adj hux rfl).elim
    · rfl
  have hnb_vu : ∀ x : Fin n, H.Adj v x → x = u := fun x hvx ↦ by
    have hxC : x ∈ hC_fin.toFinset := hC_fin.mem_toFinset.mpr ((C.mem_supp_iff x).mpr
      (hvC.symm ▸ (SimpleGraph.ConnectedComponent.sound hvx.reachable).symm))
    rw [hCeq, Finset.mem_insert, Finset.mem_singleton] at hxC
    rcases hxC with rfl | rfl
    · rfl
    · exact (H.ne_of_adj hvx rfl).elim
  obtain ⟨z, hzu, hzv⟩ : ∃ z : Fin n, z ≠ u ∧ z ≠ v := by
    have hpos : 0 < (Finset.univ \ {u, v}).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, Finset.card_pair huv]; omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      not_or, true_and] at hz
    exact ⟨z, hz.1, hz.2⟩
  let A : {s : Finset (Fin n) // s.card = 2} := ⟨{u, z}, Finset.card_pair hzu.symm⟩
  let B : {s : Finset (Fin n) // s.card = 2} := ⟨{v, z}, Finset.card_pair hzv.symm⟩
  have hAB : A ≠ B := fun h ↦ by
    have huB : u ∈ B.1 := (congrArg Subtype.val h) ▸ Finset.mem_insert_self u _
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at huB
    rcases huB with rfl | rfl <;> contradiction
  obtain ⟨e, heS, hdiff⟩ := hS_res hAB
  obtain ⟨a, b, hab, he_eq⟩ := Finset.card_eq_two.mp e.2
  have hadj := pairsGraph_adj_of_mem heS hab he_eq
  by_cases he_uv : e.1 = {u, v}
  · have h1 : (A.1 ∩ e.1).card = 1 := by
      have : A.1 ∩ e.1 = {u} := by
        rw [he_uv]; ext x; simp only [A, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hx1 | hx1, hx2 | hx2⟩
          · exact hx1
          · exact hx1
          · exact (hzu (hx1.symm.trans hx2)).elim
          · exact (hzv (hx1.symm.trans hx2)).elim
        · intro hx; exact ⟨Or.inl hx, Or.inl hx⟩
      rw [this, Finset.card_singleton]
    have h2 : (B.1 ∩ e.1).card = 1 := by
      have : B.1 ∩ e.1 = {v} := by
        rw [he_uv]; ext x; simp only [B, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hx1 | hx1, hx2 | hx2⟩
          · exact hx1
          · exact hx1
          · exact (hzu (hx1.symm.trans hx2)).elim
          · exact (hzv (hx1.symm.trans hx2)).elim
        · intro hx; exact ⟨Or.inl hx, Or.inr hx⟩
      rw [this, Finset.card_singleton]
    exact hdiff (h1.trans h2.symm)
  · have hu_not : u ∉ e.1 := fun hu_in ↦ by
      rw [he_eq, Finset.mem_insert, Finset.mem_singleton] at hu_in
      rcases hu_in with rfl | rfl
      · have hb : b = v := hnb_uv b hadj; exact he_uv (by rw [he_eq, hb])
      · have ha : a = v := hnb_uv a hadj.symm
        exact he_uv (by rw [he_eq, ha, Finset.pair_comm])
    have hv_not : v ∉ e.1 := fun hv_in ↦ by
      rw [he_eq, Finset.mem_insert, Finset.mem_singleton] at hv_in
      rcases hv_in with rfl | rfl
      · have hb : b = u := hnb_vu b hadj
        exact he_uv (by rw [he_eq, hb, Finset.pair_comm])
      · have ha : a = u := hnb_vu a hadj.symm; exact he_uv (by rw [he_eq, ha])
    have hsame : A.1 ∩ e.1 = B.1 ∩ e.1 := by
      ext x
      simp only [A, B, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hxe⟩
        · exact (hu_not hxe).elim
        · exact ⟨Or.inr rfl, hxe⟩
      · rintro ⟨rfl | rfl, hxe⟩
        · exact (hv_not hxe).elim
        · exact ⟨Or.inr rfl, hxe⟩
    exact hdiff (congrArg Finset.card hsame)

private lemma not_k1_and_p3_of_resolves {n : ℕ}
    {S : Finset {s : Finset (Fin n) // s.card = 2}}
    (hS_res : ∀ ⦃A B : {s : Finset (Fin n) // s.card = 2}⦄, A ≠ B →
      ∃ e ∈ S, (A.1 ∩ e.1).card ≠ (B.1 ∩ e.1).card)
    {z : Fin n} (hz : ∀ x, ¬ (pairsGraph S).Adj z x)
    {C : (pairsGraph S).ConnectedComponent}
    (hC3 : C.supp.ncard = 3) (hCe2 : C.toSimpleGraph.edgeSet.ncard = 2) : False := by
  classical
  let H := pairsGraph S
  have hC_fin : C.supp.Finite := Set.toFinite C.supp
  have hC_card : hC_fin.toFinset.card = 3 := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]; exact hC3
  obtain ⟨a, b, c, hab, hac, hbc, hCeq⟩ := Finset.card_eq_three.mp hC_card
  have hmiss : ¬ (H.Adj a b ∧ H.Adj a c ∧ H.Adj b c) := by
    rintro ⟨h1, h2, h3⟩
    have haC : a ∈ C.supp := hC_fin.mem_toFinset.mp (hCeq ▸ by simp)
    have hbC : b ∈ C.supp := hC_fin.mem_toFinset.mp (hCeq ▸ by simp)
    have hcC : c ∈ C.supp := hC_fin.mem_toFinset.mp (hCeq ▸ by simp)
    let e1 : C.toSimpleGraph.edgeSet := ⟨s(⟨a, haC⟩, ⟨b, hbC⟩), h1⟩
    let e2 : C.toSimpleGraph.edgeSet := ⟨s(⟨a, haC⟩, ⟨c, hcC⟩), h2⟩
    let e3 : C.toSimpleGraph.edgeSet := ⟨s(⟨b, hbC⟩, ⟨c, hcC⟩), h3⟩
    have hne12 : e1 ≠ e2 := fun h ↦ by
      have := congrArg (fun e : C.toSimpleGraph.edgeSet ↦ (⟨b, hbC⟩ : C) ∈ e.1) h
      simp [e1, e2, Subtype.ext_iff, hab.symm, hbc] at this
    have hne13 : e1 ≠ e3 := fun h ↦ by
      have := congrArg (fun e : C.toSimpleGraph.edgeSet ↦ (⟨a, haC⟩ : C) ∈ e.1) h
      simp [e1, e3, Subtype.ext_iff, hab, hac] at this
    have hne23 : e2 ≠ e3 := fun h ↦ by
      have := congrArg (fun e : C.toSimpleGraph.edgeSet ↦ (⟨a, haC⟩ : C) ∈ e.1) h
      simp [e2, e3, Subtype.ext_iff, hab, hac] at this
    have h3_le : 3 ≤ Fintype.card C.toSimpleGraph.edgeSet := by
      have hsub : ({e1, e2, e3} : Finset C.toSimpleGraph.edgeSet).card ≤
          (Finset.univ : Finset C.toSimpleGraph.edgeSet).card := Finset.card_le_univ _
      rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]), Finset.card_pair hne23,
        Finset.card_univ] at hsub
      exact hsub
    have hncard : C.toSimpleGraph.edgeSet.ncard = Fintype.card C.toSimpleGraph.edgeSet := by
      rw [← Nat.card_eq_fintype_card]; rfl
    omega
  have hcase : ∀ p q r : Fin n, p ≠ q → p ≠ r → q ≠ r →
      hC_fin.toFinset = {p, q, r} → ¬ H.Adj p r → H.Adj p q → H.Adj q r → False := by
    intro p q r hpq hpr hqr hCeq' hnot_pr hpq_adj _
    have hz_not_C : z ∉ hC_fin.toFinset := by
      intro hzc
      have hzc' := (C.mem_supp_iff z).mp (hC_fin.mem_toFinset.mp hzc)
      have hpc' := (C.mem_supp_iff p).mp (hC_fin.mem_toFinset.mp (hCeq' ▸ by simp))
      obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.eq.mp (hzc'.trans hpc'.symm)
      cases w with
      | nil => exact hz q hpq_adj
      | @cons _ w _ hzw _ => exact hz w hzw
    have hzq : z ≠ q := fun h ↦ hz_not_C (hCeq' ▸ by simp [h])
    let A : {s : Finset (Fin n) // s.card = 2} := ⟨{q, z}, Finset.card_pair hzq.symm⟩
    let B : {s : Finset (Fin n) // s.card = 2} := ⟨{p, r}, Finset.card_pair hpr⟩
    have hAB : A ≠ B := fun h ↦ by
      have hzB : z ∈ B.1 := (congrArg Subtype.val h) ▸ Finset.mem_insert_of_mem
        (Finset.mem_singleton_self z)
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hzB
      rcases hzB with rfl | rfl <;> exact hz_not_C (hCeq' ▸ by simp)
    obtain ⟨e, heS, hdiff⟩ := hS_res hAB
    obtain ⟨u, v, huv, he_eq⟩ := Finset.card_eq_two.mp e.2
    have hadj := pairsGraph_adj_of_mem heS huv he_eq
    have hz_not_e : z ∉ e.1 := fun hze ↦ by
      rw [he_eq, Finset.mem_insert, Finset.mem_singleton] at hze
      rcases hze with rfl | rfl
      · exact hz v hadj
      · exact hz u hadj.symm
    by_cases hq_e : q ∈ e.1
    · have hq_in : q ∈ hC_fin.toFinset := hCeq' ▸ by simp
      have hqc := (C.mem_supp_iff q).mp (hC_fin.mem_toFinset.mp hq_in)
      have hcomp_u : H.connectedComponentMk u = C := by
        rw [he_eq, Finset.mem_insert, Finset.mem_singleton] at hq_e
        rcases hq_e with rfl | rfl
        · exact hqc
        · exact (SimpleGraph.ConnectedComponent.sound hadj.reachable).trans hqc
      have hu_in : u ∈ hC_fin.toFinset :=
        hC_fin.mem_toFinset.mpr ((C.mem_supp_iff u).mpr hcomp_u)
      have hv_in : v ∈ hC_fin.toFinset :=
        hC_fin.mem_toFinset.mpr ((C.mem_supp_iff v).mpr
          ((SimpleGraph.ConnectedComponent.sound hadj.reachable).symm.trans hcomp_u))
      rw [hCeq'] at hu_in hv_in
      have he_sub : e.1 = {p, q} ∨ e.1 = {q, r} := by
        rw [he_eq] at hq_e ⊢
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in hv_in hq_e
        rcases hq_e with rfl | rfl
        · rcases hv_in with rfl | rfl | rfl
          · exact Or.inl (Finset.pair_comm _ _)
          · exact (huv rfl).elim
          · exact Or.inr rfl
        · rcases hu_in with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact (huv rfl).elim
          · exact Or.inr (Finset.pair_comm _ _)
      rcases he_sub with he1 | he1
      · have h1 : (A.1 ∩ e.1).card = 1 := by
          have : A.1 ∩ e.1 = {q} := by
            rw [he1]; ext x; simp only [A, Finset.mem_inter, Finset.mem_insert,
              Finset.mem_singleton]
            constructor
            · rintro ⟨hx1 | hx1, hx2 | hx2⟩
              · exact hx1
              · exact hx1
              · exact (hz_not_C (hCeq' ▸ by simp [hx1.symm.trans hx2])).elim
              · exact (hzq (hx1.symm.trans hx2)).elim
            · intro hx; exact ⟨Or.inl hx, Or.inr hx⟩
          rw [this, Finset.card_singleton]
        have h2 : (B.1 ∩ e.1).card = 1 := by
          have : B.1 ∩ e.1 = {p} := by
            rw [he1]; ext x; simp only [B, Finset.mem_inter, Finset.mem_insert,
              Finset.mem_singleton]
            constructor
            · rintro ⟨hx1 | hx1, hx2 | hx2⟩
              · exact hx1
              · exact hx1
              · exact (hpr (hx2.symm.trans hx1)).elim
              · exact (hqr (hx2.symm.trans hx1)).elim
            · intro hx; exact ⟨Or.inl hx, Or.inl hx⟩
          rw [this, Finset.card_singleton]
        exact hdiff (h1.trans h2.symm)
      · have h1 : (A.1 ∩ e.1).card = 1 := by
          have : A.1 ∩ e.1 = {q} := by
            rw [he1]; ext x; simp only [A, Finset.mem_inter, Finset.mem_insert,
              Finset.mem_singleton]
            constructor
            · rintro ⟨hx1 | hx1, hx2 | hx2⟩
              · exact hx1
              · exact hx1
              · exact (hzq (hx1.symm.trans hx2)).elim
              · exact (hz_not_C (hCeq' ▸ by simp [hx1.symm.trans hx2])).elim
            · intro hx; exact ⟨Or.inl hx, Or.inl hx⟩
          rw [this, Finset.card_singleton]
        have h2 : (B.1 ∩ e.1).card = 1 := by
          have : B.1 ∩ e.1 = {r} := by
            rw [he1]; ext x; simp only [B, Finset.mem_inter, Finset.mem_insert,
              Finset.mem_singleton]
            constructor
            · rintro ⟨hx1 | hx1, hx2 | hx2⟩
              · exact (hpq (hx1.symm.trans hx2)).elim
              · exact (hpr (hx1.symm.trans hx2)).elim
              · exact (hqr (hx2.symm.trans hx1)).elim
              · exact hx1
            · intro hx; exact ⟨Or.inr hx, Or.inr hx⟩
          rw [this, Finset.card_singleton]
        exact hdiff (h1.trans h2.symm)
    · have hnot_mem_pr : ∀ t ∈ ({p, r} : Finset (Fin n)), t ∉ e.1 := fun t ht hte ↦ by
        have ht_in : t ∈ hC_fin.toFinset := hCeq' ▸ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢; tauto
        have htc := (C.mem_supp_iff t).mp (hC_fin.mem_toFinset.mp ht_in)
        have huc : H.connectedComponentMk u = C := by
          rw [he_eq, Finset.mem_insert, Finset.mem_singleton] at hte
          rcases hte with rfl | rfl
          · exact htc
          · exact (SimpleGraph.ConnectedComponent.sound hadj.reachable).trans htc
        have hvc : H.connectedComponentMk v = C :=
          (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm.trans huc
        have hu_in : u ∈ hC_fin.toFinset := hC_fin.mem_toFinset.mpr ((C.mem_supp_iff u).mpr huc)
        have hv_in : v ∈ hC_fin.toFinset := hC_fin.mem_toFinset.mpr ((C.mem_supp_iff v).mpr hvc)
        rw [hCeq'] at hu_in hv_in
        rw [he_eq, Finset.mem_insert, Finset.mem_singleton] at hte hq_e
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht hu_in hv_in
        rcases ht with rfl | rfl
        · rcases hte with rfl | rfl
          · rcases hv_in with rfl | rfl | rfl
            · exact huv rfl
            · exact hq_e (Or.inr rfl)
            · exact hnot_pr hadj
          · rcases hu_in with rfl | rfl | rfl
            · exact huv rfl
            · exact hq_e (Or.inl rfl)
            · exact hnot_pr hadj.symm
        · rcases hte with rfl | rfl
          · rcases hv_in with rfl | rfl | rfl
            · exact hnot_pr hadj.symm
            · exact hq_e (Or.inr rfl)
            · exact huv rfl
          · rcases hu_in with rfl | rfl | rfl
            · exact hnot_pr hadj
            · exact hq_e (Or.inl rfl)
            · exact huv rfl
      have hp_not_e : p ∉ e.1 := hnot_mem_pr p (by simp)
      have hr_not_e : r ∉ e.1 := hnot_mem_pr r (by simp)
      have hA0 : A.1 ∩ e.1 = ∅ := Finset.disjoint_iff_inter_eq_empty.mp
        (Finset.disjoint_left.mpr fun x hxA hxe ↦ by
          simp only [A, Finset.mem_insert, Finset.mem_singleton] at hxA
          rcases hxA with rfl | rfl <;> contradiction)
      have hB0 : B.1 ∩ e.1 = ∅ := Finset.disjoint_iff_inter_eq_empty.mp
        (Finset.disjoint_left.mpr fun x hxB hxe ↦ by
          simp only [B, Finset.mem_insert, Finset.mem_singleton] at hxB
          rcases hxB with rfl | rfl <;> contradiction)
      exact hdiff (by rw [hA0, hB0])
  have ha_in : a ∈ C.supp := hC_fin.mem_toFinset.mp (hCeq ▸ Finset.mem_insert_self _ _)
  have hb_in : b ∈ C.supp := hC_fin.mem_toFinset.mp (hCeq ▸ by simp)
  have hc_in : c ∈ C.supp := hC_fin.mem_toFinset.mp (hCeq ▸ by simp)
  have hadj_of : ∀ x y : Fin n, x ≠ y → x ∈ C.supp → y ∈ C.supp →
      (∃ w ∈ hC_fin.toFinset, w ≠ x ∧ H.Adj x w) := fun x y hxy hx hy ↦ by
    have hr : H.Reachable x y := SimpleGraph.ConnectedComponent.eq.mp
      (((C.mem_supp_iff x).mp hx).trans ((C.mem_supp_iff y).mp hy).symm)
    obtain ⟨p⟩ := hr
    cases p with
    | nil => exact (hxy rfl).elim
    | @cons _ w _ hxw _ =>
      exact ⟨w, hC_fin.mem_toFinset.mpr ((C.mem_supp_iff w).mpr
        ((SimpleGraph.ConnectedComponent.sound hxw.reachable).symm.trans
          ((C.mem_supp_iff x).mp hx))), (H.ne_of_adj hxw).symm, hxw⟩
  have hconn_ab : H.Adj a b ∨ H.Adj a c := by
    obtain ⟨w, hw, hne, haw⟩ := hadj_of a b hab ha_in hb_in
    rw [hCeq] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact Or.inl haw
    · exact Or.inr haw
  have hconn_bc : H.Adj b a ∨ H.Adj b c := by
    obtain ⟨w, hw, hne, hbw⟩ := hadj_of b c hbc hb_in hc_in
    rw [hCeq] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl hbw
    · exact (hne rfl).elim
    · exact Or.inr hbw
  by_cases hadj_ab : H.Adj a b
  · by_cases hadj_ac : H.Adj a c
    · have hnot_bc : ¬ H.Adj b c := fun h ↦ hmiss ⟨hadj_ab, hadj_ac, h⟩
      have hCeq' : hC_fin.toFinset = {b, a, c} := by
        rw [hCeq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      exact hcase b a c hab.symm hbc hac hCeq' hnot_bc hadj_ab.symm hadj_ac
    · have hadj_bc : H.Adj b c := by
        obtain ⟨w, hw, hne, hcw⟩ := hadj_of c a hac.symm hc_in ha_in
        rw [hCeq] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact (hadj_ac hcw.symm).elim
        · exact hcw.symm
        · exact (hne rfl).elim
      exact hcase a b c hab hac hbc hCeq hadj_ac hadj_ab hadj_bc
  · have hadj_ac : H.Adj a c := hconn_ab.resolve_left hadj_ab
    have hadj_bc : H.Adj b c := hconn_bc.resolve_left (fun h ↦ hadj_ab h.symm)
    have hCeq' : hC_fin.toFinset = {a, c, b} := by
      rw [hCeq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    exact hcase a c b hac hab hbc.symm hCeq' hadj_ab hadj_ac hadj_bc.symm

/-- Given a metric generator `S` of `johnsonGraph (Fin n) 2` (`n ≥ 6`), construct the simple
graph `H` on `Fin n` whose edges are the pairs in `S`, and show `⌈2n / 3⌉ ≤ S.card`. -/
theorem card_ge_ceil_two_mul_div_three_of_isMetricGenerator_johnsonGraph_two
    {n : ℕ} (hn : 6 ≤ n) {S : Finset {s : Finset (Fin n) // s.card = 2}}
    (hS : (SimpleGraph.johnsonGraph (Fin n) 2).IsMetricGenerator (S : Set _)) :
    ⌈(2 * (n : ℚ)) / 3⌉₊ ≤ S.card := by
  classical
  let H := pairsGraph S
  have hS_card : S.card = H.edgeSet.ncard := card_pairsGraph_edgeSet S
  have hS_res : ∀ ⦃A B : {s : Finset (Fin n) // s.card = 2}⦄, A ≠ B →
      ∃ e ∈ S, (A.1 ∩ e.1).card ≠ (B.1 ∩ e.1).card := by
    intro A B hne
    have hconn := SimpleGraph.connected_johnsonGraph (V := Fin n) (r := 2) (by simpa using by omega)
    obtain ⟨e, he, hdist⟩ := (hconn.isMetricGenerator_iff_dist _).mp hS hne
    refine ⟨e, he, fun hcard ↦ hdist ?_⟩
    rw [SimpleGraph.dist_johnsonGraph, SimpleGraph.dist_johnsonGraph,
      Finset.inter_comm e.1 A.1, Finset.inter_comm e.1 B.1, hcard]
  have h_not_two_isol := not_two_isolated_of_resolves (by omega) hS_res
  have hno_k2 := connectedComponent_ncard_ne_two_of_resolves (by omega) hS_res
  have hcomp_card_ge : ∀ C : H.ConnectedComponent,
      C.supp.ncard - 1 ≤ C.toSimpleGraph.edgeSet.ncard := by
    intro C
    have hcard := C.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
    have hnat_v : Nat.card C = C.supp.ncard := (C.ncard_supp).symm
    have hnat_e : Nat.card C.toSimpleGraph.edgeSet = C.toSimpleGraph.edgeSet.ncard := rfl
    omega
  have hsum_edges : ∑ C : H.ConnectedComponent, C.toSimpleGraph.edgeSet.ncard = H.edgeSet.ncard :=
    H.sum_connectedComponent_ncard_edgeSet
  have hsum_verts : ∑ C : H.ConnectedComponent, C.supp.ncard = n := by
    simpa [Nat.card_fin] using H.sum_connectedComponent_ncard_supp
  let w : H.ConnectedComponent → ℤ :=
    fun C ↦ 3 * (C.toSimpleGraph.edgeSet.ncard : ℤ) - 2 * (C.supp.ncard : ℤ)
  have hsum_w : ∑ C : H.ConnectedComponent, w C = 3 * (H.edgeSet.ncard : ℤ) - 2 * (n : ℤ) := by
    simp only [w, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum,
      hsum_edges, hsum_verts]
  have h_isol_of_ncard_one : ∀ C : H.ConnectedComponent, C.supp.ncard = 1 →
      ∃ z : Fin n, C.supp = {z} ∧ ∀ x, ¬ H.Adj z x := by
    intro C hC1
    have hC_fin : C.supp.Finite := Set.toFinite C.supp
    have hC_card : hC_fin.toFinset.card = 1 := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]; exact hC1
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hC_card
    have hz_supp : C.supp = {z} := by
      rw [← Set.Finite.coe_toFinset hC_fin, hz, Finset.coe_singleton]
    refine ⟨z, hz_supp, fun x hzx ↦ ?_⟩
    have hzC : H.connectedComponentMk z = C :=
      (C.mem_supp_iff z).mp (hz_supp ▸ Set.mem_singleton z)
    have hxC : x ∈ C.supp := (C.mem_supp_iff x).mpr
      ((SimpleGraph.ConnectedComponent.sound hzx.reachable).symm.trans hzC)
    rw [hz_supp, Set.mem_singleton_iff] at hxC
    subst hxC
    exact H.ne_of_adj hzx rfl
  have hw_nonneg : 0 ≤ ∑ C : H.ConnectedComponent, w C := by
    by_cases hex1 : ∃ C₁ : H.ConnectedComponent, C₁.supp.ncard = 1
    · obtain ⟨C₁, hC₁⟩ := hex1
      obtain ⟨z, hz_supp, hz_isol⟩ := h_isol_of_ncard_one C₁ hC₁
      have huniq1 : ∀ C : H.ConnectedComponent, C.supp.ncard = 1 → C = C₁ := by
        intro C hC
        obtain ⟨y, hy_supp, hy_isol⟩ := h_isol_of_ncard_one C hC
        by_contra hne
        have hyz : y ≠ z := fun heq ↦ by
          have hyC : y ∈ C.supp := hy_supp ▸ Set.mem_singleton y
          have hzC : z ∈ C₁.supp := hz_supp ▸ Set.mem_singleton z
          exact hne (((C.mem_supp_iff y).mp hyC).symm.trans (heq ▸ (C₁.mem_supp_iff z).mp hzC))
        exact h_not_two_isol ⟨y, z, hyz, hy_isol, hz_isol⟩
      have hother_ge : ∀ C : H.ConnectedComponent, C ≠ C₁ → 1 ≤ w C := by
        intro C hCne
        have h1 : C.supp.ncard ≠ 1 := fun h1 ↦ hCne (huniq1 C h1)
        have h2 : C.supp.ncard ≠ 2 := hno_k2 C
        have h0 : C.supp.ncard ≠ 0 := by
          obtain ⟨u, hu⟩ := C.nonempty_supp
          have := (Set.ncard_pos (Set.toFinite C.supp)).mpr ⟨u, hu⟩
          omega
        have hge3 : 3 ≤ C.supp.ncard := by omega
        have he := hcomp_card_ge C
        by_cases h3 : C.supp.ncard = 3
        · have hne2 : C.toSimpleGraph.edgeSet.ncard ≠ 2 := fun h2' ↦
            not_k1_and_p3_of_resolves hS_res hz_isol h3 h2'
          have hge3e : 3 ≤ C.toSimpleGraph.edgeSet.ncard := by omega
          dsimp only [w]; omega
        · dsimp only [w]; omega
      let rest := (Finset.univ : Finset H.ConnectedComponent).erase C₁
      have hrest_nonempty : rest.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have huniv : (Finset.univ : Finset H.ConnectedComponent) = {C₁} :=
          Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ C₁, fun C _ ↦ by
            by_contra hne
            have : C ∈ rest := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ C⟩
            rw [hempty] at this; simp at this⟩
        have hsum_n : C₁.supp.ncard = n := by simpa [huniv] using hsum_verts
        omega
      by_cases hrest_card : rest.card = 1
      · obtain ⟨C₂, hC₂⟩ := Finset.card_eq_one.mp hrest_card
        have hsum_v2 : C₁.supp.ncard + C₂.supp.ncard = n := by
          have := hsum_verts
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ C₁)] at this
          change C₁.supp.ncard + ∑ C ∈ rest, C.supp.ncard = n at this
          rw [hC₂, Finset.sum_singleton] at this
          exact this
        have hC₂_ge5 : 5 ≤ C₂.supp.ncard := by omega
        have he₂ := hcomp_card_ge C₂
        have hw1 : -2 ≤ w C₁ := by dsimp only [w]; omega
        have hw2 : 2 ≤ w C₂ := by dsimp only [w]; omega
        have hsum2 : ∑ C : H.ConnectedComponent, w C = w C₁ + w C₂ := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ C₁)]
          change w C₁ + ∑ C ∈ rest, w C = w C₁ + w C₂
          rw [hC₂, Finset.sum_singleton]
        omega
      · have hrest_ge2 : 2 ≤ rest.card := by
          have := Finset.card_pos.mpr hrest_nonempty
          omega
        have hsum_rest : (2 : ℤ) ≤ ∑ C ∈ rest, w C := by
          calc (2 : ℤ) ≤ (rest.card : ℤ) := by exact_mod_cast hrest_ge2
            _ = ∑ _ ∈ rest, (1 : ℤ) := by simp
            _ ≤ ∑ C ∈ rest, w C := Finset.sum_le_sum fun C hC ↦
                hother_ge C (Finset.mem_erase.mp hC).1
        have hw1 : -2 ≤ w C₁ := by dsimp only [w]; omega
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ C₁)]
        change 0 ≤ w C₁ + ∑ C ∈ rest, w C
        omega
    · push Not at hex1
      refine Finset.sum_nonneg fun C _ ↦ ?_
      have h0 : C.supp.ncard ≠ 0 := by
        obtain ⟨u, hu⟩ := C.nonempty_supp
        have := (Set.ncard_pos (Set.toFinite C.supp)).mpr ⟨u, hu⟩
        omega
      have h1 : C.supp.ncard ≠ 1 := hex1 C
      have h2 : C.supp.ncard ≠ 2 := hno_k2 C
      have hge3 : 3 ≤ C.supp.ncard := by omega
      have he := hcomp_card_ge C
      dsimp only [w]
      omega
  rw [hsum_w] at hw_nonneg
  rw [hS_card, ceil_two_mul_div_three_eq]
  omega

/-- For `n ≥ 6`, every metric generator of `kneserGraph (Fin n) 2` has cardinality at least
`⌈2n / 3⌉`. -/
theorem card_ge_ceil_two_mul_div_three_of_isMetricGenerator_kneserGraph_two
    {n : ℕ} (hn : 6 ≤ n) {S : Finset {s : Finset (Fin n) // s.card = 2}}
    (hS : (SimpleGraph.kneserGraph (Fin n) 2).IsMetricGenerator (S : Set _)) :
    ⌈(2 * (n : ℚ)) / 3⌉₊ ≤ S.card := by
  have hj_gen : (SimpleGraph.johnsonGraph (Fin n) 2).IsMetricGenerator (S : Set _) := by
    have hconn_J :=
      SimpleGraph.connected_johnsonGraph (V := Fin n) (r := 2) (by simpa using by omega)
    have hconn_K := connected_kneserGraph (V := Fin n) (k := 2) (by omega) (by simpa using by omega)
    rw [hconn_J.isMetricGenerator_iff_dist]
    rw [hconn_K.isMetricGenerator_iff_dist] at hS
    intro A B hne
    by_cases hA : A ∈ S
    · refine ⟨A, hA, ?_⟩
      rw [SimpleGraph.dist_self]
      exact (hconn_J.pos_dist_of_ne hne).ne
    · by_cases hB : B ∈ S
      · refine ⟨B, hB, ?_⟩
        rw [SimpleGraph.dist_self]
        exact (hconn_J.pos_dist_of_ne hne.symm).ne'
      · obtain ⟨X, hX, hdK⟩ := hS hne
        have hAX : A ≠ X := fun h ↦ hA (h ▸ hX)
        have hBX : B ≠ X := fun h ↦ hB (h ▸ hX)
        refine ⟨X, hX, ?_⟩
        rw [SimpleGraph.dist_comm (u := X) (v := A),
          SimpleGraph.dist_comm (u := X) (v := B)] at hdK ⊢
        rw [dist_kneserGraph_two_add_dist_johnsonGraph_two (by simpa using by omega) hAX,
          dist_kneserGraph_two_add_dist_johnsonGraph_two (by simpa using by omega) hBX] at hdK
        have hleA : (SimpleGraph.johnsonGraph (Fin n) 2).dist A X ≤ 2 := by
          rw [SimpleGraph.dist_johnsonGraph]; omega
        have hleB : (SimpleGraph.johnsonGraph (Fin n) 2).dist B X ≤ 2 := by
          rw [SimpleGraph.dist_johnsonGraph]; omega
        omega
  exact card_ge_ceil_two_mul_div_three_of_isMetricGenerator_johnsonGraph_two hn hj_gen

/-- Exact metric dimension of the Johnson graph on `2`-subsets of `Fin n`: for `n ≥ 6`,
`(SimpleGraph.johnsonGraph (Fin n) 2).metricDim = ⌈2 * n / 3⌉₊`. -/
theorem metricDim_johnsonGraph_two_fin {n : ℕ} (hn : 6 ≤ n) :
    (SimpleGraph.johnsonGraph (Fin n) 2).metricDim = ⌈(2 * (n : ℚ)) / 3⌉₊ := by
  refine le_antisymm ?_ ?_
  · exact (SimpleGraph.metricDim_le_of_isMetricGenerator
      (isMetricGenerator_johnsonGraph_two_baileyCameronSet (by omega))).trans_eq
      (card_baileyCameronSet (by omega))
  · obtain ⟨S, hcard, hS⟩ := (SimpleGraph.johnsonGraph (Fin n) 2).exists_finset_card_eq_metricDim
    exact hcard ▸ card_ge_ceil_two_mul_div_three_of_isMetricGenerator_johnsonGraph_two hn hS

/-- Exact metric dimension of the Kneser graph on `2`-subsets of `Fin n`: for `n ≥ 6`,
`(SimpleGraph.kneserGraph (Fin n) 2).metricDim = ⌈2 * n / 3⌉₊`. -/
theorem metricDim_kneserGraph_two_fin {n : ℕ} (hn : 6 ≤ n) :
    (SimpleGraph.kneserGraph (Fin n) 2).metricDim = ⌈(2 * (n : ℚ)) / 3⌉₊ := by
  refine le_antisymm ?_ ?_
  · exact (SimpleGraph.metricDim_le_of_isMetricGenerator
      (isMetricGenerator_kneserGraph_two_baileyCameronSet (by omega))).trans_eq
      (card_baileyCameronSet (by omega))
  · obtain ⟨S, hcard, hS⟩ := (SimpleGraph.kneserGraph (Fin n) 2).exists_finset_card_eq_metricDim
    exact hcard ▸ card_ge_ceil_two_mul_div_three_of_isMetricGenerator_kneserGraph_two hn hS

/-- General `Fintype V` version of `metricDim_johnsonGraph_two_fin`: for `6 ≤ Fintype.card V`,
$\beta(J(V, 2)) = \lceil 2 |V| / 3 \rceil$. -/
theorem metricDim_johnsonGraph_two {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 6 ≤ Fintype.card V) :
    (SimpleGraph.johnsonGraph V 2).metricDim = ⌈(2 * (Fintype.card V : ℚ)) / 3⌉₊ := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hiso : SimpleGraph.johnsonGraph V 2 ≃g SimpleGraph.johnsonGraph (Fin (Fintype.card V)) 2 :=
    SimpleGraph.johnsonGraphIso e 2
  rw [hiso.metricDim_eq, metricDim_johnsonGraph_two_fin hn]

/-- General `Fintype V` version of `metricDim_kneserGraph_two_fin`: for `6 ≤ Fintype.card V`,
$\beta(K(V, 2)) = \lceil 2 |V| / 3 \rceil$. -/
theorem metricDim_kneserGraph_two {V : Type*} [Fintype V] (hn : 6 ≤ Fintype.card V) :
    (SimpleGraph.kneserGraph V 2).metricDim = ⌈(2 * (Fintype.card V : ℚ)) / 3⌉₊ := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hiso : SimpleGraph.kneserGraph V 2 ≃g SimpleGraph.kneserGraph (Fin (Fintype.card V)) 2 :=
    SimpleGraph.kneserGraphIso e 2
  rw [hiso.metricDim_eq, metricDim_kneserGraph_two_fin hn]

private lemma card_ge_three_of_isMetricGenerator_johnson_fin_four
    (S : Finset {s : Finset (Fin 4) // s.card = 2})
    (hS : ∀ A B : {s : Finset (Fin 4) // s.card = 2}, A ≠ B →
      ∃ X ∈ S, (A.1 ∩ X.1).card ≠ (B.1 ∩ X.1).card) :
    3 ≤ S.card := by
  by_contra hlt
  have hle2 : S.card ≤ 2 := by omega
  have hzero : ¬ ∃ X Y : {s : Finset (Fin 4) // s.card = 2},
      ∀ A B : {s : Finset (Fin 4) // s.card = 2}, A ≠ B →
        (A.1 ∩ X.1).card ≠ (B.1 ∩ X.1).card ∨ (A.1 ∩ Y.1).card ≠ (B.1 ∩ Y.1).card := by
    decide
  rcases (show S.card = 0 ∨ S.card = 1 ∨ S.card = 2 by omega) with h0 | h1 | h2
  · rw [Finset.card_eq_zero.mp h0] at hS
    obtain ⟨X, hX, _⟩ := hS ⟨{0, 1}, by decide⟩ ⟨{0, 2}, by decide⟩ (by decide)
    simp at hX
  · obtain ⟨X, rfl⟩ := Finset.card_eq_one.mp h1
    exact hzero ⟨X, X, fun A B hne ↦ by
      obtain ⟨Z, hZ, hd⟩ := hS A B hne
      simp only [Finset.mem_singleton] at hZ
      exact Or.inl (hZ ▸ hd)⟩
  · obtain ⟨X, Y, -, rfl⟩ := Finset.card_eq_two.mp h2
    exact hzero ⟨X, Y, fun A B hne ↦ by
      obtain ⟨Z, hZ, hd⟩ := hS A B hne
      simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
      rcases hZ with rfl | rfl <;> [exact Or.inl hd; exact Or.inr hd]⟩

/-- Small benchmark value `β(J_{4,2}) = 3` (matching `⌈2 * 4 / 3⌉ = 3`). -/
theorem metricDim_johnsonGraph_fin_four_two :
    (SimpleGraph.johnsonGraph (Fin 4) 2).metricDim = 3 := by
  have hup : (SimpleGraph.johnsonGraph (Fin 4) 2).metricDim ≤ 3 :=
    (SimpleGraph.metricDim_le_of_isMetricGenerator
      (isMetricGenerator_johnsonGraph_two_baileyCameronSet (n := 4) (by omega))).trans_eq
      (by rw [card_baileyCameronSet (by omega), ceil_two_mul_div_three_eq])
  have hlow : 3 ≤ (SimpleGraph.johnsonGraph (Fin 4) 2).metricDim := by
    obtain ⟨S, hcard, hS⟩ := (SimpleGraph.johnsonGraph (Fin 4) 2).exists_finset_card_eq_metricDim
    rw [← hcard]
    have hconn := SimpleGraph.connected_johnsonGraph (V := Fin 4) (r := 2) (by simp)
    rw [hconn.isMetricGenerator_iff_dist] at hS
    refine card_ge_three_of_isMetricGenerator_johnson_fin_four S fun A B hne ↦ ?_
    obtain ⟨X, hX, hdist⟩ := hS hne
    refine ⟨X, hX, fun hcard_eq ↦ hdist ?_⟩
    rw [SimpleGraph.dist_johnsonGraph, SimpleGraph.dist_johnsonGraph,
      Finset.inter_comm X.1 A.1, Finset.inter_comm X.1 B.1, hcard_eq]
  omega

/-- Small benchmark value `β(J_{5,2}) = 3`, witnessed by the claw `{{0,1}, {0,2}, {0,3}}`. -/
theorem metricDim_johnsonGraph_fin_five_two :
    (SimpleGraph.johnsonGraph (Fin 5) 2).metricDim = 3 := by
  let S : Finset {s : Finset (Fin 5) // s.card = 2} :=
    {⟨{0, 1}, by decide⟩, ⟨{0, 2}, by decide⟩, ⟨{0, 3}, by decide⟩}
  have hS_gen : (SimpleGraph.johnsonGraph (Fin 5) 2).IsMetricGenerator (S : Set _) := by
    have hconn := SimpleGraph.connected_johnsonGraph (V := Fin 5) (r := 2) (by simp)
    rw [hconn.isMetricGenerator_iff_dist]
    have hdec : ∀ A B : {s : Finset (Fin 5) // s.card = 2}, A ≠ B →
        ∃ X ∈ S, (A.1 ∩ X.1).card ≠ (B.1 ∩ X.1).card := by decide
    intro A B hne
    obtain ⟨X, hX, hne_card⟩ := hdec A B hne
    refine ⟨X, hX, fun hdist ↦ hne_card ?_⟩
    rw [SimpleGraph.dist_johnsonGraph, SimpleGraph.dist_johnsonGraph] at hdist
    have hA : (A.1 ∩ X.1).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq A.2
    have hB : (B.1 ∩ X.1).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq B.2
    rw [Finset.inter_comm X.1 A.1, Finset.inter_comm X.1 B.1] at hdist
    omega
  have hup : (SimpleGraph.johnsonGraph (Fin 5) 2).metricDim ≤ 3 :=
    (SimpleGraph.metricDim_le_of_isMetricGenerator hS_gen).trans (by decide : S.card ≤ 3)
  have hlow : 3 ≤ (SimpleGraph.johnsonGraph (Fin 5) 2).metricDim := by
    obtain ⟨T, hcard, hT⟩ := (SimpleGraph.johnsonGraph (Fin 5) 2).exists_finset_card_eq_metricDim
    rw [← hcard]
    by_contra hlt
    have hconn := SimpleGraph.connected_johnsonGraph (V := Fin 5) (r := 2) (by simp)
    rw [hconn.isMetricGenerator_iff_dist] at hT
    have hzero : ¬ ∃ X Y : {s : Finset (Fin 5) // s.card = 2},
        ∀ A B : {s : Finset (Fin 5) // s.card = 2}, A ≠ B →
          (A.1 ∩ X.1).card ≠ (B.1 ∩ X.1).card ∨ (A.1 ∩ Y.1).card ≠ (B.1 ∩ Y.1).card := by
      decide
    have hres : ∀ A B : {s : Finset (Fin 5) // s.card = 2}, A ≠ B →
        ∃ X ∈ T, (A.1 ∩ X.1).card ≠ (B.1 ∩ X.1).card := fun A B hne ↦ by
      obtain ⟨X, hX, hd⟩ := hT hne
      refine ⟨X, hX, fun hceq ↦ hd ?_⟩
      rw [SimpleGraph.dist_johnsonGraph, SimpleGraph.dist_johnsonGraph,
        Finset.inter_comm X.1 A.1, Finset.inter_comm X.1 B.1, hceq]
    rcases (show T.card = 0 ∨ T.card = 1 ∨ T.card = 2 by omega) with h0 | h1 | h2
    · rw [Finset.card_eq_zero.mp h0] at hres
      obtain ⟨X, hX, _⟩ := hres ⟨{0, 1}, by decide⟩ ⟨{0, 2}, by decide⟩ (by decide)
      simp at hX
    · obtain ⟨X, rfl⟩ := Finset.card_eq_one.mp h1
      exact hzero ⟨X, X, fun A B hne ↦ by
        obtain ⟨Z, hZ, hd⟩ := hres A B hne
        simp only [Finset.mem_singleton] at hZ
        exact Or.inl (hZ ▸ hd)⟩
    · obtain ⟨X, Y, -, rfl⟩ := Finset.card_eq_two.mp h2
      exact hzero ⟨X, Y, fun A B hne ↦ by
        obtain ⟨Z, hZ, hd⟩ := hres A B hne
        simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
        rcases hZ with rfl | rfl <;> [exact Or.inl hd; exact Or.inr hd]⟩
  omega

/-- Small benchmark value `β(K_{5,2}) = 3`, witnessed by `{{0,1}, {0,2}, {0,3}}`. -/
theorem metricDim_kneserGraph_fin_five_two :
    (SimpleGraph.kneserGraph (Fin 5) 2).metricDim = 3 := by
  let S : Finset {s : Finset (Fin 5) // s.card = 2} :=
    {⟨{0, 1}, by decide⟩, ⟨{0, 2}, by decide⟩, ⟨{0, 3}, by decide⟩}
  let dk : {s : Finset (Fin 5) // s.card = 2} → {s : Finset (Fin 5) // s.card = 2} → ℕ :=
    fun A B ↦ if A = B then 0 else if Disjoint A.1 B.1 then 1 else 2
  have hdk_eq : ∀ A B : {s : Finset (Fin 5) // s.card = 2},
      (SimpleGraph.kneserGraph (Fin 5) 2).dist A B = dk A B := by
    intro A B
    dsimp only [dk]
    by_cases hAB : A = B
    · subst hAB; simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hAB h).elim),
        dist_kneserGraph_two_add_dist_johnsonGraph_two (by simp) hAB,
        SimpleGraph.dist_johnsonGraph]
      by_cases hdisj : Disjoint A.1 B.1
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hdisj).elim),
          Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty]
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hdisj h).elim)]
        have hpos : 0 < (A.1 ∩ B.1).card :=
          Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hdisj)
        have hlt2 : (A.1 ∩ B.1).card < 2 := by
          by_contra hge
          have hle2 : (A.1 ∩ B.1).card ≤ 2 :=
            (Finset.card_le_card Finset.inter_subset_left).trans_eq A.2
          have heq2 : (A.1 ∩ B.1).card = 2 := by omega
          have hA : A.1 ∩ B.1 = A.1 :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [heq2, A.2])
          have hB : A.1 ∩ B.1 = B.1 :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [heq2, B.2])
          exact hAB (Subtype.ext (hA.symm.trans hB))
        omega
  have hS_gen : (SimpleGraph.kneserGraph (Fin 5) 2).IsMetricGenerator (S : Set _) := by
    have hconn := connected_kneserGraph (V := Fin 5) (k := 2) (by omega) (by simp)
    rw [hconn.isMetricGenerator_iff_dist]
    have hdec : ∀ A B : {s : Finset (Fin 5) // s.card = 2}, A ≠ B →
        ∃ X ∈ S, dk X A ≠ dk X B := by decide
    intro A B hne
    obtain ⟨X, hX, hd⟩ := hdec A B hne
    exact ⟨X, hX, by simpa only [hdk_eq] using hd⟩
  have hup : (SimpleGraph.kneserGraph (Fin 5) 2).metricDim ≤ 3 :=
    (SimpleGraph.metricDim_le_of_isMetricGenerator hS_gen).trans (by decide : S.card ≤ 3)
  have hlow : 3 ≤ (SimpleGraph.kneserGraph (Fin 5) 2).metricDim := by
    obtain ⟨T, hcard, hT⟩ := (SimpleGraph.kneserGraph (Fin 5) 2).exists_finset_card_eq_metricDim
    rw [← hcard]
    by_contra hlt
    have hconn := connected_kneserGraph (V := Fin 5) (k := 2) (by omega) (by simp)
    rw [hconn.isMetricGenerator_iff_dist] at hT
    have hzero : ¬ ∃ X Y : {s : Finset (Fin 5) // s.card = 2},
        ∀ A B : {s : Finset (Fin 5) // s.card = 2}, A ≠ B →
          dk X A ≠ dk X B ∨ dk Y A ≠ dk Y B := by decide
    rcases (show T.card = 0 ∨ T.card = 1 ∨ T.card = 2 by omega) with h0 | h1 | h2
    · rw [Finset.card_eq_zero.mp h0] at hT
      obtain ⟨X, hX, _⟩ := hT (show (⟨{0, 1}, by decide⟩ : {s : Finset (Fin 5) // s.card = 2}) ≠
        ⟨{0, 2}, by decide⟩ by decide)
      simp at hX
    · obtain ⟨X, rfl⟩ := Finset.card_eq_one.mp h1
      exact hzero ⟨X, X, fun A B hne ↦ by
        obtain ⟨Z, hZ, hd⟩ := hT hne
        simp only [Finset.mem_coe, Finset.mem_singleton] at hZ
        rw [hdk_eq, hdk_eq] at hd
        exact Or.inl (hZ ▸ hd)⟩
    · obtain ⟨X, Y, -, rfl⟩ := Finset.card_eq_two.mp h2
      exact hzero ⟨X, Y, fun A B hne ↦ by
        obtain ⟨Z, hZ, hd⟩ := hT hne
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hZ
        rw [hdk_eq, hdk_eq] at hd
        rcases hZ with rfl | rfl <;> [exact Or.inl hd; exact Or.inr hd]⟩
  omega

end MetricDimensionJohnsonKneser

end Papers.arxiv_2605_06837
