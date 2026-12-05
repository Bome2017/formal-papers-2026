module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Metrose Metsidik, Xian'an Jin, "Two
   conjectures on graphs and their edge-path matrices", arXiv:2608.15992,
   https://arxiv.org/abs/2608.15992. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15992.CactusBounds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_15992.ContractionRigidity

/-!
# Strict Edge-Count Corollary for `arXiv:2608.15992`

This module formalizes under standard Lean axioms the strict inequality corollary of Conjecture 1
from Section 2 of Metrose Metsidik and Xian'an Jin, "Two conjectures on graphs and their edge-path
matrices" (`arXiv:2608.15992`): whenever `edgePathMatrix G < q • offDiagOnes V`, the strict edge
bound `2 * G.edgeSet.ncard < (q + 1) * (Nat.card V - 1)` holds.

The proof establishes a generalized Mader equality-rigidity theorem: if `1 ≤ k`, `k + 2 ≤ n`,
`H.upperEdgeConnectivity ≤ k`, and `∑ x : Fin n, max k (H.degree x) = (k + 1) * (n - 1)`, then
every pair of vertices of degree at least `k` in `H` is `k`-edge-reachable.

## Main declarations

- `two_mul_ncard_edgeSet_lt_of_edgePathMatrix_lt`,
  `ncard_edgeSet_lt_of_edgePathMatrix_lt_rat`
- `strictBound_witness_pathGraph_four`

## Source correspondence

Corresponds to the second unnumbered corollary after Corollary `MC-11` in Section 2 of
`arXiv:2608.15992`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_15992

open Finset Matrix SimpleGraph
open scoped PaperLib.MatrixEntrywiseOrder

section RigidityInductionHelpers

private lemma isEdgeReachable_of_forall_cut_ge
    {V : Type*} [Fintype V] (H : SimpleGraph V) (k : ℕ) {x y : V}
    (hcut : ∀ C : Finset V, x ∈ C → y ∉ C → k ≤ TauCeti.pairCutCapacity H.unitPairCapacity C) :
    H.IsEdgeReachable k x y := by
  classical
  by_cases hxy : x = y
  · subst hxy; exact .rfl
  · rw [isEdgeReachable_iff_le_edgeReachability, H.edgeReachability_eq_pairMinimumValue hxy,
      Nat.cast_le]
    obtain ⟨C, hC⟩ :=
      TauCeti.TerminalCut.exists_minimum (TauCeti.pairCutCapacity H.unitPairCapacity)
        (Finset.disjoint_singleton.mpr hxy)
    obtain ⟨hxC, hyC⟩ := TauCeti.TerminalCut.isAdmissible_singleton.mp hC.admissible
    rw [hC.pairMinimumValue_eq]
    exact hcut C hxC hyC

private lemma pairCutCap_erase_eq_sum_compl_deg
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {D : Finset V} {x₀ : V} (hx₀ : x₀ ∈ D) :
    ∑ y ∈ Dᶜ, #(H.neighborFinset y ∩ D.erase x₀) + #(H.neighborFinset x₀ ∩ Dᶜ) =
      TauCeti.pairCutCapacity H.unitPairCapacity D := by
  have hm : TauCeti.pairCutCapacity H.unitPairCapacity D =
      #(H.neighborFinset x₀ ∩ Dᶜ) + ∑ x ∈ D.erase x₀, #(H.neighborFinset x ∩ Dᶜ) := by
    rw [pairCutCap_eq_sum_deg_compl, ← Finset.add_sum_erase D _ hx₀]
  have hswap :
      ∑ y ∈ Dᶜ, #(H.neighborFinset y ∩ D.erase x₀) =
        ∑ x ∈ D.erase x₀, #(H.neighborFinset x ∩ Dᶜ) := by
    let P₁ := (Dᶜ ×ˢ D.erase x₀).filter fun p ↦ H.Adj p.1 p.2
    let P₂ := (D.erase x₀ ×ˢ Dᶜ).filter fun p ↦ H.Adj p.1 p.2
    have h1 : ∑ y ∈ Dᶜ, #(H.neighborFinset y ∩ D.erase x₀) = #P₁ := by
      have heq : ∀ y ∈ Dᶜ, #(H.neighborFinset y ∩ D.erase x₀) =
          #((D.erase x₀).filter fun x ↦ H.Adj y x) := fun y _ ↦ by
        congr 1; ext x; simp [Finset.mem_inter, mem_neighborFinset, and_comm]
      rw [Finset.sum_congr rfl heq]
      simp only [P₁, Finset.card_filter, Finset.sum_product]
    have h2 : ∑ x ∈ D.erase x₀, #(H.neighborFinset x ∩ Dᶜ) = #P₂ := by
      have heq : ∀ x ∈ D.erase x₀, #(H.neighborFinset x ∩ Dᶜ) =
          #(Dᶜ.filter fun y ↦ H.Adj x y) := fun x _ ↦ by
        congr 1; ext y; simp [Finset.mem_inter, mem_neighborFinset, and_comm]
      rw [Finset.sum_congr rfl heq]
      simp only [P₂, Finset.card_filter, Finset.sum_product]
    have hbij : #P₁ = #P₂ := by
      refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [P₁, P₂, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
      · intro p₁ _ p₂ _ heq
        exact Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1
      · intro q hq
        simp only [P₁, P₂, Finset.mem_filter, Finset.mem_product] at hq ⊢
        exact ⟨(q.2, q.1), ⟨⟨hq.1.2, hq.1.1⟩, hq.2.symm⟩, rfl⟩
    rw [h1, hbij, ← h2]
  rw [hm, hswap, Nat.add_comm]

private lemma sum_max_degree_compl_le_contractSet
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {k : ℕ} (A : Finset V) [DecidableRel (contractSet H A).Adj]
    (hIH : ∑ p : Option (Aᶜ : Finset V), max k ((contractSet H A).degree p) ≤ (k + 1) * #Aᶜ)
    (hm_le : TauCeti.pairCutCapacity H.unitPairCapacity A ≤ k) :
    (contractSet H A).degree none + ∑ y ∈ Aᶜ, max k (H.degree y) + k ≤
      (k + 1) * #Aᶜ + TauCeti.pairCutCapacity H.unitPairCapacity A := by
  have hm_eq := pairCutCap_eq_sum_compl_deg H A
  have hdeg_none_eq := degree_contractSet_none H A
  have hdeg_none_le_m : (contractSet H A).degree none ≤
      TauCeti.pairCutCapacity H.unitPairCapacity A :=
    degree_contractSet_none_le_pairCutCap H A
  have hopt :
      k + ∑ y : (Aᶜ : Finset V), max k ((contractSet H A).degree (some y)) ≤ (k + 1) * #Aᶜ := by
    have hsplit :
        max k ((contractSet H A).degree none) +
            ∑ y : (Aᶜ : Finset V), max k ((contractSet H A).degree (some y)) =
          ∑ p : Option (Aᶜ : Finset V), max k ((contractSet H A).degree p) := by
      simp [Fintype.sum_option]
    rw [max_eq_left (hdeg_none_le_m.trans hm_le)] at hsplit
    exact hsplit.le.trans hIH
  have hpt : ∀ y : (Aᶜ : Finset V),
      max k (H.degree y.1) + (if ∃ x ∈ A, H.Adj x y.1 then 1 else 0) ≤
        max k ((contractSet H A).degree (some y)) + #(H.neighborFinset y.1 ∩ A) := by
    intro y
    have hdeg := degree_contractSet_some_eq H A y
    by_cases hex : ∃ x ∈ A, H.Adj x y.1
    · simp only [hex, ↓reduceIte] at hdeg ⊢
      obtain ⟨x, hxA, hxy⟩ := hex
      have hpos : 1 ≤ #(H.neighborFinset y.1 ∩ A) := Finset.card_pos.mpr
        ⟨x, Finset.mem_inter.mpr ⟨(H.mem_neighborFinset y.1 x).mpr hxy.symm, hxA⟩⟩
      rcases le_total k (H.degree y.1) with h1 | h1
      · rw [max_eq_right h1]; have := le_max_right k ((contractSet H A).degree (some y)); omega
      · rw [max_eq_left h1]; have := le_max_left k ((contractSet H A).degree (some y)); omega
    · simp only [hex, ↓reduceIte] at hdeg ⊢
      have hzero : #(H.neighborFinset y.1 ∩ A) = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro x hx
        obtain ⟨hxy, hxA⟩ := Finset.mem_inter.mp hx
        exact hex ⟨x, hxA, ((H.mem_neighborFinset y.1 x).mp hxy).symm⟩
      rw [hzero, add_zero, add_zero] at hdeg ⊢
      rw [hdeg]
  have hsum_pt := Finset.sum_le_sum (s := (Finset.univ : Finset (Aᶜ : Finset V))) fun y _ ↦ hpt y
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_pt
  have hl1 : ∑ y : (Aᶜ : Finset V), max k (H.degree y.1) = ∑ y ∈ Aᶜ, max k (H.degree y) :=
    Finset.sum_coe_sort Aᶜ (fun y ↦ max k (H.degree y))
  have hl2 : (∑ y : (Aᶜ : Finset V), if ∃ x ∈ A, H.Adj x y.1 then 1 else 0) =
      (contractSet H A).degree none := by
    rw [Finset.sum_coe_sort Aᶜ (fun y ↦ if ∃ x ∈ A, H.Adj x y then 1 else 0),
      ← Finset.card_filter, hdeg_none_eq]
  have hr2 : ∑ y : (Aᶜ : Finset V), #(H.neighborFinset y.1 ∩ A) =
      TauCeti.pairCutCapacity H.unitPairCapacity A := by
    rw [Finset.sum_coe_sort Aᶜ (fun y ↦ #(H.neighborFinset y ∩ A)), hm_eq]
  rw [hl1, hl2, hr2] at hsum_pt
  omega

private lemma sum_max_degree_A_le
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {k : ℕ} {A : Finset V} {u : V} (huA : u ∈ A) (hdu_ge : k ≤ H.degree u)
    (hA_notS : ∀ x ∈ A.erase u, H.degree x ≤ k) :
    ∑ x ∈ A, max k (H.degree x) ≤ (k + 1) * (#A - 1) + #(H.neighborFinset u ∩ Aᶜ) := by
  have hsplit_A := (Finset.add_sum_erase A (fun x ↦ max k (H.degree x)) huA).symm
  have herase_A : ∑ x ∈ A.erase u, max k (H.degree x) = (#A - 1) * k := by
    calc
      ∑ x ∈ A.erase u, max k (H.degree x) = ∑ _x ∈ A.erase u, k :=
        Finset.sum_congr rfl fun x hx ↦ max_eq_left (hA_notS x hx)
      _ = (#A - 1) * k := by rw [Finset.sum_const, Finset.card_erase_of_mem huA, smul_eq_mul]
  have hdu : H.degree u ≤ (#A - 1) + #(H.neighborFinset u ∩ Aᶜ) := by
    rw [deg_eq_inter_add_compl H u A]
    exact Nat.add_le_add_right (card_neighbor_inter_le_sub_one H huA) _
  have hmul : (k + 1) * (#A - 1) = (#A - 1) * k + (#A - 1) := by ring
  rw [hsplit_A, herase_A, max_eq_right hdu_ge, hmul]
  omega

private lemma one_le_card_inter_of_cut_lt
    {n k : ℕ} (hn : k + 2 ≤ n) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hkH : H.upperEdgeConnectivity ≤ k)
    (hsum_eq : ∑ x : Fin n, max k (H.degree x) = (k + 1) * (n - 1))
    {T : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ℕ}
    (hT : TauCeti.TerminalCut.IsCutTree (TauCeti.pairCutCapacity H.unitPairCapacity) T w)
    {c₀ d₀ x₀ : Fin n} (hc₀d₀ : T.Adj c₀ d₀) (hx₀D : x₀ ∈ T.edgeSide c₀ d₀)
    (hx₀_deg : k ≤ H.degree x₀)
    (hm_lt : TauCeti.pairCutCapacity H.unitPairCapacity (T.edgeSide c₀ d₀) < k) :
    (T.edgeSide c₀ d₀ ∩ Finset.univ.filter fun v : Fin n ↦ k + 1 ≤ H.degree v).Nonempty := by
  let S : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ k + 1 ≤ H.degree v
  let D : Finset (Fin n) := T.edgeSide c₀ d₀
  let m : ℕ := TauCeti.pairCutCapacity H.unitPairCapacity D
  have hm_lt' : m < k := hm_lt
  have hx₀D' : x₀ ∈ D := hx₀D
  by_contra hnone
  rw [Finset.not_nonempty_iff_eq_empty] at hnone
  have hdegD : ∀ x ∈ D, H.degree x ≤ k := fun x hxD ↦ by
    by_contra hgt
    have hxS : x ∈ D ∩ S := Finset.mem_inter.mpr ⟨hxD, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by omega⟩⟩
    rw [hnone] at hxS
    exact Finset.notMem_empty x hxS
  have hsumD : ∑ x ∈ D, max k (H.degree x) = #D * k := by
    calc
      ∑ x ∈ D, max k (H.degree x) = ∑ _x ∈ D, k :=
        Finset.sum_congr rfl fun x hx ↦ max_eq_left (hdegD x hx)
      _ = #D * k := by rw [Finset.sum_const, smul_eq_mul]
  let e₀ := #(H.neighborFinset x₀ ∩ Dᶜ)
  have hD_pos : 1 ≤ #D := Finset.card_pos.mpr ⟨x₀, hx₀D'⟩
  have hx₀_e₀ : k + 1 ≤ #D + e₀ := by
    have hsplit := deg_eq_inter_add_compl H x₀ D
    have hinter := card_neighbor_inter_le_sub_one H hx₀D'
    change H.degree x₀ = #(H.neighborFinset x₀ ∩ D) + e₀ at hsplit
    omega
  have he₀_le_m : e₀ ≤ m := by
    dsimp only [m, e₀]
    rw [pairCutCap_eq_sum_deg_compl H D]
    exact Finset.single_le_sum (f := fun x ↦ #(H.neighborFinset x ∩ Dᶜ))
      (fun _ _ ↦ Nat.zero_le _) hx₀D'
  have hsum_split :
      (∑ x ∈ D, max k (H.degree x)) + ∑ y ∈ Dᶜ, max k (H.degree y) =
        ∑ x : Fin n, max k (H.degree x) :=
    Finset.sum_add_sum_compl D fun x ↦ max k (H.degree x)
  have hDc_card : #D + #Dᶜ = n := by simp
  by_cases hDc_ge : k + 1 ≤ #Dᶜ
  · classical
    have hcard' : Fintype.card (Option (Dᶜ : Finset (Fin n))) = #Dᶜ + 1 := by
      rw [Fintype.card_option, Fintype.card_coe]
    let iso := (contractSet H D).overFinIso hcard'
    have hk_fin : ((contractSet H D).overFin hcard').upperEdgeConnectivity ≤ k := by
      rw [iso.upperEdgeConnectivity_eq]
      exact upperEdgeConnectivity_contractSet_le H hT hc₀d₀ hkH
    have hIH_fin := sum_max_degree_le_of_upperEdgeConnectivity_le
      ((contractSet H D).overFin hcard') (by rw [Fintype.card_fin]; omega) hk_fin
    have hIH : ∑ p : Option (Dᶜ : Finset (Fin n)), max k ((contractSet H D).degree p) ≤
        (k + 1) * #Dᶜ := by
      have hsum_iso :
          ∑ p : Option (Dᶜ : Finset (Fin n)), max k ((contractSet H D).degree p) =
            ∑ x : Fin (#Dᶜ + 1), max k (((contractSet H D).overFin hcard').degree x) :=
        Fintype.sum_equiv iso.toEquiv _ _ fun p ↦ by simp
      rw [hsum_iso]
      simpa using hIH_fin
    have hDc_bound := sum_max_degree_compl_le_contractSet H D hIH hm_lt'.le
    have he₀_le_none : e₀ ≤ (contractSet H D).degree none := by
      rw [degree_contractSet_none]
      refine Finset.card_le_card fun y hy ↦ ?_
      obtain ⟨hxy, hyDc⟩ := Finset.mem_inter.mp hy
      simp only [Finset.mem_filter]
      exact ⟨hyDc, x₀, hx₀D', (H.mem_neighborFinset x₀ y).mp hxy⟩
    change (contractSet H D).degree none + ∑ y ∈ Dᶜ, max k (H.degree y) + k ≤
      (k + 1) * #Dᶜ + m at hDc_bound
    rw [hsumD] at hsum_split
    have hsum_eq' := hsum_eq
    zify [hD_pos, show 1 ≤ n by omega] at hsum_split hsum_eq' hDc_card hx₀_e₀
    zify at he₀_le_none hDc_bound hm_lt'
    nlinarith
  · have hDc_le : #Dᶜ ≤ k := by omega
    let T₁ : Finset (Fin n) := Dᶜ.filter fun y ↦ k + 1 ≤ H.degree y
    by_cases hT₁0 : #T₁ = 0
    · have hT₁_empty : T₁ = ∅ := Finset.card_eq_zero.mp hT₁0
      have hDc_notS : ∀ y ∈ Dᶜ, max k (H.degree y) = k := fun y hyDc ↦ by
        refine max_eq_left ?_
        by_contra hgt
        have hyT₁ : y ∈ T₁ := Finset.mem_filter.mpr ⟨hyDc, by omega⟩
        rw [hT₁_empty] at hyT₁
        exact Finset.notMem_empty y hyT₁
      have hsumDc : ∑ y ∈ Dᶜ, max k (H.degree y) = #Dᶜ * k := by
        calc
          ∑ y ∈ Dᶜ, max k (H.degree y) = ∑ _y ∈ Dᶜ, k := Finset.sum_congr rfl hDc_notS
          _ = #Dᶜ * k := by rw [Finset.sum_const, smul_eq_mul]
      rw [hsumD, hsumDc] at hsum_split
      zify [show 1 ≤ n by omega] at hsum_split hsum_eq hDc_card hn
      nlinarith
    · have ht_pos : 1 ≤ #T₁ := Nat.pos_of_ne_zero hT₁0
      have ht_le_Dc : #T₁ ≤ #Dᶜ := Finset.card_le_card (Finset.filter_subset _ _)
      have hDc_split :
          ∑ y ∈ Dᶜ, max k (H.degree y) =
            (∑ y ∈ T₁, H.degree y) + (#Dᶜ - #T₁) * k := by
        have hdisj : Disjoint T₁ (Dᶜ \ T₁) := disjoint_sdiff_self_right
        have hunion : T₁ ∪ (Dᶜ \ T₁) = Dᶜ :=
          Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
        have hsum_u := Finset.sum_union hdisj (f := fun y ↦ max k (H.degree y))
        rw [hunion] at hsum_u
        rw [hsum_u]
        have h1 : ∑ y ∈ T₁, max k (H.degree y) = ∑ y ∈ T₁, H.degree y :=
          Finset.sum_congr rfl fun y hy ↦ max_eq_right (by
            have := (Finset.mem_filter.mp hy).2; omega)
        have h2 : ∑ y ∈ Dᶜ \ T₁, max k (H.degree y) = (#Dᶜ - #T₁) * k := by
          calc
            ∑ y ∈ Dᶜ \ T₁, max k (H.degree y) = ∑ _y ∈ Dᶜ \ T₁, k := by
              refine Finset.sum_congr rfl fun y hy ↦ max_eq_left ?_
              obtain ⟨hyDc, hyT₁⟩ := Finset.mem_sdiff.mp hy
              by_contra hgt
              exact hyT₁ (Finset.mem_filter.mpr ⟨hyDc, by omega⟩)
            _ = #(Dᶜ \ T₁) * k := by rw [Finset.sum_const, smul_eq_mul]
            _ = (#Dᶜ - #T₁) * k := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _)]
        rw [h1, h2]
      have hpt_T₁ : ∀ y ∈ T₁, H.degree y ≤ #Dᶜ + #(H.neighborFinset y ∩ D.erase x₀) := by
        intro y hy
        have hyDc : y ∈ Dᶜ := (Finset.mem_filter.mp hy).1
        have hsplit_y := deg_eq_inter_add_compl H y Dᶜ
        rw [compl_compl] at hsplit_y
        have hinter_y := card_neighbor_inter_le_sub_one H hyDc
        have hcard_D : #(H.neighborFinset y ∩ D) ≤ #(H.neighborFinset y ∩ D.erase x₀) + 1 := by
          have hsub : H.neighborFinset y ∩ D ⊆ insert x₀ (H.neighborFinset y ∩ D.erase x₀) := by
            intro x hx
            obtain ⟨hxN, hxD⟩ := Finset.mem_inter.mp hx
            by_cases hxx₀ : x = x₀
            · subst hxx₀
              exact Finset.mem_insert_self x _
            · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hxN, Finset.mem_erase.mpr
                ⟨hxx₀, hxD⟩⟩)
          exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        have hDc_pos : 1 ≤ #Dᶜ := Finset.card_pos.mpr ⟨y, hyDc⟩
        omega
      have hsum_T₁_cut :
          ∑ y ∈ T₁, #(H.neighborFinset y ∩ D.erase x₀) + e₀ ≤ m := by
        have hsub : ∑ y ∈ T₁, #(H.neighborFinset y ∩ D.erase x₀) ≤
            ∑ y ∈ Dᶜ, #(H.neighborFinset y ∩ D.erase x₀) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        have hpe := pairCutCap_erase_eq_sum_compl_deg H hx₀D'
        change ∑ y ∈ Dᶜ, #(H.neighborFinset y ∩ D.erase x₀) + e₀ = m at hpe
        omega
      have hsum_T₁_deg : ∑ y ∈ T₁, H.degree y ≤ #T₁ * #Dᶜ + (m - e₀) := by
        calc
          ∑ y ∈ T₁, H.degree y ≤ ∑ y ∈ T₁, (#Dᶜ + #(H.neighborFinset y ∩ D.erase x₀)) :=
            Finset.sum_le_sum hpt_T₁
          _ = #T₁ * #Dᶜ + ∑ y ∈ T₁, #(H.neighborFinset y ∩ D.erase x₀) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
          _ ≤ #T₁ * #Dᶜ + (m - e₀) := by omega
      rw [hsumD] at hsum_split
      have hprod_nonneg : (0 : ℤ) ≤ ((#T₁ : ℤ) - 1) * ((k : ℤ) - #Dᶜ) :=
        mul_nonneg (by omega) (by omega)
      have hn1 : 1 ≤ n := by omega
      zify [ht_le_Dc, he₀_le_m, hD_pos, hn1] at hsum_T₁_deg hDc_split hsum_split hsum_eq
      zify [hD_pos, hn1] at hDc_card hx₀_e₀ hDc_le hm_lt'
      nlinarith

private lemma nat_sharp_mul_eq {a b : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b)
    (heq : a * b + 1 = a + b) : b = 1 := by
  by_contra hne
  have hb2 : 2 ≤ b := by omega
  have h1 : 2 * b ≤ a * b := Nat.mul_le_mul_right b ha
  have h2 : a * 2 ≤ a * b := Nat.mul_le_mul_left a hb2
  omega

private lemma sum_max_degree_small_compl_sharp
    {n k : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hsum_eq : ∑ x : Fin n, max k (H.degree x) = (k + 1) * (n - 1))
    {A : Finset (Fin n)} {u : Fin n}
    (huA : u ∈ A) (hdu_ge : k ≤ H.degree u) (hA_notS : ∀ x ∈ A.erase u, H.degree x ≤ k)
    (hm_le : TauCeti.pairCutCapacity H.unitPairCapacity A ≤ k)
    (hB_le : #Aᶜ ≤ k)
    (hBS_pos : 1 ≤ #(Aᶜ ∩ Finset.univ.filter fun v : Fin n ↦ k + 1 ≤ H.degree v)) :
    TauCeti.pairCutCapacity H.unitPairCapacity A = k ∧
      (2 ≤ #(Aᶜ ∩ Finset.univ.filter fun v : Fin n ↦ k + 1 ≤ H.degree v) →
        #Aᶜ = k ∧
          ∀ y ∈ Aᶜ ∩ Finset.univ.filter (fun v : Fin n ↦ k + 1 ≤ H.degree v),
            Aᶜ.erase y ⊆ H.neighborFinset y ∧ 2 ≤ #(H.neighborFinset y ∩ A)) := by
  let S : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ k + 1 ≤ H.degree v
  let BS : Finset (Fin n) := Aᶜ ∩ S
  let m : ℕ := TauCeti.pairCutCapacity H.unitPairCapacity A
  let mS : ℕ := ∑ y ∈ BS, #(H.neighborFinset y ∩ A)
  have hm_le' : m ≤ k := hm_le
  have hBS_pos' : 1 ≤ #BS := hBS_pos
  have h1_A : 1 ≤ #A := Finset.card_pos.mpr ⟨u, huA⟩
  have hsum_A := sum_max_degree_A_le H huA hdu_ge hA_notS
  have hdisj_BS : Disjoint BS (Aᶜ \ S) := by
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    exact (Finset.mem_sdiff.mp hy₂).2 (Finset.mem_inter.mp hy₁).2
  have hBS_union : BS ∪ (Aᶜ \ S) = Aᶜ := by
    rw [Finset.union_comm]; exact Finset.sdiff_union_inter Aᶜ S
  have hdeg_notS : ∀ y ∈ Aᶜ \ S, max k (H.degree y) = k := fun y hy ↦ by
    have hyS := (Finset.mem_sdiff.mp hy).2
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hyS
    exact max_eq_left (Nat.lt_succ_iff.mp hyS)
  have hpt_BS : ∀ y ∈ BS,
      max k (H.degree y) + (k + 1 - #Aᶜ) ≤ k + #(H.neighborFinset y ∩ A) := fun y hy ↦ by
    obtain ⟨hyB, hyS⟩ := Finset.mem_inter.mp hy
    have hdy_ge : k + 1 ≤ H.degree y := (Finset.mem_filter.mp hyS).2
    have hdy_split : H.degree y ≤ (#Aᶜ - 1) + #(H.neighborFinset y ∩ A) := by
      have hdeg := deg_eq_inter_add_compl H y Aᶜ
      rw [compl_compl] at hdeg
      rw [hdeg]
      exact Nat.add_le_add_right (card_neighbor_inter_le_sub_one H hyB) _
    have hB_pos : 1 ≤ #Aᶜ := Finset.card_pos.mpr ⟨y, hyB⟩
    rw [max_eq_right (by omega)]
    omega
  have hB_inS : ∑ y ∈ BS, max k (H.degree y) + #BS * (k + 1 - #Aᶜ) ≤ #BS * k + mS := by
    calc
      ∑ y ∈ BS, max k (H.degree y) + #BS * (k + 1 - #Aᶜ)
        = ∑ y ∈ BS, (max k (H.degree y) + (k + 1 - #Aᶜ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ y ∈ BS, (k + #(H.neighborFinset y ∩ A)) := Finset.sum_le_sum hpt_BS
      _ = #BS * k + mS := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  have hB_notS : ∑ y ∈ Aᶜ \ S, max k (H.degree y) = #(Aᶜ \ S) * k := by
    calc
      ∑ y ∈ Aᶜ \ S, max k (H.degree y) = ∑ _y ∈ Aᶜ \ S, k := Finset.sum_congr rfl hdeg_notS
      _ = #(Aᶜ \ S) * k := by rw [Finset.sum_const, smul_eq_mul]
  have hcard_B_split : #BS + #(Aᶜ \ S) = #Aᶜ := by
    rw [← Finset.card_union_of_disjoint hdisj_BS, hBS_union]
  have hB_split : ∑ y ∈ Aᶜ, max k (H.degree y) =
      (∑ y ∈ BS, max k (H.degree y)) + ∑ y ∈ Aᶜ \ S, max k (H.degree y) := by
    rw [← Finset.sum_union hdisj_BS, hBS_union]
  have hsum_B : ∑ y ∈ Aᶜ, max k (H.degree y) + #BS * (k + 1 - #Aᶜ) ≤ #Aᶜ * k + mS := by
    have hmul_c : #BS * k + #(Aᶜ \ S) * k = #Aᶜ * k := by
      rw [← Nat.add_mul, hcard_B_split]
    rw [hB_split, hB_notS]
    omega
  have hdu_B_le : #(H.neighborFinset u ∩ Aᶜ) + mS ≤ #BS + m := by
    have hNB_split :
        #(H.neighborFinset u ∩ Aᶜ) =
          #(H.neighborFinset u ∩ BS) + #(H.neighborFinset u ∩ (Aᶜ \ S)) := by
      have hdisj : Disjoint (H.neighborFinset u ∩ BS) (H.neighborFinset u ∩ (Aᶜ \ S)) := by
        rw [Finset.disjoint_left]
        intro y hy₁ hy₂
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hy₂).2).2
          (Finset.mem_inter.mp (Finset.mem_inter.mp hy₁).2).2
      rw [← Finset.card_union_of_disjoint hdisj, ← Finset.inter_union_distrib_left, hBS_union]
    have h1 : #(H.neighborFinset u ∩ BS) ≤ #BS := Finset.card_le_card Finset.inter_subset_right
    have h2 : #(H.neighborFinset u ∩ (Aᶜ \ S)) ≤ ∑ y ∈ Aᶜ \ S, #(H.neighborFinset y ∩ A) := by
      calc
        #(H.neighborFinset u ∩ (Aᶜ \ S)) = ∑ _y ∈ H.neighborFinset u ∩ (Aᶜ \ S), 1 := by simp
        _ ≤ ∑ y ∈ H.neighborFinset u ∩ (Aᶜ \ S), #(H.neighborFinset y ∩ A) := by
          refine Finset.sum_le_sum fun y hy ↦ ?_
          have huy := (H.mem_neighborFinset u y).mp (Finset.mem_inter.mp hy).1
          exact Finset.card_pos.mpr
            ⟨u, Finset.mem_inter.mpr ⟨(H.mem_neighborFinset y u).mpr huy.symm, huA⟩⟩
        _ ≤ ∑ y ∈ Aᶜ \ S, #(H.neighborFinset y ∩ A) :=
          Finset.sum_le_sum_of_subset Finset.inter_subset_right
    have hm_split : mS + ∑ y ∈ Aᶜ \ S, #(H.neighborFinset y ∩ A) = m := by
      dsimp only [m, mS]
      rw [pairCutCap_eq_sum_compl_deg H A, ← Finset.sum_union hdisj_BS, hBS_union]
    omega
  have hsum_split :
      (∑ x ∈ A, max k (H.degree x)) + ∑ y ∈ Aᶜ, max k (H.degree y) =
        ∑ x : Fin n, max k (H.degree x) :=
    Finset.sum_add_sum_compl A fun x ↦ max k (H.degree x)
  have hAB_card : #A + #Aᶜ = n := by simp
  have h1 : #BS + (k + 1 - #Aᶜ) ≤ #BS * (k + 1 - #Aᶜ) + 1 := by
    have hpos : 1 ≤ k + 1 - #Aᶜ := by omega
    obtain ⟨a', ha'⟩ : ∃ a', #BS = a' + 1 := ⟨#BS - 1, by omega⟩
    obtain ⟨b', hb'⟩ : ∃ b', k + 1 - #Aᶜ = b' + 1 := ⟨k + 1 - #Aᶜ - 1, by omega⟩
    rw [ha', hb']
    have : (a' + 1) * (b' + 1) + 1 = a' * b' + (a' + 1) + (b' + 1) := by ring
    omega
  have hmul_eq : (k + 1) * (#A - 1) + (#Aᶜ * k + #Aᶜ) = (k + 1) * (n - 1) := by
    zify [h1_A, show 1 ≤ n by omega]
    have hABz : (#A : ℤ) + (#Aᶜ : ℤ) = (n : ℤ) := by exact_mod_cast hAB_card
    rw [← hABz]; ring
  have hlin_total :
      (k + 1) * (n - 1) + #BS * (k + 1 - #Aᶜ) ≤
        (k + 1) * (#A - 1) + #Aᶜ * k + #BS + m := by
    omega
  have hkey_le : #BS * (k + 1 - #Aᶜ) + #Aᶜ ≤ #BS + m := by omega
  have hm_eq_k : m = k := by omega
  refine ⟨hm_eq_k, fun hBS2 ↦ ?_⟩
  have hBS2' : 2 ≤ #BS := hBS2
  have hB_sharp : #BS * (k + 1 - #Aᶜ) + 1 = #BS + (k + 1 - #Aᶜ) := by omega
  have hAc_eq : #Aᶜ = k := by
    have h1_eq := nat_sharp_mul_eq hBS2' (by omega) hB_sharp
    omega
  refine ⟨hAc_eq, fun y hyBS ↦ ?_⟩
  have hpt_eq :
      max k (H.degree y) + (k + 1 - #Aᶜ) = k + #(H.neighborFinset y ∩ A) := by
    by_contra hne
    have hlt : max k (H.degree y) + (k + 1 - #Aᶜ) < k + #(H.neighborFinset y ∩ A) :=
      lt_of_le_of_ne (hpt_BS y hyBS) hne
    have herase := Finset.sum_le_sum (s := BS.erase y) fun z hz ↦
      hpt_BS z (Finset.mem_erase.mp hz).2
    have hL := Finset.add_sum_erase BS (fun z ↦ max k (H.degree z) + (k + 1 - #Aᶜ)) hyBS
    have hR := Finset.add_sum_erase BS (fun z ↦ k + #(H.neighborFinset z ∩ A)) hyBS
    have hsum_inS_lt : ∑ z ∈ BS, max k (H.degree z) + #BS * (k + 1 - #Aᶜ) < #BS * k + mS := by
      have hl' : ∑ z ∈ BS, (max k (H.degree z) + (k + 1 - #Aᶜ)) =
          ∑ z ∈ BS, max k (H.degree z) + #BS * (k + 1 - #Aᶜ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      have hr' : ∑ z ∈ BS, (k + #(H.neighborFinset z ∩ A)) = #BS * k + mS := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      omega
    have hmul_c : #BS * k + #(Aᶜ \ S) * k = #Aᶜ * k := by
      rw [← Nat.add_mul, hcard_B_split]
    have hsum_B_lt : ∑ z ∈ Aᶜ, max k (H.degree z) + #BS * (k + 1 - #Aᶜ) < #Aᶜ * k + mS := by
      rw [hB_split, hB_notS]; omega
    omega
  obtain ⟨hyB, hyS⟩ := Finset.mem_inter.mp hyBS
  have hdy_ge : k + 1 ≤ H.degree y := (Finset.mem_filter.mp hyS).2
  have hsplit_y := deg_eq_inter_add_compl H y Aᶜ
  rw [compl_compl] at hsplit_y
  rw [max_eq_right (by omega), hAc_eq] at hpt_eq
  have hdeg_A_ge : 2 ≤ #(H.neighborFinset y ∩ A) := by omega
  have hdeg_Ac_eq : #(H.neighborFinset y ∩ Aᶜ) = #(Aᶜ.erase y) := by
    rw [Finset.card_erase_of_mem hyB]; omega
  have hsub_erase : H.neighborFinset y ∩ Aᶜ ⊆ Aᶜ.erase y := fun z hz ↦ by
    obtain ⟨hzN, hzB⟩ := Finset.mem_inter.mp hz
    exact Finset.mem_erase.mpr ⟨fun hzy ↦ H.notMem_neighborFinset_self y (hzy ▸ hzN), hzB⟩
  have heq_erase : H.neighborFinset y ∩ Aᶜ = Aᶜ.erase y :=
    Finset.eq_of_subset_of_card_le hsub_erase hdeg_Ac_eq.ge
  exact ⟨heq_erase ▸ Finset.inter_subset_left, hdeg_A_ge⟩

private lemma sum_max_degree_large_compl_sharp
    {n k : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hsum_eq : ∑ x : Fin n, max k (H.degree x) = (k + 1) * (n - 1))
    {A : Finset (Fin n)} {u : Fin n} [DecidableRel (contractSet H A).Adj]
    (huA : u ∈ A) (hdu_ge : k ≤ H.degree u) (hA_notS : ∀ x ∈ A.erase u, H.degree x ≤ k)
    (hm_le : TauCeti.pairCutCapacity H.unitPairCapacity A ≤ k)
    (hIH : ∑ p : Option (Aᶜ : Finset (Fin n)), max k ((contractSet H A).degree p) ≤
      (k + 1) * #Aᶜ) :
    TauCeti.pairCutCapacity H.unitPairCapacity A = k ∧
      (∑ p : Option (Aᶜ : Finset (Fin n)), max k ((contractSet H A).degree p) = (k + 1) * #Aᶜ) ∧
      ∀ y : (Aᶜ : Finset (Fin n)), k ≤ H.degree y.1 → k ≤ (contractSet H A).degree (some y) := by
  have hm_eq := pairCutCap_eq_sum_compl_deg H A
  have hdeg_none_eq := degree_contractSet_none H A
  have hdeg_none_le_m : (contractSet H A).degree none ≤
      TauCeti.pairCutCapacity H.unitPairCapacity A :=
    degree_contractSet_none_le_pairCutCap H A
  have hopt :
      k + ∑ y : (Aᶜ : Finset (Fin n)), max k ((contractSet H A).degree (some y)) =
        ∑ p : Option (Aᶜ : Finset (Fin n)), max k ((contractSet H A).degree p) := by
    have hsplit_opt :
        max k ((contractSet H A).degree none) +
            ∑ y : (Aᶜ : Finset (Fin n)), max k ((contractSet H A).degree (some y)) =
          ∑ p : Option (Aᶜ : Finset (Fin n)), max k ((contractSet H A).degree p) := by
      simp [Fintype.sum_option]
    rwa [max_eq_left (hdeg_none_le_m.trans hm_le)] at hsplit_opt
  have hpt : ∀ y : (Aᶜ : Finset (Fin n)),
      max k (H.degree y.1) + (if ∃ x ∈ A, H.Adj x y.1 then 1 else 0) ≤
        max k ((contractSet H A).degree (some y)) + #(H.neighborFinset y.1 ∩ A) := by
    intro y
    have hdeg := degree_contractSet_some_eq H A y
    by_cases hex : ∃ x ∈ A, H.Adj x y.1
    · simp only [hex, ↓reduceIte] at hdeg ⊢
      obtain ⟨x, hxA, hxy⟩ := hex
      have hpos : 1 ≤ #(H.neighborFinset y.1 ∩ A) := Finset.card_pos.mpr
        ⟨x, Finset.mem_inter.mpr ⟨(H.mem_neighborFinset y.1 x).mpr hxy.symm, hxA⟩⟩
      rcases le_total k (H.degree y.1) with h1 | h1
      · rw [max_eq_right h1]; have := le_max_right k ((contractSet H A).degree (some y)); omega
      · rw [max_eq_left h1]; have := le_max_left k ((contractSet H A).degree (some y)); omega
    · simp only [hex, ↓reduceIte] at hdeg ⊢
      have hzero : #(H.neighborFinset y.1 ∩ A) = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro x hx
        obtain ⟨hxy, hxA⟩ := Finset.mem_inter.mp hx
        exact hex ⟨x, hxA, ((H.mem_neighborFinset y.1 x).mp hxy).symm⟩
      rw [hzero, add_zero, add_zero] at hdeg ⊢
      rw [hdeg]
  have hsum_pt := Finset.sum_le_sum (s := (Finset.univ : Finset (Aᶜ : Finset (Fin n))))
    fun y _ ↦ hpt y
  have hl_tot :
      ∑ y : (Aᶜ : Finset (Fin n)),
          (max k (H.degree y.1) + if ∃ x ∈ A, H.Adj x y.1 then 1 else 0) =
        ∑ y ∈ Aᶜ, max k (H.degree y) + (contractSet H A).degree none := by
    rw [Finset.sum_add_distrib, Finset.sum_coe_sort Aᶜ (fun y ↦ max k (H.degree y)),
      Finset.sum_coe_sort Aᶜ (fun y ↦ if ∃ x ∈ A, H.Adj x y then 1 else 0),
      ← Finset.card_filter, hdeg_none_eq]
    congr 2; ext y; simp only [Finset.mem_filter]
  have hr_tot :
      ∑ y : (Aᶜ : Finset (Fin n)),
          (max k ((contractSet H A).degree (some y)) + #(H.neighborFinset y.1 ∩ A)) =
        (∑ y : (Aᶜ : Finset (Fin n)), max k ((contractSet H A).degree (some y))) +
          TauCeti.pairCutCapacity H.unitPairCapacity A := by
    rw [Finset.sum_add_distrib,
      Finset.sum_coe_sort Aᶜ (fun y ↦ #(H.neighborFinset y ∩ A)), hm_eq]
  have hsum_B_le :
      ∑ y ∈ Aᶜ, max k (H.degree y) + (contractSet H A).degree none ≤
        (∑ y : (Aᶜ : Finset (Fin n)), max k ((contractSet H A).degree (some y))) +
          TauCeti.pairCutCapacity H.unitPairCapacity A := by
    rwa [hl_tot, hr_tot] at hsum_pt
  have hdu_le_none : #(H.neighborFinset u ∩ Aᶜ) ≤ (contractSet H A).degree none := by
    rw [hdeg_none_eq]
    refine Finset.card_le_card fun y hy ↦ ?_
    obtain ⟨huy, hyB⟩ := Finset.mem_inter.mp hy
    simp only [Finset.mem_filter]
    exact ⟨hyB, u, huA, (H.mem_neighborFinset u y).mp huy⟩
  have h1_A : 1 ≤ #A := Finset.card_pos.mpr ⟨u, huA⟩
  have hsum_A := sum_max_degree_A_le H huA hdu_ge hA_notS
  have hsum_split :
      (∑ x ∈ A, max k (H.degree x)) + ∑ y ∈ Aᶜ, max k (H.degree y) =
        ∑ x : Fin n, max k (H.degree x) :=
    Finset.sum_add_sum_compl A fun x ↦ max k (H.degree x)
  have hAB_card : #A + #Aᶜ = n := by simp
  have hmul_eq : (k + 1) * (#A - 1) + (k + 1) * #Aᶜ = (k + 1) * (n - 1) := by
    zify [h1_A, show 1 ≤ n by omega]
    have hABz : (#A : ℤ) + (#Aᶜ : ℤ) = (n : ℤ) := by exact_mod_cast hAB_card
    rw [← hABz]; ring
  have hm_eq_k : TauCeti.pairCutCapacity H.unitPairCapacity A = k := by omega
  have hsum_G' :
      ∑ p : Option (Aᶜ : Finset (Fin n)), max k ((contractSet H A).degree p) = (k + 1) * #Aᶜ := by
    omega
  have hB_eq :
      ∑ y ∈ Aᶜ, max k (H.degree y) + (contractSet H A).degree none =
        (∑ y : (Aᶜ : Finset (Fin n)), max k ((contractSet H A).degree (some y))) +
          TauCeti.pairCutCapacity H.unitPairCapacity A := by
    omega
  refine ⟨hm_eq_k, hsum_G', fun y hy_deg ↦ ?_⟩
  have hpt_eq :
      max k (H.degree y.1) + (if ∃ x ∈ A, H.Adj x y.1 then 1 else 0) =
        max k ((contractSet H A).degree (some y)) + #(H.neighborFinset y.1 ∩ A) := by
    by_contra hne
    have hlt : max k (H.degree y.1) + (if ∃ x ∈ A, H.Adj x y.1 then 1 else 0) <
        max k ((contractSet H A).degree (some y)) + #(H.neighborFinset y.1 ∩ A) :=
      lt_of_le_of_ne (hpt y) hne
    have herase := Finset.sum_le_sum (s := (Finset.univ : Finset (Aᶜ : Finset (Fin n))).erase y)
      fun z _ ↦ hpt z
    have hl := Finset.add_sum_erase Finset.univ
      (fun z : (Aᶜ : Finset (Fin n)) ↦
        max k (H.degree z.1) + if ∃ x ∈ A, H.Adj x z.1 then 1 else 0)
      (Finset.mem_univ y)
    have hr := Finset.add_sum_erase Finset.univ
      (fun z : (Aᶜ : Finset (Fin n)) ↦
        max k ((contractSet H A).degree (some z)) + #(H.neighborFinset z.1 ∩ A))
      (Finset.mem_univ y)
    rw [hl_tot] at hl
    rw [hr_tot] at hr
    omega
  have hdeg := degree_contractSet_some_eq H A y
  rw [max_eq_right hy_deg] at hpt_eq
  have hmax_eq : max k ((contractSet H A).degree (some y)) =
      (contractSet H A).degree (some y) := by
    linarith
  exact hmax_eq ▸ le_max_left k _

private lemma pairCutCapacity_eq_of_inter_S_card_eq_one
    {n k : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hkH : H.upperEdgeConnectivity ≤ k)
    (hsum_eq : ∑ x : Fin n, max k (H.degree x) = (k + 1) * (n - 1))
    {T : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ℕ}
    (hT : TauCeti.TerminalCut.IsCutTree (TauCeti.pairCutCapacity H.unitPairCapacity) T w)
    {p q : Fin n} (hpq : T.Adj p q)
    (hAS1 : #(T.edgeSide p q ∩ Finset.univ.filter (fun v : Fin n ↦ k + 1 ≤ H.degree v)) = 1)
    (hS_compl : 1 ≤ #((T.edgeSide p q)ᶜ ∩
      Finset.univ.filter (fun v : Fin n ↦ k + 1 ≤ H.degree v)))
    (hm_le : TauCeti.pairCutCapacity H.unitPairCapacity (T.edgeSide p q) ≤ k) :
    TauCeti.pairCutCapacity H.unitPairCapacity (T.edgeSide p q) = k := by
  let S : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ k + 1 ≤ H.degree v
  let A : Finset (Fin n) := T.edgeSide p q
  obtain ⟨u, hASu⟩ := Finset.card_eq_one.mp hAS1
  have huA : u ∈ A := (Finset.mem_inter.mp (hASu ▸ Finset.mem_singleton_self u)).1
  have huS : u ∈ S := (Finset.mem_inter.mp (hASu ▸ Finset.mem_singleton_self u)).2
  have hdu_ge : k ≤ H.degree u := by have := (Finset.mem_filter.mp huS).2; omega
  have hA_notS : ∀ x ∈ A.erase u, H.degree x ≤ k := fun x hx ↦ by
    by_contra hgt
    have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hx_inter : x ∈ A ∩ S := Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hx).2, hxS⟩
    rw [hASu, Finset.mem_singleton] at hx_inter
    exact (Finset.mem_erase.mp hx).1 hx_inter
  by_cases hAc_le : #Aᶜ ≤ k
  · exact (sum_max_degree_small_compl_sharp H hsum_eq huA hdu_ge hA_notS hm_le hAc_le hS_compl).1
  · classical
    have hcard' : Fintype.card (Option (Aᶜ : Finset (Fin n))) = #Aᶜ + 1 := by
      rw [Fintype.card_option, Fintype.card_coe]
    let iso := (contractSet H A).overFinIso hcard'
    have hk_fin : ((contractSet H A).overFin hcard').upperEdgeConnectivity ≤ k := by
      rw [iso.upperEdgeConnectivity_eq]
      exact upperEdgeConnectivity_contractSet_le H hT hpq hkH
    have hIH_fin := sum_max_degree_le_of_upperEdgeConnectivity_le
      ((contractSet H A).overFin hcard') (by rw [Fintype.card_fin]; omega) hk_fin
    have hIH : ∑ r : Option (Aᶜ : Finset (Fin n)), max k ((contractSet H A).degree r) ≤
        (k + 1) * #Aᶜ := by
      have hsum_iso :
          ∑ r : Option (Aᶜ : Finset (Fin n)), max k ((contractSet H A).degree r) =
            ∑ x : Fin (#Aᶜ + 1), max k (((contractSet H A).overFin hcard').degree x) :=
        Fintype.sum_equiv iso.toEquiv _ _ fun r ↦ by simp
      rw [hsum_iso]
      simpa using hIH_fin
    exact (sum_max_degree_large_compl_sharp H hsum_eq huA hdu_ge hA_notS hm_le hIH).1

private lemma forall_isEdgeReachable_of_sum_max_degree_eq_fin {k : ℕ} (hk : 1 ≤ k) :
    ∀ n : ℕ, k + 2 ≤ n → ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.upperEdgeConnectivity ≤ k →
      ∑ x : Fin n, max k (H.degree x) = (k + 1) * (n - 1) →
      ∀ x y : Fin n, k ≤ H.degree x → k ≤ H.degree y → H.IsEdgeReachable k x y := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn H _ hkH hsum_eq x₀ y₀ hx₀ hy₀
    let S : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ k + 1 ≤ H.degree v
    have hdeg_notS : ∀ x : Fin n, x ∉ S → H.degree x ≤ k := fun x hx ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hx
      omega
    have hmax_notS : ∀ x : Fin n, x ∉ S → max k (H.degree x) = k := fun x hx ↦
      max_eq_left (hdeg_notS x hx)
    by_cases hS0 : #S = 0
    · have hSempty : S = ∅ := Finset.card_eq_zero.mp hS0
      have hsum : ∑ x : Fin n, max k (H.degree x) = n * k := by
        calc
          ∑ x : Fin n, max k (H.degree x) = ∑ _x : Fin n, k :=
            Finset.sum_congr rfl fun x _ ↦ hmax_notS x (by simp [hSempty])
          _ = n * k := by simp
      rw [hsum] at hsum_eq
      zify [show 1 ≤ n by omega] at hsum_eq
      nlinarith
    · by_cases hS1 : #S = 1
      · obtain ⟨u, hSu⟩ := Finset.card_eq_one.mp hS1
        have huS : u ∈ S := hSu ▸ Finset.mem_singleton_self u
        have hdu_gt : k + 1 ≤ H.degree u := (Finset.mem_filter.mp huS).2
        have hsplit :
            ∑ x : Fin n, max k (H.degree x) =
              max k (H.degree u) + ∑ x ∈ Finset.univ.erase u, max k (H.degree x) :=
          (Finset.add_sum_erase Finset.univ (fun x ↦ max k (H.degree x)) (Finset.mem_univ u)).symm
        have herase : ∑ x ∈ Finset.univ.erase u, max k (H.degree x) = (n - 1) * k := by
          calc
            ∑ x ∈ Finset.univ.erase u, max k (H.degree x) = ∑ _x ∈ Finset.univ.erase u, k := by
              refine Finset.sum_congr rfl fun x hx ↦ hmax_notS x ?_
              rw [hSu, Finset.mem_singleton]
              exact (Finset.mem_erase.mp hx).1
            _ = (n - 1) * k := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
                Fintype.card_fin, smul_eq_mul]
        have hu_deg : H.degree u = n - 1 := by
          rw [hsplit, herase, max_eq_right (by omega)] at hsum_eq
          nlinarith
        have hu_nbr : H.neighborFinset u = Finset.univ.erase u := by
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro x hx
            exact Finset.mem_erase.mpr
              ⟨fun hxu ↦ H.notMem_neighborFinset_self u (hxu ▸ hx), Finset.mem_univ x⟩
          · rw [H.card_neighborFinset_eq_degree, hu_deg,
              Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
        refine isEdgeReachable_of_forall_cut_ge H k fun C hx₀C hy₀C ↦ ?_
        suffices hgen : ∀ (C : Finset (Fin n)) (a b : Fin n),
            a ∈ C → b ∉ C → k ≤ H.degree a → k ≤ H.degree b →
            k ≤ TauCeti.pairCutCapacity H.unitPairCapacity C from
          hgen C x₀ y₀ hx₀C hy₀C hx₀ hy₀
        intro C a b haC hbC ha_deg hb_deg
        wlog huC : u ∉ C generalizing C a b
        · rw [← TauCeti.pairCutCapacity_compl]
          exact this Cᶜ b a (Finset.mem_compl.mpr hbC) (by simpa using haC) hb_deg ha_deg
            (by simpa using huC)
        · let s := #C
          have hs1 : 1 ≤ s := Finset.card_pos.mpr ⟨a, haC⟩
          by_cases hsk : s ≤ k
          · rw [pairCutCap_eq_sum_deg_compl]
            let C₁ : Finset (Fin n) := C.filter fun z ↦ k ≤ H.degree z
            let R : Finset (Fin n) := C.filter fun z ↦ H.degree z < k
            have hdisj : Disjoint C₁ R := by
              rw [Finset.disjoint_left]
              intro z hz₁ hz₂
              have h1 := (Finset.mem_filter.mp hz₁).2
              have h2 := (Finset.mem_filter.mp hz₂).2
              omega
            have hunion : C₁ ∪ R = C := by
              ext z
              simp only [C₁, R, Finset.mem_union, Finset.mem_filter]
              exact ⟨fun h ↦ h.elim And.left And.left, fun hz ↦ by
                by_cases hzk : k ≤ H.degree z <;> [exact .inl ⟨hz, hzk⟩;
                  exact .inr ⟨hz, by omega⟩]⟩
            have hc1_pos : 1 ≤ #C₁ := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haC, ha_deg⟩⟩
            have hcard_sum : #C₁ + #R = s := by
              rw [← Finset.card_union_of_disjoint hdisj, hunion]
            have hterm_C₁ : ∀ z ∈ C₁, k + 1 - s ≤ #(H.neighborFinset z ∩ Cᶜ) := fun z hzC₁ ↦ by
              have hzC : z ∈ C := (Finset.mem_filter.mp hzC₁).1
              have hzk : k ≤ H.degree z := (Finset.mem_filter.mp hzC₁).2
              have hzu : z ≠ u := fun heq ↦ huC (heq ▸ hzC)
              have hzS : z ∉ S := by rw [hSu, Finset.mem_singleton]; exact hzu
              have hdz := hdeg_notS z hzS
              have hsplit_z := deg_eq_inter_add_compl H z C
              have hinter_z := card_neighbor_inter_le_sub_one H hzC
              change #(H.neighborFinset z ∩ C) ≤ s - 1 at hinter_z
              omega
            have hterm_R : ∀ r ∈ R, 1 ≤ #(H.neighborFinset r ∩ Cᶜ) := fun r hrR ↦ by
              have hrC : r ∈ C := (Finset.mem_filter.mp hrR).1
              have hru : r ≠ u := fun heq ↦ huC (heq ▸ hrC)
              have hur : u ∈ H.neighborFinset r := by
                rw [H.mem_neighborFinset, H.adj_comm, ← H.mem_neighborFinset, hu_nbr]
                exact Finset.mem_erase.mpr ⟨hru, Finset.mem_univ r⟩
              exact Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨hur, Finset.mem_compl.mpr huC⟩⟩
            have hsplit_sum :
                ∑ x ∈ C, #(H.neighborFinset x ∩ Cᶜ) =
                  (∑ z ∈ C₁, #(H.neighborFinset z ∩ Cᶜ)) +
                    ∑ r ∈ R, #(H.neighborFinset r ∩ Cᶜ) := by
              have := Finset.sum_union hdisj (f := fun x ↦ #(H.neighborFinset x ∩ Cᶜ))
              rwa [hunion] at this
            rw [hsplit_sum]
            have hsum₁ : #C₁ * (k + 1 - s) ≤ ∑ z ∈ C₁, #(H.neighborFinset z ∩ Cᶜ) := by
              calc
                #C₁ * (k + 1 - s) = ∑ _z ∈ C₁, (k + 1 - s) := by rw [Finset.sum_const, smul_eq_mul]
                _ ≤ ∑ z ∈ C₁, #(H.neighborFinset z ∩ Cᶜ) := Finset.sum_le_sum hterm_C₁
            have hsum₂ : #R ≤ ∑ r ∈ R, #(H.neighborFinset r ∩ Cᶜ) := by
              calc
                #R = ∑ _r ∈ R, 1 := by
                  rw [Finset.sum_const, smul_eq_mul, mul_one]
                _ ≤ ∑ r ∈ R, #(H.neighborFinset r ∩ Cᶜ) := Finset.sum_le_sum hterm_R
            have hge_k : k ≤ #C₁ * (k + 1 - s) + #R := by
              obtain ⟨c', hc'⟩ : ∃ c', #C₁ = c' + 1 := ⟨#C₁ - 1, by omega⟩
              rw [hc']
              have hmul : (c' + 1) * (k + 1 - s) = c' * (k + 1 - s) + (k + 1 - s) := by ring
              have hc_ge : c' ≤ c' * (k + 1 - s) :=
                Nat.le_mul_of_pos_right c' (by omega)
              omega
            omega
          · rw [← TauCeti.pairCutCapacity_compl, pairCutCap_eq_sum_deg_compl]
            have hsub : C ⊆ H.neighborFinset u ∩ Cᶜᶜ := fun x hxC ↦ by
              rw [compl_compl, Finset.mem_inter, hu_nbr, Finset.mem_erase]
              exact ⟨⟨fun hxu ↦ huC (hxu ▸ hxC), Finset.mem_univ x⟩, hxC⟩
            have hle_u : #(H.neighborFinset u ∩ Cᶜᶜ) ≤
                ∑ y ∈ Cᶜ, #(H.neighborFinset y ∩ Cᶜᶜ) :=
              Finset.single_le_sum (f := fun y ↦ #(H.neighborFinset y ∩ Cᶜᶜ))
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_compl.mpr huC)
            exact (by omega : k ≤ s).trans ((Finset.card_le_card hsub).trans hle_u)
      · by_contra hnot_reach
        have hx₀y₀ : x₀ ≠ y₀ := by
          rintro rfl
          exact hnot_reach IsEdgeReachable.rfl
        have : Nonempty (Fin n) := ⟨x₀⟩
        obtain ⟨T, w, hT, hTw⟩ := H.exists_cutTree_edgeReachability
        obtain ⟨p₀, hp₀, -⟩ := hT.isTree.existsUnique_path x₀ y₀
        obtain ⟨e₀, he₀_mem, hwe₀⟩ := hT.exists_weight_eq hx₀y₀ hp₀
        have hw_lt : w e₀ < k := by
          have hlt_enat : H.edgeReachability x₀ y₀ < k := by
            rw [← not_le, ← isEdgeReachable_iff_le_edgeReachability]
            exact hnot_reach
          rw [H.edgeReachability_eq_pairMinimumValue hx₀y₀, ← hwe₀, Nat.cast_lt] at hlt_enat
          exact hlt_enat
        have hD_ex : ∃ c₀ d₀ : Fin n, T.Adj c₀ d₀ ∧ x₀ ∈ T.edgeSide c₀ d₀ ∧
            y₀ ∉ T.edgeSide c₀ d₀ ∧
            TauCeti.pairCutCapacity H.unitPairCapacity (T.edgeSide c₀ d₀) < k := by
          induction e₀ using Sym2.ind with | _ c d =>
            have hcd : T.Adj c d := p₀.adj_of_mem_edges he₀_mem
            rcases (hT.isTree.connected.preconnected c x₀).mem_edgeSide_or_mem_edgeSide
                (v := d) with hx₀_cd | hx₀_dc
            · refine ⟨c, d, hcd, hx₀_cd,
                (hp₀.mem_edges_iff_notMem_edgeSide hT.isTree.isAcyclic hx₀_cd).mp he₀_mem, ?_⟩
              rw [(hTw hcd).2]
              exact hw_lt
            · have he_swap : s(d, c) ∈ p₀.edges := by rwa [Sym2.eq_swap]
              refine ⟨d, c, hcd.symm, hx₀_dc,
                (hp₀.mem_edges_iff_notMem_edgeSide hT.isTree.isAcyclic hx₀_dc).mp he_swap, ?_⟩
              rw [(hTw hcd.symm).2, Sym2.eq_swap]
              exact hw_lt
        obtain ⟨c₀, d₀, hc₀d₀, hx₀D, hy₀D, hmD_lt⟩ := hD_ex
        let D : Finset (Fin n) := T.edgeSide c₀ d₀
        have hbr_cd := isAcyclic_iff_forall_adj_isBridge.mp hT.isTree.isAcyclic hc₀d₀
        have hDc_eq : T.edgeSide d₀ c₀ = Dᶜ :=
          (hbr_cd.compl_edgeSide hT.isTree.connected.preconnected).symm
        have hmDc_lt : TauCeti.pairCutCapacity H.unitPairCapacity (T.edgeSide d₀ c₀) < k := by
          rw [hDc_eq, TauCeti.pairCutCapacity_compl]; exact hmD_lt
        have hDS_ne : (D ∩ S).Nonempty :=
          one_le_card_inter_of_cut_lt hn H hkH hsum_eq hT hc₀d₀ hx₀D hx₀ hmD_lt
        have hDcS_ne : (T.edgeSide d₀ c₀ ∩ S).Nonempty :=
          one_le_card_inter_of_cut_lt hn H hkH hsum_eq hT hc₀d₀.symm
            (hDc_eq ▸ Finset.mem_compl.mpr hy₀D) hy₀ hmDc_lt
        have hDcS_ne' : (Dᶜ ∩ S).Nonempty := hDc_eq ▸ hDcS_ne
        obtain ⟨s₁, hs₁DS⟩ := hDS_ne
        obtain ⟨hs₁D, hs₁S⟩ := Finset.mem_inter.mp hs₁DS
        have hDcS_card : 2 ≤ #(Dᶜ ∩ S) := by
          by_contra hlt2
          have h1 : #(T.edgeSide d₀ c₀ ∩ S) = 1 := by
            rw [hDc_eq]
            have := Finset.card_pos.mpr hDcS_ne'
            omega
          have hD_compl_pos : 1 ≤ #((T.edgeSide d₀ c₀)ᶜ ∩ S) := by
            rw [hDc_eq, compl_compl]
            exact Finset.card_pos.mpr ⟨s₁, Finset.mem_inter.mpr ⟨hs₁D, hs₁S⟩⟩
          have heq_k := pairCutCapacity_eq_of_inter_S_card_eq_one H hkH hsum_eq hT hc₀d₀.symm
            h1 hD_compl_pos hmDc_lt.le
          omega
        obtain ⟨a, b, hab, hADc, hAS1⟩ := exists_edgeSide_inter_card_eq_one_subset hT.isTree
          ⟨d₀, c₀, hc₀d₀.symm, hDc_eq.subset, hDcS_ne⟩
        let A : Finset (Fin n) := T.edgeSide a b
        have hAS1' : #(A ∩ S) = 1 := hAS1
        have hmA_le : TauCeti.pairCutCapacity H.unitPairCapacity A ≤ k := by
          have h3 : H.edgeReachability a b ≤ k :=
            (edgeReachability_le_upperEdgeConnectivity hab.ne).trans hkH
          rw [← (hTw hab).1, Nat.cast_le] at h3
          exact (hTw hab).2.trans_le h3
        obtain ⟨u, hASu⟩ := Finset.card_eq_one.mp hAS1'
        have huA : u ∈ A := (Finset.mem_inter.mp (hASu ▸ Finset.mem_singleton_self u)).1
        have huS : u ∈ S := (Finset.mem_inter.mp (hASu ▸ Finset.mem_singleton_self u)).2
        have hdu_ge : k ≤ H.degree u := by have := (Finset.mem_filter.mp huS).2; omega
        have hA_notS : ∀ x ∈ A.erase u, H.degree x ≤ k := fun x hx ↦ by
          refine hdeg_notS x fun hxS ↦ ?_
          have hx_inter : x ∈ A ∩ S := Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hx).2, hxS⟩
          rw [hASu, Finset.mem_singleton] at hx_inter
          exact (Finset.mem_erase.mp hx).1 hx_inter
        have hDAc : D ⊆ Aᶜ := fun x hxD ↦ Finset.mem_compl.mpr fun hxA ↦
          (Finset.mem_compl.mp (hADc hxA)) hxD
        have hs₁Ac : s₁ ∈ Aᶜ := hDAc hs₁D
        have hz₀_ex : ((Dᶜ \ A) ∩ S).Nonempty := by
          rw [← Finset.card_pos]
          have hdisj : Disjoint (A ∩ S) ((Dᶜ \ A) ∩ S) := by
            rw [Finset.disjoint_left]; intro z hz1 hz2
            exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz2).1).2
              (Finset.mem_inter.mp hz1).1
          have hunion : (A ∩ S) ∪ ((Dᶜ \ A) ∩ S) = Dᶜ ∩ S := by
            ext z
            simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_compl]
            exact ⟨fun h ↦ h.elim (fun hz ↦ ⟨Finset.mem_compl.mp (hADc hz.1), hz.2⟩)
              (fun hz ↦ ⟨hz.1.1, hz.2⟩), fun ⟨hzDc, hzS⟩ ↦ by
                by_cases hzA : z ∈ A <;> [exact .inl ⟨hzA, hzS⟩;
                  exact .inr ⟨⟨hzDc, hzA⟩, hzS⟩]⟩
          rw [← hunion, Finset.card_union_of_disjoint hdisj] at hDcS_card
          omega
        obtain ⟨z₀, hz₀_mem⟩ := hz₀_ex
        obtain ⟨hz₀_diff, hz₀S⟩ := Finset.mem_inter.mp hz₀_mem
        obtain ⟨hz₀Dc, hz₀A⟩ := Finset.mem_sdiff.mp hz₀_diff
        have hz₀Ac : z₀ ∈ Aᶜ := Finset.mem_compl.mpr hz₀A
        have hz₀s₁ : z₀ ≠ s₁ := fun heq ↦ (Finset.mem_compl.mp hz₀Dc) (heq ▸ hs₁D)
        have hAcS2 : 2 ≤ #(Aᶜ ∩ S) := Finset.one_lt_card.mpr
          ⟨z₀, Finset.mem_inter.mpr ⟨hz₀Ac, hz₀S⟩,
            s₁, Finset.mem_inter.mpr ⟨hs₁Ac, hs₁S⟩, hz₀s₁⟩
        have hAc_ge : k + 1 ≤ #Aᶜ := by
          by_contra hlt
          have hAc_le : #Aᶜ ≤ k := by omega
          have ⟨hAc_eq, hBS_prop⟩ := (sum_max_degree_small_compl_sharp H hsum_eq huA hdu_ge hA_notS
            hmA_le hAc_le (by omega : 1 ≤ #(Aᶜ ∩ S))).2 hAcS2
          have ⟨hz₀_nbr, _⟩ := hBS_prop z₀ (Finset.mem_inter.mpr ⟨hz₀Ac, hz₀S⟩)
          have ⟨hs₁_nbr, hs₁_A⟩ := hBS_prop s₁ (Finset.mem_inter.mpr ⟨hs₁Ac, hs₁S⟩)
          have hD_le_Ac : #D ≤ #Aᶜ - 1 := by
            have hsub : D ⊆ Aᶜ.erase z₀ := fun x hxD ↦
              Finset.mem_erase.mpr ⟨fun hxz ↦ (Finset.mem_compl.mp hz₀Dc) (hxz ▸ hxD), hDAc hxD⟩
            exact (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem hz₀Ac)
          have hs₁_cut : k + 2 - #D ≤ #(H.neighborFinset s₁ ∩ Dᶜ) := by
            have hsub1 : Aᶜ \ D ⊆ H.neighborFinset s₁ ∩ Dᶜ := fun y hy ↦ by
              obtain ⟨hyAc, hyD⟩ := Finset.mem_sdiff.mp hy
              have hys₁ : y ≠ s₁ := fun heq ↦ hyD (heq ▸ hs₁D)
              exact Finset.mem_inter.mpr
                ⟨hs₁_nbr (Finset.mem_erase.mpr ⟨hys₁, hyAc⟩), Finset.mem_compl.mpr hyD⟩
            have hsub2 : H.neighborFinset s₁ ∩ A ⊆ H.neighborFinset s₁ ∩ Dᶜ := fun y hy ↦
              Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy).1, hADc (Finset.mem_inter.mp hy).2⟩
            have hdisj : Disjoint (Aᶜ \ D) (H.neighborFinset s₁ ∩ A) := by
              rw [Finset.disjoint_left]; intro y hy1 hy2
              exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp hy1).1) (Finset.mem_inter.mp hy2).2
            have hcard_diff : #(Aᶜ \ D) = #Aᶜ - #D := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hDAc]
            have hle_sum := Finset.card_le_card (Finset.union_subset hsub1 hsub2)
            rw [Finset.card_union_of_disjoint hdisj, hcard_diff, hAc_eq] at hle_sum
            omega
          have hother_cut : ∀ x ∈ D.erase s₁, 1 ≤ #(H.neighborFinset x ∩ Dᶜ) := fun x hx ↦ by
            have hxD : x ∈ D := (Finset.mem_erase.mp hx).2
            have hxz₀ : x ≠ z₀ := fun heq ↦ (Finset.mem_compl.mp hz₀Dc) (heq ▸ hxD)
            have hx_nbr : x ∈ H.neighborFinset z₀ := hz₀_nbr (Finset.mem_erase.mpr ⟨hxz₀, hDAc hxD⟩)
            have hz₀_nbr_x : z₀ ∈ H.neighborFinset x :=
              (H.mem_neighborFinset x z₀).mpr ((H.mem_neighborFinset z₀ x).mp hx_nbr).symm
            exact Finset.card_pos.mpr ⟨z₀, Finset.mem_inter.mpr ⟨hz₀_nbr_x, hz₀Dc⟩⟩
          have hcut_D_ge : k + 1 ≤ TauCeti.pairCutCapacity H.unitPairCapacity D := by
            rw [pairCutCap_eq_sum_deg_compl, ← Finset.add_sum_erase D _ hs₁D]
            have herase_sum : #D - 1 ≤ ∑ x ∈ D.erase s₁, #(H.neighborFinset x ∩ Dᶜ) := by
              calc
                #D - 1 = ∑ _x ∈ D.erase s₁, 1 := by
                  rw [Finset.sum_const, Finset.card_erase_of_mem hs₁D, smul_eq_mul, mul_one]
                _ ≤ ∑ x ∈ D.erase s₁, #(H.neighborFinset x ∩ Dᶜ) := Finset.sum_le_sum hother_cut
            omega
          change TauCeti.pairCutCapacity H.unitPairCapacity D < k at hmD_lt
          omega
        have hA_ge2 : 2 ≤ #A := by
          by_contra hlt2
          have hA1 : #A = 1 := by
            have := Finset.card_pos.mpr ⟨u, huA⟩
            omega
          have hdu_gt : k + 1 ≤ H.degree u := (Finset.mem_filter.mp huS).2
          have hdu_split := deg_eq_inter_add_compl H u A
          have hinter_u := card_neighbor_inter_le_sub_one H huA
          have hdu_le_m : #(H.neighborFinset u ∩ Aᶜ) ≤
              TauCeti.pairCutCapacity H.unitPairCapacity A := by
            rw [pairCutCap_eq_sum_deg_compl H A]
            exact Finset.single_le_sum (f := fun x ↦ #(H.neighborFinset x ∩ Aᶜ))
              (fun _ _ ↦ Nat.zero_le _) huA
          omega
        have hAB_card : #A + #Aᶜ = n := by simp
        classical
        have hcard' : Fintype.card (Option (Aᶜ : Finset (Fin n))) = #Aᶜ + 1 := by
          rw [Fintype.card_option, Fintype.card_coe]
        let iso := (contractSet H A).overFinIso hcard'
        have hk_fin : ((contractSet H A).overFin hcard').upperEdgeConnectivity ≤ k := by
          rw [iso.upperEdgeConnectivity_eq]
          exact upperEdgeConnectivity_contractSet_le H hT hab hkH
        have hIH_fin := sum_max_degree_le_of_upperEdgeConnectivity_le
          ((contractSet H A).overFin hcard') (by rw [Fintype.card_fin]; omega) hk_fin
        have hIH : ∑ p : Option (Aᶜ : Finset (Fin n)), max k ((contractSet H A).degree p) ≤
            (k + 1) * #Aᶜ := by
          have hsum_iso :
              ∑ p : Option (Aᶜ : Finset (Fin n)), max k ((contractSet H A).degree p) =
                ∑ x : Fin (#Aᶜ + 1), max k (((contractSet H A).overFin hcard').degree x) :=
            Fintype.sum_equiv iso.toEquiv _ _ fun p ↦ by simp
          rw [hsum_iso]
          simpa using hIH_fin
        obtain ⟨_, hsum_G', hdeg_G'⟩ :=
          sum_max_degree_large_compl_sharp H hsum_eq huA hdu_ge hA_notS hmA_le hIH
        have hsum_eq' :
            ∑ x : Fin (#Aᶜ + 1), max k (((contractSet H A).overFin hcard').degree x) =
              (k + 1) * ((#Aᶜ + 1) - 1) := by
          have hsum_iso :
              ∑ x : Fin (#Aᶜ + 1), max k (((contractSet H A).overFin hcard').degree x) =
                ∑ p : Option (Aᶜ : Finset (Fin n)), max k ((contractSet H A).degree p) :=
            (Fintype.sum_equiv iso.toEquiv _ _ fun p ↦ by simp).symm
          rw [hsum_iso]
          simpa using hsum_G'
        have hx₀A : x₀ ∈ Aᶜ := hDAc hx₀D
        have hx₀'_deg : k ≤ ((contractSet H A).overFin hcard').degree (iso (some ⟨x₀, hx₀A⟩)) := by
          simpa using hdeg_G' ⟨x₀, hx₀A⟩ hx₀
        have hz₀_deg : k ≤ H.degree z₀ := by
          have := (Finset.mem_filter.mp hz₀S).2; omega
        have hz₀'_deg :
            k ≤ ((contractSet H A).overFin hcard').degree (iso (some ⟨z₀, hz₀Ac⟩)) := by
          simpa using hdeg_G' ⟨z₀, hz₀Ac⟩ hz₀_deg
        have hreach_fin :
            ((contractSet H A).overFin hcard').IsEdgeReachable k
              (iso (some ⟨x₀, hx₀A⟩)) (iso (some ⟨z₀, hz₀Ac⟩)) :=
          ih (#Aᶜ + 1) (by omega) (by omega) ((contractSet H A).overFin hcard') hk_fin hsum_eq'
            (iso (some ⟨x₀, hx₀A⟩)) (iso (some ⟨z₀, hz₀Ac⟩)) hx₀'_deg hz₀'_deg
        have hreach : (contractSet H A).IsEdgeReachable k (some ⟨x₀, hx₀A⟩) (some ⟨z₀, hz₀Ac⟩) :=
          (iso.isEdgeReachable_iff _ _).mp hreach_fin
        have hmin_ge : k ≤ TauCeti.TerminalCut.pairMinimumValue
            (TauCeti.pairCutCapacity (contractSet H A).unitPairCapacity)
            (some ⟨x₀, hx₀A⟩) (some ⟨z₀, hz₀Ac⟩) := by
          have hne : (some ⟨x₀, hx₀A⟩ : Option (Aᶜ : Finset (Fin n))) ≠ some ⟨z₀, hz₀Ac⟩ := by
            intro h
            have heq : x₀ = z₀ := congrArg Subtype.val (Option.some.inj h)
            exact (Finset.mem_compl.mp hz₀Dc) (heq ▸ hx₀D)
          rw [← Nat.cast_le (α := ℕ∞), ← (contractSet H A).edgeReachability_eq_pairMinimumValue hne]
          exact isEdgeReachable_iff_le_edgeReachability.mp hreach
        have hs1 : some ⟨x₀, hx₀A⟩ ∈ (liftCut A Dᶜ)ᶜ := by
          rw [Finset.mem_compl, mem_liftCut_some]
          exact Finset.notMem_compl.mpr hx₀D
        have hs2 : some ⟨z₀, hz₀Ac⟩ ∉ (liftCut A Dᶜ)ᶜ := by
          rw [Finset.mem_compl, not_not, mem_liftCut_some]
          exact hz₀Dc
        have hcut_le : TauCeti.TerminalCut.pairMinimumValue
            (TauCeti.pairCutCapacity (contractSet H A).unitPairCapacity)
            (some ⟨x₀, hx₀A⟩) (some ⟨z₀, hz₀Ac⟩) ≤
            TauCeti.pairCutCapacity (contractSet H A).unitPairCapacity (liftCut A Dᶜ)ᶜ :=
          TauCeti.TerminalCut.pairMinimumValue_le _ hs1 hs2
        rw [TauCeti.pairCutCapacity_compl] at hcut_le
        have hle_D : TauCeti.pairCutCapacity (contractSet H A).unitPairCapacity (liftCut A Dᶜ) ≤
            TauCeti.pairCutCapacity H.unitPairCapacity D := by
          rw [← TauCeti.pairCutCapacity_compl H.unitPairCapacity D]
          exact pairCutCapacity_contractSet_le H A Dᶜ hADc
        change TauCeti.pairCutCapacity H.unitPairCapacity D < k at hmD_lt
        omega

end RigidityInductionHelpers

section StrictInequalityCorollary

/-- **Strict edge-count upper bound under strict edge-path matrix inequality**: if a finite simple
graph `G` on `n` vertices satisfies `edgePathMatrix G < q • offDiagOnes V`, then
`2 * |E(G)| < (q + 1) * (n - 1)`. -/
theorem two_mul_ncard_edgeSet_lt_of_edgePathMatrix_lt {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {q : ℕ} (h : edgePathMatrix G < q • offDiagOnes V) :
    2 * G.edgeSet.ncard < (q + 1) * (Nat.card V - 1) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hle, u₀, v₀, huv₀, hlt₀⟩ := (edgePathMatrix_lt_smul_offDiagOnes_iff G q).mp h
  have : Nontrivial V := ⟨⟨u₀, v₀, huv₀⟩⟩
  have hq1 : 1 ≤ q := by omega
  have hnot_reach : ¬ G.IsEdgeReachable q u₀ v₀ := fun hr ↦ by
    have hq_le : q ≤ edgePathMatrix G u₀ v₀ :=
      (le_edgePathMatrix_iff_isEdgeReachable G huv₀ q).mpr hr
    omega
  have hle_bound := two_mul_ncard_edgeSet_le_of_edgePathMatrix_le hle
  by_contra hnot_lt
  have heq_bound : 2 * G.edgeSet.ncard = (q + 1) * (Nat.card V - 1) := by omega
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card] at heq_bound
  have hn2 : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨u₀, v₀, huv₀⟩
  by_cases hnq : Fintype.card V ≤ q
  · have hsum_deg : 2 * #G.edgeFinset ≤ Fintype.card V * (Fintype.card V - 1) := by
      rw [← G.sum_degrees_eq_twice_card_edges]
      calc
        ∑ v : V, G.degree v ≤ ∑ _v : V, (Fintype.card V - 1) :=
          Finset.sum_le_sum fun v _ ↦ by have := G.degree_lt_card_verts v; omega
        _ = Fintype.card V * (Fintype.card V - 1) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hpos : 0 < Fintype.card V - 1 := by omega
    have hlt_q : Fintype.card V * (Fintype.card V - 1) < (q + 1) * (Fintype.card V - 1) :=
      Nat.mul_lt_mul_of_pos_right (by omega) hpos
    omega
  · by_cases hnq1 : Fintype.card V = q + 1
    · by_cases htop : G = ⊤
      · subst htop
        have hconn_top : (⊤ : SimpleGraph V).IsEdgeConnected ((Fintype.card V - 1 : ℕ) : ℕ∞) := by
          rw [isEdgeConnected_iff_le_edgeConnectivity]
          calc
            ((Fintype.card V - 1 : ℕ) : ℕ∞) = (⊤ : SimpleGraph V).vertexConnectivity := by
              rw [vertexConnectivity_top, ENat.card_eq_coe_fintype_card, ENat.natCast_sub,
                Nat.cast_one]
            _ ≤ (⊤ : SimpleGraph V).edgeConnectivity := vertexConnectivity_le_edgeConnectivity
        rw [show ((Fintype.card V - 1 : ℕ) : ℕ∞) = (q : ℕ∞) by exact_mod_cast (by omega :
          Fintype.card V - 1 = q)] at hconn_top
        exact hnot_reach (hconn_top u₀ v₀)
      · have hssub : G.edgeFinset ⊂ (⊤ : SimpleGraph V).edgeFinset := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · intro e he
            induction e using Sym2.ind with | _ a b =>
              rw [mem_edgeFinset, mem_edgeSet] at he ⊢
              exact he.ne
          · intro heq
            apply htop
            ext a b
            constructor
            · intro hab; exact hab.ne
            · intro hab
              have hmem : s(a, b) ∈ (⊤ : SimpleGraph V).edgeFinset := by
                rw [mem_edgeFinset, mem_edgeSet]; exact hab
              rw [← heq, mem_edgeFinset, mem_edgeSet] at hmem
              exact hmem
        have hlt_card : #G.edgeFinset < #(⊤ : SimpleGraph V).edgeFinset :=
          Finset.card_lt_card hssub
        have htop_card :
            2 * #(⊤ : SimpleGraph V).edgeFinset = Fintype.card V * (Fintype.card V - 1) := by
          rw [← (⊤ : SimpleGraph V).sum_degrees_eq_twice_card_edges]
          calc
            ∑ v : V, (⊤ : SimpleGraph V).degree v = ∑ _v : V, (Fintype.card V - 1) :=
              Finset.sum_congr rfl fun v _ ↦ by simp
            _ = Fintype.card V * (Fintype.card V - 1) := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        have htop_eq :
            2 * #(⊤ : SimpleGraph V).edgeFinset = (q + 1) * (Fintype.card V - 1) := by
          rw [htop_card, hnq1]
        omega
    · have hn_ge : q + 2 ≤ Fintype.card V := by omega
      have huec : G.upperEdgeConnectivity ≤ q :=
        (edgePathMatrix_le_smul_offDiagOnes_iff_upperEdgeConnectivity_le G q).mp hle
      have hsum_max_le := sum_max_degree_le_of_upperEdgeConnectivity_le G hn_ge huec
      rw [← G.add_degreeDeficiencySum_eq_sum_max q, heq_bound] at hsum_max_le
      have hdef_zero : G.degreeDeficiencySum q = 0 := by omega
      have hsum_max_eq : ∑ x : V, max q (G.degree x) = (q + 1) * (Fintype.card V - 1) := by
        rw [← G.add_degreeDeficiencySum_eq_sum_max q, heq_bound, hdef_zero, add_zero]
      have hdeg_ge : ∀ x : V, q ≤ G.degree x := fun x ↦ by
        rw [G.degreeDeficiencySum_def, Finset.sum_eq_zero_iff] at hdef_zero
        have hx := hdef_zero x (Finset.mem_univ x)
        by_contra hlt
        simp only [show G.degree x ≤ q by omega, ↓reduceIte] at hx
        omega
      let iso := G.overFinIso (rfl : Fintype.card V = Fintype.card V)
      have huec' : (G.overFin rfl).upperEdgeConnectivity ≤ q := by
        rwa [iso.upperEdgeConnectivity_eq]
      have hsum_eq' : ∑ x : Fin (Fintype.card V), max q ((G.overFin rfl).degree x) =
          (q + 1) * (Fintype.card V - 1) := by
        have hsum_iso : ∑ v : V, max q (G.degree v) =
            ∑ x : Fin (Fintype.card V), max q ((G.overFin rfl).degree x) :=
          Fintype.sum_equiv iso.toEquiv _ _ fun v ↦ by simp
        rwa [← hsum_iso]
      have hreach_fin : (G.overFin rfl).IsEdgeReachable q (iso u₀) (iso v₀) :=
        forall_isEdgeReachable_of_sum_max_degree_eq_fin hq1 (Fintype.card V) hn_ge (G.overFin rfl)
          huec' hsum_eq' (iso u₀) (iso v₀) (by simpa using hdeg_ge u₀) (by simpa using hdeg_ge v₀)
      exact hnot_reach ((iso.isEdgeReachable_iff u₀ v₀).mp hreach_fin)

/-- Rational form of `two_mul_ncard_edgeSet_lt_of_edgePathMatrix_lt`:
`edgePathMatrix G < q • offDiagOnes V` implies `|E(G)| < (q + 1) * (n - 1) / 2`. -/
theorem ncard_edgeSet_lt_of_edgePathMatrix_lt_rat {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {q : ℕ} (h : edgePathMatrix G < q • offDiagOnes V) :
    (G.edgeSet.ncard : ℚ) < (q + 1 : ℚ) * ((Nat.card V : ℚ) - 1) / 2 := by
  have hlt := two_mul_ncard_edgeSet_lt_of_edgePathMatrix_lt h
  have hpos : 0 < Nat.card V - 1 := by
    by_contra h0
    have h0' : Nat.card V - 1 = 0 := by omega
    rw [h0', mul_zero] at hlt
    omega
  have h1 : 1 ≤ Nat.card V := by omega
  have hlt' : (2 : ℚ) * (G.edgeSet.ncard : ℚ) < ((q + 1 : ℕ) : ℚ) * ((Nat.card V - 1 : ℕ) : ℚ) :=
    by exact_mod_cast hlt
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub h1, Nat.cast_one] at hlt'
  linarith

/-- Positive witness for the strict inequality corollary: `pathGraph 4` has
`edgePathMatrix (pathGraph 4) < 2 • offDiagOnes (Fin 4)` and `2 * |E| = 6 < 9`. -/
theorem strictBound_witness_pathGraph_four :
    edgePathMatrix (pathGraph 4) < 2 • offDiagOnes (Fin 4) ∧
      2 * (pathGraph 4).edgeSet.ncard < (2 + 1) * (Nat.card (Fin 4) - 1) := by
  have hEP : edgePathMatrix (pathGraph 4) = offDiagOnes (Fin 4) :=
    (isTree_iff_edgePathMatrix_eq_offDiagOnes (pathGraph 4)).mp (isTree_pathGraph_add_one 3)
  have hlt : edgePathMatrix (pathGraph 4) < 2 • offDiagOnes (Fin 4) := by
    rw [edgePathMatrix_lt_smul_offDiagOnes_iff, hEP]
    refine ⟨?_, 0, 1, by decide, ?_⟩
    · intro u v
      by_cases huv : u = v
      · subst huv; simp
      · simp [huv]
    · simp [show (0 : Fin 4) ≠ 1 by decide]
  exact ⟨hlt, two_mul_ncard_edgeSet_lt_of_edgePathMatrix_lt hlt⟩

end StrictInequalityCorollary

end Papers.arxiv_2608_15992
