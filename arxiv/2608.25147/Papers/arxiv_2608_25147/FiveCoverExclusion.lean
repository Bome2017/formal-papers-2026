module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chenxiao Tian, "Frankl's Union-Closed Sets Conjecture: Height Four and Structural Reductions
at Height Five", arXiv:2608.25147, https://arxiv.org/abs/2608.25147. Original paper copyright
(c) 2026 Chenxiao Tian, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2608_25147.FiveCoverRigidity

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sections 7.4–7.5 and Theorem 7.3: Five-Cover Exclusion

This module formalizes Sections 7.4 and 7.5 (together with Theorem 7.3) of Chenxiao Tian's
preprint (`arXiv:2608.25147`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):
- frequency-comparison coatom inclusion `u ∈ C_v` whenever `u ≠ v` and `f(v) ≤ f(u)` in any
  separating `h`-minimal counterexample;
- the residual degree lower bound `d ≥ 4R + 4` under the five-cover assumption (Lemma 7.7);
- the global nonprivate incidence upper bound `2 * ∑ q_J (q_J - 1) + R (R - 1) ≤ 2 * R * (d - 8)`,
  Cauchy-Schwarz convexity bound on `P ≥ d + 2R + 3`, and polynomial contradiction with
  `d = 4R + 4 + η` (`R ≥ 7`, `η ≥ 0`);
- impossibility of a five-member critical join-cover in a `5`-minimal counterexample, yielding
  `ρ_c(ℱ) ∈ {3, 4}` (Theorem 7.3).

## Main declarations

- `IsMinimalCounterexample.mem_maxAvoiding_of_memberFreq_le`: `u ∈ C_v` for `u, v ∈ U`, `u ≠ v`,
  `f(v) ≤ f(u)`.
- `IsMinimalCounterexample.four_mul_card_nonprivateSet_add_four_le_resDeg`: residual degree lower
  bound `d ≥ 4R + 4`.
- `IsMinimalCounterexample.two_mul_sum_fiberResCard_mul_sub_one_le`: nonprivate incidence upper
  bound `2 * ∑_{|J|=2} q_J (q_J - 1) + R (R - 1) + 16R ≤ 2Rd`.
- `IsMinimalCounterexample.not_five_cover`: five-cover contradiction from `(B, x)`.
- `IsMinimalCounterexample.criticalJoinCoverNum_ne_five`,
  `IsMinimalCounterexample.criticalJoinCoverNum_eq_three_or_four`: five-cover exclusion and
  `ρ_c(ℱ) ∈ {3, 4}`.

## Source correspondence

- Section 7.4, Lemma 7.7: `IsMinimalCounterexample.mem_maxAvoiding_of_memberFreq_le`,
  `IsMinimalCounterexample.four_mul_card_nonprivateSet_add_four_le_resDeg`.
- Section 7.5 and Theorem 7.3:
  `IsMinimalCounterexample.two_mul_sum_fiberResCard_mul_sub_one_le`,
  `IsMinimalCounterexample.not_five_cover`,
  `IsMinimalCounterexample.criticalJoinCoverNum_ne_five`,
  `IsMinimalCounterexample.criticalJoinCoverNum_eq_three_or_four`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_25147

open Finset

variable {α : Type*}

/-! ### 1. Coatom domination and Section 7.4 residual-degree lower bound -/

section ResidualDegreeLower

variable [DecidableEq α]

/-- In an `h`-minimal counterexample, if `u, v ∈ groundSet ℱ` are distinct with
`ℱ.memberFreq v ≤ ℱ.memberFreq u`, then `u ∈ maxAvoiding ℱ v`. -/
theorem IsMinimalCounterexample.mem_maxAvoiding_of_memberFreq_le {h : ℕ}
    {ℱ : Finset (Finset α)} (hmin : IsMinimalCounterexample h ℱ) {u v : α}
    (hu : u ∈ groundSet ℱ) (hv : v ∈ groundSet ℱ) (huv : u ≠ v)
    (hfreq : ℱ.memberFreq v ≤ ℱ.memberFreq u) :
    u ∈ maxAvoiding ℱ v := by
  by_contra hnot
  have hsub : ℱ.memSlice u ⊆ ℱ.memSlice v := fun A hA ↦ by
    rw [Finset.mem_memSlice] at hA ⊢
    refine ⟨hA.1, ?_⟩
    by_contra hvA
    exact hnot (subset_maxAvoiding hA.1 hvA hA.2)
  have heq : ℱ.memSlice u = ℱ.memSlice v :=
    eq_of_subset_of_card_le hsub (by
      rw [← memberFreq_eq_card_memSlice, ← memberFreq_eq_card_memSlice]
      exact hfreq)
  exact hmin.isSeparating u hu v hv huv heq

private lemma twoSets_filter_mem_pair_card (a b : Fin 5) (hab : a ≠ b) :
    #(((univ : Finset (Finset (Fin 5))).filter (fun J ↦ #J = 2)).filter
      (fun J ↦ a ∈ J ∨ b ∈ J)) = 7 := by
  fin_cases a <;> fin_cases b
  all_goals first | exact absurd rfl hab | decide

private lemma resMembers_partition_three {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ) {B : Fin 5 → Finset α} {x : Fin 5 → α}
    (hB : ∀ i, B i ∈ ℱ) (hxK : ∀ i, x i ∈ criticalSet ℱ) (hpriv : ∀ i j, x i ∈ B j ↔ j = i) :
    let R₀ := nonprivateSet ℱ (univ.image x)
    let Cimg := R₀.image (maxAvoiding ℱ)
    let twoRes := (resMembers ℱ B).filter (fun A ↦ #(privSupport x A) = 2)
    let remRes3 := (resMembers ℱ B \ Cimg).filter (fun A ↦ 3 ≤ #(privSupport x A))
    resMembers ℱ B = Cimg ∪ (twoRes ∪ remRes3) ∧
      Disjoint Cimg (twoRes ∪ remRes3) ∧ Disjoint twoRes remRes3 := by
  intro R₀ Cimg twoRes remRes3
  have hCsub : Cimg ⊆ resMembers ℱ B := fun A hA ↦ by
    rcases mem_image.mp hA with ⟨v, hv, rfl⟩
    exact hmin.maxAvoiding_mem_resMembers hB hxK hpriv hv
  have hC5 : ∀ A ∈ Cimg, #(privSupport x A) = 5 := fun A hA ↦ by
    rcases mem_image.mp hA with ⟨v, hv, rfl⟩
    rw [hmin.privSupport_maxAvoiding_eq_univ hxK hv, card_univ, Fintype.card_fin]
  have hdisj_C : Disjoint Cimg (twoRes ∪ remRes3) := by
    rw [disjoint_left]
    intro A hAC hAU
    have h5 := hC5 A hAC
    rcases mem_union.mp hAU with h2 | h3
    · have := (mem_filter.mp h2).2
      omega
    · exact (mem_sdiff.mp (mem_filter.mp h3).1).2 hAC
  have hdisj_23 : Disjoint twoRes remRes3 := by
    rw [disjoint_left]
    intro A h2 h3
    have hA2 := (mem_filter.mp h2).2
    have hA3 := (mem_filter.mp h3).2
    omega
  have hunion : resMembers ℱ B = Cimg ∪ (twoRes ∪ remRes3) := by
    ext A
    simp only [mem_union, twoRes, remRes3, mem_filter, mem_sdiff]
    constructor
    · intro hA
      by_cases hAC : A ∈ Cimg
      · exact Or.inl hAC
      · have hge2 := hmin.two_le_card_privSupport_of_mem_resMembers hB hpriv hA
        by_cases h2 : #(privSupport x A) = 2
        · exact Or.inr (Or.inl ⟨hA, h2⟩)
        · exact Or.inr (Or.inr ⟨⟨hA, hAC⟩, by omega⟩)
    · rintro (hAC | ⟨hA, _⟩ | ⟨⟨hA, _⟩, _⟩)
      · exact hCsub hAC
      · exact hA
      · exact hA
  exact ⟨hunion, hdisj_C, hdisj_23⟩

private lemma twoRes_filter_mem_add_eq {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ) {B : Fin 5 → Finset α} {x : Fin 5 → α}
    (hB : ∀ i, B i ∈ ℱ) (hxK : ∀ i, x i ∈ criticalSet ℱ) (hpriv : ∀ i j, x i ∈ B j ↔ j = i)
    (i : Fin 5) :
    let R₀ := nonprivateSet ℱ (univ.image x)
    let Cimg := R₀.image (maxAvoiding ℱ)
    let twoRes := (resMembers ℱ B).filter (fun A ↦ #(privSupport x A) = 2)
    let remRes3 := (resMembers ℱ B \ Cimg).filter (fun A ↦ 3 ≤ #(privSupport x A))
    #(twoRes.filter (x i ∈ ·)) + #R₀ + #(remRes3.filter (x i ∈ ·)) = resDeg ℱ := by
  intro R₀ Cimg twoRes remRes3
  obtain ⟨hpart, hdisj_C, hdisj_23⟩ := resMembers_partition_three hmin hB hxK hpriv
  have hfilt_part : (resMembers ℱ B).filter (x i ∈ ·) =
      Cimg.filter (x i ∈ ·) ∪ (twoRes.filter (x i ∈ ·) ∪ remRes3.filter (x i ∈ ·)) := by
    rw [hpart, filter_union, filter_union]
  have hdC : Disjoint (Cimg.filter (x i ∈ ·))
      (twoRes.filter (x i ∈ ·) ∪ remRes3.filter (x i ∈ ·)) := by
    rw [← filter_union]
    exact hdisj_C.mono (filter_subset _ _) (filter_subset _ _)
  have hd23 : Disjoint (twoRes.filter (x i ∈ ·)) (remRes3.filter (x i ∈ ·)) :=
    hdisj_23.mono (filter_subset _ _) (filter_subset _ _)
  have hC_all : Cimg.filter (x i ∈ ·) = Cimg := by
    rw [filter_eq_self]
    intro A hA
    rcases mem_image.mp hA with ⟨v, hv, rfl⟩
    rw [← mem_privSupport_iff, hmin.privSupport_maxAvoiding_eq_univ hxK hv]
    exact mem_univ i
  have hC_card : #Cimg = #R₀ := card_image_of_injOn (hmin.injOn_maxAvoiding_nonprivateSet x)
  have hdeg := hmin.card_resMembers_filter_mem_eq_resDeg hB hxK hpriv i
  rw [hfilt_part, card_union_of_disjoint hdC, card_union_of_disjoint hd23, hC_all, hC_card] at hdeg
  omega

private lemma boolFiber_pair_eq_inter_twoRes (ℱ : Finset (Finset α))
    {B : Fin 5 → Finset α} {x : Fin 5 → α}
    (hpriv : ∀ i j, x i ∈ B j ↔ j = i) {a b : Fin 5} (hab : a ≠ b) :
    let twoRes := (resMembers ℱ B).filter (fun A ↦ #(privSupport x A) = 2)
    twoRes.filter (x a ∈ ·) ∩ twoRes.filter (x b ∈ ·) =
      (boolFiber ℱ x {a, b}).erase (coverSpan B {a, b}) := by
  intro twoRes
  ext A
  simp only [mem_inter, mem_filter, twoRes, mem_resMembers_iff, mem_erase, mem_boolFiber_iff]
  constructor
  · rintro ⟨⟨⟨⟨hAF, hnot⟩, h2⟩, hxa⟩, ⟨_, hxb⟩⟩
    have hsub : {a, b} ⊆ privSupport x A := by
      intro i hi
      rcases mem_insert.mp hi with rfl | hi'
      · exact mem_privSupport_iff.mpr hxa
      · rw [mem_singleton.mp hi']
        exact mem_privSupport_iff.mpr hxb
    have hcard_ab : #({a, b} : Finset (Fin 5)) = 2 := by
      rw [card_insert_of_notMem (by simp [hab]), card_singleton]
    have hsup : privSupport x A = {a, b} :=
      (eq_of_subset_of_card_le hsub (by omega)).symm
    have hne : A ≠ coverSpan B {a, b} :=
      fun heq ↦ hnot {a, b} ⟨a, mem_insert_self a _⟩ heq.symm
    exact ⟨hne, hAF, hsup⟩
  · rintro ⟨hne, hAF, hsup⟩
    have hnot : ∀ J : Finset (Fin 5), J.Nonempty → coverSpan B J ≠ A := by
      intro J _ heq
      have hJ : J = {a, b} := by
        have := congrArg (privSupport x) heq
        rwa [privSupport_coverSpan hpriv J, hsup] at this
      exact hne (by rw [← heq, hJ])
    have hcard : #(privSupport x A) = 2 := by
      rw [hsup, card_insert_of_notMem (by simp [hab]), card_singleton]
    have hxa : x a ∈ A := by
      rw [← mem_privSupport_iff, hsup]
      exact mem_insert_self a {b}
    have hxb : x b ∈ A := by
      rw [← mem_privSupport_iff, hsup]
      exact mem_insert_of_mem (mem_singleton_self b)
    exact ⟨⟨⟨⟨hAF, hnot⟩, hcard⟩, hxa⟩, ⟨⟨⟨hAF, hnot⟩, hcard⟩, hxb⟩⟩

private lemma twoRes_ab_filter_notMem_le_seven {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ) {B : Fin 5 → Finset α} {x : Fin 5 → α}
    (hB : ∀ i, B i ∈ ℱ) (hpriv : ∀ i j, x i ∈ B j ↔ j = i)
    {u : α} {a b : Fin 5} (hab : a ≠ b) (hua : u ∈ B a) (hub : u ∈ B b) :
    let twoRes := (resMembers ℱ B).filter (fun A ↦ #(privSupport x A) = 2)
    #((twoRes.filter (x a ∈ ·) ∪ twoRes.filter (x b ∈ ·)).filter (u ∉ ·)) ≤ 7 := by
  intro twoRes
  let twoRes_ab := twoRes.filter (x a ∈ ·) ∪ twoRes.filter (x b ∈ ·)
  let TwoSets := (univ : Finset (Finset (Fin 5))).filter (fun J ↦ #J = 2)
  let TwoSets_ab := TwoSets.filter (fun J ↦ a ∈ J ∨ b ∈ J)
  have hTwo_ab_eq :
      twoRes_ab = TwoSets_ab.biUnion (fun J ↦ (boolFiber ℱ x J).erase (coverSpan B J)) := by
    ext A
    simp only [twoRes_ab, mem_union, mem_filter, twoRes, mem_resMembers_iff, mem_biUnion,
      TwoSets_ab, TwoSets, mem_univ, true_and, mem_erase, mem_boolFiber_iff]
    constructor
    · rintro (⟨⟨⟨hAF, hnot⟩, h2⟩, hxa⟩ | ⟨⟨⟨hAF, hnot⟩, h2⟩, hxb⟩)
      · refine ⟨privSupport x A, ⟨h2, Or.inl (mem_privSupport_iff.mpr hxa)⟩,
          fun heq ↦ hnot (privSupport x A) (card_pos.mp (by omega)) heq.symm, hAF, rfl⟩
      · refine ⟨privSupport x A, ⟨h2, Or.inr (mem_privSupport_iff.mpr hxb)⟩,
          fun heq ↦ hnot (privSupport x A) (card_pos.mp (by omega)) heq.symm, hAF, rfl⟩
    · rintro ⟨J, ⟨hJ2, haJ | hbJ⟩, hne, hAF, hsup⟩
      · have hnot : ∀ K : Finset (Fin 5), K.Nonempty → coverSpan B K ≠ A := fun K _ heq ↦ by
          have hKJ : K = J := by
            have := congrArg (privSupport x) heq
            rwa [privSupport_coverSpan hpriv K, hsup] at this
          exact hne (by rw [← heq, hKJ])
        have hxa : x a ∈ A := by rw [← mem_privSupport_iff, hsup]; exact haJ
        exact Or.inl ⟨⟨⟨hAF, hnot⟩, hsup ▸ hJ2⟩, hxa⟩
      · have hnot : ∀ K : Finset (Fin 5), K.Nonempty → coverSpan B K ≠ A := fun K _ heq ↦ by
          have hKJ : K = J := by
            have := congrArg (privSupport x) heq
            rwa [privSupport_coverSpan hpriv K, hsup] at this
          exact hne (by rw [← heq, hKJ])
        have hxb : x b ∈ A := by rw [← mem_privSupport_iff, hsup]; exact hbJ
        exact Or.inr ⟨⟨⟨hAF, hnot⟩, hsup ▸ hJ2⟩, hxb⟩
  have hbi_disj : (TwoSets_ab : Set (Finset (Fin 5))).PairwiseDisjoint
      (fun J ↦ (boolFiber ℱ x J).erase (coverSpan B J)) := fun _ _ _ _ hIJ ↦
    (boolFiber_disjoint_of_ne ℱ x hIJ).mono (erase_subset _ _) (erase_subset _ _)
  have hnot_part : twoRes_ab.filter (u ∉ ·) =
      TwoSets_ab.biUnion (fun J ↦ ((boolFiber ℱ x J).erase (coverSpan B J)).filter (u ∉ ·)) := by
    rw [hTwo_ab_eq, filter_biUnion]
  have hnot_disj : (TwoSets_ab : Set (Finset (Fin 5))).PairwiseDisjoint
      (fun J ↦ ((boolFiber ℱ x J).erase (coverSpan B J)).filter (u ∉ ·)) :=
    fun I hI J hJ hIJ ↦ (hbi_disj hI hJ hIJ).mono (filter_subset _ _) (filter_subset _ _)
  have hTwo_ab_card : #TwoSets_ab = 7 := twoSets_filter_mem_pair_card a b hab
  rw [hnot_part, card_biUnion hnot_disj]
  calc
    ∑ J ∈ TwoSets_ab, #(((boolFiber ℱ x J).erase (coverSpan B J)).filter (u ∉ ·))
        ≤ ∑ _ ∈ TwoSets_ab, 1 := by
      refine sum_le_sum fun J hJ ↦ ?_
      have hJ2 : #J = 2 := (mem_filter.mp (mem_filter.mp hJ).1).2
      have huS : u ∈ coverSpan B J := by
        rcases (mem_filter.mp hJ).2 with haJ | hbJ
        · exact mem_coverSpan_iff.mpr ⟨a, haJ, hua⟩
        · exact mem_coverSpan_iff.mpr ⟨b, hbJ, hub⟩
      exact hmin.card_filter_notMem_boolFiber_erase_le_one hB hpriv hJ2 huS
    _ = #TwoSets_ab := by rw [sum_const, smul_eq_mul, mul_one]
    _ = 7 := hTwo_ab_card

/-- **Residual degree lower bound**: under a five-member critical join-cover with private
coordinates, `4 * |R₀| + 4 ≤ d`. -/
theorem IsMinimalCounterexample.four_mul_card_nonprivateSet_add_four_le_resDeg
    {ℱ : Finset (Finset α)} (hmin : IsMinimalCounterexample 5 ℱ)
    {B : Fin 5 → Finset α} {x : Fin 5 → α}
    (hB : ∀ i, B i ∈ ℱ) (hxK : ∀ i, x i ∈ criticalSet ℱ) (hpriv : ∀ i j, x i ∈ B j ↔ j = i) :
    4 * #(nonprivateSet ℱ (univ.image x)) + 4 ≤ resDeg ℱ := by
  let R₀ := nonprivateSet ℱ (univ.image x)
  have hR7 := hmin.seven_le_card_nonprivateSet hB hxK hpriv
  have hRne : R₀.Nonempty := card_pos.mp (by change 7 ≤ #R₀ at hR7; omega)
  obtain ⟨u, huR, humax⟩ := R₀.exists_max_image (resFreq ℱ B) hRne
  have hsu2 : #(basisSupport B u) = 2 := hmin.card_basisSupport_eq_two hB hxK hpriv huR
  obtain ⟨a, b, hab, hσ_eq⟩ := card_eq_two.mp hsu2
  have hua : u ∈ B a := mem_basisSupport_iff.mp (hσ_eq ▸ mem_insert_self a {b})
  have hub : u ∈ B b := mem_basisSupport_iff.mp (hσ_eq ▸ mem_insert_of_mem (mem_singleton_self b))
  have huC_all : ∀ v ∈ R₀.erase u, u ∈ maxAvoiding ℱ v := by
    intro v hv
    rcases mem_erase.mp hv with ⟨hvu, hvR⟩
    have hv_le_u : resFreq ℱ B v ≤ resFreq ℱ B u := humax v hvR
    have hsv2 : #(basisSupport B v) = 2 := hmin.card_basisSupport_eq_two hB hxK hpriv hvR
    have hfreq_u := hmin.memberFreq_eq_boolean_add_resFreq hB hpriv u
    have hfreq_v := hmin.memberFreq_eq_boolean_add_resFreq hB hpriv v
    rw [hsu2] at hfreq_u
    rw [hsv2] at hfreq_v
    have hfreq_le : ℱ.memberFreq v ≤ ℱ.memberFreq u := by omega
    exact hmin.mem_maxAvoiding_of_memberFreq_le
      (mem_nonprivateSet_iff.mp huR).1 (mem_nonprivateSet_iff.mp hvR).1 hvu.symm hfreq_le
  let Cimg := R₀.image (maxAvoiding ℱ)
  let twoRes := (resMembers ℱ B).filter (fun A ↦ #(privSupport x A) = 2)
  let remRes3 := (resMembers ℱ B \ Cimg).filter (fun A ↦ 3 ≤ #(privSupport x A))
  let twoRes_ab := twoRes.filter (x a ∈ ·) ∪ twoRes.filter (x b ∈ ·)
  have hnot_ub : #(twoRes_ab.filter (u ∉ ·)) ≤ 7 :=
    twoRes_ab_filter_notMem_le_seven hmin hB hpriv hab hua hub
  have hCimg'_sub : (R₀.erase u).image (maxAvoiding ℱ) ⊆ (resMembers ℱ B).filter (u ∈ ·) := by
    intro A hA
    rcases mem_image.mp hA with ⟨v, hv, rfl⟩
    exact mem_filter.mpr
      ⟨hmin.maxAvoiding_mem_resMembers hB hxK hpriv (erase_subset _ _ hv), huC_all v hv⟩
  have htwo_mem_sub : twoRes_ab.filter (u ∈ ·) ⊆ (resMembers ℱ B).filter (u ∈ ·) := by
    intro A hA
    rcases mem_filter.mp hA with ⟨hAab, huA⟩
    refine mem_filter.mpr ⟨?_, huA⟩
    rcases mem_union.mp hAab with h1 | h2
    · exact filter_subset _ _ (filter_subset _ _ h1)
    · exact filter_subset _ _ (filter_subset _ _ h2)
  have hdisj_Cu : Disjoint ((R₀.erase u).image (maxAvoiding ℱ)) (twoRes_ab.filter (u ∈ ·)) := by
    rw [disjoint_left]
    intro A hAC hAt
    rcases mem_image.mp hAC with ⟨v, hv, rfl⟩
    have h5 : #(privSupport x (maxAvoiding ℱ v)) = 5 := by
      rw [hmin.privSupport_maxAvoiding_eq_univ hxK (erase_subset _ _ hv),
        card_univ, Fintype.card_fin]
    have hAt' := (mem_filter.mp hAt).1
    rcases mem_union.mp hAt' with h1 | h2
    · have := (mem_filter.mp (filter_subset _ _ h1)).2
      omega
    · have := (mem_filter.mp (filter_subset _ _ h2)).2
      omega
  have hresFreq_lb : (#R₀ - 1) + #(twoRes_ab.filter (u ∈ ·)) ≤ resFreq ℱ B u := by
    have hinj' : Set.InjOn (maxAvoiding ℱ) ((R₀.erase u : Finset α) : Set α) :=
      (hmin.injOn_maxAvoiding_nonprivateSet x).mono (coe_subset.mpr (erase_subset _ _))
    have hCimg'_card : #((R₀.erase u).image (maxAvoiding ℱ)) = #R₀ - 1 := by
      rw [card_image_of_injOn hinj', card_erase_of_mem huR]
    have hle := card_le_card (union_subset hCimg'_sub htwo_mem_sub)
    rw [card_union_of_disjoint hdisj_Cu, hCimg'_card, ← resFreq_def] at hle
    exact hle
  have htwo_ab_split : #twoRes_ab = #(twoRes_ab.filter (u ∈ ·)) + #(twoRes_ab.filter (u ∉ ·)) :=
    (card_filter_add_card_filter_not (s := twoRes_ab) (p := fun A ↦ u ∈ A)).symm
  have heu_ub := hmin.resFreq_add_le_resDeg hB hxK hpriv huR
  rw [hsu2] at heu_ub
  norm_num at heu_ub
  have hHa := twoRes_filter_mem_add_eq hmin hB hxK hpriv a
  have hHb := twoRes_filter_mem_add_eq hmin hB hxK hpriv b
  have hinter_eq := boolFiber_pair_eq_inter_twoRes ℱ hpriv hab
  have hinc_ex : #twoRes_ab + fiberResCard ℱ x {a, b} =
      #(twoRes.filter (x a ∈ ·)) + #(twoRes.filter (x b ∈ ·)) := by
    have h := card_union_add_card_inter (twoRes.filter (x a ∈ ·)) (twoRes.filter (x b ∈ ·))
    have hcov : coverSpan B {a, b} ∈ boolFiber ℱ x {a, b} :=
      ((hmin.booleanFiber_properties hB hpriv).2.1 {a, b} ⟨a, mem_insert_self a _⟩).1
    rw [hinter_eq, card_erase_of_mem hcov, ← fiberResCard_def] at h
    exact h
  have hqab_le : fiberResCard ℱ x {a, b} ≤ #R₀ := by
    have h2 : #({a, b} : Finset (Fin 5)) = 2 := by
      rw [card_insert_of_notMem (by simp [hab]), card_singleton]
    have h1 := hmin.fiberResCard_le_card_inter_nonprivateSet hB hpriv h2
    exact h1.trans (card_le_card inter_subset_right)
  let h := #remRes3
  have hHa_le : #(remRes3.filter (x a ∈ ·)) ≤ h := card_le_card (filter_subset _ _)
  have hHb_le : #(remRes3.filter (x b ∈ ·)) ≤ h := card_le_card (filter_subset _ _)
  have hh_le_E : h ≤ resExcess ℱ x := by
    rw [← hmin.sum_card_privSupport_sub_two_eq_resExcess hB hxK hpriv]
    have hge1 : ∀ A ∈ remRes3, 1 ≤ #(privSupport x A) - 2 := fun A hA ↦ by
      have := (mem_filter.mp hA).2
      omega
    calc
      h = ∑ _ ∈ remRes3, 1 := by rw [sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ A ∈ remRes3, (#(privSupport x A) - 2) := sum_le_sum hge1
      _ ≤ ∑ A ∈ resMembers ℱ B \ Cimg, (#(privSupport x A) - 2) :=
        sum_le_sum_of_subset (filter_subset _ _)
  have h3R2 := hmin.three_mul_card_nonprivateSet_add_two_le_resDeg hB hxK hpriv
  have hE_def := resExcess_def ℱ x
  change resExcess ℱ x = resDeg ℱ - 3 * #R₀ - 2 at hE_def
  change 4 * #R₀ + 4 ≤ resDeg ℱ
  change 7 ≤ #R₀ at hR7
  change 3 * #R₀ + 2 ≤ resDeg ℱ at h3R2
  change #(twoRes.filter (x a ∈ ·)) + #R₀ + #(remRes3.filter (x a ∈ ·)) = resDeg ℱ at hHa
  change #(twoRes.filter (x b ∈ ·)) + #R₀ + #(remRes3.filter (x b ∈ ·)) = resDeg ℱ at hHb
  omega

end ResidualDegreeLower

/-! ### 2. Section 7.5 convexity contradiction and Theorem 7.3 -/

section ConvexityContradiction

variable [DecidableEq α]

private lemma sq_sum_le_card_mul_sum_sq_int {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (#s : ℤ) * ∑ i ∈ s, (f i) ^ 2 := by
  have hnonneg : (0 : ℤ) ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ sq_nonneg _
  have hexpand : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((#s : ℤ) * ∑ i ∈ s, (f i) ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    have hinner : ∀ i : ι, ∑ j ∈ s, (f i - f j) ^ 2 =
        (#s : ℤ) * (f i) ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, (f j) ^ 2 := by
      intro i
      have h1 : ∀ j : ι, (f i - f j) ^ 2 = (f i) ^ 2 + (-2 * f i * f j + (f j) ^ 2) := fun j ↦ by
        ring
      simp_rw [h1, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
      ring
    simp_rw [hinner, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    have hsum_mul : ∑ i ∈ s, 2 * f i * ∑ j ∈ s, f j = 2 * (∑ i ∈ s, f i) ^ 2 := by
      rw [← sum_mul]
      have : ∑ i ∈ s, 2 * f i = 2 * ∑ i ∈ s, f i := (mul_sum s f 2).symm
      rw [this]
      ring
    rw [hsum_mul]
    ring
  linarith

/-- **Nonprivate incidence bound**: under a five-cover in a `5`-minimal counterexample,
`2 * ∑_{|J|=2} q_J (q_J - 1) + R (R - 1) + 16R ≤ 2Rd`. -/
theorem IsMinimalCounterexample.two_mul_sum_fiberResCard_mul_sub_one_le
    {ℱ : Finset (Finset α)} (hmin : IsMinimalCounterexample 5 ℱ)
    {B : Fin 5 → Finset α} {x : Fin 5 → α}
    (hB : ∀ i, B i ∈ ℱ) (hxK : ∀ i, x i ∈ criticalSet ℱ) (hpriv : ∀ i j, x i ∈ B j ↔ j = i) :
    let TwoSets := (univ : Finset (Finset (Fin 5))).filter (fun J ↦ #J = 2)
    let R := #(nonprivateSet ℱ (univ.image x))
    2 * ∑ J ∈ TwoSets, fiberResCard ℱ x J * (fiberResCard ℱ x J - 1) + R * (R - 1) + 16 * R ≤
      2 * R * resDeg ℱ := by
  intro TwoSets R
  let R₀ := nonprivateSet ℱ (univ.image x)
  let Cimg := R₀.image (maxAvoiding ℱ)
  let twoRes := (resMembers ℱ B).filter (fun A ↦ #(privSupport x A) = 2)
  have htwoRes_part :
      twoRes = TwoSets.biUnion (fun J ↦ (boolFiber ℱ x J).erase (coverSpan B J)) := by
    ext A
    simp only [twoRes, mem_filter, mem_resMembers_iff, mem_biUnion, TwoSets, mem_univ, true_and,
      mem_erase, mem_boolFiber_iff]
    constructor
    · rintro ⟨⟨hAF, hnot⟩, h2⟩
      exact ⟨privSupport x A, h2,
        fun heq ↦ hnot (privSupport x A) (card_pos.mp (by omega)) heq.symm, hAF, rfl⟩
    · rintro ⟨J, hJ2, hne, hAF, hsup⟩
      have hnot : ∀ K : Finset (Fin 5), K.Nonempty → coverSpan B K ≠ A := fun K _ heq ↦ by
        have hKJ : K = J := by
          have := congrArg (privSupport x) heq
          rwa [privSupport_coverSpan hpriv K, hsup] at this
        exact hne (by rw [← heq, hKJ])
      exact ⟨⟨hAF, hnot⟩, hsup ▸ hJ2⟩
  have hbi_disj : (TwoSets : Set (Finset (Fin 5))).PairwiseDisjoint
      (fun J ↦ (boolFiber ℱ x J).erase (coverSpan B J)) := fun _ _ _ _ hIJ ↦
    (boolFiber_disjoint_of_ne ℱ x hIJ).mono (erase_subset _ _) (erase_subset _ _)
  have hsum_q :
      ∑ J ∈ TwoSets, fiberResCard ℱ x J * (fiberResCard ℱ x J - 1) ≤
        ∑ A ∈ twoRes, #(A ∩ R₀) := by
    calc
      ∑ J ∈ TwoSets, fiberResCard ℱ x J * (fiberResCard ℱ x J - 1)
          ≤ ∑ J ∈ TwoSets, ∑ A ∈ (boolFiber ℱ x J).erase (coverSpan B J), #(A ∩ R₀) :=
        sum_le_sum fun J hJ ↦
          hmin.fiberResCard_mul_sub_one_le_sum_inter_nonprivateSet hB hpriv (mem_filter.mp hJ).2
      _ = ∑ A ∈ twoRes, #(A ∩ R₀) := by rw [htwoRes_part, sum_biUnion hbi_disj]
  have hCsub : Cimg ⊆ resMembers ℱ B := fun A hA ↦ by
    rcases mem_image.mp hA with ⟨v, hv, rfl⟩
    exact hmin.maxAvoiding_mem_resMembers hB hxK hpriv hv
  have htwo_sub : twoRes ⊆ resMembers ℱ B := filter_subset _ _
  have hdisj_C2 : Disjoint Cimg twoRes := by
    rw [disjoint_left]
    intro A hAC hA2
    rcases mem_image.mp hAC with ⟨v, hv, rfl⟩
    have h5 : #(privSupport x (maxAvoiding ℱ v)) = 5 := by
      rw [hmin.privSupport_maxAvoiding_eq_univ hxK hv, card_univ, Fintype.card_fin]
    have h2 := (mem_filter.mp hA2).2
    omega
  have hsplit_sum :
      ∑ A ∈ Cimg, #(A ∩ R₀) + ∑ A ∈ twoRes, #(A ∩ R₀) ≤
        ∑ A ∈ resMembers ℱ B, #(A ∩ R₀) := by
    rw [← sum_union hdisj_C2]
    exact sum_le_sum_of_subset (union_subset hCsub htwo_sub)
  have htotal_inc :
      ∑ A ∈ resMembers ℱ B, #(A ∩ R₀) = ∑ u ∈ R₀, resFreq ℱ B u := by
    have hcard_int : ∀ A : Finset α, #(A ∩ R₀) = ∑ u ∈ R₀, (if u ∈ A then 1 else 0) := by
      intro A
      rw [← card_filter]
      congr 1
      ext u
      simp [mem_inter, mem_filter, and_comm]
    simp_rw [hcard_int]
    rw [sum_comm]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [resFreq_def, card_filter]
  have hinc_ub : ∑ u ∈ R₀, resFreq ℱ B u + 8 * R ≤ R * resDeg ℱ := by
    have hper : ∀ u ∈ R₀, resFreq ℱ B u + 8 ≤ resDeg ℱ := fun u hu ↦ by
      have he := hmin.resFreq_add_le_resDeg hB hxK hpriv hu
      rw [hmin.card_basisSupport_eq_two hB hxK hpriv hu] at he
      norm_num at he
      exact he
    calc
      ∑ u ∈ R₀, resFreq ℱ B u + 8 * R
          = ∑ u ∈ R₀, resFreq ℱ B u + ∑ _ ∈ R₀, 8 := by
        rw [sum_const, smul_eq_mul, mul_comm]
      _ = ∑ u ∈ R₀, (resFreq ℱ B u + 8) := (sum_add_distrib).symm
      _ ≤ ∑ _ ∈ R₀, resDeg ℱ := sum_le_sum hper
      _ = R * resDeg ℱ := by rw [sum_const, smul_eq_mul]
  have hC_lower : R * (R - 1) ≤ 2 * ∑ A ∈ Cimg, #(A ∩ R₀) := by
    have hCimg_rw :
        ∑ A ∈ Cimg, #(A ∩ R₀) =
          ∑ v ∈ R₀, ∑ u ∈ R₀, (if u ∈ maxAvoiding ℱ v then 1 else 0) := by
      rw [sum_image (hmin.injOn_maxAvoiding_nonprivateSet x)]
      refine sum_congr rfl fun v _ ↦ ?_
      rw [← card_filter]
      congr 1
      ext u
      simp [mem_inter, mem_filter, and_comm]
    have hpair_ge :
        ∑ v ∈ R₀, ∑ u ∈ R₀, (if u ≠ v then 1 else 0) ≤
          2 * ∑ v ∈ R₀, ∑ u ∈ R₀, (if u ∈ maxAvoiding ℱ v then 1 else 0) := by
      have htwo :
          2 * ∑ v ∈ R₀, ∑ u ∈ R₀, (if u ∈ maxAvoiding ℱ v then 1 else 0) =
            ∑ v ∈ R₀, ∑ u ∈ R₀,
              ((if u ∈ maxAvoiding ℱ v then 1 else 0) +
                (if v ∈ maxAvoiding ℱ u then 1 else 0)) := by
        rw [two_mul]
        conv_lhs =>
          arg 2
          rw [sum_comm]
        rw [← sum_add_distrib]
        refine sum_congr rfl fun _ _ ↦ ?_
        rw [← sum_add_distrib]
      rw [htwo]
      refine sum_le_sum fun v hv ↦ sum_le_sum fun u hu ↦ ?_
      by_cases huv : u = v
      · simp [huv]
      · simp only [huv, ne_eq, not_false_eq_true, ↓reduceIte]
        by_cases hfreq : ℱ.memberFreq v ≤ ℱ.memberFreq u
        · have hm := hmin.mem_maxAvoiding_of_memberFreq_le
            (mem_nonprivateSet_iff.mp hu).1 (mem_nonprivateSet_iff.mp hv).1 huv hfreq
          simp [hm]
        · have hfreq' : ℱ.memberFreq u ≤ ℱ.memberFreq v := by omega
          have hm := hmin.mem_maxAvoiding_of_memberFreq_le
            (mem_nonprivateSet_iff.mp hv).1 (mem_nonprivateSet_iff.mp hu).1 (Ne.symm huv) hfreq'
          simp [hm]
    have hdiag_card : ∑ v ∈ R₀, ∑ u ∈ R₀, (if u ≠ v then 1 else 0) = R * (R - 1) := by
      have hinner : ∀ v ∈ R₀, ∑ u ∈ R₀, (if u ≠ v then 1 else 0) = R - 1 := fun v hv ↦ by
        rw [← card_filter]
        have heq : R₀.filter (fun u ↦ u ≠ v) = R₀.erase v := by
          ext u
          simp [mem_filter, mem_erase, and_comm]
        rw [heq, card_erase_of_mem hv]
      rw [sum_congr rfl hinner, sum_const, smul_eq_mul]
    rw [hCimg_rw]
    omega
  have hmul : 2 * (R * resDeg ℱ) = 2 * R * resDeg ℱ := by ring
  omega

/-- **Five-cover exclusion (indexed form)**: no `5`-minimal counterexample admits a five-member
basis `B : Fin 5 → ℱ` with private critical coordinates `x : Fin 5 → α`. -/
theorem IsMinimalCounterexample.not_five_cover {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ) {B : Fin 5 → Finset α} {x : Fin 5 → α}
    (hB : ∀ i, B i ∈ ℱ) (hxK : ∀ i, x i ∈ criticalSet ℱ) (hpriv : ∀ i j, x i ∈ B j ↔ j = i) :
    False := by
  let TwoSets := (univ : Finset (Finset (Fin 5))).filter (fun J ↦ #J = 2)
  have hTwo_card : #TwoSets = 10 := by
    have hpow : TwoSets = (univ : Finset (Fin 5)).powersetCard 2 := by
      ext J
      simp [TwoSets, mem_powersetCard, subset_univ]
    rw [hpow, card_powersetCard, card_univ, Fintype.card_fin]
    decide
  have hR7 : 7 ≤ #(nonprivateSet ℱ (univ.image x)) :=
    hmin.seven_le_card_nonprivateSet hB hxK hpriv
  have hd_lb : 4 * #(nonprivateSet ℱ (univ.image x)) + 4 ≤ resDeg ℱ :=
    hmin.four_mul_card_nonprivateSet_add_four_le_resDeg hB hxK hpriv
  have hP_lb : resDeg ℱ + 2 * #(nonprivateSet ℱ (univ.image x)) + 3 ≤ twoSupportResCount ℱ x :=
    hmin.resDeg_add_two_mul_card_le_twoSupportResCount hB hxK hpriv
  have hinc := hmin.two_mul_sum_fiberResCard_mul_sub_one_le hB hxK hpriv
  let S : ℕ := ∑ J ∈ TwoSets, fiberResCard ℱ x J * (fiberResCard ℱ x J - 1)
  have hCS : (twoSupportResCount ℱ x : ℤ) ^ 2 ≤
      10 * ∑ J ∈ TwoSets, (fiberResCard ℱ x J : ℤ) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq_int TwoSets (fun J ↦ (fiberResCard ℱ x J : ℤ))
    have h10 : ((#TwoSets : ℕ) : ℤ) = 10 := by
      rw [hTwo_card]
      norm_num
    rw [h10] at h
    rw [twoSupportResCount_def]
    push_cast
    exact h
  have hS_int : (S : ℤ) = ∑ J ∈ TwoSets, (fiberResCard ℱ x J : ℤ) ^ 2 -
      (twoSupportResCount ℱ x : ℤ) := by
    have hterm : ∀ J : Finset (Fin 5),
        ((fiberResCard ℱ x J * (fiberResCard ℱ x J - 1) : ℕ) : ℤ) =
          (fiberResCard ℱ x J : ℤ) ^ 2 - (fiberResCard ℱ x J : ℤ) := by
      intro J
      cases hq : fiberResCard ℱ x J with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel]
        push_cast
        ring
    simp only [S, twoSupportResCount_def, Nat.cast_sum]
    simp_rw [hterm, sum_sub_distrib]
    dsimp only [TwoSets]
  have h10S : (twoSupportResCount ℱ x : ℤ) ^ 2 - 10 * (twoSupportResCount ℱ x : ℤ) ≤
      10 * (S : ℤ) := by
    linarith
  let R : ℤ := (#(nonprivateSet ℱ (univ.image x)) : ℤ)
  let d : ℤ := (resDeg ℱ : ℤ)
  let P : ℤ := (twoSupportResCount ℱ x : ℤ)
  let P0 : ℤ := d + 2 * R + 3
  have hR7' : 7 ≤ R := by
    dsimp only [R]
    exact_mod_cast hR7
  have hd_lb' : 4 * R + 4 ≤ d := by
    dsimp only [R, d]
    exact_mod_cast hd_lb
  have hP_lb' : P0 ≤ P := by
    dsimp only [P0, P, d, R]
    exact_mod_cast hP_lb
  have hP0_ge : 5 ≤ P0 := by linarith
  have hmono_P : P0 ^ 2 - 10 * P0 ≤ P ^ 2 - 10 * P := by
    have hprod : 0 ≤ (P - P0) * (P + P0 - 10) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hinc_int : 2 * (S : ℤ) + (R ^ 2 - R) + 16 * R ≤ 2 * R * d := by
    have hR1 : ((#(nonprivateSet ℱ (univ.image x)) - 1 : ℕ) : ℤ) = R - 1 := by
      dsimp only [R]
      omega
    have h' : ((2 * S + #(nonprivateSet ℱ (univ.image x)) *
        (#(nonprivateSet ℱ (univ.image x)) - 1) +
        16 * #(nonprivateSet ℱ (univ.image x)) : ℕ) : ℤ) ≤
        ((2 * #(nonprivateSet ℱ (univ.image x)) * resDeg ℱ : ℕ) : ℤ) := by
      exact_mod_cast hinc
    push_cast at h'
    rw [hR1] at h'
    dsimp only [R, d]
    nlinarith
  have hreq : P0 ^ 2 - 10 * P0 + 5 * (R ^ 2 - R) + 80 * R ≤ 10 * R * d := by linarith
  let eta : ℤ := d - (4 * R + 4)
  have heta : 0 ≤ eta := by linarith
  have hpoly : P0 ^ 2 - 10 * P0 + 5 * (R ^ 2 - R) + 80 * R - 10 * R * d =
      R ^ 2 + 2 * R * eta + 59 * R + eta ^ 2 + 4 * eta - 21 := by
    dsimp [P0, eta]
    ring
  have hpos : 0 < R ^ 2 + 2 * R * eta + 59 * R + eta ^ 2 + 4 * eta - 21 := by nlinarith
  linarith

/-- **Five-cover exclusion**: no `5`-minimal counterexample has critical join-cover number
equal to `5`. -/
theorem IsMinimalCounterexample.criticalJoinCoverNum_ne_five {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ) :
    criticalJoinCoverNum ℱ ≠ 5 := by
  intro h5
  obtain ⟨ℬ, hℬ, hcard⟩ := exists_min_card_isCriticalJoinCover hmin.isUnionClosed
  rw [h5] at hcard
  obtain ⟨B₀, x₀, _, hB₀_img, hx₀⟩ := hℬ.exists_fin_indexing
  let B : Fin 5 → Finset α := fun i ↦ B₀ ⟨i.val, by omega⟩
  let x : Fin 5 → α := fun i ↦ x₀ ⟨i.val, by omega⟩
  have hsubJ : ℬ ⊆ joinIrreducibles ℱ := ((isCriticalJoinCover_def ℱ ℬ).mp hℬ.1).1
  have hB : ∀ i : Fin 5, B i ∈ ℱ := fun i ↦
    joinIrreducibles_subset ℱ (hsubJ (hB₀_img ▸ mem_image_of_mem B₀ (mem_univ _)))
  have hxK : ∀ i : Fin 5, x i ∈ criticalSet ℱ := fun i ↦ (hx₀ ⟨i.val, by omega⟩).1
  have hpriv : ∀ i j : Fin 5, x i ∈ B j ↔ j = i := fun i j ↦ by
    dsimp [B, x]
    rw [(hx₀ ⟨i.val, by omega⟩).2 ⟨j.val, by omega⟩]
    exact ⟨fun h ↦ Fin.ext (congrArg (Fin.val : Fin #ℬ → ℕ) h), fun h ↦ by subst h; rfl⟩
  exact hmin.not_five_cover hB hxK hpriv

/-- **Critical join-cover dichotomy**: every `5`-minimal counterexample has critical join-cover
number equal to `3` or `4`. -/
theorem IsMinimalCounterexample.criticalJoinCoverNum_eq_three_or_four {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ) :
    criticalJoinCoverNum ℱ = 3 ∨ criticalJoinCoverNum ℱ = 4 := by
  have h3 := hmin.three_le_criticalJoinCoverNum
  have h5 := hmin.criticalJoinCoverNum_le_five
  have hne5 := hmin.criticalJoinCoverNum_ne_five
  omega

end ConvexityContradiction

end Papers.arxiv_2608_25147
