module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kada Williams, "Three-Layer Intersecting
   Temperate Families", arXiv:2609.24747, https://arxiv.org/abs/2609.24747. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2609_24747.TemperateChains

import PaperLib.Combinatorics.SetFamily.LovaszShadow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kruskal–Katona Avoidance Rigidity and Small-Parameter Classifications

This module formalizes the two-step Kruskal–Katona shadow-avoidance rigidity step for `3 ≤ k` on an
even ground set of cardinality `2 * k`, together with the sharp cardinality bounds and complete
extremal classifications for the small parameters `k = 1` (`|α| = 2`) and `k = 2` (`|α| = 4`), in
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_24747.exists_avoiding_element_of_shadow_two_avoidance`: for `3 ≤ k` and
  `Fintype.card α = 2 * k`, if `ℱ ⊆ univ.powersetCard (k + 2)` has cardinality
  `(2 * k - 1).choose (k + 2)`, `𝒢 ⊆ univ.powersetCard k` satisfies `2 * #𝒢 = (2 * k).choose k`,
  and no `C ∈ 𝒢` is contained in any `A ∈ ℱ`, then there exists `a : α` such that `ℱ` consists of
  all `(k + 2)`-sets avoiding `a` and `𝒢` consists of all `k`-sets containing `a`.
* `Papers.arxiv_2609_24747.card_le_maxThreeLayerCard_one` and
  `Papers.arxiv_2609_24747.card_eq_maxThreeLayerCard_one_iff`: sharp upper bound `2` and
  lightning uniqueness at `k = 1` (`Fintype.card α = 2`).
* `Papers.arxiv_2609_24747.triangleThreeLayer`: the triangle-plus-`3`-layer family
  `T.powersetCard 2 ∪ Finset.univ.powersetCard 3`, along with containment, intersecting,
  temperateness, cardinality, and non-lightning properties when `Fintype.card α = 4` and `#T = 3`.
* `Papers.arxiv_2609_24747.exists_nonLightning_maximizer_fin_four`: explicit `Fin 4` witness at
  `k = 2` achieving the maximum cardinality `maxThreeLayerCard 2 = 7` among intersecting temperate
  subfamilies of `threeLayer (Fin 4) 2` while distinct from every `lightning 2 a`.
* `Papers.arxiv_2609_24747.card_le_maxThreeLayerCard_two` and
  `Papers.arxiv_2609_24747.card_eq_maxThreeLayerCard_two_iff`: sharp upper bound `7` and exact
  classification of all maximizers at `k = 2` (`Fintype.card α = 4`) as either lightnings or
  `triangleThreeLayer T` with `#T = 3`.

## Source correspondence

* Abstract (`main_3_.tex`, lines 35–37) and Section 1 (`main_3_.tex`, line 48):
  `card_le_maxThreeLayerCard_one`, `card_eq_maxThreeLayerCard_one_iff`,
  `card_le_maxThreeLayerCard_two`, `card_eq_maxThreeLayerCard_two_iff`,
  `exists_nonLightning_maximizer_fin_four`.
* Section 5 (`main_3_.tex`, lines 160–163): `exists_avoiding_element_of_shadow_two_avoidance`.

## Formalization Notes

While the cardinality bound `#𝒜 ≤ maxThreeLayerCard k` holds for all `k ≥ 1`, at `k = 2`
(`Fintype.card α = 4`, where `(2 * k - 1).choose (k + 2) = Nat.choose 3 4 = 0`) the four
triangle-plus-`3`-layer families `T.powersetCard 2 ∪ Finset.univ.powersetCard 3` (`#T = 3`) also
achieve the maximum cardinality `7` alongside the four lightnings
(`exists_nonLightning_maximizer_fin_four` and `card_eq_maxThreeLayerCard_two_iff`), whereas for
`k ≥ 3` and `k = 1` lightnings are the unique maximizers.
-/

public section

open scoped Finset FinsetFamily

namespace Papers.arxiv_2609_24747

/-! ### Section 5: Two-step Kruskal–Katona avoidance rigidity (`3 ≤ k`) -/

section ShadowAvoidanceRigidity

private lemma central_choose_eq_two_mul_choose {k : ℕ} (hk : 1 ≤ k) :
    (2 * k).choose k = 2 * (2 * k - 1).choose k := by
  rcases k with _ | m
  · omega
  · have hsymm : (2 * m + 1).choose m = (2 * m + 1).choose (m + 1) := by
      have hs := Nat.choose_symm (by omega : m + 1 ≤ 2 * m + 1)
      have hsub : 2 * m + 1 - (m + 1) = m := by omega
      rwa [hsub] at hs
    have hstep : (2 * (m + 1)).choose (m + 1) =
        (2 * m + 1).choose m + (2 * m + 1).choose (m + 1) := by
      change (2 * m + 1 + 1).choose (m + 1) = _
      exact Nat.choose_succ_succ (2 * m + 1) m
    have hsub1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [hstep, hsub1, hsymm]
    omega

private lemma powersetCard_eq_filter_notMem_of_compl_eq_singleton
    {α : Type*} [Fintype α] [DecidableEq α] {M : Finset α} {a : α} (hMc : Mᶜ = {a}) (r : ℕ) :
    M.powersetCard r = (Finset.univ.powersetCard r).filter (a ∉ ·) := by
  have hmemM : ∀ x : α, x ∈ M ↔ x ≠ a := by
    intro x
    have hx : x ∈ Mᶜ ↔ x = a := by rw [hMc, Finset.mem_singleton]
    rw [Finset.mem_compl] at hx
    exact (not_iff_comm.mp hx).symm
  ext B
  rw [Finset.mem_powersetCard, Finset.mem_filter, Finset.mem_powersetCard]
  refine ⟨fun ⟨hBM, hBr⟩ ↦ ⟨⟨Finset.subset_univ B, hBr⟩, fun haB ↦ (hmemM a).mp (hBM haB) rfl⟩,
    fun ⟨⟨_, hBr⟩, haB⟩ ↦ ⟨fun x hxB ↦ (hmemM x).mpr fun hxa ↦ haB (hxa ▸ hxB), hBr⟩⟩

private lemma shadow_two_subset_powersetCard_sdiff
    {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ} {ℱ 𝒢 : Finset (Finset α)}
    (hℱ : ℱ ⊆ Finset.univ.powersetCard (k + 2))
    (hAvoid : ∀ A ∈ ℱ, ∀ C ∈ 𝒢, ¬(C ⊆ A)) :
    ∂^[2] ℱ ⊆ Finset.univ.powersetCard k \ 𝒢 := by
  intro C hC
  change C ∈ ∂ (∂ ℱ) at hC
  obtain ⟨B, hB, y, hyB, rfl⟩ := Finset.mem_shadow_iff.mp hC
  obtain ⟨A, hA, x, hxA, rfl⟩ := Finset.mem_shadow_iff.mp hB
  have hAcard : #A = k + 2 := (Finset.mem_powersetCard.mp (hℱ hA)).2
  have hBcard : #(A.erase x) = k + 1 := by
    rw [Finset.card_erase_of_mem hxA, hAcard]; omega
  have hCcard : #((A.erase x).erase y) = k := by
    rw [Finset.card_erase_of_mem hyB, hBcard, Nat.add_sub_cancel]
  have hCsubA : (A.erase x).erase y ⊆ A :=
    (Finset.erase_subset y (A.erase x)).trans (Finset.erase_subset x A)
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hCcard⟩, ?_⟩
  exact fun hC𝒢 ↦ hAvoid A hA _ hC𝒢 hCsubA

private lemma card_shadow_eq_choose_of_card_shadow_two_eq
    {α : Type*} [DecidableEq α] {k : ℕ} (hk : 3 ≤ k) {ℱ : Finset (Finset α)}
    (hℱsz : (ℱ : Set (Finset α)).Sized (k + 2))
    (hℱcard : #ℱ = (2 * k - 1).choose (k + 2))
    (hshad2 : #(∂^[2] ℱ) = (2 * k - 1).choose k) :
    #(∂ ℱ) = (2 * k - 1).choose (k + 1) := by
  have ht_ge : ((k + 2 : ℕ) : ℝ) ≤ ((2 * k - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : k + 2 ≤ 2 * k - 1)
  have hcard_real : Ring.choose ((2 * k - 1 : ℕ) : ℝ) (k + 2) ≤ (#ℱ : ℝ) := by
    rw [Ring.choose_natCast, hℱcard]
  have hshad1_ge_real :=
    Finset.choose_pred_le_card_shadow (by omega : 1 ≤ k + 2) ht_ge hℱsz hcard_real
  rw [show k + 2 - 1 = k + 1 by omega, Ring.choose_natCast] at hshad1_ge_real
  have hshad1_ge : (2 * k - 1).choose (k + 1) ≤ #(∂ ℱ) := by
    exact_mod_cast hshad1_ge_real
  refine le_antisymm ?_ hshad1_ge
  by_contra! hgt
  obtain ⟨s, hs_lo, hs_eq⟩ :=
    Ring.exists_choose_real_eq (r := k + 1) (by omega : 1 ≤ k + 1)
      (by positivity : (0 : ℝ) ≤ (#(∂ ℱ) : ℝ))
  have hs_gt : ((2 * k - 1 : ℕ) : ℝ) < s := by
    by_contra! hs_le
    have hmem_t : ((2 * k - 1 : ℕ) : ℝ) ∈ Set.Ici ((k + 1 - 1 : ℕ) : ℝ) := by
      rw [Set.mem_Ici]
      exact_mod_cast (by omega : k + 1 - 1 ≤ 2 * k - 1)
    have hch_le :
        Ring.choose s (k + 1) ≤ Ring.choose ((2 * k - 1 : ℕ) : ℝ) (k + 1) :=
      (Ring.strictMonoOn_choose_real (r := k + 1) (by omega)).monotoneOn
        (Set.mem_Ici.mpr hs_lo) hmem_t hs_le
    rw [hs_eq, Ring.choose_natCast] at hch_le
    have hgt_real : (((2 * k - 1).choose (k + 1) : ℕ) : ℝ) < (#(∂ ℱ) : ℝ) := by
      exact_mod_cast hgt
    linarith
  have hs_ge_r : ((k + 1 : ℕ) : ℝ) ≤ s := by
    have hle : ((k + 1 : ℕ) : ℝ) ≤ ((2 * k - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : k + 1 ≤ 2 * k - 1)
    exact hle.trans hs_gt.le
  have hshad_sz : (∂ ℱ : Set (Finset α)).Sized (k + 1) := hℱsz.shadow
  have hshad2_ge :=
    Finset.choose_pred_le_card_shadow (by omega : 1 ≤ k + 1) hs_ge_r hshad_sz hs_eq.le
  rw [Nat.add_sub_cancel] at hshad2_ge
  have hmem_l : ((2 * k - 1 : ℕ) : ℝ) ∈ Set.Ici ((k - 1 : ℕ) : ℝ) := by
    rw [Set.mem_Ici]
    exact_mod_cast (by omega : k - 1 ≤ 2 * k - 1)
  have hmem_r : s ∈ Set.Ici ((k - 1 : ℕ) : ℝ) := by
    rw [Set.mem_Ici]
    exact (Set.mem_Ici.mp hmem_l).trans hs_gt.le
  have hstrict :
      Ring.choose ((2 * k - 1 : ℕ) : ℝ) k < Ring.choose s k :=
    Ring.strictMonoOn_choose_real (r := k) (by omega : 1 ≤ k) hmem_l hmem_r hs_gt
  rw [Ring.choose_natCast] at hstrict
  have hshad2_eq_real : (#(∂ (∂ ℱ)) : ℝ) = (((2 * k - 1).choose k : ℕ) : ℝ) := by
    change (#(∂^[2] ℱ) : ℝ) = _
    exact_mod_cast hshad2
  linarith

/-- **Two-Step Kruskal–Katona Avoidance Rigidity**: for `3 ≤ k` on a finite ground set `α` of
cardinality `2 * k`, suppose `ℱ` is a family of `(k + 2)`-element subsets of size
`(2 * k - 1).choose (k + 2)` and `𝒢` is a family of `k`-element subsets satisfying
`2 * #𝒢 = (2 * k).choose k` such that no set in `𝒢` is contained in any set in `ℱ`. Then there
exists an element `a : α` such that `ℱ` consists of all `(k + 2)`-sets avoiding `a` and `𝒢`
consists of all `k`-sets containing `a`. -/
theorem exists_avoiding_element_of_shadow_two_avoidance {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} (hk : 3 ≤ k) (hcard : Fintype.card α = 2 * k) {ℱ 𝒢 : Finset (Finset α)}
    (hℱ : ℱ ⊆ Finset.univ.powersetCard (k + 2)) (h𝒢 : 𝒢 ⊆ Finset.univ.powersetCard k)
    (hℱcard : #ℱ = (2 * k - 1).choose (k + 2)) (h𝒢card : 2 * #𝒢 = (2 * k).choose k)
    (hAvoid : ∀ A ∈ ℱ, ∀ C ∈ 𝒢, ¬(C ⊆ A)) :
    ∃ a : α,
      ℱ = (Finset.univ.powersetCard (k + 2)).filter (a ∉ ·) ∧
        𝒢 = (Finset.univ.powersetCard k).filter (a ∈ ·) := by
  have hℱsz : (ℱ : Set (Finset α)).Sized (k + 2) :=
    fun A hA ↦ (Finset.mem_powersetCard.mp (hℱ hA)).2
  have hshad2_sub : ∂^[2] ℱ ⊆ Finset.univ.powersetCard k \ 𝒢 :=
    shadow_two_subset_powersetCard_sdiff hℱ hAvoid
  have hcentral : (2 * k).choose k = 2 * (2 * k - 1).choose k :=
    central_choose_eq_two_mul_choose (by omega)
  have h𝒢card' : #𝒢 = (2 * k - 1).choose k := by omega
  have hsdiff_card : #(Finset.univ.powersetCard k \ 𝒢) = (2 * k - 1).choose k := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h𝒢, Finset.card_powersetCard,
      Finset.card_univ, hcard, hcentral, h𝒢card']
    omega
  have hshad2_le : #(∂^[2] ℱ) ≤ (2 * k - 1).choose k :=
    (Finset.card_le_card hshad2_sub).trans_eq hsdiff_card
  have ht_ge : ((k + 2 : ℕ) : ℝ) ≤ ((2 * k - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : k + 2 ≤ 2 * k - 1)
  have hshad2_ge_real :=
    Finset.choose_sub_le_card_shadow_iterate (r := k + 2) (k := 2) (by omega) ht_ge hℱsz
      (by rw [Ring.choose_natCast, hℱcard])
  rw [show k + 2 - 2 = k by omega, Ring.choose_natCast] at hshad2_ge_real
  have hshad2_ge : (2 * k - 1).choose k ≤ #(∂^[2] ℱ) := by
    exact_mod_cast hshad2_ge_real
  have hshad2_card : #(∂^[2] ℱ) = (2 * k - 1).choose k := le_antisymm hshad2_le hshad2_ge
  have hshad2_eq : ∂^[2] ℱ = Finset.univ.powersetCard k \ 𝒢 :=
    Finset.eq_of_subset_of_card_le hshad2_sub (by rw [hsdiff_card, hshad2_card])
  have hshad1_card : #(∂ ℱ) = (2 * k - 1).choose (k + 1) :=
    card_shadow_eq_choose_of_card_shadow_two_eq hk hℱsz hℱcard hshad2_card
  obtain ⟨M, hMcard, hℱeq⟩ :=
    Finset.exists_eq_powersetCard_of_card_shadow_eq (by omega : 1 ≤ k + 2)
      (by omega : k + 2 ≤ 2 * k - 1) hℱsz hℱcard
      (by simpa [show k + 2 - 1 = k + 1 by omega] using hshad1_card)
  have hMc_card : #Mᶜ = 1 := by
    rw [Finset.card_compl, hcard, hMcard]
    omega
  obtain ⟨a, hMc⟩ := Finset.card_eq_one.mp hMc_card
  have hℱ_filter : ℱ = (Finset.univ.powersetCard (k + 2)).filter (a ∉ ·) := by
    rw [hℱeq, powersetCard_eq_filter_notMem_of_compl_eq_singleton hMc (k + 2)]
  have hshad2_M : ∂^[2] ℱ = (Finset.univ.powersetCard k).filter (a ∉ ·) := by
    change ∂ (∂ ℱ) = _
    rw [hℱeq, Finset.shadow_powersetCard (by omega : 1 ≤ k + 2) (by omega : k + 2 ≤ #M),
      show k + 2 - 1 = k + 1 by omega,
      Finset.shadow_powersetCard (by omega : 1 ≤ k + 1) (by omega : k + 1 ≤ #M),
      Nat.add_sub_cancel, powersetCard_eq_filter_notMem_of_compl_eq_singleton hMc k]
  have hcompl_𝒢 : Finset.univ.powersetCard k \ 𝒢 = (Finset.univ.powersetCard k).filter (a ∉ ·) :=
    hshad2_eq.symm.trans hshad2_M
  refine ⟨a, hℱ_filter, ?_⟩
  ext C
  rw [Finset.mem_filter]
  constructor
  · intro hC𝒢
    have hCk : C ∈ Finset.univ.powersetCard k := h𝒢 hC𝒢
    refine ⟨hCk, ?_⟩
    by_contra haC
    have hCsd : C ∈ Finset.univ.powersetCard k \ 𝒢 := by
      rw [hcompl_𝒢, Finset.mem_filter]
      exact ⟨hCk, haC⟩
    exact (Finset.mem_sdiff.mp hCsd).2 hC𝒢
  · rintro ⟨hCk, haC⟩
    by_contra hC𝒢
    have hCsd : C ∈ (Finset.univ.powersetCard k).filter (a ∉ ·) :=
      hcompl_𝒢 ▸ Finset.mem_sdiff.mpr ⟨hCk, hC𝒢⟩
    exact (Finset.mem_filter.mp hCsd).2 haC

end ShadowAvoidanceRigidity

/-! ### Small parameter `k = 1` (`|α| = 2`): upper bound and lightning uniqueness -/

section CaseOne

private lemma eq_inter_one_union_inter_two_of_subset_threeLayer_one
    {α : Type*} [Fintype α] [DecidableEq α] (hcard : Fintype.card α = 2)
    {𝒜 : Finset (Finset α)} (hSub : 𝒜 ⊆ threeLayer α 1) :
    𝒜 = (𝒜 ∩ Finset.univ.powersetCard 1) ∪ (𝒜 ∩ Finset.univ.powersetCard 2) := by
  ext A
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_powersetCard, Finset.subset_univ,
    true_and]
  constructor
  · intro hA
    have hle : #A ≤ 2 := A.card_le_univ.trans_eq hcard
    rcases mem_threeLayer.mp (hSub hA) with h1 | h2 | h3
    · exact Or.inl ⟨hA, h1⟩
    · exact Or.inr ⟨hA, h2⟩
    · omega
  · rintro (⟨hA, _⟩ | ⟨hA, _⟩) <;> exact hA

private lemma card_eq_add_of_subset_threeLayer_one
    {α : Type*} [Fintype α] [DecidableEq α] (hcard : Fintype.card α = 2)
    {𝒜 : Finset (Finset α)} (hSub : 𝒜 ⊆ threeLayer α 1) :
    #𝒜 = #(𝒜 ∩ Finset.univ.powersetCard 1) + #(𝒜 ∩ Finset.univ.powersetCard 2) := by
  have hdisj : Disjoint (𝒜 ∩ Finset.univ.powersetCard 1) (𝒜 ∩ Finset.univ.powersetCard 2) := by
    rw [Finset.disjoint_left]
    intro A h1 h2
    have hc1 := (Finset.mem_powersetCard.mp (Finset.mem_inter.mp h1).2).2
    have hc2 := (Finset.mem_powersetCard.mp (Finset.mem_inter.mp h2).2).2
    omega
  conv_lhs => rw [eq_inter_one_union_inter_two_of_subset_threeLayer_one hcard hSub]
  exact Finset.card_union_of_disjoint hdisj

/-- On a `2`-element ground set (`k = 1`), every intersecting subfamily `𝒜 ⊆ threeLayer α 1` has
cardinality at most `maxThreeLayerCard 1` (`2`). -/
theorem card_le_maxThreeLayerCard_one {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α = 2) {𝒜 : Finset (Finset α)} (hSub : 𝒜 ⊆ threeLayer α 1)
    (hInt : (𝒜 : Set (Finset α)).Intersecting) :
    #𝒜 ≤ maxThreeLayerCard 1 := by
  have hmax : maxThreeLayerCard 1 = 2 := by
    rw [maxThreeLayerCard_def]
    decide
  have h1 : 2 * #(𝒜 ∩ Finset.univ.powersetCard 1) ≤ (2 * 1).choose 1 :=
    two_mul_card_inter_middleLayer_le (k := 1) (by omega) hInt
  have h2 : #(𝒜 ∩ Finset.univ.powersetCard 2) ≤ 1 := by
    calc
      #(𝒜 ∩ Finset.univ.powersetCard 2) ≤ #(Finset.univ.powersetCard 2 : Finset (Finset α)) :=
        Finset.card_le_card Finset.inter_subset_right
      _ = 1 := by rw [Finset.card_powersetCard, Finset.card_univ, hcard]; decide
  have hsum := card_eq_add_of_subset_threeLayer_one hcard hSub
  have hc1 : (2 * 1).choose 1 = 2 := by decide
  omega

/-- On a `2`-element ground set (`k = 1`), an intersecting temperate subfamily
`𝒜 ⊆ threeLayer α 1` attains `maxThreeLayerCard 1` (`2`) if and only if `𝒜 = lightning 1 a` for
some `a : α`. -/
theorem card_eq_maxThreeLayerCard_one_iff {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α = 2) {𝒜 : Finset (Finset α)} (hSub : 𝒜 ⊆ threeLayer α 1)
    (hInt : (𝒜 : Set (Finset α)).Intersecting) (hTemp : IsTemperate 𝒜) :
    #𝒜 = maxThreeLayerCard 1 ↔ ∃ a : α, 𝒜 = lightning 1 a := by
  refine ⟨fun h𝒜 ↦ ?_, ?_⟩
  · have hmax : maxThreeLayerCard 1 = 2 := by
      rw [maxThreeLayerCard_def]
      decide
    let 𝒢₁ := 𝒜 ∩ Finset.univ.powersetCard 1
    let 𝒢₂ := 𝒜 ∩ Finset.univ.powersetCard 2
    have hdecomp : 𝒜 = 𝒢₁ ∪ 𝒢₂ :=
      eq_inter_one_union_inter_two_of_subset_threeLayer_one hcard hSub
    have hdisj : Disjoint 𝒢₁ 𝒢₂ := by
      rw [Finset.disjoint_left]
      intro A h1 h2
      have hc1 := (Finset.mem_powersetCard.mp (Finset.mem_inter.mp h1).2).2
      have hc2 := (Finset.mem_powersetCard.mp (Finset.mem_inter.mp h2).2).2
      omega
    have hsum : #𝒢₁ + #𝒢₂ = 2 := by
      have hc := card_eq_add_of_subset_threeLayer_one hcard hSub
      change #𝒜 = #𝒢₁ + #𝒢₂ at hc
      omega
    have h𝒢₁_pos : 1 ≤ #𝒢₁ := by
      by_contra! h0
      have h𝒢₁_zero : #𝒢₁ = 0 := by omega
      have h𝒢₂_le_univ : #𝒢₂ ≤ #(Finset.univ.powersetCard 2 : Finset (Finset α)) :=
        Finset.card_le_card Finset.inter_subset_right
      rw [Finset.card_powersetCard, Finset.card_univ, hcard] at h𝒢₂_le_univ
      have hc22 : Nat.choose 2 2 = 1 := by decide
      omega
    have h𝒢₁_le : #𝒢₁ ≤ 1 := by
      have hmid := two_mul_card_inter_middleLayer_le (k := 1) (by omega) hInt
      have hc21 : (2 * 1).choose 1 = 2 := by decide
      change 2 * #𝒢₁ ≤ (2 * 1).choose 1 at hmid
      omega
    have hlub := sum_one_div_choose_le_two hTemp hInt.bot_notMem
    rw [hcard] at hlub
    have hlub_split :
        ∑ A ∈ 𝒜, (1 : ℚ) / ((Nat.choose 2 #A : ℕ) : ℚ) =
          (#𝒢₁ : ℚ) * ((1 : ℚ) / 2) + (#𝒢₂ : ℚ) := by
      conv_lhs => rw [hdecomp]
      rw [Finset.sum_union hdisj]
      have hs1 :
          ∑ A ∈ 𝒢₁, (1 : ℚ) / ((Nat.choose 2 #A : ℕ) : ℚ) = (#𝒢₁ : ℚ) * ((1 : ℚ) / 2) := by
        have ht1 : ∀ A ∈ 𝒢₁, (1 : ℚ) / ((Nat.choose 2 #A : ℕ) : ℚ) = (1 : ℚ) / 2 := by
          intro A hA
          rw [(Finset.mem_powersetCard.mp (Finset.mem_inter.mp hA).2).2]
          norm_num
        rw [Finset.sum_congr rfl ht1, Finset.sum_const, nsmul_eq_mul]
      have hs2 : ∑ A ∈ 𝒢₂, (1 : ℚ) / ((Nat.choose 2 #A : ℕ) : ℚ) = (#𝒢₂ : ℚ) := by
        have ht2 : ∀ A ∈ 𝒢₂, (1 : ℚ) / ((Nat.choose 2 #A : ℕ) : ℚ) = 1 := by
          intro A hA
          rw [(Finset.mem_powersetCard.mp (Finset.mem_inter.mp hA).2).2]
          norm_num
        rw [Finset.sum_congr rfl ht2, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hs1, hs2]
    have h𝒢₂_le : #𝒢₂ ≤ 1 := by
      have h𝒢₁_q : (1 : ℚ) ≤ (#𝒢₁ : ℚ) := by exact_mod_cast h𝒢₁_pos
      have hq : (2 : ℚ) * (#𝒢₂ : ℚ) ≤ 3 := by linarith
      have hnat : 2 * #𝒢₂ ≤ 3 := by exact_mod_cast hq
      omega
    have h𝒢₂_ge : 1 ≤ #𝒢₂ := by omega
    have h𝒢₂_card : #𝒢₂ = 1 := le_antisymm h𝒢₂_le h𝒢₂_ge
    have h𝒢₁_card : #𝒢₁ = 1 := by omega
    obtain ⟨B, h𝒢₁_eq⟩ := Finset.card_eq_one.mp h𝒢₁_card
    have hB_mem : B ∈ 𝒢₁ := h𝒢₁_eq ▸ Finset.mem_singleton_self B
    have hB_card : #B = 1 := (Finset.mem_powersetCard.mp (Finset.mem_inter.mp hB_mem).2).2
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hB_card
    have h𝒢₂_eq : 𝒢₂ = Finset.univ.powersetCard 2 := by
      refine Finset.eq_of_subset_of_card_le Finset.inter_subset_right ?_
      rw [Finset.card_powersetCard, Finset.card_univ, hcard, h𝒢₂_card]
      decide
    refine ⟨a, ?_⟩
    rw [hdecomp, h𝒢₁_eq, h𝒢₂_eq]
    ext C
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, mem_lightning]
    constructor
    · rintro (rfl | hC2)
      · exact Or.inl ⟨Finset.card_singleton a, Finset.mem_singleton_self a⟩
      · exact Or.inr (Or.inl hC2)
    · rintro (⟨hC1, haC⟩ | hC2 | ⟨hC3, _⟩)
      · left
        symm
        exact Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr haC)
          (by rw [hC1, Finset.card_singleton])
      · exact Or.inr hC2
      · have hle : #C ≤ 2 := C.card_le_univ.trans_eq hcard
        omega
  · rintro ⟨a, rfl⟩
    exact card_lightning (by omega : Fintype.card α = 2 * 1) a

end CaseOne

/-! ### Small parameter `k = 2` (`|α| = 4`): triangle-plus-`3`-layer families and classification -/

section CaseTwo

/-- The triangle-plus-`3`-layer family associated with a subset `T : Finset α`, consisting of all
`2`-element subsets of `T` together with all `3`-element subsets of `α`. When `Fintype.card α = 4`
and `#T = 3`, this forms an intersecting temperate subfamily of `threeLayer α 2` of maximum
cardinality `7` distinct from every lightning. -/
def triangleThreeLayer {α : Type*} [Fintype α] [DecidableEq α] (T : Finset α) :
    Finset (Finset α) :=
  T.powersetCard 2 ∪ Finset.univ.powersetCard 3

/-- Unfolding characterization of `triangleThreeLayer`. -/
theorem triangleThreeLayer_def {α : Type*} [Fintype α] [DecidableEq α] (T : Finset α) :
    triangleThreeLayer T = T.powersetCard 2 ∪ Finset.univ.powersetCard 3 := by
  rfl

@[simp, grind =]
theorem mem_triangleThreeLayer {α : Type*} [Fintype α] [DecidableEq α] {T A : Finset α} :
    A ∈ triangleThreeLayer T ↔ (A ⊆ T ∧ #A = 2) ∨ #A = 3 := by
  simp [triangleThreeLayer]

/-- Every family `triangleThreeLayer T` is contained in `threeLayer α 2`. -/
theorem triangleThreeLayer_subset_threeLayer {α : Type*} [Fintype α] [DecidableEq α]
    (T : Finset α) :
    triangleThreeLayer T ⊆ threeLayer α 2 := by
  intro A hA
  rw [mem_triangleThreeLayer] at hA
  rw [mem_threeLayer]
  rcases hA with ⟨_, hA2⟩ | hA3
  · exact Or.inl hA2
  · exact Or.inr (Or.inl hA3)

/-- On a `4`-element ground set, `triangleThreeLayer T` is intersecting for every `3`-element
subset `T`. -/
theorem intersecting_triangleThreeLayer {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α = 4) {T : Finset α} (hT : #T = 3) :
    (triangleThreeLayer T : Set (Finset α)).Intersecting := by
  intro A hA B hB hdisj
  rw [Finset.mem_coe, mem_triangleThreeLayer] at hA hB
  have hunion : #(A ∪ B) = #A + #B := Finset.card_union_of_disjoint hdisj
  have hle : #(A ∪ B) ≤ Fintype.card α := (A ∪ B).card_le_univ
  rcases hA with ⟨hAT, hA2⟩ | hA3 <;> rcases hB with ⟨hBT, hB2⟩ | hB3
  · have hleT : #(A ∪ B) ≤ #T := Finset.card_le_card (Finset.union_subset hAT hBT)
    omega
  all_goals omega

/-- Every family `triangleThreeLayer T` is temperate. -/
theorem isTemperate_triangleThreeLayer {α : Type*} [Fintype α] [DecidableEq α] (T : Finset α) :
    IsTemperate (triangleThreeLayer T) := by
  rw [isTemperate_def]
  intro A hA
  rw [mem_triangleThreeLayer] at hA
  rcases hA with ⟨_, hA2⟩ | hA3
  · have hempty : (triangleThreeLayer T).filter (· ⊂ A) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro B hB hBA
      rw [mem_triangleThreeLayer] at hB
      have hlt : #B < #A := Finset.card_lt_card hBA
      rcases hB with ⟨_, hB2⟩ | hB3 <;> omega
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _
  · have hsub : (triangleThreeLayer T).filter (· ⊂ A) ⊆ A.powersetCard 2 := by
      intro B hB
      obtain ⟨hBt, hBA⟩ := Finset.mem_filter.mp hB
      rw [mem_triangleThreeLayer] at hBt
      have hlt : #B < #A := Finset.card_lt_card hBA
      refine Finset.mem_powersetCard.mpr ⟨hBA.subset, ?_⟩
      rcases hBt with ⟨_, hB2⟩ | hB3 <;> omega
    calc
      #((triangleThreeLayer T).filter (· ⊂ A)) ≤ #(A.powersetCard 2) := Finset.card_le_card hsub
      _ = (#A).choose 2 := Finset.card_powersetCard 2 A
      _ = #A := by rw [hA3]; decide

/-- On a `4`-element ground set, `triangleThreeLayer T` has cardinality `maxThreeLayerCard 2` (`7`)
for every `3`-element subset `T`. -/
theorem card_triangleThreeLayer {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α = 4) {T : Finset α} (hT : #T = 3) :
    #(triangleThreeLayer T) = maxThreeLayerCard 2 := by
  rw [triangleThreeLayer_def, maxThreeLayerCard_def]
  have hdisj : Disjoint (T.powersetCard 2) (Finset.univ.powersetCard 3) := by
    rw [Finset.disjoint_left]
    intro A hA2 hA3
    have hc2 := (Finset.mem_powersetCard.mp hA2).2
    have hc3 := (Finset.mem_powersetCard.mp hA3).2
    omega
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_powersetCard, Finset.card_powersetCard,
    Finset.card_univ, hT, hcard]
  decide

/-- For any `3`-element subset `T : Finset α`, `triangleThreeLayer T` is distinct from every
lightning family `lightning 2 a`. -/
theorem triangleThreeLayer_ne_lightning {α : Type*} [Fintype α] [DecidableEq α]
    {T : Finset α} (hT : #T = 3) :
    ∀ a : α, triangleThreeLayer T ≠ lightning 2 a := by
  intro a heq
  by_cases ha : a ∈ T
  · have hc1 : #(T.erase a) = 2 := by rw [Finset.card_erase_of_mem ha, hT]
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < #(T.erase a))
    have hc2 : #((T.erase a).erase b) = 1 := by rw [Finset.card_erase_of_mem hb, hc1]
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < #((T.erase a).erase b))
    obtain ⟨hba, hbT⟩ := Finset.mem_erase.mp hb
    obtain ⟨hcb, hc_er⟩ := Finset.mem_erase.mp hc
    obtain ⟨hca, hcT⟩ := Finset.mem_erase.mp hc_er
    have hbc_card : #({b, c} : Finset α) = 2 := Finset.card_pair hcb.symm
    have hbc_sub : ({b, c} : Finset α) ⊆ T := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxc
      · exact hbT
      · exact (Finset.mem_singleton.mp hxc) ▸ hcT
    have hmem : ({b, c} : Finset α) ∈ triangleThreeLayer T :=
      mem_triangleThreeLayer.mpr (Or.inl ⟨hbc_sub, hbc_card⟩)
    rw [heq, mem_lightning] at hmem
    rcases hmem with ⟨_, ha_bc⟩ | h3 | ⟨h4, _⟩
    · rcases Finset.mem_insert.mp ha_bc with hab | hac
      · exact hba hab.symm
      · exact hca (Finset.mem_singleton.mp hac).symm
    · omega
    · omega
  · obtain ⟨b, hbT⟩ := Finset.card_pos.mp (by omega : 0 < #T)
    have hab_ne : a ≠ b := fun h ↦ ha (h ▸ hbT)
    have hab_card : #({a, b} : Finset α) = 2 := Finset.card_pair hab_ne
    have hmem : ({a, b} : Finset α) ∈ lightning 2 a :=
      mem_lightning.mpr (Or.inl ⟨hab_card, Finset.mem_insert_self a {b}⟩)
    rw [← heq, mem_triangleThreeLayer] at hmem
    rcases hmem with ⟨hsub, _⟩ | h3
    · exact ha (hsub (Finset.mem_insert_self a {b}))
    · omega

private lemma card_le_five_of_univ_mem_of_card_eq_four
    {α : Type*} [Fintype α] [DecidableEq α] (hcard : Fintype.card α = 4)
    {𝒜 : Finset (Finset α)} (hTemp : IsTemperate 𝒜) (huniv : Finset.univ ∈ 𝒜) :
    #𝒜 ≤ 5 := by
  have hsub : 𝒜 ⊆ insert Finset.univ (𝒜.filter (· ⊂ Finset.univ)) := by
    intro A hA
    rcases eq_or_ssubset_of_subset (Finset.subset_univ A) with rfl | hss
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hA, hss⟩)
  have hle_ins : #𝒜 ≤ 1 + #(𝒜.filter (· ⊂ Finset.univ)) := by
    calc
      #𝒜 ≤ #(insert Finset.univ (𝒜.filter (· ⊂ Finset.univ))) := Finset.card_le_card hsub
      _ ≤ #(𝒜.filter (· ⊂ Finset.univ)) + 1 := Finset.card_insert_le _ _
      _ = 1 + #(𝒜.filter (· ⊂ Finset.univ)) := add_comm _ _
  have htemp_univ : #(𝒜.filter (· ⊂ Finset.univ)) ≤ 4 := by
    have ht := hTemp.card_filter_ssubset_le huniv
    rwa [Finset.card_univ, hcard] at ht
  omega

private lemma eq_inter_two_union_inter_three_of_univ_notMem
    {α : Type*} [Fintype α] [DecidableEq α] (hcard : Fintype.card α = 4)
    {𝒜 : Finset (Finset α)} (hSub : 𝒜 ⊆ threeLayer α 2) (huniv : Finset.univ ∉ 𝒜) :
    𝒜 = (𝒜 ∩ Finset.univ.powersetCard 2) ∪ (𝒜 ∩ Finset.univ.powersetCard 3) := by
  ext A
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_powersetCard, Finset.subset_univ,
    true_and]
  constructor
  · intro hA
    rcases mem_threeLayer.mp (hSub hA) with h2 | h3 | h4
    · exact Or.inl ⟨hA, h2⟩
    · exact Or.inr ⟨hA, h3⟩
    · exfalso
      have hAeq : A = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ A)
          (by rw [Finset.card_univ, hcard, h4])
      exact huniv (hAeq ▸ hA)
  · rintro (⟨hA, _⟩ | ⟨hA, _⟩) <;> exact hA

private lemma card_eq_add_of_univ_notMem
    {α : Type*} [Fintype α] [DecidableEq α] (hcard : Fintype.card α = 4)
    {𝒜 : Finset (Finset α)} (hSub : 𝒜 ⊆ threeLayer α 2) (huniv : Finset.univ ∉ 𝒜) :
    #𝒜 = #(𝒜 ∩ Finset.univ.powersetCard 2) + #(𝒜 ∩ Finset.univ.powersetCard 3) := by
  have hdisj : Disjoint (𝒜 ∩ Finset.univ.powersetCard 2) (𝒜 ∩ Finset.univ.powersetCard 3) := by
    rw [Finset.disjoint_left]
    intro A h2 h3
    have hc2 := (Finset.mem_powersetCard.mp (Finset.mem_inter.mp h2).2).2
    have hc3 := (Finset.mem_powersetCard.mp (Finset.mem_inter.mp h3).2).2
    omega
  conv_lhs => rw [eq_inter_two_union_inter_three_of_univ_notMem hcard hSub huniv]
  exact Finset.card_union_of_disjoint hdisj

/-- On a `4`-element ground set (`k = 2`), every intersecting temperate subfamily
`𝒜 ⊆ threeLayer α 2` has cardinality at most `maxThreeLayerCard 2` (`7`). -/
theorem card_le_maxThreeLayerCard_two {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α = 4) {𝒜 : Finset (Finset α)} (hSub : 𝒜 ⊆ threeLayer α 2)
    (hInt : (𝒜 : Set (Finset α)).Intersecting) (hTemp : IsTemperate 𝒜) :
    #𝒜 ≤ maxThreeLayerCard 2 := by
  have hmax : maxThreeLayerCard 2 = 7 := by
    rw [maxThreeLayerCard_def]
    decide
  by_cases huniv : Finset.univ ∈ 𝒜
  · have hle5 := card_le_five_of_univ_mem_of_card_eq_four hcard hTemp huniv
    omega
  · have hsum := card_eq_add_of_univ_notMem hcard hSub huniv
    have h2 : 2 * #(𝒜 ∩ Finset.univ.powersetCard 2) ≤ (2 * 2).choose 2 :=
      two_mul_card_inter_middleLayer_le (k := 2) (by omega) hInt
    have hc42 : (2 * 2).choose 2 = 6 := by decide
    have h3 : #(𝒜 ∩ Finset.univ.powersetCard 3) ≤ 4 := by
      calc
        #(𝒜 ∩ Finset.univ.powersetCard 3) ≤ #(Finset.univ.powersetCard 3 : Finset (Finset α)) :=
          Finset.card_le_card Finset.inter_subset_right
        _ = 4 := by rw [Finset.card_powersetCard, Finset.card_univ, hcard]; decide
    omega

/-- Explicit non-lightning maximizer witness on `Fin 4` (`k = 2`): the family
`triangleThreeLayer {0, 1, 2}` is an intersecting temperate subfamily of `threeLayer (Fin 4) 2`
attaining the maximum cardinality `maxThreeLayerCard 2 = 7`, yet is distinct from `lightning 2 a`
for every `a : Fin 4`. -/
theorem exists_nonLightning_maximizer_fin_four :
    ∃ 𝒜 : Finset (Finset (Fin 4)),
      𝒜 ⊆ threeLayer (Fin 4) 2 ∧
        (𝒜 : Set (Finset (Fin 4))).Intersecting ∧
        IsTemperate 𝒜 ∧
        #𝒜 = maxThreeLayerCard 2 ∧
        (∀ ℬ ⊆ threeLayer (Fin 4) 2,
          (ℬ : Set (Finset (Fin 4))).Intersecting → IsTemperate ℬ → #ℬ ≤ #𝒜) ∧
        ∀ a : Fin 4, 𝒜 ≠ lightning 2 a := by
  let T : Finset (Fin 4) := {0, 1, 2}
  have hcard : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
  have hT : #T = 3 := by decide
  refine ⟨triangleThreeLayer T, triangleThreeLayer_subset_threeLayer T,
    intersecting_triangleThreeLayer hcard hT, isTemperate_triangleThreeLayer T,
    card_triangleThreeLayer hcard hT, ?_, triangleThreeLayer_ne_lightning hT⟩
  intro ℬ hℬSub hℬInt hℬTemp
  exact (card_le_maxThreeLayerCard_two hcard hℬSub hℬInt hℬTemp).trans_eq
    (card_triangleThreeLayer hcard hT).symm

private lemma lightning_two_eq_union_of_card_eq_four
    {α : Type*} [Fintype α] [DecidableEq α] (hcard : Fintype.card α = 4) (a : α) :
    lightning 2 a =
      (Finset.univ.powersetCard 2).filter (a ∈ ·) ∪ Finset.univ.powersetCard 3 := by
  ext A
  rw [mem_lightning, Finset.mem_union, Finset.mem_filter, Finset.mem_powersetCard,
    Finset.mem_powersetCard]
  simp only [Finset.subset_univ, true_and]
  constructor
  · rintro (h2 | h3 | ⟨h4, haA⟩)
    · exact Or.inl h2
    · exact Or.inr h3
    · exfalso
      have hAeq : A = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ A)
          (by rw [Finset.card_univ, hcard, h4])
      exact haA (hAeq ▸ Finset.mem_univ a)
  · rintro (h2 | h3)
    · exact Or.inl h2
    · exact Or.inr (Or.inl h3)

private lemma eq_star_or_triangle_of_intersecting_card_three
    {α : Type*} [Fintype α] [DecidableEq α] (hcard : Fintype.card α = 4)
    {𝒢 : Finset (Finset α)} (h𝒢 : 𝒢 ⊆ Finset.univ.powersetCard 2) (h𝒢card : #𝒢 = 3)
    (h𝒢Int : (𝒢 : Set (Finset α)).Intersecting) :
    (∃ a : α, 𝒢 = (Finset.univ.powersetCard 2).filter (a ∈ ·)) ∨
      (∃ T : Finset α, #T = 3 ∧ 𝒢 = T.powersetCard 2) := by
  by_cases hstar : ∃ a : α, ∀ A ∈ 𝒢, a ∈ A
  · obtain ⟨a, ha⟩ := hstar
    left
    have hsub : 𝒢 ⊆ (Finset.univ.powersetCard 2).filter (a ∈ ·) :=
      fun A hA ↦ Finset.mem_filter.mpr ⟨h𝒢 hA, ha A hA⟩
    have hdisj :
        Disjoint ((Finset.univ.powersetCard 2).filter (a ∈ ·)) (Finset.univ.powersetCard 3) := by
      rw [Finset.disjoint_left]
      intro A h2 h3
      have hc2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h2).1).2
      have hc3 := (Finset.mem_powersetCard.mp h3).2
      omega
    have hlight_card : #(lightning 2 a) = 7 := by
      rw [card_lightning (by omega : Fintype.card α = 2 * 2) a, maxThreeLayerCard_def]
      decide
    rw [lightning_two_eq_union_of_card_eq_four hcard a, Finset.card_union_of_disjoint hdisj,
      Finset.card_powersetCard, Finset.card_univ, hcard] at hlight_card
    have hc43 : Nat.choose 4 3 = 4 := by decide
    have hstar_card : #((Finset.univ.powersetCard 2).filter (a ∈ ·)) = 3 := by omega
    exact ⟨a, Finset.eq_of_subset_of_card_le hsub (by rw [hstar_card, h𝒢card])⟩
  · right
    obtain ⟨A₁, A₂, A₃, h12, h13, h23, h𝒢eq⟩ := Finset.card_eq_three.mp h𝒢card
    have hA₁mem : A₁ ∈ 𝒢 := h𝒢eq ▸ by simp
    have hA₂mem : A₂ ∈ 𝒢 := h𝒢eq ▸ by simp
    have hA₃mem : A₃ ∈ 𝒢 := h𝒢eq ▸ by simp
    have hc1 : #A₁ = 2 := (Finset.mem_powersetCard.mp (h𝒢 hA₁mem)).2
    have hc2 : #A₂ = 2 := (Finset.mem_powersetCard.mp (h𝒢 hA₂mem)).2
    have hc3 : #A₃ = 2 := (Finset.mem_powersetCard.mp (h𝒢 hA₃mem)).2
    have hinter12_pos : 1 ≤ #(A₁ ∩ A₂) :=
      Finset.card_pos.mpr ((intersecting_coe_iff.mp h𝒢Int) A₁ hA₁mem A₂ hA₂mem)
    have hinter12_lt : #(A₁ ∩ A₂) < 2 := by
      by_contra! hge2
      have hsub12 : A₁ ∩ A₂ ⊆ A₁ := Finset.inter_subset_left
      have heq1 : A₁ ∩ A₂ = A₁ := Finset.eq_of_subset_of_card_le hsub12 (by omega)
      have hA₁subA₂ : A₁ ⊆ A₂ := heq1 ▸ Finset.inter_subset_right
      exact h12 (Finset.eq_of_subset_of_card_le hA₁subA₂ (by omega))
    have hinter12_card : #(A₁ ∩ A₂) = 1 := by omega
    obtain ⟨x, hinter12_eq⟩ := Finset.card_eq_one.mp hinter12_card
    have hx_mem : x ∈ A₁ ∩ A₂ := hinter12_eq ▸ Finset.mem_singleton_self x
    obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx_mem
    have hx3 : x ∉ A₃ := by
      intro hxA₃
      refine hstar ⟨x, fun A hA ↦ ?_⟩
      rw [h𝒢eq] at hA
      rcases Finset.mem_insert.mp hA with rfl | hA'
      · exact hx1
      · rcases Finset.mem_insert.mp hA' with rfl | hA''
        · exact hx2
        · exact (Finset.mem_singleton.mp hA'') ▸ hxA₃
    let T : Finset α := A₁ ∪ A₂
    have hT_card : #T = 3 := by
      have hu := Finset.card_union_add_card_inter A₁ A₂
      change #T + #(A₁ ∩ A₂) = #A₁ + #A₂ at hu
      omega
    obtain ⟨y, hy⟩ := (intersecting_coe_iff.mp h𝒢Int) A₁ hA₁mem A₃ hA₃mem
    obtain ⟨hy1, hy3⟩ := Finset.mem_inter.mp hy
    obtain ⟨z, hz⟩ := (intersecting_coe_iff.mp h𝒢Int) A₂ hA₂mem A₃ hA₃mem
    obtain ⟨hz2, hz3⟩ := Finset.mem_inter.mp hz
    have hyx : y ≠ x := fun h ↦ hx3 (h ▸ hy3)
    have hyz : y ≠ z := by
      intro heq_yz
      have hy_in : y ∈ A₁ ∩ A₂ := Finset.mem_inter.mpr ⟨hy1, heq_yz ▸ hz2⟩
      rw [hinter12_eq, Finset.mem_singleton] at hy_in
      exact hyx hy_in
    have hA₃_eq : ({y, z} : Finset α) = A₃ := by
      refine Finset.eq_of_subset_of_card_le ?_ (by rw [hc3, Finset.card_pair hyz])
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hwz
      · exact hy3
      · exact (Finset.mem_singleton.mp hwz) ▸ hz3
    have hA₃_sub : A₃ ⊆ T := by
      rw [← hA₃_eq]
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hwz
      · exact Finset.mem_union_left A₂ hy1
      · exact Finset.mem_union_right A₁ ((Finset.mem_singleton.mp hwz) ▸ hz2)
    have h𝒢_sub_T : 𝒢 ⊆ T.powersetCard 2 := by
      intro A hA
      rw [h𝒢eq] at hA
      rcases Finset.mem_insert.mp hA with rfl | hA'
      · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_union_left, hc1⟩
      · rcases Finset.mem_insert.mp hA' with rfl | hA''
        · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_union_right, hc2⟩
        · rw [Finset.mem_singleton.mp hA'']
          exact Finset.mem_powersetCard.mpr ⟨hA₃_sub, hc3⟩
    have hT2_card : #(T.powersetCard 2) = 3 := by
      rw [Finset.card_powersetCard, hT_card]
      decide
    exact ⟨T, hT_card, Finset.eq_of_subset_of_card_le h𝒢_sub_T (by rw [hT2_card, h𝒢card])⟩

/-- **Sharp Extremal Classification at `k = 2`**: on a `4`-element ground set, an intersecting
temperate subfamily `𝒜 ⊆ threeLayer α 2` attains the maximum cardinality `maxThreeLayerCard 2`
(`7`) if and only if either `𝒜 = lightning 2 a` for some `a : α` or `𝒜 = triangleThreeLayer T` for
some `3`-element subset `T : Finset α`. -/
theorem card_eq_maxThreeLayerCard_two_iff {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α = 4) {𝒜 : Finset (Finset α)} (hSub : 𝒜 ⊆ threeLayer α 2)
    (hInt : (𝒜 : Set (Finset α)).Intersecting) (hTemp : IsTemperate 𝒜) :
    #𝒜 = maxThreeLayerCard 2 ↔
      (∃ a : α, 𝒜 = lightning 2 a) ∨ (∃ T : Finset α, #T = 3 ∧ 𝒜 = triangleThreeLayer T) := by
  refine ⟨fun h𝒜 ↦ ?_, ?_⟩
  · have hmax : maxThreeLayerCard 2 = 7 := by
      rw [maxThreeLayerCard_def]
      decide
    have huniv : Finset.univ ∉ 𝒜 := by
      intro huniv_in
      have hle5 := card_le_five_of_univ_mem_of_card_eq_four hcard hTemp huniv_in
      omega
    let 𝒢 := 𝒜 ∩ Finset.univ.powersetCard 2
    let ℋ := 𝒜 ∩ Finset.univ.powersetCard 3
    have hdecomp : 𝒜 = 𝒢 ∪ ℋ := eq_inter_two_union_inter_three_of_univ_notMem hcard hSub huniv
    have hsum : #𝒢 + #ℋ = 7 := by
      have hc := card_eq_add_of_univ_notMem hcard hSub huniv
      change #𝒜 = #𝒢 + #ℋ at hc
      omega
    have h𝒢_le : #𝒢 ≤ 3 := by
      have hmid := two_mul_card_inter_middleLayer_le (k := 2) (by omega) hInt
      have hc42 : (2 * 2).choose 2 = 6 := by decide
      change 2 * #𝒢 ≤ (2 * 2).choose 2 at hmid
      omega
    have hℋ_le : #ℋ ≤ 4 := by
      calc
        #ℋ ≤ #(Finset.univ.powersetCard 3 : Finset (Finset α)) :=
          Finset.card_le_card Finset.inter_subset_right
        _ = 4 := by rw [Finset.card_powersetCard, Finset.card_univ, hcard]; decide
    have h𝒢_card : #𝒢 = 3 := by omega
    have hℋ_card : #ℋ = 4 := by omega
    have hℋ_eq : ℋ = Finset.univ.powersetCard 3 := by
      refine Finset.eq_of_subset_of_card_le Finset.inter_subset_right ?_
      rw [Finset.card_powersetCard, Finset.card_univ, hcard, hℋ_card]
      decide
    have h𝒢Int : (𝒢 : Set (Finset α)).Intersecting :=
      hInt.mono (Finset.coe_subset.mpr Finset.inter_subset_left)
    rcases eq_star_or_triangle_of_intersecting_card_three (𝒢 := 𝒢) hcard Finset.inter_subset_right
        h𝒢_card h𝒢Int with ⟨a, h𝒢_star⟩ | ⟨T, hT, h𝒢_tri⟩
    · left
      refine ⟨a, ?_⟩
      rw [hdecomp, h𝒢_star, hℋ_eq, ← lightning_two_eq_union_of_card_eq_four hcard a]
    · right
      refine ⟨T, hT, ?_⟩
      rw [hdecomp, h𝒢_tri, hℋ_eq, ← triangleThreeLayer_def]
  · rintro (⟨a, rfl⟩ | ⟨T, hT, rfl⟩)
    · exact card_lightning (by omega : Fintype.card α = 2 * 2) a
    · exact card_triangleThreeLayer hcard hT

end CaseTwo

end Papers.arxiv_2609_24747

end
