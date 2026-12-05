module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chenxiao Tian, "Frankl's Union-Closed Sets Conjecture: Height Four and Structural Reductions
at Height Five", arXiv:2608.25147, https://arxiv.org/abs/2608.25147. Original paper copyright
(c) 2026 Chenxiao Tian, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2608_25147.JoinCover
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Sections 7.2–7.3: Residual Support Multihypergraph and Two-Support Rigidity

This module formalizes Sections 7.2 and 7.3 of Chenxiao Tian's preprint (`arXiv:2608.25147`)
under the standard Lean axioms:
- the residual support counts `q_I = m_I - 1`, total residual count `Q = |ℱ| - 31 = 2d + 1`,
  residual degree `d = t - 16`, residual members `ℱ \ {S_I}`, and residual frequencies `e(u)`
  (Section 7.2);
- `5`-regularity of the residual multihypergraph (`∑_{I ∋ i} q_I = d`), `q_{i} = 0`, the Boolean
  top frequency `b_s = 32 - 2^(5 - s)`, the capacity bound `e(u) ≤ d - (16 - 2^(5 - s))`,
  identification of the `R` full-support residual members `C_u` (`u ∈ R₀`), the nonnegativity
  and formula for the excess `E = d - 3R - 2 ≥ 0`, and the two-support lower bound
  `P ≥ d + 2R + 3`;
- height-two rigidity of every two-support fiber `ℱ_J` (`|J| = 2`): pairwise disjointness of
  complements `S_J \ A`, unique omission of elements in `S_J ∩ R₀`, the bounds `q_J ≤ N_J` and
  `q_J ≤ R - 1` (for `u ∉ S_J`), and the incidence lower bound `q_J (q_J - 1) ≤ ∑ |A ∩ R₀|`;
- Lemma 7.6 (`Two-support rigidity`): every nonprivate coordinate `u ∈ R₀` satisfies
  `|σ(u)| = 2`, and `R ≥ 7`.

## Main declarations

- `nonemptySubsetsFive`, `fiberResCard`, `resTotal`, `resDeg`, `resMembers`, `resFreq`,
  `resExcess`, `twoSupportResCount`: residual multihypergraph parameters and member sets.
- `IsMinimalCounterexample.card_resMembers_eq_resTotal`,
  `IsMinimalCounterexample.resTotal_add_eq_card`,
  `IsMinimalCounterexample.sixteen_le_half_card`,
  `IsMinimalCounterexample.resTotal_eq_two_mul_resDeg_add_one`: `Q = |ℱ| - 31 = 2d + 1`.
- `IsMinimalCounterexample.fiberResCard_singleton_eq_zero`,
  `IsMinimalCounterexample.two_le_card_privSupport_of_mem_resMembers`,
  `IsMinimalCounterexample.sum_fiberResCard_filter_mem_eq_resDeg`,
  `IsMinimalCounterexample.card_resMembers_filter_mem_eq_resDeg`: `5`-regularity and `q_{i} = 0`.
- `card_nonemptySubsetsFive_filter_mem_coverSpan`,
  `IsMinimalCounterexample.memberFreq_eq_boolean_add_resFreq`,
  `IsMinimalCounterexample.resFreq_add_le_resDeg`: Boolean top counts `b_s` and capacity upper
  bound `e(u) + (16 - 2^(5 - s)) ≤ d`.
- `IsMinimalCounterexample.maxAvoiding_mem_resMembers`,
  `IsMinimalCounterexample.privSupport_maxAvoiding_eq_univ`,
  `IsMinimalCounterexample.injOn_maxAvoiding_nonprivateSet`,
  `IsMinimalCounterexample.three_mul_card_nonprivateSet_add_two_le_resDeg`,
  `IsMinimalCounterexample.sum_card_privSupport_sub_two_eq_resExcess`,
  `IsMinimalCounterexample.twoSupportResCount_eq_card_filter`,
  `IsMinimalCounterexample.resDeg_add_two_mul_card_le_twoSupportResCount`:
  distinguished coatoms `C_u`, excess `E = d - 3R - 2 ≥ 0`, and `P ≥ d + 2R + 3`.
- `isUnionClosed_boolFiber`,
  `IsMinimalCounterexample.pairwiseDisjoint_coverSpan_sdiff_of_card_eq_two`,
  `IsMinimalCounterexample.card_filter_notMem_boolFiber_erase_le_one`,
  `IsMinimalCounterexample.fiberResCard_le_card_inter_nonprivateSet`,
  `IsMinimalCounterexample.fiberResCard_le_card_nonprivateSet_sub_one`,
  `IsMinimalCounterexample.fiberResCard_mul_sub_one_le_sum_inter_nonprivateSet`: two-support
  fiber rigidity bounds `q_J ≤ N_J` and `q_J (q_J - 1) ≤ ∑ |A ∩ R₀|`.
- `IsMinimalCounterexample.card_basisSupport_eq_two`,
  `IsMinimalCounterexample.seven_le_card_nonprivateSet`: Lemma 7.6 (`|σ(u)| = 2`, `R ≥ 7`).

## Source correspondence

- Section 7.2, Equations:
  `nonemptySubsetsFive`, `fiberResCard`, `resTotal`, `resDeg`, `resMembers`, `resFreq`,
  `resExcess`, `twoSupportResCount`, `IsMinimalCounterexample.resTotal_add_eq_card`,
  `IsMinimalCounterexample.resTotal_eq_two_mul_resDeg_add_one`,
  `IsMinimalCounterexample.sum_fiberResCard_filter_mem_eq_resDeg`,
  `card_nonemptySubsetsFive_filter_mem_coverSpan`,
  `IsMinimalCounterexample.resFreq_add_le_resDeg`,
  `IsMinimalCounterexample.sum_card_privSupport_sub_two_eq_resExcess`,
  `IsMinimalCounterexample.resDeg_add_two_mul_card_le_twoSupportResCount`.
- Section 7.3, Equations:
  `isUnionClosed_boolFiber`,
  `IsMinimalCounterexample.pairwiseDisjoint_coverSpan_sdiff_of_card_eq_two`,
  `IsMinimalCounterexample.card_filter_notMem_boolFiber_erase_le_one`,
  `IsMinimalCounterexample.fiberResCard_le_card_inter_nonprivateSet`,
  `IsMinimalCounterexample.fiberResCard_le_card_nonprivateSet_sub_one`,
  `IsMinimalCounterexample.fiberResCard_mul_sub_one_le_sum_inter_nonprivateSet`.
- Section 7.3, Lemma 7.6:
  `IsMinimalCounterexample.twoSupportResCount_le_resFreq_add`,
  `IsMinimalCounterexample.card_basisSupport_eq_two`,
  `IsMinimalCounterexample.seven_le_card_nonprivateSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_25147

open Finset

variable {α : Type*}

/-! ### 1. Residual support multihypergraph definitions -/

section ResidualDefs

/-- The `31` nonempty index subsets of `Fin 5`. -/
@[expose] def nonemptySubsetsFive : Finset (Finset (Fin 5)) :=
  (univ : Finset (Fin 5)).powerset.erase ∅

lemma nonemptySubsetsFive_def :
    nonemptySubsetsFive = (univ : Finset (Fin 5)).powerset.erase ∅ := by
  rfl

@[simp]
lemma mem_nonemptySubsetsFive_iff {I : Finset (Fin 5)} :
    I ∈ nonemptySubsetsFive ↔ I.Nonempty := by
  rw [nonemptySubsetsFive_def, mem_erase, mem_powerset, nonempty_iff_ne_empty]
  exact and_iff_left (subset_univ I)

lemma card_nonemptySubsetsFive : #nonemptySubsetsFive = 31 := by
  rw [nonemptySubsetsFive_def,
    card_erase_of_mem (mem_powerset.mpr (empty_subset _)),
    card_powerset, card_univ, Fintype.card_fin]
  decide

/-- The residual cardinality `q_I = |ℱ_I| - 1` of the Boolean fiber `ℱ_I`. -/
@[expose] def fiberResCard [DecidableEq α] (ℱ : Finset (Finset α)) (x : Fin 5 → α)
    (I : Finset (Fin 5)) : ℕ :=
  #(boolFiber ℱ x I) - 1

lemma fiberResCard_def [DecidableEq α] (ℱ : Finset (Finset α)) (x : Fin 5 → α)
    (I : Finset (Fin 5)) :
    fiberResCard ℱ x I = #(boolFiber ℱ x I) - 1 := by
  rfl

/-- The total residual count `Q = ∑_{I ≠ ∅} q_I`. -/
@[expose] def resTotal [DecidableEq α] (ℱ : Finset (Finset α)) (x : Fin 5 → α) : ℕ :=
  ∑ I ∈ nonemptySubsetsFive, fiberResCard ℱ x I

lemma resTotal_def [DecidableEq α] (ℱ : Finset (Finset α)) (x : Fin 5 → α) :
    resTotal ℱ x = ∑ I ∈ nonemptySubsetsFive, fiberResCard ℱ x I := by
  rfl

/-- The residual degree `d = ⌊|ℱ| / 2⌋ - 16` (`t - 16`). -/
@[expose] def resDeg (ℱ : Finset (Finset α)) : ℕ :=
  #ℱ / 2 - 16

lemma resDeg_def (ℱ : Finset (Finset α)) :
    resDeg ℱ = #ℱ / 2 - 16 := by
  rfl

/-- The collection `ℱ \ {S_I | I ≠ ∅}` of residual members outside the Boolean tops. -/
@[expose] def resMembers [DecidableEq α] (ℱ : Finset (Finset α)) (B : Fin 5 → Finset α) :
    Finset (Finset α) :=
  ℱ \ nonemptySubsetsFive.image (coverSpan B)

lemma resMembers_def [DecidableEq α] (ℱ : Finset (Finset α)) (B : Fin 5 → Finset α) :
    resMembers ℱ B = ℱ \ nonemptySubsetsFive.image (coverSpan B) := by
  rfl

@[simp]
lemma mem_resMembers_iff [DecidableEq α] {ℱ : Finset (Finset α)} {B : Fin 5 → Finset α}
    {A : Finset α} :
    A ∈ resMembers ℱ B ↔ A ∈ ℱ ∧ ∀ I : Finset (Fin 5), I.Nonempty → coverSpan B I ≠ A := by
  rw [resMembers_def, mem_sdiff, mem_image]
  simp only [mem_nonemptySubsetsFive_iff, not_exists, not_and]

/-- The residual frequency `e(u)` of occurrences of `u` among residual members. -/
@[expose] def resFreq [DecidableEq α] (ℱ : Finset (Finset α)) (B : Fin 5 → Finset α) (u : α) : ℕ :=
  #((resMembers ℱ B).filter (u ∈ ·))

lemma resFreq_def [DecidableEq α] (ℱ : Finset (Finset α)) (B : Fin 5 → Finset α) (u : α) :
    resFreq ℱ B u = #((resMembers ℱ B).filter (u ∈ ·)) := by
  rfl

/-- The support excess parameter `E = d - 3R - 2`. -/
@[expose] def resExcess [DecidableEq α] (ℱ : Finset (Finset α)) (x : Fin 5 → α) : ℕ :=
  resDeg ℱ - 3 * #(nonprivateSet ℱ (univ.image x)) - 2

lemma resExcess_def [DecidableEq α] (ℱ : Finset (Finset α)) (x : Fin 5 → α) :
    resExcess ℱ x = resDeg ℱ - 3 * #(nonprivateSet ℱ (univ.image x)) - 2 := by
  rfl

/-- The total number `P = ∑_{|I| = 2} q_I` of two-support residual members. -/
@[expose] def twoSupportResCount [DecidableEq α] (ℱ : Finset (Finset α)) (x : Fin 5 → α) : ℕ :=
  ∑ I ∈ (univ : Finset (Finset (Fin 5))).filter (fun I ↦ #I = 2), fiberResCard ℱ x I

lemma twoSupportResCount_def [DecidableEq α] (ℱ : Finset (Finset α)) (x : Fin 5 → α) :
    twoSupportResCount ℱ x =
      ∑ I ∈ (univ : Finset (Finset (Fin 5))).filter (fun I ↦ #I = 2), fiberResCard ℱ x I := by
  rfl

end ResidualDefs

/-! ### 2. Section 7.2: Residual multihypergraph identities and bounds -/

section ResidualIdentities

variable [DecidableEq α]

private lemma filter_resMembers_privSupport_eq {ℱ : Finset (Finset α)}
    {B : Fin 5 → Finset α} {x : Fin 5 → α} (hpriv : ∀ i j, x i ∈ B j ↔ j = i)
    {I : Finset (Fin 5)} (hI : I.Nonempty) :
    (resMembers ℱ B).filter (fun A ↦ privSupport x A = I) =
      (boolFiber ℱ x I).erase (coverSpan B I) := by
  ext A
  simp only [mem_filter, mem_resMembers_iff, mem_erase, mem_boolFiber_iff]
  constructor
  · rintro ⟨⟨hAF, hnot⟩, hAI⟩
    exact ⟨fun heq ↦ hnot I hI heq.symm, hAF, hAI⟩
  · rintro ⟨hne, hAF, hAI⟩
    refine ⟨⟨hAF, fun J _ heq ↦ hne ?_⟩, hAI⟩
    have hJI : J = I := by
      have hsup := congrArg (privSupport x) heq
      rwa [privSupport_coverSpan hpriv J, hAI] at hsup
    rw [← hJI, heq]

private lemma sum_fiberResCard_filter_eq {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ) {B : Fin 5 → Finset α} {x : Fin 5 → α}
    (hB : ∀ i, B i ∈ ℱ) (hpriv : ∀ i j, x i ∈ B j ↔ j = i)
    {𝒮 : Finset (Finset (Fin 5))} (h𝒮 : 𝒮 ⊆ nonemptySubsetsFive) :
    ∑ I ∈ 𝒮, fiberResCard ℱ x I =
      #((resMembers ℱ B).filter (fun A ↦ privSupport x A ∈ 𝒮)) := by
  have hpart : (resMembers ℱ B).filter (fun A ↦ privSupport x A ∈ 𝒮) =
      𝒮.biUnion (fun I ↦ (boolFiber ℱ x I).erase (coverSpan B I)) := by
    ext A
    simp only [mem_filter, mem_biUnion, mem_erase, mem_boolFiber_iff]
    constructor
    · rintro ⟨hA, hAS⟩
      have hAne : (privSupport x A).Nonempty := mem_nonemptySubsetsFive_iff.mp (h𝒮 hAS)
      have hA' : A ∈ (resMembers ℱ B).filter (fun Z ↦ privSupport x Z = privSupport x A) :=
        mem_filter.mpr ⟨hA, rfl⟩
      rw [filter_resMembers_privSupport_eq hpriv hAne, mem_erase, mem_boolFiber_iff] at hA'
      exact ⟨privSupport x A, hAS, hA'⟩
    · rintro ⟨I, hIS, hne, hAF, hAI⟩
      have hI : I.Nonempty := mem_nonemptySubsetsFive_iff.mp (h𝒮 hIS)
      have hA' : A ∈ (boolFiber ℱ x I).erase (coverSpan B I) :=
        mem_erase.mpr ⟨hne, mem_boolFiber_iff.mpr ⟨hAF, hAI⟩⟩
      rw [← filter_resMembers_privSupport_eq hpriv hI, mem_filter] at hA'
      exact ⟨hA'.1, hAI ▸ hIS⟩
  have hdisj : (𝒮 : Set (Finset (Fin 5))).PairwiseDisjoint
      (fun I ↦ (boolFiber ℱ x I).erase (coverSpan B I)) := fun _ _ _ _ hIJ ↦
    (boolFiber_disjoint_of_ne ℱ x hIJ).mono (erase_subset _ _) (erase_subset _ _)
  rw [hpart, card_biUnion hdisj]
  refine sum_congr rfl fun I hIS ↦ ?_
  have hI : I.Nonempty := mem_nonemptySubsetsFive_iff.mp (h𝒮 hIS)
  have hcov : coverSpan B I ∈ boolFiber ℱ x I :=
    ((hmin.booleanFiber_properties hB hpriv).2.1 I hI).1
  rw [fiberResCard_def, card_erase_of_mem hcov]

private lemma card_nonemptySubsetsFive_filter_mem_idx (i : Fin 5) :
    #(nonemptySubsetsFive.filter (i ∈ ·)) = 16 := by
  have hsub : nonemptySubsetsFive.filter (i ∈ ·) =
      ((univ : Finset (Fin 5)).erase i).powerset.image (insert i) := by
    ext I
    simp only [mem_filter, mem_nonemptySubsetsFive_iff, mem_image, mem_powerset,
      subset_erase, subset_univ, true_and]
    constructor
    · rintro ⟨_, hiI⟩
      exact ⟨I.erase i, notMem_erase i I, insert_erase hiI⟩
    · rintro ⟨J, _, rfl⟩
      exact ⟨⟨i, mem_insert_self i J⟩, mem_insert_self i J⟩
  have hinj : Set.InjOn (insert i)
      (((univ : Finset (Fin 5)).erase i).powerset : Set (Finset (Fin 5))) := by
    intro J₁ hJ₁ J₂ hJ₂ heq
    have hi1 : i ∉ J₁ := (subset_erase.mp (mem_powerset.mp (mem_coe.mp hJ₁))).2
    have hi2 : i ∉ J₂ := (subset_erase.mp (mem_powerset.mp (mem_coe.mp hJ₂))).2
    have h1 : (insert i J₁).erase i = (insert i J₂).erase i := congrArg (fun S ↦ S.erase i) heq
    rwa [erase_insert hi1, erase_insert hi2] at h1
  rw [hsub, card_image_of_injOn hinj, card_powerset, card_erase_of_mem (mem_univ i),
    card_univ, Fintype.card_fin]
  decide

/-- The number of residual members equals the total residual count `Q = ∑_{I ≠ ∅} q_I`. -/
theorem IsMinimalCounterexample.card_resMembers_eq_resTotal {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ) {B : Fin 5 → Finset α} {x : Fin 5 → α}
    (hB : ∀ i, B i ∈ ℱ) (hpriv : ∀ i j, x i ∈ B j ↔ j = i) :
    #(resMembers ℱ B) = resTotal ℱ x := by
  rw [resTotal_def, sum_fiberResCard_filter_eq hmin hB hpriv Subset.rfl]
  have hfilt : (resMembers ℱ B).filter (fun A ↦ privSupport x A ∈ nonemptySubsetsFive) =
      resMembers ℱ B := by
    rw [filter_eq_self]
    intro A hA
    rw [mem_nonemptySubsetsFive_iff]
    exact ((hmin.booleanFiber_properties hB hpriv).1 A (mem_resMembers_iff.mp hA).1).1
  rw [hfilt]

/-- Total residual count satisfies `Q + 31 = |ℱ|`. -/
theorem IsMinimalCounterexample.resTotal_add_eq_card {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ) {B : Fin 5 → Finset α} {x : Fin 5 → α}
    (hB : ∀ i, B i ∈ ℱ) (hpriv : ∀ i j, x i ∈ B j ↔ j = i) :
    resTotal ℱ x + 31 = #ℱ := by
  have himg_sub : nonemptySubsetsFive.image (coverSpan B) ⊆ ℱ := by
    intro A hA
    rcases mem_image.mp hA with ⟨I, hI, rfl⟩
    exact coverSpan_mem hmin.isUnionClosed hB (mem_nonemptySubsetsFive_iff.mp hI)
  have himg_card : #(nonemptySubsetsFive.image (coverSpan B)) = 31 := by
    rw [card_image_of_injective _ (coverSpan_injective hpriv), card_nonemptySubsetsFive]
  have hsum : #(resMembers ℱ B) + #(nonemptySubsetsFive.image (coverSpan B)) = #ℱ := by
    rw [resMembers_def, card_sdiff_add_card_eq_card himg_sub]
  rw [hmin.card_resMembers_eq_resTotal hB hpriv, himg_card] at hsum
  exact hsum

/-- A `5`-minimal counterexample admitting a five-cover has `|ℱ| / 2 ≥ 16`. -/
theorem IsMinimalCounterexample.sixteen_le_half_card {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ) {B : Fin 5 → Finset α} {x : Fin 5 → α}
    (hB : ∀ i, B i ∈ ℱ) (hpriv : ∀ i j, x i ∈ B j ↔ j = i) :
    16 ≤ #ℱ / 2 := by
  have hQ := hmin.resTotal_add_eq_card hB hpriv
  have heven := hmin.card_eq_two_mul_half
  omega

/-- The total residual count satisfies `Q = 2 * d + 1`, where `d = |ℱ| / 2 - 16`. -/
theorem IsMinimalCounterexample.resTotal_eq_two_mul_resDeg_add_one {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ) {B : Fin 5 → Finset α} {x : Fin 5 → α}
    (hB : ∀ i, B i ∈ ℱ) (hpriv : ∀ i j, x i ∈ B j ↔ j = i) :
    resTotal ℱ x = 2 * resDeg ℱ + 1 := by
  have hQ := hmin.resTotal_add_eq_card hB hpriv
  have h16 := hmin.sixteen_le_half_card hB hpriv
  have heven := hmin.card_eq_two_mul_half
  rw [resDeg_def]
  omega

/-- Every singleton fiber has zero residual cardinality (`q_{i} = 0`). -/
theorem IsMinimalCounterexample.fiberResCard_singleton_eq_zero {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ) {B : Fin 5 → Finset α} {x : Fin 5 → α}
    (hB : ∀ i, B i ∈ ℱ) (hpriv : ∀ i j, x i ∈ B j ↔ j = i) (i : Fin 5) :
    fiberResCard ℱ x {i} = 0 := by
  rw [fiberResCard_def, hmin.booleanFiber_singleton_eq hB hpriv i, card_singleton]

/-- Every residual member has private support of size at least two. -/
theorem IsMinimalCounterexample.two_le_card_privSupport_of_mem_resMembers {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ) {B : Fin 5 → Finset α} {x : Fin 5 → α}
    (hB : ∀ i, B i ∈ ℱ) (hpriv : ∀ i j, x i ∈ B j ↔ j = i)
    {A : Finset α} (hA : A ∈ resMembers ℱ B) :
    2 ≤ #(privSupport x A) := by
  rcases mem_resMembers_iff.mp hA with ⟨hAF, hnot⟩
  have hAne : (privSupport x A).Nonempty :=
    ((hmin.booleanFiber_properties hB hpriv).1 A hAF).1
  by_contra hlt
  have hcard1 : #(privSupport x A) = 1 := by
    have := card_pos.mpr hAne
    omega
  obtain ⟨i, hi⟩ := card_eq_one.mp hcard1
  have hmem : A ∈ boolFiber ℱ x {i} := mem_boolFiber_iff.mpr ⟨hAF, hi⟩
  rw [hmin.booleanFiber_singleton_eq hB hpriv i, mem_singleton] at hmem
  exact hnot {i} (singleton_nonempty i) (by rw [coverSpan_singleton, hmem])

/-- Every private coordinate `x_i` belongs to exactly `d = |ℱ| / 2 - 16` residual members. -/
theorem IsMinimalCounterexample.card_resMembers_filter_mem_eq_resDeg {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ) {B : Fin 5 → Finset α} {x : Fin 5 → α}
    (hB : ∀ i, B i ∈ ℱ) (hxK : ∀ i, x i ∈ criticalSet ℱ) (hpriv : ∀ i j, x i ∈ B j ↔ j = i)
    (i : Fin 5) :
    #((resMembers ℱ B).filter (x i ∈ ·)) = resDeg ℱ := by
  have himg_sub : nonemptySubsetsFive.image (coverSpan B) ⊆ ℱ := by
    intro A hA
    rcases mem_image.mp hA with ⟨I, hI, rfl⟩
    exact coverSpan_mem hmin.isUnionClosed hB (mem_nonemptySubsetsFive_iff.mp hI)
  have hpart : ℱ.filter (x i ∈ ·) =
      (nonemptySubsetsFive.image (coverSpan B)).filter (x i ∈ ·) ∪
        (resMembers ℱ B).filter (x i ∈ ·) := by
    rw [← filter_union, resMembers_def, union_sdiff_of_subset himg_sub]
  have hdisj : Disjoint ((nonemptySubsetsFive.image (coverSpan B)).filter (x i ∈ ·))
      ((resMembers ℱ B).filter (x i ∈ ·)) := by
    rw [disjoint_left]
    intro A hA1 hA2
    rw [mem_filter] at hA1 hA2
    have hA2' := hA2.1
    rw [resMembers_def, mem_sdiff] at hA2'
    exact hA2'.2 hA1.1
  have htop_filt : (nonemptySubsetsFive.image (coverSpan B)).filter (x i ∈ ·) =
      (nonemptySubsetsFive.filter (i ∈ ·)).image (coverSpan B) := by
    ext A
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨⟨I, hI, rfl⟩, hxi⟩
      refine ⟨I, ⟨hI, ?_⟩, rfl⟩
      rw [← privSupport_coverSpan hpriv I, mem_privSupport_iff]
      exact hxi
    · rintro ⟨I, ⟨hI, hiI⟩, rfl⟩
      refine ⟨⟨I, hI, rfl⟩, ?_⟩
      rw [← mem_privSupport_iff, privSupport_coverSpan hpriv I]
      exact hiI
  have htop_card : #((nonemptySubsetsFive.image (coverSpan B)).filter (x i ∈ ·)) = 16 := by
    rw [htop_filt, card_image_of_injective _ (coverSpan_injective hpriv),
      card_nonemptySubsetsFive_filter_mem_idx i]
  have hfreq_eq : ℱ.memberFreq (x i) = #ℱ / 2 :=
    (mem_criticalSet_iff_of_card_eq_two_mul hmin.card_eq_two_mul_half
      (by have := hmin.two_le_half_card; omega)).mp (hxK i)
  have hslice_card : ℱ.memberFreq (x i) =
      #((nonemptySubsetsFive.image (coverSpan B)).filter (x i ∈ ·)) +
        #((resMembers ℱ B).filter (x i ∈ ·)) := by
    rw [memberFreq_eq_card_memSlice, Finset.memSlice_def, hpart, card_union_of_disjoint hdisj]
  have h16 := hmin.sixteen_le_half_card hB hpriv
  rw [resDeg_def]
  omega

/-- **Regularity of residual hypergraph**: `∑_{I ∋ i} q_I = d` for each `i : Fin 5`. -/
theorem IsMinimalCounterexample.sum_fiberResCard_filter_mem_eq_resDeg {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ) {B : Fin 5 → Finset α} {x : Fin 5 → α}
    (hB : ∀ i, B i ∈ ℱ) (hxK : ∀ i, x i ∈ criticalSet ℱ) (hpriv : ∀ i j, x i ∈ B j ↔ j = i)
    (i : Fin 5) :
    ∑ I ∈ nonemptySubsetsFive.filter (i ∈ ·), fiberResCard ℱ x I = resDeg ℱ := by
  rw [sum_fiberResCard_filter_eq hmin hB hpriv (filter_subset _ _)]
  have hfilt :
      (resMembers ℱ B).filter (fun A ↦ privSupport x A ∈ nonemptySubsetsFive.filter (i ∈ ·)) =
        (resMembers ℱ B).filter (x i ∈ ·) := by
    ext A
    simp only [mem_filter, mem_nonemptySubsetsFive_iff, mem_privSupport_iff]
    refine ⟨fun ⟨hA, _, hxi⟩ ↦ ⟨hA, hxi⟩, fun ⟨hA, hxi⟩ ↦ ?_⟩
    exact ⟨hA, ⟨i, mem_privSupport_iff.mpr hxi⟩, hxi⟩
  rw [hfilt]
  exact hmin.card_resMembers_filter_mem_eq_resDeg hB hxK hpriv i

/-- Among the `31` Boolean tops, `u` appears in `b_s = 32 - 2 ^ (5 - |σ(u)|)` members. -/
theorem card_nonemptySubsetsFive_filter_mem_coverSpan (B : Fin 5 → Finset α) (u : α) :
    #(nonemptySubsetsFive.filter (fun I ↦ u ∈ coverSpan B I)) =
      32 - 2 ^ (5 - #(basisSupport B u)) := by
  let P5 := (univ : Finset (Fin 5)).powerset
  have hfilt_eq : nonemptySubsetsFive.filter (fun I ↦ u ∈ coverSpan B I) =
      P5.filter (fun I ↦ u ∈ coverSpan B I) := by
    ext I
    simp only [mem_filter, mem_nonemptySubsetsFive_iff, mem_powerset, subset_univ, true_and, P5]
    refine ⟨fun ⟨_, hu⟩ ↦ hu, fun hu ↦ ⟨?_, hu⟩⟩
    rw [nonempty_iff_ne_empty]
    rintro rfl
    rw [coverSpan_empty] at hu
    exact notMem_empty u hu
  have hcompl_eq : P5.filter (fun I ↦ u ∉ coverSpan B I) =
      (univ \ basisSupport B u).powerset := by
    ext I
    simp only [mem_filter, mem_powerset, subset_univ, true_and, mem_coverSpan_iff, not_exists,
      not_and, subset_sdiff, mem_basisSupport_iff, disjoint_left, P5]
  have hsum : #(P5.filter (fun I ↦ u ∈ coverSpan B I)) +
      #(P5.filter (fun I ↦ u ∉ coverSpan B I)) = 32 := by
    rw [card_filter_add_card_filter_not, show #P5 = 32 by
      rw [card_powerset, card_univ, Fintype.card_fin]; decide]
  have hcompl_card : #(P5.filter (fun I ↦ u ∉ coverSpan B I)) =
      2 ^ (5 - #(basisSupport B u)) := by
    rw [hcompl_eq, card_powerset, card_sdiff_of_subset (subset_univ _), card_univ,
      Fintype.card_fin]
  rw [hfilt_eq]
  omega

/-- Frequency decomposition `f(u) = (32 - 2 ^ (5 - |σ(u)|)) + e(u)`. -/
theorem IsMinimalCounterexample.memberFreq_eq_boolean_add_resFreq {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ) {B : Fin 5 → Finset α} {x : Fin 5 → α}
    (hB : ∀ i, B i ∈ ℱ) (hpriv : ∀ i j, x i ∈ B j ↔ j = i) (u : α) :
    ℱ.memberFreq u = (32 - 2 ^ (5 - #(basisSupport B u))) + resFreq ℱ B u := by
  have himg_sub : nonemptySubsetsFive.image (coverSpan B) ⊆ ℱ := by
    intro A hA
    rcases mem_image.mp hA with ⟨I, hI, rfl⟩
    exact coverSpan_mem hmin.isUnionClosed hB (mem_nonemptySubsetsFive_iff.mp hI)
  have hpart : ℱ.filter (u ∈ ·) =
      (nonemptySubsetsFive.image (coverSpan B)).filter (u ∈ ·) ∪
        (resMembers ℱ B).filter (u ∈ ·) := by
    rw [← filter_union, resMembers_def, union_sdiff_of_subset himg_sub]
  have hdisj : Disjoint ((nonemptySubsetsFive.image (coverSpan B)).filter (u ∈ ·))
      ((resMembers ℱ B).filter (u ∈ ·)) := by
    rw [disjoint_left]
    intro A hA1 hA2
    rw [mem_filter] at hA1 hA2
    have hA2' := hA2.1
    rw [resMembers_def, mem_sdiff] at hA2'
    exact hA2'.2 hA1.1
  have htop_filt : (nonemptySubsetsFive.image (coverSpan B)).filter (u ∈ ·) =
      (nonemptySubsetsFive.filter (fun I ↦ u ∈ coverSpan B I)).image (coverSpan B) := by
    ext A
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨⟨I, hI, rfl⟩, hu⟩
      exact ⟨I, ⟨hI, hu⟩, rfl⟩
    · rintro ⟨I, ⟨hI, hu⟩, rfl⟩
      exact ⟨⟨I, hI, rfl⟩, hu⟩
  rw [memberFreq_eq_card_memSlice, Finset.memSlice_def, hpart, card_union_of_disjoint hdisj,
    htop_filt, card_image_of_injective _ (coverSpan_injective hpriv),
    card_nonemptySubsetsFive_filter_mem_coverSpan, resFreq_def]

/-- **Capacity upper bound**: for `u ∈ R₀`, `e(u) + (16 - 2 ^ (5 - |σ(u)|)) ≤ d`. -/
theorem IsMinimalCounterexample.resFreq_add_le_resDeg {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ) {B : Fin 5 → Finset α} {x : Fin 5 → α}
    (hB : ∀ i, B i ∈ ℱ) (hxK : ∀ i, x i ∈ criticalSet ℱ) (hpriv : ∀ i j, x i ∈ B j ↔ j = i)
    {u : α} (hu : u ∈ nonprivateSet ℱ (univ.image x)) :
    resFreq ℱ B u + (16 - 2 ^ (5 - #(basisSupport B u))) ≤ resDeg ℱ := by
  have hs2 : 2 ≤ #(basisSupport B u) := hmin.two_le_card_basisSupport hB hxK hpriv hu
  have hpow_le : 2 ^ (5 - #(basisSupport B u)) ≤ 16 := by
    have hpow : 2 ^ (5 - #(basisSupport B u)) ≤ 2 ^ 4 :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hfreq_le : ℱ.memberFreq u ≤ #ℱ / 2 := hmin.memberFreq_le_half_card u
  have hdecomp := hmin.memberFreq_eq_boolean_add_resFreq hB hpriv u
  have h16 := hmin.sixteen_le_half_card hB hpriv
  rw [resDeg_def]
  omega

/-- For `u ∈ R₀`, the maximal avoiding set `C_u` has full private support `[5]`. -/
theorem IsMinimalCounterexample.privSupport_maxAvoiding_eq_univ {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ) {x : Fin 5 → α}
    (hxK : ∀ i, x i ∈ criticalSet ℱ)
    {u : α} (hu : u ∈ nonprivateSet ℱ (univ.image x)) :
    privSupport x (maxAvoiding ℱ u) = univ := by
  rcases mem_nonprivateSet_iff.mp hu with ⟨huU, huX⟩
  ext i
  rw [mem_privSupport_iff, iff_true_intro (mem_univ i), iff_true]
  have hne : u ≠ x i := fun h ↦ huX (mem_image.mpr ⟨i, mem_univ i, h.symm⟩)
  exact hmin.mem_maxAvoiding_of_mem_criticalSet (hxK i) huU hne

/-- For `u ∈ R₀`, the maximal avoiding set `C_u` is a residual member. -/
theorem IsMinimalCounterexample.maxAvoiding_mem_resMembers {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ) {B : Fin 5 → Finset α} {x : Fin 5 → α}
    (hB : ∀ i, B i ∈ ℱ) (hxK : ∀ i, x i ∈ criticalSet ℱ) (hpriv : ∀ i j, x i ∈ B j ↔ j = i)
    {u : α} (hu : u ∈ nonprivateSet ℱ (univ.image x)) :
    maxAvoiding ℱ u ∈ resMembers ℱ B := by
  have huU : u ∈ groundSet ℱ := (mem_nonprivateSet_iff.mp hu).1
  refine mem_resMembers_iff.mpr ⟨hmin.maxAvoiding_mem u, fun I _ heq ↦ ?_⟩
  have hI : I = univ := by
    have hsup := congrArg (privSupport x) heq
    rw [privSupport_coverSpan hpriv I, hmin.privSupport_maxAvoiding_eq_univ hxK hu] at hsup
    exact hsup
  rw [hI, coverSpan_def, hmin.biUnion_eq_groundSet_of_five hB hpriv] at heq
  exact maxAvoiding_ne_groundSet huU heq.symm

/-- The assignment `u ↦ C_u` is injective on `R₀`. -/
theorem IsMinimalCounterexample.injOn_maxAvoiding_nonprivateSet {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ) (x : Fin 5 → α) :
    Set.InjOn (maxAvoiding ℱ) (nonprivateSet ℱ (univ.image x) : Set α) := by
  intro u hu v hv huv
  by_contra hne
  exact hmin.maxAvoiding_ne_of_ne (mem_nonprivateSet_iff.mp (mem_coe.mp hu)).1
    (mem_nonprivateSet_iff.mp (mem_coe.mp hv)).1 hne huv

/-- Removing the `R` distinguished members `{C_u | u ∈ R₀}` leaves `Q - R` residual members. -/
theorem IsMinimalCounterexample.card_resMembers_sdiff_image_maxAvoiding {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ) {B : Fin 5 → Finset α} {x : Fin 5 → α}
    (hB : ∀ i, B i ∈ ℱ) (hxK : ∀ i, x i ∈ criticalSet ℱ) (hpriv : ∀ i j, x i ∈ B j ↔ j = i) :
    #(resMembers ℱ B \ (nonprivateSet ℱ (univ.image x)).image (maxAvoiding ℱ)) =
      resTotal ℱ x - #(nonprivateSet ℱ (univ.image x)) := by
  have hsub : (nonprivateSet ℱ (univ.image x)).image (maxAvoiding ℱ) ⊆ resMembers ℱ B := by
    intro A hA
    rcases mem_image.mp hA with ⟨u, hu, rfl⟩
    exact hmin.maxAvoiding_mem_resMembers hB hxK hpriv hu
  rw [card_sdiff_of_subset hsub, hmin.card_resMembers_eq_resTotal hB hpriv,
    card_image_of_injOn (hmin.injOn_maxAvoiding_nonprivateSet x)]

private lemma sum_privSupport_remRes_eq {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ) {B : Fin 5 → Finset α} {x : Fin 5 → α}
    (hB : ∀ i, B i ∈ ℱ) (hxK : ∀ i, x i ∈ criticalSet ℱ) (hpriv : ∀ i j, x i ∈ B j ↔ j = i) :
    ∑ A ∈ resMembers ℱ B \ (nonprivateSet ℱ (univ.image x)).image (maxAvoiding ℱ),
        #(privSupport x A) + 5 * #(nonprivateSet ℱ (univ.image x)) = 5 * resDeg ℱ := by
  let R₀ := nonprivateSet ℱ (univ.image x)
  let Cimg := R₀.image (maxAvoiding ℱ)
  have hsub : Cimg ⊆ resMembers ℱ B := fun A hA ↦ by
    rcases mem_image.mp hA with ⟨u, hu, rfl⟩
    exact hmin.maxAvoiding_mem_resMembers hB hxK hpriv hu
  have htotal : ∑ A ∈ resMembers ℱ B, #(privSupport x A) = 5 * resDeg ℱ := by
    have h1 : ∀ A : Finset α, #(privSupport x A) = ∑ i : Fin 5, if x i ∈ A then 1 else 0 := by
      intro A
      rw [privSupport_def, card_filter]
    simp_rw [h1]
    rw [sum_comm]
    have h2 : ∀ i : Fin 5,
        ∑ A ∈ resMembers ℱ B, (if x i ∈ A then 1 else 0) = resDeg ℱ := fun i ↦ by
      rw [← card_filter]
      exact hmin.card_resMembers_filter_mem_eq_resDeg hB hxK hpriv i
    simp_rw [h2, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hCimg : ∑ A ∈ Cimg, #(privSupport x A) = 5 * #R₀ := by
    have hconst : ∀ A ∈ Cimg, #(privSupport x A) = 5 := fun A hA ↦ by
      rcases mem_image.mp hA with ⟨u, hu, rfl⟩
      rw [hmin.privSupport_maxAvoiding_eq_univ hxK hu, card_univ, Fintype.card_fin]
    rw [sum_congr rfl hconst, sum_const, smul_eq_mul,
      card_image_of_injOn (hmin.injOn_maxAvoiding_nonprivateSet x), mul_comm]
  have hsplit := sum_sdiff hsub (f := fun A ↦ #(privSupport x A))
  rw [hCimg, htotal] at hsplit
  exact hsplit

/-- Nonnegativity of excess: `3R + 2 ≤ d`. -/
theorem IsMinimalCounterexample.three_mul_card_nonprivateSet_add_two_le_resDeg
    {ℱ : Finset (Finset α)} (hmin : IsMinimalCounterexample 5 ℱ)
    {B : Fin 5 → Finset α} {x : Fin 5 → α}
    (hB : ∀ i, B i ∈ ℱ) (hxK : ∀ i, x i ∈ criticalSet ℱ) (hpriv : ∀ i j, x i ∈ B j ↔ j = i) :
    3 * #(nonprivateSet ℱ (univ.image x)) + 2 ≤ resDeg ℱ := by
  let R₀ := nonprivateSet ℱ (univ.image x)
  let Cimg := R₀.image (maxAvoiding ℱ)
  let remRes := resMembers ℱ B \ Cimg
  have hsub : Cimg ⊆ resMembers ℱ B := fun A hA ↦ by
    rcases mem_image.mp hA with ⟨u, hu, rfl⟩
    exact hmin.maxAvoiding_mem_resMembers hB hxK hpriv hu
  have hR_le_Q : #R₀ ≤ resTotal ℱ x := by
    have hle := card_le_card hsub
    rw [hmin.card_resMembers_eq_resTotal hB hpriv,
      card_image_of_injOn (hmin.injOn_maxAvoiding_nonprivateSet x)] at hle
    exact hle
  have hQ_eq := hmin.resTotal_eq_two_mul_resDeg_add_one hB hpriv
  have hrem_card := hmin.card_resMembers_sdiff_image_maxAvoiding hB hxK hpriv
  have hge2 : ∀ A ∈ remRes, 2 ≤ #(privSupport x A) := fun A hA ↦
    hmin.two_le_card_privSupport_of_mem_resMembers hB hpriv (sdiff_subset hA)
  have hsum_lb : 2 * #remRes ≤ ∑ A ∈ remRes, #(privSupport x A) := by
    calc
      2 * #remRes = ∑ _ ∈ remRes, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ A ∈ remRes, #(privSupport x A) := sum_le_sum hge2
  have hsum_eq := sum_privSupport_remRes_eq hmin hB hxK hpriv
  have hrem_add : #remRes + #R₀ = resTotal ℱ x := by
    change #remRes = resTotal ℱ x - #R₀ at hrem_card
    rw [hrem_card, Nat.sub_add_cancel hR_le_Q]
  change 3 * #R₀ + 2 ≤ resDeg ℱ
  change ∑ A ∈ remRes, #(privSupport x A) + 5 * #R₀ = 5 * resDeg ℱ at hsum_eq
  omega

/-- Excess identity `∑_{A ∈ remRes} (|I(A)| - 2) = d - 3R - 2 = E`. -/
theorem IsMinimalCounterexample.sum_card_privSupport_sub_two_eq_resExcess
    {ℱ : Finset (Finset α)} (hmin : IsMinimalCounterexample 5 ℱ)
    {B : Fin 5 → Finset α} {x : Fin 5 → α}
    (hB : ∀ i, B i ∈ ℱ) (hxK : ∀ i, x i ∈ criticalSet ℱ) (hpriv : ∀ i j, x i ∈ B j ↔ j = i) :
    ∑ A ∈ resMembers ℱ B \ (nonprivateSet ℱ (univ.image x)).image (maxAvoiding ℱ),
        (#(privSupport x A) - 2) = resExcess ℱ x := by
  let R₀ := nonprivateSet ℱ (univ.image x)
  let Cimg := R₀.image (maxAvoiding ℱ)
  let remRes := resMembers ℱ B \ Cimg
  have hsub : Cimg ⊆ resMembers ℱ B := fun A hA ↦ by
    rcases mem_image.mp hA with ⟨u, hu, rfl⟩
    exact hmin.maxAvoiding_mem_resMembers hB hxK hpriv hu
  have hR_le_Q : #R₀ ≤ resTotal ℱ x := by
    have hle := card_le_card hsub
    rw [hmin.card_resMembers_eq_resTotal hB hpriv,
      card_image_of_injOn (hmin.injOn_maxAvoiding_nonprivateSet x)] at hle
    exact hle
  have hQ_eq := hmin.resTotal_eq_two_mul_resDeg_add_one hB hpriv
  have hrem_card := hmin.card_resMembers_sdiff_image_maxAvoiding hB hxK hpriv
  have hadd2 : ∑ A ∈ remRes, (#(privSupport x A) - 2) + 2 * #remRes =
      ∑ A ∈ remRes, #(privSupport x A) := by
    rw [show 2 * #remRes = ∑ _ ∈ remRes, 2 by rw [sum_const, smul_eq_mul, mul_comm],
      ← sum_add_distrib]
    refine sum_congr rfl fun A hA ↦ ?_
    have h2 := hmin.two_le_card_privSupport_of_mem_resMembers hB hpriv (sdiff_subset hA)
    omega
  have hsum_eq := sum_privSupport_remRes_eq hmin hB hxK hpriv
  have h3R2 := hmin.three_mul_card_nonprivateSet_add_two_le_resDeg hB hxK hpriv
  have hrem_add : #remRes + #R₀ = resTotal ℱ x := by
    change #remRes = resTotal ℱ x - #R₀ at hrem_card
    rw [hrem_card, Nat.sub_add_cancel hR_le_Q]
  rw [resExcess_def]
  change ∑ A ∈ remRes, (#(privSupport x A) - 2) = resDeg ℱ - 3 * #R₀ - 2
  change 3 * #R₀ + 2 ≤ resDeg ℱ at h3R2
  change ∑ A ∈ remRes, #(privSupport x A) + 5 * #R₀ = 5 * resDeg ℱ at hsum_eq
  omega

/-- Two-support residual count `P = ∑_{|I|=2} q_I` counts residual members with `|I(A)| = 2`. -/
theorem IsMinimalCounterexample.twoSupportResCount_eq_card_filter {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ) {B : Fin 5 → Finset α} {x : Fin 5 → α}
    (hB : ∀ i, B i ∈ ℱ) (hpriv : ∀ i j, x i ∈ B j ↔ j = i) :
    twoSupportResCount ℱ x = #((resMembers ℱ B).filter (fun A ↦ #(privSupport x A) = 2)) := by
  have hsub : (univ : Finset (Finset (Fin 5))).filter (fun I ↦ #I = 2) ⊆
      nonemptySubsetsFive := fun I hI ↦ by
    rw [mem_filter] at hI
    exact mem_nonemptySubsetsFive_iff.mpr (card_pos.mp (by omega))
  rw [twoSupportResCount_def, sum_fiberResCard_filter_eq hmin hB hpriv hsub]
  congr 1
  ext A
  simp only [mem_filter, mem_univ, true_and]

/-- **Two-support lower bound**: `P ≥ d + 2R + 3`. -/
theorem IsMinimalCounterexample.resDeg_add_two_mul_card_le_twoSupportResCount
    {ℱ : Finset (Finset α)} (hmin : IsMinimalCounterexample 5 ℱ)
    {B : Fin 5 → Finset α} {x : Fin 5 → α}
    (hB : ∀ i, B i ∈ ℱ) (hxK : ∀ i, x i ∈ criticalSet ℱ) (hpriv : ∀ i j, x i ∈ B j ↔ j = i) :
    resDeg ℱ + 2 * #(nonprivateSet ℱ (univ.image x)) + 3 ≤ twoSupportResCount ℱ x := by
  let R₀ := nonprivateSet ℱ (univ.image x)
  let Cimg := R₀.image (maxAvoiding ℱ)
  let remRes := resMembers ℱ B \ Cimg
  let remRes2 := remRes.filter (fun A ↦ #(privSupport x A) = 2)
  let remRes3 := remRes.filter (fun A ↦ 3 ≤ #(privSupport x A))
  have hpart : remRes = remRes2 ∪ remRes3 := by
    ext A
    simp only [remRes2, remRes3, mem_union, mem_filter]
    constructor
    · intro hA
      have h2 := hmin.two_le_card_privSupport_of_mem_resMembers hB hpriv (sdiff_subset hA)
      by_cases heq2 : #(privSupport x A) = 2
      · exact Or.inl ⟨hA, heq2⟩
      · exact Or.inr ⟨hA, by omega⟩
    · rintro (⟨hA, _⟩ | ⟨hA, _⟩) <;> exact hA
  have hdisj : Disjoint remRes2 remRes3 := by
    rw [disjoint_left]
    intro A hA2 hA3
    rw [mem_filter] at hA2 hA3
    omega
  have hrem2_eq : remRes2 = (resMembers ℱ B).filter (fun A ↦ #(privSupport x A) = 2) := by
    ext A
    simp only [remRes2, remRes, mem_filter, mem_sdiff]
    refine ⟨fun ⟨⟨hA, _⟩, h2⟩ ↦ ⟨hA, h2⟩, fun ⟨hA, h2⟩ ↦ ⟨⟨hA, fun hC ↦ ?_⟩, h2⟩⟩
    rcases mem_image.mp hC with ⟨u, hu, rfl⟩
    rw [hmin.privSupport_maxAvoiding_eq_univ hxK hu, card_univ, Fintype.card_fin] at h2
    omega
  have hrem3_le_E : #remRes3 ≤ resExcess ℱ x := by
    rw [← hmin.sum_card_privSupport_sub_two_eq_resExcess hB hxK hpriv]
    have hge1 : ∀ A ∈ remRes3, 1 ≤ #(privSupport x A) - 2 := fun A hA ↦ by
      have := (mem_filter.mp hA).2
      omega
    calc
      #remRes3 = ∑ _ ∈ remRes3, 1 := by rw [sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ A ∈ remRes3, (#(privSupport x A) - 2) := sum_le_sum hge1
      _ ≤ ∑ A ∈ remRes, (#(privSupport x A) - 2) := sum_le_sum_of_subset (filter_subset _ _)
  have hrem_card := hmin.card_resMembers_sdiff_image_maxAvoiding hB hxK hpriv
  have hcard_split : #remRes = #remRes2 + #remRes3 := by
    rw [hpart, card_union_of_disjoint hdisj]
  have hP_eq : twoSupportResCount ℱ x = #remRes2 := by
    rw [hmin.twoSupportResCount_eq_card_filter hB hpriv, hrem2_eq]
  have hQ_eq := hmin.resTotal_eq_two_mul_resDeg_add_one hB hpriv
  have h3R2 := hmin.three_mul_card_nonprivateSet_add_two_le_resDeg hB hxK hpriv
  have hsub_C : Cimg ⊆ resMembers ℱ B := fun A hA ↦ by
    rcases mem_image.mp hA with ⟨u, hu, rfl⟩
    exact hmin.maxAvoiding_mem_resMembers hB hxK hpriv hu
  have hR_le_Q : #R₀ ≤ resTotal ℱ x := by
    have hle := card_le_card hsub_C
    rw [hmin.card_resMembers_eq_resTotal hB hpriv,
      card_image_of_injOn (hmin.injOn_maxAvoiding_nonprivateSet x)] at hle
    exact hle
  have hrem_add : #remRes + #R₀ = resTotal ℱ x := by
    change #remRes = resTotal ℱ x - #R₀ at hrem_card
    rw [hrem_card, Nat.sub_add_cancel hR_le_Q]
  have hE_def : resExcess ℱ x = resDeg ℱ - 3 * #R₀ - 2 := rfl
  change resDeg ℱ + 2 * #R₀ + 3 ≤ twoSupportResCount ℱ x
  change 3 * #R₀ + 2 ≤ resDeg ℱ at h3R2
  omega

end ResidualIdentities

/-! ### 3. Section 7.3: Two-support fiber rigidity and Lemma 7.6 -/

section TwoSupportRigidity

variable [DecidableEq α]

/-- Every Boolean fiber `ℱ_J` of a union-closed family `ℱ` is itself union-closed. -/
theorem isUnionClosed_boolFiber {s : ℕ} {ℱ : Finset (Finset α)} (hℱ : ℱ.IsUnionClosed)
    (x : Fin s → α) (J : Finset (Fin s)) :
    (boolFiber ℱ x J).IsUnionClosed := by
  rw [Finset.isUnionClosed_iff]
  intro A hA B hB
  rcases mem_boolFiber_iff.mp hA with ⟨hAF, hAJ⟩
  rcases mem_boolFiber_iff.mp hB with ⟨hBF, hBJ⟩
  exact mem_boolFiber_iff.mpr
    ⟨hℱ.union_mem hAF hBF, by rw [privSupport_union, hAJ, hBJ, union_self]⟩

private lemma coverSpan_sdiff_subset_nonprivateSet {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ) {B : Fin 5 → Finset α} {x : Fin 5 → α}
    (hB : ∀ i, B i ∈ ℱ) (hpriv : ∀ i j, x i ∈ B j ↔ j = i)
    {J : Finset (Fin 5)} (hJ : J.Nonempty) {A : Finset α} (hA : A ∈ boolFiber ℱ x J) :
    coverSpan B J \ A ⊆ nonprivateSet ℱ (univ.image x) := by
  intro u hu
  rcases mem_sdiff.mp hu with ⟨huS, huA⟩
  have hSJ : coverSpan B J ∈ ℱ := coverSpan_mem hmin.isUnionClosed hB hJ
  refine mem_nonprivateSet_iff.mpr ⟨subset_groundSet_of_mem hSJ huS, fun huX ↦ ?_⟩
  rcases mem_image.mp huX with ⟨i, _, rfl⟩
  have hiJ : i ∈ J := by
    rw [← privSupport_coverSpan hpriv J, mem_privSupport_iff]
    exact huS
  have hiA : x i ∈ A := by
    rw [← mem_privSupport_iff, (mem_boolFiber_iff.mp hA).2]
    exact hiJ
  exact huA hiA

/-- In a two-support fiber `ℱ_J` (`|J| = 2`), the complements `S_J \ A` of distinct proper
members `A ∈ ℱ_J.erase S_J` are pairwise disjoint. -/
theorem IsMinimalCounterexample.pairwiseDisjoint_coverSpan_sdiff_of_card_eq_two
    {ℱ : Finset (Finset α)} (hmin : IsMinimalCounterexample 5 ℱ)
    {B : Fin 5 → Finset α} {x : Fin 5 → α}
    (hB : ∀ i, B i ∈ ℱ) (hpriv : ∀ i j, x i ∈ B j ↔ j = i)
    {J : Finset (Fin 5)} (hJ : #J = 2) :
    ((boolFiber ℱ x J).erase (coverSpan B J) : Set (Finset α)).PairwiseDisjoint
      (fun A ↦ coverSpan B J \ A) := by
  have hprop := hmin.booleanFiber_properties hB hpriv
  have hJne : J.Nonempty := card_pos.mp (by omega)
  have hmax := hprop.2.1 J hJne
  have hground : groundSet (boolFiber ℱ x J) = coverSpan B J :=
    groundSet_eq_of_mem_of_forall_subset hmax.1 hmax.2
  have hh2 : familyHeight (boolFiber ℱ x J) ≤ 2 := hJ ▸ hprop.2.2.1 J
  simpa [hground] using pairwiseDisjoint_sdiff_of_isUnionClosed_of_familyHeight_le_two
    (isUnionClosed_boolFiber hmin.isUnionClosed x J) hh2

/-- Each `u ∈ S_J` is omitted by at most one proper member of a two-support fiber `ℱ_J`. -/
theorem IsMinimalCounterexample.card_filter_notMem_boolFiber_erase_le_one
    {ℱ : Finset (Finset α)} (hmin : IsMinimalCounterexample 5 ℱ)
    {B : Fin 5 → Finset α} {x : Fin 5 → α}
    (hB : ∀ i, B i ∈ ℱ) (hpriv : ∀ i j, x i ∈ B j ↔ j = i)
    {J : Finset (Fin 5)} (hJ : #J = 2) {u : α} (hu : u ∈ coverSpan B J) :
    #(((boolFiber ℱ x J).erase (coverSpan B J)).filter (u ∉ ·)) ≤ 1 := by
  have hdisj := hmin.pairwiseDisjoint_coverSpan_sdiff_of_card_eq_two hB hpriv hJ
  refine card_le_one.mpr fun A₁ hA₁ A₂ hA₂ ↦ ?_
  rw [mem_filter] at hA₁ hA₂
  by_contra hne
  have hd : Disjoint (coverSpan B J \ A₁) (coverSpan B J \ A₂) :=
    hdisj (mem_coe.mpr hA₁.1) (mem_coe.mpr hA₂.1) hne
  exact disjoint_left.mp hd (mem_sdiff.mpr ⟨hu, hA₁.2⟩) (mem_sdiff.mpr ⟨hu, hA₂.2⟩)

/-- **Two-support fiber bound**: `q_J ≤ |S_J ∩ R₀|` for every `|J| = 2`. -/
theorem IsMinimalCounterexample.fiberResCard_le_card_inter_nonprivateSet
    {ℱ : Finset (Finset α)} (hmin : IsMinimalCounterexample 5 ℱ)
    {B : Fin 5 → Finset α} {x : Fin 5 → α}
    (hB : ∀ i, B i ∈ ℱ) (hpriv : ∀ i j, x i ∈ B j ↔ j = i)
    {J : Finset (Fin 5)} (hJ : #J = 2) :
    fiberResCard ℱ x J ≤ #(coverSpan B J ∩ nonprivateSet ℱ (univ.image x)) := by
  let 𝒮 := (boolFiber ℱ x J).erase (coverSpan B J)
  have hJne : J.Nonempty := card_pos.mp (by omega)
  have hprop := (hmin.booleanFiber_properties hB hpriv).2.1 J hJne
  have hdisj := hmin.pairwiseDisjoint_coverSpan_sdiff_of_card_eq_two hB hpriv hJ
  have hge1 : ∀ A ∈ 𝒮, 1 ≤ #(coverSpan B J \ A) := fun A hA ↦ by
    rcases mem_erase.mp hA with ⟨hne, hAF⟩
    have hss : A ⊂ coverSpan B J := Finset.ssubset_iff_subset_ne.mpr ⟨hprop.2 A hAF, hne⟩
    exact card_pos.mpr (sdiff_nonempty.mpr hss.not_subset)
  have hbi_sub : 𝒮.biUnion (fun A ↦ coverSpan B J \ A) ⊆
      coverSpan B J ∩ nonprivateSet ℱ (univ.image x) :=
    biUnion_subset.mpr fun A hA ↦ subset_inter sdiff_subset
      (coverSpan_sdiff_subset_nonprivateSet hmin hB hpriv hJne (erase_subset _ _ hA))
  calc
    fiberResCard ℱ x J = #𝒮 := by
      rw [fiberResCard_def, card_erase_of_mem hprop.1]
    _ = ∑ _ ∈ 𝒮, 1 := by rw [sum_const, smul_eq_mul, mul_one]
    _ ≤ ∑ A ∈ 𝒮, #(coverSpan B J \ A) := sum_le_sum hge1
    _ = #(𝒮.biUnion (fun A ↦ coverSpan B J \ A)) := (card_biUnion hdisj).symm
    _ ≤ #(coverSpan B J ∩ nonprivateSet ℱ (univ.image x)) := card_le_card hbi_sub

/-- If `u ∈ R₀` does not belong to `S_J` (`|J| = 2`), then `q_J ≤ R - 1`. -/
theorem IsMinimalCounterexample.fiberResCard_le_card_nonprivateSet_sub_one
    {ℱ : Finset (Finset α)} (hmin : IsMinimalCounterexample 5 ℱ)
    {B : Fin 5 → Finset α} {x : Fin 5 → α}
    (hB : ∀ i, B i ∈ ℱ) (hpriv : ∀ i j, x i ∈ B j ↔ j = i)
    {J : Finset (Fin 5)} (hJ : #J = 2)
    {u : α} (huR : u ∈ nonprivateSet ℱ (univ.image x)) (huS : u ∉ coverSpan B J) :
    fiberResCard ℱ x J ≤ #(nonprivateSet ℱ (univ.image x)) - 1 := by
  have hsub : coverSpan B J ∩ nonprivateSet ℱ (univ.image x) ⊆
      (nonprivateSet ℱ (univ.image x)).erase u := by
    intro v hv
    rcases mem_inter.mp hv with ⟨hvS, hvR⟩
    exact mem_erase.mpr ⟨fun hvu ↦ huS (hvu ▸ hvS), hvR⟩
  have hle := hmin.fiberResCard_le_card_inter_nonprivateSet hB hpriv hJ
  have hle2 := card_le_card hsub
  rw [card_erase_of_mem huR] at hle2
  exact hle.trans hle2

/-- **Two-support incidence bound**: for `|J| = 2`,
`q_J * (q_J - 1) ≤ ∑_{A ∈ ℱ_J.erase S_J} |A ∩ R₀|`. -/
theorem IsMinimalCounterexample.fiberResCard_mul_sub_one_le_sum_inter_nonprivateSet
    {ℱ : Finset (Finset α)} (hmin : IsMinimalCounterexample 5 ℱ)
    {B : Fin 5 → Finset α} {x : Fin 5 → α}
    (hB : ∀ i, B i ∈ ℱ) (hpriv : ∀ i j, x i ∈ B j ↔ j = i)
    {J : Finset (Fin 5)} (hJ : #J = 2) :
    fiberResCard ℱ x J * (fiberResCard ℱ x J - 1) ≤
      ∑ A ∈ (boolFiber ℱ x J).erase (coverSpan B J),
        #(A ∩ nonprivateSet ℱ (univ.image x)) := by
  let R₀ := nonprivateSet ℱ (univ.image x)
  let 𝒮 := (boolFiber ℱ x J).erase (coverSpan B J)
  let q := fiberResCard ℱ x J
  let N := #(coverSpan B J ∩ R₀)
  by_cases hq : q = 0
  · rw [show fiberResCard ℱ x J = q from rfl, hq, zero_mul]
    exact Nat.zero_le _
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq
  have hJne : J.Nonempty := card_pos.mp (by omega)
  have hprop := (hmin.booleanFiber_properties hB hpriv).2.1 J hJne
  have h𝒮_card : #𝒮 = q := by rw [show q = fiberResCard ℱ x J from rfl, fiberResCard_def,
    card_erase_of_mem hprop.1]
  have hq_le_N : q ≤ N := hmin.fiberResCard_le_card_inter_nonprivateSet hB hpriv hJ
  have hdisj := hmin.pairwiseDisjoint_coverSpan_sdiff_of_card_eq_two hB hpriv hJ
  have hbi_sub : 𝒮.biUnion (fun A ↦ coverSpan B J \ A) ⊆ coverSpan B J ∩ R₀ :=
    biUnion_subset.mpr fun A hA ↦ subset_inter sdiff_subset
      (coverSpan_sdiff_subset_nonprivateSet hmin hB hpriv hJne (erase_subset _ _ hA))
  have hsdiff_sum_le : ∑ A ∈ 𝒮, #(coverSpan B J \ A) ≤ N := by
    rw [← card_biUnion hdisj]
    exact card_le_card hbi_sub
  have hper_set : ∀ A ∈ 𝒮, #(A ∩ R₀) + #(coverSpan B J \ A) = N := fun A hA ↦ by
    have hAF : A ∈ boolFiber ℱ x J := erase_subset _ _ hA
    have hAS : A ⊆ coverSpan B J := hprop.2 A hAF
    have hAR_sub : A ∩ R₀ ⊆ coverSpan B J ∩ R₀ := inter_subset_inter hAS Subset.rfl
    have hsdiff_eq : (coverSpan B J ∩ R₀) \ (A ∩ R₀) = coverSpan B J \ A := by
      ext u
      simp only [mem_sdiff, mem_inter]
      refine ⟨fun ⟨⟨huS, huR⟩, hnot⟩ ↦ ⟨huS, fun huA ↦ hnot ⟨huA, huR⟩⟩,
        fun ⟨huS, huA⟩ ↦ ⟨⟨huS, coverSpan_sdiff_subset_nonprivateSet hmin hB hpriv hJne hAF
          (mem_sdiff.mpr ⟨huS, huA⟩)⟩, fun h ↦ huA h.1⟩⟩
    rw [← hsdiff_eq, add_comm, card_sdiff_add_card_eq_card hAR_sub]
  have hsum_eq : ∑ A ∈ 𝒮, #(A ∩ R₀) + ∑ A ∈ 𝒮, #(coverSpan B J \ A) = q * N := by
    rw [← sum_add_distrib, sum_congr rfl hper_set, sum_const, h𝒮_card, smul_eq_mul]
  have hmul : q * (q - 1) + N ≤ q * N := by
    calc
      q * (q - 1) + N = (q - 1) * q + N := by ring
      _ ≤ (q - 1) * N + N := Nat.add_le_add_right (Nat.mul_le_mul_left _ hq_le_N) N
      _ = q * N := by
        calc
          (q - 1) * N + N = (q - 1) * N + 1 * N := by rw [one_mul]
          _ = ((q - 1) + 1) * N := (Nat.add_mul _ _ _).symm
          _ = q * N := by rw [Nat.sub_add_cancel hq1]
  change q * (q - 1) ≤ ∑ A ∈ 𝒮, #(A ∩ R₀)
  omega

/-- For `u ∈ R₀`, two-support residual members yield
`P ≤ e(u) + γ_s (R - 1) + (10 - γ_s)`, where `γ_s = choose (5 - |σ(u)|) 2`. -/
theorem IsMinimalCounterexample.twoSupportResCount_le_resFreq_add {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ) {B : Fin 5 → Finset α} {x : Fin 5 → α}
    (hB : ∀ i, B i ∈ ℱ) (hpriv : ∀ i j, x i ∈ B j ↔ j = i)
    {u : α} (hu : u ∈ nonprivateSet ℱ (univ.image x)) :
    twoSupportResCount ℱ x ≤ resFreq ℱ B u +
      Nat.choose (5 - #(basisSupport B u)) 2 * (#(nonprivateSet ℱ (univ.image x)) - 1) +
        (10 - Nat.choose (5 - #(basisSupport B u)) 2) := by
  let R₀ := nonprivateSet ℱ (univ.image x)
  let TwoSets := (univ : Finset (Finset (Fin 5))).filter (fun J ↦ #J = 2)
  let DisjSets := TwoSets.filter (fun J ↦ Disjoint J (basisSupport B u))
  let InterSets := TwoSets.filter (fun J ↦ ¬ Disjoint J (basisSupport B u))
  have hDisj_eq : DisjSets = (univ \ basisSupport B u).powersetCard 2 := by
    ext J
    simp only [DisjSets, TwoSets, mem_filter, mem_univ, true_and, mem_powersetCard, subset_sdiff]
    exact ⟨fun ⟨hJ2, hdisj⟩ ↦ ⟨⟨subset_univ J, hdisj⟩, hJ2⟩,
      fun ⟨⟨_, hdisj⟩, hJ2⟩ ↦ ⟨hJ2, hdisj⟩⟩
  have hTwo_eq : TwoSets = (univ : Finset (Fin 5)).powersetCard 2 := by
    ext J
    simp only [TwoSets, mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
  have hDisj_card : #DisjSets = Nat.choose (5 - #(basisSupport B u)) 2 := by
    rw [hDisj_eq, card_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ,
      Fintype.card_fin]
  have hTwo_card : #TwoSets = 10 := by
    rw [hTwo_eq, card_powersetCard, card_univ, Fintype.card_fin]
    decide
  have hpart_sets : DisjSets ∪ InterSets = TwoSets := filter_union_filter_not_eq _ _
  have hdisj_sets : Disjoint DisjSets InterSets := disjoint_filter_filter_not _ _ _
  have hInter_card : #InterSets = 10 - Nat.choose (5 - #(basisSupport B u)) 2 := by
    have hsum := card_union_of_disjoint hdisj_sets
    rw [hpart_sets, hTwo_card, hDisj_card] at hsum
    omega
  let twoRes := (resMembers ℱ B).filter (fun A ↦ #(privSupport x A) = 2)
  have htwoRes_part :
      twoRes = TwoSets.biUnion (fun J ↦ (boolFiber ℱ x J).erase (coverSpan B J)) := by
    ext A
    simp only [twoRes, mem_filter, mem_biUnion, TwoSets, mem_univ, true_and, mem_erase,
      mem_boolFiber_iff]
    constructor
    · rintro ⟨hA, h2⟩
      have hJne : (privSupport x A).Nonempty := card_pos.mp (by omega)
      have hA' : A ∈ (resMembers ℱ B).filter (fun Z ↦ privSupport x Z = privSupport x A) :=
        mem_filter.mpr ⟨hA, rfl⟩
      rw [filter_resMembers_privSupport_eq hpriv hJne, mem_erase, mem_boolFiber_iff] at hA'
      exact ⟨privSupport x A, h2, hA'⟩
    · rintro ⟨J, hJ2, hne, hAF, hAJ⟩
      have hJne : J.Nonempty := card_pos.mp (by omega)
      have hA' : A ∈ (boolFiber ℱ x J).erase (coverSpan B J) :=
        mem_erase.mpr ⟨hne, mem_boolFiber_iff.mpr ⟨hAF, hAJ⟩⟩
      rw [← filter_resMembers_privSupport_eq hpriv hJne, mem_filter] at hA'
      exact ⟨hA'.1, hAJ ▸ hJ2⟩
  have hbi_disj : (TwoSets : Set (Finset (Fin 5))).PairwiseDisjoint
      (fun J ↦ (boolFiber ℱ x J).erase (coverSpan B J)) := fun _ _ _ _ hIJ ↦
    (boolFiber_disjoint_of_ne ℱ x hIJ).mono (erase_subset _ _) (erase_subset _ _)
  have hnotMem_part : twoRes.filter (u ∉ ·) =
      TwoSets.biUnion (fun J ↦ ((boolFiber ℱ x J).erase (coverSpan B J)).filter (u ∉ ·)) := by
    rw [htwoRes_part, filter_biUnion]
  have hnotMem_disj : (TwoSets : Set (Finset (Fin 5))).PairwiseDisjoint
      (fun J ↦ ((boolFiber ℱ x J).erase (coverSpan B J)).filter (u ∉ ·)) :=
    fun I hI J hJ hIJ ↦ (hbi_disj hI hJ hIJ).mono (filter_subset _ _) (filter_subset _ _)
  have hnotMem_card : #(twoRes.filter (u ∉ ·)) =
      ∑ J ∈ TwoSets, #(((boolFiber ℱ x J).erase (coverSpan B J)).filter (u ∉ ·)) := by
    rw [hnotMem_part, card_biUnion hnotMem_disj]
  have hsplit_sum :
      ∑ J ∈ TwoSets, #(((boolFiber ℱ x J).erase (coverSpan B J)).filter (u ∉ ·)) =
        ∑ J ∈ DisjSets, #(((boolFiber ℱ x J).erase (coverSpan B J)).filter (u ∉ ·)) +
          ∑ J ∈ InterSets, #(((boolFiber ℱ x J).erase (coverSpan B J)).filter (u ∉ ·)) := by
    rw [← hpart_sets, sum_union hdisj_sets]
  have hdisj_ub :
      ∑ J ∈ DisjSets, #(((boolFiber ℱ x J).erase (coverSpan B J)).filter (u ∉ ·)) ≤
        #DisjSets * (#R₀ - 1) := by
    calc
      ∑ J ∈ DisjSets, #(((boolFiber ℱ x J).erase (coverSpan B J)).filter (u ∉ ·))
          ≤ ∑ J ∈ DisjSets, fiberResCard ℱ x J := by
        refine sum_le_sum fun J hJ ↦ ?_
        have hJ2 : #J = 2 := (mem_filter.mp (mem_filter.mp hJ).1).2
        have hJne : J.Nonempty := card_pos.mp (by omega)
        have hcov := ((hmin.booleanFiber_properties hB hpriv).2.1 J hJne).1
        calc
          #(((boolFiber ℱ x J).erase (coverSpan B J)).filter (u ∉ ·))
              ≤ #((boolFiber ℱ x J).erase (coverSpan B J)) := card_le_card (filter_subset _ _)
          _ = fiberResCard ℱ x J := by rw [fiberResCard_def, card_erase_of_mem hcov]
      _ ≤ ∑ _ ∈ DisjSets, (#R₀ - 1) := by
        refine sum_le_sum fun J hJ ↦ ?_
        have hJ2 : #J = 2 := (mem_filter.mp (mem_filter.mp hJ).1).2
        have hdisjJ : Disjoint J (basisSupport B u) := (mem_filter.mp hJ).2
        have huS : u ∉ coverSpan B J := fun huS ↦ by
          rcases mem_coverSpan_iff.mp huS with ⟨i, hiJ, hui⟩
          exact disjoint_left.mp hdisjJ hiJ (mem_basisSupport_iff.mpr hui)
        exact hmin.fiberResCard_le_card_nonprivateSet_sub_one hB hpriv hJ2 hu huS
      _ = #DisjSets * (#R₀ - 1) := by rw [sum_const, smul_eq_mul]
  have hinter_ub :
      ∑ J ∈ InterSets, #(((boolFiber ℱ x J).erase (coverSpan B J)).filter (u ∉ ·)) ≤
        #InterSets := by
    calc
      ∑ J ∈ InterSets, #(((boolFiber ℱ x J).erase (coverSpan B J)).filter (u ∉ ·))
          ≤ ∑ _ ∈ InterSets, 1 := by
        refine sum_le_sum fun J hJ ↦ ?_
        have hJ2 : #J = 2 := (mem_filter.mp (mem_filter.mp hJ).1).2
        have hndisj : ¬ Disjoint J (basisSupport B u) := (mem_filter.mp hJ).2
        rw [not_disjoint_iff] at hndisj
        rcases hndisj with ⟨i, hiJ, hiu⟩
        have huS : u ∈ coverSpan B J :=
          mem_coverSpan_iff.mpr ⟨i, hiJ, mem_basisSupport_iff.mp hiu⟩
        exact hmin.card_filter_notMem_boolFiber_erase_le_one hB hpriv hJ2 huS
      _ = #InterSets := by rw [sum_const, smul_eq_mul, mul_one]
  have hmem_le_resFreq : #(twoRes.filter (u ∈ ·)) ≤ resFreq ℱ B u := by
    rw [resFreq_def]
    exact card_le_card (filter_subset_filter _ (filter_subset _ _))
  have hP_split : twoSupportResCount ℱ x = #(twoRes.filter (u ∈ ·)) + #(twoRes.filter (u ∉ ·)) := by
    rw [hmin.twoSupportResCount_eq_card_filter hB hpriv]
    exact (card_filter_add_card_filter_not (s := twoRes) (p := fun A ↦ u ∈ A)).symm
  rw [hDisj_card] at hdisj_ub
  rw [hInter_card] at hinter_ub
  change twoSupportResCount ℱ x ≤ resFreq ℱ B u +
    Nat.choose (5 - #(basisSupport B u)) 2 * (#R₀ - 1) +
      (10 - Nat.choose (5 - #(basisSupport B u)) 2)
  omega

/-- **Lemma 7.6 (part 1)**: every nonprivate coordinate `u ∈ R₀` belongs to exactly two basis
sets (`|σ(u)| = 2`). -/
theorem IsMinimalCounterexample.card_basisSupport_eq_two {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ) {B : Fin 5 → Finset α} {x : Fin 5 → α}
    (hB : ∀ i, B i ∈ ℱ) (hxK : ∀ i, x i ∈ criticalSet ℱ) (hpriv : ∀ i j, x i ∈ B j ↔ j = i)
    {u : α} (hu : u ∈ nonprivateSet ℱ (univ.image x)) :
    #(basisSupport B u) = 2 := by
  have hs_ge2 : 2 ≤ #(basisSupport B u) := hmin.two_le_card_basisSupport hB hxK hpriv hu
  have hs_le5 : #(basisSupport B u) ≤ 5 := by
    simpa [card_univ, Fintype.card_fin] using card_le_univ (basisSupport B u)
  have hP_lb := hmin.resDeg_add_two_mul_card_le_twoSupportResCount
    hB hxK hpriv
  have hP_ub := hmin.twoSupportResCount_le_resFreq_add hB hpriv hu
  have he_ub := hmin.resFreq_add_le_resDeg hB hxK hpriv hu
  have hR1 := hmin.one_le_card_nonprivateSet hB hpriv
  by_contra hne
  have hs_cases : #(basisSupport B u) = 3 ∨ #(basisSupport B u) = 4 ∨
      #(basisSupport B u) = 5 := by omega
  rcases hs_cases with hs | hs | hs
  · rw [hs] at hP_ub he_ub
    norm_num at hP_ub he_ub
    omega
  · rw [hs] at hP_ub he_ub
    norm_num at hP_ub he_ub
    omega
  · rw [hs] at hP_ub he_ub
    norm_num at hP_ub he_ub
    omega

/-- **Lemma 7.6 (part 2)**: there are at least seven nonprivate coordinates (`R ≥ 7`). -/
theorem IsMinimalCounterexample.seven_le_card_nonprivateSet {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ) {B : Fin 5 → Finset α} {x : Fin 5 → α}
    (hB : ∀ i, B i ∈ ℱ) (hxK : ∀ i, x i ∈ criticalSet ℱ) (hpriv : ∀ i j, x i ∈ B j ↔ j = i) :
    7 ≤ #(nonprivateSet ℱ (univ.image x)) := by
  have hR1 := hmin.one_le_card_nonprivateSet hB hpriv
  obtain ⟨u, hu⟩ := card_pos.mp hR1
  have hs2 := hmin.card_basisSupport_eq_two hB hxK hpriv hu
  have hP_lb := hmin.resDeg_add_two_mul_card_le_twoSupportResCount
    hB hxK hpriv
  have hP_ub := hmin.twoSupportResCount_le_resFreq_add hB hpriv hu
  have he_ub := hmin.resFreq_add_le_resDeg hB hxK hpriv hu
  rw [hs2] at hP_ub he_ub
  norm_num at hP_ub he_ub
  omega

end TwoSupportRigidity

end Papers.arxiv_2608_25147
