module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El'mira Yu. Kalimulina, "A gap theorem for
   non-trivial maximal intersecting families and an exact weighted asymptotic",
   arXiv:2607.16040, https://arxiv.org/abs/2607.16040v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16040.OneDefect

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Second Level: Gap Bound and Exact Classification

This module formalizes Theorem `\ref{thm:second}` of El'mira Yu. Kalimulina, *A gap theorem
for non-trivial maximal intersecting families and an exact weighted asymptotic*
(`arXiv:2607.16040`).

## Main declarations

- **Balls and layer-2 characterization**: `isMLS_akBall_three`, `isKernelFree_akBall_three`,
  `eq_oneDefect_or_akBall_of_layerCount_two_eq_sub_two`, `layerCount_two_oneDefect`,
  `layerCount_two_akBall_three`.
- **Second-level gap and classification (`thm:second`)**: `M_star_sub_secondGap_eq`,
  `Lambda_le_secondLevel_of_ne_oneFlipStar`, `Lambda_oneDefect_sub_two`, `Lambda_akBall_five`,
  `oneDefect_ne_oneFlipStar`, `akBall_five_ne_oneFlipStar`,
  `Lambda_eq_secondLevel_iff_of_five_le`, `Lambda_eq_secondLevel_iff_of_six_le`,
  `no_kernelFreeMLS_between_secondLevel_and_M_star`.
- **Pairwise distinctness and counts**: `oneDefect_secondLevel_inj`, `akBall_two_injOn`,
  `oneDefect_ne_akBall_five`, `card_secondLevel_oneDefect`, `card_secondLevel_five`,
  `card_secondLevel_of_six_le`.

## Source correspondence

- Section 5.2: `Lambda_le_secondLevel_of_ne_oneFlipStar`,
  `Lambda_eq_secondLevel_iff_of_five_le`, `Lambda_eq_secondLevel_iff_of_six_le`,
  `no_kernelFreeMLS_between_secondLevel_and_M_star`, `card_secondLevel_oneDefect`,
  `card_secondLevel_five`, `card_secondLevel_of_six_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_16040

open scoped Finset

/-! ### Second-Level Gap Theorem and Exact Classification -/

section SecondLevelGap

/-- Every ball `akBall n T 2` with `#T = 3` is an MLS on `Fin n`. -/
theorem isMLS_akBall_three {n : ℕ} {T : Finset (Fin n)} (hT : #T = 3) :
    IsMLS n (akBall n T 2) := by
  have hn : 1 ≤ n := by
    have : #T ≤ n := by simpa using T.card_le_univ
    omega
  rw [isMLS_iff_compl_all hn, mem_intFam_iff]
  refine ⟨⟨?_, fun S hS T' hT' hdisj ↦ ?_⟩, fun S ↦ ?_⟩
  · rw [mem_akBall_iff, Finset.empty_inter, Finset.card_empty]
    omega
  · rw [Finset.mem_coe, mem_akBall_iff] at hS hT'
    have hd : Disjoint (S ∩ T) (T' ∩ T) :=
      hdisj.mono Finset.inter_subset_left Finset.inter_subset_left
    have hsub : (S ∩ T) ∪ (T' ∩ T) ⊆ T :=
      Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd, hT] at hle
    omega
  · rw [mem_akBall_iff, mem_akBall_iff]
    have hsplit : #(S ∩ T) + #(Sᶜ ∩ T) = #T := by
      have hd : Disjoint (S ∩ T) (Sᶜ ∩ T) :=
        disjoint_compl_right.mono Finset.inter_subset_left Finset.inter_subset_left
      have hu : (S ∩ T) ∪ (Sᶜ ∩ T) = T := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
      rw [← Finset.card_union_of_disjoint hd, hu]
    rw [hT] at hsplit
    omega

/-- Every ball `akBall n T 2` with `#T = 3` is kernel-free. -/
theorem isKernelFree_akBall_three {n : ℕ} {T : Finset (Fin n)} (hT : #T = 3) :
    IsKernelFree n (akBall n T 2) := by
  rw [isKernelFree_iff_forall]
  intro i
  by_cases hi : i ∈ T
  · refine ⟨T.erase i, mem_akBall_iff.mpr ?_, Finset.notMem_erase i T⟩
    rw [Finset.inter_eq_left.mpr (Finset.erase_subset i T), Finset.card_erase_of_mem hi, hT]
  · refine ⟨T, mem_akBall_iff.mpr ?_, hi⟩
    rw [Finset.inter_self, hT]
    omega

/-- Second-level structural classification from layer 2: for $5 \le n$, any kernel-free MLS
with $f_2(M) = n - 2$ is either `oneDefect n a B` ($a \notin B$, $|B| = n - 2$) or (only at
$n = 5$) `akBall 5 T 2` ($|T| = 3$). -/
theorem eq_oneDefect_or_akBall_of_layerCount_two_eq_sub_two {n : ℕ} (hn : 5 ≤ n)
    {M : Finset (Finset (Fin n))} (hM : IsMLS n M) (hkf : IsKernelFree n M)
    (hf2 : layerCount n 2 M = n - 2) :
    (∃ (a : Fin n) (B : Finset (Fin n)), a ∉ B ∧ #B = n - 2 ∧ M = oneDefect n a B) ∨
      (n = 5 ∧ ∃ T : Finset (Fin n), #T = 3 ∧ M = akBall n T 2) := by
  let 𝒢 : Finset (Finset (Fin n)) := M.filter fun S ↦ #S = 2
  have hsz : ∀ S ∈ 𝒢, #S = 2 := fun S hS ↦ (Finset.mem_filter.mp hS).2
  have hint : (𝒢 : Set (Finset (Fin n))).Intersecting :=
    hM.intersecting.mono (Finset.filter_subset _ _)
  have h𝒢_card : #𝒢 = n - 2 := by rwa [← layerCount_def]
  rcases sized_two_intersecting_dichotomy (by omega) hsz hint with ⟨a, ha⟩ | ⟨T, hT, hsub⟩
  · left
    let star2 : Finset (Finset (Fin n)) := (Finset.univ.erase a).image ({a, ·})
    have h𝒢_sub : 𝒢 ⊆ star2 := subset_starTwo_of_forall_mem hsz ha
    have hdiff_card : #(star2 \ 𝒢) = 1 := by
      rw [Finset.card_sdiff_of_subset h𝒢_sub, card_starTwo, h𝒢_card]; omega
    obtain ⟨S₀, hS₀_mem⟩ := Finset.card_eq_one.mp hdiff_card
    have hS₀_sdiff : S₀ ∈ star2 \ 𝒢 := hS₀_mem ▸ Finset.mem_singleton_self S₀
    obtain ⟨c, hc, hS₀_eq⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hS₀_sdiff).1
    have hca : c ≠ a := (Finset.mem_erase.mp hc).1
    have hnot_c : ({a, c} : Finset (Fin n)) ∉ 𝒢 :=
      hS₀_eq ▸ (Finset.mem_sdiff.mp hS₀_sdiff).2
    let punc : Finset (Finset (Fin n)) := ({a, c}ᶜ : Finset (Fin n)).image ({a, ·})
    have hpunc_sub : 𝒢 ⊆ punc := fun S hS ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (h𝒢_sub hS)
      have hja : j ≠ a := (Finset.mem_erase.mp hj).1
      have hjc : j ≠ c := fun hEq ↦ hnot_c (hEq ▸ hS)
      exact Finset.mem_image.mpr ⟨j, Finset.mem_compl.mpr (by simp [hja, hjc]), rfl⟩
    have hpunc_card : #punc = n - 2 := by
      rw [Finset.card_image_of_injOn, Finset.card_compl, Finset.card_pair hca.symm,
        Fintype.card_fin]
      intro j₁ hj₁ j₂ hj₂ hEq
      have hj₁a : j₁ ≠ a := fun h ↦
        (Finset.mem_compl.mp (Finset.mem_coe.mp hj₁)) (h ▸ Finset.mem_insert_self a {c})
      have hEq' : ({a, j₁} : Finset (Fin n)) = {a, j₂} := hEq
      have hmem : j₁ ∈ ({a, j₂} : Finset (Fin n)) :=
        hEq' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j₁)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem.resolve_left hj₁a
    have h𝒢_eq : 𝒢 = punc := Finset.eq_of_subset_of_card_le hpunc_sub (by rw [hpunc_card, h𝒢_card])
    refine ⟨a, {a, c}ᶜ, by simp, by rw [Finset.card_compl, Finset.card_pair hca.symm,
      Fintype.card_fin], eq_oneDefect_of_filter_card_two_eq hn hM hkf hca.symm h𝒢_eq⟩
  · right
    have hle := Finset.card_le_card hsub
    rw [Finset.card_powersetCard, hT, show (3 : ℕ).choose 2 = 3 by decide, h𝒢_card] at hle
    have hn5 : n = 5 := by omega
    have h𝒢_eq : 𝒢 = T.powersetCard 2 :=
      Finset.eq_of_subset_of_card_le hsub
        (by rw [Finset.card_powersetCard, hT, show (3 : ℕ).choose 2 = 3 by decide, h𝒢_card, hn5])
    refine ⟨hn5, T, hT, ?_⟩
    have hM_sub : M ⊆ akBall n T 2 := by
      intro S hS
      rw [mem_akBall_iff]
      by_contra hlt
      have hle1 : #(S ∩ T) ≤ 1 := by omega
      have hdiff_card := Finset.card_sdiff_add_card_inter T S
      rw [Finset.inter_comm, hT] at hdiff_card
      have hge2 : 2 ≤ #(T \ S) := by omega
      obtain ⟨P, hP_sub, hP_card⟩ := Finset.exists_subset_card_eq hge2
      have hPM : P ∈ M := by
        have hPT : P ∈ T.powersetCard 2 :=
          Finset.mem_powersetCard.mpr ⟨hP_sub.trans Finset.sdiff_subset, hP_card⟩
        rw [← h𝒢_eq] at hPT
        exact (Finset.mem_filter.mp hPT).1
      exact hM.intersecting hS hPM (Finset.disjoint_left.mpr fun x hxS hxP ↦
        (Finset.mem_sdiff.mp (hP_sub hxP)).2 hxS)
    exact (hM.2 (akBall n T 2) (isMLS_akBall_three hT).mem_intFam hM_sub).symm

/-- Layer-$2$ count of `oneDefect n a B` when $a \notin B$ and $|B| = n - 2$ ($5 \le n$). -/
lemma layerCount_two_oneDefect {n : ℕ} (hn : 5 ≤ n) {a : Fin n} {B : Finset (Fin n)}
    (hiB : a ∉ B) (hB : #B = n - 2) :
    layerCount n 2 (oneDefect n a B) = n - 2 := by
  have hfilt : (oneDefect n a B).filter (fun S ↦ #S = 2) = B.image ({a, ·}) := by
    ext S
    simp only [Finset.mem_filter, mem_oneDefect_iff, Finset.mem_image]
    constructor
    · rintro ⟨⟨haS, b, hb⟩ | ⟨_, hBS⟩, hS2⟩
      · obtain ⟨hbS, hbB⟩ := Finset.mem_inter.mp hb
        have hba : b ≠ a := fun hEq ↦ hiB (hEq ▸ hbB)
        refine ⟨b, hbB, ?_⟩
        refine Finset.eq_of_subset_of_card_le
          (Finset.insert_subset_iff.mpr ⟨haS, Finset.singleton_subset_iff.mpr hbS⟩)
          (by rw [Finset.card_pair hba.symm, hS2])
      · have := Finset.card_le_card hBS
        omega
    · rintro ⟨b, hbB, rfl⟩
      have hba : b ≠ a := fun hEq ↦ hiB (hEq ▸ hbB)
      refine ⟨Or.inl ⟨Finset.mem_insert_self a {b},
        ⟨b, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self b), hbB⟩⟩⟩,
        Finset.card_pair hba.symm⟩
  rw [layerCount_def, hfilt, Finset.card_image_of_injOn, hB]
  intro b₁ hb₁ b₂ hb₂ hEq
  have hb₁a : b₁ ≠ a := fun h ↦ hiB (h ▸ Finset.mem_coe.mp hb₁)
  have hEq' : ({a, b₁} : Finset (Fin n)) = {a, b₂} := hEq
  have hmem : b₁ ∈ ({a, b₂} : Finset (Fin n)) :=
    hEq' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  exact hmem.resolve_left hb₁a

/-- Layer-$2$ count of `akBall n T 2` when $|T| = 3$. -/
lemma layerCount_two_akBall_three {n : ℕ} {T : Finset (Fin n)} (hT : #T = 3) :
    layerCount n 2 (akBall n T 2) = 3 := by
  have hfilt : (akBall n T 2).filter (fun S ↦ #S = 2) = T.powersetCard 2 := by
    ext S
    simp only [Finset.mem_filter, mem_akBall_iff, Finset.mem_powersetCard]
    constructor
    · rintro ⟨h2, hS2⟩
      have hST : S ∩ T = S := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      exact ⟨hST ▸ Finset.inter_subset_right, hS2⟩
    · rintro ⟨hST, hS2⟩
      rw [Finset.inter_eq_left.mpr hST]
      exact ⟨by omega, hS2⟩
  rw [layerCount_def, hfilt, Finset.card_powersetCard, hT]
  decide

private lemma layerCount_oneFlipStar_eq_choose {n k : ℕ} (hk2 : 2 ≤ k) (hk_lt : 2 * k < n)
    (a : Fin n) :
    layerCount n k (oneFlipStar n a) = (n - 1).choose (k - 1) := by
  have hfilt : (oneFlipStar n a).filter (fun S ↦ #S = k) =
      (Star n a).filter (fun S ↦ #S = k) := by
    ext S
    simp only [Finset.mem_filter, mem_oneFlipStar_iff, mem_star_iff]
    refine ⟨?_, fun ⟨haS, hkS⟩ ↦ ⟨Or.inr ⟨haS, fun hEq ↦ by
      have hc := congrArg Finset.card hEq
      rw [hkS, Finset.card_singleton] at hc; omega⟩, hkS⟩⟩
    rintro ⟨rfl | ⟨haS, _⟩, hkS⟩
    · rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin] at hkS
      omega
    · exact ⟨haS, hkS⟩
  rw [layerCount_def, hfilt, ← layerCount_def, layerCount_star (by omega : 1 ≤ k) a]

private lemma Lambda_B_oneFlipStar_sub_eq_sum {n B : ℕ} (hn : 5 ≤ n) (hB : 2 ≤ B)
    {M : Finset (Finset (Fin n))} (hM : IsMLS n M) (hkf : IsKernelFree n M) :
    (M_star_B n B : ℤ) - (Lambda_B n B M : ℤ) =
      ∑ k ∈ Finset.Ico 2 ((n + 1) / 2),
        (((n - 1).choose (k - 1) : ℤ) - (layerCount n k M : ℤ)) *
          ((B : ℤ) ^ (n - k) - (B : ℤ) ^ k) := by
  let a₀ : Fin n := ⟨0, by omega⟩
  have hOFS := Lambda_B_eq_profileBaseline_B_add_sum (n := n) (B := B) (by omega)
    (isMLS_oneFlipStar (by omega) a₀)
  have hMprof := Lambda_B_eq_profileBaseline_B_add_sum (n := n) (B := B) (by omega) hM
  rw [Lambda_B_oneFlipStar (by omega) a₀] at hOFS
  have hsplit : Finset.Ico 1 ((n + 1) / 2) = insert 1 (Finset.Ico 2 ((n + 1) / 2)) := by
    ext k; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp : 1 ∉ Finset.Ico 2 ((n + 1) / 2)),
    layerCount_one_of_isMLS_isKernelFree (isMLS_oneFlipStar (by omega) a₀)
      (isKernelFree_oneFlipStar (by omega) a₀),
    zero_mul, zero_add] at hOFS
  rw [hsplit, Finset.sum_insert (by simp : 1 ∉ Finset.Ico 2 ((n + 1) / 2)),
    layerCount_one_of_isMLS_isKernelFree hM hkf, zero_mul, zero_add] at hMprof
  have hOFS_z : (M_star_B n B : ℤ) = (profileBaseline_B n B : ℤ) +
      ∑ k ∈ Finset.Ico 2 ((n + 1) / 2),
        ((n - 1).choose (k - 1) : ℤ) * ((B : ℤ) ^ (n - k) - (B : ℤ) ^ k) := by
    have hsum_cast : (∑ k ∈ Finset.Ico 2 ((n + 1) / 2),
        layerCount n k (oneFlipStar n a₀) * (B ^ (n - k) - B ^ k) : ℕ) =
        ∑ k ∈ Finset.Ico 2 ((n + 1) / 2),
          (n - 1).choose (k - 1) * (B ^ (n - k) - B ^ k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_bd := Finset.mem_Ico.mp hk
      have hk2n : 2 * k < n := by have := Nat.mul_div_le (n + 1) 2; omega
      rw [layerCount_oneFlipStar_eq_choose hk_bd.1 hk2n a₀]
    rw [hsum_cast] at hOFS
    have hz := congrArg (Nat.cast : ℕ → ℤ) hOFS
    push_cast at hz
    rw [hz]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_bd := Finset.mem_Ico.mp hk
    have hpow : B ^ k ≤ B ^ (n - k) :=
      Nat.pow_le_pow_right (by omega : 1 ≤ B) (by omega)
    rw [Nat.cast_sub hpow]
    push_cast
    rfl
  have hM_z : (Lambda_B n B M : ℤ) = (profileBaseline_B n B : ℤ) +
      ∑ k ∈ Finset.Ico 2 ((n + 1) / 2),
        (layerCount n k M : ℤ) * ((B : ℤ) ^ (n - k) - (B : ℤ) ^ k) := by
    have hz := congrArg (Nat.cast : ℕ → ℤ) hMprof
    push_cast at hz
    rw [hz]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_bd := Finset.mem_Ico.mp hk
    have hpow : B ^ k ≤ B ^ (n - k) :=
      Nat.pow_le_pow_right (by omega : 1 ≤ B) (by omega)
    rw [Nat.cast_sub hpow]
    push_cast
    rfl
  rw [hOFS_z, hM_z]
  have hsub : ((profileBaseline_B n B : ℤ) + ∑ k ∈ Finset.Ico 2 ((n + 1) / 2),
        ((n - 1).choose (k - 1) : ℤ) * ((B : ℤ) ^ (n - k) - (B : ℤ) ^ k)) -
      ((profileBaseline_B n B : ℤ) + ∑ k ∈ Finset.Ico 2 ((n + 1) / 2),
        (layerCount n k M : ℤ) * ((B : ℤ) ^ (n - k) - (B : ℤ) ^ k)) =
      ∑ k ∈ Finset.Ico 2 ((n + 1) / 2),
        (((n - 1).choose (k - 1) : ℤ) - (layerCount n k M : ℤ)) *
          ((B : ℤ) ^ (n - k) - (B : ℤ) ^ k) := by
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  exact hsub

private lemma three_mul_two_pow_le_three_pow {n : ℕ} (hn : 4 ≤ n) :
    3 * 2 ^ (n - 2) ≤ 3 ^ (n - 1) := by
  rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
  exact Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (by decide) (n - 2))

private lemma two_pow_sub_four_le_M_star {n : ℕ} (hn : 4 ≤ n) :
    2 ^ (n - 2) - 4 ≤ M_star n := by
  have h1 := three_mul_two_pow_le_three_pow hn
  have h2 : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
  rw [M_star_eq]
  omega

/-- Closed form of the second-level value $M_n^* - (2^{n - 2} - 4) = 3^{n - 1} - 3 \cdot 2^{n - 2}
+ 6$ for $4 \le n$. -/
theorem M_star_sub_secondGap_eq {n : ℕ} (hn : 4 ≤ n) :
    M_star n - (2 ^ (n - 2) - 4) = 3 ^ (n - 1) - 3 * 2 ^ (n - 2) + 6 := by
  have h4 : 4 ≤ 2 ^ (n - 2) :=
    (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h3_1 := three_mul_two_pow_le_three_pow hn
  have h2_1 : 2 ^ (n - 1) ≤ 3 ^ (n - 1) := Nat.pow_le_pow_left (by decide) (n - 1)
  have h2split : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
  rw [M_star_eq]
  omega

/-- Second-level gap inequality: for $5 \le n$, every kernel-free MLS
other than the one-flip stars satisfies $\Lambda(M) \le M_n^* - (2^{n - 2} - 4)$. -/
theorem Lambda_le_secondLevel_of_ne_oneFlipStar {n : ℕ} (hn : 5 ≤ n)
    {M : Finset (Finset (Fin n))} (hM : IsMLS n M) (hkf : IsKernelFree n M)
    (hne : ∀ a : Fin n, M ≠ oneFlipStar n a) :
    Lambda n M ≤ M_star n - (2 ^ (n - 2) - 4) := by
  have hdiff : (M_star_B n 2 : ℤ) - (Lambda_B n 2 M : ℤ) =
      ∑ k ∈ Finset.Ico 2 ((n + 1) / 2),
        (((n - 1).choose (k - 1) : ℤ) - (layerCount n k M : ℤ)) *
          ((2 : ℤ) ^ (n - k) - (2 : ℤ) ^ k) := by
    simpa using Lambda_B_oneFlipStar_sub_eq_sum hn (by decide : 2 ≤ 2) hM hkf
  have hnonneg : ∀ k ∈ Finset.Ico 2 ((n + 1) / 2),
      0 ≤ (((n - 1).choose (k - 1) : ℤ) - (layerCount n k M : ℤ)) *
        ((2 : ℤ) ^ (n - k) - (2 : ℤ) ^ k) := fun k hk ↦ by
    have hk_bd := Finset.mem_Ico.mp hk
    have hk2n : 2 * k < n := by have := Nat.mul_div_le (n + 1) 2; omega
    have hekr := layerCount_le_choose_pred_of_intersecting (by omega) hk2n.le hM.mem_intFam
    have hpow : (2 : ℤ) ^ k ≤ (2 : ℤ) ^ (n - k) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
    exact mul_nonneg (by exact_mod_cast sub_nonneg.mpr (Nat.cast_le.mpr hekr :
      (layerCount n k M : ℤ) ≤ (n - 1).choose (k - 1))) (sub_nonneg.mpr hpow)
  have h2 : 2 ∈ Finset.Ico 2 ((n + 1) / 2) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  have hsingle := Finset.single_le_sum hnonneg h2
  have hf2 := layerCount_two_le_sub_two_of_ne_oneFlipStar hn hM hkf hne
  have hf2_z : (1 : ℤ) ≤ ((n - 1).choose (2 - 1) : ℤ) - (layerCount n 2 M : ℤ) := by
    rw [show 2 - 1 = 1 by rfl, Nat.choose_one_right]
    omega
  have hc2_pos : (0 : ℤ) ≤ (2 : ℤ) ^ (n - 2) - 4 := by
    have h4 : 4 ≤ 2 ^ (n - 2) :=
      (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have h4z : (4 : ℤ) ≤ (2 : ℤ) ^ (n - 2) := by exact_mod_cast h4
    linarith
  have hge_gap : (2 : ℤ) ^ (n - 2) - 4 ≤ (M_star n : ℤ) - (Lambda n M : ℤ) := by
    calc (2 : ℤ) ^ (n - 2) - 4 = 1 * ((2 : ℤ) ^ (n - 2) - (2 : ℤ) ^ 2) := by norm_num
      _ ≤ (((n - 1).choose (2 - 1) : ℤ) - (layerCount n 2 M : ℤ)) *
            ((2 : ℤ) ^ (n - 2) - (2 : ℤ) ^ 2) := mul_le_mul_of_nonneg_right hf2_z hc2_pos
      _ ≤ (M_star_B n 2 : ℤ) - (Lambda_B n 2 M : ℤ) := hsingle.trans hdiff.symm.le
      _ = (M_star n : ℤ) - (Lambda n M : ℤ) := rfl
  have h4 : 4 ≤ 2 ^ (n - 2) :=
    (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hgap_nat : 2 ^ (n - 2) - 4 ≤ M_star n := two_pow_sub_four_le_M_star (by omega)
  zify [hgap_nat, h4]
  linarith

/-- Exact computation of `mu_p` on `akBall 5 T 2` for $|T| = 3$. -/
lemma mu_p_akBall_five {T : Finset (Fin 5)} (hT : #T = 3) (p : ℝ) :
    mu_p 5 p (akBall 5 T 2) = p - p * (1 - p) ^ 3 + (1 - p) * p ^ 3 := by
  have hM := isMLS_akBall_three hT
  have hkf := isKernelFree_akBall_three hT
  have hdiff := mu_p_oneFlipStar_sub_mu_p_of_isMLS (n := 5) (by decide) p hM hkf 0
  rw [show (5 + 1) / 2 = 3 by decide, show Finset.Ico 2 3 = {2} by decide, Finset.sum_singleton,
    show 2 - 1 = 1 by rfl, Nat.choose_one_right, show 5 - 1 = 4 by rfl,
    layerCount_two_akBall_three hT, Nat.cast_ofNat, gainFn_def,
    show 5 - 2 = 3 by rfl, mu_p_oneFlipStar (n := 5) (by decide) p 0] at hdiff
  norm_num at hdiff
  linarith

/-- Exact $\Lambda$-value of `oneDefect n a B` when $a \notin B$ and $|B| = n - 2$ ($4 \le n$). -/
lemma Lambda_oneDefect_sub_two {n : ℕ} (hn : 4 ≤ n) {a : Fin n} {B : Finset (Fin n)}
    (hiB : a ∉ B) (hB : #B = n - 2) :
    Lambda n (oneDefect n a B) = M_star n - (2 ^ (n - 2) - 4) := by
  have hreal : (Lambda n (oneDefect n a B) : ℝ) = (M_star n - (2 ^ (n - 2) - 4) : ℕ) := by
    rw [Lambda_eq_cast_mul_mu_p, mu_p_oneDefect hiB, hB]
    have hgap_nat : 2 ^ (n - 2) - 4 ≤ M_star n := two_pow_sub_four_le_M_star hn
    rw [M_star_sub_secondGap_eq hn]
    have h3_1 := three_mul_two_pow_le_three_pow hn
    rw [Nat.cast_add, Nat.cast_sub h3_1]
    push_cast
    have h13 : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
    have h3n : (3 : ℝ) ^ n = 3 * 3 ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have h3n2 : (3 : ℝ) ^ n = (3 : ℝ) ^ (n - 2) * 9 := by
      have hpow : (3 : ℝ) ^ n = (3 : ℝ) ^ ((n - 2) + 2) := by rw [Nat.sub_add_cancel (by omega)]
      rw [hpow, pow_add]; norm_num
    have hdiv2 : (2 / 3 : ℝ) ^ (n - 2) * (3 : ℝ) ^ n = 9 * 2 ^ (n - 2) := by
      rw [h3n2, div_pow]
      have h3nz : (3 : ℝ) ^ (n - 2) ≠ 0 := by positivity
      field_simp
    have hdiv1 : (1 / 3 : ℝ) ^ (n - 2) * (3 : ℝ) ^ n = 9 := by
      rw [h3n2, div_pow, one_pow]
      have h3nz : (3 : ℝ) ^ (n - 2) ≠ 0 := by positivity
      field_simp
    rw [h13]
    calc (3 : ℝ) ^ n * (1 / 3 - 1 / 3 * (2 / 3) ^ (n - 2) + 2 / 3 * (1 / 3) ^ (n - 2))
        = (3 : ℝ) ^ n / 3 - (2 / 3 : ℝ) ^ (n - 2) * (3 : ℝ) ^ n / 3 +
            2 * ((1 / 3 : ℝ) ^ (n - 2) * (3 : ℝ) ^ n) / 3 := by ring
      _ = 3 ^ (n - 1) - 3 * 2 ^ (n - 2) + 6 := by
          rw [hdiv2, hdiv1, h3n]; ring
  exact Nat.cast_injective hreal

/-- Exact $\Lambda$-value of `akBall 5 T 2` for $|T| = 3$: $\Lambda(\mathcal{A}_T) = 63$. -/
lemma Lambda_akBall_five {T : Finset (Fin 5)} (hT : #T = 3) :
    Lambda 5 (akBall 5 T 2) = M_star 5 - (2 ^ (5 - 2) - 4) := by
  have hreal : (Lambda 5 (akBall 5 T 2) : ℝ) = ((M_star 5 - (2 ^ (5 - 2) - 4) : ℕ) : ℝ) := by
    rw [Lambda_eq_cast_mul_mu_p, mu_p_akBall_five hT, M_star_eq]
    norm_num
  exact Nat.cast_injective hreal

/-- A one-defect system `oneDefect n a B` ($a \notin B$, $|B| = n - 2$, $5 \le n$) is never equal
to a one-flip star `oneFlipStar n x`. -/
lemma oneDefect_ne_oneFlipStar {n : ℕ} (hn : 5 ≤ n) {a : Fin n} {B : Finset (Fin n)}
    (hiB : a ∉ B) (hB : #B = n - 2) (x : Fin n) :
    oneDefect n a B ≠ oneFlipStar n x := by
  intro hEq
  have hcard := congrArg (layerCount n 2) hEq
  rw [layerCount_two_oneDefect hn hiB hB,
    layerCount_oneFlipStar_eq_choose (by decide) (by omega) x, Nat.choose_one_right] at hcard
  omega

/-- A ball `akBall 5 T 2` ($|T| = 3$) is never equal to a one-flip star `oneFlipStar 5 x`. -/
lemma akBall_five_ne_oneFlipStar {T : Finset (Fin 5)} (hT : #T = 3) (x : Fin 5) :
    akBall 5 T 2 ≠ oneFlipStar 5 x := by
  intro hEq
  have hcard := congrArg (layerCount 5 2) hEq
  rw [layerCount_two_akBall_three hT,
    layerCount_oneFlipStar_eq_choose (by decide) (by decide) x, Nat.choose_one_right] at hcard
  omega

/-- Exact equality classification for the second level: for $5 \le n$,
a non-extremal kernel-free MLS attains $M_n^* - (2^{n - 2} - 4)$ iff it is `oneDefect n a B`
($a \notin B$, $|B| = n - 2$) or ($n = 5$ and) `akBall n T 2` ($|T| = 3$). -/
theorem Lambda_eq_secondLevel_iff_of_five_le {n : ℕ} (hn : 5 ≤ n)
    {M : Finset (Finset (Fin n))} :
    (IsMLS n M ∧ IsKernelFree n M ∧ (∀ a : Fin n, M ≠ oneFlipStar n a) ∧
        Lambda n M = M_star n - (2 ^ (n - 2) - 4)) ↔
      (∃ (a : Fin n) (B : Finset (Fin n)), a ∉ B ∧ #B = n - 2 ∧ M = oneDefect n a B) ∨
        (n = 5 ∧ ∃ T : Finset (Fin n), #T = 3 ∧ M = akBall n T 2) := by
  constructor
  · rintro ⟨hM, hkf, hne, hLam⟩
    have hdiff : (M_star_B n 2 : ℤ) - (Lambda_B n 2 M : ℤ) =
        ∑ k ∈ Finset.Ico 2 ((n + 1) / 2),
          (((n - 1).choose (k - 1) : ℤ) - (layerCount n k M : ℤ)) *
            ((2 : ℤ) ^ (n - k) - (2 : ℤ) ^ k) := by
      simpa using Lambda_B_oneFlipStar_sub_eq_sum hn (by decide : 2 ≤ 2) hM hkf
    have h4 : 4 ≤ 2 ^ (n - 2) :=
      (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hgap_nat : 2 ^ (n - 2) - 4 ≤ M_star n := two_pow_sub_four_le_M_star (by omega)
    have hlhs_eq : (M_star_B n 2 : ℤ) - (Lambda_B n 2 M : ℤ) = (2 : ℤ) ^ (n - 2) - 4 := by
      change (M_star n : ℤ) - (Lambda n M : ℤ) = (2 : ℤ) ^ (n - 2) - 4
      rw [hLam]
      zify [hgap_nat, h4]
      ring
    rw [hlhs_eq] at hdiff
    have hnonneg : ∀ k ∈ Finset.Ico 2 ((n + 1) / 2),
        0 ≤ (((n - 1).choose (k - 1) : ℤ) - (layerCount n k M : ℤ)) *
          ((2 : ℤ) ^ (n - k) - (2 : ℤ) ^ k) := fun k hk ↦ by
      have hk_bd := Finset.mem_Ico.mp hk
      have hk2n : 2 * k < n := by have := Nat.mul_div_le (n + 1) 2; omega
      have hekr := layerCount_le_choose_pred_of_intersecting (by omega) hk2n.le hM.mem_intFam
      have hpow : (2 : ℤ) ^ k ≤ (2 : ℤ) ^ (n - k) := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
      exact mul_nonneg (by exact_mod_cast sub_nonneg.mpr (Nat.cast_le.mpr hekr :
        (layerCount n k M : ℤ) ≤ (n - 1).choose (k - 1))) (sub_nonneg.mpr hpow)
    have h2 : 2 ∈ Finset.Ico 2 ((n + 1) / 2) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    have hsingle := Finset.single_le_sum hnonneg h2
    rw [← hdiff] at hsingle
    have hf2_le := layerCount_two_le_sub_two_of_ne_oneFlipStar hn hM hkf hne
    have hge_one : (1 : ℤ) ≤ ((n - 1).choose (2 - 1) : ℤ) - (layerCount n 2 M : ℤ) := by
      rw [show 2 - 1 = 1 by rfl, Nat.choose_one_right]; omega
    have hc2_pos : (0 : ℤ) < (2 : ℤ) ^ (n - 2) - 4 := by
      have h5_2 : 8 ≤ 2 ^ (n - 2) :=
        (by decide : 8 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right (by decide) (by omega))
      have h5_2z : (8 : ℤ) ≤ (2 : ℤ) ^ (n - 2) := by exact_mod_cast h5_2
      omega
    have hle_one : ((n - 1).choose (2 - 1) : ℤ) - (layerCount n 2 M : ℤ) ≤ 1 := by
      nlinarith
    have hf2 : layerCount n 2 M = n - 2 := by
      rw [show 2 - 1 = 1 by rfl, Nat.choose_one_right] at hge_one hle_one
      omega
    exact eq_oneDefect_or_akBall_of_layerCount_two_eq_sub_two hn hM hkf hf2
  · rintro (⟨a, B, hiB, hB, rfl⟩ | ⟨rfl, T, hT, rfl⟩)
    · refine ⟨isMLS_oneDefect (Finset.card_pos.mp (by omega)),
        isKernelFree_oneDefect hiB (by omega),
        oneDefect_ne_oneFlipStar hn hiB hB, Lambda_oneDefect_sub_two (by omega) hiB hB⟩
    · refine ⟨isMLS_akBall_three hT, isKernelFree_akBall_three hT, akBall_five_ne_oneFlipStar hT,
        Lambda_akBall_five hT⟩

/-- For $6 \le n$, only the one-defect systems attain the second level. -/
theorem Lambda_eq_secondLevel_iff_of_six_le {n : ℕ} (hn : 6 ≤ n)
    {M : Finset (Finset (Fin n))} :
    (IsMLS n M ∧ IsKernelFree n M ∧ (∀ a : Fin n, M ≠ oneFlipStar n a) ∧
        Lambda n M = M_star n - (2 ^ (n - 2) - 4)) ↔
      ∃ (a : Fin n) (B : Finset (Fin n)), a ∉ B ∧ #B = n - 2 ∧ M = oneDefect n a B := by
  rw [Lambda_eq_secondLevel_iff_of_five_le (by omega)]
  constructor
  · rintro (h | ⟨rfl, _⟩)
    · exact h
    · omega
  · exact Or.inl

/-- Spectral gap statement: for $5 \le n$, no kernel-free MLS has
$\Lambda$-value strictly between $M_n^* - (2^{n - 2} - 4)$ and $M_n^*$. -/
theorem no_kernelFreeMLS_between_secondLevel_and_M_star {n : ℕ} (hn : 5 ≤ n) :
    ¬ ∃ M : Finset (Finset (Fin n)), IsMLS n M ∧ IsKernelFree n M ∧
      M_star n - (2 ^ (n - 2) - 4) < Lambda n M ∧ Lambda n M < M_star n := by
  rintro ⟨M, hM, hkf, hgt, hlt⟩
  by_cases hstar : ∃ a : Fin n, M = oneFlipStar n a
  · obtain ⟨a, rfl⟩ := hstar
    rw [Lambda_oneFlipStar (by omega)] at hlt
    exact lt_irrefl _ hlt
  · push Not at hstar
    have hle := Lambda_le_secondLevel_of_ne_oneFlipStar hn hM hkf hstar
    omega

/-- Pairwise distinctness of the $n(n - 1)$ second-level one-defect systems for $5 \le n$. -/
theorem oneDefect_secondLevel_inj {n : ℕ} (hn : 5 ≤ n) {a₁ a₂ : Fin n}
    {B₁ B₂ : Finset (Fin n)} (hi₁ : a₁ ∉ B₁) (hB₁ : #B₁ = n - 2)
    (hi₂ : a₂ ∉ B₂) (hB₂ : #B₂ = n - 2)
    (hEq : oneDefect n a₁ B₁ = oneDefect n a₂ B₂) :
    a₁ = a₂ ∧ B₁ = B₂ := by
  have hfilt : (oneDefect n a₁ B₁).filter (fun S ↦ #S = 2) =
      (oneDefect n a₂ B₂).filter (fun S ↦ #S = 2) := congrArg _ hEq
  have h2_1 : ∀ S ∈ (oneDefect n a₁ B₁).filter (fun S ↦ #S = 2), a₁ ∈ S := by
    intro S hS
    rcases mem_oneDefect_iff.mp (Finset.mem_filter.mp hS).1 with ⟨ha, _⟩ | ⟨_, hsub⟩
    · exact ha
    · have := Finset.card_le_card hsub; rw [(Finset.mem_filter.mp hS).2, hB₁] at this; omega
  have h2_2 : ∀ S ∈ (oneDefect n a₂ B₂).filter (fun S ↦ #S = 2), a₂ ∈ S := by
    intro S hS
    rcases mem_oneDefect_iff.mp (Finset.mem_filter.mp hS).1 with ⟨ha, _⟩ | ⟨_, hsub⟩
    · exact ha
    · have := Finset.card_le_card hsub; rw [(Finset.mem_filter.mp hS).2, hB₂] at this; omega
  have ha_eq : a₁ = a₂ := by
    by_contra hne
    have hsub : B₁.erase a₂ ⊆ B₁ := Finset.erase_subset _ _
    have hcard : #(B₁.erase a₂) ≥ 2 := by
      by_cases hmem : a₂ ∈ B₁
      · rw [Finset.card_erase_of_mem hmem, hB₁]; omega
      · rw [Finset.erase_eq_of_notMem hmem, hB₁]; omega
    obtain ⟨b₁, hb₁, b₂, hb₂, hbne, hb1a2, hb2a2⟩ :
        ∃ b₁ ∈ B₁, ∃ b₂ ∈ B₁, b₁ ≠ b₂ ∧ b₁ ≠ a₂ ∧ b₂ ≠ a₂ := by
      obtain ⟨P, hP_sub, hP_card⟩ := Finset.exists_subset_card_eq hcard
      obtain ⟨b₁, b₂, hbne, rfl⟩ := Finset.card_eq_two.mp hP_card
      have hb1 := Finset.mem_erase.mp (hP_sub (Finset.mem_insert_self b₁ {b₂}))
      have hb2 :=
        Finset.mem_erase.mp (hP_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b₂)))
      exact ⟨b₁, hb1.2, b₂, hb2.2, hbne, hb1.1, hb2.1⟩
    have hp1 : ({a₁, b₁} : Finset (Fin n)) ∈ (oneDefect n a₁ B₁).filter (fun S ↦ #S = 2) := by
      refine Finset.mem_filter.mpr ⟨mem_oneDefect_iff.mpr (Or.inl ⟨Finset.mem_insert_self _ _,
        ⟨b₁, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
          hb₁⟩⟩⟩), Finset.card_pair (fun h ↦ hi₁ (h ▸ hb₁))⟩
    rw [hfilt] at hp1
    have ha2_in := h2_2 {a₁, b₁} hp1
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha2_in
    rcases ha2_in with h1 | h2
    · exact hne h1.symm
    · exact hb1a2 h2.symm
  subst ha_eq
  refine ⟨rfl, ?_⟩
  ext b
  have hmem_pair : ∀ (B : Finset (Fin n)), a₁ ∉ B → #B = n - 2 →
      (b ∈ B ↔ ({a₁, b} : Finset (Fin n)) ∈ (oneDefect n a₁ B).filter (fun S ↦ #S = 2)) := by
    intro B hiB hB
    constructor
    · intro hbB
      refine Finset.mem_filter.mpr ⟨mem_oneDefect_iff.mpr (Or.inl ⟨Finset.mem_insert_self _ _,
        ⟨b, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
          hbB⟩⟩⟩), Finset.card_pair (fun h ↦ hiB (h ▸ hbB))⟩
    · intro hmem
      rcases mem_oneDefect_iff.mp (Finset.mem_filter.mp hmem).1 with
        ⟨_, x, hx⟩ | ⟨ha_nmem, _⟩
      · obtain ⟨hxS, hxB⟩ := Finset.mem_inter.mp hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxS
        rcases hxS with rfl | rfl
        · exact False.elim (hiB hxB)
        · exact hxB
      · exact False.elim (ha_nmem (Finset.mem_insert_self a₁ {b}))
  rw [hmem_pair B₁ hi₁ hB₁, hfilt, ← hmem_pair B₂ hi₂ hB₂]

/-- Distinct $3$-element subsets yield distinct balls `akBall n T 2`. -/
theorem akBall_two_injOn {n : ℕ} :
    Set.InjOn (fun T : Finset (Fin n) ↦ akBall n T 2) {T : Finset (Fin n) | #T = 3} := by
  intro T₁ hT₁ T₂ hT₂ hEq
  change #T₁ = 3 at hT₁
  change #T₂ = 3 at hT₂
  have hfilt : (akBall n T₁ 2).filter (fun S ↦ #S = 2) =
      (akBall n T₂ 2).filter (fun S ↦ #S = 2) := congrArg _ hEq
  have hpow : ∀ {T : Finset (Fin n)}, #T = 3 →
      (akBall n T 2).filter (fun S ↦ #S = 2) = T.powersetCard 2 := fun {T} hT ↦ by
    ext S
    simp only [Finset.mem_filter, mem_akBall_iff, Finset.mem_powersetCard]
    constructor
    · rintro ⟨h2, hS2⟩
      have hST : S ∩ T = S := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      exact ⟨hST ▸ Finset.inter_subset_right, hS2⟩
    · rintro ⟨hST, hS2⟩
      rw [Finset.inter_eq_left.mpr hST]
      exact ⟨by omega, hS2⟩
  rw [hpow hT₁, hpow hT₂] at hfilt
  ext x
  have hmem_bi : ∀ {T : Finset (Fin n)}, #T = 3 →
      (x ∈ T ↔ ∃ P ∈ T.powersetCard 2, x ∈ P) := fun {T} hT ↦ by
    refine ⟨fun hx ↦ ?_, fun ⟨P, hP, hxP⟩ ↦ (Finset.mem_powersetCard.mp hP).1 hxP⟩
    have hcard : #(T.erase x) = 2 := by rw [Finset.card_erase_of_mem hx, hT]
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < #(T.erase x))
    have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
    have hyT : y ∈ T := (Finset.mem_erase.mp hy).2
    refine ⟨{x, y}, Finset.mem_powersetCard.mpr ⟨fun z hz ↦ ?_, Finset.card_pair hyx.symm⟩,
      Finset.mem_insert_self x {y}⟩
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hx
    · rw [Finset.mem_singleton.mp hz']; exact hyT
  rw [hmem_bi hT₁, hfilt, ← hmem_bi hT₂]

/-- At $n = 5$, no second-level one-defect system equals any Ahlswede--Khachatrian ball. -/
theorem oneDefect_ne_akBall_five {a : Fin 5} {B T : Finset (Fin 5)}
    (hB : #B = 3) (hT : #T = 3) :
    oneDefect 5 a B ≠ akBall 5 T 2 := by
  intro hEq
  have hfilt : (oneDefect 5 a B).filter (fun S ↦ #S = 2) =
      (akBall 5 T 2).filter (fun S ↦ #S = 2) := congrArg _ hEq
  have ha_all : ∀ P ∈ T.powersetCard 2, a ∈ P := fun P hP ↦ by
    have hP2 : P ∈ (akBall 5 T 2).filter (fun S ↦ #S = 2) := by
      refine Finset.mem_filter.mpr ⟨mem_akBall_iff.mpr ?_, (Finset.mem_powersetCard.mp hP).2⟩
      rw [Finset.inter_eq_left.mpr (Finset.mem_powersetCard.mp hP).1,
        (Finset.mem_powersetCard.mp hP).2]
    rw [← hfilt] at hP2
    rcases mem_oneDefect_iff.mp (Finset.mem_filter.mp hP2).1 with ⟨ha, _⟩ | ⟨_, hBP⟩
    · exact ha
    · have := Finset.card_le_card hBP; rw [(Finset.mem_filter.mp hP2).2, hB] at this; omega
  by_cases haT : a ∈ T
  · exact Finset.notMem_erase a T (ha_all (T.erase a) (Finset.mem_powersetCard.mpr
      ⟨Finset.erase_subset a T, by rw [Finset.card_erase_of_mem haT, hT]⟩))
  · obtain ⟨P, hP_sub, hP_card⟩ := Finset.exists_subset_card_eq (s := T) (n := 2) (by omega)
    exact haT (hP_sub (ha_all P (Finset.mem_powersetCard.mpr ⟨hP_sub, hP_card⟩)))

/-- Exact count of the $n(n - 1)$ second-level one-defect systems for $5 \le n$. -/
theorem card_secondLevel_oneDefect {n : ℕ} (hn : 5 ≤ n) :
    #((Finset.univ.filter fun p : Fin n × Finset (Fin n) ↦
        p.1 ∉ p.2 ∧ #p.2 = n - 2).image fun p ↦ oneDefect n p.1 p.2) = n * (n - 1) := by
  let S := Finset.univ.filter fun p : Fin n × Finset (Fin n) ↦ p.1 ∉ p.2 ∧ #p.2 = n - 2
  have hinj : (S : Set (Fin n × Finset (Fin n))).InjOn (fun p ↦ oneDefect n p.1 p.2) := by
    intro p₁ hp₁ p₂ hp₂ hEq
    have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2
    have ⟨ha, hb⟩ := oneDefect_secondLevel_inj hn h1.1 h1.2 h2.1 h2.2 hEq
    exact Prod.ext ha hb
  rw [Finset.card_image_of_injOn hinj]
  have hS_eq' : S = ((Finset.univ : Finset (Fin n)).sigma fun a ↦
      (Finset.univ.erase a).powersetCard (n - 2)).map
        ⟨fun x ↦ (x.1, x.2), fun _ _ h ↦ Sigma.ext (congrArg Prod.fst h)
          (heq_of_eq (congrArg Prod.snd h))⟩ := by
    ext ⟨a, B⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_sigma,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨haB, hB⟩
      refine ⟨⟨a, B⟩, ⟨fun x hx ↦ Finset.mem_erase.mpr
        ⟨fun (h : x = a) ↦ haB (h ▸ hx), Finset.mem_univ _⟩, hB⟩, rfl⟩
    · rintro ⟨⟨a', B'⟩, hmem, hEq⟩
      have hae : a' = a := congrArg Prod.fst hEq
      have hBe : B' = B := congrArg Prod.snd hEq
      subst hae hBe
      exact ⟨fun ha ↦ (Finset.mem_erase.mp (hmem.1 ha)).1 rfl, hmem.2⟩
  rw [hS_eq', Finset.card_map, Finset.card_sigma]
  have hterm : ∀ a : Fin n, #((Finset.univ.erase a).powersetCard (n - 2)) = n - 1 := fun a ↦ by
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin, ← Nat.choose_symm (by omega : n - 2 ≤ n - 1),
      show n - 1 - (n - 2) = 1 by omega, Nat.choose_one_right]
  rw [Finset.sum_congr rfl fun a _ ↦ hterm a, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- At $n = 5$, there are exactly $30$ second-level extremisers: $20$ one-defect systems and $10$
Ahlswede--Khachatrian balls. -/
theorem card_secondLevel_five :
    #((kernelFreeMLSFinset 5).filter fun M ↦
        (∀ a : Fin 5, M ≠ oneFlipStar 5 a) ∧ Lambda 5 M = M_star 5 - (2 ^ (5 - 2) - 4)) = 30 := by
  let S1 := (Finset.univ.filter fun p : Fin 5 × Finset (Fin 5) ↦
    p.1 ∉ p.2 ∧ #p.2 = 3).image fun p ↦ oneDefect 5 p.1 p.2
  let S2 := (Finset.univ.powersetCard 3).image fun T : Finset (Fin 5) ↦ akBall 5 T 2
  have hEq : (kernelFreeMLSFinset 5).filter (fun M ↦
        (∀ a : Fin 5, M ≠ oneFlipStar 5 a) ∧ Lambda 5 M = M_star 5 - (2 ^ (5 - 2) - 4)) =
      S1 ∪ S2 := by
    ext M
    simp only [Finset.mem_filter, mem_kernelFreeMLSFinset_iff, and_assoc, Finset.mem_union,
      S1, S2, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ, Prod.exists]
    rw [Lambda_eq_secondLevel_iff_of_five_le (by decide)]
    constructor
    · rintro (⟨a, B, hiB, hB, rfl⟩ | ⟨_, T, hT, rfl⟩)
      · left; exact ⟨a, B, hiB, hB, rfl⟩
      · right; exact ⟨T, hT, rfl⟩
    · rintro (⟨a, B, hiB, hB, rfl⟩ | ⟨T, hT, rfl⟩)
      · left; exact ⟨a, B, hiB, hB, rfl⟩
      · right; exact ⟨rfl, T, hT, rfl⟩
  have hdisj : Disjoint S1 S2 := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    obtain ⟨⟨a, B⟩, hAB, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨T, hT, hEqT⟩ := Finset.mem_image.mp h2
    have hAB' := (Finset.mem_filter.mp hAB).2
    exact oneDefect_ne_akBall_five hAB'.2 (Finset.mem_powersetCard.mp hT).2 hEqT.symm
  have hcard1 : #S1 = 20 := by
    simpa [S1] using card_secondLevel_oneDefect (n := 5) (by decide)
  have hcard2 : #S2 = 10 := by
    rw [Finset.card_image_of_injOn]
    · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide
    · intro T₁ hT₁ T₂ hT₂ hEqT
      exact akBall_two_injOn (Finset.mem_powersetCard.mp hT₁).2
        (Finset.mem_powersetCard.mp hT₂).2 hEqT
  rw [hEq, Finset.card_union_of_disjoint hdisj, hcard1, hcard2]

/-- For $6 \le n$, there are exactly $n(n - 1)$ second-level extremisers. -/
theorem card_secondLevel_of_six_le {n : ℕ} (hn : 6 ≤ n) :
    #((kernelFreeMLSFinset n).filter fun M ↦
        (∀ a : Fin n, M ≠ oneFlipStar n a) ∧ Lambda n M = M_star n - (2 ^ (n - 2) - 4)) =
      n * (n - 1) := by
  let S1 := (Finset.univ.filter fun p : Fin n × Finset (Fin n) ↦
    p.1 ∉ p.2 ∧ #p.2 = n - 2).image fun p ↦ oneDefect n p.1 p.2
  have hEq : (kernelFreeMLSFinset n).filter (fun M ↦
        (∀ a : Fin n, M ≠ oneFlipStar n a) ∧ Lambda n M = M_star n - (2 ^ (n - 2) - 4)) =
      S1 := by
    ext M
    simp only [Finset.mem_filter, mem_kernelFreeMLSFinset_iff, and_assoc, S1, Finset.mem_image,
      Finset.mem_univ, true_and, Prod.exists]
    rw [Lambda_eq_secondLevel_iff_of_six_le hn]
    exact ⟨fun ⟨a, B, hiB, hB, hM⟩ ↦ ⟨a, B, hiB, hB, hM.symm⟩,
      fun ⟨a, B, hiB, hB, hM⟩ ↦ ⟨a, B, hiB, hB, hM.symm⟩⟩
  rw [hEq]
  exact card_secondLevel_oneDefect (by omega)

end SecondLevelGap

end Papers.arxiv_2607_16040
