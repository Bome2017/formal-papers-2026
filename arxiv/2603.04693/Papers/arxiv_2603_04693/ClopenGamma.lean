module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Gao, Steve Jackson, "On regulated
   partitions", arXiv:2603.04693 (arXiv:2603.04693v1), https://arxiv.org/abs/2603.04693v1. Original
   paper copyright (c) 2026 Su Gao, Steve Jackson, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC BY
   4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2603_04693.ClopenRegulated

import Papers.arxiv_2603_04693.MinimalRn
import Mathlib.Tactic.Linarith

/-!
# Clopen $3 \cdot 2^{n-2}$-Regulated Partitions and 2D Borel Minimal Partitions

This module completes Section 6 and proves Theorem 1.1 (Part 1) of Su Gao and Steve Jackson,
*On regulated partitions* (`arXiv:2603.04693v1`). Starting from the non-crossing invariant
`divPartition_exists_noncrossing_of_all_boundary`, we prove the orthant-probe counting bounds,
deduce that `divPartition D` is `(3 * 2 ^ (n - 2))`-regulated for all `2 ≤ n`, derive the
general shift-closed existence theorem, and obtain Theorem `thm:gamma`, the exact regulation
numbers $\gamma_B(1) = \gamma_c(1) = 2$ and $\gamma_B(2) = \gamma_c(2) = 3$, and the existence
of a Borel nondegenerate minimal regulated partition for every free Borel $\mathbb{Z}^2$-action
on a Polish space. All results hold under standard Lean axioms.

## Main declarations

- Orthant-probe counting bounds:
  `Papers.arxiv_2603_04693.partitionNum_le_two_pow_sub_one_of_not_isBoundaryVec`,
  `Papers.arxiv_2603_04693.partitionNum_le_three_mul_two_pow_of_not_isCrossingAt`.
- Regulation bound for `divPartition` and general shift-closed existence:
  `Papers.arxiv_2603_04693.isGammaRegulatedAction_divPartition`,
  `Papers.arxiv_2603_04693.exists_shiftClosed_gamma_regulated`.
- Theorem `thm:gamma` and regulation numbers $\gamma_B(n), \gamma_c(n)$:
  `Papers.arxiv_2603_04693.exists_clopen_gamma_regulated`,
  `Papers.arxiv_2603_04693.exists_clopen_minimal_regulated_dim1`,
  `Papers.arxiv_2603_04693.add_one_le_gammaB`,
  `Papers.arxiv_2603_04693.gammaB_le_gammaC`,
  `Papers.arxiv_2603_04693.gammaC_le_three_mul_two_pow`,
  `Papers.arxiv_2603_04693.gammaB_le_three_mul_two_pow`,
  `Papers.arxiv_2603_04693.gammaB_one`,
  `Papers.arxiv_2603_04693.gammaC_one`,
  `Papers.arxiv_2603_04693.gammaB_two`,
  `Papers.arxiv_2603_04693.gammaC_two`.
- Theorem `thm:main1` (Part 1):
  `Papers.arxiv_2603_04693.exists_borel_minimal_regulated_dim2`.

## Source correspondence

- `RegulatedPartitions20260304.tex` (`arXiv:2603.04693v1`):
  - Section 6: `\label{thm:gamma}`, remark for $n = 1$, and concluding
    counting step after `\label{lem:crossing}`.
  - Section 1 (`\label{thm:main1}`, Part 1): existence of Borel minimal regulated partitions
    for free Borel $\mathbb{Z}^2$-actions on Polish spaces, and $\gamma_B(2) = \gamma_c(2) = 3$.
-/

public section

namespace Papers.arxiv_2603_04693

open BoxIntegral Set
open Combinatorics.Grid (GenIntRect)
open Descriptive (addFreePart)

/-! ### 1. Orthant-Probe Counting Bounds from Missing Boundary Vectors and Non-Crossing -/

section OrthantCounting

private lemma exists_probe_delta {n : ℕ} (F : Finset (Box (Fin n))) (y : Fin n → ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Q ∈ F, ∀ i : Fin n,
      (Q.lower i < y i → Q.lower i < y i - δ) ∧
      (y i < Q.upper i → y i + δ < Q.upper i) := by
  classical
  let gaps : Finset ℝ := (F ×ˢ (Finset.univ : Finset (Fin n))).biUnion fun p ↦
    (if p.1.lower p.2 < y p.2 then {y p.2 - p.1.lower p.2} else ∅) ∪
    (if y p.2 < p.1.upper p.2 then {p.1.upper p.2 - y p.2} else ∅)
  have hpos : ∀ r ∈ gaps, 0 < r := by
    intro r hr
    rcases Finset.mem_biUnion.mp hr with ⟨⟨Q, i⟩, _, hr'⟩
    rcases Finset.mem_union.mp hr' with h1 | h2
    · split_ifs at h1 with hlt
      · rw [Finset.mem_singleton.mp h1]; linarith
      · simp at h1
    · split_ifs at h2 with hlt
      · rw [Finset.mem_singleton.mp h2]; linarith
      · simp at h2
  let m : ℝ := if h : gaps.Nonempty then gaps.min' h else 1
  have hm_pos : 0 < m := by
    dsimp only [m]; split_ifs with h
    · exact hpos _ (Finset.min'_mem gaps h)
    · norm_num
  have hm_le : ∀ r ∈ gaps, m ≤ r := fun r hr ↦ by
    dsimp only [m]; split_ifs with h
    · exact Finset.min'_le gaps r hr
    · exact absurd ⟨r, hr⟩ h
  refine ⟨m / 2, by linarith, fun Q hQ i ↦ ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩⟩
  · have hmem : y i - Q.lower i ∈ gaps := Finset.mem_biUnion.mpr
      ⟨(Q, i), Finset.mem_product.mpr ⟨hQ, Finset.mem_univ i⟩,
       Finset.mem_union_left _ (by simp [hlt])⟩
    linarith [hm_le _ hmem]
  · have hmem : Q.upper i - y i ∈ gaps := Finset.mem_biUnion.mpr
      ⟨(Q, i), Finset.mem_product.mpr ⟨hQ, Finset.mem_univ i⟩,
       Finset.mem_union_right _ (by simp [hlt])⟩
    linarith [hm_le _ hmem]

private lemma card_filter_fix_one {n : ℕ} (c₀ : Fin n) (v : Bool) :
    (Finset.univ.filter fun σ : Fin n → Bool ↦ σ c₀ = v).card = 2 ^ (n - 1) := by
  classical
  let e : {σ : Fin n → Bool // σ c₀ = v} ≃ ({i : Fin n // i ≠ c₀} → Bool) :=
    { toFun := fun σ i ↦ σ.1 i.1
      invFun := fun f ↦ ⟨fun i ↦ if h : i = c₀ then v else f ⟨i, h⟩, by simp⟩
      left_inv := fun σ ↦ Subtype.ext <| funext fun i ↦ by
        by_cases h : i = c₀
        · subst h; simp [σ.2]
        · simp [h]
      right_inv := fun f ↦ funext fun ⟨i, hi⟩ ↦ by simp [hi] }
  have hsub : Fintype.card {σ : Fin n → Bool // σ c₀ = v} =
      (Finset.univ.filter fun σ : Fin n → Bool ↦ σ c₀ = v).card :=
    Fintype.card_subtype _
  have hdom : Fintype.card {i : Fin n // i ≠ c₀} = n - 1 := by
    rw [Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ i ≠ c₀) = Finset.univ.erase c₀ := by
      ext i; simp [Finset.mem_erase]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ, Fintype.card_fin]
  rw [← hsub, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, hdom]

private lemma card_filter_fix_two {n : ℕ} {c₁ c₂ : Fin n} (hne : c₁ ≠ c₂) (v₁ v₂ : Bool) :
    (Finset.univ.filter fun σ : Fin n → Bool ↦ σ c₁ = v₁ ∧ σ c₂ = v₂).card = 2 ^ (n - 2) := by
  classical
  let e : {σ : Fin n → Bool // σ c₁ = v₁ ∧ σ c₂ = v₂} ≃
      ({i : Fin n // i ≠ c₁ ∧ i ≠ c₂} → Bool) :=
    { toFun := fun σ i ↦ σ.1 i.1
      invFun := fun f ↦
        ⟨fun i ↦ if h1 : i = c₁ then v₁ else if h2 : i = c₂ then v₂ else f ⟨i, h1, h2⟩,
         ⟨by simp, by simp [hne.symm]⟩⟩
      left_inv := fun σ ↦ Subtype.ext <| funext fun i ↦ by
        by_cases h1 : i = c₁
        · subst h1; simp [σ.2.1]
        · by_cases h2 : i = c₂
          · subst h2; simp [h1, σ.2.2]
          · simp [h1, h2]
      right_inv := fun f ↦ funext fun ⟨i, h1, h2⟩ ↦ by simp [h1, h2] }
  have hsub : Fintype.card {σ : Fin n → Bool // σ c₁ = v₁ ∧ σ c₂ = v₂} =
      (Finset.univ.filter fun σ : Fin n → Bool ↦ σ c₁ = v₁ ∧ σ c₂ = v₂).card :=
    Fintype.card_subtype _
  have hdom : Fintype.card {i : Fin n // i ≠ c₁ ∧ i ≠ c₂} = n - 2 := by
    rw [Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ i ≠ c₁ ∧ i ≠ c₂) =
        (Finset.univ.erase c₁).erase c₂ := by
      ext i; simp [Finset.mem_erase, and_comm]
    rw [hfilt, Finset.card_erase_of_mem
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ c₂⟩),
      Finset.card_erase_of_mem (Finset.mem_univ c₁), Finset.card_univ, Fintype.card_fin]
    omega
  rw [← hsub, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, hdom]

/-- If coordinate `c₀` is not a boundary vector of `y` with respect to a regulated partition `P`,
then `partitionNum P y ≤ 2 ^ (n - 1)`. -/
theorem partitionNum_le_two_pow_sub_one_of_not_isBoundaryVec {n : ℕ}
    {P : Set (Box (Fin n))} (hP : IsRegulatedPartition P) (y : Fin n → ℝ)
    {c₀ : Fin n} (hnc : ¬ IsBoundaryVec P y c₀) :
    partitionNum P y ≤ 2 ^ (n - 1) := by
  classical
  rw [isRegulatedPartition_def, isRegulatedCover_def] at hP
  obtain ⟨d, hd⟩ := hP.1.1
  have hfin := (finite_and_ncard_le_two_pow_containingBoxes hd hP.2 y).1
  set F : Finset (Box (Fin n)) := hfin.toFinset
  have hcard : partitionNum P y = F.card := by
    rw [partitionNum_def, Set.ncard_eq_toFinset_card _ hfin]
  obtain ⟨δ, hδpos, hδ⟩ := exists_probe_delta F y
  let probe : (Fin n → Bool) → (Fin n → ℝ) := fun σ i ↦ y i + if σ i then δ else -δ
  let T : Finset (Fin n → Bool) := Finset.univ.filter fun σ ↦ σ c₀ = true
  let f : Box (Fin n) → (Fin n → Bool) := fun Q i ↦
    if i = c₀ then true else decide (y i < Q.upper i)
  have hf_mem : ∀ Q ∈ F, f Q ∈ T ∧ probe (f Q) ∈ Box.Ioo Q := by
    intro Q hQ
    have hQc : Q ∈ P ∧ y ∈ Box.Icc Q :=
      mem_containingBoxes_iff.mp ((Set.Finite.mem_toFinset hfin).mp hQ)
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [f]⟩, mem_boxIoo_iff.mpr fun i ↦ ?_⟩
    have hyi := mem_boxIcc_iff.mp hQc.2 i
    by_cases hi : i = c₀
    · subst hi
      have hbi : boundaryIncidence Q y i = 0 := by
        by_contra hne; exact hnc ((isBoundaryVec_def P y i).mpr ⟨Q, hQc.1, hQc.2, hne⟩)
      have hlt : y i < Q.upper i := lt_of_le_of_ne hyi.2 (boundaryIncidence_eq_zero_iff.mp hbi).2
      have hup := (hδ Q hQ i).2 hlt
      simp only [probe, f, ↓reduceIte]
      constructor <;> linarith
    · by_cases hlt : y i < Q.upper i
      · have hup := (hδ Q hQ i).2 hlt
        simp only [probe, f, hi, ↓reduceIte, decide_eq_true hlt]
        constructor <;> linarith
      · have hlo_lt : Q.lower i < y i := by linarith [Q.lower_lt_upper i]
        have hlo := (hδ Q hQ i).1 hlo_lt
        simp only [probe, f, hi, ↓reduceIte, decide_eq_false hlt, Bool.false_eq_true]
        constructor <;> linarith
  have hf_inj : Set.InjOn f (F : Set (Box (Fin n))) := by
    intro Q₁ hQ₁ Q₂ hQ₂ heq
    by_contra hne
    have h1 := (hf_mem Q₁ hQ₁).2
    have h2 := (hf_mem Q₂ hQ₂).2
    rw [heq] at h1
    exact Set.disjoint_left.mp
      (hP.2 (mem_containingBoxes_iff.mp ((Set.Finite.mem_toFinset hfin).mp hQ₁)).1
        (mem_containingBoxes_iff.mp ((Set.Finite.mem_toFinset hfin).mp hQ₂)).1 hne) h1 h2
  rw [hcard]
  calc F.card ≤ T.card := Finset.card_le_card_of_injOn f (fun Q hQ ↦ (hf_mem Q hQ).1) hf_inj
    _ = 2 ^ (n - 1) := card_filter_fix_one c₀ true

/-- If two distinct coordinates `c₁ ≠ c₂` do not cross at `y` with respect to a regulated
partition `P` (with `2 ≤ n`), then `partitionNum P y ≤ 3 * 2 ^ (n - 2)`. -/
theorem partitionNum_le_three_mul_two_pow_of_not_isCrossingAt {n : ℕ} (hn : 2 ≤ n)
    {P : Set (Box (Fin n))} (hP : IsRegulatedPartition P) (y : Fin n → ℝ)
    {c₁ c₂ : Fin n} (hne : c₁ ≠ c₂) (hnc : ¬ IsCrossingAt P y c₁ c₂) :
    partitionNum P y ≤ 3 * 2 ^ (n - 2) := by
  classical
  rw [isRegulatedPartition_def, isRegulatedCover_def] at hP
  obtain ⟨d, hd⟩ := hP.1.1
  have hfin := (finite_and_ncard_le_two_pow_containingBoxes hd hP.2 y).1
  set F : Finset (Box (Fin n)) := hfin.toFinset
  have hcard : partitionNum P y = F.card := by
    rw [partitionNum_def, Set.ncard_eq_toFinset_card _ hfin]
  obtain ⟨δ, hδpos, hδ⟩ := exists_probe_delta F y
  let probe : (Fin n → Bool) → (Fin n → ℝ) := fun σ i ↦ y i + if σ i then δ else -δ
  rw [isCrossingAt_def] at hnc
  have hside : ∃ b : Bool, ∀ Q ∈ F,
      (if b then y c₂ < Q.upper c₂ else Q.lower c₂ < y c₂) →
      boundaryIncidence Q y c₁ = 0 := by
    by_cases hneg : ∃ Q ∈ P, y ∈ Box.Icc Q ∧ boundaryIncidence Q y c₁ ≠ 0 ∧ Q.lower c₂ < y c₂
    · refine ⟨true, fun Q hQ hlt ↦ ?_⟩
      simp only [↓reduceIte] at hlt
      by_contra hne0
      have hQc := mem_containingBoxes_iff.mp ((Set.Finite.mem_toFinset hfin).mp hQ)
      exact hnc ⟨hneg, ⟨Q, hQc.1, hQc.2, hne0, hlt⟩⟩
    · refine ⟨false, fun Q hQ hlt ↦ ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte] at hlt
      by_contra hne0
      have hQc := mem_containingBoxes_iff.mp ((Set.Finite.mem_toFinset hfin).mp hQ)
      exact hneg ⟨Q, hQc.1, hQc.2, hne0, hlt⟩
  obtain ⟨b, hb⟩ := hside
  let T : Finset (Fin n → Bool) := Finset.univ.filter fun σ ↦ σ c₂ = !b ∨ σ c₁ = true
  let f : Box (Fin n) → (Fin n → Bool) := fun Q i ↦
    if i = c₂ then
      if (if b then Q.lower c₂ < y c₂ else y c₂ < Q.upper c₂) then !b else b
    else if i = c₁ then
      if (if b then Q.lower c₂ < y c₂ else y c₂ < Q.upper c₂) then
        decide (y c₁ < Q.upper c₁)
      else true
    else decide (y i < Q.upper i)
  have hf_mem : ∀ Q ∈ F, f Q ∈ T ∧ probe (f Q) ∈ Box.Ioo Q := by
    intro Q hQ
    have hQc : Q ∈ P ∧ y ∈ Box.Icc Q :=
      mem_containingBoxes_iff.mp ((Set.Finite.mem_toFinset hfin).mp hQ)
    have hcoord_def : ∀ i : Fin n,
        Q.lower i < y i + (if decide (y i < Q.upper i) then δ else -δ) ∧
        y i + (if decide (y i < Q.upper i) then δ else -δ) < Q.upper i := fun i ↦ by
      have hyi := mem_boxIcc_iff.mp hQc.2 i
      by_cases hlt : y i < Q.upper i
      · have hup := (hδ Q hQ i).2 hlt
        simp only [decide_eq_true hlt, ↓reduceIte]; constructor <;> linarith
      · have hlo_lt : Q.lower i < y i := by linarith [Q.lower_lt_upper i]
        have hlo := (hδ Q hQ i).1 hlo_lt
        simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]; constructor <;> linarith
    by_cases hother : (if b then Q.lower c₂ < y c₂ else y c₂ < Q.upper c₂)
    · refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (by simp [f, hother])⟩,
        mem_boxIoo_iff.mpr fun i ↦ ?_⟩
      by_cases hi2 : i = c₂
      · subst hi2
        have hy2 := mem_boxIcc_iff.mp hQc.2 i
        simp only [probe, f, hother, ↓reduceIte]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hother
          have hup := (hδ Q hQ i).2 hother
          simp only [Bool.not_false, ↓reduceIte]; constructor <;> linarith
        · simp only [↓reduceIte] at hother
          have hlo := (hδ Q hQ i).1 hother
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; constructor <;> linarith
      · by_cases hi1 : i = c₁
        · subst hi1
          simp only [probe, f, hi2, hother, ↓reduceIte]
          exact hcoord_def i
        · simp only [probe, f, hi2, hi1, ↓reduceIte]
          exact hcoord_def i
    · have hthis : (if b then y c₂ < Q.upper c₂ else Q.lower c₂ < y c₂) := by
        have hy2 := mem_boxIcc_iff.mp hQc.2 c₂
        have hlt2 := Q.lower_lt_upper c₂
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hother ⊢ <;> linarith
      have hbi1 : boundaryIncidence Q y c₁ = 0 := hb Q hQ hthis
      have hy1_lt : y c₁ < Q.upper c₁ :=
        lt_of_le_of_ne (mem_boxIcc_iff.mp hQc.2 c₁).2 (boundaryIncidence_eq_zero_iff.mp hbi1).2
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Or.inr (by simp only [f, hne, hother, ↓reduceIte])⟩, mem_boxIoo_iff.mpr fun i ↦ ?_⟩
      by_cases hi2 : i = c₂
      · subst hi2
        have hy2 := mem_boxIcc_iff.mp hQc.2 i
        simp only [probe, f, hother, ↓reduceIte]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hthis ⊢
          have hlo := (hδ Q hQ i).1 hthis; constructor <;> linarith
        · simp only [↓reduceIte] at hthis ⊢
          have hup := (hδ Q hQ i).2 hthis; constructor <;> linarith
      · by_cases hi1 : i = c₁
        · subst hi1
          have hy1 := mem_boxIcc_iff.mp hQc.2 i
          have hup := (hδ Q hQ i).2 hy1_lt
          simp only [probe, f, hi2, hother, ↓reduceIte]; constructor <;> linarith
        · simp only [probe, f, hi2, hi1, ↓reduceIte]
          exact hcoord_def i
  have hf_inj : Set.InjOn f (F : Set (Box (Fin n))) := by
    intro Q₁ hQ₁ Q₂ hQ₂ heq
    by_contra hneQ
    have h1 := (hf_mem Q₁ hQ₁).2
    have h2 := (hf_mem Q₂ hQ₂).2
    rw [heq] at h1
    exact Set.disjoint_left.mp
      (hP.2 (mem_containingBoxes_iff.mp ((Set.Finite.mem_toFinset hfin).mp hQ₁)).1
        (mem_containingBoxes_iff.mp ((Set.Finite.mem_toFinset hfin).mp hQ₂)).1 hneQ) h1 h2
  have hT_compl : Tᶜ = Finset.univ.filter fun σ : Fin n → Bool ↦ σ c₁ = false ∧ σ c₂ = b := by
    ext σ
    simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, T]
    cases b <;> cases σ c₁ <;> cases σ c₂ <;> decide
  have hT_card : T.card = 3 * 2 ^ (n - 2) := by
    have hsum := Finset.card_add_card_compl T
    rw [hT_compl, card_filter_fix_two hne false b, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin] at hsum
    have hpow : 2 ^ n = 4 * 2 ^ (n - 2) := by
      have hn2 : n = (n - 2) + 2 := by omega
      conv_lhs => rw [hn2]
      rw [pow_add]; ring
    omega
  rw [hcard, ← hT_card]
  exact Finset.card_le_card_of_injOn f (fun Q hQ ↦ (hf_mem Q hQ).1) hf_inj

end OrthantCounting

/-! ### 2. $(3 \cdot 2^{n-2})$-Regulation of `divPartition` and General Shift-Closed Existence -/

section DivPartitionGamma

/-- For `2 ≤ n` and `1 ≤ ℓ`, `divPartition D` is a `(3 * 2 ^ (n - 2))`-regulated partition of `X`.
-/
theorem isGammaRegulatedAction_divPartition {n ℓ K : ℕ} (hn : 2 ≤ n) (hℓ : 1 ≤ ℓ)
    {X : Type*} [AddAction (Fin n → ℤ) X] (hfree : IsFreeAddAction n X)
    (D : OrthogonalBoxData n ℓ K (X := X)) :
    IsGammaRegulatedAction n (3 * 2 ^ (n - 2)) (divPartition D) := by
  have hact := isActionRegulatedPartition_divPartition hfree D
  rw [isGammaRegulatedAction_def]
  refine ⟨hact, fun x ↦ ?_⟩
  have hint := isIntRectPartition_orbitIntPartition hfree hact x
  have hreg := isRegulatedPartition_inducedRealPartition hint
  rw [isGammaRegulatedInt_def, isGammaRegulated_def]
  refine ⟨hint, hreg, fun y ↦ ?_⟩
  by_cases hall : ∀ c : Fin n,
      IsBoundaryVec (inducedRealPartition (orbitIntPartition n x (divPartition D))) y c
  · obtain ⟨c₁, c₂, hne, hnc⟩ :=
      divPartition_exists_noncrossing_of_all_boundary hn hℓ hfree D x y hall
    exact partitionNum_le_three_mul_two_pow_of_not_isCrossingAt hn hreg y hne hnc
  · push Not at hall
    obtain ⟨c₀, hnc⟩ := hall
    have hle := partitionNum_le_two_pow_sub_one_of_not_isBoundaryVec hreg y hnc
    have hpow : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
      have hn1 : n - 1 = (n - 2) + 1 := by omega
      rw [hn1, pow_succ]; ring
    omega

/-- General shift-closed existence theorem: for any `2 ≤ n`, any free $\mathbb{Z}^n$-action on `X`,
any shift-closed family `ℱ` of subsets of `X`, and marker sets `S₁, S₂ ∈ ℱ` for `r₁ = m + 1/2` and
`r₂_sep = 10 m + 1`, `r₂_cov = 13 m + 5/2` (with `m = adjRadius n ℓ` and `2 ≤ ℓ`), there exists a
nondegenerate `(3 * 2 ^ (n - 2))`-regulated partition `P` of `X` whose same-piece relation fibers
all belong to `ℱ`. -/
theorem exists_shiftClosed_gamma_regulated {n ℓ : ℕ} (hn : 2 ≤ n) (hℓ : 2 ≤ ℓ)
    {X : Type*} [AddAction (Fin n → ℤ) X] (hfree : IsFreeAddAction n X)
    {ℱ : Set (Set X)} (hℱ : IsShiftClosed n ℱ)
    {S₁ S₂ : Set X} (hS₁_mem : S₁ ∈ ℱ) (hS₂_mem : S₂ ∈ ℱ)
    (hS₁_sep : IsActionSeparated n ((adjRadius n ℓ : ℝ) + 1 / 2) S₁)
    (hS₁_cov : IsActionCovering n ((adjRadius n ℓ : ℝ) + 1 / 2) S₁)
    (hS₂_sep : IsActionSeparated n ((10 * adjRadius n ℓ : ℝ) + 1) S₂)
    (hS₂_cov : IsActionCovering n ((13 * adjRadius n ℓ : ℝ) + 5 / 2) S₂) :
    ∃ P : Set (Set X),
      IsActionRegulatedPartition n P ∧
      IsNondegenerateActionPartition n P ∧
      IsGammaRegulatedAction n (3 * 2 ^ (n - 2)) P ∧
      ∀ g : Fin n → ℤ, {u : X | ∃ A ∈ P, u ∈ A ∧ g +ᵥ u ∈ A} ∈ ℱ := by
  obtain ⟨K, D, hmeas, _⟩ :=
    exists_orthogonalBoxData n ℓ hfree hℱ hS₁_mem hS₂_mem hS₁_sep hS₁_cov hS₂_sep hS₂_cov
  exact ⟨divPartition D,
    isActionRegulatedPartition_divPartition hfree D,
    isNondegenerateActionPartition_divPartition hℓ hfree D,
    isGammaRegulatedAction_divPartition hn (by omega) hfree D,
    fun g ↦ divPartition_fiber_mem_shiftClosed hfree hℱ D hmeas g⟩

end DivPartitionGamma

/-! ### 3. Theorem `thm:gamma`, Regulation Numbers, and 2D Borel Minimal Partitions -/

section MainTheorems

private lemma addFreePart_nonempty (n : ℕ) : Nonempty (addFreePart Bool (Fin n → ℤ)) := by
  classical
  refine ⟨⟨fun g ↦ decide (g = 0), Descriptive.mem_addFreePart_iff.mpr fun g hg heq ↦ ?_⟩⟩
  have h0 := congr_fun heq 0
  simp only [SymbolicDynamics.FullShift.shift_apply, add_zero, decide_true,
    decide_eq_true_eq] at h0
  exact hg h0

/-- Theorem `thm:gamma` (Section 6): for every `2 ≤ n`, there exists a clopen, nondegenerate,
`(3 * 2 ^ (n - 2))`-regulated partition of $F(2^{\mathbb{Z}^n})$. -/
theorem exists_clopen_gamma_regulated {n : ℕ} (hn : 2 ≤ n) :
    ∃ P : Set (Set (addFreePart Bool (Fin n → ℤ))),
      IsClopenRegulatedPartition n P ∧
      IsNondegenerateActionPartition n P ∧
      IsGammaRegulatedAction n (3 * 2 ^ (n - 2)) P := by
  set r₁ : ℝ := (adjRadius n 2 : ℝ) + 1 / 2
  set r₂ : ℝ := (12 * adjRadius n 2 : ℝ) + 2
  have hr₁ : 0 < r₁ := by positivity
  have hrad_pos : 0 < (adjRadius n 2 : ℝ) := by
    have : 1 ≤ adjRadius n 2 := by rw [adjRadius_def]; omega
    exact_mod_cast this
  have hr₂ : 2 * r₁ < r₂ := by dsimp only [r₁, r₂]; linarith
  obtain ⟨S₁, hS₁_cl, hS₁_sep, hS₁_cov⟩ := exists_clopen_marker_real n hr₁
  obtain ⟨S₂, _, hS₂_cl, hS₂_sep, hS₂_cov⟩ :=
    exists_clopen_submarker n hr₁ hr₂ hS₁_cl hS₁_sep hS₁_cov
  have hr₂_sub : r₂ - 2 * r₁ = (10 * adjRadius n 2 : ℝ) + 1 := by dsimp only [r₁, r₂]; ring
  have hr₂_add : r₁ + r₂ = (13 * adjRadius n 2 : ℝ) + 5 / 2 := by dsimp only [r₁, r₂]; ring
  rw [hr₂_sub] at hS₂_sep
  rw [hr₂_add] at hS₂_cov
  obtain ⟨P, hact, hnd, hgam, hfib⟩ := exists_shiftClosed_gamma_regulated hn (ℓ := 2) le_rfl
    (isFreeAddAction_addFreePart n)
    (isShiftClosed_isClopen (isContinuousAddAction_addFreePart n))
    hS₁_cl hS₂_cl hS₁_sep hS₁_cov hS₂_sep hS₂_cov
  exact ⟨P, (isClopenRegulatedPartition_def n P).mpr ⟨hact, hfib⟩, hnd, hgam⟩

/-- Remark after Theorem `thm:gamma`: for `n = 1`, there exists a clopen, nondegenerate, minimal
(`2`-regulated) partition of $F(2^{\mathbb{Z}})$. -/
theorem exists_clopen_minimal_regulated_dim1 :
    ∃ P : Set (Set (addFreePart Bool (Fin 1 → ℤ))),
      IsClopenRegulatedPartition 1 P ∧
      IsNondegenerateActionPartition 1 P ∧
      IsMinimalActionPartition 1 P := by
  obtain ⟨P, hcl, hnd, _⟩ := exists_clopen_regulated_partition_sideLen 1 1 le_rfl le_rfl
  have hact : IsActionRegulatedPartition 1 P := ((isClopenRegulatedPartition_def 1 P).mp hcl).1
  refine ⟨P, hcl, hnd, ?_⟩
  rw [isMinimalActionPartition_def, isGammaRegulatedAction_def]
  refine ⟨hact, fun x ↦ ?_⟩
  have hint := isIntRectPartition_orbitIntPartition (isFreeAddAction_addFreePart 1) hact x
  have hreg := isRegulatedPartition_inducedRealPartition hint
  rw [isGammaRegulatedInt_def, isGammaRegulated_def]
  exact ⟨hint, hreg, fun y ↦ by simpa using partitionNum_le_two_pow hreg y⟩

private lemma exists_clopen_two_pow_regulated {n : ℕ} (hn : 1 ≤ n) :
    ∃ P : Set (Set (addFreePart Bool (Fin n → ℤ))),
      IsClopenRegulatedPartition n P ∧
      IsNondegenerateActionPartition n P ∧
      IsGammaRegulatedAction n (2 ^ n) P := by
  obtain ⟨P, hcl, hnd, _⟩ := exists_clopen_regulated_partition_sideLen n 1 hn le_rfl
  have hact : IsActionRegulatedPartition n P := ((isClopenRegulatedPartition_def n P).mp hcl).1
  refine ⟨P, hcl, hnd, ?_⟩
  rw [isGammaRegulatedAction_def]
  refine ⟨hact, fun x ↦ ?_⟩
  have hint := isIntRectPartition_orbitIntPartition (isFreeAddAction_addFreePart n) hact x
  have hreg := isRegulatedPartition_inducedRealPartition hint
  rw [isGammaRegulatedInt_def, isGammaRegulated_def]
  exact ⟨hint, hreg, fun y ↦ partitionNum_le_two_pow hreg y⟩

/-- Lower bound `n + 1 ≤ gammaB n` for all `1 ≤ n` (from Lemma `lem:minimalregulated`). -/
theorem add_one_le_gammaB {n : ℕ} (hn : 1 ≤ n) : n + 1 ≤ gammaB n := by
  rw [gammaB_def, borelRegNum_def]
  obtain ⟨P₀, hcl₀, hnd₀, hgam₀⟩ := exists_clopen_two_pow_regulated hn
  have hne : {γ : ℕ | ∃ P : Set (Set (addFreePart Bool (Fin n → ℤ))),
      IsBorelRegulatedPartition n P ∧ IsNondegenerateActionPartition n P ∧
      IsGammaRegulatedAction n γ P}.Nonempty :=
    ⟨2 ^ n, P₀, hcl₀.isBorel, hnd₀, hgam₀⟩
  refine le_csInf hne ?_
  rintro γ ⟨P, _, _, hγ⟩
  rw [isGammaRegulatedAction_def] at hγ
  obtain ⟨x⟩ := addFreePart_nonempty n
  have hx := hγ.2 x
  rw [isGammaRegulatedInt_def] at hx
  exact minimalregulated_lower hx.2

/-- Monotonicity `gammaB n ≤ gammaC n` for all `1 ≤ n`. -/
theorem gammaB_le_gammaC {n : ℕ} (hn : 1 ≤ n) : gammaB n ≤ gammaC n := by
  rw [gammaB_def, gammaC_def]
  obtain ⟨P₀, hcl₀, hnd₀, hgam₀⟩ := exists_clopen_two_pow_regulated hn
  exact borelRegNum_le_continuousRegNum ⟨2 ^ n, P₀, hcl₀, hnd₀, hgam₀⟩

/-- Upper bound `gammaC n ≤ 3 * 2 ^ (n - 2)` for all `2 ≤ n` (Theorem `thm:gamma`). -/
theorem gammaC_le_three_mul_two_pow {n : ℕ} (hn : 2 ≤ n) : gammaC n ≤ 3 * 2 ^ (n - 2) := by
  rw [gammaC_def, continuousRegNum_def]
  exact Nat.sInf_le (exists_clopen_gamma_regulated hn)

/-- Upper bound `gammaB n ≤ 3 * 2 ^ (n - 2)` for all `2 ≤ n`. -/
theorem gammaB_le_three_mul_two_pow {n : ℕ} (hn : 2 ≤ n) : gammaB n ≤ 3 * 2 ^ (n - 2) :=
  (gammaB_le_gammaC (by omega)).trans (gammaC_le_three_mul_two_pow hn)

/-- Exact continuous regulation number in dimension 1: $\gamma_c(1) = 2$. -/
theorem gammaC_one : gammaC 1 = 2 := by
  have hle : gammaC 1 ≤ 2 := by
    rw [gammaC_def, continuousRegNum_def]
    obtain ⟨P, hcl, hnd, hmin⟩ := exists_clopen_minimal_regulated_dim1
    rw [isMinimalActionPartition_def] at hmin
    exact Nat.sInf_le ⟨P, hcl, hnd, hmin⟩
  have hge : 2 ≤ gammaC 1 := (add_one_le_gammaB le_rfl).trans (gammaB_le_gammaC le_rfl)
  omega

/-- Exact Borel regulation number in dimension 1: $\gamma_B(1) = 2$. -/
theorem gammaB_one : gammaB 1 = 2 := by
  have hle : gammaB 1 ≤ 2 := (gammaB_le_gammaC le_rfl).trans gammaC_one.le
  have hge : 2 ≤ gammaB 1 := add_one_le_gammaB le_rfl
  omega

/-- Exact continuous regulation number in dimension 2: $\gamma_c(2) = 3$. -/
theorem gammaC_two : gammaC 2 = 3 := by
  have hle : gammaC 2 ≤ 3 := by simpa using gammaC_le_three_mul_two_pow (n := 2) le_rfl
  have hge : 3 ≤ gammaC 2 := (add_one_le_gammaB (by omega)).trans (gammaB_le_gammaC (by omega))
  omega

/-- Exact Borel regulation number in dimension 2: $\gamma_B(2) = 3$. -/
theorem gammaB_two : gammaB 2 = 3 := by
  have hle : gammaB 2 ≤ 3 := (gammaB_le_gammaC (by omega)).trans gammaC_two.le
  have hge : 3 ≤ gammaB 2 := add_one_le_gammaB (by omega)
  omega

/-- Theorem `thm:main1` (Part 1): for any free Borel action of $\mathbb{Z}^2$ on a Polish space
`X`, there exists a Borel, nondegenerate, minimal (`3`-regulated) partition of `X`. -/
theorem exists_borel_minimal_regulated_dim2 {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [AddAction (Fin 2 → ℤ) X]
    (hfree : IsFreeAddAction 2 X) (hborel : IsBorelAddAction 2 X) :
    ∃ P : Set (Set X),
      IsBorelRegulatedPartition 2 P ∧
      IsNondegenerateActionPartition 2 P ∧
      IsMinimalActionPartition 2 P := by
  set r₁ : ℝ := (adjRadius 2 2 : ℝ) + 1 / 2
  set r₂ : ℝ := (12 * adjRadius 2 2 : ℝ) + 2
  have hr₁ : 0 < r₁ := by positivity
  have hrad_pos : 0 < (adjRadius 2 2 : ℝ) := by
    have : 1 ≤ adjRadius 2 2 := by rw [adjRadius_def]; omega
    exact_mod_cast this
  have hr₂ : 2 * r₁ < r₂ := by dsimp only [r₁, r₂]; linarith
  obtain ⟨S₁, hS₁_meas, hS₁_sep, hS₁_cov⟩ := exists_borel_marker hfree hborel hr₁
  obtain ⟨S₂, _, hS₂_meas, hS₂_sep, hS₂_cov⟩ :=
    exists_borel_submarker hfree hborel hr₁ hr₂ hS₁_meas hS₁_cov
  have hr₂_sub : r₂ - 2 * r₁ = (10 * adjRadius 2 2 : ℝ) + 1 := by dsimp only [r₁, r₂]; ring
  have hr₂_add : r₁ + r₂ = (13 * adjRadius 2 2 : ℝ) + 5 / 2 := by dsimp only [r₁, r₂]; ring
  rw [hr₂_sub] at hS₂_sep
  rw [hr₂_add] at hS₂_cov
  obtain ⟨P, hact, hnd, hgam, hfib⟩ := exists_shiftClosed_gamma_regulated (n := 2) (ℓ := 2)
    le_rfl le_rfl hfree (isShiftClosed_measurableSet hborel)
    hS₁_meas hS₂_meas hS₁_sep hS₁_cov hS₂_sep hS₂_cov
  exact ⟨P, (isBorelRegulatedPartition_def 2 P).mpr ⟨hact, hfib⟩, hnd,
    by simpa [isMinimalActionPartition_def] using hgam⟩

end MainTheorems

end Papers.arxiv_2603_04693
