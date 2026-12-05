/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Carter, Kevin O'Bryant, Terence Tao,
   "On the diameter and distribution of Sidon sets", arXiv:2610.36207,
   https://arxiv.org/abs/2610.36207. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36207.FatIndicator

/-!
# Maximum-Gap Bounds and the Two-Table Caicedo--Martos--Trujillo Inequality

Theory of the maximum adjacent gap `maxGap` on finite sets of integers, prefix-suffix splitting
along the sorted enumeration, the two-table Caicedo--Martos--Trujillo diameter-sum lower bound for
$\gamma$-Golomb rulers, and the unconditional Cilleruelo-strength $(2\sqrt{2} - b)$-type
maximum-gap upper bound.

## Main declarations

* `Papers.arxiv_2610_36207.maxGap`, `Papers.arxiv_2610_36207.maxGap_def`,
  `Papers.arxiv_2610_36207.maxGap_eq_zero_of_card_le_one`,
  `Papers.arxiv_2610_36207.coe_maxGap`, `Papers.arxiv_2610_36207.maxGap_pos_of_two_le`,
  `Papers.arxiv_2610_36207.le_maxGap_step`,
  `Papers.arxiv_2610_36207.exists_orderEmbOfFin_diff_eq_maxGap`,
  `Papers.arxiv_2610_36207.maxGap_image_add_const`,
  `Papers.arxiv_2610_36207.split_filter_props`,
  `Papers.arxiv_2610_36207.card_sub_two_add_maxGap_le_addDiam`,
  `Papers.arxiv_2610_36207.maxGap_le_addDiam`:
  maximum adjacent gap in `Finset ℤ` and prefix-suffix diameter decomposition.
* `Papers.arxiv_2610_36207.two_part_addDiam_sum_ge`,
  `Papers.arxiv_2610_36207.two_part_addDiam_sum_gt`:
  two-table Caicedo--Martos--Trujillo lower bound on the prefix-plus-suffix diameter sum.
* `Papers.arxiv_2610_36207.maxGap_le_two_mul_sqrt_two_sub`:
  unconditional $(2\sqrt{2} - b)$-type maximum-gap upper bound for $\gamma$-Golomb rulers.

## Source correspondence

Corresponds to the two-table maximum-gap bound (improving Theorem `\label{thm:Largest Gap}` and
Corollary `\label{cor:largest gap}` to the Cilleruelo-conjectured $2\sqrt{2} - b$ constant) and
Subsection 2.4 of `main.tex`
(`arXiv:2610.36207`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_36207

open MeasureTheory Filter Finset
open scoped Pointwise Finset

section MaxGap

private lemma orderEmbOfFin_step_pos (A : Finset ℤ) (i : Fin (#A - 1)) :
    0 < A.orderEmbOfFin rfl ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
      A.orderEmbOfFin rfl ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩ := by
  have hlt : (⟨i.1, Nat.lt_of_lt_pred i.isLt⟩ : Fin #A) <
      ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩ := by
    simp [Fin.lt_def]
  exact sub_pos.mpr ((A.orderEmbOfFin rfl).strictMono hlt)

/-- The maximum gap between consecutive elements of `A : Finset ℤ` in increasing order,
or `0` if `#A ≤ 1`. -/
def maxGap (A : Finset ℤ) : ℕ :=
  if 2 ≤ #A then
    (Finset.univ : Finset (Fin (#A - 1))).sup fun i ↦
      (A.orderEmbOfFin rfl ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
        A.orderEmbOfFin rfl ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩).toNat
  else 0

/-- Definitional unfolding of `maxGap`. -/
theorem maxGap_def (A : Finset ℤ) :
    maxGap A =
      if 2 ≤ #A then
        (Finset.univ : Finset (Fin (#A - 1))).sup fun i ↦
          (A.orderEmbOfFin rfl ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
            A.orderEmbOfFin rfl ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩).toNat
      else 0 := by
  rfl

/-- Any `A : Finset ℤ` with `#A ≤ 1` has `maxGap A = 0`. -/
theorem maxGap_eq_zero_of_card_le_one {A : Finset ℤ} (hA : #A ≤ 1) : maxGap A = 0 := by
  have hnot : ¬ (2 ≤ #A) := by omega
  simp [maxGap_def, hnot]

@[simp]
theorem maxGap_empty : maxGap (∅ : Finset ℤ) = 0 :=
  maxGap_eq_zero_of_card_le_one (by simp)

@[simp]
theorem maxGap_singleton (a : ℤ) : maxGap ({a} : Finset ℤ) = 0 :=
  maxGap_eq_zero_of_card_le_one (by simp)

/-- Every adjacent difference in `A` is bounded above by `(maxGap A : ℤ)`. -/
theorem le_maxGap_step (A : Finset ℤ) (i : Fin (#A - 1)) :
    A.orderEmbOfFin rfl ⟨i.1 + 1, by omega⟩ - A.orderEmbOfFin rfl ⟨i.1, by omega⟩ ≤
      (maxGap A : ℤ) := by
  have hi_lt : i.1 < #A - 1 := i.isLt
  have h2 : 2 ≤ #A := by omega
  have hpos := orderEmbOfFin_step_pos A i
  have hle : (A.orderEmbOfFin rfl ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
      A.orderEmbOfFin rfl ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩).toNat ≤ maxGap A := by
    simp only [maxGap_def, h2, ↓reduceIte]
    exact Finset.le_sup (f := fun j : Fin (#A - 1) ↦
      (A.orderEmbOfFin rfl ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩ -
        A.orderEmbOfFin rfl ⟨j.1, Nat.lt_of_lt_pred j.isLt⟩).toNat) (mem_univ i)
  have hcast : ((A.orderEmbOfFin rfl ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
      A.orderEmbOfFin rfl ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩).toNat : ℤ) ≤ (maxGap A : ℤ) :=
    Int.ofNat_le.mpr hle
  rw [Int.toNat_of_nonneg hpos.le] at hcast
  exact hcast

/-- Whenever `2 ≤ #A`, some adjacent pair in the sorted enumeration of `A` attains `maxGap A`. -/
theorem exists_orderEmbOfFin_diff_eq_maxGap {A : Finset ℤ} (hA : 2 ≤ #A) :
    ∃ i : Fin (#A - 1),
      A.orderEmbOfFin rfl ⟨i.1 + 1, by omega⟩ - A.orderEmbOfFin rfl ⟨i.1, by omega⟩ =
        (maxGap A : ℤ) := by
  have hne : (Finset.univ : Finset (Fin (#A - 1))).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin (#A - 1))) hne
    fun j ↦ (A.orderEmbOfFin rfl ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩ -
      A.orderEmbOfFin rfl ⟨j.1, Nat.lt_of_lt_pred j.isLt⟩).toNat
  refine ⟨i, ?_⟩
  have hmax : maxGap A = (A.orderEmbOfFin rfl ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
      A.orderEmbOfFin rfl ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩).toNat := by
    simp only [maxGap_def, hA, ↓reduceIte, hi]
  rw [hmax, Int.toNat_of_nonneg (orderEmbOfFin_step_pos A i).le]

/-- For `2 ≤ #A`, `(maxGap A : ℤ)` equals the maximum adjacent difference over `Fin (#A - 1)`. -/
theorem coe_maxGap {A : Finset ℤ} (hA : 2 ≤ #A) :
    (maxGap A : ℤ) =
      (Finset.univ : Finset (Fin (#A - 1))).sup' ⟨⟨0, by omega⟩, mem_univ _⟩ fun i ↦
        A.orderEmbOfFin rfl ⟨i.1 + 1, by omega⟩ - A.orderEmbOfFin rfl ⟨i.1, by omega⟩ := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := exists_orderEmbOfFin_diff_eq_maxGap hA
    rw [← hi]
    exact Finset.le_sup' (fun j : Fin (#A - 1) ↦
      A.orderEmbOfFin rfl ⟨j.1 + 1, by omega⟩ - A.orderEmbOfFin rfl ⟨j.1, by omega⟩) (mem_univ i)
  · exact Finset.sup'_le _ _ fun i _ ↦ le_maxGap_step A i

/-- Any `A : Finset ℤ` with `2 ≤ #A` has strictly positive `maxGap A`. -/
theorem maxGap_pos_of_two_le {A : Finset ℤ} (hA : 2 ≤ #A) : 0 < maxGap A := by
  have h0 := orderEmbOfFin_step_pos A ⟨0, by omega⟩
  have hle := le_maxGap_step A ⟨0, by omega⟩
  omega

/-- `maxGap` is invariant under shifting a finite integer set by a constant. -/
theorem maxGap_image_add_const (A : Finset ℤ) (c : ℤ) :
    maxGap (A.image (· + c)) = maxGap A := by
  let B : Finset ℤ := A.image (· + c)
  have hinj : Function.Injective (fun x : ℤ ↦ x + c) := fun _ _ h ↦ add_right_cancel h
  have hcard : #B = #A := card_image_of_injective A hinj
  rcases lt_or_ge #A 2 with hlt | hge
  · have hA1 : #A ≤ 1 := by omega
    have hB1 : #B ≤ 1 := by omega
    rw [maxGap_eq_zero_of_card_le_one hB1, maxGap_eq_zero_of_card_le_one hA1]
  · have hB2 : 2 ≤ #B := by omega
    let g : Fin #B → ℤ := fun j ↦ A.orderEmbOfFin rfl ⟨j.1, hcard ▸ j.2⟩ + c
    have hg_mem : ∀ j : Fin #B, g j ∈ B := fun j ↦
      mem_image.mpr ⟨_, orderEmbOfFin_mem A rfl ⟨j.1, hcard ▸ j.2⟩, rfl⟩
    have hg_mono : StrictMono g := by
      intro j₁ j₂ hj
      have hlt' : (⟨j₁.1, hcard ▸ j₁.2⟩ : Fin #A) < ⟨j₂.1, hcard ▸ j₂.2⟩ := Fin.mk_lt_mk.mpr hj
      have hlt_e := (A.orderEmbOfFin rfl).strictMono hlt'
      dsimp [g]
      omega
    have hg_eq : g = ⇑(B.orderEmbOfFin rfl) := orderEmbOfFin_unique rfl hg_mem hg_mono
    have hstep (k : ℕ) (hkA1 : k < #A) (hkA2 : k + 1 < #A)
        (hkB1 : k < #B) (hkB2 : k + 1 < #B) :
        B.orderEmbOfFin rfl ⟨k + 1, hkB2⟩ - B.orderEmbOfFin rfl ⟨k, hkB1⟩ =
          A.orderEmbOfFin rfl ⟨k + 1, hkA2⟩ - A.orderEmbOfFin rfl ⟨k, hkA1⟩ := by
      have h1 := congrFun hg_eq ⟨k + 1, hkB2⟩
      have h2 := congrFun hg_eq ⟨k, hkB1⟩
      dsimp [g] at h1 h2
      omega
    change maxGap B = maxGap A
    zify
    apply le_antisymm
    · obtain ⟨i, hi⟩ := exists_orderEmbOfFin_diff_eq_maxGap hB2
      have hi_lt : i.1 < #B - 1 := i.isLt
      let j : Fin (#A - 1) := ⟨i.1, by omega⟩
      have hle := le_maxGap_step A j
      have heq := hstep j.1 (by omega) (by omega) (by omega) (by omega)
      dsimp only [j] at hle heq
      omega
    · obtain ⟨i, hi⟩ := exists_orderEmbOfFin_diff_eq_maxGap hge
      have hi_lt : i.1 < #A - 1 := i.isLt
      let j : Fin (#B - 1) := ⟨i.1, by omega⟩
      have hle := le_maxGap_step B j
      have heq := hstep j.1 (by omega) (by omega) (by omega) (by omega)
      dsimp only [j] at hle heq
      omega

/-- Splitting `A : Finset ℤ` at index `i : Fin (#A - 1)` into the prefix up to index `i` and
suffix from index `i + 1` decomposes cardinality and diameter across the adjacent gap. -/
theorem split_filter_props (A : Finset ℤ) (i : Fin (#A - 1)) :
    let A₁ := A.filter (· ≤ A.orderEmbOfFin rfl ⟨i.1, by omega⟩)
    let A₂ := A.filter (A.orderEmbOfFin rfl ⟨i.1 + 1, by omega⟩ ≤ ·)
    A₁.Nonempty ∧ A₂.Nonempty ∧ A₁ ⊆ A ∧ A₂ ⊆ A ∧ Disjoint A₁ A₂ ∧
      #A₁ = i.1 + 1 ∧ #A₂ = #A - (i.1 + 1) ∧ #A₁ + #A₂ = #A ∧
      ((addDiam A₁ : ℤ) + (addDiam A₂ : ℤ) +
        (A.orderEmbOfFin rfl ⟨i.1 + 1, by omega⟩ - A.orderEmbOfFin rfl ⟨i.1, by omega⟩) =
        (addDiam A : ℤ)) ∧
      #A ≤ addDiam A₁ + addDiam A₂ + 2 := by
  intro A₁ A₂
  have hi_lt : i.1 < #A - 1 := i.isLt
  have h2 : 2 ≤ #A := by omega
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hpos := orderEmbOfFin_step_pos A i
  have hi1_mem : A.orderEmbOfFin rfl ⟨i.1, by omega⟩ ∈ A :=
    orderEmbOfFin_mem A rfl ⟨i.1, by omega⟩
  have hi2_mem : A.orderEmbOfFin rfl ⟨i.1 + 1, by omega⟩ ∈ A :=
    orderEmbOfFin_mem A rfl ⟨i.1 + 1, by omega⟩
  have hA₁_ne : A₁.Nonempty := ⟨_, mem_filter.mpr ⟨hi1_mem, le_rfl⟩⟩
  have hA₂_ne : A₂.Nonempty := ⟨_, mem_filter.mpr ⟨hi2_mem, le_rfl⟩⟩
  have hsub1 : A₁ ⊆ A := filter_subset _ _
  have hsub2 : A₂ ⊆ A := filter_subset _ _
  have hdisj : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_filter]
    intro x _ hx1 hx2
    omega
  have hc1 : #A₁ = i.1 + 1 := card_filter_le_orderEmbOfFin A ⟨i.1, by omega⟩
  have hc2 : #A₂ = #A - (i.1 + 1) := card_filter_orderEmbOfFin_le A ⟨i.1 + 1, by omega⟩
  have hcsum : #A₁ + #A₂ = #A := by omega
  have hmin1 : A₁.min' hA₁_ne = A.min' hA_ne :=
    le_antisymm (min'_le A₁ _ (mem_filter.mpr ⟨min'_mem A hA_ne, min'_le A _ hi1_mem⟩))
      (min'_le A _ (hsub1 (min'_mem A₁ hA₁_ne)))
  have hmax1 : A₁.max' hA₁_ne = A.orderEmbOfFin rfl ⟨i.1, by omega⟩ :=
    le_antisymm (max'_le A₁ _ _ fun _ hx ↦ (mem_filter.mp hx).2)
      (le_max' A₁ _ (mem_filter.mpr ⟨hi1_mem, le_rfl⟩))
  have hmin2 : A₂.min' hA₂_ne = A.orderEmbOfFin rfl ⟨i.1 + 1, by omega⟩ :=
    le_antisymm (min'_le A₂ _ (mem_filter.mpr ⟨hi2_mem, le_rfl⟩))
      (le_min' A₂ _ _ fun _ hx ↦ (mem_filter.mp hx).2)
  have hmax2 : A₂.max' hA₂_ne = A.max' hA_ne :=
    le_antisymm (le_max' A _ (hsub2 (max'_mem A₂ hA₂_ne)))
      (le_max' A₂ _ (mem_filter.mpr ⟨max'_mem A hA_ne, le_max' A _ hi2_mem⟩))
  have hdiam_eq : (addDiam A₁ : ℤ) + (addDiam A₂ : ℤ) +
      (A.orderEmbOfFin rfl ⟨i.1 + 1, by omega⟩ - A.orderEmbOfFin rfl ⟨i.1, by omega⟩) =
      (addDiam A : ℤ) := by
    rw [coe_addDiam hA₁_ne, coe_addDiam hA₂_ne, coe_addDiam hA_ne, hmin1, hmax1, hmin2, hmax2]
    ring
  have hcard_diam : #A ≤ addDiam A₁ + addDiam A₂ + 2 := by
    have hd1 := card_sub_one_le_addDiam A₁
    have hd2 := card_sub_one_le_addDiam A₂
    omega
  exact ⟨hA₁_ne, hA₂_ne, hsub1, hsub2, hdisj, hc1, hc2, hcsum, hdiam_eq, hcard_diam⟩

/-- For `2 ≤ #A`, `#A - 2 + maxGap A ≤ addDiam A`. -/
theorem card_sub_two_add_maxGap_le_addDiam {A : Finset ℤ} (hA : 2 ≤ #A) :
    #A - 2 + maxGap A ≤ addDiam A := by
  obtain ⟨i, hi⟩ := exists_orderEmbOfFin_diff_eq_maxGap hA
  obtain ⟨_, _, _, _, _, _, _, _, hdiam_eq, hcard_diam⟩ := split_filter_props A i
  rw [hi] at hdiam_eq
  omega

/-- Every `A : Finset ℤ` satisfies `maxGap A ≤ addDiam A`. -/
theorem maxGap_le_addDiam (A : Finset ℤ) : maxGap A ≤ addDiam A := by
  rcases lt_or_ge #A 2 with hlt | hge
  · rw [maxGap_eq_zero_of_card_le_one (by omega)]
    exact Nat.zero_le _
  · have h := card_sub_two_add_maxGap_le_addDiam hge
    omega

end MaxGap

section TwoTableCaicedoMartosTrujillo

private lemma min_zero_translate_props {S : Finset ℤ} (hS : S.Nonempty) :
    let B := S.image (· + (-S.min' hS))
    #B = #S ∧ addDiam B = addDiam S ∧ ∀ b ∈ B, 0 ≤ b ∧ b ≤ (addDiam S : ℤ) := by
  intro B
  have hinj : Function.Injective (fun x : ℤ ↦ x + (-S.min' hS)) := fun _ _ h ↦ add_right_cancel h
  refine ⟨card_image_of_injective S hinj, addDiam_image_add_const S (-S.min' hS), fun b hb ↦ ?_⟩
  rcases mem_image.mp hb with ⟨a, ha, rfl⟩
  have hmin := min'_le S a ha
  have hmax := le_max' S a ha
  have hdiam := coe_addDiam hS
  omega

private lemma sum_tent_sub_int_le (S : Finset ℤ) (u : ℝ) :
    ∑ n ∈ S, tent (u - n) ≤ 1 := by
  let k : ℤ := ⌊u⌋
  have hzero : ∀ n ∈ S, n ∉ ({k, k + 1} : Finset ℤ) → tent (u - n) = 0 := by
    intro n _ hnot
    simp only [mem_insert, mem_singleton, not_or] at hnot
    have hfl : (k : ℝ) ≤ u := Int.floor_le u
    have hlt : u < (k : ℝ) + 1 := Int.lt_floor_add_one u
    apply tent_eq_zero_of_one_le
    rcases Int.lt_or_lt_of_ne hnot.1 with hlt_k | hgt_k
    · have hle : (n : ℝ) ≤ (k : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hlt_k
      exact le_abs.mpr (Or.inl (by linarith))
    · have hgt1 : k + 1 < n := lt_of_le_of_ne (Int.add_one_le_of_lt hgt_k) (Ne.symm hnot.2)
      have hge : (k : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast (by omega : k + 2 ≤ n)
      exact le_abs.mpr (Or.inr (by linarith))
  have hsub : ∑ n ∈ S, tent (u - n) =
      ∑ n ∈ S ∩ ({k, k + 1} : Finset ℤ), tent (u - n) := by
    rw [← sum_sdiff (inter_subset_left (s₂ := ({k, k + 1} : Finset ℤ)))]
    have h0 : ∑ n ∈ S \ (S ∩ {k, k + 1}), tent (u - n) = 0 := by
      refine sum_eq_zero fun n hn ↦ hzero n (mem_sdiff.mp hn).1 ?_
      intro hmem
      exact (mem_sdiff.mp hn).2 (mem_inter.mpr ⟨(mem_sdiff.mp hn).1, hmem⟩)
    rw [h0, zero_add]
  have hle : ∑ n ∈ S ∩ ({k, k + 1} : Finset ℤ), tent (u - n) ≤
      ∑ n ∈ ({k, k + 1} : Finset ℤ), tent (u - n) :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ ↦ tent_nonneg _
  have hne : k ≠ k + 1 := by omega
  have hsum2 : ∑ n ∈ ({k, k + 1} : Finset ℤ), tent (u - n) = 1 := by
    rw [sum_pair hne, tent_def, tent_def]
    have hfl : (k : ℝ) ≤ u := Int.floor_le u
    have hlt : u < (k : ℝ) + 1 := Int.lt_floor_add_one u
    have h1 : |u - (k : ℝ)| = u - k := abs_of_nonneg (sub_nonneg.mpr hfl)
    have h2 : |u - ((k + 1 : ℤ) : ℝ)| = k + 1 - u := by
      push_cast; rw [abs_of_nonpos (by linarith)]; ring
    rw [h1, h2, max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  linarith

private lemma card_diffFiber_image_add_const (S : Finset ℤ) (c n : ℤ) :
    #(((S.image (· + c)) ×ˢ (S.image (· + c))).filter fun p ↦ p.1 - p.2 = n) =
      #((S ×ˢ S).filter fun p ↦ p.1 - p.2 = n) := by
  let f : ℤ × ℤ → ℤ × ℤ := fun p ↦ (p.1 + c, p.2 + c)
  have hinj : Function.Injective f := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    simp only [f, Prod.mk.injEq] at h
    ext <;> omega
  have himg : ((S ×ˢ S).filter fun p ↦ p.1 - p.2 = n).image f =
      ((S.image (· + c)) ×ˢ (S.image (· + c))).filter fun p ↦ p.1 - p.2 = n := by
    ext ⟨x, y⟩
    simp only [mem_image, mem_filter, mem_product, f, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hsub⟩, rfl, rfl⟩
      exact ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, by omega⟩
    · rintro ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, hsub⟩
      exact ⟨(a, b), ⟨⟨ha, hb⟩, by omega⟩, rfl, rfl⟩
  rw [← himg, card_image_of_injective _ hinj]

private lemma card_diffFiber_zero (S : Finset ℤ) :
    #((S ×ˢ S).filter fun p ↦ p.1 - p.2 = 0) = #S := by
  have heq : (S ×ˢ S).filter (fun p ↦ p.1 - p.2 = 0) = S.image fun a ↦ (a, a) := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_product, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, _⟩, hsub⟩; exact ⟨a, ha, rfl, by omega⟩
    · rintro ⟨c, hc, rfl, rfl⟩; exact ⟨⟨hc, hc⟩, sub_self _⟩
  rw [heq]
  exact card_image_of_injective S fun _ _ h ↦ (Prod.mk.inj h).1

private lemma two_part_autocorr_le {γ : ℕ} {A A₁ A₂ B₁ B₂ : Finset ℤ} {c₁ c₂ : ℤ}
    (hA_ne : A.Nonempty) (hG : IsAddGolomb γ (A : Set ℤ))
    (hsub1 : A₁ ⊆ A) (hsub2 : A₂ ⊆ A) (hdisj : Disjoint A₁ A₂) (hcard : #A₁ + #A₂ = #A)
    (hB₁ : B₁ = A₁.image (· + c₁)) (hB₂ : B₂ = A₂.image (· + c₂)) (x : ℝ) :
    Real.realConv (fatIndicator B₁ 1) (tilde (fatIndicator B₁ 1)) x +
      Real.realConv (fatIndicator B₂ 1) (tilde (fatIndicator B₂ 1)) x ≤
        (γ : ℝ) + ((#A : ℝ) - γ) * tent x := by
  rw [realConv_fatIndicator_tilde_self B₁ zero_lt_one x,
    realConv_fatIndicator_tilde_self B₂ zero_lt_one x]
  simp only [one_mul]
  let dc (S : Finset ℤ) (n : ℤ) : ℕ := #((S ×ˢ S).filter fun p ↦ p.1 - p.2 = n)
  have hsub_diff (S T : Finset ℤ) {c : ℤ} (hST : S ⊆ T) :
      S.image (· + c) - S.image (· + c) ⊆ T - T := by
    intro n hn
    rcases Finset.mem_sub.mp hn with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    rcases mem_image.mp hx₁ with ⟨a₁, ha₁, rfl⟩
    rcases mem_image.mp hx₂ with ⟨a₂, ha₂, rfl⟩
    rw [show a₁ + c - (a₂ + c) = a₁ - a₂ by ring]
    exact Finset.sub_mem_sub (hST ha₁) (hST ha₂)
  have hsum_eq (S : Finset ℤ) (hSub : S - S ⊆ A - A) :
      ∑ n ∈ S - S, (dc S n : ℝ) * tent (x - n) =
        ∑ n ∈ A - A, (dc S n : ℝ) * tent (x - n) := by
    refine Finset.sum_subset hSub fun n _ hnS ↦ ?_
    have hemp : (S ×ˢ S).filter (fun p ↦ p.1 - p.2 = n) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro ⟨a, b⟩ hab hsub
      rcases mem_product.mp hab with ⟨ha, hb⟩
      exact hnS (hsub ▸ Finset.sub_mem_sub ha hb)
    simp [dc, hemp]
  have hB₁_sub : B₁ - B₁ ⊆ A - A := hB₁ ▸ hsub_diff A₁ A hsub1
  have hB₂_sub : B₂ - B₂ ⊆ A - A := hB₂ ▸ hsub_diff A₂ A hsub2
  rw [hsum_eq B₁ hB₁_sub, hsum_eq B₂ hB₂_sub, ← Finset.sum_add_distrib]
  have h0_mem : (0 : ℤ) ∈ A - A := by
    obtain ⟨a, ha⟩ := hA_ne
    simpa using Finset.sub_mem_sub ha ha
  have hdc_add (n : ℤ) : (dc B₁ n : ℝ) * tent (x - n) +
      (dc B₂ n : ℝ) * tent (x - n) =
      ((dc A₁ n + dc A₂ n : ℕ) : ℝ) * tent (x - n) := by
    have h1 : dc B₁ n = dc A₁ n := hB₁ ▸ card_diffFiber_image_add_const A₁ c₁ n
    have h2 : dc B₂ n = dc A₂ n := hB₂ ▸ card_diffFiber_image_add_const A₂ c₂ n
    push_cast [h1, h2]
    ring
  simp_rw [hdc_add]
  rw [← add_sum_erase (A - A) _ h0_mem]
  have hdc0 : dc A₁ 0 + dc A₂ 0 = #A := by
    dsimp [dc]
    rw [card_diffFiber_zero A₁, card_diffFiber_zero A₂, hcard]
  have hgol := isAddGolomb_coe_iff_card_filter.mp hG
  have hdc_le (n : ℤ) (hn : n ≠ 0) : dc A₁ n + dc A₂ n ≤ γ := by
    have hf_disj : Disjoint ((A₁ ×ˢ A₁).filter fun p ↦ p.1 - p.2 = n)
        ((A₂ ×ˢ A₂).filter fun p ↦ p.1 - p.2 = n) := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ hp1 hp2
      simp only [mem_filter, mem_product] at hp1 hp2
      exact Finset.disjoint_left.mp hdisj hp1.1.1 hp2.1.1
    have hf_sub : ((A₁ ×ˢ A₁).filter fun p ↦ p.1 - p.2 = n) ∪
        ((A₂ ×ˢ A₂).filter fun p ↦ p.1 - p.2 = n) ⊆
        (A ×ˢ A).filter fun p ↦ p.1 - p.2 = n := by
      intro p hp
      rcases mem_union.mp hp with hp1 | hp2
      · simp only [mem_filter, mem_product] at hp1 ⊢
        exact ⟨⟨hsub1 hp1.1.1, hsub1 hp1.1.2⟩, hp1.2⟩
      · simp only [mem_filter, mem_product] at hp2 ⊢
        exact ⟨⟨hsub2 hp2.1.1, hsub2 hp2.1.2⟩, hp2.2⟩
    calc dc A₁ n + dc A₂ n
        = #(((A₁ ×ˢ A₁).filter fun p ↦ p.1 - p.2 = n) ∪
            ((A₂ ×ˢ A₂).filter fun p ↦ p.1 - p.2 = n)) := (card_union_of_disjoint hf_disj).symm
      _ ≤ #((A ×ˢ A).filter fun p ↦ p.1 - p.2 = n) := card_le_card hf_sub
      _ ≤ γ := hgol n hn
  have hle_rest : ∑ n ∈ (A - A).erase 0, ((dc A₁ n + dc A₂ n : ℕ) : ℝ) * tent (x - n) ≤
      ∑ n ∈ (A - A).erase 0, (γ : ℝ) * tent (x - n) := by
    refine sum_le_sum fun n hn ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (tent_nonneg _)
    exact_mod_cast hdc_le n (mem_erase.mp hn).1
  have htent0 : tent (x - ((0 : ℤ) : ℝ)) = tent x := by simp
  have hsum_all : (γ : ℝ) * tent (x - ((0 : ℤ) : ℝ)) +
      ∑ n ∈ (A - A).erase 0, (γ : ℝ) * tent (x - (n : ℝ)) =
      (γ : ℝ) * ∑ n ∈ A - A, tent (x - (n : ℝ)) := by
    rw [← Finset.mul_sum, ← mul_add,
      add_sum_erase (A - A) (fun n : ℤ ↦ tent (x - (n : ℝ))) h0_mem]
  have htent_sum : ∑ n ∈ A - A, tent (x - n) ≤ 1 := sum_tent_sub_int_le (A - A) x
  calc ((dc A₁ 0 + dc A₂ 0 : ℕ) : ℝ) * tent (x - ((0 : ℤ) : ℝ)) +
        ∑ n ∈ (A - A).erase 0, ((dc A₁ n + dc A₂ n : ℕ) : ℝ) * tent (x - n)
      ≤ (#A : ℝ) * tent x + ∑ n ∈ (A - A).erase 0, (γ : ℝ) * tent (x - n) := by
          rw [hdc0, htent0]
          exact add_le_add_right hle_rest _
    _ = ((#A : ℝ) - γ) * tent x +
          ((γ : ℝ) * tent (x - ((0 : ℤ) : ℝ)) +
            ∑ n ∈ (A - A).erase 0, (γ : ℝ) * tent (x - n)) := by
          rw [htent0]; ring
    _ = ((#A : ℝ) - γ) * tent x + (γ : ℝ) * ∑ n ∈ A - A, tent (x - n) := by
          rw [hsum_all]
    _ ≤ ((#A : ℝ) - γ) * tent x + (γ : ℝ) * 1 := by gcongr
    _ = (γ : ℝ) + ((#A : ℝ) - γ) * tent x := by ring

private lemma two_sq_integral_mul_le {f₁ g₁ f₂ g₂ : ℝ → ℝ}
    (hf₁_meas : AEStronglyMeasurable f₁ volume) (hg₁_meas : AEStronglyMeasurable g₁ volume)
    (hf₂_meas : AEStronglyMeasurable f₂ volume) (hg₂_meas : AEStronglyMeasurable g₂ volume)
    (hf₁2 : Integrable (fun x ↦ f₁ x ^ 2)) (hg₁2 : Integrable (fun x ↦ g₁ x ^ 2))
    (hf₂2 : Integrable (fun x ↦ f₂ x ^ 2)) (hg₂2 : Integrable (fun x ↦ g₂ x ^ 2)) :
    ((∫ x : ℝ, f₁ x * g₁ x) + ∫ x : ℝ, f₂ x * g₂ x) ^ 2 ≤
      ((∫ x : ℝ, f₁ x ^ 2) + ∫ x : ℝ, f₂ x ^ 2) *
        ((∫ x : ℝ, g₁ x ^ 2) + ∫ x : ℝ, g₂ x ^ 2) := by
  have h1 := sq_integral_mul_le hf₁_meas hg₁_meas hf₁2 hg₁2
  have h2 := sq_integral_mul_le hf₂_meas hg₂_meas hf₂2 hg₂2
  set a₁ := ∫ x : ℝ, f₁ x * g₁ x; set a₂ := ∫ x : ℝ, f₂ x * g₂ x
  set X₁ := ∫ x : ℝ, f₁ x ^ 2; set X₂ := ∫ x : ℝ, f₂ x ^ 2
  set Y₁ := ∫ x : ℝ, g₁ x ^ 2; set Y₂ := ∫ x : ℝ, g₂ x ^ 2
  have hX₁ : 0 ≤ X₁ := integral_nonneg fun _ ↦ sq_nonneg _
  have hX₂ : 0 ≤ X₂ := integral_nonneg fun _ ↦ sq_nonneg _
  have hY₁ : 0 ≤ Y₁ := integral_nonneg fun _ ↦ sq_nonneg _
  have hY₂ : 0 ≤ Y₂ := integral_nonneg fun _ ↦ sq_nonneg _
  have ha₁ : |a₁| ≤ Real.sqrt X₁ * Real.sqrt Y₁ := by
    rw [← Real.sqrt_mul hX₁, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h1
  have ha₂ : |a₂| ≤ Real.sqrt X₂ * Real.sqrt Y₂ := by
    rw [← Real.sqrt_mul hX₂, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h2
  have hsum_abs : |a₁ + a₂| ≤ Real.sqrt X₁ * Real.sqrt Y₁ + Real.sqrt X₂ * Real.sqrt Y₂ :=
    (abs_add_le a₁ a₂).trans (add_le_add ha₁ ha₂)
  have hsq_le :
      (a₁ + a₂) ^ 2 ≤ (Real.sqrt X₁ * Real.sqrt Y₁ + Real.sqrt X₂ * Real.sqrt Y₂) ^ 2 := by
    rw [← sq_abs (a₁ + a₂)]; exact sq_le_sq' (by linarith [abs_nonneg (a₁ + a₂)]) hsum_abs
  have hcs2 : (Real.sqrt X₁ * Real.sqrt Y₁ + Real.sqrt X₂ * Real.sqrt Y₂) ^ 2 ≤
      (X₁ + X₂) * (Y₁ + Y₂) := by
    have hid : (X₁ + X₂) * (Y₁ + Y₂) -
        (Real.sqrt X₁ * Real.sqrt Y₁ + Real.sqrt X₂ * Real.sqrt Y₂) ^ 2 =
        (Real.sqrt X₁ * Real.sqrt Y₂ - Real.sqrt X₂ * Real.sqrt Y₁) ^ 2 := by
      nlinarith [Real.sq_sqrt hX₁, Real.sq_sqrt hX₂, Real.sq_sqrt hY₁, Real.sq_sqrt hY₂]
    linarith [sq_nonneg (Real.sqrt X₁ * Real.sqrt Y₂ - Real.sqrt X₂ * Real.sqrt Y₁)]
  exact hsq_le.trans hcs2

private lemma inner_fatIndicator_tilde_stepIndicator (B : Finset ℤ) {D : ℕ} {u : ℝ} (hu : 0 < u)
    (hB : ∀ b ∈ B, 0 ≤ b ∧ b ≤ (D : ℤ)) :
    ∫ x : ℝ, Real.realConv (fatIndicator B 1) (tilde (stepIndicator 0 u)) x *
        stepIndicator (-u) ((D : ℝ) + 1) x = u * (#B : ℝ) ∧
      ∫ x : ℝ, stepIndicator (-u) ((D : ℝ) + 1) x ^ 2 = (D : ℝ) + 1 + u := by
  let F := fatIndicator B 1; let W := stepIndicator 0 u
  let T := stepIndicator (-u) ((D : ℝ) + 1)
  have hF_int : Integrable F := integrable_fatIndicator B 1
  have hW_int : Integrable W := integrable_stepIndicator 0 u
  have hW_bdd : ∃ C, ∀ x, |W x| ≤ C := ⟨1, abs_stepIndicator_le_one 0 u⟩
  have hT_int : Integrable T := integrable_stepIndicator (-u) ((D : ℝ) + 1)
  have hF_supp : ∀ x, x ∉ Set.Ico 0 ((D : ℝ) + 1) → F x = 0 := by
    intro x hx
    refine fatIndicator_eq_zero_of_notMem_Ico zero_lt_one (L := 0) (U := (D : ℤ) + 1) ?_ ?_
    · intro b hb; obtain ⟨hb0, hbD⟩ := hB b hb; exact ⟨hb0, by omega⟩
    · simpa using hx
  have hTW (x : ℝ) (hx : x ∈ Set.Ico 0 ((D : ℝ) + 1)) : Real.realConv T W x = u := by
    rw [Real.realConv_comm T W, Real.realConv_def]
    have hcongr : (fun y : ℝ ↦ W y * T (x - y)) = W := by
      ext y; dsimp [W, T]
      by_cases hy : y ∈ Set.Ico 0 u
      · have hxy : x - y ∈ Set.Ico (-u) ((D : ℝ) + 1) :=
          ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
        rw [stepIndicator_of_mem hxy, mul_one]
      · rw [stepIndicator_of_notMem hy, zero_mul]
    rw [hcongr, integral_stepIndicator, sub_zero, max_eq_right hu.le]
  have hinner : ∫ x : ℝ, Real.realConv F (tilde W) x * T x = u * (#B : ℝ) := by
    rw [integral_realConv_tilde_mul hF_int hW_int.aestronglyMeasurable hW_bdd hT_int]
    have hcongr : (fun y : ℝ ↦ F y * Real.realConv T W y) = fun y ↦ u * F y := by
      ext y
      by_cases hy : y ∈ Set.Ico 0 ((D : ℝ) + 1)
      · rw [hTW y hy, mul_comm]
      · rw [hF_supp y hy, zero_mul, mul_zero]
    rw [hcongr, integral_const_mul, integral_fatIndicator B zero_lt_one]
  have hT_l2 : ∫ x : ℝ, T x ^ 2 = (D : ℝ) + 1 + u := by
    dsimp [T]
    have hD0 : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
    rw [integral_stepIndicator_sq, show (D : ℝ) + 1 - -u = (D : ℝ) + 1 + u by ring,
      max_eq_right (by linarith)]
  exact ⟨hinner, hT_l2⟩

private lemma sum_sq_integral_realConv_fatIndicator_le (B₁ B₂ : Finset ℤ) {γ k : ℕ}
    (hγk : γ ≤ k) {u : ℝ} (hu : 0 < u)
    (hauto : ∀ x : ℝ,
      Real.realConv (fatIndicator B₁ 1) (tilde (fatIndicator B₁ 1)) x +
        Real.realConv (fatIndicator B₂ 1) (tilde (fatIndicator B₂ 1)) x ≤
          (γ : ℝ) + ((k : ℝ) - γ) * tent x) :
    (∫ x : ℝ, Real.realConv (fatIndicator B₁ 1) (tilde (stepIndicator 0 u)) x ^ 2) +
      (∫ x : ℝ, Real.realConv (fatIndicator B₂ 1) (tilde (stepIndicator 0 u)) x ^ 2) ≤
        ((k : ℝ) - γ) * u + (γ : ℝ) * u ^ 2 := by
  let F₁ := fatIndicator B₁ 1; let F₂ := fatIndicator B₂ 1; let W := stepIndicator 0 u
  have hF₁_int : Integrable F₁ := integrable_fatIndicator B₁ 1
  have hF₂_int : Integrable F₂ := integrable_fatIndicator B₂ 1
  have hF₁_bdd : ∃ C, ∀ x, |F₁ x| ≤ C := ⟨1, abs_fatIndicator_le B₁ zero_lt_one⟩
  have hF₂_bdd : ∃ C, ∀ x, |F₂ x| ≤ C := ⟨1, abs_fatIndicator_le B₂ zero_lt_one⟩
  have hW_int : Integrable W := integrable_stepIndicator 0 u
  have hW_bdd : ∃ C, ∀ x, |W x| ≤ C := ⟨1, abs_stepIndicator_le_one 0 u⟩
  rw [integral_realConv_tilde_sq_eq hF₁_int hF₁_bdd hW_int hW_bdd,
    integral_realConv_tilde_sq_eq hF₂_int hF₂_bdd hW_int hW_bdd]
  have hWW (x : ℝ) : Real.realConv W (tilde W) x = u * tent (x / u) := by
    simpa [W] using realConv_stepIndicator_tilde_self hu.le x
  have hWW_nn (x : ℝ) : 0 ≤ Real.realConv W (tilde W) x := by
    rw [hWW]; exact mul_nonneg hu.le (tent_nonneg _)
  have hWW_bdd : ∃ C, ∀ x, |Real.realConv W (tilde W) x| ≤ C :=
    ⟨u, fun x ↦ by
      rw [hWW, abs_mul, abs_of_nonneg hu.le, abs_of_nonneg (tent_nonneg _)]
      exact mul_le_of_le_one_right hu.le (tent_le_one _)⟩
  have hint1 : Integrable (fun x : ℝ ↦
      Real.realConv F₁ (tilde F₁) x * Real.realConv W (tilde W) x) :=
    integrable_mul_of_integrable_of_bdd
      (Real.integrable_realConv hF₁_int (integrable_tilde hF₁_int))
      (Real.integrable_realConv hW_int (integrable_tilde hW_int)).aestronglyMeasurable hWW_bdd
  have hint2 : Integrable (fun x : ℝ ↦
      Real.realConv F₂ (tilde F₂) x * Real.realConv W (tilde W) x) :=
    integrable_mul_of_integrable_of_bdd
      (Real.integrable_realConv hF₂_int (integrable_tilde hF₂_int))
      (Real.integrable_realConv hW_int (integrable_tilde hW_int)).aestronglyMeasurable hWW_bdd
  have hint_sum : Integrable (fun x : ℝ ↦
      (Real.realConv F₁ (tilde F₁) x + Real.realConv F₂ (tilde F₂) x) *
        Real.realConv W (tilde W) x) :=
    (hint1.add hint2).congr (ae_of_all _ fun x ↦ by rw [Pi.add_apply]; ring)
  have hint_rhs1 : Integrable (fun x : ℝ ↦ (((k : ℝ) - γ) * u) * tent x) :=
    integrable_tent.const_mul _
  have hint_rhs2 : Integrable (fun x : ℝ ↦ (γ : ℝ) * (u * tent (x / u))) := by
    simpa [div_eq_inv_mul, mul_assoc] using (integrable_tent.comp_mul_left'
      (inv_ne_zero hu.ne')).const_mul ((γ : ℝ) * u)
  have hint_mid : Integrable (fun x : ℝ ↦
      ((γ : ℝ) + ((k : ℝ) - γ) * tent x) * (u * tent (x / u))) := by
    rw [show (fun x : ℝ ↦ ((γ : ℝ) + ((k : ℝ) - γ) * tent x) * (u * tent (x / u))) =
      fun x ↦ (((k : ℝ) - γ) * u * tent x) * tent (x / u) + (γ : ℝ) * (u * tent (x / u))
      by ext x; ring]
    exact (integrable_mul_of_integrable_of_bdd hint_rhs1
      (continuous_tent.comp (continuous_id.div_const u)).aestronglyMeasurable
      ⟨1, fun x ↦ by
        change |tent (x / u)| ≤ 1; rw [abs_of_nonneg (tent_nonneg _)]; exact tent_le_one _⟩).add
      hint_rhs2
  calc (∫ x : ℝ, Real.realConv F₁ (tilde F₁) x * Real.realConv W (tilde W) x) +
        (∫ x : ℝ, Real.realConv F₂ (tilde F₂) x * Real.realConv W (tilde W) x)
      = ∫ x : ℝ, (Real.realConv F₁ (tilde F₁) x + Real.realConv F₂ (tilde F₂) x) *
          Real.realConv W (tilde W) x := by
          rw [← integral_add hint1 hint2]; congr 1; ext x; ring
    _ ≤ ∫ x : ℝ, ((γ : ℝ) + ((k : ℝ) - γ) * tent x) * (u * tent (x / u)) :=
          integral_mono hint_sum hint_mid fun x ↦ by
            rw [← hWW]; exact mul_le_mul_of_nonneg_right (hauto x) (hWW_nn x)
    _ ≤ ∫ x : ℝ, (((k : ℝ) - γ) * u * tent x + (γ : ℝ) * (u * tent (x / u))) := by
          refine integral_mono hint_mid (hint_rhs1.add hint_rhs2) fun x ↦ ?_
          have hkg : (0 : ℝ) ≤ (k : ℝ) - γ := sub_nonneg.mpr (by exact_mod_cast hγk)
          rw [show ((γ : ℝ) + ((k : ℝ) - γ) * tent x) * (u * tent (x / u)) =
            ((k : ℝ) - γ) * u * tent x * tent (x / u) + (γ : ℝ) * (u * tent (x / u)) by ring]
          exact add_le_add
            (mul_le_of_le_one_right
              (mul_nonneg (mul_nonneg hkg hu.le) (tent_nonneg _)) (tent_le_one _)) le_rfl
    _ = ((k : ℝ) - γ) * u + (γ : ℝ) * u ^ 2 := by
          rw [integral_add hint_rhs1 hint_rhs2, integral_const_mul, integral_tent, mul_one,
            integral_const_mul, show (fun x : ℝ ↦ u * tent (x / u)) =
              fun x ↦ Real.realConv W (tilde W) x from (funext hWW).symm,
            integral_realConv_self_tilde hW_int, integral_stepIndicator,
            sub_zero, max_eq_right hu.le, sq]

/-- **Two-table Caicedo--Martos--Trujillo lower bound**: for any `γ`-Golomb ruler `A` with
`1 ≤ γ < #A` and any split `i : Fin (#A - 1)`, the prefix and suffix sets `A₁` and `A₂` satisfy
`((#A : ℝ) - √(2 * (#A - γ))) ^ 2 / γ ≤ (addDiam A₁ : ℝ) + (addDiam A₂ : ℝ) + 2`. -/
theorem two_part_addDiam_sum_ge {γ : ℕ} (hγ : 1 ≤ γ) {A : Finset ℤ}
    (hk : γ < #A) (hG : IsAddGolomb γ (A : Set ℤ)) (i : Fin (#A - 1)) :
    ((#A : ℝ) - Real.sqrt (2 * ((#A : ℝ) - (γ : ℝ)))) ^ 2 / (γ : ℝ) ≤
      (addDiam (A.filter (· ≤ A.orderEmbOfFin rfl ⟨i.1, by omega⟩)) : ℝ) +
        (addDiam (A.filter (A.orderEmbOfFin rfl ⟨i.1 + 1, by omega⟩ ≤ ·)) : ℝ) + 2 := by
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  let A₁ := A.filter (· ≤ A.orderEmbOfFin rfl ⟨i.1, by omega⟩)
  let A₂ := A.filter (A.orderEmbOfFin rfl ⟨i.1 + 1, by omega⟩ ≤ ·)
  obtain ⟨hA₁_ne, hA₂_ne, hsub1, hsub2, hdisj, _, _, hcsum, _, _⟩ := split_filter_props A i
  let B₁ : Finset ℤ := A₁.image (· + (-A₁.min' hA₁_ne))
  let B₂ : Finset ℤ := A₂.image (· + (-A₂.min' hA₂_ne))
  obtain ⟨hB₁_card, _, hB₁_Icc⟩ := min_zero_translate_props hA₁_ne
  obtain ⟨hB₂_card, _, hB₂_Icc⟩ := min_zero_translate_props hA₂_ne
  set k : ℝ := (#A : ℝ); set g : ℝ := (γ : ℝ)
  have hg_pos : 0 < g := by dsimp [g]; exact_mod_cast (Nat.zero_lt_one.trans_le hγ)
  have hg_ge1 : 1 ≤ g := by dsimp [g]; exact_mod_cast hγ
  have hgk : g < k := by dsimp [g, k]; exact_mod_cast hk
  have hk_ge2 : 2 ≤ k := by dsimp [k]; exact_mod_cast (by omega : 2 ≤ #A)
  have hkg_pos : 0 < k - g := sub_pos.mpr hgk
  let s : ℝ := Real.sqrt ((k - g) / 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = (k - g) / 2 := Real.sq_sqrt (by linarith)
  have h2s_eq : 2 * s = Real.sqrt (2 * (k - g)) := by
    rw [show (2 * (k - g) : ℝ) = 4 * ((k - g) / 2) by ring, Real.sqrt_mul (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  let u₀ : ℝ := (k * s - (k - g)) / g
  have hu₀_pos : 0 < u₀ := by
    have hid : (k * s) ^ 2 - (k - g) ^ 2 = (k - g) * ((k - 1) ^ 2 + 2 * g - 1) / 2 := by
      rw [mul_pow, hs_sq]; ring
    have hpos : 0 < (k - g) * ((k - 1) ^ 2 + 2 * g - 1) / 2 := by nlinarith
    have hlt : k - g < k * s := by nlinarith [mul_pos (by linarith : 0 < k) hs_pos]
    exact div_pos (sub_pos.mpr hlt) hg_pos
  let W : ℝ → ℝ := stepIndicator 0 u₀
  let F₁ : ℝ → ℝ := fatIndicator B₁ 1; let F₂ : ℝ → ℝ := fatIndicator B₂ 1
  let T₁ : ℝ → ℝ := stepIndicator (-u₀) ((addDiam A₁ : ℝ) + 1)
  let T₂ : ℝ → ℝ := stepIndicator (-u₀) ((addDiam A₂ : ℝ) + 1)
  have hW_int : Integrable W := integrable_stepIndicator 0 u₀
  have hF₁_int : Integrable F₁ := integrable_fatIndicator B₁ 1
  have hF₂_int : Integrable F₂ := integrable_fatIndicator B₂ 1
  have hT₁_int : Integrable T₁ := integrable_stepIndicator (-u₀) ((addDiam A₁ : ℝ) + 1)
  have hT₂_int : Integrable T₂ := integrable_stepIndicator (-u₀) ((addDiam A₂ : ℝ) + 1)
  have hT₁_bdd : ∃ C, ∀ x, |T₁ x| ≤ C :=
    ⟨1, abs_stepIndicator_le_one (-u₀) ((addDiam A₁ : ℝ) + 1)⟩
  have hT₂_bdd : ∃ C, ∀ x, |T₂ x| ≤ C :=
    ⟨1, abs_stepIndicator_le_one (-u₀) ((addDiam A₂ : ℝ) + 1)⟩
  have hFW₁_int : Integrable (Real.realConv F₁ (tilde W)) :=
    Real.integrable_realConv hF₁_int (integrable_tilde hW_int)
  have hFW₂_int : Integrable (Real.realConv F₂ (tilde W)) :=
    Real.integrable_realConv hF₂_int (integrable_tilde hW_int)
  have hFW₁_bdd : ∃ C, ∀ x, |Real.realConv F₁ (tilde W) x| ≤ C :=
    ⟨∫ x : ℝ, |F₁ x|, fun x ↦ by
      simpa [one_mul] using Real.abs_realConv_le hF₁_int
        (fun y ↦ abs_tilde_le (abs_stepIndicator_le_one 0 u₀) y) x⟩
  have hFW₂_bdd : ∃ C, ∀ x, |Real.realConv F₂ (tilde W) x| ≤ C :=
    ⟨∫ x : ℝ, |F₂ x|, fun x ↦ by
      simpa [one_mul] using Real.abs_realConv_le hF₂_int
        (fun y ↦ abs_tilde_le (abs_stepIndicator_le_one 0 u₀) y) x⟩
  have hcs := two_sq_integral_mul_le hFW₁_int.aestronglyMeasurable hT₁_int.aestronglyMeasurable
    hFW₂_int.aestronglyMeasurable hT₂_int.aestronglyMeasurable
    (integrable_sq_of_integrable_of_bdd hFW₁_int hFW₁_bdd)
    (integrable_sq_of_integrable_of_bdd hT₁_int hT₁_bdd)
    (integrable_sq_of_integrable_of_bdd hFW₂_int hFW₂_bdd)
    (integrable_sq_of_integrable_of_bdd hT₂_int hT₂_bdd)
  obtain ⟨hinner1, hT₁_l2⟩ := inner_fatIndicator_tilde_stepIndicator B₁ hu₀_pos hB₁_Icc
  obtain ⟨hinner2, hT₂_l2⟩ := inner_fatIndicator_tilde_stepIndicator B₂ hu₀_pos hB₂_Icc
  have hL2_ub := sum_sq_integral_realConv_fatIndicator_le B₁ B₂ hk.le hu₀_pos
    (two_part_autocorr_le hA_ne hG hsub1 hsub2 hdisj hcsum rfl rfl)
  have hinner_sum : (∫ x : ℝ, Real.realConv F₁ (tilde W) x * T₁ x) +
      (∫ x : ℝ, Real.realConv F₂ (tilde W) x * T₂ x) = u₀ * k := by
    rw [hinner1, hinner2, ← mul_add]
    have hcard_real : (#B₁ : ℝ) + (#B₂ : ℝ) = (#A : ℝ) := by
      exact_mod_cast (by rw [hB₁_card, hB₂_card, hcsum] : #B₁ + #B₂ = #A)
    rw [hcard_real]
  set S : ℝ := (addDiam A₁ : ℝ) + (addDiam A₂ : ℝ) + 2
  have hT_l2_sum : (∫ x : ℝ, T₁ x ^ 2) + (∫ x : ℝ, T₂ x ^ 2) = S + 2 * u₀ := by
    rw [hT₁_l2, hT₂_l2]; dsimp [S]; ring
  have hS_pos : 0 < S + 2 * u₀ := by
    linarith [Nat.cast_nonneg (α := ℝ) (addDiam A₁), Nat.cast_nonneg (α := ℝ) (addDiam A₂)]
  have hineq : (u₀ * k) ^ 2 ≤ u₀ * (k * s) * (S + 2 * u₀) := by
    have hfac1 : (k - g) * u₀ + g * u₀ ^ 2 = u₀ * (k * s) := by
      dsimp [u₀]; field_simp [hg_pos.ne']; ring
    calc (u₀ * k) ^ 2
        = ((∫ x : ℝ, Real.realConv F₁ (tilde W) x * T₁ x) +
            (∫ x : ℝ, Real.realConv F₂ (tilde W) x * T₂ x)) ^ 2 := by rw [hinner_sum]
      _ ≤ ((∫ x : ℝ, Real.realConv F₁ (tilde W) x ^ 2) +
            (∫ x : ℝ, Real.realConv F₂ (tilde W) x ^ 2)) *
            ((∫ x : ℝ, T₁ x ^ 2) + (∫ x : ℝ, T₂ x ^ 2)) := hcs
      _ ≤ ((k - g) * u₀ + g * u₀ ^ 2) * (S + 2 * u₀) := by
            rw [hT_l2_sum]; exact mul_le_mul hL2_ub le_rfl hS_pos.le (by nlinarith)
      _ = u₀ * (k * s) * (S + 2 * u₀) := by rw [hfac1]
  have hineq' : u₀ * k ^ 2 ≤ (k * s) * (S + 2 * u₀) :=
    le_of_mul_le_mul_left (a := u₀) (by linarith) hu₀_pos
  have hks_pos : 0 < k * s := mul_pos (by linarith) hs_pos
  have hS_lb : u₀ * k ^ 2 / (k * s) - 2 * u₀ ≤ S := by
    linarith [(div_le_iff₀ hks_pos).mpr (by linarith : u₀ * k ^ 2 ≤ (S + 2 * u₀) * (k * s))]
  have hid : u₀ * k ^ 2 / (k * s) - 2 * u₀ = (k - 2 * s) ^ 2 / g := by
    dsimp [u₀]; rw [show k - g = 2 * s ^ 2 by linarith [hs_sq]]
    field_simp [hg_pos.ne', (by linarith : k ≠ 0), hs_pos.ne']
  rwa [hid, h2s_eq] at hS_lb

/-- Strict weakened two-table Caicedo--Martos--Trujillo bound:
`((#A : ℝ) ^ 2 - 2 * √2 * (#A : ℝ) ^ (3 / 2 : ℝ)) / γ < (addDiam A₁ : ℝ) + (addDiam A₂ : ℝ) + 2`.
-/
theorem two_part_addDiam_sum_gt {γ : ℕ} (hγ : 1 ≤ γ) {A : Finset ℤ}
    (hk : γ < #A) (hG : IsAddGolomb γ (A : Set ℤ)) (i : Fin (#A - 1)) :
    ((#A : ℝ) ^ 2 - 2 * Real.sqrt 2 * (#A : ℝ) ^ (3 / 2 : ℝ)) / (γ : ℝ) <
      (addDiam (A.filter (· ≤ A.orderEmbOfFin rfl ⟨i.1, by omega⟩)) : ℝ) +
        (addDiam (A.filter (A.orderEmbOfFin rfl ⟨i.1 + 1, by omega⟩ ≤ ·)) : ℝ) + 2 := by
  have hge := two_part_addDiam_sum_ge hγ hk hG i
  set k : ℝ := (#A : ℝ); set g : ℝ := (γ : ℝ)
  have hg_pos : 0 < g := by dsimp [g]; exact_mod_cast (Nat.zero_lt_one.trans_le hγ)
  have hk_pos : 0 < k := by dsimp [k]; exact_mod_cast (Nat.zero_lt_one.trans_le (by omega : 1 ≤ #A))
  have hkg_pos : 0 < k - g := sub_pos.mpr (by dsimp [k, g]; exact_mod_cast hk)
  have hsqrt_lt : Real.sqrt (2 * (k - g)) < Real.sqrt 2 * Real.sqrt k := by
    rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hpow : k ^ (3 / 2 : ℝ) = k * Real.sqrt k := by
    rw [rpow_three_halves hk_pos.le, pow_succ, Real.sq_sqrt hk_pos.le]
  have hnum_lt : k ^ 2 - 2 * Real.sqrt 2 * k ^ (3 / 2 : ℝ) <
      (k - Real.sqrt (2 * (k - g))) ^ 2 := by
    rw [sub_sq, Real.sq_sqrt (by linarith), hpow]; nlinarith
  exact (div_lt_div_of_pos_right hnum_lt hg_pos).trans_le hge

end TwoTableCaicedoMartosTrujillo

section MaxGapBounds

/-- **Unconditional Cilleruelo-strength maximum-gap bound**: for all `γ ≥ 1`, any `γ`-Golomb
ruler `A : Finset ℤ` with `2 ≤ #A` and `addDiam A ≤ ((#A : ℝ) ^ 2 - b * (#A : ℝ) ^ (3 / 2)) / γ`
satisfies `(maxGap A : ℝ) ≤ (2 * √2 - b) * (#A : ℝ) ^ (3 / 2) / γ + 2`. -/
theorem maxGap_le_two_mul_sqrt_two_sub {γ : ℕ} (hγ : 1 ≤ γ) {A : Finset ℤ}
    (hA : 2 ≤ #A) (hG : IsAddGolomb γ (A : Set ℤ)) {b : ℝ}
    (hb : (addDiam A : ℝ) ≤ ((#A : ℝ) ^ 2 - b * (#A : ℝ) ^ (3 / 2 : ℝ)) / (γ : ℝ)) :
    (maxGap A : ℝ) ≤ (2 * Real.sqrt 2 - b) * (#A : ℝ) ^ (3 / 2 : ℝ) / (γ : ℝ) + 2 := by
  obtain ⟨i, hi⟩ := exists_orderEmbOfFin_diff_eq_maxGap hA
  obtain ⟨_, _, _, _, _, _, _, _, hdiam_eq, hcard_diam⟩ := split_filter_props A i
  rw [hi] at hdiam_eq
  set A₁ := A.filter (· ≤ A.orderEmbOfFin rfl ⟨i.1, by omega⟩)
  set A₂ := A.filter (A.orderEmbOfFin rfl ⟨i.1 + 1, by omega⟩ ≤ ·)
  have hdiam_real : (maxGap A : ℝ) =
      (addDiam A : ℝ) + 2 - ((addDiam A₁ : ℝ) + (addDiam A₂ : ℝ) + 2) := by
    have hcast : (addDiam A₁ : ℝ) + (addDiam A₂ : ℝ) + (maxGap A : ℝ) = (addDiam A : ℝ) := by
      exact_mod_cast hdiam_eq
    linarith
  have hsplit_lb : ((#A : ℝ) ^ 2 - 2 * Real.sqrt 2 * (#A : ℝ) ^ (3 / 2 : ℝ)) / (γ : ℝ) <
      (addDiam A₁ : ℝ) + (addDiam A₂ : ℝ) + 2 := by
    rcases lt_or_ge γ #A with hk_gt | hk_le
    · exact two_part_addDiam_sum_gt hγ hk_gt hG i
    · have hg_pos : (0 : ℝ) < (γ : ℝ) := by exact_mod_cast (Nat.zero_lt_one.trans_le hγ)
      have hk_pos : (0 : ℝ) < (#A : ℝ) := by exact_mod_cast (by omega : 0 < #A)
      have hkg_le : (#A : ℝ) ≤ (γ : ℝ) := by exact_mod_cast hk_le
      have hnum : (#A : ℝ) ^ 2 - 2 * Real.sqrt 2 * (#A : ℝ) ^ (3 / 2 : ℝ) <
          (#A : ℝ) * (γ : ℝ) := by
        nlinarith [mul_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
          (Real.rpow_pos_of_pos hk_pos (3 / 2 : ℝ))]
      exact (div_lt_iff₀ hg_pos).mpr hnum |>.trans_le (by exact_mod_cast hcard_diam)
  have hid : ((#A : ℝ) ^ 2 - b * (#A : ℝ) ^ (3 / 2 : ℝ)) / (γ : ℝ) + 2 -
      ((#A : ℝ) ^ 2 - 2 * Real.sqrt 2 * (#A : ℝ) ^ (3 / 2 : ℝ)) / (γ : ℝ) =
      (2 * Real.sqrt 2 - b) * (#A : ℝ) ^ (3 / 2 : ℝ) / (γ : ℝ) + 2 := by ring
  linarith

end MaxGapBounds

end Papers.arxiv_2610_36207
