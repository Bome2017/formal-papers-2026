module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricky Cipollini, "A sharp 5/8 bound for an
   Erdős–Sós pairwise-sums problem", arXiv:2606.29361, https://arxiv.org/abs/2606.29361.
   Original paper copyright (c) 2026 Ricky Cipollini, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2606_29361.Defs
public import Mathlib.Basic.Real.Basic

import Papers.arxiv_2606_29361.Folding
import Papers.arxiv_2606_29361.Sharpness
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The 5/8 Upper Bound and Main Theorem

This module formalizes the strong induction upper bound for triple-free subsets of `[1, 2H]`,
the general `[1, N]` density bound, the main existence theorem for pairwise-sum triples, and the
asymptotic formula `f₃(N) = (5 / 8) * N + O(1)` from Ricky Cipollini's proof of the `5/8` bound
on Erdős Problem 865 (`arXiv:2606.29361`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_29361.card_le_pivotLeft_add_pivotRight_add_two_add_sub`,
  `Papers.arxiv_2606_29361.card_le_pivotLeft_add_pivotRight_add_one`, and
  `Papers.arxiv_2606_29361.card_le_pivotLeft_add_pivotRight_add_two`: partition bounds counting
  elements of `A ⊆ [1, N]` in terms of `|X| + |Y|` around a pivot `h`.
* `Papers.arxiv_2606_29361.four_mul_card_le_of_isTripleFree_two_mul` and
  `Papers.arxiv_2606_29361.card_le_of_isTripleFree_two_mul`: the even-interval induction bound
  `4 * |A| ≤ 5 * H + 24`, or `|A| ≤ (5 / 4) * H + 6`, for triple-free `A ⊆ [1, 2H]`.
* `Papers.arxiv_2606_29361.eight_mul_card_le_of_isTripleFree` and
  `Papers.arxiv_2606_29361.card_le_of_isTripleFree`: the general `[1, N]` upper bound
  `8 * |A| ≤ 5 * N + 53`, or `|A| ≤ (5 / 8) * N + 53 / 8`.
* `Papers.arxiv_2606_29361.hasPairwiseSumTriple_of_card_ge` and
  `Papers.arxiv_2606_29361.exists_const_hasPairwiseSumTriple`: existence of a pairwise-sum
  triple whenever `|A| ≥ (5 / 8) * N + 7` (and thus for an absolute constant `C > 0`).
* `Papers.arxiv_2606_29361.pairwiseSumThreshold_le` and
  `Papers.arxiv_2606_29361.pairwiseSumThreshold_asymptotic`: upper bound
  `f₃(N) ≤ (5 / 8) * N + 61 / 8` and the two-sided asymptotic `|f₃(N) - (5 / 8) * N| ≤ C`.
* `Papers.arxiv_2606_29361.hasPairwiseSumTriple_Icc_one_twenty`: concrete non-vacuity witness
  at `N = 20` and `A = [1, 20]`.

## Source correspondence

* Abstract and Section 1 (`Erdos865.tex`, lines 39–43 and 64–76, Theorem `\label{thm:main}`):
  `card_le_of_isTripleFree`, `hasPairwiseSumTriple_of_card_ge`,
  `exists_const_hasPairwiseSumTriple`, `pairwiseSumThreshold_le`, and
  `pairwiseSumThreshold_asymptotic`.
* Section 4 (`Erdos865.tex`, lines 296–416, `\eqref{eq:even-target}`,
  `\eqref{eq:case2-bound}`): `upperBound_case_le`, `upperBound_case_gt`,
  `four_mul_card_le_of_isTripleFree_two_mul`, and `card_le_of_isTripleFree_two_mul`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_29361

/-! ### Counting `A` around a pivot `h` -/

/-- General counting bound around a pivot `h`: every element of `A ⊆ [1, N]` belongs to
`pivotLeft A h`, `{h}`, the shifted image of `pivotRight N A h`, `{2 * h}`, or `[2 * h + 1, N]`.
-/
theorem card_le_pivotLeft_add_pivotRight_add_two_add_sub {N h : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) :
    A.card ≤ (pivotLeft A h).card + (pivotRight N A h).card + 2 + (N - 2 * h) := by
  have hsub :
      A ⊆ pivotLeft A h ∪ {h} ∪ (pivotRight N A h).image (fun r ↦ h + r) ∪ {2 * h} ∪
        Finset.Icc (2 * h + 1) N := by
    intro x hx
    rcases Finset.mem_Icc.mp (hA hx) with ⟨hx1, hxN⟩
    by_cases hx_lt_h : x < h
    · exact Finset.mem_union_left _ <| Finset.mem_union_left _ <| Finset.mem_union_left _ <|
        Finset.mem_union_left _ (mem_pivotLeft.mpr ⟨hx1, hx_lt_h, hx⟩)
    · by_cases hx_eq_h : x = h
      · subst hx_eq_h
        exact Finset.mem_union_left _ <| Finset.mem_union_left _ <| Finset.mem_union_left _ <|
          Finset.mem_union_right _ (Finset.mem_singleton_self x)
      · by_cases hx_lt_2h : x < 2 * h
        · have hr_mem : x - h ∈ pivotRight N A h := by
            rw [mem_pivotRight]
            refine ⟨by omega, by omega, by omega, ?_⟩
            have hsum : h + (x - h) = x := by omega
            rwa [hsum]
          exact Finset.mem_union_left _ <| Finset.mem_union_left _ <|
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x - h, hr_mem, by omega⟩)
        · by_cases hx_eq_2h : x = 2 * h
          · subst hx_eq_2h
            exact Finset.mem_union_left _ <| Finset.mem_union_right _
              (Finset.mem_singleton_self _)
          · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, hxN⟩)
  have hcard1 := Finset.card_le_card hsub
  have hcard2 := Finset.card_union_le
    (pivotLeft A h ∪ {h} ∪ (pivotRight N A h).image (fun r ↦ h + r) ∪ {2 * h})
    (Finset.Icc (2 * h + 1) N)
  have hcard3 := Finset.card_union_le
    (pivotLeft A h ∪ {h} ∪ (pivotRight N A h).image (fun r ↦ h + r)) {2 * h}
  have hcard4 := Finset.card_union_le
    (pivotLeft A h ∪ {h}) ((pivotRight N A h).image (fun r ↦ h + r))
  have hcard5 := Finset.card_union_le (pivotLeft A h) {h}
  have himg : ((pivotRight N A h).image (fun r ↦ h + r)).card ≤ (pivotRight N A h).card :=
    Finset.card_image_le
  have hIcc : (Finset.Icc (2 * h + 1) N).card = N - 2 * h := by
    rw [Nat.card_Icc]
    omega
  simp only [Finset.card_singleton] at hcard3 hcard5
  omega

/-- Strict counting bound when `N < 2 * h`: neither `2 * h` nor `(2 * h, N]` meets `A`, so
`A.card ≤ |X| + |Y| + 1`. -/
theorem card_le_pivotLeft_add_pivotRight_add_one {N h : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (hN : N < 2 * h) :
    A.card ≤ (pivotLeft A h).card + (pivotRight N A h).card + 1 := by
  have hsub :
      A ⊆ pivotLeft A h ∪ {h} ∪ (pivotRight N A h).image (fun r ↦ h + r) := by
    intro x hx
    rcases Finset.mem_Icc.mp (hA hx) with ⟨hx1, hxN⟩
    by_cases hx_lt_h : x < h
    · exact Finset.mem_union_left _ <| Finset.mem_union_left _
        (mem_pivotLeft.mpr ⟨hx1, hx_lt_h, hx⟩)
    · by_cases hx_eq_h : x = h
      · subst hx_eq_h
        exact Finset.mem_union_left _ <| Finset.mem_union_right _ (Finset.mem_singleton_self x)
      · have hr_mem : x - h ∈ pivotRight N A h := by
          rw [mem_pivotRight]
          refine ⟨by omega, by omega, by omega, ?_⟩
          have hsum : h + (x - h) = x := by omega
          rwa [hsum]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x - h, hr_mem, by omega⟩)
  have hcard1 := Finset.card_le_card hsub
  have hcard2 := Finset.card_union_le
    (pivotLeft A h ∪ {h}) ((pivotRight N A h).image (fun r ↦ h + r))
  have hcard3 := Finset.card_union_le (pivotLeft A h) {h}
  have himg : ((pivotRight N A h).image (fun r ↦ h + r)).card ≤ (pivotRight N A h).card :=
    Finset.card_image_le
  rw [Finset.card_singleton] at hcard3
  omega

/-- Counting bound when `N ≤ 2 * h`: `A.card ≤ |X| + |Y| + 2`. -/
theorem card_le_pivotLeft_add_pivotRight_add_two {N h : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (hN : N ≤ 2 * h) :
    A.card ≤ (pivotLeft A h).card + (pivotRight N A h).card + 2 := by
  have hbase := card_le_pivotLeft_add_pivotRight_add_two_add_sub (h := h) hA
  omega

/-! ### Even-interval upper bound by strong induction -/

private lemma upperBound_case_le {H p q : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 (2 * H)) (hTF : IsTripleFree A)
    (hp1 : 1 ≤ p) (hpH : p ≤ H) (hqH : H ≤ q) (hq2H : q ≤ 2 * H)
    (hqA : q ∈ A) (hgap : ∀ x ∈ A, x ≤ p ∨ q ≤ x)
    (hle : q - H ≤ 4 * (H - p)) :
    4 * A.card ≤ 5 * H + 24 := by
  let e : ℕ := H - p
  let s : ℕ := q - H
  by_cases hs0 : s = 0
  · have hcount := card_le_pivotLeft_add_pivotRight_add_two (h := q) hA (by omega)
    have hfold := four_mul_card_pivotLeft_add_card_pivotRight_le (N := 2 * H) hTF hqA
    omega
  · have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
    have hcount := card_le_pivotLeft_add_pivotRight_add_one (h := q) hA (by omega)
    let I : Finset ℕ := Finset.Icc (max p (2 * H - q) + 1) (q - 1)
    have hI_card : I.card = s + min s e - 1 := by
      dsimp [I, s, e]
      rw [Nat.card_Icc]
      omega
    have hI_sub :
        I ⊆ pivotExterior (2 * H) A q \ foldedCollisions q (pivotBoth (2 * H) A q) := by
      intro r hr
      rcases Finset.mem_Icc.mp hr with ⟨hr_lo, hr_hi⟩
      have hr_ext : r ∈ pivotExterior (2 * H) A q := by
        rw [mem_pivotExterior_iff]
        refine ⟨by omega, by omega, ?_, ?_⟩
        · intro hrA
          rcases hgap r hrA with hle_p | hge_q <;> omega
        · intro hle_2H
          omega
      have hr_not_col : r ∉ foldedCollisions q (pivotBoth (2 * H) A q) := by
        intro hrC
        rcases mem_foldedCollisions.mp hrC with ⟨-, hr_high⟩
        rcases mem_foldedHighSums.mp hr_high with ⟨u, hu, v, hv, -, -, huv_eq⟩
        have hu_le : u ≤ 2 * H - q := by
          have h := (mem_pivotBoth_iff.mp hu).2.2.2.1
          omega
        have hv_le : v ≤ 2 * H - q := by
          have h := (mem_pivotBoth_iff.mp hv).2.2.2.1
          omega
        omega
      exact Finset.mem_sdiff.mpr ⟨hr_ext, hr_not_col⟩
    have hI_le := Finset.card_le_card hI_sub
    have hfold := four_mul_card_pivotLeft_add_card_pivotRight_le (N := 2 * H) hTF hqA
    omega

private lemma upperBound_case_gt {H p q : ℕ} {A : Finset ℕ}
    (ih : ∀ H' < H, ∀ A' : Finset ℕ, A' ⊆ Finset.Icc 1 (2 * H') →
      IsTripleFree A' → 4 * A'.card ≤ 5 * H' + 24)
    (hH : 2 ≤ H) (hA : A ⊆ Finset.Icc 1 (2 * H)) (hTF : IsTripleFree A)
    (hp1 : 1 ≤ p) (hpH : p ≤ H) (hqH : H ≤ q) (hq2H : q ≤ 2 * H)
    (hpA : p ∈ A) (hgap : ∀ x ∈ A, x ≤ p ∨ q ≤ x)
    (hgt : 4 * (H - p) < q - H) :
    4 * A.card ≤ 5 * H + 24 := by
  let e : ℕ := H - p
  let s : ℕ := q - H
  let g : ℕ := q - p
  by_cases hgp : p < g
  · have hg5 : 5 * H < 6 * g := by omega
    have hsub : A ⊆ Finset.Icc 1 p ∪ Finset.Icc q (2 * H) := by
      intro x hx
      rcases Finset.mem_Icc.mp (hA hx) with ⟨hx1, hx2H⟩
      rcases hgap x hx with hxp | hqx
      · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hx1, hxp⟩)
      · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨hqx, hx2H⟩)
    have hcard : A.card ≤ 2 * H - g + 1 := by
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le (Finset.Icc 1 p) (Finset.Icc q (2 * H))
      rw [Nat.card_Icc, Nat.card_Icc] at h2
      omega
    omega
  · let t : ℕ := g - 1
    have ht_lt_p : t < p := by omega
    have h5e_le_t : 5 * e ≤ t := by omega
    let A₀ : Finset ℕ := A ∩ Finset.Icc 1 t
    let I : Finset ℕ := Finset.Icc 1 t \ A₀
    have hB_gt : ∀ u ∈ pivotBoth (2 * H) A p, t < u := by
      intro u hu
      rcases mem_pivotBoth_iff.mp hu with ⟨hu1, -, -, -, hpuA⟩
      by_contra hle_t
      rcases hgap (p + u) hpuA with hle_p | hge_q <;> omega
    have hI_sub :
        I ⊆ pivotExterior (2 * H) A p \ foldedCollisions p (pivotBoth (2 * H) A p) := by
      intro r hr
      rcases Finset.mem_sdiff.mp hr with ⟨hrIcc, hr_not_A₀⟩
      rcases Finset.mem_Icc.mp hrIcc with ⟨hr1, hrt⟩
      have hr_not_A : r ∉ A := by
        intro hrA
        exact hr_not_A₀ (Finset.mem_inter.mpr ⟨hrA, hrIcc⟩)
      have hpr_not_A : p + r ∉ A := by
        intro hprA
        rcases hgap (p + r) hprA with hle_p | hge_q <;> omega
      have hr_ext : r ∈ pivotExterior (2 * H) A p := by
        rw [mem_pivotExterior_iff]
        exact ⟨hr1, by omega, hr_not_A, fun _ ↦ hpr_not_A⟩
      have hr_not_col : r ∉ foldedCollisions p (pivotBoth (2 * H) A p) := by
        intro hrC
        rcases mem_foldedCollisions.mp hrC with ⟨hr_low, -⟩
        rcases mem_foldedLowSums.mp hr_low with ⟨x, hx, y, hy, -, -, hxy_eq⟩
        have hxt := hB_gt x hx
        have hy1 := (mem_pivotBoth_iff.mp hy).1
        omega
      exact Finset.mem_sdiff.mpr ⟨hr_ext, hr_not_col⟩
    have hcount := card_le_pivotLeft_add_pivotRight_add_two_add_sub (h := p) hA
    have hfold := four_mul_card_pivotLeft_add_card_pivotRight_le (N := 2 * H) hTF hpA
    have hI_le := Finset.card_le_card hI_sub
    have hcase2 : 4 * A.card + 4 * I.card ≤ 5 * H + 3 * e + 12 := by omega
    by_cases he3 : e ≤ 3
    · omega
    · let H' : ℕ := (t + 1) / 2
      have hH'_lt : H' < H := by
        dsimp [H']
        omega
      have hA₀_sub : A₀ ⊆ Finset.Icc 1 (2 * H') := by
        intro x hx
        rcases Finset.mem_Icc.mp (Finset.mem_inter.mp hx).2 with ⟨hx1, hxt⟩
        exact Finset.mem_Icc.mpr ⟨hx1, by dsimp [H']; omega⟩
      have hA₀_TF : IsTripleFree A₀ := hTF.mono Finset.inter_subset_left
      have hIH := ih H' hH'_lt A₀ hA₀_sub hA₀_TF
      have hI_card : A₀.card + I.card = t := by
        have hinter : A₀ ⊆ Finset.Icc 1 t := Finset.inter_subset_right
        have hsdiff : I.card = (Finset.Icc 1 t).card - A₀.card := by
          dsimp [I]
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hinter]
        have hle_t : A₀.card ≤ (Finset.Icc 1 t).card := Finset.card_le_card hinter
        rw [Nat.card_Icc] at hsdiff hle_t
        omega
      have h2H'_le : 2 * H' ≤ t + 1 := by
        dsimp [H']
        omega
      omega

/-- Integer form of the even-interval upper bound: every triple-free subset `A ⊆ [1, 2H]`
satisfies `4 * |A| ≤ 5 * H + 24`. -/
theorem four_mul_card_le_of_isTripleFree_two_mul {H : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 (2 * H)) (hTF : IsTripleFree A) :
    4 * A.card ≤ 5 * H + 24 := by
  induction H using Nat.strong_induction_on generalizing A with
  | ind H ih =>
    by_cases hH2 : H < 2
    · have hcard := Finset.card_le_card hA
      rw [Nat.card_Icc] at hcard
      omega
    · have hH2' : 2 ≤ H := Nat.le_of_not_lt hH2
      by_cases h_hi : (A ∩ Finset.Icc H (2 * H)).Nonempty
      · by_cases h_lo : (A ∩ Finset.Icc 1 H).Nonempty
        · let q : ℕ := (A ∩ Finset.Icc H (2 * H)).min' h_hi
          let p : ℕ := (A ∩ Finset.Icc 1 H).max' h_lo
          have hq_mem : q ∈ A ∩ Finset.Icc H (2 * H) := Finset.min'_mem _ h_hi
          have hp_mem : p ∈ A ∩ Finset.Icc 1 H := Finset.max'_mem _ h_lo
          have hqA : q ∈ A := (Finset.mem_inter.mp hq_mem).1
          have hqIcc := Finset.mem_Icc.mp (Finset.mem_inter.mp hq_mem).2
          have hpA : p ∈ A := (Finset.mem_inter.mp hp_mem).1
          have hpIcc := Finset.mem_Icc.mp (Finset.mem_inter.mp hp_mem).2
          have hgap : ∀ x ∈ A, x ≤ p ∨ q ≤ x := by
            intro x hx
            rcases Finset.mem_Icc.mp (hA hx) with ⟨hx1, hx2H⟩
            by_cases hxH : x ≤ H
            · left
              exact Finset.le_max' (A ∩ Finset.Icc 1 H) x
                (Finset.mem_inter.mpr ⟨hx, Finset.mem_Icc.mpr ⟨hx1, hxH⟩⟩)
            · right
              exact Finset.min'_le (A ∩ Finset.Icc H (2 * H)) x
                (Finset.mem_inter.mpr ⟨hx, Finset.mem_Icc.mpr ⟨by omega, hx2H⟩⟩)
          by_cases hle : q - H ≤ 4 * (H - p)
          · exact upperBound_case_le hA hTF hpIcc.1 hpIcc.2 hqIcc.1 hqIcc.2 hqA hgap hle
          · exact upperBound_case_gt ih hH2' hA hTF hpIcc.1 hpIcc.2 hqIcc.1 hqIcc.2 hpA hgap
              (Nat.lt_of_not_le hle)
        · rw [Finset.not_nonempty_iff_eq_empty] at h_lo
          have hsub : A ⊆ Finset.Icc (H + 1) (2 * H) := by
            intro x hx
            rcases Finset.mem_Icc.mp (hA hx) with ⟨hx1, hx2H⟩
            have hnot : x ∉ A ∩ Finset.Icc 1 H := by
              rw [h_lo]
              exact Finset.notMem_empty x
            rw [Finset.mem_inter, Finset.mem_Icc] at hnot
            have hgt : ¬ x ≤ H := fun hxH ↦ hnot ⟨hx, hx1, hxH⟩
            exact Finset.mem_Icc.mpr ⟨by omega, hx2H⟩
          have hcard := Finset.card_le_card hsub
          rw [Nat.card_Icc] at hcard
          omega
      · rw [Finset.not_nonempty_iff_eq_empty] at h_hi
        have hsub : A ⊆ Finset.Icc 1 (H - 1) := by
          intro x hx
          rcases Finset.mem_Icc.mp (hA hx) with ⟨hx1, hx2H⟩
          have hnot : x ∉ A ∩ Finset.Icc H (2 * H) := by
            rw [h_hi]
            exact Finset.notMem_empty x
          rw [Finset.mem_inter, Finset.mem_Icc] at hnot
          have hlt : ¬ H ≤ x := fun hxH ↦ hnot ⟨hx, hxH, hx2H⟩
          exact Finset.mem_Icc.mpr ⟨hx1, by omega⟩
        have hcard := Finset.card_le_card hsub
        rw [Nat.card_Icc] at hcard
        omega

/-- Every triple-free subset `A ⊆ [1, 2H]` satisfies `|A| ≤ (5 / 4) * H + 6`. -/
theorem card_le_of_isTripleFree_two_mul {H : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 (2 * H)) (hTF : IsTripleFree A) :
    (A.card : ℝ) ≤ (5 / 4 : ℝ) * (H : ℝ) + 6 := by
  have hnat := four_mul_card_le_of_isTripleFree_two_mul hA hTF
  have hreal : ((4 * A.card : ℕ) : ℝ) ≤ ((5 * H + 24 : ℕ) : ℝ) := by exact_mod_cast hnat
  push_cast at hreal
  linarith

/-! ### General `N` upper bound, main theorem, and asymptotic `f₃(N) = 5N/8 + O(1)` -/

/-- Integer form of the general upper bound: every triple-free subset `A ⊆ [1, N]` satisfies
`8 * |A| ≤ 5 * N + 53`. -/
theorem eight_mul_card_le_of_isTripleFree {N : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (hTF : IsTripleFree A) :
    8 * A.card ≤ 5 * N + 53 := by
  let H : ℕ := (N + 1) / 2
  have hN_le : N ≤ 2 * H := by
    dsimp [H]
    omega
  have h2H_le : 2 * H ≤ N + 1 := by
    dsimp [H]
    omega
  have hA' : A ⊆ Finset.Icc 1 (2 * H) := hA.trans (Finset.Icc_subset_Icc_right hN_le)
  have h4 := four_mul_card_le_of_isTripleFree_two_mul hA' hTF
  omega

/-- Every triple-free subset `A ⊆ [1, N]` satisfies `|A| ≤ (5 / 8) * N + 53 / 8`. -/
theorem card_le_of_isTripleFree {N : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (hTF : IsTripleFree A) :
    (A.card : ℝ) ≤ (5 / 8 : ℝ) * (N : ℝ) + 53 / 8 := by
  have hnat := eight_mul_card_le_of_isTripleFree hA hTF
  have hreal : ((8 * A.card : ℕ) : ℝ) ≤ ((5 * N + 53 : ℕ) : ℝ) := by exact_mod_cast hnat
  push_cast at hreal
  linarith

/-- Every subset `A ⊆ [1, N]` with `|A| ≥ (5 / 8) * N + 7` contains a pairwise-sum triple. -/
theorem hasPairwiseSumTriple_of_card_ge {N : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (hcard : (5 / 8 : ℝ) * (N : ℝ) + 7 ≤ (A.card : ℝ)) :
    HasPairwiseSumTriple A := by
  by_contra hnot
  have hTF : IsTripleFree A := isTripleFree_iff_not_hasPairwiseSumTriple.mpr hnot
  have hle := card_le_of_isTripleFree hA hTF
  linarith

/-- Main theorem: there is an absolute constant `C > 0` such that for all `N`, every subset
`A ⊆ [1, N]` of cardinality at least `(5 / 8) * N + C` contains a pairwise-sum triple. -/
theorem exists_const_hasPairwiseSumTriple :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∀ A : Finset ℕ,
      A ⊆ Finset.Icc 1 N → (5 / 8 : ℝ) * (N : ℝ) + C ≤ (A.card : ℝ) →
      HasPairwiseSumTriple A :=
  ⟨7, by norm_num, fun _ _ hA hcard ↦ hasPairwiseSumTriple_of_card_ge hA hcard⟩

/-- General upper bound on the extremal threshold: `f₃(N) ≤ (5 / 8) * N + 61 / 8`. -/
theorem pairwiseSumThreshold_le (N : ℕ) :
    (pairwiseSumThreshold N : ℝ) ≤ (5 / 8 : ℝ) * (N : ℝ) + 61 / 8 := by
  obtain ⟨A, hA, hTF, hcard⟩ := exists_isTripleFree_card_add_one_eq_pairwiseSumThreshold N
  have hle := card_le_of_isTripleFree hA hTF
  have hcast : (pairwiseSumThreshold N : ℝ) = (A.card : ℝ) + 1 := by
    exact_mod_cast hcard.symm
  linarith

/-- Two-sided asymptotic `f₃(N) = (5 / 8) * N + O(1)`: there exists `C > 0` such that
`|f₃(N) - (5 / 8) * N| ≤ C` for every `N : ℕ`. -/
theorem pairwiseSumThreshold_asymptotic :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, |(pairwiseSumThreshold N : ℝ) - (5 / 8 : ℝ) * (N : ℝ)| ≤ C := by
  refine ⟨61 / 8, by norm_num, fun N ↦ ?_⟩
  have hup := pairwiseSumThreshold_le N
  have hlo := pairwiseSumThreshold_ge_five_eighths_sub N
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Non-vacuity witness for `hasPairwiseSumTriple_of_card_ge`: at `N = 20`, the full interval
`A = [1, 20]` satisfies the hypotheses of `hasPairwiseSumTriple_of_card_ge` and therefore contains
a pairwise-sum triple. -/
theorem hasPairwiseSumTriple_Icc_one_twenty :
    Finset.Icc 1 20 ⊆ Finset.Icc 1 20 ∧
      (5 / 8 : ℝ) * (20 : ℝ) + 7 ≤ ((Finset.Icc 1 20).card : ℝ) ∧
      HasPairwiseSumTriple (Finset.Icc 1 20) := by
  have hsub : Finset.Icc 1 20 ⊆ Finset.Icc 1 20 := Finset.Subset.rfl
  have hcard : (5 / 8 : ℝ) * (20 : ℝ) + 7 ≤ ((Finset.Icc 1 20).card : ℝ) := by
    rw [Nat.card_Icc]
    norm_num
  exact ⟨hsub, hcard, hasPairwiseSumTriple_of_card_ge hsub hcard⟩

end Papers.arxiv_2606_29361
