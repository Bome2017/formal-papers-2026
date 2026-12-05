module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Binięda, Michał Dębski, Grzegorz
   Gutowski, Mateusz Milewski, "How to Construct High Barrycades", arXiv:2609.24373,
   https://arxiv.org/abs/2609.24373. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.Barrycade.Completion

import Mathlib.Tactic.Linarith

/-!
# Breakfree Corral Construction of Order `n ≥ 2 * h`

Explicit fence-based construction of breakfree corrals of arbitrary positive height `h` and order
`n ≥ 2 * h`, proving the order-`2 * h` corral existence theorem and its padding extension to all
larger orders.

## Main declarations

- `Papers.arxiv_2609_24373.corralBaseFence`: base brick fence of height `h` using every brick
  width in `{1, ..., 2 * h} \ {h}` in a unique row (`rowSum_corralBaseFence`,
  `mem_bricks_corralBaseFence_iff`, `disjoint_bricks_corralBaseFence`,
  `isProperFence_corralBaseFence`, `isSkewed_corralBaseFence`, `isBreakfree_corralBaseFence`,
  `mem_allPartialSums_corralBaseFence_iff`, `mem_interiorPartialSums_corralBaseFence_iff`).
- `Papers.arxiv_2609_24373.corralRotatingFence`: rotating fence obtained by appending brick `[h]`
  to row `0` of `corralBaseFence h` (`isProperFence_corralRotatingFence`,
  `mem_bricks_corralRotatingFence_iff`, `disjoint_bricks_corralRotatingFence`,
  `isLeftSkewed_corralRotatingFence`, `rightBoundary_corralRotatingFence`,
  `isRightSkewed_rotate_corralRotatingFence`, `isBreakfree_corralRotatingFence`).
- `Papers.arxiv_2609_24373.corralOrderFence`: skewed breakfree order-`2 * h` fence obtained by
  `h`-fold cyclic concatenation of `corralRotatingFence h` (`isBreakfree_corralOrderFence`,
  `isSkewed_corralOrderFence`, `isProperFence_corralOrderFence`, `mem_bricks_corralOrderFence_iff`,
  `shift_corralOrderFence`, `rowSum_corralOrderFence`).
- `Papers.arxiv_2609_24373.corralPaddedFence`: breakfree full order-`n` fence obtained by safely
  concatenating `BrickFence.monoRangeFence h (2 * h + 1) (n + 1)` with `corralOrderFence h`
  (`isBreakfree_corralPaddedFence`, `isProperFence_corralPaddedFence`,
  `mem_bricks_corralPaddedFence_iff`, `shift_corralPaddedFence`).
- `Papers.arxiv_2609_24373.thm_corral`: for all `1 ≤ h` and `2 * h ≤ n`, there exists a
  breakfree corral of height `h` and order `n`.
- `Papers.arxiv_2609_24373.forall_order_hasBreakfreeCorral_of_optimal`: any optimal-order
  breakfree corral of height `h ≥ 1` and order `2 * h - 1` extends to all orders `n ≥ 2 * h - 1`.

## Source correspondence

`main.tex` (arXiv:2609.24373):
- `\label{sec:corral}`: `corralBaseFence`, `corralRotatingFence`, `corralOrderFence`,
  `corralPaddedFence`, and their structural properties.
- `\label{thm:corral}`: `thm_corral`.
- `\label{sec:intro}`, `\label{cnj:corral}`: `forall_order_hasBreakfreeCorral_of_optimal`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_24373

open PaperLib.Combinatorics

/-! ### 1. Base Fence -/

section BaseFence

/-- The base brick fence of height `h` and order `2 * h`. Row `r` (`i = r.1 + 1`) has left
shift `r.1 + 1` and brick list `[2 * h]` when `r = 0`, `[2 * h - 2 * r.1, 2 * r.1]` when
`1 ≤ r.1` and `2 * (r.1 + 1) ≤ h + 1`, and `[2 * h - 2 * r.1 - 1, 2 * r.1 + 1]` otherwise. -/
def corralBaseFence (h : ℕ) : BrickFence h where
  shift r := (r.1 : ℤ) + 1
  bricks r :=
    if r.1 = 0 then [2 * h]
    else if 2 * (r.1 + 1) ≤ h + 1 then [2 * h - 2 * r.1, 2 * r.1]
    else [2 * h - 2 * r.1 - 1, 2 * r.1 + 1]

lemma corralBaseFence_bricks_def (h : ℕ) (r : Fin h) :
    (corralBaseFence h).bricks r =
      if r.1 = 0 then [2 * h]
      else if 2 * (r.1 + 1) ≤ h + 1 then [2 * h - 2 * r.1, 2 * r.1]
      else [2 * h - 2 * r.1 - 1, 2 * r.1 + 1] := rfl

@[simp, grind =]
lemma corralBaseFence_shift (h : ℕ) (r : Fin h) :
    (corralBaseFence h).shift r = (r.1 : ℤ) + 1 := rfl

lemma corralBaseFence_bricks_zero {h : ℕ} {r : Fin h} (hr : r.1 = 0) :
    (corralBaseFence h).bricks r = [2 * h] := by
  simp only [corralBaseFence_bricks_def, hr, ↓reduceIte]

lemma corralBaseFence_bricks_first {h : ℕ} {r : Fin h} (hr0 : r.1 ≠ 0)
    (hr1 : 2 * (r.1 + 1) ≤ h + 1) :
    (corralBaseFence h).bricks r = [2 * h - 2 * r.1, 2 * r.1] := by
  simp only [corralBaseFence_bricks_def, hr0, hr1, ↓reduceIte]

lemma corralBaseFence_bricks_second {h : ℕ} {r : Fin h} (hr0 : r.1 ≠ 0)
    (hr1 : h + 1 < 2 * (r.1 + 1)) :
    (corralBaseFence h).bricks r = [2 * h - 2 * r.1 - 1, 2 * r.1 + 1] := by
  have hnot : ¬ 2 * (r.1 + 1) ≤ h + 1 := by omega
  simp only [corralBaseFence_bricks_def, hr0, hnot, ↓reduceIte]

/-- Every row of `corralBaseFence h` has total brick width `2 * h`. -/
@[simp, grind =]
theorem rowSum_corralBaseFence (h : ℕ) (r : Fin h) :
    (corralBaseFence h).rowSum r = 2 * h := by
  rw [BrickFence.rowSum_def]
  by_cases hr0 : r.1 = 0
  · rw [corralBaseFence_bricks_zero hr0]
    simp
  · by_cases hr1 : 2 * (r.1 + 1) ≤ h + 1
    · rw [corralBaseFence_bricks_first hr0 hr1]
      have hle : r.1 < h := r.isLt
      simp only [List.sum_cons, List.sum_nil, add_zero]
      omega
    · rw [corralBaseFence_bricks_second hr0 (by omega)]
      have hle : r.1 < h := r.isLt
      simp only [List.sum_cons, List.sum_nil, add_zero]
      omega

/-- Every row `r` of `corralBaseFence h` has right boundary `2 * h + r.1 + 1`. -/
@[simp, grind =]
theorem rightBoundary_corralBaseFence (h : ℕ) (r : Fin h) :
    (corralBaseFence h).rightBoundary r = (2 * h : ℤ) + r.1 + 1 := by
  rw [BrickFence.rightBoundary_def, corralBaseFence_shift, rowSum_corralBaseFence]
  push_cast
  ring

/-- The partial sums of row `0` in `corralBaseFence h` are `[1, 2 * h + 1]`. -/
lemma rowPartialSums_corralBaseFence_zero {h : ℕ} {r : Fin h} (hr : r.1 = 0) :
    (corralBaseFence h).rowPartialSums r = [(1 : ℤ), (2 * h : ℤ) + 1] := by
  rw [BrickFence.rowPartialSums_def, corralBaseFence_shift, corralBaseFence_bricks_zero hr,
    hr, intScanl_cons, intScanl_nil]
  simp only [Nat.cast_zero, zero_add, Nat.cast_mul, Nat.cast_ofNat]
  congr 1
  congr 1
  ring

/-- The partial sums of a first-regime row `r` (`1 ≤ r.1` and `2 * (r.1 + 1) ≤ h + 1`) in
`corralBaseFence h`. -/
lemma rowPartialSums_corralBaseFence_first {h : ℕ} {r : Fin h} (hr0 : r.1 ≠ 0)
    (hr1 : 2 * (r.1 + 1) ≤ h + 1) :
    (corralBaseFence h).rowPartialSums r =
      [(r.1 : ℤ) + 1, (2 * h : ℤ) - r.1 + 1, (2 * h : ℤ) + r.1 + 1] := by
  have hle : r.1 < h := r.isLt
  rw [BrickFence.rowPartialSums_def, corralBaseFence_shift,
    corralBaseFence_bricks_first hr0 hr1, intScanl_cons, intScanl_cons, intScanl_nil]
  congr 1
  congr 1
  · omega
  · congr 1
    omega

/-- The partial sums of a second-regime row `r` (`1 ≤ r.1` and `h + 1 < 2 * (r.1 + 1)`) in
`corralBaseFence h`. -/
lemma rowPartialSums_corralBaseFence_second {h : ℕ} {r : Fin h} (hr0 : r.1 ≠ 0)
    (hr1 : h + 1 < 2 * (r.1 + 1)) :
    (corralBaseFence h).rowPartialSums r =
      [(r.1 : ℤ) + 1, (2 * h : ℤ) - r.1, (2 * h : ℤ) + r.1 + 1] := by
  have hle : r.1 < h := r.isLt
  rw [BrickFence.rowPartialSums_def, corralBaseFence_shift,
    corralBaseFence_bricks_second hr0 hr1, intScanl_cons, intScanl_cons, intScanl_nil]
  congr 1
  congr 1
  · omega
  · congr 1
    omega

private lemma mem_corralBaseFence_bricks_bounds {h : ℕ} {r : Fin h} {b : ℕ}
    (hb : b ∈ (corralBaseFence h).bricks r) :
    1 ≤ b ∧ b ≤ 2 * h ∧ b ≠ h := by
  have hrlt : r.1 < h := r.isLt
  by_cases hr0 : r.1 = 0
  · rw [corralBaseFence_bricks_zero hr0, List.mem_singleton] at hb
    omega
  · by_cases hr1 : 2 * (r.1 + 1) ≤ h + 1
    · rw [corralBaseFence_bricks_first hr0 hr1, List.mem_cons, List.mem_singleton] at hb
      omega
    · rw [corralBaseFence_bricks_second hr0 (by omega), List.mem_cons, List.mem_singleton] at hb
      omega

/-- `corralBaseFence h` uses every integer width from `1` to `2 * h` except `h`. -/
theorem mem_bricks_corralBaseFence_iff (h b : ℕ) :
    (∃ r : Fin h, b ∈ (corralBaseFence h).bricks r) ↔ 1 ≤ b ∧ b ≤ 2 * h ∧ b ≠ h := by
  constructor
  · rintro ⟨r, hr⟩
    exact mem_corralBaseFence_bricks_bounds hr
  · rintro ⟨hb1, hb2, hbh⟩
    by_cases htop : b = 2 * h
    · subst htop
      refine ⟨⟨0, by omega⟩, ?_⟩
      rw [corralBaseFence_bricks_zero rfl]
      simp
    · rcases Nat.even_or_odd b with ⟨k, hk_eq⟩ | ⟨k, hk_eq⟩
      · have hb_eq : b = 2 * k := by omega
        by_cases hk : 2 * k < h
        · have hk_lt : k < h := by omega
          have hk0 : k ≠ 0 := by omega
          have hk1 : 2 * (k + 1) ≤ h + 1 := by omega
          refine ⟨⟨k, hk_lt⟩, ?_⟩
          rw [corralBaseFence_bricks_first (r := ⟨k, hk_lt⟩) hk0 hk1]
          simp [hb_eq]
        · have hk_lt : h - k < h := by omega
          have hk0 : h - k ≠ 0 := by omega
          have hk1 : 2 * (h - k + 1) ≤ h + 1 := by omega
          refine ⟨⟨h - k, hk_lt⟩, ?_⟩
          rw [corralBaseFence_bricks_first (r := ⟨h - k, hk_lt⟩) hk0 hk1]
          have hsub : 2 * h - 2 * (h - k) = b := by omega
          simp [hsub]
      · have hb_eq : b = 2 * k + 1 := hk_eq
        by_cases hk : h < 2 * k + 1
        · have hk_lt : k < h := by omega
          have hk0 : k ≠ 0 := by omega
          have hk1 : h + 1 < 2 * (k + 1) := by omega
          refine ⟨⟨k, hk_lt⟩, ?_⟩
          rw [corralBaseFence_bricks_second (r := ⟨k, hk_lt⟩) hk0 hk1]
          simp [hb_eq]
        · have hk_lt : h - 1 - k < h := by omega
          have hk0 : h - 1 - k ≠ 0 := by omega
          have hk1 : h + 1 < 2 * (h - 1 - k + 1) := by omega
          refine ⟨⟨h - 1 - k, hk_lt⟩, ?_⟩
          rw [corralBaseFence_bricks_second (r := ⟨h - 1 - k, hk_lt⟩) hk0 hk1]
          have hsub : 2 * h - 2 * (h - 1 - k) - 1 = b := by omega
          simp [hsub]

/-- Distinct rows of `corralBaseFence h` use disjoint sets of brick widths. -/
theorem disjoint_bricks_corralBaseFence {h : ℕ} {r₁ r₂ : Fin h} (hne : r₁ ≠ r₂) :
    List.Disjoint ((corralBaseFence h).bricks r₁) ((corralBaseFence h).bricks r₂) := by
  intro b hb₁ hb₂
  have h1 := r₁.isLt
  have h2 := r₂.isLt
  have hne' : r₁.1 ≠ r₂.1 := fun heq ↦ hne (Fin.ext heq)
  by_cases hr10 : r₁.1 = 0 <;> by_cases hr20 : r₂.1 = 0
  · exact hne' (by omega)
  · rw [corralBaseFence_bricks_zero hr10, List.mem_singleton] at hb₁
    subst hb₁
    by_cases hr21 : 2 * (r₂.1 + 1) ≤ h + 1
    · rw [corralBaseFence_bricks_first hr20 hr21, List.mem_cons, List.mem_singleton] at hb₂
      omega
    · rw [corralBaseFence_bricks_second hr20 (by omega), List.mem_cons, List.mem_singleton] at hb₂
      omega
  · rw [corralBaseFence_bricks_zero hr20, List.mem_singleton] at hb₂
    subst hb₂
    by_cases hr11 : 2 * (r₁.1 + 1) ≤ h + 1
    · rw [corralBaseFence_bricks_first hr10 hr11, List.mem_cons, List.mem_singleton] at hb₁
      omega
    · rw [corralBaseFence_bricks_second hr10 (by omega), List.mem_cons, List.mem_singleton] at hb₁
      omega
  · by_cases hr11 : 2 * (r₁.1 + 1) ≤ h + 1 <;> by_cases hr21 : 2 * (r₂.1 + 1) ≤ h + 1
    · rw [corralBaseFence_bricks_first hr10 hr11, List.mem_cons, List.mem_singleton] at hb₁
      rw [corralBaseFence_bricks_first hr20 hr21, List.mem_cons, List.mem_singleton] at hb₂
      omega
    · rw [corralBaseFence_bricks_first hr10 hr11, List.mem_cons, List.mem_singleton] at hb₁
      rw [corralBaseFence_bricks_second hr20 (by omega),
        List.mem_cons, List.mem_singleton] at hb₂
      omega
    · rw [corralBaseFence_bricks_second hr10 (by omega),
        List.mem_cons, List.mem_singleton] at hb₁
      rw [corralBaseFence_bricks_first hr20 hr21, List.mem_cons, List.mem_singleton] at hb₂
      omega
    · rw [corralBaseFence_bricks_second hr10 (by omega),
        List.mem_cons, List.mem_singleton] at hb₁
      rw [corralBaseFence_bricks_second hr20 (by omega),
        List.mem_cons, List.mem_singleton] at hb₂
      omega

/-- Every brick width in `{1, ..., 2 * h} \ {h}` appears in a unique row of
`corralBaseFence h`. -/
theorem existsUnique_mem_bricks_corralBaseFence {h b : ℕ} (hb1 : 1 ≤ b) (hb2 : b ≤ 2 * h)
    (hbh : b ≠ h) :
    ∃! r : Fin h, b ∈ (corralBaseFence h).bricks r := by
  obtain ⟨r, hr⟩ := (mem_bricks_corralBaseFence_iff h b).mpr ⟨hb1, hb2, hbh⟩
  refine ⟨r, hr, fun r' hr' ↦ ?_⟩
  dsimp only at hr'
  by_contra hne
  exact disjoint_bricks_corralBaseFence hne hr' hr

/-- `corralBaseFence h` is a proper brick fence of order `2 * h`. -/
theorem isProperFence_corralBaseFence (h : ℕ) : (corralBaseFence h).IsProperFence (2 * h) := by
  rw [BrickFence.isProperFence_iff, BrickFence.isPosBricks_iff, BrickFence.isDistinctBricks_iff,
    BrickFence.isBricksLe_iff]
  refine ⟨fun r b hb ↦ (mem_corralBaseFence_bricks_bounds hb).1, fun r ↦ ?_,
    fun r b hb ↦ (mem_corralBaseFence_bricks_bounds hb).2.1⟩
  have hrlt : r.1 < h := r.isLt
  by_cases hr0 : r.1 = 0
  · rw [corralBaseFence_bricks_zero hr0]
    exact List.nodup_singleton _
  · by_cases hr1 : 2 * (r.1 + 1) ≤ h + 1
    · rw [corralBaseFence_bricks_first hr0 hr1, List.nodup_cons]
      refine ⟨?_, List.nodup_singleton _⟩
      rw [List.mem_singleton]
      omega
    · rw [corralBaseFence_bricks_second hr0 (by omega), List.nodup_cons]
      refine ⟨?_, List.nodup_singleton _⟩
      rw [List.mem_singleton]
      omega

/-- `corralBaseFence h` is skewed. -/
theorem isSkewed_corralBaseFence (h : ℕ) : (corralBaseFence h).IsSkewed := by
  apply BrickFence.isSkewed_of_isLeftSkewed_rowSum_eq
  · rw [BrickFence.isLeftSkewed_iff]
    intro i hi
    simp only [corralBaseFence_shift, Nat.cast_add, Nat.cast_one]
  · intro i j
    rw [rowSum_corralBaseFence, rowSum_corralBaseFence]

private lemma mem_rowPartialSums_corralBaseFence_iff {h : ℕ} {r : Fin h} {s : ℤ}
    (hs : s ∈ (corralBaseFence h).rowPartialSums r) :
    s = (r.1 : ℤ) + 1 ∨ s = (2 * h : ℤ) + r.1 + 1 ∨
      (r.1 ≠ 0 ∧ 2 * (r.1 + 1) ≤ h + 1 ∧ s = (2 * h : ℤ) - r.1 + 1) ∨
      (r.1 ≠ 0 ∧ h + 1 < 2 * (r.1 + 1) ∧ s = (2 * h : ℤ) - r.1) := by
  by_cases hr0 : r.1 = 0
  · rw [rowPartialSums_corralBaseFence_zero hr0, List.mem_cons, List.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact Or.inl (by simp [hr0])
    · exact Or.inr (Or.inl (by simp [hr0]))
  · by_cases hr1 : 2 * (r.1 + 1) ≤ h + 1
    · rw [rowPartialSums_corralBaseFence_first hr0 hr1, List.mem_cons, List.mem_cons,
        List.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl ⟨hr0, hr1, rfl⟩))
      · exact Or.inr (Or.inl rfl)
    · rw [rowPartialSums_corralBaseFence_second hr0 (by omega), List.mem_cons, List.mem_cons,
        List.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr ⟨hr0, by omega, rfl⟩))
      · exact Or.inr (Or.inl rfl)

/-- Exact characterization of the partial sums of `corralBaseFence h`: they consist of `[1, h]`
on the left boundary, `[2 * h + 1, 3 * h]` on the right boundary, and the `h - 1` interior values
`[h + 1, 2 * h] \ {h + 1 + h / 2}`. -/
theorem mem_allPartialSums_corralBaseFence_iff (h : ℕ) (s : ℤ) :
    s ∈ (corralBaseFence h).allPartialSums ↔
      (1 ≤ s ∧ s ≤ h) ∨
      (h + 1 ≤ s ∧ s ≤ 2 * h ∧ s ≠ (h : ℤ) + 1 + (h / 2 : ℕ)) ∨
      (2 * h + 1 ≤ s ∧ s ≤ 3 * h) := by
  rw [BrickFence.mem_allPartialSums_iff]
  constructor
  · rintro ⟨r, hr⟩
    have hrlt : (r.1 : ℤ) < h := Int.ofNat_lt.mpr r.isLt
    rcases mem_rowPartialSums_corralBaseFence_iff hr with
      rfl | rfl | ⟨hr0, hr1, rfl⟩ | ⟨hr0, hr1, rfl⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · refine Or.inr (Or.inl ⟨by omega, by omega, ?_⟩)
      omega
    · refine Or.inr (Or.inl ⟨by omega, by omega, ?_⟩)
      omega
  · rintro (⟨h1, h2⟩ | ⟨h1, h2, hne⟩ | ⟨h1, h2⟩)
    · refine ⟨⟨(s - 1).toNat, by omega⟩, ?_⟩
      have hsh : (corralBaseFence h).shift ⟨(s - 1).toNat, by omega⟩ = s := by
        rw [corralBaseFence_shift]
        dsimp only
        omega
      have hmem := (corralBaseFence h).shift_mem_rowPartialSums ⟨(s - 1).toNat, by omega⟩
      rwa [hsh] at hmem
    · by_cases hgt : (h : ℤ) + 1 + (h / 2 : ℕ) < s
      · let k : ℕ := (2 * h + 1 - s).toNat
        have hk_lt : k < h := by dsimp [k]; omega
        have hk0 : k ≠ 0 := by dsimp [k]; omega
        have hk1 : 2 * (k + 1) ≤ h + 1 := by dsimp [k]; omega
        refine ⟨⟨k, hk_lt⟩, ?_⟩
        rw [rowPartialSums_corralBaseFence_first (r := ⟨k, hk_lt⟩) hk0 hk1]
        simp only [List.mem_cons, List.mem_nil_iff, or_false]
        right; left
        dsimp [k]
        omega
      · let k : ℕ := (2 * h - s).toNat
        have hk_lt : k < h := by dsimp [k]; omega
        have hk0 : k ≠ 0 := by dsimp [k]; omega
        have hk1 : h + 1 < 2 * (k + 1) := by dsimp [k]; omega
        refine ⟨⟨k, hk_lt⟩, ?_⟩
        rw [rowPartialSums_corralBaseFence_second (r := ⟨k, hk_lt⟩) hk0 hk1]
        simp only [List.mem_cons, List.mem_nil_iff, or_false]
        right; left
        dsimp [k]
        omega
    · refine ⟨⟨(s - (2 * h + 1)).toNat, by omega⟩, ?_⟩
      have hrb : (corralBaseFence h).rightBoundary ⟨(s - (2 * h + 1)).toNat, by omega⟩ = s := by
        rw [rightBoundary_corralBaseFence]
        dsimp only
        omega
      have hmem := (corralBaseFence h).rightBoundary_mem_rowPartialSums
        ⟨(s - (2 * h + 1)).toNat, by omega⟩
      rwa [hrb] at hmem

/-- The interior partial sums of `corralBaseFence h` (from rows `1, ..., h - 1`) characterize
exactly `[h + 1, 2 * h] \ {h + 1 + h / 2}`. -/
theorem mem_interiorPartialSums_corralBaseFence_iff (h : ℕ) (s : ℤ) :
    s ∈ (List.finRange h).flatMap
        (fun r ↦ ((corralBaseFence h).rowPartialSums r).dropLast.tail) ↔
      (h : ℤ) + 1 ≤ s ∧ s ≤ 2 * h ∧ s ≠ (h : ℤ) + 1 + (h / 2 : ℕ) := by
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨r, _, hs⟩
    have hrlt : (r.1 : ℤ) < h := Int.ofNat_lt.mpr r.isLt
    have hdiv1 : 2 * (h / 2) ≤ h := by omega
    have hdiv2 : h ≤ 2 * (h / 2) + 1 := by omega
    have hdiv1' : 2 * ((h / 2 : ℕ) : ℤ) ≤ (h : ℤ) := by exact_mod_cast hdiv1
    have hdiv2' : (h : ℤ) ≤ 2 * ((h / 2 : ℕ) : ℤ) + 1 := by exact_mod_cast hdiv2
    by_cases hr0 : r.1 = 0
    · rw [rowPartialSums_corralBaseFence_zero hr0] at hs
      simp at hs
    · by_cases hr1 : 2 * (r.1 + 1) ≤ h + 1
      · have hr1' : 2 * ((r.1 : ℤ) + 1) ≤ h + 1 := by exact_mod_cast hr1
        rw [rowPartialSums_corralBaseFence_first hr0 hr1] at hs
        simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton,
          List.tail_cons, List.mem_singleton] at hs
        subst hs
        omega
      · have hr1' : (h : ℤ) + 1 < 2 * ((r.1 : ℤ) + 1) := by
          exact_mod_cast (by omega : h + 1 < 2 * (r.1 + 1))
        rw [rowPartialSums_corralBaseFence_second hr0 (by omega)] at hs
        simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton,
          List.tail_cons, List.mem_singleton] at hs
        subst hs
        omega
  · rintro ⟨h1, h2, hne⟩
    by_cases hgt : (h : ℤ) + 1 + (h / 2 : ℕ) < s
    · let k : ℕ := (2 * h + 1 - s).toNat
      have hk_lt : k < h := by dsimp [k]; omega
      refine ⟨⟨k, hk_lt⟩, List.mem_finRange _, ?_⟩
      rw [rowPartialSums_corralBaseFence_first (r := ⟨k, hk_lt⟩) (by dsimp [k]; omega)
        (by dsimp [k]; omega)]
      simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton,
        List.tail_cons, List.mem_singleton]
      dsimp [k]
      omega
    · let k : ℕ := (2 * h - s).toNat
      have hk_lt : k < h := by dsimp [k]; omega
      refine ⟨⟨k, hk_lt⟩, List.mem_finRange _, ?_⟩
      rw [rowPartialSums_corralBaseFence_second (r := ⟨k, hk_lt⟩) (by dsimp [k]; omega)
        (by dsimp [k]; omega)]
      simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton,
        List.tail_cons, List.mem_singleton]
      dsimp [k]
      omega

private lemma nodup_triple {a b c : ℤ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    [a, b, c].Nodup := by
  rw [List.nodup_cons, List.nodup_cons]
  refine ⟨?_, ?_, List.nodup_singleton _⟩
  · simp only [List.mem_cons, List.mem_nil_iff, or_false]
    omega
  · rw [List.mem_singleton]
    omega

/-- `corralBaseFence h` is breakfree. -/
theorem isBreakfree_corralBaseFence (h : ℕ) : (corralBaseFence h).IsBreakfree := by
  rw [BrickFence.isBreakfree_iff_forall]
  constructor
  · intro r
    have hrlt : (r.1 : ℤ) < h := Int.ofNat_lt.mpr r.isLt
    by_cases hr0 : r.1 = 0
    · rw [rowPartialSums_corralBaseFence_zero hr0, List.nodup_cons]
      refine ⟨?_, List.nodup_singleton _⟩
      rw [List.mem_singleton]
      omega
    · by_cases hr1 : 2 * (r.1 + 1) ≤ h + 1
      · rw [rowPartialSums_corralBaseFence_first hr0 hr1]
        exact nodup_triple (by omega) (by omega) (by omega)
      · rw [rowPartialSums_corralBaseFence_second hr0 (by omega)]
        exact nodup_triple (by omega) (by omega) (by omega)
  · intro r₁ r₂ hne s hs₁ hs₂
    have h1 := Int.ofNat_lt.mpr r₁.isLt
    have h2 := Int.ofNat_lt.mpr r₂.isLt
    have hne' : r₁.1 ≠ r₂.1 := fun heq ↦ hne (Fin.ext heq)
    rcases mem_rowPartialSums_corralBaseFence_iff hs₁ with
      rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
      rcases mem_rowPartialSums_corralBaseFence_iff hs₂ with
        hs | hs | ⟨_, _, hs⟩ | ⟨_, _, hs⟩ <;>
      omega

/-- There are `h - 1` distinct interior partial sums in `corralBaseFence h`. -/
theorem nodup_and_length_interiorPartialSums_corralBaseFence (h : ℕ) :
    let L := (List.finRange h).flatMap
      (fun r ↦ ((corralBaseFence h).rowPartialSums r).dropLast.tail)
    L.Nodup ∧ L.length = h - 1 := by
  constructor
  · have hsub : List.Sublist
        ((List.finRange h).flatMap (fun r ↦ ((corralBaseFence h).rowPartialSums r).dropLast.tail))
        (corralBaseFence h).allPartialSums := by
      rw [BrickFence.allPartialSums_def]
      exact List.Sublist.flatMap_right (List.finRange h) fun r _ ↦
        (List.tail_sublist _).trans (List.dropLast_sublist _)
    exact hsub.nodup ((BrickFence.isBreakfree_iff (F := corralBaseFence h)).mp
      (isBreakfree_corralBaseFence h))
  · have hlen_row : ∀ r : Fin h,
        (((corralBaseFence h).rowPartialSums r).dropLast.tail).length =
          if r.1 = 0 then 0 else 1 := by
      intro r
      by_cases hr0 : r.1 = 0
      · rw [rowPartialSums_corralBaseFence_zero hr0]
        simp [hr0]
      · by_cases hr1 : 2 * (r.1 + 1) ≤ h + 1
        · rw [rowPartialSums_corralBaseFence_first hr0 hr1]
          simp [hr0]
        · rw [rowPartialSums_corralBaseFence_second hr0 (by omega)]
          simp [hr0]
    rw [List.length_flatMap]
    simp only [List.map_congr_left (fun r _ ↦ hlen_row r)]
    cases h with
    | zero => simp
    | succ m =>
      rw [List.finRange_succ, List.map_cons, List.sum_cons]
      simp only [Fin.val_zero, ↓reduceIte, zero_add]
      have h1 : ((List.finRange m).map Fin.succ).map (fun r : Fin (m + 1) ↦
          if r.1 = 0 then 0 else 1) = List.replicate m 1 := by
        rw [List.map_map]
        refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
        simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply, Fin.val_succ,
          Nat.succ_ne_zero, ↓reduceIte, List.getElem_replicate]
      rw [h1, List.sum_replicate, smul_eq_mul, mul_one]
      omega

end BaseFence

/-! ### 2. Rotating Fence -/

section RotatingFence

/-- The rotating fence of height `h` and order `2 * h`, obtained from `corralBaseFence h` by
appending the missing brick of width `h` to the end of row `0`. -/
def corralRotatingFence (h : ℕ) : BrickFence h where
  shift r := (corralBaseFence h).shift r
  bricks r :=
    if r.1 = 0 then (corralBaseFence h).bricks r ++ [h] else (corralBaseFence h).bricks r

lemma corralRotatingFence_bricks_def (h : ℕ) (r : Fin h) :
    (corralRotatingFence h).bricks r =
      if r.1 = 0 then (corralBaseFence h).bricks r ++ [h] else (corralBaseFence h).bricks r := rfl

@[simp, grind =]
lemma corralRotatingFence_shift (h : ℕ) (r : Fin h) :
    (corralRotatingFence h).shift r = (r.1 : ℤ) + 1 := rfl

lemma corralRotatingFence_bricks_zero {h : ℕ} {r : Fin h} (hr : r.1 = 0) :
    (corralRotatingFence h).bricks r = [2 * h, h] := by
  simp only [corralRotatingFence_bricks_def, hr, ↓reduceIte, corralBaseFence_bricks_zero hr]
  rfl

lemma corralRotatingFence_bricks_of_ne_zero {h : ℕ} {r : Fin h} (hr : r.1 ≠ 0) :
    (corralRotatingFence h).bricks r = (corralBaseFence h).bricks r := by
  simp only [corralRotatingFence_bricks_def, hr, ↓reduceIte]

/-- Total brick width of row `r` in `corralRotatingFence h`. -/
lemma rowSum_corralRotatingFence (h : ℕ) (r : Fin h) :
    (corralRotatingFence h).rowSum r = 2 * h + if r.1 = 0 then h else 0 := by
  rw [BrickFence.rowSum_def]
  by_cases hr : r.1 = 0
  · simp only [hr, ↓reduceIte, corralRotatingFence_bricks_zero hr, List.sum_cons, List.sum_nil,
      add_zero]
  · simp only [hr, ↓reduceIte, corralRotatingFence_bricks_of_ne_zero hr, ← BrickFence.rowSum_def,
      rowSum_corralBaseFence, add_zero]

/-- Right boundary coordinate of row `r` in `corralRotatingFence h`. -/
@[simp, grind =]
theorem rightBoundary_corralRotatingFence (h : ℕ) (r : Fin h) :
    (corralRotatingFence h).rightBoundary r =
      (2 * h + 1 : ℤ) + if r.1 = 0 then (h : ℤ) else (r.1 : ℤ) := by
  rw [BrickFence.rightBoundary_def, corralRotatingFence_shift, rowSum_corralRotatingFence]
  split_ifs with hr
  · rw [hr]
    push_cast
    ring
  · push_cast
    ring

lemma rowPartialSums_corralRotatingFence_zero {h : ℕ} {r : Fin h} (hr : r.1 = 0) :
    (corralRotatingFence h).rowPartialSums r =
      [(1 : ℤ), (2 * h : ℤ) + 1, (3 * h : ℤ) + 1] := by
  rw [BrickFence.rowPartialSums_def, corralRotatingFence_shift,
    corralRotatingFence_bricks_zero hr, hr, intScanl_cons, intScanl_cons, intScanl_nil]
  simp only [Nat.cast_zero, zero_add, Nat.cast_mul, Nat.cast_ofNat]
  congr 1
  congr 1
  · ring
  · congr 1; ring

lemma rowPartialSums_corralRotatingFence_of_ne_zero {h : ℕ} {r : Fin h} (hr : r.1 ≠ 0) :
    (corralRotatingFence h).rowPartialSums r = (corralBaseFence h).rowPartialSums r := by
  rw [BrickFence.rowPartialSums_def, BrickFence.rowPartialSums_def, corralRotatingFence_shift,
    corralBaseFence_shift, corralRotatingFence_bricks_of_ne_zero hr]

/-- `corralRotatingFence h` uses every brick width from `1` to `2 * h`. -/
theorem mem_bricks_corralRotatingFence_iff (h b : ℕ) :
    (∃ r : Fin h, b ∈ (corralRotatingFence h).bricks r) ↔ 1 ≤ b ∧ b ≤ 2 * h := by
  constructor
  · rintro ⟨r, hr⟩
    by_cases hr0 : r.1 = 0
    · rw [corralRotatingFence_bricks_zero hr0, List.mem_cons, List.mem_singleton] at hr
      have hpos : 0 < h := r.pos
      omega
    · rw [corralRotatingFence_bricks_of_ne_zero hr0] at hr
      have hb := ((mem_bricks_corralBaseFence_iff h b).mp ⟨r, hr⟩)
      exact ⟨hb.1, hb.2.1⟩
  · rintro ⟨hb1, hb2⟩
    by_cases hbh : b = h
    · subst hbh
      refine ⟨⟨0, by omega⟩, ?_⟩
      rw [corralRotatingFence_bricks_zero rfl]
      simp
    · obtain ⟨r, hr⟩ := (mem_bricks_corralBaseFence_iff h b).mpr ⟨hb1, hb2, hbh⟩
      refine ⟨r, ?_⟩
      by_cases hr0 : r.1 = 0
      · rw [corralRotatingFence_bricks_zero hr0]
        rw [corralBaseFence_bricks_zero hr0, List.mem_singleton] at hr
        simp [hr]
      · rw [corralRotatingFence_bricks_of_ne_zero hr0]
        exact hr

/-- Distinct rows of `corralRotatingFence h` use disjoint sets of brick widths. -/
theorem disjoint_bricks_corralRotatingFence {h : ℕ} {r₁ r₂ : Fin h} (hne : r₁ ≠ r₂) :
    List.Disjoint ((corralRotatingFence h).bricks r₁) ((corralRotatingFence h).bricks r₂) := by
  intro b hb₁ hb₂
  by_cases hr1 : r₁.1 = 0 <;> by_cases hr2 : r₂.1 = 0
  · exact hne (Fin.ext (by omega))
  · rw [corralRotatingFence_bricks_of_ne_zero hr2] at hb₂
    have hb2_ne := ((mem_bricks_corralBaseFence_iff h b).mp ⟨r₂, hb₂⟩).2.2
    rw [corralRotatingFence_bricks_zero hr1, List.mem_cons, List.mem_singleton] at hb₁
    rcases hb₁ with rfl | rfl
    · have hb_zero : 2 * h ∈ (corralBaseFence h).bricks r₁ := by
        rw [corralBaseFence_bricks_zero hr1]
        simp
      exact disjoint_bricks_corralBaseFence hne hb_zero hb₂
    · exact hb2_ne rfl
  · rw [corralRotatingFence_bricks_of_ne_zero hr1] at hb₁
    have hb1_ne := ((mem_bricks_corralBaseFence_iff h b).mp ⟨r₁, hb₁⟩).2.2
    rw [corralRotatingFence_bricks_zero hr2, List.mem_cons, List.mem_singleton] at hb₂
    rcases hb₂ with rfl | rfl
    · have hb_zero : 2 * h ∈ (corralBaseFence h).bricks r₂ := by
        rw [corralBaseFence_bricks_zero hr2]
        simp
      exact disjoint_bricks_corralBaseFence hne hb₁ hb_zero
    · exact hb1_ne rfl
  · rw [corralRotatingFence_bricks_of_ne_zero hr1] at hb₁
    rw [corralRotatingFence_bricks_of_ne_zero hr2] at hb₂
    exact disjoint_bricks_corralBaseFence hne hb₁ hb₂

/-- `corralRotatingFence h` is a proper brick fence of order `2 * h`. -/
theorem isProperFence_corralRotatingFence (h : ℕ) :
    (corralRotatingFence h).IsProperFence (2 * h) := by
  have hbase := isProperFence_corralBaseFence h
  rw [BrickFence.isProperFence_iff, BrickFence.isPosBricks_iff, BrickFence.isDistinctBricks_iff,
    BrickFence.isBricksLe_iff] at hbase ⊢
  refine ⟨fun r b hb ↦ ?_, fun r ↦ ?_, fun r b hb ↦ ?_⟩
  · exact ((mem_bricks_corralRotatingFence_iff h b).mp ⟨r, hb⟩).1
  · by_cases hr0 : r.1 = 0
    · rw [corralRotatingFence_bricks_zero hr0, List.nodup_cons]
      have hpos : 0 < h := r.pos
      refine ⟨?_, List.nodup_singleton _⟩
      rw [List.mem_singleton]
      omega
    · rw [corralRotatingFence_bricks_of_ne_zero hr0]
      exact hbase.2.1 r
  · exact ((mem_bricks_corralRotatingFence_iff h b).mp ⟨r, hb⟩).2

/-- `corralRotatingFence h` is left-skewed. -/
theorem isLeftSkewed_corralRotatingFence (h : ℕ) : (corralRotatingFence h).IsLeftSkewed := by
  rw [BrickFence.isLeftSkewed_iff]
  intro i hi
  simp only [corralRotatingFence_shift, Nat.cast_add, Nat.cast_one]

/-- For `h ≥ 2`, `corralRotatingFence h` is not right-skewed. -/
theorem not_isRightSkewed_corralRotatingFence {h : ℕ} (hh : 2 ≤ h) :
    ¬ (corralRotatingFence h).IsRightSkewed := by
  rw [BrickFence.isRightSkewed_iff]
  intro hR
  have hstep := hR 0 (by omega)
  simp only [rightBoundary_corralRotatingFence, ↓reduceIte] at hstep
  omega

/-- Rotating `corralRotatingFence h` yields a right-skewed fence. -/
theorem isRightSkewed_rotate_corralRotatingFence (h : ℕ) :
    (corralRotatingFence h).rotate.IsRightSkewed :=
  BrickFence.isRightSkewed_rotate_of _ (2 * h + 1) (rightBoundary_corralRotatingFence h)

/-- For `h ≥ 2`, rotating `corralRotatingFence h` destroys left-skewness. -/
theorem not_isLeftSkewed_rotate_corralRotatingFence {h : ℕ} (hh : 2 ≤ h) :
    ¬ (corralRotatingFence h).rotate.IsLeftSkewed := by
  rw [BrickFence.isLeftSkewed_iff]
  intro hL
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  have hne : (⟨m - 1, by omega⟩ : Fin (m + 1)) ≠ Fin.last m := by
    intro heq
    have hv := congrArg Fin.val heq
    simp at hv
    omega
  have hstep := hL (m - 1) (by omega)
  simp only [BrickFence.rotate_shift, corralRotatingFence_shift] at hstep
  have hpred : (⟨m - 1 + 1, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp; omega)
  rw [hpred, finRotate_last, coe_finRotate_of_ne_last hne] at hstep
  simp only [Fin.val_zero] at hstep
  omega

/-- `corralRotatingFence h` is breakfree. -/
theorem isBreakfree_corralRotatingFence (h : ℕ) : (corralRotatingFence h).IsBreakfree := by
  have hbf_base := isBreakfree_corralBaseFence h
  rw [BrickFence.isBreakfree_iff_forall] at hbf_base ⊢
  constructor
  · intro r
    by_cases hr0 : r.1 = 0
    · rw [rowPartialSums_corralRotatingFence_zero hr0]
      have hpos : 0 < h := r.pos
      exact nodup_triple (by omega) (by omega) (by omega)
    · rw [rowPartialSums_corralRotatingFence_of_ne_zero hr0]
      exact hbf_base.1 r
  · intro r₁ r₂ hne s hs₁ hs₂
    have hs_bound : ∀ {r : Fin h} {x : ℤ},
        x ∈ (corralBaseFence h).rowPartialSums r → x ≤ 3 * h := by
      intro r x hx
      have hmem : x ∈ (corralBaseFence h).allPartialSums :=
        (corralBaseFence h).mem_allPartialSums_iff.mpr ⟨r, hx⟩
      rcases (mem_allPartialSums_corralBaseFence_iff h x).mp hmem with
        ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;> omega
    by_cases hr1 : r₁.1 = 0 <;> by_cases hr2 : r₂.1 = 0
    · exact hne (Fin.ext (by omega))
    · rw [rowPartialSums_corralRotatingFence_zero hr1, List.mem_cons, List.mem_cons,
        List.mem_singleton] at hs₁
      rw [rowPartialSums_corralRotatingFence_of_ne_zero hr2] at hs₂
      rcases hs₁ with rfl | rfl | rfl
      · have h0 : (1 : ℤ) ∈ (corralBaseFence h).rowPartialSums r₁ := by
          rw [rowPartialSums_corralBaseFence_zero hr1]; simp
        exact hbf_base.2 hne h0 hs₂
      · have h0 : (2 * h : ℤ) + 1 ∈ (corralBaseFence h).rowPartialSums r₁ := by
          rw [rowPartialSums_corralBaseFence_zero hr1]; simp
        exact hbf_base.2 hne h0 hs₂
      · have hle := hs_bound hs₂
        have hpos : 0 < h := r₁.pos
        omega
    · rw [rowPartialSums_corralRotatingFence_of_ne_zero hr1] at hs₁
      rw [rowPartialSums_corralRotatingFence_zero hr2, List.mem_cons, List.mem_cons,
        List.mem_singleton] at hs₂
      rcases hs₂ with rfl | rfl | rfl
      · have h0 : (1 : ℤ) ∈ (corralBaseFence h).rowPartialSums r₂ := by
          rw [rowPartialSums_corralBaseFence_zero hr2]; simp
        exact hbf_base.2 hne hs₁ h0
      · have h0 : (2 * h : ℤ) + 1 ∈ (corralBaseFence h).rowPartialSums r₂ := by
          rw [rowPartialSums_corralBaseFence_zero hr2]; simp
        exact hbf_base.2 hne hs₁ h0
      · have hle := hs_bound hs₁
        have hpos : 0 < h := r₂.pos
        omega
    · rw [rowPartialSums_corralRotatingFence_of_ne_zero hr1] at hs₁
      rw [rowPartialSums_corralRotatingFence_of_ne_zero hr2] at hs₂
      exact hbf_base.2 hne hs₁ hs₂

end RotatingFence

/-! ### 3. Order-`2 * h` Fence and Padding -/

section OrderAndPadding

/-- The order-`2 * h` corral fence obtained by `h`-fold cyclic concatenation of
`corralRotatingFence h`. -/
def corralOrderFence (h : ℕ) : BrickFence h :=
  (corralRotatingFence h).cyclicConcat (h - 1)

lemma corralOrderFence_def (h : ℕ) :
    corralOrderFence h = (corralRotatingFence h).cyclicConcat (h - 1) := rfl

/-- The left boundary shift of row `i` in `corralOrderFence h` is `i.1 + 1`. -/
@[simp, grind =]
theorem shift_corralOrderFence (h : ℕ) (i : Fin h) :
    (corralOrderFence h).shift i = (i.1 : ℤ) + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero i.pos.ne'
  rw [corralOrderFence_def, show m + 1 - 1 = m by omega, BrickFence.shift_cyclicConcat_last,
    corralRotatingFence_shift]

/-- `corralOrderFence h` is breakfree. -/
theorem isBreakfree_corralOrderFence (h : ℕ) : (corralOrderFence h).IsBreakfree := by
  cases h with
  | zero =>
    rw [BrickFence.isBreakfree_iff, BrickFence.allPartialSums_def]
    simp
  | succ m =>
    rw [corralOrderFence_def, show m + 1 - 1 = m by omega]
    exact BrickFence.isBreakfree_cyclicConcat (corralRotatingFence (m + 1)) (2 * (m + 1) + 1)
      (isBreakfree_corralRotatingFence (m + 1)) (rightBoundary_corralRotatingFence (m + 1))
      (isLeftSkewed_corralRotatingFence (m + 1)) m

/-- `corralOrderFence h` is skewed. -/
theorem isSkewed_corralOrderFence (h : ℕ) : (corralOrderFence h).IsSkewed := by
  cases h with
  | zero =>
    rw [BrickFence.isSkewed_iff, BrickFence.isLeftSkewed_iff, BrickFence.isRightSkewed_iff]
    exact ⟨fun i hi ↦ absurd hi (by omega), fun i hi ↦ absurd hi (by omega)⟩
  | succ m =>
    rw [corralOrderFence_def, show m + 1 - 1 = m by omega]
    exact BrickFence.isSkewed_cyclicConcat_last (corralRotatingFence (m + 1)) (2 * (m + 1) + 1)
      (rightBoundary_corralRotatingFence (m + 1)) (isLeftSkewed_corralRotatingFence (m + 1))

/-- `corralOrderFence h` is a proper fence of order `2 * h`. -/
theorem isProperFence_corralOrderFence (h : ℕ) : (corralOrderFence h).IsProperFence (2 * h) := by
  cases h with
  | zero =>
    rw [BrickFence.isProperFence_iff, BrickFence.isPosBricks_iff,
      BrickFence.isDistinctBricks_iff, BrickFence.isBricksLe_iff]
    exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ m =>
    rw [corralOrderFence_def, show m + 1 - 1 = m by omega]
    exact BrickFence.isProperFence_cyclicConcat (corralRotatingFence (m + 1))
      (isProperFence_corralRotatingFence (m + 1))
      (fun _ _ hne ↦ disjoint_bricks_corralRotatingFence hne) le_rfl

/-- Every row of `corralOrderFence h` contains every brick width from `1` to `2 * h`. -/
theorem mem_bricks_corralOrderFence_iff {h : ℕ} (i : Fin h) (b : ℕ) :
    b ∈ (corralOrderFence h).bricks i ↔ 1 ≤ b ∧ b ≤ 2 * h := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero i.pos.ne'
  constructor
  · intro hb
    have hprop := isProperFence_corralOrderFence (m + 1)
    rw [BrickFence.isProperFence_iff, BrickFence.isPosBricks_iff,
      BrickFence.isBricksLe_iff] at hprop
    exact ⟨hprop.1 i b hb, hprop.2.2 i b hb⟩
  · intro hb
    obtain ⟨r, hr⟩ := (mem_bricks_corralRotatingFence_iff (m + 1) b).mpr hb
    rw [corralOrderFence_def, show m + 1 - 1 = m by omega]
    exact BrickFence.mem_bricks_cyclicConcat_last_of_mem (corralRotatingFence (m + 1)) hr

/-- Every row of `corralOrderFence h` has total brick width `barrycadeWidth (2 * h)`. -/
@[simp, grind =]
theorem rowSum_corralOrderFence (h : ℕ) (i : Fin h) :
    (corralOrderFence h).rowSum i = barrycadeWidth (2 * h) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero i.pos.ne'
  rw [corralOrderFence_def, show m + 1 - 1 = m by omega, BrickFence.rowSum_cyclicConcat_last,
    Fin.sum_univ_succ]
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero,
    rowSum_corralRotatingFence]
  have hsum : ∑ _x : Fin m, (2 * (m + 1)) = m * (2 * (m + 1)) := by
    simp [Finset.sum_const, smul_eq_mul]
  rw [add_zero, hsum]
  change 2 * (m + 1) + (m + 1) + m * (2 * (m + 1)) = barrycadeWidth (2 * (m + 1))
  have hw := two_mul_barrycadeWidth (2 * (m + 1))
  have hmul : 2 * (2 * (m + 1) + (m + 1) + m * (2 * (m + 1))) =
      2 * (m + 1) * (2 * (m + 1) + 1) := by
    ring
  omega

/-- Every row `i` of `corralOrderFence h` has right boundary `barrycadeWidth (2 * h) + i.1 + 1`. -/
@[simp, grind =]
theorem rightBoundary_corralOrderFence (h : ℕ) (i : Fin h) :
    (corralOrderFence h).rightBoundary i = (barrycadeWidth (2 * h) : ℤ) + i.1 + 1 := by
  rw [BrickFence.rightBoundary_def, shift_corralOrderFence, rowSum_corralOrderFence]
  ring

/-- The padded fence of height `h` and order `n ≥ 2 * h`, obtained by safely concatenating
`monoRangeFence h (2 * h + 1) (n + 1)` with `corralOrderFence h`. -/
def corralPaddedFence (h n : ℕ) : BrickFence h :=
  (BrickFence.monoRangeFence h (2 * h + 1) (n + 1)).safeConcat (corralOrderFence h)

lemma corralPaddedFence_def (h n : ℕ) :
    corralPaddedFence h n =
      (BrickFence.monoRangeFence h (2 * h + 1) (n + 1)).safeConcat (corralOrderFence h) := rfl

/-- The left shift of row `i` in `corralPaddedFence h n` is `i.1 + 1`. -/
@[simp, grind =]
theorem shift_corralPaddedFence (h n : ℕ) (i : Fin h) :
    (corralPaddedFence h n).shift i = (i.1 : ℤ) + 1 := by
  rw [corralPaddedFence_def, BrickFence.safeConcat_shift, BrickFence.monoRangeFence_shift]

/-- `corralPaddedFence h n` is breakfree. -/
theorem isBreakfree_corralPaddedFence (h n : ℕ) : (corralPaddedFence h n).IsBreakfree := by
  rw [corralPaddedFence_def]
  exact BrickFence.isBreakfree_safeConcat
    (BrickFence.isBreakfree_monoRangeFence (by omega) (n + 1))
    (BrickFence.isSkewed_monoRangeFence h (2 * h + 1) (n + 1)).2
    (isBreakfree_corralOrderFence h)
    (isSkewed_corralOrderFence h).1

/-- For `2 * h ≤ n`, `corralPaddedFence h n` is a proper fence of order `n`. -/
theorem isProperFence_corralPaddedFence {h n : ℕ} (hn : 2 * h ≤ n) :
    (corralPaddedFence h n).IsProperFence n := by
  rw [corralPaddedFence_def]
  have hmono : (BrickFence.monoRangeFence h (2 * h + 1) (n + 1)).IsProperFence n :=
    BrickFence.isProperFence_monoRangeFence (by omega) le_rfl
  have hord : (corralOrderFence h).IsProperFence n := by
    have h0 := isProperFence_corralOrderFence h
    rw [BrickFence.isProperFence_iff, BrickFence.isBricksLe_iff] at h0 ⊢
    exact ⟨h0.1, h0.2.1, fun i b hb ↦ (h0.2.2 i b hb).trans hn⟩
  refine BrickFence.isProperFence_safeConcat hmono hord fun i b hb₁ hb₂ ↦ ?_
  rw [BrickFence.mem_monoRangeFence_bricks] at hb₁
  rw [mem_bricks_corralOrderFence_iff] at hb₂
  omega

/-- For `2 * h ≤ n`, every row of `corralPaddedFence h n` uses every brick width from `1` to
`n`. -/
theorem mem_bricks_corralPaddedFence_iff {h n : ℕ} (hn : 2 * h ≤ n) (i : Fin h) (b : ℕ) :
    b ∈ (corralPaddedFence h n).bricks i ↔ 1 ≤ b ∧ b ≤ n := by
  rw [corralPaddedFence_def, BrickFence.safeConcat_bricks, List.mem_append,
    BrickFence.mem_monoRangeFence_bricks, mem_bricks_corralOrderFence_iff]
  omega

end OrderAndPadding

/-! ### 4. Main Existence Theorems -/

section MainTheorems

/-- For every positive integer height `h` and order `n ≥ 2 * h`, there exists a breakfree corral
of height `h` and order `n`. -/
theorem thm_corral {h n : ℕ} (hh : 1 ≤ h) (hn : 2 * h ≤ n) : HasBreakfreeCorral h n := by
  have hn1 : 1 ≤ n := by omega
  have hw2 : 2 * barrycadeWidth n = n * (n + 1) := two_mul_barrycadeWidth n
  have hn2 : 2 ≤ n := by omega
  have hmul : 2 * n ≤ n * (n + 1) := by nlinarith
  have hw : h ≤ barrycadeWidth n := by omega
  exact (corralPaddedFence h n).toBreakfreeCorral hn1 hw
    (isProperFence_corralPaddedFence hn)
    (fun i k hk1 hkn ↦ (mem_bricks_corralPaddedFence_iff hn i k).mpr ⟨hk1, hkn⟩)
    (isBreakfree_corralPaddedFence h n)
    (shift_corralPaddedFence h n)

/-- Whenever a breakfree corral of height `h ≥ 1` exists at the conjectured optimal order
`2 * h - 1`, breakfree corrals of height `h` exist for all orders `n ≥ 2 * h - 1`. -/
theorem forall_order_hasBreakfreeCorral_of_optimal {h : ℕ} (hh : 1 ≤ h)
    (hopt : HasBreakfreeCorral h (2 * h - 1)) :
    ∀ n, 2 * h - 1 ≤ n → HasBreakfreeCorral h n := by
  intro n hn
  rcases eq_or_lt_of_le hn with rfl | hlt
  · exact hopt
  · exact thm_corral hh (by omega)

end MainTheorems

end Papers.arxiv_2609_24373
