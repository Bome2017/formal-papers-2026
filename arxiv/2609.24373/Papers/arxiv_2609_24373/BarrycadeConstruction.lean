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

/-!
# Explicit Construction of Breakfree Barrycades of Order `2 * h + 3`

Formalization of the explicit breakfree barrycade construction for all positive integers `h` and
`n ≥ 2 * h + 3` from Section 3 of Jakub Binięda, Michał Dębski, Grzegorz Gutowski, and
Mateusz Milewski, *How to Construct High Barrycades* (`main.tex`),
built on `BrickFence` and `BrickFence.toBreakfreeBarrycade_of_sublist` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_24373.barrycadeRawBaseFence`: height-`(h + 1)` fence
  `r ↦ [2 * h - 2 * r.1 + 2, 2 * r.1 + 1]` with shift `r.1 + 1`.
- `Papers.arxiv_2609_24373.barrycadeRemovedRow`: index `if Even h then h / 2 + 1 else h / 2` of
  the row containing brick widths `h` and `h + 3`.
- `Papers.arxiv_2609_24373.barrycadeBaseFence`: height-`h` skewed breakfree base fence missing
  widths `h` and `h + 3`.
- `Papers.arxiv_2609_24373.barrycadeRotatingFence`: rotating fence obtained by appending `[h]` to
  row `0` of `barrycadeBaseFence`.
- `Papers.arxiv_2609_24373.barrycadeFullOrderFence`: breakfree skewed proper fence of height `h`
  and order `2 * h + 2` using every width `1..2 * h + 2` in every row and containing
  `[r.1, 2 * h + 3 - r.1]` or `[2 * h + 3 - r.1, r.1]` as an infix in row `r` (`1 ≤ r.1`).
- `Papers.arxiv_2609_24373.barrycadeMergedFence`: breakfree skewed proper fence of order
  `2 * h + 3` obtained by merging `{r.1, 2 * h + 3 - r.1}` into `2 * h + 3` in each row `r`
  (`0 < r.1`).
- `Papers.arxiv_2609_24373.barrycadePaddedFence`: breakfree skewed proper fence of order
  `n ≥ 2 * h + 3` obtained by safely concatenating a padding mono-range fence before
  `barrycadeMergedFence`.
- `Papers.arxiv_2609_24373.barrycadeFinalFence`: aligned zero-shift full fence of order `n`
  completing the missing bricks at the row ends, whose interior partial sums form sublists of the
  `-1`-shifted padded fence.
- `Papers.arxiv_2609_24373.thm_barrycade`: existence of a breakfree barrycade of height `h` and
  order `n` for all `1 ≤ h` and `2 * h + 3 ≤ n`.

## Source correspondence

`main.tex`:
- Section 3 (`\label{sec:barrycade}`, `lines 378–454`):
  `barrycadeRawBaseFence`, `barrycadeRemovedRow`, `barrycadeBaseFence`,
  `barrycadeRotatingFence`, `barrycadeFullOrderFence`, `barrycadeMergedFence`,
  `barrycadePaddedFence`, `barrycadeFinalFence`.
- Theorem (`\label{thm:barrycade}`, `lines 188–191`, `423–452`): `thm_barrycade`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_24373

open PaperLib.Combinatorics

/-! ### 1. Raw Base Fence and Removed Row -/

section RawBase

/-- The auxiliary height-`(h + 1)` brick fence `r ↦ [2 * h - 2 * r.1 + 2, 2 * r.1 + 1]`
with shift `r.1 + 1`, before removing the `{h, h + 3}` row. -/
def barrycadeRawBaseFence (h : ℕ) : BrickFence (h + 1) :=
  ⟨fun r ↦ (r.1 : ℤ) + 1, fun r ↦ [2 * h - 2 * r.1 + 2, 2 * r.1 + 1]⟩

@[simp, grind =]
lemma barrycadeRawBaseFence_shift (h : ℕ) (r : Fin (h + 1)) :
    (barrycadeRawBaseFence h).shift r = (r.1 : ℤ) + 1 := rfl

@[simp, grind =]
lemma barrycadeRawBaseFence_bricks (h : ℕ) (r : Fin (h + 1)) :
    (barrycadeRawBaseFence h).bricks r = [2 * h - 2 * r.1 + 2, 2 * r.1 + 1] := rfl

@[simp, grind =]
lemma rowSum_barrycadeRawBaseFence (h : ℕ) (r : Fin (h + 1)) :
    (barrycadeRawBaseFence h).rowSum r = 2 * h + 3 := by
  rw [BrickFence.rowSum_def, barrycadeRawBaseFence_bricks]
  have hr : r.1 ≤ h := Nat.lt_succ_iff.mp r.isLt
  simp only [List.sum_cons, List.sum_nil, add_zero]
  omega

lemma isProperFence_barrycadeRawBaseFence (h : ℕ) :
    (barrycadeRawBaseFence h).IsProperFence (2 * h + 2) := by
  rw [BrickFence.isProperFence_iff, BrickFence.isPosBricks_iff,
    BrickFence.isDistinctBricks_iff, BrickFence.isBricksLe_iff]
  refine ⟨fun r b hb ↦ ?_, fun r ↦ ?_, fun r b hb ↦ ?_⟩
  · have hr : r.1 ≤ h := Nat.lt_succ_iff.mp r.isLt
    rw [barrycadeRawBaseFence_bricks, List.mem_cons, List.mem_singleton] at hb; omega
  · rw [barrycadeRawBaseFence_bricks, List.nodup_cons, List.mem_singleton]
    exact ⟨by omega, List.nodup_singleton _⟩
  · have hr : r.1 ≤ h := Nat.lt_succ_iff.mp r.isLt
    rw [barrycadeRawBaseFence_bricks, List.mem_cons, List.mem_singleton] at hb; omega

lemma disjoint_bricks_barrycadeRawBaseFence {h : ℕ} {r₁ r₂ : Fin (h + 1)} (hne : r₁ ≠ r₂) :
    List.Disjoint ((barrycadeRawBaseFence h).bricks r₁) ((barrycadeRawBaseFence h).bricks r₂) := by
  intro b hb₁ hb₂
  have h1 : r₁.1 ≤ h := Nat.lt_succ_iff.mp r₁.isLt
  have h2 : r₂.1 ≤ h := Nat.lt_succ_iff.mp r₂.isLt
  rw [barrycadeRawBaseFence_bricks, List.mem_cons, List.mem_singleton] at hb₁ hb₂
  have hne' : r₁.1 ≠ r₂.1 := fun heq ↦ hne (Fin.ext heq)
  omega

lemma exists_row_mem_barrycadeRawBaseFence (h : ℕ) {b : ℕ}
    (hb1 : 1 ≤ b) (hb2 : b ≤ 2 * h + 2) :
    ∃ r : Fin (h + 1), b ∈ (barrycadeRawBaseFence h).bricks r := by
  rcases Nat.even_or_odd b with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · refine ⟨⟨h + 1 - m, by omega⟩, ?_⟩
    rw [barrycadeRawBaseFence_bricks, List.mem_cons, List.mem_singleton]; dsimp only; left; omega
  · refine ⟨⟨m, by omega⟩, ?_⟩
    rw [barrycadeRawBaseFence_bricks, List.mem_cons, List.mem_singleton]; dsimp only; right; omega

/-- The 0-based index `if Even h then h / 2 + 1 else h / 2` of the row in
`barrycadeRawBaseFence h` containing the bricks of widths `h` and `h + 3`. -/
def barrycadeRemovedRow (h : ℕ) : ℕ :=
  if Even h then h / 2 + 1 else h / 2

lemma barrycadeRemovedRow_def (h : ℕ) :
    barrycadeRemovedRow h = if Even h then h / 2 + 1 else h / 2 := rfl

/-- For `h ≥ 2`, the removed row index is at least `1`. -/
theorem one_le_barrycadeRemovedRow {h : ℕ} (hh : 2 ≤ h) : 1 ≤ barrycadeRemovedRow h := by
  rw [barrycadeRemovedRow_def]
  split_ifs <;> omega

/-- For `h ≥ 2`, the removed row index is strictly less than `h + 1`. -/
theorem barrycadeRemovedRow_lt {h : ℕ} (hh : 2 ≤ h) : barrycadeRemovedRow h < h + 1 := by
  rw [barrycadeRemovedRow_def]
  split_ifs <;> omega

lemma barrycadeRemovedRow_le {h : ℕ} (hh : 2 ≤ h) : barrycadeRemovedRow h ≤ h :=
  Nat.lt_succ_iff.mp (barrycadeRemovedRow_lt hh)

/-- For `h ≥ 2`, the removed row of `barrycadeRawBaseFence h` is `[h, h + 3]` when `h` is even
and `[h + 3, h]` when `h` is odd. -/
theorem bricks_barrycadeRawBaseFence_removedRow {h : ℕ} (hh : 2 ≤ h) :
    (barrycadeRawBaseFence h).bricks ⟨barrycadeRemovedRow h, barrycadeRemovedRow_lt hh⟩ =
      if Even h then [h, h + 3] else [h + 3, h] := by
  rw [barrycadeRawBaseFence_bricks]
  dsimp only
  rw [barrycadeRemovedRow_def]
  by_cases he : Even h
  · rcases he with ⟨k, rfl⟩
    have hk : Even (k + k) := ⟨k, rfl⟩
    simp only [hk, ↓reduceIte, show (k + k) / 2 = k by omega, List.cons.injEq, and_true]
    exact ⟨by omega, by omega⟩
  · simp only [he, ↓reduceIte, List.cons.injEq, and_true]
    have hmod : h % 2 = 1 := Nat.not_even_iff.mp he
    exact ⟨by omega, by omega⟩

/-- For `h ≥ 2`, the bricks in the removed row of `barrycadeRawBaseFence h` are precisely `h`
and `h + 3`. -/
theorem mem_bricks_barrycadeRawBaseFence_removedRow_iff {h : ℕ} (hh : 2 ≤ h) (b : ℕ) :
    b ∈ (barrycadeRawBaseFence h).bricks ⟨barrycadeRemovedRow h, barrycadeRemovedRow_lt hh⟩ ↔
      b = h ∨ b = h + 3 := by
  rw [bricks_barrycadeRawBaseFence_removedRow hh]
  split_ifs <;> simp [or_comm]

end RawBase

/-! ### 2. Base Fence -/

section BaseFence

/-- The height-`h` base fence obtained from `barrycadeRawBaseFence h` by removing
`barrycadeRemovedRow h` via `Fin.succAbove`, reindexing rows to `0..h - 1`, and setting
`shift r = (r.1 : ℤ) + 1`. -/
def barrycadeBaseFence (h : ℕ) : BrickFence h :=
  let p : Fin (h + 1) :=
    ⟨min (barrycadeRemovedRow h) h, Nat.lt_succ_of_le (min_le_right _ _)⟩
  ⟨fun r ↦ (r.1 : ℤ) + 1, fun r ↦ (barrycadeRawBaseFence h).bricks (p.succAbove r)⟩

@[simp, grind =]
lemma barrycadeBaseFence_shift (h : ℕ) (r : Fin h) :
    (barrycadeBaseFence h).shift r = (r.1 : ℤ) + 1 := rfl

lemma barrycadeBaseFence_bricks_eq {h : ℕ} (hh : 2 ≤ h) (r : Fin h) :
    (barrycadeBaseFence h).bricks r =
      (barrycadeRawBaseFence h).bricks
        ((⟨barrycadeRemovedRow h, barrycadeRemovedRow_lt hh⟩ : Fin (h + 1)).succAbove r) := by
  have hp : (⟨min (barrycadeRemovedRow h) h, Nat.lt_succ_of_le (min_le_right _ _)⟩ :
      Fin (h + 1)) = ⟨barrycadeRemovedRow h, barrycadeRemovedRow_lt hh⟩ :=
    Fin.ext (min_eq_left (barrycadeRemovedRow_le hh))
  change (barrycadeRawBaseFence h).bricks _ = _
  rw [hp]

lemma barrycadeBaseFence_bricks_apply {h : ℕ} (hh : 2 ≤ h) (r : Fin h) :
    (barrycadeBaseFence h).bricks r =
      if r.1 < barrycadeRemovedRow h then [2 * h - 2 * r.1 + 2, 2 * r.1 + 1]
      else [2 * h - 2 * r.1, 2 * r.1 + 3] := by
  rw [barrycadeBaseFence_bricks_eq hh r, barrycadeRawBaseFence_bricks]
  let p : Fin (h + 1) := ⟨barrycadeRemovedRow h, barrycadeRemovedRow_lt hh⟩
  have hr : r.1 < h := r.isLt
  by_cases hlt : r.1 < barrycadeRemovedRow h
  · have hlt' : r.castSucc < p := hlt
    rw [Fin.succAbove_of_castSucc_lt p r hlt']
    simp [hlt]
  · have hle' : p ≤ r.castSucc := Nat.le_of_not_lt hlt
    rw [Fin.succAbove_of_le_castSucc p r hle']
    have h1 : 2 * h - 2 * (r.1 + 1) + 2 = 2 * h - 2 * r.1 := by omega
    have h2 : 2 * (r.1 + 1) + 1 = 2 * r.1 + 3 := by omega
    simp [hlt, h1, h2]

/-- Every row of `barrycadeBaseFence h` (`h ≥ 2`) has total brick width `2 * h + 3`. -/
theorem rowSum_barrycadeBaseFence {h : ℕ} (hh : 2 ≤ h) (r : Fin h) :
    (barrycadeBaseFence h).rowSum r = 2 * h + 3 := by
  rw [BrickFence.rowSum_def, barrycadeBaseFence_bricks_eq hh r]
  exact rowSum_barrycadeRawBaseFence h _

/-- Distinct rows of `barrycadeBaseFence h` (`h ≥ 2`) have disjoint brick lists. -/
theorem disjoint_bricks_barrycadeBaseFence {h : ℕ} (hh : 2 ≤ h) {r₁ r₂ : Fin h}
    (hne : r₁ ≠ r₂) :
    List.Disjoint ((barrycadeBaseFence h).bricks r₁) ((barrycadeBaseFence h).bricks r₂) := by
  rw [barrycadeBaseFence_bricks_eq hh r₁, barrycadeBaseFence_bricks_eq hh r₂]
  exact disjoint_bricks_barrycadeRawBaseFence fun heq ↦ hne (Fin.succAbove_right_injective heq)

/-- For `h ≥ 2`, `barrycadeBaseFence h` uses every brick width from `1` to `2 * h + 2` except
`h` and `h + 3`. -/
theorem mem_bricks_barrycadeBaseFence_iff {h : ℕ} (hh : 2 ≤ h) {b : ℕ} :
    (∃ r : Fin h, b ∈ (barrycadeBaseFence h).bricks r) ↔
      1 ≤ b ∧ b ≤ 2 * h + 2 ∧ b ≠ h ∧ b ≠ h + 3 := by
  let p : Fin (h + 1) := ⟨barrycadeRemovedRow h, barrycadeRemovedRow_lt hh⟩
  have hprop := isProperFence_barrycadeRawBaseFence h
  rw [BrickFence.isProperFence_iff, BrickFence.isPosBricks_iff, BrickFence.isBricksLe_iff] at hprop
  constructor
  · rintro ⟨r, hbr⟩
    rw [barrycadeBaseFence_bricks_eq hh r] at hbr
    have hpos := hprop.1 (p.succAbove r) b hbr
    have hle := hprop.2.2 (p.succAbove r) b hbr
    have hnot : b ∉ (barrycadeRawBaseFence h).bricks p := fun hp ↦
      disjoint_bricks_barrycadeRawBaseFence (Fin.succAbove_ne p r) hbr hp
    rw [mem_bricks_barrycadeRawBaseFence_removedRow_iff hh b] at hnot
    exact ⟨hpos, hle, fun hbh ↦ hnot (Or.inl hbh), fun hbh3 ↦ hnot (Or.inr hbh3)⟩
  · rintro ⟨hb1, hb2, hbh, hbh3⟩
    obtain ⟨q, hqb⟩ := exists_row_mem_barrycadeRawBaseFence h hb1 hb2
    have hqne : q ≠ p := by
      intro hqp
      rw [hqp, mem_bricks_barrycadeRawBaseFence_removedRow_iff hh b] at hqb
      rcases hqb with rfl | rfl <;> contradiction
    obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hqne
    exact ⟨r, by rw [barrycadeBaseFence_bricks_eq hh r, hr]; exact hqb⟩

/-- For `h ≥ 2`, every brick width in `{1, ..., 2 * h + 2} \ {h, h + 3}` lies in a unique row
of `barrycadeBaseFence h`. -/
theorem existsUnique_row_mem_barrycadeBaseFence {h : ℕ} (hh : 2 ≤ h) {b : ℕ}
    (hb1 : 1 ≤ b) (hb2 : b ≤ 2 * h + 2) (hbh : b ≠ h) (hbh3 : b ≠ h + 3) :
    ∃! r : Fin h, b ∈ (barrycadeBaseFence h).bricks r := by
  obtain ⟨r, hr⟩ := (mem_bricks_barrycadeBaseFence_iff hh).mpr ⟨hb1, hb2, hbh, hbh3⟩
  refine ⟨r, hr, fun r' hr' ↦ ?_⟩
  by_contra hne
  exact disjoint_bricks_barrycadeBaseFence hh hne hr' hr

/-- For `h ≥ 2`, `barrycadeBaseFence h` is a proper fence of order `2 * h + 2`. -/
theorem isProperFence_barrycadeBaseFence {h : ℕ} (hh : 2 ≤ h) :
    (barrycadeBaseFence h).IsProperFence (2 * h + 2) := by
  have hprop := isProperFence_barrycadeRawBaseFence h
  rw [BrickFence.isProperFence_iff, BrickFence.isPosBricks_iff,
    BrickFence.isDistinctBricks_iff, BrickFence.isBricksLe_iff] at hprop ⊢
  refine ⟨fun r b hb ↦ ?_, fun r ↦ ?_, fun r b hb ↦ ?_⟩
  · rw [barrycadeBaseFence_bricks_eq hh r] at hb; exact hprop.1 _ b hb
  · rw [barrycadeBaseFence_bricks_eq hh r]; exact hprop.2.1 _
  · rw [barrycadeBaseFence_bricks_eq hh r] at hb; exact hprop.2.2 _ b hb

lemma isLeftSkewed_barrycadeBaseFence (h : ℕ) : (barrycadeBaseFence h).IsLeftSkewed := by
  rw [BrickFence.isLeftSkewed_iff]
  intro i hi
  simp only [barrycadeBaseFence_shift, Nat.cast_add, Nat.cast_one]

/-- For `h ≥ 2`, `barrycadeBaseFence h` is skewed. -/
theorem isSkewed_barrycadeBaseFence {h : ℕ} (hh : 2 ≤ h) :
    (barrycadeBaseFence h).IsSkewed :=
  BrickFence.isSkewed_of_isLeftSkewed_rowSum_eq (isLeftSkewed_barrycadeBaseFence h)
    fun r₁ r₂ ↦ by rw [rowSum_barrycadeBaseFence hh r₁, rowSum_barrycadeBaseFence hh r₂]

lemma rightBoundary_barrycadeBaseFence {h : ℕ} (hh : 2 ≤ h) (r : Fin h) :
    (barrycadeBaseFence h).rightBoundary r = (r.1 : ℤ) + 2 * (h : ℤ) + 4 := by
  rw [BrickFence.rightBoundary_def, barrycadeBaseFence_shift, rowSum_barrycadeBaseFence hh r]
  push_cast
  ring

private def barrycadeBaseMid (h r : ℕ) : ℤ :=
  if r < barrycadeRemovedRow h then 2 * (h : ℤ) + 3 - r else 2 * (h : ℤ) + 1 - r

/-- Explicit 3-element partial sum list `[r + 1, mid, r + 2 * h + 4]` of row `r` in
`barrycadeBaseFence h` (`h ≥ 2`). -/
theorem rowPartialSums_barrycadeBaseFence {h : ℕ} (hh : 2 ≤ h) (r : Fin h) :
    (barrycadeBaseFence h).rowPartialSums r =
      [(r.1 : ℤ) + 1,
        if r.1 < barrycadeRemovedRow h then 2 * (h : ℤ) + 3 - r.1 else 2 * (h : ℤ) + 1 - r.1,
        (r.1 : ℤ) + 2 * (h : ℤ) + 4] := by
  rw [BrickFence.rowPartialSums_def, barrycadeBaseFence_shift, barrycadeBaseFence_bricks_apply hh r]
  have hr : r.1 < h := r.isLt
  have hle : 2 * r.1 ≤ 2 * h := by omega
  split_ifs with hlt <;>
    · rw [intScanl_cons, intScanl_cons, intScanl_nil]
      simp only [List.cons.injEq, true_and, and_true]
      exact ⟨by omega, by omega⟩

private lemma barrycadeBaseMid_bounds {h : ℕ} (hh : 2 ≤ h) (r : Fin h) :
    (h : ℤ) + 2 ≤ barrycadeBaseMid h r.1 ∧ barrycadeBaseMid h r.1 ≤ 2 * (h : ℤ) + 3 := by
  have hr0 : 1 ≤ barrycadeRemovedRow h := one_le_barrycadeRemovedRow hh
  have hrle : barrycadeRemovedRow h ≤ h := barrycadeRemovedRow_le hh
  have hr : r.1 < h := r.isLt
  rw [barrycadeBaseMid]
  split_ifs <;> omega

private lemma barrycadeBaseMid_inj (h : ℕ) :
    Function.Injective (fun r : Fin h ↦ barrycadeBaseMid h r.1) := by
  intro r₁ r₂ heq
  dsimp only at heq
  rw [barrycadeBaseMid, barrycadeBaseMid] at heq
  by_cases h1 : r₁.1 < barrycadeRemovedRow h <;> by_cases h2 : r₂.1 < barrycadeRemovedRow h <;>
    simp only [h1, h2, ↓reduceIte] at heq
  · exact Fin.ext (by omega)
  · exfalso; omega
  · exfalso; omega
  · exact Fin.ext (by omega)

lemma barrycadeBaseFence_rowPartialSums_length {h : ℕ} (hh : 2 ≤ h) (r : Fin h) :
    1 < ((barrycadeBaseFence h).rowPartialSums r).length := by
  rw [BrickFence.length_rowPartialSums, barrycadeBaseFence_bricks_apply hh r]
  split_ifs <;> simp

/-- Exact characterization of the `h` interior partial sums of `barrycadeBaseFence h` (`h ≥ 2`):
they lie in `[h + 2, 2 * h + 3]` and are pairwise distinct across rows. -/
theorem interior_partialSum_barrycadeBaseFence_bounds_and_inj {h : ℕ} (hh : 2 ≤ h) :
    (∀ r : Fin h,
      (h : ℤ) + 2 ≤ ((barrycadeBaseFence h).rowPartialSums r)[1]'
        (barrycadeBaseFence_rowPartialSums_length hh r) ∧
      ((barrycadeBaseFence h).rowPartialSums r)[1]'
        (barrycadeBaseFence_rowPartialSums_length hh r) ≤ 2 * (h : ℤ) + 3) ∧
      Function.Injective (fun r : Fin h ↦
        ((barrycadeBaseFence h).rowPartialSums r)[1]'
          (barrycadeBaseFence_rowPartialSums_length hh r)) := by
  have heq : ∀ r : Fin h,
      ((barrycadeBaseFence h).rowPartialSums r)[1]'
        (barrycadeBaseFence_rowPartialSums_length hh r) = barrycadeBaseMid h r.1 := fun r ↦ by
    simp [rowPartialSums_barrycadeBaseFence hh r, barrycadeBaseMid]
  refine ⟨fun r ↦ ?_, fun r₁ r₂ h12 ↦ ?_⟩
  · rw [heq r]; exact barrycadeBaseMid_bounds hh r
  · dsimp only at h12; rw [heq r₁, heq r₂] at h12; exact barrycadeBaseMid_inj h h12

/-- Exact range characterization of all partial sums generated by `barrycadeBaseFence h`
(`h ≥ 2`): left boundary in `[1, h]`, right boundary in `[2 * h + 4, 3 * h + 3]`, and interior
partial sums across rows. -/
theorem mem_allPartialSums_barrycadeBaseFence_iff {h : ℕ} (hh : 2 ≤ h) {s : ℤ} :
    s ∈ (barrycadeBaseFence h).allPartialSums ↔
      (1 ≤ s ∧ s ≤ h) ∨ (2 * (h : ℤ) + 4 ≤ s ∧ s ≤ 3 * (h : ℤ) + 3) ∨
        ∃ r : Fin h,
          s = (if r.1 < barrycadeRemovedRow h then 2 * (h : ℤ) + 3 - r.1
               else 2 * (h : ℤ) + 1 - r.1) := by
  rw [BrickFence.mem_allPartialSums_iff]
  constructor
  · rintro ⟨r, hr⟩
    rw [rowPartialSums_barrycadeBaseFence hh r, List.mem_cons, List.mem_cons,
      List.mem_singleton] at hr
    have hrl : (r.1 : ℤ) < h := Int.ofNat_lt.mpr r.isLt
    rcases hr with rfl | rfl | rfl <;> [exact Or.inl ⟨by omega, by omega⟩;
      exact Or.inr (Or.inr ⟨r, rfl⟩); exact Or.inr (Or.inl ⟨by omega, by omega⟩)]
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨r, rfl⟩)
    · refine ⟨⟨(s - 1).toNat, by omega⟩, ?_⟩
      rw [rowPartialSums_barrycadeBaseFence hh _, List.mem_cons, List.mem_cons, List.mem_singleton]
      dsimp only; left; omega
    · refine ⟨⟨(s - (2 * (h : ℤ) + 4)).toNat, by omega⟩, ?_⟩
      rw [rowPartialSums_barrycadeBaseFence hh _, List.mem_cons, List.mem_cons, List.mem_singleton]
      dsimp only; right; right; omega
    · exact ⟨r, by rw [rowPartialSums_barrycadeBaseFence hh r]; simp⟩

/-- Every partial sum of `barrycadeBaseFence h` (`h ≥ 2`) lies in `[1, 3 * h + 3]`. -/
theorem allPartialSums_barrycadeBaseFence_bounds {h : ℕ} (hh : 2 ≤ h) {s : ℤ}
    (hs : s ∈ (barrycadeBaseFence h).allPartialSums) :
    1 ≤ s ∧ s ≤ 3 * (h : ℤ) + 3 := by
  rw [mem_allPartialSums_barrycadeBaseFence_iff hh] at hs
  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨r, rfl⟩
  · omega
  · omega
  · have hmb := barrycadeBaseMid_bounds hh r; rw [barrycadeBaseMid] at hmb; omega

/-- For `h ≥ 2`, `barrycadeBaseFence h` is breakfree. -/
theorem isBreakfree_barrycadeBaseFence {h : ℕ} (hh : 2 ≤ h) :
    (barrycadeBaseFence h).IsBreakfree := by
  rw [BrickFence.isBreakfree_iff_forall]
  constructor
  · intro r
    rw [rowPartialSums_barrycadeBaseFence hh r]
    change [(r.1 : ℤ) + 1, barrycadeBaseMid h r.1, (r.1 : ℤ) + 2 * (h : ℤ) + 4].Nodup
    have hm := barrycadeBaseMid_bounds hh r
    have hrl : (r.1 : ℤ) < h := Int.ofNat_lt.mpr r.isLt
    rw [List.nodup_cons, List.mem_cons, List.mem_singleton, List.nodup_cons, List.mem_singleton]
    exact ⟨by omega, by omega, List.nodup_singleton _⟩
  · intro r₁ r₂ hne s hs₁ hs₂
    rw [rowPartialSums_barrycadeBaseFence hh r₁] at hs₁
    rw [rowPartialSums_barrycadeBaseFence hh r₂] at hs₂
    change s ∈ [(r₁.1 : ℤ) + 1, barrycadeBaseMid h r₁.1, (r₁.1 : ℤ) + 2 * (h : ℤ) + 4] at hs₁
    change s ∈ [(r₂.1 : ℤ) + 1, barrycadeBaseMid h r₂.1, (r₂.1 : ℤ) + 2 * (h : ℤ) + 4] at hs₂
    have hm₁ := barrycadeBaseMid_bounds hh r₁
    have hm₂ := barrycadeBaseMid_bounds hh r₂
    have h1l : (r₁.1 : ℤ) < h := Int.ofNat_lt.mpr r₁.isLt
    have h2l : (r₂.1 : ℤ) < h := Int.ofNat_lt.mpr r₂.isLt
    rw [List.mem_cons, List.mem_cons, List.mem_singleton] at hs₁ hs₂
    rcases hs₁ with rfl | rfl | rfl <;> rcases hs₂ with hs₂ | hs₂ | hs₂ <;>
      first | omega | exact hne (barrycadeBaseMid_inj h hs₂)

end BaseFence

/-! ### 3. Rotating Fence -/

section RotatingFence

/-- The height-`h` rotating fence obtained by appending the missing brick `[h]` to the end of row
`0` of `barrycadeBaseFence h`. -/
def barrycadeRotatingFence (h : ℕ) : BrickFence h :=
  ⟨(barrycadeBaseFence h).shift,
    fun r ↦ if r.1 = 0 then (barrycadeBaseFence h).bricks r ++ [h]
      else (barrycadeBaseFence h).bricks r⟩

@[simp, grind =]
lemma barrycadeRotatingFence_shift (h : ℕ) (r : Fin h) :
    (barrycadeRotatingFence h).shift r = (r.1 : ℤ) + 1 := rfl

lemma barrycadeRotatingFence_bricks_zero {h : ℕ} {r : Fin h} (hr : r.1 = 0) :
    (barrycadeRotatingFence h).bricks r = (barrycadeBaseFence h).bricks r ++ [h] := by
  change (if r.1 = 0 then _ else _) = _
  simp [hr]

lemma barrycadeRotatingFence_bricks_pos {h : ℕ} {r : Fin h} (hr : 0 < r.1) :
    (barrycadeRotatingFence h).bricks r = (barrycadeBaseFence h).bricks r := by
  change (if r.1 = 0 then _ else _) = _
  simp [Nat.ne_of_gt hr]

private lemma mem_barrycadeRotatingFence_row_iff (h : ℕ) (r : Fin h) (b : ℕ) :
    b ∈ (barrycadeRotatingFence h).bricks r ↔
      b ∈ (barrycadeBaseFence h).bricks r ∨ (r.1 = 0 ∧ b = h) := by
  by_cases hr : r.1 = 0
  · rw [barrycadeRotatingFence_bricks_zero hr, List.mem_append, List.mem_singleton]
    simp [hr]
  · rw [barrycadeRotatingFence_bricks_pos (Nat.pos_of_ne_zero hr)]
    simp [hr]

lemma rowSum_barrycadeRotatingFence {h : ℕ} (hh : 2 ≤ h) (r : Fin h) :
    (barrycadeRotatingFence h).rowSum r = 2 * h + 3 + if r.1 = 0 then h else 0 := by
  rw [BrickFence.rowSum_def]
  by_cases hr : r.1 = 0
  · rw [barrycadeRotatingFence_bricks_zero hr, List.sum_append, List.sum_singleton,
      ← BrickFence.rowSum_def, rowSum_barrycadeBaseFence hh r]
    simp [hr]
  · rw [barrycadeRotatingFence_bricks_pos (Nat.pos_of_ne_zero hr),
      ← BrickFence.rowSum_def, rowSum_barrycadeBaseFence hh r]
    simp [hr]

/-- Right boundary of `barrycadeRotatingFence h` (`h ≥ 2`): `2 * h + 4 + h` in row `0` and
`2 * h + 4 + r.1` in row `r` with `r ≠ 0`. -/
theorem rightBoundary_barrycadeRotatingFence {h : ℕ} (hh : 2 ≤ h) (r : Fin h) :
    (barrycadeRotatingFence h).rightBoundary r =
      (2 * h + 4 : ℤ) + if r.1 = 0 then (h : ℤ) else (r.1 : ℤ) := by
  rw [BrickFence.rightBoundary_def, barrycadeRotatingFence_shift,
    rowSum_barrycadeRotatingFence hh r]
  split_ifs <;> omega

lemma isLeftSkewed_barrycadeRotatingFence (h : ℕ) :
    (barrycadeRotatingFence h).IsLeftSkewed :=
  isLeftSkewed_barrycadeBaseFence h

/-- For `h ≥ 2`, `barrycadeRotatingFence h` is not right-skewed. -/
theorem not_isRightSkewed_barrycadeRotatingFence {h : ℕ} (hh : 2 ≤ h) :
    ¬ (barrycadeRotatingFence h).IsRightSkewed := by
  rw [BrickFence.isRightSkewed_iff]
  intro hR
  have h01 := hR 0 (by omega)
  rw [rightBoundary_barrycadeRotatingFence hh ⟨1, by omega⟩,
    rightBoundary_barrycadeRotatingFence hh ⟨0, by omega⟩] at h01
  simp only [Nat.one_ne_zero, ↓reduceIte, Nat.cast_one] at h01
  omega

/-- For `h ≥ 2`, rotating `barrycadeRotatingFence h` produces a right-skewed fence. -/
theorem isRightSkewed_rotate_barrycadeRotatingFence {h : ℕ} (hh : 2 ≤ h) :
    (barrycadeRotatingFence h).rotate.IsRightSkewed :=
  BrickFence.isRightSkewed_rotate_of _ (2 * h + 4 : ℤ) (rightBoundary_barrycadeRotatingFence hh)

/-- For `h ≥ 2`, rotating `barrycadeRotatingFence h` yields a fence that is not left-skewed. -/
theorem not_isLeftSkewed_rotate_barrycadeRotatingFence {h : ℕ} (hh : 2 ≤ h) :
    ¬ (barrycadeRotatingFence h).rotate.IsLeftSkewed := by
  intro hL
  obtain ⟨m, hm⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
  subst hm
  have hrot0 : finRotate (m + 1) ⟨0, Nat.succ_pos m⟩ = ⟨1, by omega⟩ := finRotate_of_lt (by omega)
  have heq := hL.shift_eq (Nat.succ_pos m) (Fin.last m)
  rw [BrickFence.rotate_shift, BrickFence.rotate_shift, finRotate_last, hrot0] at heq
  simp only [barrycadeRotatingFence_shift, Fin.val_zero, Fin.val_last] at heq
  omega

/-- Distinct rows of `barrycadeRotatingFence h` (`h ≥ 2`) have disjoint brick lists. -/
theorem disjoint_bricks_barrycadeRotatingFence {h : ℕ} (hh : 2 ≤ h) {r₁ r₂ : Fin h}
    (hne : r₁ ≠ r₂) :
    List.Disjoint ((barrycadeRotatingFence h).bricks r₁)
      ((barrycadeRotatingFence h).bricks r₂) := by
  intro b hb₁ hb₂
  rw [mem_barrycadeRotatingFence_row_iff] at hb₁ hb₂
  have hnot : ∀ r : Fin h, h ∉ (barrycadeBaseFence h).bricks r := fun r hr ↦
    ((mem_bricks_barrycadeBaseFence_iff hh).mp ⟨r, hr⟩).2.2.1 rfl
  rcases hb₁ with hb₁ | ⟨h1, rfl⟩ <;> rcases hb₂ with hb₂ | ⟨h2, hb2⟩
  · exact disjoint_bricks_barrycadeBaseFence hh hne hb₁ hb₂
  · exact hnot r₁ (hb2 ▸ hb₁)
  · exact hnot r₂ hb₂
  · exact hne (Fin.ext (by omega))

/-- For `h ≥ 2`, `barrycadeRotatingFence h` uses every brick width from `1` to `2 * h + 2` except
`h + 3`. -/
theorem mem_bricks_barrycadeRotatingFence_iff {h : ℕ} (hh : 2 ≤ h) {b : ℕ} :
    (∃ r : Fin h, b ∈ (barrycadeRotatingFence h).bricks r) ↔
      1 ≤ b ∧ b ≤ 2 * h + 2 ∧ b ≠ h + 3 := by
  simp_rw [mem_barrycadeRotatingFence_row_iff]
  constructor
  · rintro ⟨r, hr | ⟨_, rfl⟩⟩
    · have hm := (mem_bricks_barrycadeBaseFence_iff hh).mp ⟨r, hr⟩
      exact ⟨hm.1, hm.2.1, hm.2.2.2⟩
    · omega
  · rintro ⟨hb1, hb2, hbh3⟩
    by_cases hbh : b = h
    · exact ⟨⟨0, by omega⟩, Or.inr ⟨rfl, hbh⟩⟩
    · obtain ⟨r, hr⟩ := (mem_bricks_barrycadeBaseFence_iff hh).mpr ⟨hb1, hb2, hbh, hbh3⟩
      exact ⟨r, Or.inl hr⟩

/-- For `h ≥ 2`, `barrycadeRotatingFence h` is a proper fence of order `2 * h + 2`. -/
theorem isProperFence_barrycadeRotatingFence {h : ℕ} (hh : 2 ≤ h) :
    (barrycadeRotatingFence h).IsProperFence (2 * h + 2) := by
  have hprop := isProperFence_barrycadeBaseFence hh
  rw [BrickFence.isProperFence_iff, BrickFence.isPosBricks_iff,
    BrickFence.isDistinctBricks_iff, BrickFence.isBricksLe_iff] at hprop ⊢
  refine ⟨fun r b hb ↦ ?_, fun r ↦ ?_, fun r b hb ↦ ?_⟩
  · rw [mem_barrycadeRotatingFence_row_iff] at hb
    rcases hb with hb | ⟨_, rfl⟩ <;> [exact hprop.1 r b hb; omega]
  · by_cases hr : r.1 = 0
    · rw [barrycadeRotatingFence_bricks_zero hr, List.nodup_append]
      refine ⟨hprop.2.1 r, List.nodup_singleton h, fun x hx y hy heq ↦ ?_⟩
      rw [List.mem_singleton] at hy
      subst hy heq
      exact ((mem_bricks_barrycadeBaseFence_iff hh).mp ⟨r, hx⟩).2.2.1 rfl
    · rw [barrycadeRotatingFence_bricks_pos (Nat.pos_of_ne_zero hr)]
      exact hprop.2.1 r
  · rw [mem_barrycadeRotatingFence_row_iff] at hb
    rcases hb with hb | ⟨_, rfl⟩ <;> [exact hprop.2.2 r b hb; omega]

/-- For `h ≥ 2`, `barrycadeRotatingFence h` is breakfree. -/
theorem isBreakfree_barrycadeRotatingFence {h : ℕ} (hh : 2 ≤ h) :
    (barrycadeRotatingFence h).IsBreakfree := by
  have hbf := isBreakfree_barrycadeBaseFence hh
  rw [BrickFence.isBreakfree_iff_forall] at hbf ⊢
  have hrow0 : ∀ r : Fin h, r.1 = 0 →
      (barrycadeRotatingFence h).rowPartialSums r =
        (barrycadeBaseFence h).rowPartialSums r ++ [3 * (h : ℤ) + 4] := fun r hr ↦ by
    rw [BrickFence.rowPartialSums_def, barrycadeRotatingFence_shift,
      barrycadeRotatingFence_bricks_zero hr, intScanl_append]
    have hsum : (r.1 : ℤ) + 1 + (((barrycadeBaseFence h).bricks r).sum : ℤ) =
        2 * (h : ℤ) + 4 := by
      have hrb := rightBoundary_barrycadeBaseFence hh r
      rw [BrickFence.rightBoundary_def, barrycadeBaseFence_shift, BrickFence.rowSum_def] at hrb
      omega
    rw [hsum, intScanl_cons, intScanl_nil, List.tail_cons, BrickFence.rowPartialSums_def,
      barrycadeBaseFence_shift]
    congr 2; omega
  have hrowpos : ∀ r : Fin h, 0 < r.1 →
      (barrycadeRotatingFence h).rowPartialSums r = (barrycadeBaseFence h).rowPartialSums r :=
    fun r hr ↦ by
      rw [BrickFence.rowPartialSums_def, BrickFence.rowPartialSums_def,
        barrycadeRotatingFence_shift, barrycadeBaseFence_shift,
        barrycadeRotatingFence_bricks_pos hr]
  have hfresh : ∀ r : Fin h, 3 * (h : ℤ) + 4 ∉ (barrycadeBaseFence h).rowPartialSums r :=
    fun r hm ↦ by
      have hb := allPartialSums_barrycadeBaseFence_bounds hh
        ((BrickFence.mem_allPartialSums_iff _).mpr ⟨r, hm⟩); omega
  refine ⟨fun r ↦ ?_, fun {r₁ r₂} hne s hs₁ hs₂ ↦ ?_⟩
  · by_cases hr : r.1 = 0
    · rw [hrow0 r hr, List.nodup_append]
      refine ⟨hbf.1 r, List.nodup_singleton _, fun x hx y hy heq ↦ ?_⟩
      rw [List.mem_singleton] at hy; subst hy heq; exact hfresh r hx
    · rw [hrowpos r (Nat.pos_of_ne_zero hr)]; exact hbf.1 r
  · by_cases h1 : r₁.1 = 0 <;> by_cases h2 : r₂.1 = 0
    · exact hne (Fin.ext (by omega))
    · rw [hrow0 r₁ h1, List.mem_append, List.mem_singleton] at hs₁
      rw [hrowpos r₂ (Nat.pos_of_ne_zero h2)] at hs₂
      rcases hs₁ with hs₁ | rfl <;> [exact hbf.2 hne hs₁ hs₂; exact hfresh r₂ hs₂]
    · rw [hrowpos r₁ (Nat.pos_of_ne_zero h1)] at hs₁
      rw [hrow0 r₂ h2, List.mem_append, List.mem_singleton] at hs₂
      rcases hs₂ with hs₂ | rfl <;> [exact hbf.2 hne hs₁ hs₂; exact hfresh r₁ hs₁]
    · rw [hrowpos r₁ (Nat.pos_of_ne_zero h1)] at hs₁
      rw [hrowpos r₂ (Nat.pos_of_ne_zero h2)] at hs₂; exact hbf.2 hne hs₁ hs₂

end RotatingFence

/-! ### 4. Full-Order Fence (`n = 2 * h + 2`) -/

section FullOrderFence

/-- The height-`h` full-order fence of order `2 * h + 2`, formed by `h` cyclic steps of
`barrycadeRotatingFence h` safely concatenated with the `(h + 3)`-mono fence. -/
def barrycadeFullOrderFence (h : ℕ) : BrickFence h :=
  ((barrycadeRotatingFence h).cyclicConcat (h - 1)).safeConcat (BrickFence.monoFence h (h + 3))

/-- For `h ≥ 2`, the shifts of `barrycadeFullOrderFence h` are `r ↦ (r.1 : ℤ) + 1`. -/
theorem shift_barrycadeFullOrderFence {h : ℕ} (hh : 2 ≤ h) (r : Fin h) :
    (barrycadeFullOrderFence h).shift r = (r.1 : ℤ) + 1 := by
  obtain ⟨m, hm⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
  subst hm
  rw [barrycadeFullOrderFence, BrickFence.safeConcat_shift, Nat.succ_sub_one,
    BrickFence.shift_cyclicConcat_last, barrycadeRotatingFence_shift]

/-- For `h ≥ 2`, `barrycadeFullOrderFence h` is skewed. -/
theorem isSkewed_barrycadeFullOrderFence {h : ℕ} (hh : 2 ≤ h) :
    (barrycadeFullOrderFence h).IsSkewed := by
  obtain ⟨m, hm⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
  subst hm
  rw [barrycadeFullOrderFence, Nat.succ_sub_one]
  exact BrickFence.isSkewed_safeConcat
    (BrickFence.isSkewed_cyclicConcat_last (barrycadeRotatingFence (m + 1))
      (2 * ((m + 1 : ℕ) : ℤ) + 4) (rightBoundary_barrycadeRotatingFence hh)
      (isLeftSkewed_barrycadeRotatingFence (m + 1)))
    (BrickFence.isSkewed_monoFence (m + 1) (m + 1 + 3))

/-- For `h ≥ 2`, `barrycadeFullOrderFence h` is breakfree. -/
theorem isBreakfree_barrycadeFullOrderFence {h : ℕ} (hh : 2 ≤ h) :
    (barrycadeFullOrderFence h).IsBreakfree := by
  obtain ⟨m, hm⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
  subst hm
  rw [barrycadeFullOrderFence, Nat.succ_sub_one]
  exact BrickFence.isBreakfree_safeConcat
    (BrickFence.isBreakfree_cyclicConcat (barrycadeRotatingFence (m + 1))
      (2 * ((m + 1 : ℕ) : ℤ) + 4) (isBreakfree_barrycadeRotatingFence hh)
      (rightBoundary_barrycadeRotatingFence hh) (isLeftSkewed_barrycadeRotatingFence (m + 1)) m)
    (BrickFence.isSkewed_cyclicConcat_last (barrycadeRotatingFence (m + 1))
      (2 * ((m + 1 : ℕ) : ℤ) + 4) (rightBoundary_barrycadeRotatingFence hh)
      (isLeftSkewed_barrycadeRotatingFence (m + 1))).2
    (BrickFence.isBreakfree_monoFence (by omega))
    (BrickFence.isSkewed_monoFence (m + 1) (m + 1 + 3)).1

/-- For `h ≥ 2`, `barrycadeFullOrderFence h` is a proper fence of order `2 * h + 2`. -/
theorem isProperFence_barrycadeFullOrderFence {h : ℕ} (hh : 2 ≤ h) :
    (barrycadeFullOrderFence h).IsProperFence (2 * h + 2) := by
  obtain ⟨m, hm⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
  subst hm
  rw [barrycadeFullOrderFence, Nat.succ_sub_one]
  refine BrickFence.isProperFence_safeConcat
    (BrickFence.isProperFence_cyclicConcat (barrycadeRotatingFence (m + 1))
      (isProperFence_barrycadeRotatingFence hh)
      (fun r₁ r₂ hne ↦ disjoint_bricks_barrycadeRotatingFence hh hne) le_rfl)
    (BrickFence.isProperFence_monoFence (by omega) (by omega))
    (fun i b hb1 hb2 ↦ ?_)
  rw [BrickFence.monoFence_bricks, List.mem_singleton] at hb2
  subst hb2
  rw [BrickFence.mem_bricks_cyclicConcat_iff] at hb1
  rcases hb1 with ⟨r, _, hbr⟩
  exact ((mem_bricks_barrycadeRotatingFence_iff hh).mp ⟨r, hbr⟩).2.2 rfl

/-- For `h ≥ 2`, every row of `barrycadeFullOrderFence h` contains every brick width from `1` to
`2 * h + 2`. -/
theorem mem_bricks_barrycadeFullOrderFence_iff {h : ℕ} (hh : 2 ≤ h) (i : Fin h) {b : ℕ} :
    b ∈ (barrycadeFullOrderFence h).bricks i ↔ 1 ≤ b ∧ b ≤ 2 * h + 2 := by
  have hprop := isProperFence_barrycadeFullOrderFence hh
  rw [BrickFence.isProperFence_iff, BrickFence.isPosBricks_iff, BrickFence.isBricksLe_iff] at hprop
  constructor
  · intro hb
    exact ⟨hprop.1 i b hb, hprop.2.2 i b hb⟩
  · rintro ⟨hb1, hb2⟩
    obtain ⟨m, hm⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
    subst hm
    rw [barrycadeFullOrderFence, BrickFence.safeConcat_bricks, List.mem_append, Nat.succ_sub_one]
    by_cases hbh3 : b = m + 1 + 3
    · right
      rw [BrickFence.monoFence_bricks, List.mem_singleton]
      exact hbh3
    · left
      obtain ⟨r, hr⟩ := (mem_bricks_barrycadeRotatingFence_iff hh).mpr ⟨hb1, hb2, hbh3⟩
      exact BrickFence.mem_bricks_cyclicConcat_last_of_mem _ hr

/-- For `h ≥ 2` and `1 ≤ r.1`, either `[r.1, 2 * h + 3 - r.1]` or `[2 * h + 3 - r.1, r.1]` occurs
as a contiguous infix of `(barrycadeFullOrderFence h).bricks r`. -/
theorem infix_barrycadeFullOrderFence {h : ℕ} (hh : 2 ≤ h) {r : Fin h} (hr : 1 ≤ r.1) :
    List.IsInfix [r.1, 2 * h + 3 - r.1] ((barrycadeFullOrderFence h).bricks r) ∨
      List.IsInfix [2 * h + 3 - r.1, r.1] ((barrycadeFullOrderFence h).bricks r) := by
  obtain ⟨m, hm⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
  subst hm
  have hrlt : r.1 < m + 1 := r.isLt
  have hmem_raw : ∃ q : Fin (m + 2),
      (barrycadeRawBaseFence (m + 1)).bricks q = [r.1, 2 * (m + 1) + 3 - r.1] ∨
        (barrycadeRawBaseFence (m + 1)).bricks q = [2 * (m + 1) + 3 - r.1, r.1] := by
    rcases Nat.even_or_odd r.1 with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨⟨m + 2 - k, by omega⟩, Or.inl ?_⟩
      rw [barrycadeRawBaseFence_bricks]; dsimp only
      simp only [List.cons.injEq, and_true]; exact ⟨by omega, by omega⟩
    · refine ⟨⟨k, by omega⟩, Or.inr ?_⟩
      rw [barrycadeRawBaseFence_bricks]; dsimp only
      simp only [List.cons.injEq, and_true]; exact ⟨by omega, by omega⟩
  rcases hmem_raw with ⟨q, hq⟩
  let p : Fin (m + 2) := ⟨barrycadeRemovedRow (m + 1), barrycadeRemovedRow_lt hh⟩
  have hqne : q ≠ p := by
    intro hqp; rw [hqp] at hq
    have hrm : r.1 ∈ (barrycadeRawBaseFence (m + 1)).bricks p := by
      rcases hq with hq' | hq' <;> rw [hq'] <;> simp
    rw [mem_bricks_barrycadeRawBaseFence_removedRow_iff hh r.1] at hrm; omega
  obtain ⟨q', hq'⟩ := Fin.exists_succAbove_eq hqne
  have hbase_eq : (barrycadeBaseFence (m + 1)).bricks q' =
      (barrycadeRawBaseFence (m + 1)).bricks q := by
    rw [barrycadeBaseFence_bricks_eq hh q', hq']
  have hrot_inf : List.IsInfix ((barrycadeBaseFence (m + 1)).bricks q')
      ((barrycadeRotatingFence (m + 1)).bricks q') := by
    by_cases hq0 : q'.1 = 0
    · rw [barrycadeRotatingFence_bricks_zero hq0]; exact ⟨[], [m + 1], by simp⟩
    · rw [barrycadeRotatingFence_bricks_pos (Nat.pos_of_ne_zero hq0)]
  have hcyc_inf : List.IsInfix ((barrycadeBaseFence (m + 1)).bricks q')
      (((barrycadeRotatingFence (m + 1)).cyclicConcat m).bricks r) :=
    hrot_inf.trans (BrickFence.infix_bricks_cyclicConcat_last _ r q')
  have hfull_inf : List.IsInfix ((barrycadeBaseFence (m + 1)).bricks q')
      ((barrycadeFullOrderFence (m + 1)).bricks r) := by
    rw [barrycadeFullOrderFence, Nat.succ_sub_one, BrickFence.safeConcat_bricks]
    exact hcyc_inf.trans ⟨[], (BrickFence.monoFence (m + 1) (m + 1 + 3)).bricks r, by simp⟩
  rw [hbase_eq] at hfull_inf
  rcases hq with hq1 | hq2 <;> [exact Or.inl (hq1 ▸ hfull_inf); exact Or.inr (hq2 ▸ hfull_inf)]

end FullOrderFence

/-! ### 5. Merged Fence (`n = 2 * h + 3`) -/

section MergedFence

/-- The height-`h` merged fence of order `2 * h + 3`, obtained from `barrycadeFullOrderFence h` by
merging the adjacent pair `{r.1, 2 * h + 3 - r.1}` into a brick of width `2 * h + 3` in every row
`r` with `0 < r.1`. -/
def barrycadeMergedFence (h : ℕ) : BrickFence h :=
  (barrycadeFullOrderFence h).mergeAdjacent
    (fun r ↦ if 0 < r.1 then some (r.1, 2 * h + 3 - r.1) else none)

/-- For `h ≥ 2`, the shifts of `barrycadeMergedFence h` are `r ↦ (r.1 : ℤ) + 1`. -/
theorem shift_barrycadeMergedFence {h : ℕ} (hh : 2 ≤ h) (r : Fin h) :
    (barrycadeMergedFence h).shift r = (r.1 : ℤ) + 1 := by
  rw [barrycadeMergedFence, BrickFence.mergeAdjacent_shift, shift_barrycadeFullOrderFence hh r]

/-- For `h ≥ 2`, `barrycadeMergedFence h` is breakfree. -/
theorem isBreakfree_barrycadeMergedFence {h : ℕ} (hh : 2 ≤ h) :
    (barrycadeMergedFence h).IsBreakfree :=
  BrickFence.isBreakfree_mergeAdjacent (isBreakfree_barrycadeFullOrderFence hh) _

/-- For `h ≥ 2`, `barrycadeMergedFence h` is skewed. -/
theorem isSkewed_barrycadeMergedFence {h : ℕ} (hh : 2 ≤ h) :
    (barrycadeMergedFence h).IsSkewed :=
  (BrickFence.isSkewed_mergeAdjacent _ _).mpr (isSkewed_barrycadeFullOrderFence hh)

/-- Row `0` of `barrycadeMergedFence h` (`h ≥ 2`) uses every width in `{1, ..., 2 * h + 3}`
except `2 * h + 3`. -/
theorem mem_bricks_barrycadeMergedFence_zero_iff {h : ℕ} (hh : 2 ≤ h) {r : Fin h}
    (hr : r.1 = 0) {b : ℕ} :
    b ∈ (barrycadeMergedFence h).bricks r ↔ 1 ≤ b ∧ b ≤ 2 * h + 3 ∧ b ≠ 2 * h + 3 := by
  have ht : (if 0 < r.1 then some (r.1, 2 * h + 3 - r.1) else none) = none := by simp [hr]
  rw [barrycadeMergedFence, BrickFence.mergeAdjacent_bricks_none _ _ ht,
    mem_bricks_barrycadeFullOrderFence_iff hh r]
  omega

/-- Row `r` (`0 < r.1`) of `barrycadeMergedFence h` (`h ≥ 2`) uses every width in
`{1, ..., 2 * h + 3}` except `r.1` and `2 * h + 3 - r.1`. -/
theorem mem_bricks_barrycadeMergedFence_pos_iff {h : ℕ} (hh : 2 ≤ h) {r : Fin h}
    (hr : 0 < r.1) {b : ℕ} :
    b ∈ (barrycadeMergedFence h).bricks r ↔
      1 ≤ b ∧ b ≤ 2 * h + 3 ∧ b ≠ r.1 ∧ b ≠ 2 * h + 3 - r.1 := by
  have ht : (if 0 < r.1 then some (r.1, 2 * h + 3 - r.1) else none) =
      some (r.1, 2 * h + 3 - r.1) := by simp [hr]
  have hprop := isProperFence_barrycadeFullOrderFence hh
  rw [BrickFence.isProperFence_iff, BrickFence.isDistinctBricks_iff] at hprop
  rw [barrycadeMergedFence, BrickFence.mergeAdjacent_bricks_some _ _ ht,
    mem_mergeAdjacentList_iff_of_infix (hprop.2.1 r) (infix_barrycadeFullOrderFence hh hr),
    mem_bricks_barrycadeFullOrderFence_iff hh r]
  have hrl : r.1 < h := r.isLt
  have hsum : r.1 + (2 * h + 3 - r.1) = 2 * h + 3 := by omega
  rw [hsum]; omega

/-- For `h ≥ 2`, `barrycadeMergedFence h` is a proper fence of order `2 * h + 3`. -/
theorem isProperFence_barrycadeMergedFence {h : ℕ} (hh : 2 ≤ h) :
    (barrycadeMergedFence h).IsProperFence (2 * h + 3) := by
  have hprop := isProperFence_barrycadeFullOrderFence hh
  rw [BrickFence.isProperFence_iff, BrickFence.isDistinctBricks_iff] at hprop
  rw [BrickFence.isProperFence_iff, BrickFence.isPosBricks_iff,
    BrickFence.isDistinctBricks_iff, BrickFence.isBricksLe_iff]
  refine ⟨fun r b hb ↦ ?_, fun r ↦ ?_, fun r b hb ↦ ?_⟩
  · by_cases hr : r.1 = 0
    · exact ((mem_bricks_barrycadeMergedFence_zero_iff hh hr).mp hb).1
    · exact ((mem_bricks_barrycadeMergedFence_pos_iff hh (Nat.pos_of_ne_zero hr)).mp hb).1
  · by_cases hr : r.1 = 0
    · have ht : (if 0 < r.1 then some (r.1, 2 * h + 3 - r.1) else none) = none := by simp [hr]
      rw [barrycadeMergedFence, BrickFence.mergeAdjacent_bricks_none _ _ ht]
      exact hprop.2.1 r
    · have hrpos : 0 < r.1 := Nat.pos_of_ne_zero hr
      have hrl : r.1 < h := r.isLt
      have ht : (if 0 < r.1 then some (r.1, 2 * h + 3 - r.1) else none) =
          some (r.1, 2 * h + 3 - r.1) := by simp [hrpos]
      have hnot : r.1 + (2 * h + 3 - r.1) ∉ (barrycadeFullOrderFence h).bricks r := fun hmem ↦ by
        have hbnd := (mem_bricks_barrycadeFullOrderFence_iff hh r).mp hmem; omega
      rw [barrycadeMergedFence, BrickFence.mergeAdjacent_bricks_some _ _ ht]
      exact nodup_mergeAdjacentList_of_infix (hprop.2.1 r) hnot
        (infix_barrycadeFullOrderFence hh hrpos)
  · by_cases hr : r.1 = 0
    · exact ((mem_bricks_barrycadeMergedFence_zero_iff hh hr).mp hb).2.1
    · exact ((mem_bricks_barrycadeMergedFence_pos_iff hh (Nat.pos_of_ne_zero hr)).mp hb).2.1

end MergedFence

/-! ### 6. Padded Fence (`n ≥ 2 * h + 3`) -/

section PaddedFence

/-- The height-`h` padded fence of order `n`, obtained by safely concatenating a mono-range
padding fence of widths `2 * h + 4 .. n` before `barrycadeMergedFence h`. -/
def barrycadePaddedFence (h n : ℕ) : BrickFence h :=
  (BrickFence.monoRangeFence h (2 * h + 4) (n + 1)).safeConcat (barrycadeMergedFence h)

/-- The left shift of row `r` in `barrycadePaddedFence h n` is `r.1 + 1`. -/
@[simp, grind =]
theorem shift_barrycadePaddedFence (h n : ℕ) (r : Fin h) :
    (barrycadePaddedFence h n).shift r = (r.1 : ℤ) + 1 := by
  rw [barrycadePaddedFence, BrickFence.safeConcat_shift, BrickFence.monoRangeFence_shift]

/-- For `h ≥ 2`, `barrycadePaddedFence h n` is breakfree. -/
theorem isBreakfree_barrycadePaddedFence {h : ℕ} (hh : 2 ≤ h) (n : ℕ) :
    (barrycadePaddedFence h n).IsBreakfree :=
  BrickFence.isBreakfree_safeConcat (BrickFence.isBreakfree_monoRangeFence (by omega) (n + 1))
    (BrickFence.isSkewed_monoRangeFence h (2 * h + 4) (n + 1)).2
    (isBreakfree_barrycadeMergedFence hh) (isSkewed_barrycadeMergedFence hh).1

/-- For `h ≥ 2`, `barrycadePaddedFence h n` is skewed. -/
theorem isSkewed_barrycadePaddedFence {h : ℕ} (hh : 2 ≤ h) (n : ℕ) :
    (barrycadePaddedFence h n).IsSkewed :=
  BrickFence.isSkewed_safeConcat (BrickFence.isSkewed_monoRangeFence h (2 * h + 4) (n + 1))
    (isSkewed_barrycadeMergedFence hh)

/-- Row `0` of `barrycadePaddedFence h n` (`h ≥ 2`, `2 * h + 3 ≤ n`) uses every width in
`{1, ..., n}` except `2 * h + 3`. -/
theorem mem_bricks_barrycadePaddedFence_zero_iff {h n : ℕ} (hh : 2 ≤ h) (hn : 2 * h + 3 ≤ n)
    {r : Fin h} (hr : r.1 = 0) {b : ℕ} :
    b ∈ (barrycadePaddedFence h n).bricks r ↔ 1 ≤ b ∧ b ≤ n ∧ b ≠ 2 * h + 3 := by
  rw [barrycadePaddedFence, BrickFence.safeConcat_bricks, List.mem_append,
    BrickFence.mem_monoRangeFence_bricks, mem_bricks_barrycadeMergedFence_zero_iff hh hr]; omega

/-- Row `r` (`0 < r.1`) of `barrycadePaddedFence h n` (`h ≥ 2`, `2 * h + 3 ≤ n`) uses every width
in `{1, ..., n}` except `r.1` and `2 * h + 3 - r.1`. -/
theorem mem_bricks_barrycadePaddedFence_pos_iff {h n : ℕ} (hh : 2 ≤ h) (hn : 2 * h + 3 ≤ n)
    {r : Fin h} (hr : 0 < r.1) {b : ℕ} :
    b ∈ (barrycadePaddedFence h n).bricks r ↔
      1 ≤ b ∧ b ≤ n ∧ b ≠ r.1 ∧ b ≠ 2 * h + 3 - r.1 := by
  rw [barrycadePaddedFence, BrickFence.safeConcat_bricks, List.mem_append,
    BrickFence.mem_monoRangeFence_bricks, mem_bricks_barrycadeMergedFence_pos_iff hh hr]
  have hrl : r.1 < h := r.isLt; omega

/-- For `h ≥ 2` and `2 * h + 3 ≤ n`, `barrycadePaddedFence h n` is a proper fence of order `n`. -/
theorem isProperFence_barrycadePaddedFence {h n : ℕ} (hh : 2 ≤ h) (hn : 2 * h + 3 ≤ n) :
    (barrycadePaddedFence h n).IsProperFence n := by
  have hmerged := isProperFence_barrycadeMergedFence hh
  rw [BrickFence.isProperFence_iff, BrickFence.isPosBricks_iff,
    BrickFence.isDistinctBricks_iff, BrickFence.isBricksLe_iff] at hmerged
  have hmerged_n : (barrycadeMergedFence h).IsProperFence n := by
    rw [BrickFence.isProperFence_iff, BrickFence.isPosBricks_iff,
      BrickFence.isDistinctBricks_iff, BrickFence.isBricksLe_iff]
    exact ⟨hmerged.1, hmerged.2.1, fun r b hb ↦ le_trans (hmerged.2.2 r b hb) hn⟩
  refine BrickFence.isProperFence_safeConcat
    (BrickFence.isProperFence_monoRangeFence (by omega) le_rfl) hmerged_n fun i b hb1 hb2 ↦ ?_
  rw [BrickFence.mem_monoRangeFence_bricks] at hb1
  have hb2' := hmerged.2.2 i b hb2; omega

end PaddedFence

/-! ### 7. Final Fence and Main Theorem -/

section FinalConstruction

/-- The aligned zero-shift final fence of height `h` and order `n`, obtained from
`barrycadePaddedFence h n` by appending `[2 * h + 3]` to row `0` and prepending `r.1` and
appending `[2 * h + 3 - r.1]` to each row `r` with `0 < r.1`. -/
def barrycadeFinalFence (h n : ℕ) : BrickFence h :=
  ⟨fun _ ↦ 0,
    fun r ↦ if r.1 = 0 then (barrycadePaddedFence h n).bricks r ++ [2 * h + 3]
      else r.1 :: ((barrycadePaddedFence h n).bricks r ++ [2 * h + 3 - r.1])⟩

@[simp, grind =]
lemma barrycadeFinalFence_shift (h n : ℕ) (r : Fin h) :
    (barrycadeFinalFence h n).shift r = 0 := rfl

lemma barrycadeFinalFence_bricks_zero {h n : ℕ} {r : Fin h} (hr : r.1 = 0) :
    (barrycadeFinalFence h n).bricks r = (barrycadePaddedFence h n).bricks r ++ [2 * h + 3] := by
  change (if r.1 = 0 then _ else _) = _
  simp [hr]

lemma barrycadeFinalFence_bricks_pos {h n : ℕ} {r : Fin h} (hr : 0 < r.1) :
    (barrycadeFinalFence h n).bricks r =
      r.1 :: ((barrycadePaddedFence h n).bricks r ++ [2 * h + 3 - r.1]) := by
  change (if r.1 = 0 then _ else _) = _
  simp [Nat.ne_of_gt hr]

private lemma mem_barrycadeFinalFence_row_iff (h n : ℕ) (r : Fin h) (b : ℕ) :
    b ∈ (barrycadeFinalFence h n).bricks r ↔
      b ∈ (barrycadePaddedFence h n).bricks r ∨ (r.1 = 0 ∧ b = 2 * h + 3) ∨
        (0 < r.1 ∧ (b = r.1 ∨ b = 2 * h + 3 - r.1)) := by
  by_cases hr : r.1 = 0
  · rw [barrycadeFinalFence_bricks_zero hr, List.mem_append, List.mem_singleton]
    simp [hr]
  · have hrpos : 0 < r.1 := Nat.pos_of_ne_zero hr
    rw [barrycadeFinalFence_bricks_pos hrpos, List.mem_cons, List.mem_append, List.mem_singleton]
    simp only [hr, false_and, hrpos, true_and, false_or]
    tauto

/-- For `h ≥ 2` and `2 * h + 3 ≤ n`, `barrycadeFinalFence h n` is a proper fence of order `n`. -/
theorem isProperFence_barrycadeFinalFence {h n : ℕ} (hh : 2 ≤ h) (hn : 2 * h + 3 ≤ n) :
    (barrycadeFinalFence h n).IsProperFence n := by
  have hpad := isProperFence_barrycadePaddedFence hh hn
  rw [BrickFence.isProperFence_iff, BrickFence.isPosBricks_iff,
    BrickFence.isDistinctBricks_iff, BrickFence.isBricksLe_iff] at hpad ⊢
  refine ⟨fun r b hb ↦ ?_, fun r ↦ ?_, fun r b hb ↦ ?_⟩
  · have hrl : r.1 < h := r.isLt
    rw [mem_barrycadeFinalFence_row_iff] at hb
    rcases hb with hb | ⟨_, rfl⟩ | ⟨hrpos, rfl | rfl⟩ <;> [exact hpad.1 r b hb; omega; omega; omega]
  · by_cases hr : r.1 = 0
    · rw [barrycadeFinalFence_bricks_zero hr, List.nodup_append]
      refine ⟨hpad.2.1 r, List.nodup_singleton _, fun x hx y hy heq ↦ ?_⟩
      rw [List.mem_singleton] at hy; subst hy heq
      exact ((mem_bricks_barrycadePaddedFence_zero_iff hh hn hr).mp hx).2.2 rfl
    · have hrpos : 0 < r.1 := Nat.pos_of_ne_zero hr
      have hrl : r.1 < h := r.isLt
      rw [barrycadeFinalFence_bricks_pos hrpos, List.nodup_cons, List.mem_append,
        List.mem_singleton, List.nodup_append]
      refine ⟨?_, hpad.2.1 r, List.nodup_singleton _, fun x hx y hy heq ↦ ?_⟩
      · rintro (hm | heq)
        · exact ((mem_bricks_barrycadePaddedFence_pos_iff hh hn hrpos).mp hm).2.2.1 rfl
        · omega
      · rw [List.mem_singleton] at hy; subst hy heq
        exact ((mem_bricks_barrycadePaddedFence_pos_iff hh hn hrpos).mp hx).2.2.2 rfl
  · have hrl : r.1 < h := r.isLt; rw [mem_barrycadeFinalFence_row_iff] at hb
    rcases hb with hb | ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ <;> [exact hpad.2.2 r b hb; omega; omega; omega]

/-- For `h ≥ 2` and `2 * h + 3 ≤ n`, every row of `barrycadeFinalFence h n` contains every brick
width `1 ≤ k ≤ n`. -/
theorem mem_bricks_barrycadeFinalFence {h n : ℕ} (hh : 2 ≤ h) (hn : 2 * h + 3 ≤ n) (i : Fin h)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    k ∈ (barrycadeFinalFence h n).bricks i := by
  rw [mem_barrycadeFinalFence_row_iff]
  by_cases hi : i.1 = 0
  · by_cases hk : k = 2 * h + 3
    · exact Or.inr (Or.inl ⟨hi, hk⟩)
    · exact Or.inl ((mem_bricks_barrycadePaddedFence_zero_iff hh hn hi).mpr ⟨hk1, hkn, hk⟩)
  · have hipos : 0 < i.1 := Nat.pos_of_ne_zero hi
    by_cases hk1' : k = i.1
    · exact Or.inr (Or.inr ⟨hipos, Or.inl hk1'⟩)
    · by_cases hk2' : k = 2 * h + 3 - i.1
      · exact Or.inr (Or.inr ⟨hipos, Or.inr hk2'⟩)
      · exact Or.inl
          ((mem_bricks_barrycadePaddedFence_pos_iff hh hn hipos).mpr ⟨hk1, hkn, hk1', hk2'⟩)

private lemma dropLast_append_singleton {α : Type*} (xs : List α) (x : α) :
    (xs ++ [x]).dropLast = xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    cases ys with
    | nil => rfl
    | cons z zs =>
      simp only [List.cons_append, List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]
      rw [← List.cons_append, ih]

/-- For every row `i`, the interior partial sums `dropLast.tail` of `barrycadeFinalFence h n` form
a sublist of the row partial sums of `(barrycadePaddedFence h n).shiftBy (-1)`. -/
theorem rowPartialSums_barrycadeFinalFence_sublist (h n : ℕ) (i : Fin h) :
    List.Sublist ((barrycadeFinalFence h n).rowPartialSums i).dropLast.tail
      (((barrycadePaddedFence h n).shiftBy (-1)).rowPartialSums i) := by
  have hshift : ((barrycadePaddedFence h n).shiftBy (-1)).shift i = (i.1 : ℤ) := by
    rw [BrickFence.shiftBy_shift, shift_barrycadePaddedFence]; ring
  have hG : ((barrycadePaddedFence h n).shiftBy (-1)).rowPartialSums i =
      intScanl (i.1 : ℤ) ((barrycadePaddedFence h n).bricks i) := by
    rw [BrickFence.rowPartialSums_def, hshift, BrickFence.shiftBy_bricks]
  rw [hG, BrickFence.rowPartialSums_def, barrycadeFinalFence_shift]
  by_cases hi : i.1 = 0
  · rw [barrycadeFinalFence_bricks_zero hi, intScanl_append, intScanl_cons, intScanl_nil,
      List.tail_cons, dropLast_append_singleton, hi]
    simp only [CharP.cast_eq_zero]; exact List.tail_sublist _
  · have hipos : 0 < i.1 := Nat.pos_of_ne_zero hi
    rw [barrycadeFinalFence_bricks_pos hipos, intScanl_cons, intScanl_append,
      intScanl_cons, intScanl_nil, List.tail_cons, zero_add, ← List.cons_append,
      dropLast_append_singleton, List.tail_cons]

/-- **Main Barrycade Existence Theorem**: for all positive integers `h ≥ 1` and `n ≥ 2 * h + 3`,
there exists a breakfree barrycade of height `h` and order `n`. -/
theorem thm_barrycade {h n : ℕ} (hh : 1 ≤ h) (hn : 2 * h + 3 ≤ n) :
    HasBreakfreeBarrycade h n := by
  rcases eq_or_lt_of_le hh with rfl | hh2
  · exact hasBreakfreeBarrycade_one n
  · exact BrickFence.toBreakfreeBarrycade_of_sublist (barrycadeFinalFence h n)
      ((barrycadePaddedFence h n).shiftBy (-1)) (isProperFence_barrycadeFinalFence hh2 hn)
      (fun i _ hk1 hkn ↦ mem_bricks_barrycadeFinalFence hh2 hn i hk1 hkn)
      ((BrickFence.isBreakfree_shiftBy (barrycadePaddedFence h n) (-1)).mpr
        (isBreakfree_barrycadePaddedFence hh2 n))
      (barrycadeFinalFence_shift h n) (rowPartialSums_barrycadeFinalFence_sublist h n)

end FinalConstruction

end Papers.arxiv_2609_24373
