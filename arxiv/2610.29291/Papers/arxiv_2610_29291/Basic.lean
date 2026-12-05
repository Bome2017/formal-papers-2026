module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Daugherty, Michaela Fahnestock,
   Shawn Huxtable, Michael Larson, Nourah Al Munayes, Storey Peacock, "Counting and constructing
   Latin tableaux", arXiv:2610.29291v1, https://arxiv.org/abs/2610.29291v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.WidePartition
public import PaperLib.Combinatorics.Young.HookSum
public import PaperLib.Combinatorics.Young.RowLens
public import PaperLib.Combinatorics.Young.FrobeniusSymbol
public import PaperLib.Combinatorics.Young.NearBalanced

/-!
# Paper-Specific Preliminaries: Partwise Addition, Decomposability, and Single Columns

Paper-specific Section 2 building blocks from Daugherty et al. (`arXiv:2610.29291`) built on top
of `PaperLib.Combinatorics.Young.WidePartition` (`YoungDiagram.IsSubpartition`,
`YoungDiagram.IsLowerSubpartition`, `YoungDiagram.IsWide`, `YoungDiagram.LatinTableauOfType`,
`YoungDiagram.LatinTableau`, `YoungDiagram.IsLatin`, `YoungDiagram.ltCount`,
`YoungDiagram.IsLatin.isWide`, and `Nat.Partition.{IsWide, IsLatin}`):

- `Papers.arxiv_2610_29291.partAdd`: partwise row addition of Young diagrams.
- `Papers.arxiv_2610_29291.IsDecomposable`: partwise decomposability into two nonempty wide
  Young diagrams.
- `Papers.arxiv_2610_29291.HasSquareCorner`: equality `lam.rowLen 0 = lam.colLen 0`.
- `Papers.arxiv_2610_29291.singleCol`, `Papers.arxiv_2610_29291.isWide_singleCol_iff`:
  single-column Young diagram `(1^h)` and its wideness characterization `h ≤ 1`.

## Source correspondence

Corresponds to Section 2 of Daugherty et al. (`arXiv:2610.29291`).
-/

@[expose] public section

namespace Papers.arxiv_2610_29291

open scoped BigOperators Finset
open YoungDiagram (IsSubpartition IsLowerSubpartition IsWide)

/-! ### Partwise Addition, Decomposability, Single Columns, and Square Corners -/

/-- Antitonicity of pointwise summed row lengths for `partAdd`. -/
theorem partAdd_anti (lam μ : YoungDiagram) :
    Antitone (fun i : Fin (max (lam.colLen 0) (μ.colLen 0)) ↦ lam.rowLen i.val + μ.rowLen i.val) :=
  fun _ _ hij ↦ Nat.add_le_add (lam.rowLen_anti _ _ hij) (μ.rowLen_anti _ _ hij)

/-- Partwise addition of two Young diagrams:
`(partAdd lam μ).rowLen i = lam.rowLen i + μ.rowLen i`. -/
def partAdd (lam μ : YoungDiagram) : YoungDiagram :=
  YoungDiagram.ofRowLensFin
    (fun i : Fin (max (lam.colLen 0) (μ.colLen 0)) ↦ lam.rowLen i.val + μ.rowLen i.val)
    (partAdd_anti lam μ)

/-- Definitional unfolding of `partAdd lam μ` via `YoungDiagram.ofRowLensFin`. -/
theorem partAdd_def (lam μ : YoungDiagram) :
    partAdd lam μ =
      YoungDiagram.ofRowLensFin
        (fun i : Fin (max (lam.colLen 0) (μ.colLen 0)) ↦ lam.rowLen i.val + μ.rowLen i.val)
        (partAdd_anti lam μ) :=
  rfl

/-- Row lengths add pointwise under `partAdd`. -/
@[simp, grind =]
theorem rowLen_partAdd (lam μ : YoungDiagram) (i : ℕ) :
    (partAdd lam μ).rowLen i = lam.rowLen i + μ.rowLen i := by
  rw [partAdd_def]
  by_cases hi : i < max (lam.colLen 0) (μ.colLen 0)
  · exact YoungDiagram.rowLen_ofRowLensFin _ (partAdd_anti lam μ) ⟨i, hi⟩
  · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ (partAdd_anti lam μ) (Nat.not_lt.mp hi)]
    have hi₁ : lam.colLen 0 ≤ i := (le_max_left _ _).trans (Nat.not_lt.mp hi)
    have hi₂ : μ.colLen 0 ≤ i := (le_max_right _ _).trans (Nat.not_lt.mp hi)
    rw [YoungDiagram.rowLen_eq_zero_of_colLen_le hi₁, YoungDiagram.rowLen_eq_zero_of_colLen_le hi₂]

/-- The height of `partAdd lam μ` is the maximum of the heights of `lam` and `μ`. -/
@[simp, grind =]
theorem colLen_zero_partAdd (lam μ : YoungDiagram) :
    (partAdd lam μ).colLen 0 = max (lam.colLen 0) (μ.colLen 0) := by
  refine eq_of_forall_lt_iff fun i ↦ ?_
  rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen, rowLen_partAdd, lt_max_iff,
    Nat.add_pos_iff_pos_or_pos, ← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen,
    ← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]

/-- Commutativity of partwise addition `partAdd`. -/
theorem partAdd_comm (lam μ : YoungDiagram) : partAdd lam μ = partAdd μ lam :=
  YoungDiagram.rowLen_injective (funext fun i ↦ by simp [add_comm])

/-- Associativity of partwise addition `partAdd`. -/
theorem partAdd_assoc (lam μ ν : YoungDiagram) :
    partAdd (partAdd lam μ) ν = partAdd lam (partAdd μ ν) :=
  YoungDiagram.rowLen_injective (funext fun i ↦ by simp [add_assoc])

/-- Right identity for partwise addition: `partAdd lam ⊥ = lam`. -/
@[simp]
theorem partAdd_bot (lam : YoungDiagram) : partAdd lam ⊥ = lam :=
  YoungDiagram.rowLen_injective (funext fun i ↦ by simp)

/-- Left identity for partwise addition: `partAdd ⊥ lam = lam`. -/
@[simp]
theorem bot_partAdd (lam : YoungDiagram) : partAdd ⊥ lam = lam :=
  YoungDiagram.rowLen_injective (funext fun i ↦ by simp)

/-- `partAdd lam μ = ⊥` if and only if both `lam` and `μ` are `⊥`. -/
@[simp]
theorem partAdd_eq_bot_iff {lam μ : YoungDiagram} : partAdd lam μ = ⊥ ↔ lam = ⊥ ∧ μ = ⊥ := by
  constructor
  · intro h
    have hrow : ∀ i, lam.rowLen i = 0 ∧ μ.rowLen i = 0 := fun i ↦ by
      have hi := congrArg (fun ξ : YoungDiagram ↦ ξ.rowLen i) h
      simp only [rowLen_partAdd, YoungDiagram.rowLen_bot] at hi
      omega
    exact ⟨YoungDiagram.rowLen_injective (funext fun i ↦ by
        rw [(hrow i).1, YoungDiagram.rowLen_bot]),
      YoungDiagram.rowLen_injective (funext fun i ↦ by
        rw [(hrow i).2, YoungDiagram.rowLen_bot])⟩
  · rintro ⟨rfl, rfl⟩
    exact partAdd_bot ⊥

/-- Partwise addition adds box counts: `(partAdd lam μ).card = lam.card + μ.card`. -/
@[simp]
theorem card_partAdd (lam μ : YoungDiagram) : (partAdd lam μ).card = lam.card + μ.card := by
  rw [YoungDiagram.card_eq_sum_range_rowLen (partAdd lam μ) (by rw [colLen_zero_partAdd]),
    YoungDiagram.card_eq_sum_range_rowLen lam (le_max_left _ _),
    YoungDiagram.card_eq_sum_range_rowLen μ (le_max_right _ _),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ rowLen_partAdd lam μ i

/-- Erasing the top row commutes with `partAdd`. -/
@[simp]
theorem eraseFirstRow_partAdd (lam μ : YoungDiagram) :
    (partAdd lam μ).eraseFirstRow = partAdd lam.eraseFirstRow μ.eraseFirstRow :=
  YoungDiagram.rowLen_injective (funext fun i ↦ by simp)

/-- Lower subpartitions with a common shift `k` combine under `partAdd`. -/
theorem isLowerSubpartition_partAdd {lam₁ lam₂ μ₁ μ₂ : YoungDiagram} {k : ℕ}
    (h₁ : ∀ i, lam₁.rowLen i = lam₂.rowLen (i + k))
    (h₂ : ∀ i, μ₁.rowLen i = μ₂.rowLen (i + k)) :
    IsLowerSubpartition (partAdd lam₁ μ₁) (partAdd lam₂ μ₂) :=
  YoungDiagram.isLowerSubpartition_iff.mpr ⟨k, fun i ↦ by simp [h₁ i, h₂ i]⟩

/-- A wide partition `lam` is **decomposable** if it is the partwise sum of two nonempty wide
partitions. -/
def IsDecomposable (lam : YoungDiagram) : Prop :=
  ∃ μ ν : YoungDiagram, μ ≠ ⊥ ∧ ν ≠ ⊥ ∧ IsWide μ ∧ IsWide ν ∧ lam = partAdd μ ν

/-- Definitional unfolding of `IsDecomposable lam`. -/
theorem isDecomposable_def (lam : YoungDiagram) :
    IsDecomposable lam ↔
      ∃ μ ν : YoungDiagram, μ ≠ ⊥ ∧ ν ≠ ⊥ ∧ IsWide μ ∧ IsWide ν ∧ lam = partAdd μ ν :=
  Iff.rfl

/-- The empty Young diagram `⊥` is not decomposable. -/
@[simp]
theorem not_isDecomposable_bot : ¬ IsDecomposable ⊥ := by
  rintro ⟨μ, ν, hμ, _, _, _, hEq⟩
  exact hμ (partAdd_eq_bot_iff.mp hEq.symm).1

/-- A Young diagram `lam` has a **square corner** if `lam.rowLen 0 = lam.colLen 0`. -/
def HasSquareCorner (lam : YoungDiagram) : Prop :=
  lam.rowLen 0 = lam.colLen 0

/-- Definitional unfolding of `HasSquareCorner lam`. -/
theorem hasSquareCorner_def (lam : YoungDiagram) :
    HasSquareCorner lam ↔ lam.rowLen 0 = lam.colLen 0 :=
  Iff.rfl

/-- `lam` has a square corner iff its first row and first column have equal length. -/
@[simp, grind =]
theorem hasSquareCorner_iff {lam : YoungDiagram} :
    HasSquareCorner lam ↔ lam.rowLen 0 = lam.colLen 0 :=
  Iff.rfl

/-- Every self-conjugate Young diagram has a square corner. -/
theorem hasSquareCorner_of_isSelfConjugate {lam : YoungDiagram} (h : lam.transpose = lam) :
    HasSquareCorner lam := by
  rw [hasSquareCorner_iff, ← YoungDiagram.rowLen_transpose, h]

/-- Antitonicity helper for `singleCol`. -/
theorem singleCol_anti (h : ℕ) : Antitone (fun _ : Fin h ↦ 1) :=
  fun _ _ _ ↦ le_rfl

/-- The single-column Young diagram `(1^h)` of height `h`. -/
def singleCol (h : ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (fun _ : Fin h ↦ 1) (singleCol_anti h)

/-- Definitional unfolding of `singleCol h` via `YoungDiagram.ofRowLensFin`. -/
theorem singleCol_def (h : ℕ) :
    singleCol h = YoungDiagram.ofRowLensFin (fun _ : Fin h ↦ 1) (singleCol_anti h) :=
  rfl

/-- The single-column diagram of height `0` is empty. -/
@[simp]
theorem singleCol_zero : singleCol 0 = ⊥ :=
  YoungDiagram.rowLen_injective (funext fun i ↦ by
    rw [singleCol_def,
      YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ (singleCol_anti 0) i.zero_le,
      YoungDiagram.rowLen_bot])

/-- Row `i` of `singleCol h` has length `1` for `i < h` and `0` otherwise. -/
@[simp, grind =]
theorem rowLen_singleCol (h i : ℕ) : (singleCol h).rowLen i = if i < h then 1 else 0 := by
  rw [singleCol_def]
  split_ifs with hi
  · exact YoungDiagram.rowLen_ofRowLensFin _ (singleCol_anti h) ⟨i, hi⟩
  · exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ (singleCol_anti h) (Nat.not_lt.mp hi)

/-- The first column of `singleCol h` has length `h`. -/
@[grind =]
theorem colLen_zero_singleCol (h : ℕ) : (singleCol h).colLen 0 = h := by
  refine eq_of_forall_lt_iff fun i ↦ ?_
  rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen, rowLen_singleCol]
  split_ifs with hi <;> omega

/-- Column `j` of `singleCol h` has length `h` for `j = 0` and `0` otherwise. -/
@[simp]
theorem colLen_singleCol (h j : ℕ) : (singleCol h).colLen j = if j = 0 then h else 0 := by
  split_ifs with hj
  · subst hj; exact colLen_zero_singleCol h
  · exact eq_of_forall_lt_iff fun i ↦ by
      rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen, rowLen_singleCol]
      split_ifs <;> omega

/-- The box count of `singleCol h` is `h`. -/
@[simp]
theorem card_singleCol (h : ℕ) : (singleCol h).card = h := by
  rw [singleCol_def, YoungDiagram.card_ofRowLensFin _ (singleCol_anti h)]
  simp

/-- Erasing the top row of `singleCol h` yields `singleCol (h - 1)`. -/
@[simp]
theorem eraseFirstRow_singleCol (h : ℕ) : (singleCol h).eraseFirstRow = singleCol (h - 1) :=
  YoungDiagram.rowLen_injective (funext fun i ↦ by
    rw [YoungDiagram.rowLen_eraseFirstRow, rowLen_singleCol, rowLen_singleCol]
    split_ifs <;> omega)

/-- The single-column diagram `singleCol h` is wide if and only if `h ≤ 1`. -/
theorem isWide_singleCol_iff {h : ℕ} : IsWide (singleCol h) ↔ h ≤ 1 := by
  constructor
  · intro hw
    have hle := hw.colLen_zero_le_rowLen_zero
    rw [colLen_zero_singleCol, rowLen_singleCol] at hle
    split_ifs at hle <;> omega
  · intro hh
    rw [YoungDiagram.isWide_iff]
    intro μ hμ
    have hcol : μ.colLen 0 ≤ 1 := hμ.colLen_zero_le.trans ((colLen_zero_singleCol h).le.trans hh)
    rw [YoungDiagram.dominates_iff]
    intro k
    rcases k with _ | k
    · simp
    · rw [YoungDiagram.sum_range_rowLen_eq_card_filter_fst,
        YoungDiagram.sum_range_rowLen_eq_card_filter_fst]
      have hsub : (μ.transpose.cells.filter fun c ↦ c.1 < k + 1) =
          (μ.cells.filter fun c ↦ c.2 < k + 1).image Prod.swap := by
        ext ⟨a, b⟩
        simp
      have hcard_tr : (μ.transpose.cells.filter fun c ↦ c.1 < k + 1).card ≤ μ.card := by
        rw [hsub, Finset.card_image_of_injective _ Prod.swap_injective]
        exact Finset.card_le_card (Finset.filter_subset _ _)
      have hcard_mu : (μ.cells.filter fun c ↦ c.1 < k + 1).card = μ.card := by
        rw [← YoungDiagram.sum_range_rowLen_eq_card_filter_fst,
          ← YoungDiagram.card_eq_sum_range_rowLen μ (hcol.trans (Nat.le_add_left 1 k))]
      omega

end Papers.arxiv_2610_29291

