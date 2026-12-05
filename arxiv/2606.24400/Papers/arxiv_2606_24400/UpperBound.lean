module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Møller Nielsen, "Improved asymptotic
   upper bound on the $n$-queens completion threshold", arXiv:2606.24400 (v1),
   https://arxiv.org/abs/2606.24400v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24400.Asymptotics

/-!
# Asymptotic Upper Bound $qc(n) < 0.216 n$ for Odd and Even Boards

Completion of the formalization of Hugo Møller Nielsen, *Improved asymptotic upper bound on the
$n$-queens completion threshold* (`arXiv:2606.24400v1`, `qc_ub.tex`),
under standard Lean axioms. To deduce the strict bound $qc(N) < 0.216 N$ directly for both odd
$N = n$ and even $N = n + 1$, `targetQueensCount n` selects $m \equiv 1 \pmod 6$ inside
$(0.216 n - 6, 0.216 n)$ so that $m < 0.216 n < 0.216 (n + 1)$ while $m / n \to 0.216$ from below.

## Main declarations

- **Continuity perturbation & odd boards**: `exists_margin_nielsenWeightFn`,
  `targetQueensCount`, `upperBoundThreshold`,
  `not_isCompletableNQueens_nielsenPartialConfig_large`.
- **Upper-left embedding & even boards**: `embedUpperLeft`, `evenBoardConfig`,
  `isPartialNQueens_evenBoardConfig`, `ncard_evenBoardConfig`, `evenBoardWeight`,
  `evenBoardWeight_mem_Icc`, `coversSet_evenBoardWeight`, `lineWeightSum_evenBoardWeight`,
  `not_isCompletableNQueens_evenBoardConfig_large`, `completionThreshold_even_lt_large`.
- **Main theorem**: `improved_upperbound_qc`.

## Source correspondence

- Section 3.3 continuity perturbation (`qc_ub.tex:3825–3840`):
  `exists_margin_nielsenWeightFn`, `targetQueensCount`,
  `not_isCompletableNQueens_nielsenPartialConfig_large`.
- Section 3.3 odd-to-even embedding (`qc_ub.tex:3841–3843`): `embedUpperLeft`,
  `evenBoardConfig`, `isPartialNQueens_evenBoardConfig`, `ncard_evenBoardConfig`,
  `evenBoardWeight`, `evenBoardWeight_mem_Icc`, `coversSet_evenBoardWeight`,
  `lineWeightSum_evenBoardWeight`, `not_isCompletableNQueens_evenBoardConfig_large`,
  `completionThreshold_even_lt_large`.
- `\label{thm:improved_upperbound_qc}` (`qc_ub.tex:3846–3848`): `improved_upperbound_qc`.

## Formalization Notes

None for the statements in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2606_24400

open Combinatorics.Chessboard

/-! ### 1. Continuity Margin and Choice of $m \equiv 1 \pmod 6$ -/

section ContinuityAndQueenCount

/-- Continuity margin around `t = 216 / 1000` at `α = 329 / 100`: there exists `δ > 0` such that
every `t ∈ [216 / 1000 - δ, 216 / 1000]` satisfies the domain, `[0, 1]`-peak, and `0.7838`
total-weight-coefficient bounds. -/
theorem exists_margin_nielsenWeightFn :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Icc (216 / 1000 - δ) (216 / 1000),
      0 < t ∧ t < 1 / (329 / 100 : ℝ) ∧
        (329 / 100 : ℝ) * (1 - t) / 4 ≤ 1 ∧
        nielsenWeightFn t (329 / 100) ≤ 7838 / 10000 := by
  have hcont : ContinuousAt (fun t ↦ nielsenWeightFn t (329 / 100)) (216 / 1000) :=
    (continuous_nielsenWeightFn (329 / 100)).continuousAt
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.continuousAt_iff.mp hcont (1 / 100000) (by norm_num)
  refine ⟨min (1 / 10) (δ₀ / 2), by positivity, fun t ⟨ht1, ht2⟩ ↦ ?_⟩
  have hmin1 : min (1 / 10) (δ₀ / 2) ≤ 1 / 10 := min_le_left _ _
  have hmin2 : min (1 / 10) (δ₀ / 2) ≤ δ₀ / 2 := min_le_right _ _
  have hdist : dist t (216 / 1000) < δ₀ := by
    rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
  have hf_lt : nielsenWeightFn t (329 / 100) -
      nielsenWeightFn (216 / 1000) (329 / 100) < 1 / 100000 :=
    (le_abs_self _).trans_lt (Real.dist_eq _ _ ▸ hball hdist)
  exact ⟨by linarith, by linarith, by linarith, by linarith [nielsenWeightFn_eval_target_le]⟩

/-- Explicit queen count $m \equiv 1 \pmod 6$ strictly below $0.216 n$ and within $6$ of
$0.216 n$. -/
def targetQueensCount (n : ℕ) : ℕ :=
  let k := (216 * n - 1) / 1000
  k - (k + 5) % 6

/-- Definitional unfolding of `targetQueensCount`. -/
theorem targetQueensCount_def :
    targetQueensCount = fun n : ℕ ↦
      let k := (216 * n - 1) / 1000
      k - (k + 5) % 6 := (rfl)

/-- Pointwise evaluation of `targetQueensCount`. -/
@[simp, grind =]
theorem targetQueensCount_apply (n : ℕ) :
    targetQueensCount n =
      (216 * n - 1) / 1000 - ((216 * n - 1) / 1000 + 5) % 6 := (rfl)

/-- For `100 ≤ n`, `targetQueensCount n` is at least `7`. -/
theorem seven_le_targetQueensCount {n : ℕ} (hn : 100 ≤ n) : 7 ≤ targetQueensCount n := by
  rw [targetQueensCount_apply]; omega

/-- For `100 ≤ n`, `targetQueensCount n` is at least `2`. -/
theorem two_le_targetQueensCount {n : ℕ} (hn : 100 ≤ n) : 2 ≤ targetQueensCount n :=
  le_trans (by decide) (seven_le_targetQueensCount hn)

/-- For `100 ≤ n`, `targetQueensCount n` satisfies `targetQueensCount n % 6 = 1`. -/
theorem targetQueensCount_mod_six {n : ℕ} (hn : 100 ≤ n) : targetQueensCount n % 6 = 1 := by
  rw [targetQueensCount_apply]; omega

/-- For `100 ≤ n`, `targetQueensCount n ≤ n`. -/
theorem targetQueensCount_le {n : ℕ} (hn : 100 ≤ n) : targetQueensCount n ≤ n := by
  rw [targetQueensCount_apply]; omega

/-- For `100 ≤ n`, `(targetQueensCount n : ℝ) < (216 / 1000 : ℝ) * (n : ℝ)`. -/
theorem targetQueensCount_lt_mul {n : ℕ} (hn : 100 ≤ n) :
    (targetQueensCount n : ℝ) < (216 / 1000 : ℝ) * (n : ℝ) := by
  have hnat : 1000 * targetQueensCount n < 216 * n := by rw [targetQueensCount_apply]; omega
  have hreal : (1000 : ℝ) * (targetQueensCount n : ℝ) < 216 * (n : ℝ) := by exact_mod_cast hnat
  linarith

/-- For `100 ≤ n`, `(216 / 1000 : ℝ) - 6 / (n : ℝ) ≤ (targetQueensCount n : ℝ) / (n : ℝ)`. -/
theorem sub_div_le_targetQueensCount_div {n : ℕ} (hn : 100 ≤ n) :
    (216 / 1000 : ℝ) - 6 / (n : ℝ) ≤ (targetQueensCount n : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hnat : 216 * n ≤ 1000 * targetQueensCount n + 6000 := by
    rw [targetQueensCount_apply]; omega
  have hreal : 216 * (n : ℝ) ≤ 1000 * (targetQueensCount n : ℝ) + 6000 := by exact_mod_cast hnat
  rw [le_div_iff₀ hn_pos, sub_mul, div_mul_cancel₀ _ hn_pos.ne']
  linarith

end ContinuityAndQueenCount

/-! ### 2. Upper-Left Board Embedding and Weight Extension for $(n + 1) \times (n + 1)$ -/

section EvenBoardEmbedding

/-- Canonical upper-left inclusion of `squareBoard n` into `squareBoard (n + 1)`. -/
def embedUpperLeft (n : ℕ) (v : squareBoard n) : squareBoard (n + 1) :=
  ⟨v.1, by
    have hv := mem_squareBoard_iff.mp v.2
    exact mem_squareBoard_iff.mpr ⟨hv.1, by omega, hv.2.2.1, by omega⟩⟩

/-- Definitional unfolding of `embedUpperLeft`. -/
theorem embedUpperLeft_def (n : ℕ) :
    embedUpperLeft n = fun v : squareBoard n ↦
      ⟨v.1, by
        have hv := mem_squareBoard_iff.mp v.2
        exact mem_squareBoard_iff.mpr ⟨hv.1, by omega, hv.2.2.1, by omega⟩⟩ := (rfl)

/-- `embedUpperLeft n` preserves the underlying `(i, j)` integer coordinates. -/
@[simp, grind =]
theorem coe_embedUpperLeft (n : ℕ) (v : squareBoard n) :
    (embedUpperLeft n v).1 = v.1 := (rfl)

/-- `embedUpperLeft n` is injective. -/
theorem injective_embedUpperLeft (n : ℕ) : Function.Injective (embedUpperLeft n) :=
  fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)

/-- Image of a configuration `Q'` on `squareBoard n` inside the upper-left $n \times n$ subboard
of `squareBoard (n + 1)`. -/
def evenBoardConfig (n : ℕ) (Q' : Set (squareBoard n)) : Set (squareBoard (n + 1)) :=
  embedUpperLeft n '' Q'

/-- Definitional unfolding of `evenBoardConfig`. -/
theorem evenBoardConfig_def (n : ℕ) (Q' : Set (squareBoard n)) :
    evenBoardConfig n Q' = embedUpperLeft n '' Q' := (rfl)

/-- Membership characterization for `evenBoardConfig`. -/
@[simp, grind =]
theorem mem_evenBoardConfig_iff {n : ℕ} {Q' : Set (squareBoard n)} {u : squareBoard (n + 1)} :
    u ∈ evenBoardConfig n Q' ↔ ∃ v ∈ Q', embedUpperLeft n v = u := Iff.rfl

/-- Embedding a partial $n$-queens configuration into the upper-left $n \times n$ subboard yields
a partial $(n + 1)$-queens configuration. -/
theorem isPartialNQueens_evenBoardConfig {n : ℕ} {Q' : Set (squareBoard n)}
    (hQ' : IsPartialNQueens n Q') :
    IsPartialNQueens (n + 1) (evenBoardConfig n Q') := by
  rw [isPartialNQueens_iff] at hQ' ⊢
  rintro _ ⟨q₁, hq₁, rfl⟩ _ ⟨q₂, hq₂, rfl⟩ hne
  exact hQ' q₁ hq₁ q₂ hq₂ fun h ↦ hne (congrArg (embedUpperLeft n) h)

/-- `evenBoardConfig n Q'` has the same cardinality as `Q'`. -/
@[simp]
theorem ncard_evenBoardConfig (n : ℕ) (Q' : Set (squareBoard n)) :
    (evenBoardConfig n Q').ncard = Q'.ncard := by
  rw [evenBoardConfig_def, Set.ncard_image_of_injective Q' (injective_embedUpperLeft n)]

/-- Extension of a line weighting `w : QueenLine n → ℝ` to `QueenLine (n + 1)` by assigning weight
`1` to row `n + 1` and column `n + 1`, shifting main-diagonal indices `k ∈ [2, 2n]` to `k - 1`,
preserving antidiagonal indices `k ∈ [1, 2n - 1]`, and assigning `0` to the new boundary
diagonals and antidiagonals. -/
def evenBoardWeight (n : ℕ) (w : QueenLine n → ℝ) : QueenLine (n + 1) → ℝ
  | .row i hi => if h : i ≤ (n : ℤ) then w (.row i ⟨hi.1, h⟩) else 1
  | .col j hj => if h : j ≤ (n : ℤ) then w (.col j ⟨hj.1, h⟩) else 1
  | .diag k _ =>
      if h : k - 1 ∈ Set.Icc (1 : ℤ) (2 * (n : ℤ) - 1) then w (.diag (k - 1) h) else 0
  | .antidiag k _ =>
      if h : k ∈ Set.Icc (1 : ℤ) (2 * (n : ℤ) - 1) then w (.antidiag k h) else 0

/-- Definitional unfolding of `evenBoardWeight`. -/
theorem evenBoardWeight_def (n : ℕ) (w : QueenLine n → ℝ) :
    evenBoardWeight n w = fun L ↦
      match L with
      | .row i hi => if h : i ≤ (n : ℤ) then w (.row i ⟨hi.1, h⟩) else 1
      | .col j hj => if h : j ≤ (n : ℤ) then w (.col j ⟨hj.1, h⟩) else 1
      | .diag k _ =>
          if h : k - 1 ∈ Set.Icc (1 : ℤ) (2 * (n : ℤ) - 1) then w (.diag (k - 1) h) else 0
      | .antidiag k _ =>
          if h : k ∈ Set.Icc (1 : ℤ) (2 * (n : ℤ) - 1) then w (.antidiag k h) else 0 := (rfl)

/-- Evaluation of `evenBoardWeight` on a row line. -/
@[simp]
theorem evenBoardWeight_row {n : ℕ} (w : QueenLine n → ℝ) (i : ℤ)
    (hi : i ∈ Set.Icc (1 : ℤ) ((n + 1 : ℕ) : ℤ)) :
    evenBoardWeight n w (.row i hi) =
      if h : i ≤ (n : ℤ) then w (.row i ⟨hi.1, h⟩) else 1 := (rfl)

/-- Evaluation of `evenBoardWeight` on a column line. -/
@[simp]
theorem evenBoardWeight_col {n : ℕ} (w : QueenLine n → ℝ) (j : ℤ)
    (hj : j ∈ Set.Icc (1 : ℤ) ((n + 1 : ℕ) : ℤ)) :
    evenBoardWeight n w (.col j hj) =
      if h : j ≤ (n : ℤ) then w (.col j ⟨hj.1, h⟩) else 1 := (rfl)

/-- Evaluation of `evenBoardWeight` on a main diagonal line. -/
@[simp]
theorem evenBoardWeight_diag {n : ℕ} (w : QueenLine n → ℝ) (k : ℤ)
    (hk : k ∈ Set.Icc (1 : ℤ) (2 * ((n + 1 : ℕ) : ℤ) - 1)) :
    evenBoardWeight n w (.diag k hk) =
      if h : k - 1 ∈ Set.Icc (1 : ℤ) (2 * (n : ℤ) - 1) then w (.diag (k - 1) h) else 0 := (rfl)

/-- Evaluation of `evenBoardWeight` on an antidiagonal line. -/
@[simp]
theorem evenBoardWeight_antidiag {n : ℕ} (w : QueenLine n → ℝ) (k : ℤ)
    (hk : k ∈ Set.Icc (1 : ℤ) (2 * ((n + 1 : ℕ) : ℤ) - 1)) :
    evenBoardWeight n w (.antidiag k hk) =
      if h : k ∈ Set.Icc (1 : ℤ) (2 * (n : ℤ) - 1) then w (.antidiag k h) else 0 := (rfl)

private lemma queenLine_diag_congr {n : ℕ} {k₁ k₂ : ℤ}
    {h₁ : k₁ ∈ Set.Icc (1 : ℤ) (2 * (n : ℤ) - 1)}
    {h₂ : k₂ ∈ Set.Icc (1 : ℤ) (2 * (n : ℤ) - 1)} (heq : k₁ = k₂) :
    QueenLine.diag k₁ h₁ = QueenLine.diag k₂ h₂ := by
  subst heq; rfl

/-- Row weight of an embedded upper-left square agrees with the original row weight. -/
@[simp]
theorem evenBoardWeight_rowOf_embedUpperLeft (n : ℕ) (w : QueenLine n → ℝ) (v : squareBoard n) :
    evenBoardWeight n w (QueenLine.rowOf (embedUpperLeft n v)) = w (QueenLine.rowOf v) := by
  rw [QueenLine.rowOf_def, QueenLine.rowOf_def, evenBoardWeight_row]
  exact dite_eq_left (mem_squareBoard_iff.mp v.2).2.1

/-- Column weight of an embedded upper-left square agrees with the original column weight. -/
@[simp]
theorem evenBoardWeight_colOf_embedUpperLeft (n : ℕ) (w : QueenLine n → ℝ) (v : squareBoard n) :
    evenBoardWeight n w (QueenLine.colOf (embedUpperLeft n v)) = w (QueenLine.colOf v) := by
  rw [QueenLine.colOf_def, QueenLine.colOf_def, evenBoardWeight_col]
  exact dite_eq_left (mem_squareBoard_iff.mp v.2).2.2.2

/-- Main-diagonal weight of an embedded upper-left square agrees with the original main-diagonal
weight. -/
@[simp]
theorem evenBoardWeight_diagOf_embedUpperLeft (n : ℕ) (w : QueenLine n → ℝ) (v : squareBoard n) :
    evenBoardWeight n w (QueenLine.diagOf (embedUpperLeft n v)) = w (QueenLine.diagOf v) := by
  have hv := mem_squareBoard_iff.mp v.2
  have hmem : (embedUpperLeft n v).1.2 - (embedUpperLeft n v).1.1 + ((n + 1 : ℕ) : ℤ) - 1 ∈
      Set.Icc (1 : ℤ) (2 * (n : ℤ) - 1) := by
    simp only [coe_embedUpperLeft, Set.mem_Icc, Nat.cast_add, Nat.cast_one]; omega
  rw [QueenLine.diagOf_def, QueenLine.diagOf_def, evenBoardWeight_diag, dite_eq_left hmem]
  refine congrArg w (queenLine_diag_congr ?_)
  simp only [coe_embedUpperLeft, Nat.cast_add, Nat.cast_one]; omega

/-- Antidiagonal weight of an embedded upper-left square agrees with the original antidiagonal
weight. -/
@[simp]
theorem evenBoardWeight_antidiagOf_embedUpperLeft (n : ℕ) (w : QueenLine n → ℝ)
    (v : squareBoard n) :
    evenBoardWeight n w (QueenLine.antidiagOf (embedUpperLeft n v)) =
      w (QueenLine.antidiagOf v) := by
  have hv := mem_squareBoard_iff.mp v.2
  have hmem : (embedUpperLeft n v).1.1 + (embedUpperLeft n v).1.2 - 1 ∈
      Set.Icc (1 : ℤ) (2 * (n : ℤ) - 1) := by
    simp only [coe_embedUpperLeft, Set.mem_Icc]; omega
  rw [QueenLine.antidiagOf_def, QueenLine.antidiagOf_def, evenBoardWeight_antidiag,
    dite_eq_left hmem]
  rfl

/-- Nonnegativity of `w` is preserved by `evenBoardWeight n w`. -/
theorem evenBoardWeight_nonneg {n : ℕ} {w : QueenLine n → ℝ} (hw : ∀ L, 0 ≤ w L)
    (L : QueenLine (n + 1)) : 0 ≤ evenBoardWeight n w L := by
  cases L with
  | row i hi => rw [evenBoardWeight_row]; split_ifs <;> [exact hw _; exact zero_le_one]
  | col j hj => rw [evenBoardWeight_col]; split_ifs <;> [exact hw _; exact zero_le_one]
  | diag k hk => rw [evenBoardWeight_diag]; split_ifs <;> [exact hw _; exact le_rfl]
  | antidiag k hk => rw [evenBoardWeight_antidiag]; split_ifs <;> [exact hw _; exact le_rfl]

/-- `[0, 1]`-boundedness of `w` is preserved by `evenBoardWeight n w`. -/
theorem evenBoardWeight_mem_Icc {n : ℕ} {w : QueenLine n → ℝ}
    (hw : ∀ L, w L ∈ Set.Icc (0 : ℝ) 1) (L : QueenLine (n + 1)) :
    evenBoardWeight n w L ∈ Set.Icc (0 : ℝ) 1 := by
  cases L with
  | row i hi =>
      rw [evenBoardWeight_row]; split_ifs <;> [exact hw _; exact ⟨zero_le_one, le_rfl⟩]
  | col j hj =>
      rw [evenBoardWeight_col]; split_ifs <;> [exact hw _; exact ⟨zero_le_one, le_rfl⟩]
  | diag k hk =>
      rw [evenBoardWeight_diag]; split_ifs <;> [exact hw _; exact ⟨le_rfl, zero_le_one⟩]
  | antidiag k hk =>
      rw [evenBoardWeight_antidiag]; split_ifs <;> [exact hw _; exact ⟨le_rfl, zero_le_one⟩]

/-- If a nonnegative weighting `w` covers `unattackedSquares n Q'`, then `evenBoardWeight n w`
covers `unattackedSquares (n + 1) (evenBoardConfig n Q')`. -/
theorem coversSet_evenBoardWeight {n : ℕ} {Q' : Set (squareBoard n)} {w : QueenLine n → ℝ}
    (hw : ∀ L, 0 ≤ w L) (hcov : CoversSet w (unattackedSquares n Q')) :
    CoversSet (evenBoardWeight n w) (unattackedSquares (n + 1) (evenBoardConfig n Q')) := by
  intro u hu
  have hub := mem_squareBoard_iff.mp u.2
  by_cases h1 : u.1.1 ≤ (n : ℤ)
  · by_cases h2 : u.1.2 ≤ (n : ℤ)
    · let v : squareBoard n := ⟨u.1, mem_squareBoard_iff.mpr ⟨hub.1, h1, hub.2.2.1, h2⟩⟩
      have huv : embedUpperLeft n v = u := Subtype.ext rfl
      have hv_unatt : v ∈ unattackedSquares n Q' := by
        rw [mem_unattackedSquares_iff_lines] at hu ⊢
        exact fun q hq ↦ hu (embedUpperLeft n q) ⟨q, hq, rfl⟩
      rw [← huv, coversSquare_iff, evenBoardWeight_rowOf_embedUpperLeft,
        evenBoardWeight_colOf_embedUpperLeft, evenBoardWeight_diagOf_embedUpperLeft,
        evenBoardWeight_antidiagOf_embedUpperLeft]
      exact coversSquare_iff.mp (hcov v hv_unatt)
    · rw [coversSquare_iff]
      have hcol : evenBoardWeight n w (QueenLine.colOf u) = 1 := by
        rw [QueenLine.colOf_def, evenBoardWeight_col, dite_eq_right h2]
      linarith [evenBoardWeight_nonneg hw (QueenLine.rowOf u),
        evenBoardWeight_nonneg hw (QueenLine.diagOf u),
        evenBoardWeight_nonneg hw (QueenLine.antidiagOf u)]
  · rw [coversSquare_iff]
    have hrow : evenBoardWeight n w (QueenLine.rowOf u) = 1 := by
      rw [QueenLine.rowOf_def, evenBoardWeight_row, dite_eq_right h1]
    linarith [evenBoardWeight_nonneg hw (QueenLine.colOf u),
      evenBoardWeight_nonneg hw (QueenLine.diagOf u),
      evenBoardWeight_nonneg hw (QueenLine.antidiagOf u)]

private lemma sum_evenBoardWeight_orthog (n : ℕ)
    (f : (i : ℤ) → i ∈ Set.Icc (1 : ℤ) (n : ℤ) → ℝ)
    (g : (i : ℤ) → i ∈ Set.Icc (1 : ℤ) ((n + 1 : ℕ) : ℤ) → ℝ)
    (hfg : ∀ i hi, g i hi = if h : i ≤ (n : ℤ) then f i ⟨hi.1, h⟩ else 1) :
    (∑ i ∈ Finset.Icc (1 : ℤ) ((n + 1 : ℕ) : ℤ),
      if hi : i ∈ Set.Icc (1 : ℤ) ((n + 1 : ℕ) : ℤ) then g i hi else 0) =
    (∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ),
      if hi : i ∈ Set.Icc (1 : ℤ) (n : ℤ) then f i hi else 0) + 1 := by
  have hins : Finset.Icc (1 : ℤ) ((n + 1 : ℕ) : ℤ) =
      insert ((n : ℤ) + 1) (Finset.Icc (1 : ℤ) (n : ℤ)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Nat.cast_add, Nat.cast_one]; omega
  have hnotmem : (n : ℤ) + 1 ∉ Finset.Icc (1 : ℤ) (n : ℤ) := by simp only [Finset.mem_Icc]; omega
  have hmem : (n : ℤ) + 1 ∈ Set.Icc (1 : ℤ) ((n + 1 : ℕ) : ℤ) := by
    simp only [Set.mem_Icc, Nat.cast_add, Nat.cast_one]; omega
  rw [hins, Finset.sum_insert hnotmem, add_comm, dite_eq_left hmem, hfg, dite_eq_right (by omega)]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
  have hi_succ : i ∈ Set.Icc (1 : ℤ) ((n + 1 : ℕ) : ℤ) := by
    simp only [Set.mem_Icc, Nat.cast_add, Nat.cast_one]; exact ⟨hi1, by omega⟩
  rw [dite_eq_left hi_succ, dite_eq_left ⟨hi1, hi2⟩, hfg, dite_eq_left hi2]

private lemma sum_evenBoardWeight_diag (n : ℕ) (w : QueenLine n → ℝ) :
    (∑ k ∈ Finset.Icc (1 : ℤ) (2 * ((n + 1 : ℕ) : ℤ) - 1),
      if hk : k ∈ Set.Icc (1 : ℤ) (2 * ((n + 1 : ℕ) : ℤ) - 1) then
        evenBoardWeight n w (.diag k hk) else 0) =
    ∑ k ∈ Finset.Icc (1 : ℤ) (2 * (n : ℤ) - 1),
      if hk : k ∈ Set.Icc (1 : ℤ) (2 * (n : ℤ) - 1) then w (.diag k hk) else 0 := by
  refine (Finset.sum_congr rfl fun k hk ↦ by
    rw [dite_eq_left (Set.mem_Icc.mpr (Finset.mem_Icc.mp hk)), evenBoardWeight_diag]).trans ?_
  rw [← Finset.sum_subset (s₁ := Finset.Icc (2 : ℤ) (2 * (n : ℤ)))]
  · refine Finset.sum_bij (fun k _ ↦ k - 1)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
      (fun _ _ _ _ heq ↦ by omega)
      (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hj; omega), by omega⟩)
      (fun _ _ ↦ rfl)
  · intro k hk; simp only [Finset.mem_Icc, Nat.cast_add, Nat.cast_one] at hk ⊢; omega
  · intro k _ hknot
    exact dite_eq_right (by simp only [Finset.mem_Icc, Set.mem_Icc] at hknot ⊢; omega)

private lemma sum_evenBoardWeight_antidiag (n : ℕ) (w : QueenLine n → ℝ) :
    (∑ k ∈ Finset.Icc (1 : ℤ) (2 * ((n + 1 : ℕ) : ℤ) - 1),
      if hk : k ∈ Set.Icc (1 : ℤ) (2 * ((n + 1 : ℕ) : ℤ) - 1) then
        evenBoardWeight n w (.antidiag k hk) else 0) =
    ∑ k ∈ Finset.Icc (1 : ℤ) (2 * (n : ℤ) - 1),
      if hk : k ∈ Set.Icc (1 : ℤ) (2 * (n : ℤ) - 1) then w (.antidiag k hk) else 0 := by
  refine (Finset.sum_congr rfl fun k hk ↦ by
    rw [dite_eq_left (Set.mem_Icc.mpr (Finset.mem_Icc.mp hk)), evenBoardWeight_antidiag]).trans ?_
  refine (Finset.sum_subset ?_ ?_).symm
  · intro k hk; simp only [Finset.mem_Icc, Nat.cast_add, Nat.cast_one] at hk ⊢; omega
  · intro k _ hknot
    exact dite_eq_right fun h ↦ hknot (Finset.mem_Icc.mpr (Set.mem_Icc.mp h))

/-- Extending `w : QueenLine n → ℝ` to `QueenLine (n + 1)` via `evenBoardWeight` increases the
total line weight by `2`. -/
@[simp]
theorem lineWeightSum_evenBoardWeight (n : ℕ) (w : QueenLine n → ℝ) :
    lineWeightSum (evenBoardWeight n w) = lineWeightSum w + 2 := by
  rw [lineWeightSum_eq_finset_Icc, lineWeightSum_eq_finset_Icc,
    sum_evenBoardWeight_orthog n (fun i hi ↦ w (.row i hi))
      (fun i hi ↦ evenBoardWeight n w (.row i hi)) (fun _ _ ↦ rfl),
    sum_evenBoardWeight_orthog n (fun j hj ↦ w (.col j hj))
      (fun j hj ↦ evenBoardWeight n w (.col j hj)) (fun _ _ ↦ rfl),
    sum_evenBoardWeight_diag, sum_evenBoardWeight_antidiag]
  ring

end EvenBoardEmbedding

/-! ### 3. Non-Completability and Threshold Bounds for Large Odd and Even Boards -/

section LargeBoards

/-- Board-size threshold above which the continuity margin around `t = 0.216` at `α = 3.29` and
the `O(1)` Riemann-sum error terms leave `lineWeightSum < n - m`. -/
noncomputable def upperBoundThreshold : ℕ :=
  max 315000 (Nat.ceil (6 / exists_margin_nielsenWeightFn.choose) + 1)

/-- Definitional unfolding of `upperBoundThreshold`. -/
theorem upperBoundThreshold_def :
    upperBoundThreshold =
      max 315000 (Nat.ceil (6 / exists_margin_nielsenWeightFn.choose) + 1) := (rfl)

private lemma nielsenWeight_sum_bound_of_ge {n : ℕ} (hn : upperBoundThreshold ≤ n) :
    let m := targetQueensCount n
    (∀ L, nielsenWeight n m (329 / 100) L ∈ Set.Icc (0 : ℝ) 1) ∧
      lineWeightSum (nielsenWeight n m (329 / 100)) + 2 < (n : ℝ) - (m : ℝ) := by
  dsimp only
  set m := targetQueensCount n
  set δ := exists_margin_nielsenWeightFn.choose
  obtain ⟨hδ_pos, hδ_margin⟩ := exists_margin_nielsenWeightFn.choose_spec
  change 0 < δ at hδ_pos
  have hn_315 : 315000 ≤ n := (le_max_left _ _).trans hn
  have hn_ceil : Nat.ceil (6 / δ) + 1 ≤ n :=
    (le_max_right 315000 (Nat.ceil (6 / δ) + 1)).trans hn
  have hn_100 : 100 ≤ n := by omega
  have hn_gt1 : 1 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hm_ge2 : 2 ≤ m := two_le_targetQueensCount hn_100
  have hm_le : m ≤ n := targetQueensCount_le hn_100
  have hm_mod : m % 6 = 1 := targetQueensCount_mod_six hn_100
  have hm_lt : (m : ℝ) < (216 / 1000 : ℝ) * (n : ℝ) := targetQueensCount_lt_mul hn_100
  have hm_div_ge : (216 / 1000 : ℝ) - 6 / (n : ℝ) ≤ (m : ℝ) / (n : ℝ) :=
    sub_div_le_targetQueensCount_div hn_100
  have h6_le : 6 / (n : ℝ) ≤ δ := by
    have hceil_le : (6 / δ : ℝ) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le hn_ceil)
    rw [div_le_iff₀ hn_pos]
    have hmul_le : 6 ≤ (n : ℝ) * δ := (div_le_iff₀ hδ_pos).mp hceil_le
    nlinarith
  have ht_mem : (m : ℝ) / (n : ℝ) ∈ Set.Icc (216 / 1000 - δ) (216 / 1000) :=
    ⟨by linarith, (div_le_iff₀ hn_pos).mpr hm_lt.le⟩
  obtain ⟨_, ht_lt, hpeak, hf_le⟩ := hδ_margin ((m : ℝ) / (n : ℝ)) ht_mem
  have hα_pos : (0 : ℝ) < 329 / 100 := by norm_num
  have hα_gt1 : (1 : ℝ) < 329 / 100 := by norm_num
  have hw_Icc : ∀ L, nielsenWeight n m (329 / 100) L ∈ Set.Icc (0 : ℝ) 1 :=
    nielsenWeight_mem_Icc hn_gt1 hm_le hα_pos hpeak
  have hsum := lineWeightSum_nielsenWeight_le hn_gt1 hm_ge2 hm_le hm_mod hα_gt1 ht_lt
  have hn_real : (315000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_315
  have hmul : nielsenWeightFn ((m : ℝ) / (n : ℝ)) (329 / 100) * ((n : ℝ) - 1) ≤
      (7838 / 10000 : ℝ) * ((n : ℝ) - 1) :=
    mul_le_mul_of_nonneg_right hf_le (by linarith)
  exact ⟨hw_Icc, by linarith⟩

/-- For every odd `n ≥ upperBoundThreshold`, `nielsenPartialConfig n (targetQueensCount n)` is
non-completable and certifies `(completionThreshold n : ℝ) < (216 / 1000 : ℝ) * (n : ℝ)`. -/
theorem not_isCompletableNQueens_nielsenPartialConfig_large {n : ℕ}
    (hn : upperBoundThreshold ≤ n) (hn_odd : n % 2 = 1) :
    ¬ IsCompletableNQueens n (nielsenPartialConfig n (targetQueensCount n)) ∧
      (completionThreshold n : ℝ) < (216 / 1000 : ℝ) * (n : ℝ) := by
  have hn_315 : 315000 ≤ n := (le_max_left _ _).trans hn
  have hn_100 : 100 ≤ n := by omega
  set m := targetQueensCount n
  have hm_le : m ≤ n := targetQueensCount_le hn_100
  have hm_mod : m % 6 = 1 := targetQueensCount_mod_six hn_100
  have hQ' : IsPartialNQueens n (nielsenPartialConfig n m) :=
    isPartialNQueens_nielsenPartialConfig hn_odd hm_le hm_mod
  have hcard : (nielsenPartialConfig n m).ncard = m :=
    ncard_nielsenPartialConfig hn_odd hm_le hm_mod
  obtain ⟨hw_Icc, hsum_lt⟩ := nielsenWeight_sum_bound_of_ge hn
  have hcov : CoversSet (nielsenWeight n m (329 / 100))
      (unattackedSquares n (nielsenPartialConfig n m)) :=
    coversSet_nielsenWeight (by omega) hn_odd hm_le hm_mod (by norm_num)
  have hlt : lineWeightSum (nielsenWeight n m (329 / 100)) <
      (n : ℝ) - ((nielsenPartialConfig n m).ncard : ℝ) := by rw [hcard]; linarith
  have hnc : ¬ IsCompletableNQueens n (nielsenPartialConfig n m) :=
    proposition_weighting_method hQ' hw_Icc hcov hlt
  have hqc_nat : completionThreshold n < m :=
    hcard ▸ completionThreshold_lt_of_not_isCompletable (by omega) hQ' hnc
  exact ⟨hnc, (Nat.cast_lt.mpr hqc_nat).trans (targetQueensCount_lt_mul hn_100)⟩

/-- For every odd `n ≥ upperBoundThreshold`, the upper-left embedded configuration
`evenBoardConfig n (nielsenPartialConfig n (targetQueensCount n))` on the even `(n + 1) × (n + 1)`
board is non-completable and certifies
`(completionThreshold (n + 1) : ℝ) < (216 / 1000 : ℝ) * ((n + 1 : ℕ) : ℝ)`. -/
theorem not_isCompletableNQueens_evenBoardConfig_large {n : ℕ}
    (hn : upperBoundThreshold ≤ n) (hn_odd : n % 2 = 1) :
    ¬ IsCompletableNQueens (n + 1)
        (evenBoardConfig n (nielsenPartialConfig n (targetQueensCount n))) ∧
      (completionThreshold (n + 1) : ℝ) < (216 / 1000 : ℝ) * ((n + 1 : ℕ) : ℝ) := by
  have hn_315 : 315000 ≤ n := (le_max_left _ _).trans hn
  have hn_100 : 100 ≤ n := by omega
  set m := targetQueensCount n
  have hm_le : m ≤ n := targetQueensCount_le hn_100
  have hm_mod : m % 6 = 1 := targetQueensCount_mod_six hn_100
  have hQ'' : IsPartialNQueens (n + 1) (evenBoardConfig n (nielsenPartialConfig n m)) :=
    isPartialNQueens_evenBoardConfig (isPartialNQueens_nielsenPartialConfig hn_odd hm_le hm_mod)
  have hcard : (evenBoardConfig n (nielsenPartialConfig n m)).ncard = m := by
    rw [ncard_evenBoardConfig, ncard_nielsenPartialConfig hn_odd hm_le hm_mod]
  obtain ⟨hw_Icc, hsum_lt⟩ := nielsenWeight_sum_bound_of_ge hn
  have hw''_Icc : ∀ L, evenBoardWeight n (nielsenWeight n m (329 / 100)) L ∈ Set.Icc (0 : ℝ) 1 :=
    evenBoardWeight_mem_Icc hw_Icc
  have hcov'' : CoversSet (evenBoardWeight n (nielsenWeight n m (329 / 100)))
      (unattackedSquares (n + 1) (evenBoardConfig n (nielsenPartialConfig n m))) :=
    coversSet_evenBoardWeight (fun L ↦ (hw_Icc L).1)
      (coversSet_nielsenWeight (by omega) hn_odd hm_le hm_mod (by norm_num))
  have hlt : lineWeightSum (evenBoardWeight n (nielsenWeight n m (329 / 100))) <
      ((n + 1 : ℕ) : ℝ) - ((evenBoardConfig n (nielsenPartialConfig n m)).ncard : ℝ) := by
    rw [lineWeightSum_evenBoardWeight, hcard, Nat.cast_add, Nat.cast_one]; linarith
  have hnc : ¬ IsCompletableNQueens (n + 1) (evenBoardConfig n (nielsenPartialConfig n m)) :=
    proposition_weighting_method hQ'' hw''_Icc hcov'' hlt
  have hqc_nat : completionThreshold (n + 1) < m :=
    hcard ▸ completionThreshold_lt_of_not_isCompletable (by omega) hQ'' hnc
  have hm_lt : (m : ℝ) < (216 / 1000 : ℝ) * ((n + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]; linarith [targetQueensCount_lt_mul hn_100]
  exact ⟨hnc, (Nat.cast_lt.mpr hqc_nat).trans hm_lt⟩

/-- For every even `N ≥ upperBoundThreshold + 1`,
`(completionThreshold N : ℝ) < (216 / 1000 : ℝ) * (N : ℝ)`. -/
theorem completionThreshold_even_lt_large {N : ℕ}
    (hN : upperBoundThreshold + 1 ≤ N) (hN_even : N % 2 = 0) :
    (completionThreshold N : ℝ) < (216 / 1000 : ℝ) * (N : ℝ) := by
  have hN_eq : N = (N - 1) + 1 := by omega
  rw [hN_eq]
  exact (not_isCompletableNQueens_evenBoardConfig_large (by omega) (by omega)).2

end LargeBoards

/-! ### 4. Main Asymptotic Upper Bound on the $n$-Queens Completion Threshold -/

/-- **Improved asymptotic upper bound on the $n$-queens completion threshold**: for all
sufficiently large $n$, $qc(n) < 0.216 n$. -/
theorem improved_upperbound_qc :
    ∀ᶠ n : ℕ in Filter.atTop, (completionThreshold n : ℝ) < 0.216 * (n : ℝ) := by
  rw [Filter.eventually_atTop]
  refine ⟨upperBoundThreshold + 1, fun n hn ↦ ?_⟩
  rw [show (0.216 : ℝ) = 216 / 1000 by norm_num]
  by_cases heven : n % 2 = 0
  · exact completionThreshold_even_lt_large hn heven
  · exact (not_isCompletableNQueens_nielsenPartialConfig_large (by omega) (by omega)).2

end Papers.arxiv_2606_24400
