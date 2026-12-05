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

public import Papers.arxiv_2606_24400.PartialConfig

/-!
# Explicit Line-Weighting Function and Covering Property

Formalization of the explicit line-weighting function `w : QueenLine n → ℝ` and its covering
proof in Hugo Møller Nielsen, *Improved asymptotic upper bound on the $n$-queens completion
threshold* (`arXiv:2606.24400v1`, `qc_ub.tex`), under standard
Lean axioms. Continuous piecewise-linear profiles (`diagWeightFn` assigning `0` for all
`1 / α ≤ d`, including `d = 1`, and `antidiagHatFn α u = max 0 (1 - α * |u - 1|)`) resolve
endpoint inequalities uniformly across `[0, 1]`.

## Main declarations

- **Piecewise coordinate weight helpers**: `rowWeightFn`, `diagWeightFn`, `antidiagHatFn`,
  `antidiagHatFn_eq_piecewise`, `rowWeightFn_nonneg`, `rowWeightFn_le`, `rowWeightFn_mem_Icc`,
  `rowWeightFn_one_sub`, `rowWeightFn_half_sub`, `diagWeightFn_mem_Icc`, `diagWeightFn_neg`,
  `antidiagHatFn_mem_Icc`, `antidiagHatFn_two_sub`.
- **Explicit chessboard line weighting**: `nielsenWeight`, `nielsenWeight_row`,
  `nielsenWeight_col`, `nielsenWeight_diag`, `nielsenWeight_antidiag`, `nielsenWeight_nonneg`,
  `nielsenWeight_mem_Icc`, `not_nielsenWeight_le_one_witness`.
- **Covering property on unattacked squares**: `covering_case_i`, `covering_case_ii`,
  `covering_case_iii`, `covering_case_iv`, `covering_inner_quadrant`, `coversSet_nielsenWeight`.

## Source correspondence

- `\label{eq:wRi}`, `\label{eq:wDp}`:
  `rowWeightFn`, `diagWeightFn`, `antidiagHatFn`, `antidiagHatFn_eq_piecewise`, `nielsenWeight`,
  `nielsenWeight_mem_Icc`, `not_nielsenWeight_le_one_witness`.
- `\label{sec:covering_property}`: `covering_case_i`, `covering_case_ii`, `covering_case_iii`
  (including the `1 < x + y` regime), `covering_case_iv`, `covering_inner_quadrant`,
  `coversSet_nielsenWeight`.

## Formalization Notes

- Codomain bound $w(L) \le 1$ requires $\alpha (1 - m / n) / 4 \le 1$ (`nielsenWeight_mem_Icc`,
  refuted without it by `not_nielsenWeight_le_one_witness`); see
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2606_24400

open Combinatorics.Chessboard

/-! ### 1. Piecewise Weight Functions -/

section PiecewiseWeights

/-- Piecewise linear row/column weighting profile on `[0, 1]` parameterized by `t` and `α`. -/
noncomputable def rowWeightFn (t α x : ℝ) : ℝ :=
  if x < (1 - t) / 4 then -α * x + α * (1 - t) / 4
  else if x < (1 - t) / 2 then α * x - α * (1 - t) / 4
  else if x < 1 - (1 - t) / 2 then 0
  else if x < 1 - (1 - t) / 4 then -α * x + α - α * (1 - t) / 4
  else α * x + α * (1 - t) / 4 - α

/-- Definitional unfolding of `rowWeightFn`. -/
theorem rowWeightFn_def :
    rowWeightFn = fun t α x : ℝ ↦
      if x < (1 - t) / 4 then -α * x + α * (1 - t) / 4
      else if x < (1 - t) / 2 then α * x - α * (1 - t) / 4
      else if x < 1 - (1 - t) / 2 then 0
      else if x < 1 - (1 - t) / 4 then -α * x + α - α * (1 - t) / 4
      else α * x + α * (1 - t) / 4 - α := (rfl)

/-- Pointwise evaluation of `rowWeightFn`. -/
@[simp, grind =]
theorem rowWeightFn_apply (t α x : ℝ) :
    rowWeightFn t α x =
      if x < (1 - t) / 4 then -α * x + α * (1 - t) / 4
      else if x < (1 - t) / 2 then α * x - α * (1 - t) / 4
      else if x < 1 - (1 - t) / 2 then 0
      else if x < 1 - (1 - t) / 4 then -α * x + α - α * (1 - t) / 4
      else α * x + α * (1 - t) / 4 - α := (rfl)

/-- Piecewise linear main-diagonal weighting profile in normalized offset `d = (i - j) / (n - 1)`,
returning `0` cleanly at `d = 1`. -/
noncomputable def diagWeightFn (t α d : ℝ) : ℝ :=
  if 1 / α ≤ d then 0
  else if t / 2 ≤ d then 1 - α * d
  else if -(t / 2) ≤ d then 0
  else if -(1 / α) ≤ d then 1 + α * d
  else 0

/-- Definitional unfolding of `diagWeightFn`. -/
theorem diagWeightFn_def :
    diagWeightFn = fun t α d : ℝ ↦
      if 1 / α ≤ d then 0
      else if t / 2 ≤ d then 1 - α * d
      else if -(t / 2) ≤ d then 0
      else if -(1 / α) ≤ d then 1 + α * d
      else 0 := (rfl)

/-- Pointwise evaluation of `diagWeightFn`. -/
@[simp, grind =]
theorem diagWeightFn_apply (t α d : ℝ) :
    diagWeightFn t α d =
      if 1 / α ≤ d then 0
      else if t / 2 ≤ d then 1 - α * d
      else if -(t / 2) ≤ d then 0
      else if -(1 / α) ≤ d then 1 + α * d
      else 0 := (rfl)

/-- Hat function `max 0 (1 - α * |u - 1|)` governing unattacked antidiagonal weights. -/
noncomputable def antidiagHatFn (α u : ℝ) : ℝ := max 0 (1 - α * |u - 1|)

/-- Definitional unfolding of `antidiagHatFn`. -/
theorem antidiagHatFn_def :
    antidiagHatFn = fun α u : ℝ ↦ max 0 (1 - α * |u - 1|) := (rfl)

/-- Pointwise evaluation of `antidiagHatFn`. -/
@[simp, grind =]
theorem antidiagHatFn_apply (α u : ℝ) :
    antidiagHatFn α u = max 0 (1 - α * |u - 1|) := (rfl)

/-- For `0 < α`, `antidiagHatFn α u` agrees with the piecewise antidiagonal formula. -/
theorem antidiagHatFn_eq_piecewise {α u : ℝ} (hα : 0 < α) :
    antidiagHatFn α u =
      if u < 1 - 1 / α then 0
      else if u ≤ 1 then 1 + α * u - α
      else if u < 1 + 1 / α then 1 - α * u + α
      else 0 := by
  rw [antidiagHatFn_apply]
  have h1 : α * (1 / α) = 1 := mul_div_cancel₀ 1 hα.ne'
  split_ifs with hlt1 hle1 hlt2
  · rw [abs_of_neg (by linarith [div_pos one_pos hα])]
    exact max_eq_left (by nlinarith)
  · have hge : 1 - 1 / α ≤ u := not_lt.mp hlt1
    have hmul : 0 ≤ α * u - α + 1 := by
      have : 0 ≤ α * (u - (1 - 1 / α)) := mul_nonneg hα.le (sub_nonneg.mpr hge)
      linarith [show α * (u - (1 - 1 / α)) = α * u - α + α * (1 / α) by ring]
    rw [abs_of_nonpos (by linarith),
      max_eq_right (by linarith [show 1 - α * -(u - 1) = α * u - α + 1 by ring])]
    ring
  · have hgt : 1 < u := not_le.mp hle1
    have hmul : 0 < 1 - α * u + α := by
      have : 0 < α * (1 + 1 / α - u) := mul_pos hα (sub_pos.mpr hlt2)
      linarith [show α * (1 + 1 / α - u) = α + α * (1 / α) - α * u by ring]
    rw [abs_of_pos (by linarith),
      max_eq_right (by linarith [show 1 - α * (u - 1) = 1 - α * u + α by ring])]
    ring
  · rw [abs_of_pos (by linarith [div_pos one_pos hα])]
    exact max_eq_left (by nlinarith)

/-- Nonnegativity of `rowWeightFn` for `0 ≤ α`. -/
theorem rowWeightFn_nonneg {t α x : ℝ} (hα : 0 ≤ α) : 0 ≤ rowWeightFn t α x := by
  rw [rowWeightFn_apply]
  split_ifs with h1 h2 h3 h4
  · nlinarith
  · nlinarith
  · exact le_rfl
  · nlinarith
  · nlinarith

/-- Upper bound `rowWeightFn t α x ≤ α * (1 - t) / 4` on `[0, 1]` for `0 ≤ α` and `t ≤ 1`. -/
theorem rowWeightFn_le {t α x : ℝ} (hα : 0 ≤ α) (ht : t ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    rowWeightFn t α x ≤ α * (1 - t) / 4 := by
  rw [rowWeightFn_apply]
  split_ifs with h1 h2 h3 h4
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

/-- Membership of `rowWeightFn t α x` in `[0, 1]` under `α * (1 - t) / 4 ≤ 1`. -/
theorem rowWeightFn_mem_Icc {t α x : ℝ} (hα : 0 ≤ α) (ht : t ≤ 1)
    (hbound : α * (1 - t) / 4 ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    rowWeightFn t α x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨rowWeightFn_nonneg hα, (rowWeightFn_le hα ht hx0 hx1).trans hbound⟩

/-- Reflection symmetry `rowWeightFn t α (1 - x) = rowWeightFn t α x` outside the middle band
`[(1 - t) / 2, 1 - (1 - t) / 2]`. -/
theorem rowWeightFn_one_sub {t α x : ℝ} (ht0 : 0 < t)
    (hx : x < (1 - t) / 2 ∨ 1 - (1 - t) / 2 < x) :
    rowWeightFn t α (1 - x) = rowWeightFn t α x := by
  rw [rowWeightFn_apply, rowWeightFn_apply]
  rcases hx with hlt | hgt
  · by_cases h1 : x < (1 - t) / 4
    · have h1' : ¬ 1 - x < (1 - t) / 4 := by linarith
      have h2' : ¬ 1 - x < (1 - t) / 2 := by linarith
      have h3' : ¬ 1 - x < 1 - (1 - t) / 2 := by linarith
      have h4' : ¬ 1 - x < 1 - (1 - t) / 4 := by linarith
      rw [ite_eq_left h1, ite_eq_right h1', ite_eq_right h2', ite_eq_right h3',
        ite_eq_right h4']
      ring
    · have h1' : ¬ 1 - x < (1 - t) / 4 := by linarith
      have h2' : ¬ 1 - x < (1 - t) / 2 := by linarith
      have h3' : ¬ 1 - x < 1 - (1 - t) / 2 := by linarith
      by_cases h4' : 1 - x < 1 - (1 - t) / 4
      · rw [ite_eq_right h1, ite_eq_left hlt, ite_eq_right h1', ite_eq_right h2',
          ite_eq_right h3', ite_eq_left h4']
        ring
      · have hxeq : x = (1 - t) / 4 := by linarith
        rw [ite_eq_right h1, ite_eq_left hlt, ite_eq_right h1', ite_eq_right h2',
          ite_eq_right h3', ite_eq_right h4', hxeq]
        ring
  · have h1' : ¬ x < (1 - t) / 4 := by linarith
    have h2' : ¬ x < (1 - t) / 2 := by linarith
    have h3' : ¬ x < 1 - (1 - t) / 2 := by linarith
    by_cases h4 : x < 1 - (1 - t) / 4
    · have hlt1 : ¬ 1 - x < (1 - t) / 4 := by linarith
      have hlt2 : 1 - x < (1 - t) / 2 := by linarith
      rw [ite_eq_right h1', ite_eq_right h2', ite_eq_right h3', ite_eq_left h4,
        ite_eq_right hlt1, ite_eq_left hlt2]
      ring
    · by_cases hlt1 : 1 - x < (1 - t) / 4
      · rw [ite_eq_right h1', ite_eq_right h2', ite_eq_right h3', ite_eq_right h4,
          ite_eq_left hlt1]
        ring
      · have hxeq : x = 1 - (1 - t) / 4 := by linarith
        have hlt2 : 1 - x < (1 - t) / 2 := by linarith
        rw [ite_eq_right h1', ite_eq_right h2', ite_eq_right h3', ite_eq_right h4,
          ite_eq_right hlt1, ite_eq_left hlt2, hxeq]
        ring

/-- Half-band reflection symmetry `rowWeightFn t α ((1 - t) / 2 - x) = rowWeightFn t α x` on
`(0, (1 - t) / 2)` (at `x = 0`, `(1 - t) / 2` lands on the jump discontinuity to `0`). -/
theorem rowWeightFn_half_sub {t α x : ℝ} (hx0 : 0 < x)
    (hx1 : x < (1 - t) / 2) :
    rowWeightFn t α ((1 - t) / 2 - x) = rowWeightFn t α x := by
  rw [rowWeightFn_apply, rowWeightFn_apply]
  by_cases h1 : x < (1 - t) / 4
  · have h1' : ¬ (1 - t) / 2 - x < (1 - t) / 4 := by linarith
    have h2' : (1 - t) / 2 - x < (1 - t) / 2 := by linarith
    rw [ite_eq_left h1, ite_eq_right h1', ite_eq_left h2']
    ring
  · by_cases heq : x = (1 - t) / 4
    · subst heq
      have heq' : (1 - t) / 2 - (1 - t) / 4 = (1 - t) / 4 := by ring
      rw [heq']
    · have h1' : (1 - t) / 2 - x < (1 - t) / 4 := by
        have : (1 - t) / 4 < x := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm heq)
        linarith
      rw [ite_eq_right h1, ite_eq_left hx1, ite_eq_left h1']
      ring

/-- Membership of `diagWeightFn t α d` in `[0, 1]` for `0 ≤ t` and `0 < α`. -/
theorem diagWeightFn_mem_Icc {t α d : ℝ} (ht : 0 ≤ t) (hα : 0 < α) :
    diagWeightFn t α d ∈ Set.Icc (0 : ℝ) 1 := by
  rw [diagWeightFn_apply]
  have h1 : α * (1 / α) = 1 := mul_div_cancel₀ 1 hα.ne'
  split_ifs with h1c h2c h3c h4c
  · exact ⟨le_rfl, zero_le_one⟩
  · refine ⟨?_, ?_⟩ <;> nlinarith
  · exact ⟨le_rfl, zero_le_one⟩
  · refine ⟨?_, ?_⟩ <;> nlinarith
  · exact ⟨le_rfl, zero_le_one⟩

/-- Even symmetry `diagWeightFn t α (-d) = diagWeightFn t α d` away from the jump at
`|d| = t / 2`. -/
theorem diagWeightFn_neg {t α d : ℝ} (ht : 0 ≤ t) (hα : 0 < α) (hd : t / 2 < |d|) :
    diagWeightFn t α (-d) = diagWeightFn t α d := by
  have haux : ∀ u : ℝ, t / 2 < u → diagWeightFn t α (-u) = diagWeightFn t α u := by
    intro u hu
    rw [diagWeightFn_apply, diagWeightFn_apply]
    have hinv : 0 < 1 / α := div_pos one_pos hα
    have h1 : α * (1 / α) = 1 := mul_div_cancel₀ 1 hα.ne'
    have hneg1 : ¬ 1 / α ≤ -u := by linarith
    have hneg2 : ¬ t / 2 ≤ -u := by linarith
    have hneg3 : ¬ -(t / 2) ≤ -u := by linarith
    rw [ite_eq_right hneg1, ite_eq_right hneg2, ite_eq_right hneg3]
    by_cases htop : 1 / α ≤ u
    · rw [ite_eq_left htop]
      by_cases hneg4 : -(1 / α) ≤ -u
      · have hueq : u = 1 / α := by linarith
        rw [ite_eq_left hneg4, hueq]
        linarith
      · rw [ite_eq_right hneg4]
    · have h2 : t / 2 ≤ u := hu.le
      have hneg4 : -(1 / α) ≤ -u := by linarith
      rw [ite_eq_right htop, ite_eq_left h2, ite_eq_left hneg4]
      ring
  rcases lt_or_ge 0 d with hd_pos | hd_nonpos
  · rw [abs_of_pos hd_pos] at hd
    exact haux d hd
  · have hnegd : t / 2 < -d := by rw [abs_of_nonpos hd_nonpos] at hd; exact hd
    simpa [neg_neg] using (haux (-d) hnegd).symm

/-- Membership of `antidiagHatFn α u` in `[0, 1]` for `0 ≤ α`. -/
theorem antidiagHatFn_mem_Icc {α u : ℝ} (hα : 0 ≤ α) :
    antidiagHatFn α u ∈ Set.Icc (0 : ℝ) 1 := by
  rw [antidiagHatFn_apply]
  exact ⟨le_max_left _ _, max_le zero_le_one (by nlinarith [abs_nonneg (u - 1)])⟩

/-- Symmetry `antidiagHatFn α (2 - u) = antidiagHatFn α u`. -/
theorem antidiagHatFn_two_sub (α u : ℝ) : antidiagHatFn α (2 - u) = antidiagHatFn α u := by
  rw [antidiagHatFn_apply, antidiagHatFn_apply, show (2 - u) - 1 = -(u - 1) by ring, abs_neg]

end PiecewiseWeights

/-! ### 2. Nielsen Line Weighting on `QueenLine n` -/

section NielsenWeight

/-- Decidability of membership in `nielsenAntidiagSet n m` via `nielsenAntidiagFinset n m`. -/
scoped instance instDecidableMemNielsenAntidiagSet (n m : ℕ) (k : ℤ) :
    Decidable (k ∈ nielsenAntidiagSet n m) :=
  decidable_of_iff (k ∈ nielsenAntidiagFinset n m) mem_nielsenAntidiagFinset_iff

/-- Explicit fractional line weighting `w : QueenLine n → ℝ` for `nielsenPartialConfig n m` with
slope parameter `α`. -/
noncomputable def nielsenWeight (n m : ℕ) (α : ℝ) : QueenLine n → ℝ
  | .row i _ => rowWeightFn ((m : ℝ) / (n : ℝ)) α (((i : ℝ) - 1) / ((n : ℝ) - 1))
  | .col j _ => rowWeightFn ((m : ℝ) / (n : ℝ)) α (((j : ℝ) - 1) / ((n : ℝ) - 1))
  | .diag k _ => diagWeightFn ((m : ℝ) / (n : ℝ)) α (((n : ℝ) - (k : ℝ)) / ((n : ℝ) - 1))
  | .antidiag k _ =>
      if k ∈ nielsenAntidiagSet n m then 0
      else antidiagHatFn α (((k : ℝ) - 1) / ((n : ℝ) - 1))

/-- Definitional unfolding of `nielsenWeight`. -/
theorem nielsenWeight_def (n m : ℕ) (α : ℝ) :
    nielsenWeight n m α = fun L ↦
      match L with
      | .row i _ => rowWeightFn ((m : ℝ) / (n : ℝ)) α (((i : ℝ) - 1) / ((n : ℝ) - 1))
      | .col j _ => rowWeightFn ((m : ℝ) / (n : ℝ)) α (((j : ℝ) - 1) / ((n : ℝ) - 1))
      | .diag k _ => diagWeightFn ((m : ℝ) / (n : ℝ)) α (((n : ℝ) - (k : ℝ)) / ((n : ℝ) - 1))
      | .antidiag k _ =>
          if k ∈ nielsenAntidiagSet n m then 0
          else antidiagHatFn α (((k : ℝ) - 1) / ((n : ℝ) - 1)) := (rfl)

/-- Evaluation of `nielsenWeight` on a row line. -/
@[simp]
theorem nielsenWeight_row {n m : ℕ} {α : ℝ} (i : ℤ) (hi : i ∈ Set.Icc (1 : ℤ) n) :
    nielsenWeight n m α (.row i hi) =
      rowWeightFn ((m : ℝ) / (n : ℝ)) α (((i : ℝ) - 1) / ((n : ℝ) - 1)) := (rfl)

/-- Evaluation of `nielsenWeight` on a column line. -/
@[simp]
theorem nielsenWeight_col {n m : ℕ} {α : ℝ} (j : ℤ) (hj : j ∈ Set.Icc (1 : ℤ) n) :
    nielsenWeight n m α (.col j hj) =
      rowWeightFn ((m : ℝ) / (n : ℝ)) α (((j : ℝ) - 1) / ((n : ℝ) - 1)) := (rfl)

/-- Evaluation of `nielsenWeight` on a main diagonal line. -/
@[simp]
theorem nielsenWeight_diag {n m : ℕ} {α : ℝ} (k : ℤ)
    (hk : k ∈ Set.Icc (1 : ℤ) (2 * (n : ℤ) - 1)) :
    nielsenWeight n m α (.diag k hk) =
      diagWeightFn ((m : ℝ) / (n : ℝ)) α (((n : ℝ) - (k : ℝ)) / ((n : ℝ) - 1)) := (rfl)

/-- Evaluation of `nielsenWeight` on an antidiagonal line. -/
@[simp]
theorem nielsenWeight_antidiag {n m : ℕ} {α : ℝ} (k : ℤ)
    (hk : k ∈ Set.Icc (1 : ℤ) (2 * (n : ℤ) - 1)) :
    nielsenWeight n m α (.antidiag k hk) =
      if k ∈ nielsenAntidiagSet n m then 0
      else antidiagHatFn α (((k : ℝ) - 1) / ((n : ℝ) - 1)) := (rfl)

/-- Evaluation of `nielsenWeight` on `QueenLine.rowOf v`. -/
@[simp]
theorem nielsenWeight_rowOf {n m : ℕ} {α : ℝ} (v : squareBoard n) :
    nielsenWeight n m α (QueenLine.rowOf v) =
      rowWeightFn ((m : ℝ) / (n : ℝ)) α (((v.1.1 : ℝ) - 1) / ((n : ℝ) - 1)) := (rfl)

/-- Evaluation of `nielsenWeight` on `QueenLine.colOf v`. -/
@[simp]
theorem nielsenWeight_colOf {n m : ℕ} {α : ℝ} (v : squareBoard n) :
    nielsenWeight n m α (QueenLine.colOf v) =
      rowWeightFn ((m : ℝ) / (n : ℝ)) α (((v.1.2 : ℝ) - 1) / ((n : ℝ) - 1)) := (rfl)

/-- Evaluation of `nielsenWeight` on `QueenLine.diagOf v`, expressed in terms of `x - y`. -/
@[simp]
theorem nielsenWeight_diagOf {n m : ℕ} {α : ℝ} (v : squareBoard n) :
    nielsenWeight n m α (QueenLine.diagOf v) =
      diagWeightFn ((m : ℝ) / (n : ℝ)) α
        (((v.1.1 : ℝ) - 1) / ((n : ℝ) - 1) - ((v.1.2 : ℝ) - 1) / ((n : ℝ) - 1)) := by
  rw [QueenLine.diagOf_def, nielsenWeight_diag]
  congr 1
  push_cast
  ring

/-- Evaluation of `nielsenWeight` on `QueenLine.antidiagOf v`, expressed in terms of `x + y`. -/
@[simp]
theorem nielsenWeight_antidiagOf {n m : ℕ} {α : ℝ} (v : squareBoard n) :
    nielsenWeight n m α (QueenLine.antidiagOf v) =
      if v.1.1 + v.1.2 - 1 ∈ nielsenAntidiagSet n m then 0
      else antidiagHatFn α
        (((v.1.1 : ℝ) - 1) / ((n : ℝ) - 1) + ((v.1.2 : ℝ) - 1) / ((n : ℝ) - 1)) := by
  rw [QueenLine.antidiagOf_def, nielsenWeight_antidiag]
  split_ifs with hmem
  · rfl
  · congr 1
    push_cast
    ring

private lemma coord_norm_Icc {n : ℕ} (hn : 1 < n) {c : ℤ} (hc : c ∈ Set.Icc (1 : ℤ) n) :
    0 ≤ ((c : ℝ) - 1) / ((n : ℝ) - 1) ∧ ((c : ℝ) - 1) / ((n : ℝ) - 1) ≤ 1 := by
  have hnm1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast hn
    linarith
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc.1
  have hc2 : (c : ℝ) ≤ n := by exact_mod_cast hc.2
  exact ⟨div_nonneg (by linarith) hnm1.le, (div_le_one hnm1).mpr (by linarith)⟩

/-- Nonnegativity of `nielsenWeight n m α` on all tagged lines for `1 < n`, `m ≤ n`, `0 < α`. -/
theorem nielsenWeight_nonneg {n m : ℕ} {α : ℝ} (hn : 1 < n) (hm_le : m ≤ n) (hα : 0 < α)
    (L : QueenLine n) : 0 ≤ nielsenWeight n m α L := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have ht0 : 0 ≤ (m : ℝ) / n := by positivity
  have ht1 : (m : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hm_le)
  cases L with
  | row i _ => exact rowWeightFn_nonneg hα.le
  | col j _ => exact rowWeightFn_nonneg hα.le
  | diag k hk => exact (diagWeightFn_mem_Icc ht0 hα).1
  | antidiag k hk =>
      rw [nielsenWeight_antidiag]
      split_ifs
      · exact le_rfl
      · exact (antidiagHatFn_mem_Icc hα.le).1

/-- `[0, 1]`-boundedness of `nielsenWeight n m α` when `α * (1 - m / n) / 4 ≤ 1`. -/
theorem nielsenWeight_mem_Icc {n m : ℕ} {α : ℝ} (hn : 1 < n) (hm_le : m ≤ n) (hα : 0 < α)
    (hbound : α * (1 - (m : ℝ) / n) / 4 ≤ 1) (L : QueenLine n) :
    nielsenWeight n m α L ∈ Set.Icc (0 : ℝ) 1 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have ht0 : 0 ≤ (m : ℝ) / n := by positivity
  have ht1 : (m : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hm_le)
  cases L with
  | row i hi =>
      obtain ⟨hx0, hx1⟩ := coord_norm_Icc hn hi
      exact rowWeightFn_mem_Icc hα.le ht1 hbound hx0 hx1
  | col j hj =>
      obtain ⟨hy0, hy1⟩ := coord_norm_Icc hn hj
      exact rowWeightFn_mem_Icc hα.le ht1 hbound hy0 hy1
  | diag k hk => exact diagWeightFn_mem_Icc ht0 hα
  | antidiag k hk =>
      rw [nielsenWeight_antidiag]
      split_ifs
      · exact ⟨le_rfl, zero_le_one⟩
      · exact antidiagHatFn_mem_Icc hα.le

/-- Concrete parameter witness (`n = 31`, `m = 1`, `α = 10`, satisfying `n % 2 = 1`, `m ≤ n`,
`m % 6 = 1`, and `1 / α > m / n`) where `nielsenWeight` evaluates to `75 / 31 > 1` on row `1`. -/
theorem not_nielsenWeight_le_one_witness :
    nielsenWeight 31 1 10 (.row 1 (Set.mem_Icc.mpr ⟨le_rfl, by decide⟩)) = 75 / 31 ∧
      1 < nielsenWeight 31 1 10 (.row 1 (Set.mem_Icc.mpr ⟨le_rfl, by decide⟩)) := by
  rw [nielsenWeight_row, rowWeightFn_apply]
  norm_num

end NielsenWeight

/-! ### 3. Covering Property -/

section CoveringProperty

private lemma diagWeightFn_ge_one_sub {t α d : ℝ} (hα : 0 < α) (hd : t / 2 ≤ d) :
    1 - α * d ≤ diagWeightFn t α d := by
  rw [diagWeightFn_apply]
  have h1 : α * (1 / α) = 1 := mul_div_cancel₀ 1 hα.ne'
  split_ifs with htop
  · nlinarith
  · exact le_rfl

/-- Real-coordinate covering property in Case (i):
`y ≤ (1 - t) / 4 ≤ x < (1 - t) / 2` and `t / 2 ≤ x - y`. -/
theorem covering_case_i {t α x y : ℝ} (hα : 0 < α) (hy1 : y ≤ (1 - t) / 4)
    (hx1 : (1 - t) / 4 ≤ x) (hx2 : x < (1 - t) / 2) (hdiag : t / 2 ≤ x - y) :
    1 ≤ rowWeightFn t α x + rowWeightFn t α y + diagWeightFn t α (x - y) := by
  have hx_val : rowWeightFn t α x = α * x - α * (1 - t) / 4 := by
    rw [rowWeightFn_apply, ite_eq_right (not_lt.mpr hx1), ite_eq_left hx2]
  have hy_val : rowWeightFn t α y = -α * y + α * (1 - t) / 4 := by
    rw [rowWeightFn_apply]
    by_cases hlt : y < (1 - t) / 4
    · rw [ite_eq_left hlt]
    · have hyeq : y = (1 - t) / 4 := le_antisymm hy1 (not_lt.mp hlt)
      rw [ite_eq_right hlt, ite_eq_left (hyeq ▸ hx1.trans_lt hx2), hyeq]
      ring
  rw [hx_val, hy_val]
  by_cases hcap : x - y ≤ 1 / α
  · linarith [diagWeightFn_ge_one_sub hα hdiag]
  · have hgt : 1 / α < x - y := lt_of_not_ge hcap
    have hd0 : diagWeightFn t α (x - y) = 0 := by
      rw [diagWeightFn_apply, ite_eq_left hgt.le]
    have h1 : α * (1 / α) = 1 := mul_div_cancel₀ 1 hα.ne'
    rw [hd0]
    nlinarith

/-- Real-coordinate covering property in Case (ii):
`0 ≤ y ≤ x ≤ (1 - t) / 4` and `t / 2 ≤ x - y`. -/
theorem covering_case_ii {t α x y : ℝ} (hα : 0 < α) (hy0 : 0 ≤ y) (hyx : y ≤ x)
    (hx : x ≤ (1 - t) / 4) (hdiag : t / 2 ≤ x - y) :
    1 ≤ rowWeightFn t α x + rowWeightFn t α y + diagWeightFn t α (x - y) := by
  have ht_lt : t < 1 := by
    by_contra hge
    push Not at hge
    have : x = 0 ∧ y = 0 ∧ t = 1 := ⟨by linarith, by linarith, by linarith⟩
    linarith
  have hquarter : (1 - t) / 4 < (1 - t) / 2 := by linarith
  have hval : ∀ z : ℝ, z ≤ (1 - t) / 4 → rowWeightFn t α z = -α * z + α * (1 - t) / 4 := by
    intro z hz
    rw [rowWeightFn_apply]
    by_cases hlt : z < (1 - t) / 4
    · rw [ite_eq_left hlt]
    · have hzeq : z = (1 - t) / 4 := le_antisymm hz (not_lt.mp hlt)
      rw [ite_eq_right hlt, ite_eq_left (hzeq ▸ hquarter), hzeq]
      ring
  rw [hval x hx, hval y (hyx.trans hx)]
  by_cases hcap : x - y ≤ 1 / α
  · have hge := diagWeightFn_ge_one_sub hα hdiag
    nlinarith
  · have hgt : 1 / α < x - y := lt_of_not_ge hcap
    have hd0 : diagWeightFn t α (x - y) = 0 := by
      rw [diagWeightFn_apply, ite_eq_left hgt.le]
    have h1 : α * (1 / α) = 1 := mul_div_cancel₀ 1 hα.ne'
    rw [hd0]
    nlinarith

/-- Real-coordinate covering property in Case (iii) (covering all of `x + y`, including
`1 < x + y`): `1 - (1 - t) / 4 ≤ x` and `y ≤ (1 - t) / 4`. -/
theorem covering_case_iii {t α x y : ℝ} (hα : 0 < α) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hx1 : 1 - (1 - t) / 4 ≤ x) (hy1 : y ≤ (1 - t) / 4) :
    1 ≤ rowWeightFn t α x + rowWeightFn t α y + antidiagHatFn α (x + y) := by
  have hx_val : rowWeightFn t α x = α * x + α * (1 - t) / 4 - α := by
    rw [rowWeightFn_apply, ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_right (by linarith)]
  have hy_val : rowWeightFn t α y = -α * y + α * (1 - t) / 4 := by
    rw [rowWeightFn_apply]
    by_cases hlt : y < (1 - t) / 4
    · rw [ite_eq_left hlt]
    · have hyeq : y = (1 - t) / 4 := le_antisymm hy1 (not_lt.mp hlt)
      by_cases ht_eq : t = 1
      · have hy0' : y = 0 := by linarith
        rw [ht_eq, hy0']
        simp
      · have hquarter : (1 - t) / 4 < (1 - t) / 2 := by linarith [lt_of_le_of_ne ht1 ht_eq]
        rw [ite_eq_right hlt, ite_eq_left (hyeq ▸ hquarter), hyeq]
        ring
  rw [hx_val, hy_val, antidiagHatFn_eq_piecewise hα]
  have h1 : α * (1 / α) = 1 := mul_div_cancel₀ 1 hα.ne'
  split_ifs with hlt1 hle1 hlt2
  · nlinarith
  · have := not_lt.mp hlt1; nlinarith
  · have := not_le.mp hle1; nlinarith
  · nlinarith

/-- Real-coordinate covering property in Case (iv):
`1 - (1 - t) / 4 ≤ x` and `(1 - t) / 4 ≤ y < (1 - t) / 2`. -/
theorem covering_case_iv {t α x y : ℝ} (hα : 0 < α) (ht0 : 0 ≤ t)
    (hx1 : 1 - (1 - t) / 4 ≤ x) (hy1 : (1 - t) / 4 ≤ y)
    (hy2 : y < (1 - t) / 2) :
    1 ≤ rowWeightFn t α x + rowWeightFn t α y + antidiagHatFn α (x + y) := by
  have ht1 : t < 1 := by linarith
  have hx_val : rowWeightFn t α x = α * x + α * (1 - t) / 4 - α := by
    rw [rowWeightFn_apply, ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_right (by linarith)]
  have hy_val : rowWeightFn t α y = α * y - α * (1 - t) / 4 := by
    rw [rowWeightFn_apply, ite_eq_right (not_lt.mpr hy1), ite_eq_left hy2]
  rw [hx_val, hy_val, antidiagHatFn_eq_piecewise hα]
  have hsum : 1 ≤ x + y := by linarith
  have h1 : α * (1 / α) = 1 := mul_div_cancel₀ 1 hα.ne'
  have hinv : 0 < 1 / α := div_pos one_pos hα
  rw [ite_eq_right (by linarith)]
  by_cases heq : x + y = 1
  · rw [ite_eq_left heq.le, heq]
    linarith [show α * x + α * y = α by rw [← mul_add, heq, mul_one]]
  · rw [ite_eq_right (not_le.mpr (lt_of_le_of_ne hsum (Ne.symm heq)))]
    split_ifs with hlt2
    · linarith
    · nlinarith

/-- Real-coordinate covering property on the inner quadrant:
`1 - (1 - t) / 2 < x ≤ 1 - (1 - t) / 4` and `(1 - t) / 4 ≤ y < (1 - t) / 2`. -/
theorem covering_inner_quadrant {t α x y : ℝ} (hα : 0 < α) (ht0 : 0 ≤ t)
    (hx1 : 1 - (1 - t) / 2 < x) (hx2 : x ≤ 1 - (1 - t) / 4) (hy1 : (1 - t) / 4 ≤ y)
    (hy2 : y < (1 - t) / 2) :
    1 ≤ rowWeightFn t α x + rowWeightFn t α y + antidiagHatFn α (x + y) := by
  have ht1 : t < 1 := by linarith
  have hx_val : rowWeightFn t α x = -α * x + α - α * (1 - t) / 4 := by
    rw [rowWeightFn_apply, ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (not_lt.mpr hx1.le)]
    by_cases hlt : x < 1 - (1 - t) / 4
    · rw [ite_eq_left hlt]
    · have hxeq : x = 1 - (1 - t) / 4 := le_antisymm hx2 (not_lt.mp hlt)
      rw [ite_eq_right hlt, hxeq]
      ring
  have hy_val : rowWeightFn t α y = α * y - α * (1 - t) / 4 := by
    rw [rowWeightFn_apply, ite_eq_right (not_lt.mpr hy1), ite_eq_left hy2]
  rw [hx_val, hy_val, antidiagHatFn_eq_piecewise hα]
  have h1 : α * (1 / α) = 1 := mul_div_cancel₀ 1 hα.ne'
  split_ifs with hlt1 hle1 hlt2
  · nlinarith
  · have := not_lt.mp hlt1; nlinarith
  · have := not_le.mp hle1; nlinarith
  · nlinarith

private lemma covering_bottom_left_ordered {t α x y : ℝ} (hα : 0 < α) (ht0 : 0 < t)
    (hx1 : x < (1 - t) / 2) (hy0 : 0 ≤ y) (hyx : y ≤ x) (hdiag : t / 2 < x - y) :
    1 ≤ rowWeightFn t α x + rowWeightFn t α y + diagWeightFn t α (x - y) := by
  by_cases hxq : x ≤ (1 - t) / 4
  · exact covering_case_ii hα hy0 hyx hxq hdiag.le
  · have hxq' : (1 - t) / 4 < x := lt_of_not_ge hxq
    by_cases hyq : y ≤ (1 - t) / 4
    · exact covering_case_i hα hyq hxq'.le hx1 hdiag.le
    · have hyq' : (1 - t) / 4 < y := lt_of_not_ge hyq
      have hy_pos : 0 < y := by linarith
      have hx_pos : 0 < x := hy_pos.trans_le hyx
      have hy1 : y < (1 - t) / 2 := hyx.trans_lt hx1
      have hsub := covering_case_ii hα (t := t) (x := (1 - t) / 2 - y) (y := (1 - t) / 2 - x)
        (by linarith) (by linarith) (by linarith) (by linarith)
      rw [rowWeightFn_half_sub hy_pos hy1, rowWeightFn_half_sub hx_pos hx1] at hsub
      simpa [show ((1 - t) / 2 - y) - ((1 - t) / 2 - x) = x - y by ring, add_comm] using hsub

private lemma covering_bottom_left {t α x y : ℝ} (hα : 0 < α) (ht0 : 0 < t)
    (hx0 : 0 ≤ x) (hx1 : x < (1 - t) / 2) (hy0 : 0 ≤ y) (hy1 : y < (1 - t) / 2)
    (hdiag : t / 2 < |x - y|) :
    1 ≤ rowWeightFn t α x + rowWeightFn t α y + diagWeightFn t α (x - y) := by
  rcases le_or_gt y x with hyx | hxy
  · have hpos : t / 2 < x - y := by rwa [abs_of_nonneg (sub_nonneg.mpr hyx)] at hdiag
    exact covering_bottom_left_ordered hα ht0 hx1 hy0 hyx hpos
  · have hpos : t / 2 < y - x := by
      rw [abs_of_neg (sub_neg.mpr hxy), neg_sub] at hdiag
      exact hdiag
    have hcov := covering_bottom_left_ordered hα ht0 hy1 hx0 hxy.le hpos
    have hsym : diagWeightFn t α (y - x) = diagWeightFn t α (x - y) := by
      simpa [neg_sub] using diagWeightFn_neg ht0.le hα hdiag
    linarith

private lemma covering_bottom_right {t α x y : ℝ} (hα : 0 < α) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hx1 : 1 - (1 - t) / 2 < x) (hy1 : y < (1 - t) / 2) :
    1 ≤ rowWeightFn t α x + rowWeightFn t α y + antidiagHatFn α (x + y) := by
  by_cases hxq : 1 - (1 - t) / 4 ≤ x
  · by_cases hyq : y ≤ (1 - t) / 4
    · exact covering_case_iii hα ht0.le ht1 hxq hyq
    · exact covering_case_iv hα ht0.le hxq (lt_of_not_ge hyq).le hy1
  · have hxq' : x < 1 - (1 - t) / 4 := lt_of_not_ge hxq
    by_cases hyq : y ≤ (1 - t) / 4
    · have hcov := covering_case_iv hα ht0.le (x := 1 - y) (y := 1 - x)
        (by linarith) (by linarith) (by linarith)
      rw [rowWeightFn_one_sub ht0 (Or.inl hy1),
        rowWeightFn_one_sub ht0 (Or.inr hx1),
        show (1 - y) + (1 - x) = 2 - (x + y) by ring,
        antidiagHatFn_two_sub] at hcov
      linarith
    · exact covering_inner_quadrant hα ht0.le hx1 hxq'.le (lt_of_not_ge hyq).le hy1

/-- **Covering property**: for odd `n > 1`, `m ≤ n`, `m % 6 = 1`, and `0 < α`,
`nielsenWeight n m α` covers every square in `unattackedSquares n (nielsenPartialConfig n m)`.
-/
theorem coversSet_nielsenWeight {n m : ℕ} {α : ℝ} (hn : 1 < n) (hn_odd : n % 2 = 1)
    (hm_le : m ≤ n) (hm_mod : m % 6 = 1) (hα : 0 < α) :
    CoversSet (nielsenWeight n m α) (unattackedSquares n (nielsenPartialConfig n m)) := by
  intro v hv
  have hm_pos : 1 ≤ m := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have ht0 : 0 < (m : ℝ) / n := div_pos (by exact_mod_cast hm_pos) hn_pos
  have ht1 : (m : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hm_le)
  obtain ⟨hx0, hx1, hx_out, hy0, hy1, hy_out, hdiag, hanti⟩ :=
    mem_unattackedSquares_nielsenPartialConfig_real hn hn_odd hm_le hm_mod hv
  rw [coversSquare_iff, nielsenWeight_rowOf, nielsenWeight_colOf, nielsenWeight_diagOf,
    nielsenWeight_antidiagOf, ite_eq_right hanti]
  set t : ℝ := (m : ℝ) / n
  set x : ℝ := ((v.1.1 : ℝ) - 1) / ((n : ℝ) - 1)
  set y : ℝ := ((v.1.2 : ℝ) - 1) / ((n : ℝ) - 1)
  have hd_nonneg : 0 ≤ diagWeightFn t α (x - y) := (diagWeightFn_mem_Icc ht0.le hα).1
  have ha_nonneg : 0 ≤ antidiagHatFn α (x + y) := (antidiagHatFn_mem_Icc hα.le).1
  rcases hx_out with hxl | hxr <;> rcases hy_out with hyl | hyr
  · linarith [covering_bottom_left hα ht0 hx0 hxl hy0 hyl hdiag]
  · have hcov := covering_bottom_right hα ht0 ht1 hyr hxl
    linarith [show antidiagHatFn α (y + x) = antidiagHatFn α (x + y) by rw [add_comm]]
  · linarith [covering_bottom_right hα ht0 ht1 hxr hyl]
  · have hdiag' : t / 2 < |(1 - x) - (1 - y)| := by
      rw [show (1 - x) - (1 - y) = -(x - y) by ring, abs_neg]
      exact hdiag
    have hcov := covering_bottom_left hα ht0 (by linarith) (by linarith)
      (by linarith) (by linarith) hdiag'
    rw [rowWeightFn_one_sub ht0 (Or.inr hxr), rowWeightFn_one_sub ht0 (Or.inr hyr),
      show (1 - x) - (1 - y) = -(x - y) by ring, diagWeightFn_neg ht0.le hα hdiag] at hcov
    linarith

end CoveringProperty

end Papers.arxiv_2606_24400
