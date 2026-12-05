module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Erben, "Toeplitz Determinants and
   Admissible Correlation Intervals", arXiv:2606.24603, https://arxiv.org/abs/2606.24603.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24603.ToeplitzDeterminants

import Mathlib.Tactic.LinearCombination

/-!
# Admissible Correlation Intervals in the Non-Degenerate Regime

This module defines the set of admissible next correlation coefficients
`{x : ℝ | (corrMatrix (Function.update r n x) (n + 1)).PosSemidef}`, its endpoints `r_{n,l}` and
`r_{n,u}`, interval width `Δ_n = r_{n,u} - r_{n,l}`, and margin product
`F_n = (r_{n,u} - r_n)(r_n - r_{n,l})`. In the non-degenerate regime where `A_n` is positive
definite (`n ≥ 1`), the Schur complement equivalence and Desnanot–Jacobi identity establish that the
admissible set is a closed interval of positive length, yielding SH Equation (38)
`Δ_n = 2 D_n / D_{n-1}` and the ratio identity `F_n = D_{n+1} / D_{n-1}`.

## Main declarations

* `Papers.arxiv_2606_24603.admissibleCorrSet`, `Papers.arxiv_2606_24603.lowerCorrBound`,
  `Papers.arxiv_2606_24603.upperCorrBound`, `Papers.arxiv_2606_24603.corrIntervalWidth`,
  `Papers.arxiv_2606_24603.corrMarginProd`
* `Papers.arxiv_2606_24603.mem_admissibleCorrSet_iff_det_nonneg_of_posDef`
* `Papers.arxiv_2606_24603.admissibleCorrSet_eq_Icc_of_posDef`
* `Papers.arxiv_2606_24603.lowerCorrBound_eq_of_posDef`,
  `Papers.arxiv_2606_24603.upperCorrBound_eq_of_posDef`
* `Papers.arxiv_2606_24603.offDiagDet_sq_eq_iff_mem_endpoints_of_posDef`
* `Papers.arxiv_2606_24603.corrIntervalWidth_eq_of_posDef`
* `Papers.arxiv_2606_24603.corrDet_succ_eq_mul_corrMarginProd_of_posDef`,
  `Papers.arxiv_2606_24603.corrMarginProd_eq_of_posDef`

## Source correspondence

* Section 3 (`SH_research_note.tex`, `arXiv:2606.24603`):
  - Endpoint equation `\label{eq:zeros}` (`D_n^2 - E_n^2 = 0`):
    `Papers.arxiv_2606_24603.offDiagDet_sq_eq_iff_mem_endpoints_of_posDef`,
    `Papers.arxiv_2606_24603.corrDet_update_lowerCorrBound_eq_zero`,
    `Papers.arxiv_2606_24603.corrDet_update_upperCorrBound_eq_zero`
  - Equation (38) of SH (`Δ_n = 2 D_n / D_{n-1}`):
    `Papers.arxiv_2606_24603.corrIntervalWidth_eq_of_posDef`
  - Relation `D_{n+1} = D_{n-1} F_n` and Equation `\label{eq:Fn}` (`F_n = D_{n+1} / D_{n-1}`):
    `Papers.arxiv_2606_24603.corrDet_succ_eq_mul_corrMarginProd_of_posDef`,
    `Papers.arxiv_2606_24603.corrMarginProd_eq_of_posDef`
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2606_24603

/-! ### 1. Admissible correlation sets, endpoints, widths, and margin products -/

section Definitions

/-- The set of values `x : ℝ` for which replacing `r n` by `x` preserves positive semidefiniteness
of `A_{n+1} = corrMatrix (Function.update r n x) (n + 1)`. -/
def admissibleCorrSet (r : ℕ → ℝ) (n : ℕ) : Set ℝ :=
  {x : ℝ | (corrMatrix (Function.update r n x) (n + 1)).PosSemidef}

/-- Definitional equation for `Papers.arxiv_2606_24603.admissibleCorrSet`. -/
theorem admissibleCorrSet_def (r : ℕ → ℝ) (n : ℕ) :
    admissibleCorrSet r n = {x : ℝ | (corrMatrix (Function.update r n x) (n + 1)).PosSemidef} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2606_24603.admissibleCorrSet`. -/
@[simp, grind =]
theorem mem_admissibleCorrSet_iff {r : ℕ → ℝ} {n : ℕ} {x : ℝ} :
    x ∈ admissibleCorrSet r n ↔ (corrMatrix (Function.update r n x) (n + 1)).PosSemidef :=
  Iff.rfl

/-- `r n` is admissible iff `A_{n+1}` is positive semidefinite. -/
theorem mem_admissibleCorrSet_self (r : ℕ → ℝ) (n : ℕ) :
    r n ∈ admissibleCorrSet r n ↔ (corrMatrix r (n + 1)).PosSemidef := by
  simp only [mem_admissibleCorrSet_iff, Function.update_eq_self]

/-- Updating `r n` leaves `admissibleCorrSet r n` unchanged. -/
@[simp]
theorem admissibleCorrSet_update_self (r : ℕ → ℝ) (n : ℕ) (y : ℝ) :
    admissibleCorrSet (Function.update r n y) n = admissibleCorrSet r n := by
  ext x
  simp only [mem_admissibleCorrSet_iff, Function.update_idem]

/-- Lower endpoint `r_{n,l} = inf (admissibleCorrSet r n)` of the admissible interval for `r_n`. -/
noncomputable def lowerCorrBound (r : ℕ → ℝ) (n : ℕ) : ℝ :=
  sInf (admissibleCorrSet r n)

/-- Definitional equation for `Papers.arxiv_2606_24603.lowerCorrBound`. -/
theorem lowerCorrBound_def (r : ℕ → ℝ) (n : ℕ) :
    lowerCorrBound r n = sInf (admissibleCorrSet r n) := rfl

/-- Updating `r n` leaves `lowerCorrBound r n` unchanged. -/
@[simp]
theorem lowerCorrBound_update_self (r : ℕ → ℝ) (n : ℕ) (y : ℝ) :
    lowerCorrBound (Function.update r n y) n = lowerCorrBound r n := by
  rw [lowerCorrBound_def, lowerCorrBound_def, admissibleCorrSet_update_self]

/-- Upper endpoint `r_{n,u} = sup (admissibleCorrSet r n)` of the admissible interval for `r_n`. -/
noncomputable def upperCorrBound (r : ℕ → ℝ) (n : ℕ) : ℝ :=
  sSup (admissibleCorrSet r n)

/-- Definitional equation for `Papers.arxiv_2606_24603.upperCorrBound`. -/
theorem upperCorrBound_def (r : ℕ → ℝ) (n : ℕ) :
    upperCorrBound r n = sSup (admissibleCorrSet r n) := rfl

/-- Updating `r n` leaves `upperCorrBound r n` unchanged. -/
@[simp]
theorem upperCorrBound_update_self (r : ℕ → ℝ) (n : ℕ) (y : ℝ) :
    upperCorrBound (Function.update r n y) n = upperCorrBound r n := by
  rw [upperCorrBound_def, upperCorrBound_def, admissibleCorrSet_update_self]

/-- Admissible interval width `Δ_n = r_{n,u} - r_{n,l}`. -/
noncomputable def corrIntervalWidth (r : ℕ → ℝ) (n : ℕ) : ℝ :=
  upperCorrBound r n - lowerCorrBound r n

/-- Definitional equation for `Papers.arxiv_2606_24603.corrIntervalWidth`. -/
theorem corrIntervalWidth_def (r : ℕ → ℝ) (n : ℕ) :
    corrIntervalWidth r n = upperCorrBound r n - lowerCorrBound r n := rfl

/-- Updating `r n` leaves `corrIntervalWidth r n` unchanged. -/
@[simp]
theorem corrIntervalWidth_update_self (r : ℕ → ℝ) (n : ℕ) (y : ℝ) :
    corrIntervalWidth (Function.update r n y) n = corrIntervalWidth r n := by
  rw [corrIntervalWidth_def, corrIntervalWidth_def, upperCorrBound_update_self,
    lowerCorrBound_update_self]

/-- Margin product `F_n = (r_{n,u} - r_n)(r_n - r_{n,l})`. -/
noncomputable def corrMarginProd (r : ℕ → ℝ) (n : ℕ) : ℝ :=
  (upperCorrBound r n - r n) * (r n - lowerCorrBound r n)

/-- Definitional equation for `Papers.arxiv_2606_24603.corrMarginProd`. -/
theorem corrMarginProd_def (r : ℕ → ℝ) (n : ℕ) :
    corrMarginProd r n = (upperCorrBound r n - r n) * (r n - lowerCorrBound r n) := rfl

end Definitions

/-! ### 2. Schur complement equivalence when `A_n` is positive definite -/

section SchurComplement

private theorem posSemidef_finOne_iff_det_nonneg (S : Matrix (Fin 1) (Fin 1) ℝ) :
    S.PosSemidef ↔ 0 ≤ S.det := by
  refine ⟨fun hS ↦ hS.det_nonneg, fun hdet ↦ ?_⟩
  rw [det_fin_one] at hdet
  have hHerm : S.IsHermitian := by
    ext i j
    rw [conjTranspose_apply, star_trivial, Subsingleton.elim i 0, Subsingleton.elim j 0]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun v ↦ ?_⟩
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Fin.isValue, star_trivial]
  have hmul : v 0 * (S 0 0 * v 0) = S 0 0 * (v 0 * v 0) := by ring
  rw [hmul]
  exact mul_nonneg hdet (mul_self_nonneg (v 0))

/-- When `A_n` is positive definite, positive semidefiniteness of the one-step extension `A_{n+1}`
with `r n = x` is equivalent to `0 ≤ det A_{n+1}(x)`. -/
theorem mem_admissibleCorrSet_iff_det_nonneg_of_posDef {r : ℕ → ℝ} {n : ℕ}
    (hAn : (corrMatrix r n).PosDef) (x : ℝ) :
    x ∈ admissibleCorrSet r n ↔ 0 ≤ corrDet (Function.update r n x) (n + 1) := by
  let r' : ℕ → ℝ := Function.update r n x
  let B : Matrix (Fin n) (Fin 1) ℝ := of fun i _ ↦ r' (n - (i : ℕ))
  let D : Matrix (Fin 1) (Fin 1) ℝ := of fun _ _ ↦ r' 0
  have hAn' : (corrMatrix r' n).PosDef := by
    rw [corrMatrix_update_of_le r le_rfl x]
    exact hAn
  have hBH : Bᴴ = of fun (_ : Fin 1) (j : Fin n) ↦ r' (n - j.val) := by
    ext i j
    simp [B, conjTranspose_apply]
  have hsub :
      (corrMatrix r' (n + 1)).submatrix finSumFinEquiv finSumFinEquiv =
        fromBlocks (corrMatrix r' n) B Bᴴ D := by
    rw [corrMatrix_submatrix_finSumFinEquiv r' n, hBH]
  let instInv : Invertible (corrMatrix r' n) := hAn'.isUnit.invertible
  have instStar : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  have hpsd :
      (corrMatrix r' (n + 1)).PosSemidef ↔
        0 ≤ (D - Bᴴ * (corrMatrix r' n)⁻¹ * B).det := by
    calc
      (corrMatrix r' (n + 1)).PosSemidef
        ↔ ((corrMatrix r' (n + 1)).submatrix finSumFinEquiv finSumFinEquiv).PosSemidef :=
          (Matrix.posSemidef_submatrix_equiv finSumFinEquiv).symm
      _ ↔ (fromBlocks (corrMatrix r' n) B Bᴴ D).PosSemidef := by rw [hsub]
      _ ↔ (D - Bᴴ * (corrMatrix r' n)⁻¹ * B).PosSemidef :=
          Matrix.PosDef.fromBlocks₁₁ B D hAn'
      _ ↔ 0 ≤ (D - Bᴴ * (corrMatrix r' n)⁻¹ * B).det :=
          posSemidef_finOne_iff_det_nonneg _
  have hdet_eq :
      (corrMatrix r' (n + 1)).det =
        (corrMatrix r' n).det * (D - Bᴴ * (corrMatrix r' n)⁻¹ * B).det := by
    rw [← det_submatrix_equiv_self finSumFinEquiv, hsub, det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  rw [mem_admissibleCorrSet_iff, corrDet_def]
  change (corrMatrix r' (n + 1)).PosSemidef ↔ 0 ≤ (corrMatrix r' (n + 1)).det
  rw [hpsd, hdet_eq]
  exact (mul_nonneg_iff_of_pos_left hAn'.det_pos).symm

end SchurComplement

/-! ### 3. Admissible interval formula, SH Equation (38), and `F_n = D_{n+1} / D_{n-1}` -/

section NonDegenerate

private theorem desnanot_jacobi_update_real {r : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    corrDet (Function.update r n x) (n + 1) * corrDet r (n - 1) =
      corrDet r n ^ 2 -
        (offDiagDet (Function.update r n 0) n +
          ((-1 : ℝ) ^ (n - 1) * corrDet r (n - 1)) * x) ^ 2 := by
  have hdj := corrDet_mul_corrDet_pred_eq (Function.update r n x) hn
  rw [corrDet_update_of_le r le_rfl x, corrDet_update_of_le r (Nat.sub_le n 1) x,
    offDiagDet_update_eq r hn x] at hdj
  exact hdj

private theorem quadratic_nonneg_iff_mem_Icc {a b d dPrev x : ℝ} (hd : 0 < d) (hdPrev : 0 < dPrev)
    (hb : |b| = dPrev) :
    (a + b * x) ^ 2 ≤ d ^ 2 ↔
      x ∈ Set.Icc (-a / b - d / dPrev) (-a / b + d / dPrev) := by
  have hb0 : b ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hb
    linarith
  have hlin : a + b * x = b * (x - (-a / b)) := by
    field_simp
    ring
  rw [hlin, Set.mem_Icc]
  have hsq : (b * (x - (-a / b))) ^ 2 ≤ d ^ 2 ↔ |b * (x - (-a / b))| ≤ d := by
    rw [sq_le_sq, abs_of_pos hd]
  rw [hsq, abs_mul, hb]
  have hdiv : dPrev * |x - (-a / b)| ≤ d ↔ |x - (-a / b)| ≤ d / dPrev :=
    (le_div_iff₀' hdPrev).symm
  rw [hdiv, abs_sub_le_iff]
  constructor <;> intro h <;> constructor <;> linarith

/-- In the non-degenerate case (`1 ≤ n` and `A_n` positive definite), the admissible set for `r n`
is the closed interval `[c - D_n / D_{n-1}, c + D_n / D_{n-1}]` where
`c = -E_n(0) / ((-1) ^ (n - 1) * D_{n-1})`. -/
theorem admissibleCorrSet_eq_Icc_of_posDef {r : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hAn : (corrMatrix r n).PosDef) :
    admissibleCorrSet r n =
      Set.Icc
        (-offDiagDet (Function.update r n 0) n / ((-1 : ℝ) ^ (n - 1) * corrDet r (n - 1)) -
          corrDet r n / corrDet r (n - 1))
        (-offDiagDet (Function.update r n 0) n / ((-1 : ℝ) ^ (n - 1) * corrDet r (n - 1)) +
          corrDet r n / corrDet r (n - 1)) := by
  have hd : 0 < corrDet r n := corrDet_pos_of_posDef hAn
  have hdPrev : 0 < corrDet r (n - 1) :=
    corrDet_pos_of_posDef (corrMatrix_posDef_of_le (Nat.sub_le n 1) hAn)
  have hb : |(-1 : ℝ) ^ (n - 1) * corrDet r (n - 1)| = corrDet r (n - 1) :=
    abs_coeff_offDiagDet hdPrev.le
  ext x
  rw [mem_admissibleCorrSet_iff_det_nonneg_of_posDef hAn x,
    ← mul_nonneg_iff_of_pos_right hdPrev, desnanot_jacobi_update_real hn x, sub_nonneg]
  exact quadratic_nonneg_iff_mem_Icc hd hdPrev hb

/-- Explicit formula for `lowerCorrBound` in the non-degenerate case (`1 ≤ n` and `A_n.PosDef`). -/
theorem lowerCorrBound_eq_of_posDef {r : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hAn : (corrMatrix r n).PosDef) :
    lowerCorrBound r n =
      -offDiagDet (Function.update r n 0) n / ((-1 : ℝ) ^ (n - 1) * corrDet r (n - 1)) -
        corrDet r n / corrDet r (n - 1) := by
  have hd : 0 < corrDet r n := corrDet_pos_of_posDef hAn
  have hdPrev : 0 < corrDet r (n - 1) :=
    corrDet_pos_of_posDef (corrMatrix_posDef_of_le (Nat.sub_le n 1) hAn)
  have hle :
      -offDiagDet (Function.update r n 0) n / ((-1 : ℝ) ^ (n - 1) * corrDet r (n - 1)) -
          corrDet r n / corrDet r (n - 1) ≤
        -offDiagDet (Function.update r n 0) n / ((-1 : ℝ) ^ (n - 1) * corrDet r (n - 1)) +
          corrDet r n / corrDet r (n - 1) := by
    have hrad : 0 ≤ corrDet r n / corrDet r (n - 1) := (div_pos hd hdPrev).le
    linarith
  rw [lowerCorrBound_def, admissibleCorrSet_eq_Icc_of_posDef hn hAn, csInf_Icc hle]

/-- Explicit formula for `upperCorrBound` in the non-degenerate case (`1 ≤ n` and `A_n.PosDef`). -/
theorem upperCorrBound_eq_of_posDef {r : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hAn : (corrMatrix r n).PosDef) :
    upperCorrBound r n =
      -offDiagDet (Function.update r n 0) n / ((-1 : ℝ) ^ (n - 1) * corrDet r (n - 1)) +
        corrDet r n / corrDet r (n - 1) := by
  have hd : 0 < corrDet r n := corrDet_pos_of_posDef hAn
  have hdPrev : 0 < corrDet r (n - 1) :=
    corrDet_pos_of_posDef (corrMatrix_posDef_of_le (Nat.sub_le n 1) hAn)
  have hle :
      -offDiagDet (Function.update r n 0) n / ((-1 : ℝ) ^ (n - 1) * corrDet r (n - 1)) -
          corrDet r n / corrDet r (n - 1) ≤
        -offDiagDet (Function.update r n 0) n / ((-1 : ℝ) ^ (n - 1) * corrDet r (n - 1)) +
          corrDet r n / corrDet r (n - 1) := by
    have hrad : 0 ≤ corrDet r n / corrDet r (n - 1) := (div_pos hd hdPrev).le
    linarith
  rw [upperCorrBound_def, admissibleCorrSet_eq_Icc_of_posDef hn hAn, csSup_Icc hle]

/-- In the non-degenerate case (`1 ≤ n` and `A_n.PosDef`), `r_{n,l} < r_{n,u}`. -/
theorem lowerCorrBound_lt_upperCorrBound_of_posDef {r : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hAn : (corrMatrix r n).PosDef) :
    lowerCorrBound r n < upperCorrBound r n := by
  have hd : 0 < corrDet r n := corrDet_pos_of_posDef hAn
  have hdPrev : 0 < corrDet r (n - 1) :=
    corrDet_pos_of_posDef (corrMatrix_posDef_of_le (Nat.sub_le n 1) hAn)
  rw [lowerCorrBound_eq_of_posDef hn hAn, upperCorrBound_eq_of_posDef hn hAn]
  have hrad : 0 < corrDet r n / corrDet r (n - 1) := div_pos hd hdPrev
  linarith

/-- In the non-degenerate case (`1 ≤ n` and `A_n.PosDef`),
`admissibleCorrSet r n = Set.Icc (lowerCorrBound r n) (upperCorrBound r n)`. -/
theorem admissibleCorrSet_eq_Icc_bounds_of_posDef {r : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hAn : (corrMatrix r n).PosDef) :
    admissibleCorrSet r n = Set.Icc (lowerCorrBound r n) (upperCorrBound r n) := by
  rw [admissibleCorrSet_eq_Icc_of_posDef hn hAn, lowerCorrBound_eq_of_posDef hn hAn,
    upperCorrBound_eq_of_posDef hn hAn]

/-- Membership in `admissibleCorrSet r n` is equivalent to `r_{n,l} ≤ x ∧ x ≤ r_{n,u}` when
`1 ≤ n` and `A_n` is positive definite. -/
theorem mem_admissibleCorrSet_iff_le_of_posDef {r : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hAn : (corrMatrix r n).PosDef) (x : ℝ) :
    x ∈ admissibleCorrSet r n ↔ lowerCorrBound r n ≤ x ∧ x ≤ upperCorrBound r n := by
  rw [admissibleCorrSet_eq_Icc_bounds_of_posDef hn hAn, Set.mem_Icc]

/-- **Interval endpoint condition `E_n(x)^2 = D_n^2`.** When `1 ≤ n` and `A_n` is positive
definite, the solutions of `D_{n+1}(x) = 0` (equivalently `E_n(x) = ± D_n`) are precisely the
interval endpoints `r_{n,l}` and `r_{n,u}`. -/
theorem offDiagDet_sq_eq_iff_mem_endpoints_of_posDef {r : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hAn : (corrMatrix r n).PosDef) (x : ℝ) :
    offDiagDet (Function.update r n x) n ^ 2 = corrDet r n ^ 2 ↔
      x = lowerCorrBound r n ∨ x = upperCorrBound r n := by
  have hdPrev : 0 < corrDet r (n - 1) :=
    corrDet_pos_of_posDef (corrMatrix_posDef_of_le (Nat.sub_le n 1) hAn)
  have hb0 : (-1 : ℝ) ^ (n - 1) * corrDet r (n - 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) hdPrev.ne'
  rw [offDiagDet_update_eq r hn x, lowerCorrBound_eq_of_posDef hn hAn,
    upperCorrBound_eq_of_posDef hn hAn]
  set a := offDiagDet (Function.update r n 0) n
  set b := (-1 : ℝ) ^ (n - 1) * corrDet r (n - 1)
  have hpm : |b| = corrDet r (n - 1) := abs_coeff_offDiagDet hdPrev.le
  rcases abs_choice b with hpos | hneg
  · have hb_eq : b = corrDet r (n - 1) := by linarith
    have hfact :
        (a + b * x) ^ 2 - corrDet r n ^ 2 =
          b ^ 2 * (x - (-a / b - corrDet r n / corrDet r (n - 1))) *
            (x - (-a / b + corrDet r n / corrDet r (n - 1))) := by
      rw [hb_eq]
      field_simp
      ring
    rw [← sub_eq_zero, hfact, mul_eq_zero, mul_eq_zero]
    simp [hb0, sub_eq_zero]
  · have hb_eq : b = -corrDet r (n - 1) := by linarith
    have hfact :
        (a + b * x) ^ 2 - corrDet r n ^ 2 =
          b ^ 2 * (x - (-a / b - corrDet r n / corrDet r (n - 1))) *
            (x - (-a / b + corrDet r n / corrDet r (n - 1))) := by
      rw [hb_eq]
      field_simp
      ring
    rw [← sub_eq_zero, hfact, mul_eq_zero, mul_eq_zero]
    simp [hb0, sub_eq_zero]

/-- Signed characterization of the interval endpoints: `E_n(x) = ± D_n` iff `x = r_{n,l}` or
`x = r_{n,u}`. -/
theorem offDiagDet_eq_pm_iff_mem_endpoints_of_posDef {r : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hAn : (corrMatrix r n).PosDef) (x : ℝ) :
    (offDiagDet (Function.update r n x) n = corrDet r n ∨
        offDiagDet (Function.update r n x) n = -corrDet r n) ↔
      x = lowerCorrBound r n ∨ x = upperCorrBound r n := by
  rw [← sq_eq_sq_iff_eq_or_eq_neg, offDiagDet_sq_eq_iff_mem_endpoints_of_posDef hn hAn x]

/-- At the lower endpoint `r_{n,l}`, the extended determinant `D_{n+1}(r_{n,l})` vanishes. -/
theorem corrDet_update_lowerCorrBound_eq_zero {r : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hAn : (corrMatrix r n).PosDef) :
    corrDet (Function.update r n (lowerCorrBound r n)) (n + 1) = 0 := by
  have hdPrev : 0 < corrDet r (n - 1) :=
    corrDet_pos_of_posDef (corrMatrix_posDef_of_le (Nat.sub_le n 1) hAn)
  have hdj := corrDet_mul_corrDet_pred_eq (Function.update r n (lowerCorrBound r n)) hn
  rw [corrDet_update_of_le r le_rfl (lowerCorrBound r n),
    corrDet_update_of_le r (Nat.sub_le n 1) (lowerCorrBound r n)] at hdj
  have hend : offDiagDet (Function.update r n (lowerCorrBound r n)) n ^ 2 = corrDet r n ^ 2 :=
    (offDiagDet_sq_eq_iff_mem_endpoints_of_posDef hn hAn (lowerCorrBound r n)).mpr (Or.inl rfl)
  rw [hend, sub_self, mul_eq_zero] at hdj
  exact hdj.resolve_right hdPrev.ne'

/-- At the upper endpoint `r_{n,u}`, the extended determinant `D_{n+1}(r_{n,u})` vanishes. -/
theorem corrDet_update_upperCorrBound_eq_zero {r : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hAn : (corrMatrix r n).PosDef) :
    corrDet (Function.update r n (upperCorrBound r n)) (n + 1) = 0 := by
  have hdPrev : 0 < corrDet r (n - 1) :=
    corrDet_pos_of_posDef (corrMatrix_posDef_of_le (Nat.sub_le n 1) hAn)
  have hdj := corrDet_mul_corrDet_pred_eq (Function.update r n (upperCorrBound r n)) hn
  rw [corrDet_update_of_le r le_rfl (upperCorrBound r n),
    corrDet_update_of_le r (Nat.sub_le n 1) (upperCorrBound r n)] at hdj
  have hend : offDiagDet (Function.update r n (upperCorrBound r n)) n ^ 2 = corrDet r n ^ 2 :=
    (offDiagDet_sq_eq_iff_mem_endpoints_of_posDef hn hAn (upperCorrBound r n)).mpr (Or.inr rfl)
  rw [hend, sub_self, mul_eq_zero] at hdj
  exact hdj.resolve_right hdPrev.ne'

/-- **Equation (38) of SH (non-degenerate case).** Whenever `1 ≤ n` and `A_n` is positive definite,
the admissible interval width is `Δ_n = 2 D_n / D_{n-1}`. -/
theorem corrIntervalWidth_eq_of_posDef {r : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hAn : (corrMatrix r n).PosDef) :
    corrIntervalWidth r n = 2 * corrDet r n / corrDet r (n - 1) := by
  rw [corrIntervalWidth_def, upperCorrBound_eq_of_posDef hn hAn, lowerCorrBound_eq_of_posDef hn hAn]
  ring

/-- **Determinant recurrence via `F_n` (non-degenerate case).** Whenever `1 ≤ n` and `A_n` is
positive definite, `D_{n+1} = D_{n-1} * F_n`. -/
theorem corrDet_succ_eq_mul_corrMarginProd_of_posDef {r : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hAn : (corrMatrix r n).PosDef) :
    corrDet r (n + 1) = corrDet r (n - 1) * corrMarginProd r n := by
  have hdPrev : 0 < corrDet r (n - 1) :=
    corrDet_pos_of_posDef (corrMatrix_posDef_of_le (Nat.sub_le n 1) hAn)
  have hdPrev_ne : corrDet r (n - 1) ≠ 0 := hdPrev.ne'
  have hdj := corrDet_mul_corrDet_pred_eq r hn
  rw [offDiagDet_eq_add_mul r hn] at hdj
  have hF :
      corrDet r (n - 1) ^ 2 * corrMarginProd r n =
        corrDet r n ^ 2 -
          (offDiagDet (Function.update r n 0) n +
            ((-1 : ℝ) ^ (n - 1) * corrDet r (n - 1)) * r n) ^ 2 := by
    rw [corrMarginProd_def, upperCorrBound_eq_of_posDef hn hAn, lowerCorrBound_eq_of_posDef hn hAn]
    set a := offDiagDet (Function.update r n 0) n
    set b := (-1 : ℝ) ^ (n - 1) * corrDet r (n - 1)
    have hpm := abs_coeff_offDiagDet hdPrev.le
    rcases abs_choice b with hpos | hneg
    · have hb_eq : b = corrDet r (n - 1) := by linarith
      rw [hb_eq]
      field_simp
      ring
    · have hb_eq : b = -corrDet r (n - 1) := by linarith
      rw [hb_eq]
      field_simp
      ring
  have hmul : corrDet r (n + 1) * corrDet r (n - 1) = corrDet r (n - 1) ^ 2 * corrMarginProd r n :=
    hdj.trans hF.symm
  exact mul_right_cancel₀ hdPrev_ne (by linear_combination hmul)

/-- **Ratio identity for `F_n` (non-degenerate case).** Whenever `1 ≤ n` and `A_n` is positive
definite, `F_n = D_{n+1} / D_{n-1}`. -/
theorem corrMarginProd_eq_of_posDef {r : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hAn : (corrMatrix r n).PosDef) :
    corrMarginProd r n = corrDet r (n + 1) / corrDet r (n - 1) := by
  have hdPrev : 0 < corrDet r (n - 1) :=
    corrDet_pos_of_posDef (corrMatrix_posDef_of_le (Nat.sub_le n 1) hAn)
  exact (eq_div_iff hdPrev.ne').mpr (by
    rw [mul_comm]
    exact (corrDet_succ_eq_mul_corrMarginProd_of_posDef hn hAn).symm)

end NonDegenerate

end Papers.arxiv_2606_24603
