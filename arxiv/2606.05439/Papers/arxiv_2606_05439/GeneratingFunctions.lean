module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Blanco, Robert Dougherty-Bliss,
   Natalya Ter-Saakov, Doron Zeilberger, "In How Many Ways can a Rectangle be Rectangled?",
   arXiv:2606.05439, https://arxiv.org/abs/2606.05439. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Papers.arxiv_2606_05439.GrammarBijection
public import Papers.arxiv_2606_05439.SmithVerrill

import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generating Functions, Transfer-Matrix Enumeration, and C-Finite Recurrences for Grid Tilings

This module connects the geometric rectangular tiling carriers (`gridTilings`, `tilingCount`,
`configTilingCount`, `tilingSeriesZ`, `tilingSeries`) with the cross-section regular-grammar
bijection (`gridTilingsEquivGrammarWords`) and the Smith–Verrill recursive block-matrix theory
(`svMatrixM`, `svSeriesZ`, `svSeries`), establishing exact numerical benchmarks, matrix-resolvent
formulas, universal rationality in height `m`, explicit reduced rational generating functions for
`1 ≤ m ≤ 5`, and C-finite linear recurrences, formalized under standard Lean axioms following
Blanco, Dougherty-Bliss, Ter-Saakov, and Zeilberger, *In How Many Ways can a Rectangle be
Rectangled?* (`arXiv:2606.05439`).

## Main declarations

* `Papers.arxiv_2606_05439.smith_verrill_tilingCount`,
  `Papers.arxiv_2606_05439.smith_verrill_tilingCount_mulVec`,
  `Papers.arxiv_2606_05439.smith_verrill_configTilingCount`,
  `Papers.arxiv_2606_05439.svMatrixM_quadForm_comm`: Smith–Verrill quadratic-form enumeration
  `a(m, n) = 1 · M_m ^ (n - 1) · 1ᵀ` for geometric tilings and left-justified configurations, plus
  transpose duality `1 · M_m ^ (n - 1) · 1ᵀ = 1 · M_n ^ (m - 1) · 1ᵀ`.
* `Papers.arxiv_2606_05439.tilingCount_three_seq`,
  `Papers.arxiv_2606_05439.configTilingCount_three_seq`,
  `Papers.arxiv_2606_05439.tilingCount_three_three`,
  `Papers.arxiv_2606_05439.configTilingCount_three_three`,
  `Papers.arxiv_2606_05439.tilingCount_six_six`,
  `Papers.arxiv_2606_05439.configTilingCount_six_six`: exact `3 × n` (`1 ≤ n ≤ 11`), `3 × 3`, and
  `6 × 6` (`535236230270`) counts on both geometric tilings and dynamic-programming configurations.
* `Papers.arxiv_2606_05439.tilingSeriesZ_eq_svSeriesZ`,
  `Papers.arxiv_2606_05439.tilingSeries_eq_svSeries`,
  `Papers.arxiv_2606_05439.tilingSeriesZ_eq_one_add_resolvent`,
  `Papers.arxiv_2606_05439.tilingSeries_eq_one_add_resolvent`: equality of geometric and
  transfer-matrix generating series and the resolvent formula `F_m(X) = 1 + X · 1 · (I - X M_m)⁻¹ ·
  1ᵀ` for `1 ≤ m`.
* `Papers.arxiv_2606_05439.svResolventPoly`, `Papers.arxiv_2606_05439.svDenPolyZ`,
  `Papers.arxiv_2606_05439.svNumPolyZ`, `Papers.arxiv_2606_05439.svDenPolyZ_eval_zero`,
  `Papers.arxiv_2606_05439.svDenPolyZ_mul_tilingSeriesZ`,
  `Papers.arxiv_2606_05439.tilingSeries_eq_svNum_div_svDen`: universal rationality of `F_m(X)`
  for every fixed height `m ≥ 1` via the adjugate and determinant of `I - X M_m`, together with
  explicit degree bounds `≤ 2 ^ (m - 1)`.
* `Papers.arxiv_2606_05439.one_sub_two_X_mul_tilingSeries_one`,
  `Papers.arxiv_2606_05439.tilingSeries_one_eq`,
  `Papers.arxiv_2606_05439.denPoly2_mul_tilingSeries`,
  `Papers.arxiv_2606_05439.tilingSeries_two_eq`,
  `Papers.arxiv_2606_05439.denPoly3_mul_tilingSeries`,
  `Papers.arxiv_2606_05439.tilingSeries_three_eq`,
  `Papers.arxiv_2606_05439.denPoly4_mul_tilingSeries`,
  `Papers.arxiv_2606_05439.tilingSeries_four_eq`,
  `Papers.arxiv_2606_05439.denPoly5_mul_tilingSeries`,
  `Papers.arxiv_2606_05439.tilingSeries_five_eq`: explicit reduced rational generating functions
  `F_1(X), F_2(X), F_3(X), F_4(X), F_5(X)`.
* `Papers.arxiv_2606_05439.tilingCount_cfinite_recurrence`,
  `Papers.arxiv_2606_05439.tilingCount_one_recurrence`,
  `Papers.arxiv_2606_05439.tilingCount_two_recurrence`,
  `Papers.arxiv_2606_05439.tilingCount_three_recurrence`,
  `Papers.arxiv_2606_05439.tilingCount_four_recurrence`,
  `Papers.arxiv_2606_05439.tilingCount_five_recurrence`: general C-finite linear recurrence of
  order at most `2 ^ (m - 1)` for every height `m ≥ 1` and explicit reduced recurrences for
  `1 ≤ m ≤ 5`.

## Source correspondence

Source file: `recto3.tex` (`arXiv:2606.05439`):
* Exact `6 × 6` count `TIr([6,6,6,6,6,6]) = 535236230270`, `3 × n` sequence (`1 ≤ n ≤ 11`), and
  `3 × 3` count `322` (`recto3.tex`, lines 132–137, 149–156, 592–597): `tilingCount_six_six`,
  `configTilingCount_six_six`, `tilingCount_three_seq`, `configTilingCount_three_seq`,
  `tilingCount_three_three`, `configTilingCount_three_three`.
* Smith–Verrill transfer-matrix formula `a(m, n) = 1 · M_m ^ (n - 1) · 1ᵀ` (`recto3.tex`,
  lines 194–205): `smith_verrill_tilingCount`, `smith_verrill_tilingCount_mulVec`,
  `smith_verrill_configTilingCount`, `svMatrixM_quadForm_comm`.
* Generating function corollary `F_m(x) = 1 + x · 1 · (I - x M_m)⁻¹ · 1ᵀ` (`recto3.tex`,
  lines 209–216): `tilingSeriesZ_eq_svSeriesZ`, `tilingSeries_eq_svSeries`,
  `tilingSeriesZ_eq_one_add_resolvent`, `tilingSeries_eq_one_add_resolvent`.
* Rationality of `F_m(x)` for fixed `m` and explicit rational expressions `F_1(x)`–`F_5(x)`
  (`recto3.tex`, lines 61, 140, 218–246): `svResolventPoly`, `svDenPolyZ`, `svNumPolyZ`,
  `svDenPolyZ_eval_zero`, `svDenPolyZ_mul_tilingSeriesZ`, `tilingSeries_eq_svNum_div_svDen`,
  `tilingSeries_one_eq`, `tilingSeries_two_eq`, `tilingSeries_three_eq`, `tilingSeries_four_eq`,
  `tilingSeries_five_eq`.
* C-finite ansatz and constant-coefficient linear recurrences (`recto3.tex`, lines 256–263):
  `tilingCount_cfinite_recurrence`, `tilingCount_one_recurrence`, `tilingCount_two_recurrence`,
  `tilingCount_three_recurrence`, `tilingCount_four_recurrence`, `tilingCount_five_recurrence`.

## Formalization Notes

None.
-/

public section

open scoped Finset Matrix

namespace Papers.arxiv_2606_05439

/-! ### Part 1: Smith–Verrill Transfer-Matrix Enumeration of Geometric Grid Tilings -/

section SmithVerrillGeometric

/-- For `1 ≤ m` and `1 ≤ n`, the number `tilingCount m n` of exact rectangular tilings of an
`m × n` grid equals the Smith–Verrill quadratic form `1 · M_m ^ (n - 1) · 1ᵀ` (`vecMul` form). -/
theorem smith_verrill_tilingCount {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (tilingCount m n : ℤ) =
      dotProduct (onesVec (2 ^ (m - 1)) ᵥ* (svMatrixM m ^ (n - 1))) (onesVec (2 ^ (m - 1))) := by
  rw [tilingCount_eq_card_grammarWords hm n, card_grammarWords_eq_svMatrixM hm hn]

/-- Matrix-vector (`mulVec`) form of the Smith–Verrill enumeration formula for `tilingCount m n`
(`1 ≤ m`, `1 ≤ n`). -/
theorem smith_verrill_tilingCount_mulVec {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (tilingCount m n : ℤ) =
      dotProduct (onesVec (2 ^ (m - 1))) ((svMatrixM m ^ (n - 1)) *ᵥ onesVec (2 ^ (m - 1))) := by
  rw [tilingCount_eq_card_grammarWords hm n, card_grammarWords_eq_svMatrixM_mulVec hm hn]

/-- Smith–Verrill enumeration formula directly in terms of the left-justified configuration count
`configTilingCount (fun _ : Fin m ↦ n)` (`1 ≤ m`, `1 ≤ n`). -/
theorem smith_verrill_configTilingCount {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (configTilingCount (fun _ : Fin m ↦ n) : ℤ) =
      dotProduct (onesVec (2 ^ (m - 1)) ᵥ* (svMatrixM m ^ (n - 1))) (onesVec (2 ^ (m - 1))) := by
  rw [← tilingCount_eq_configTilingCount, smith_verrill_tilingCount hm hn]

/-- Transpose duality for the Smith–Verrill matrices: for `1 ≤ m` and `1 ≤ n`, the `2 ^ (m - 1)`
quadratic form `1 · M_m ^ (n - 1) · 1ᵀ` equals the `2 ^ (n - 1)` quadratic form
`1 · M_n ^ (m - 1) · 1ᵀ`. -/
theorem svMatrixM_quadForm_comm {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    dotProduct (onesVec (2 ^ (m - 1)) ᵥ* (svMatrixM m ^ (n - 1))) (onesVec (2 ^ (m - 1))) =
      dotProduct (onesVec (2 ^ (n - 1)) ᵥ* (svMatrixM n ^ (m - 1))) (onesVec (2 ^ (n - 1))) := by
  rw [← smith_verrill_tilingCount hm hn, ← smith_verrill_tilingCount hn hm, tilingCount_comm]

end SmithVerrillGeometric

/-! ### Part 2: Exact Numerical Benchmarks on Geometric Tilings and DP Configurations -/

section NumericalBenchmarks

/-- Exact sequence of `3 × n` rectangular tiling counts `a(3, n)` for `1 ≤ n ≤ 11`. -/
theorem tilingCount_three_seq :
    (List.range 11).map (fun r ↦ tilingCount 3 (r + 1)) =
      [4, 34, 322, 3164, 31484, 314662, 3149674, 31544384, 315981452, 3165414034,
        31710994234] := by
  apply (List.map_injective_iff.mpr (Nat.cast_injective (R := ℤ)))
  rw [List.map_map]
  have hfun : ((Nat.cast : ℕ → ℤ) ∘ fun r ↦ tilingCount 3 (r + 1)) =
      fun r ↦ (#(grammarWords 3 (r + 1)) : ℤ) :=
    funext fun r ↦ congrArg Nat.cast (tilingCount_eq_card_grammarWords (by omega) (r + 1))
  rw [hfun, card_grammarWords_three_seq]
  rfl

/-- Exact sequence of `configTilingCount` values `F([n, n, n])` for `1 ≤ n ≤ 11`. -/
theorem configTilingCount_three_seq :
    (List.range 11).map (fun r ↦ configTilingCount (fun _ : Fin 3 ↦ r + 1)) =
      [4, 34, 322, 3164, 31484, 314662, 3149674, 31544384, 315981452, 3165414034,
        31710994234] := by
  have hfun : (fun r ↦ configTilingCount (fun _ : Fin 3 ↦ r + 1)) =
      fun r ↦ tilingCount 3 (r + 1) :=
    funext fun r ↦ (tilingCount_eq_configTilingCount 3 (r + 1)).symm
  rw [hfun, tilingCount_three_seq]

/-- A `3 × 2` grid admits exactly `34` rectangular tilings. -/
theorem tilingCount_three_two : tilingCount 3 2 = 34 := by
  have h := congrArg (fun l : List ℕ ↦ l[1]?) tilingCount_three_seq
  simpa using h

/-- A `2 × 3` grid admits exactly `34` rectangular tilings. -/
theorem tilingCount_two_three : tilingCount 2 3 = 34 := by
  rw [tilingCount_comm, tilingCount_three_two]

/-- A `3 × 3` grid admits exactly `322` rectangular tilings. -/
theorem tilingCount_three_three : tilingCount 3 3 = 322 := by
  have h := congrArg (fun l : List ℕ ↦ l[2]?) tilingCount_three_seq
  simpa using h

/-- Evaluating `configTilingCount` on `[3, 3, 3]` yields `322`. -/
theorem configTilingCount_three_three : configTilingCount (fun _ : Fin 3 ↦ 3) = 322 := by
  rw [← tilingCount_eq_configTilingCount 3 3, tilingCount_three_three]

/-- A `6 × 6` checkerboard admits exactly `535236230270` rectangular tilings. -/
theorem tilingCount_six_six : tilingCount 6 6 = 535236230270 := by
  rw [tilingCount_eq_card_grammarWords (by omega) 6, card_grammarWords_six_six]

/-- Evaluating `configTilingCount` on `[6, 6, 6, 6, 6, 6]` yields `535236230270`. -/
theorem configTilingCount_six_six :
    configTilingCount (fun _ : Fin 6 ↦ 6) = 535236230270 := by
  rw [← tilingCount_eq_configTilingCount 6 6, tilingCount_six_six]

end NumericalBenchmarks

/-! ### Part 3: Generating Series Identity and Matrix Resolvent Formula -/

section ResolventGeneratingFunctions

/-- The rational tiling generating series `tilingSeries m` is the image of `tilingSeriesZ m` under
`Int.castRingHom ℚ`. -/
theorem tilingSeries_eq_map_tilingSeriesZ (m : ℕ) :
    tilingSeries m = (tilingSeriesZ m).map (Int.castRingHom ℚ) := by
  ext n
  rw [coeff_tilingSeries, PowerSeries.coeff_map, coeff_tilingSeriesZ]
  exact (Int.cast_natCast (tilingCount m n)).symm

/-- For `1 ≤ m`, the integer tiling generating series `tilingSeriesZ m` coincides with the
Smith–Verrill generating series `svSeriesZ m`. -/
theorem tilingSeriesZ_eq_svSeriesZ {m : ℕ} (hm : 1 ≤ m) :
    tilingSeriesZ m = svSeriesZ m := by
  ext n
  cases n with
  | zero =>
      rw [coeff_tilingSeriesZ, tilingCount_zero_right, Nat.cast_one, coeff_svSeriesZ_zero]
  | succ r =>
      rw [coeff_tilingSeriesZ, coeff_svSeriesZ_succ]
      simpa using smith_verrill_tilingCount hm (Nat.succ_pos r)

/-- For `1 ≤ m`, the rational tiling generating series `tilingSeries m` coincides with the
Smith–Verrill generating series `svSeries m`. -/
theorem tilingSeries_eq_svSeries {m : ℕ} (hm : 1 ≤ m) :
    tilingSeries m = svSeries m := by
  rw [tilingSeries_eq_map_tilingSeriesZ, tilingSeriesZ_eq_svSeriesZ hm, ← svSeries_def]

/-- Matrix resolvent formula for `tilingSeriesZ m` over `ℤ⟦X⟧` (`1 ≤ m`):
`F_m(X) = 1 + X · 1 · (I - X M_m)⁻¹ · 1ᵀ`. -/
theorem tilingSeriesZ_eq_one_add_resolvent {m : ℕ} (hm : 1 ≤ m) :
    tilingSeriesZ m = 1 + PowerSeries.X *
      dotProduct ((PowerSeries.C ∘ onesVec (2 ^ (m - 1))) ᵥ*
        ((1 - (PowerSeries.X : PowerSeries ℤ) • (svMatrixM m).map PowerSeries.C)⁻¹))
        (PowerSeries.C ∘ onesVec (2 ^ (m - 1))) := by
  rw [tilingSeriesZ_eq_svSeriesZ hm, svSeriesZ_eq_one_add_resolvent]

/-- Matrix resolvent formula for `tilingSeries m` over `ℚ⟦X⟧` (`1 ≤ m`):
`F_m(X) = 1 + X · 1 · (I - X M_m)⁻¹ · 1ᵀ`. -/
theorem tilingSeries_eq_one_add_resolvent {m : ℕ} (hm : 1 ≤ m) :
    tilingSeries m = 1 + PowerSeries.X *
      dotProduct ((fun i ↦ PowerSeries.C ((onesVec (2 ^ (m - 1)) i : ℚ))) ᵥ*
        ((1 - (PowerSeries.X : PowerSeries ℚ) •
          ((svMatrixM m).map (Int.castRingHom ℚ)).map PowerSeries.C)⁻¹))
        (fun i ↦ PowerSeries.C ((onesVec (2 ^ (m - 1)) i : ℚ))) := by
  rw [tilingSeries_eq_svSeries hm, svSeries_eq_one_add_resolvent]

end ResolventGeneratingFunctions

/-! ### Part 4: Universal Rationality in Height `m` and Explicit Rational Functions `F_1..F_5` -/

section UniversalRationality

/-- The polynomial resolvent matrix `I - X M_m` of size `2 ^ (m - 1) × 2 ^ (m - 1)` over `ℤ[X]`. -/
noncomputable def svResolventPoly (m : ℕ) :
    Matrix (Fin (2 ^ (m - 1))) (Fin (2 ^ (m - 1))) (Polynomial ℤ) :=
  1 - (Polynomial.X : Polynomial ℤ) • (svMatrixM m).map Polynomial.C

/-- Definitional unfolding of `svResolventPoly`. -/
theorem svResolventPoly_def (m : ℕ) :
    svResolventPoly m = 1 - (Polynomial.X : Polynomial ℤ) • (svMatrixM m).map Polynomial.C := by rfl

/-- Symmetry of the polynomial resolvent matrix `svResolventPoly m`. -/
@[simp]
theorem svResolventPoly_transpose (m : ℕ) :
    (svResolventPoly m).transpose = svResolventPoly m := by
  refine Matrix.ext fun i j ↦ ?_
  have hM : svMatrixM m j i = svMatrixM m i j := congrArg (fun M ↦ M i j) (svMatrixM_transpose m)
  rw [Matrix.transpose_apply, svResolventPoly_def, Matrix.sub_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.map_apply, hM,
    Matrix.one_apply, Matrix.one_apply]
  by_cases hij : i = j <;> simp [hij, eq_comm]

/-- Characteristic denominator polynomial `det(I - X M_m) ∈ ℤ[X]` for height `m`. -/
noncomputable def svDenPolyZ (m : ℕ) : Polynomial ℤ := (svResolventPoly m).det

/-- Definitional unfolding of `svDenPolyZ`. -/
theorem svDenPolyZ_def (m : ℕ) : svDenPolyZ m = (svResolventPoly m).det := by rfl

/-- Adjugate numerator polynomial `det(I - X M_m) + X · 1 · adj(I - X M_m) · 1ᵀ ∈ ℤ[X]` for
height `m`. -/
noncomputable def svNumPolyZ (m : ℕ) : Polynomial ℤ :=
  svDenPolyZ m + Polynomial.X *
    dotProduct ((Polynomial.C ∘ onesVec (2 ^ (m - 1))) ᵥ* (svResolventPoly m).adjugate)
      (Polynomial.C ∘ onesVec (2 ^ (m - 1)))

/-- Definitional unfolding of `svNumPolyZ`. -/
theorem svNumPolyZ_def (m : ℕ) :
    svNumPolyZ m = svDenPolyZ m + Polynomial.X *
      dotProduct ((Polynomial.C ∘ onesVec (2 ^ (m - 1))) ᵥ* (svResolventPoly m).adjugate)
        (Polynomial.C ∘ onesVec (2 ^ (m - 1))) := by rfl

private lemma svResolventPoly_eq_X_smul_add_one (m : ℕ) :
    svResolventPoly m =
      (Polynomial.X : Polynomial ℤ) • (-svMatrixM m).map Polynomial.C +
        (1 : Matrix (Fin (2 ^ (m - 1))) (Fin (2 ^ (m - 1))) ℤ).map Polynomial.C := by
  ext i j
  rw [svResolventPoly_def, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.smul_apply, Matrix.map_apply, Matrix.map_apply, Matrix.neg_apply, map_neg, smul_neg,
    sub_eq_neg_add]
  congr 1; by_cases h : i = j <;> simp [Matrix.one_apply, h]

/-- The constant term `(svDenPolyZ m).coeff 0` of `det(I - X M_m)` equals `1`. -/
@[simp]
theorem svDenPolyZ_eval_zero (m : ℕ) : (svDenPolyZ m).coeff 0 = 1 := by
  rw [svDenPolyZ_def, svResolventPoly_eq_X_smul_add_one, Polynomial.coeff_det_X_add_C_zero,
    Matrix.det_one]

/-- Evaluating `svDenPolyZ m` at `0` yields `1`. -/
@[simp]
theorem eval_zero_svDenPolyZ (m : ℕ) : (svDenPolyZ m).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, svDenPolyZ_eval_zero]

/-- The constant term `(svNumPolyZ m).coeff 0` equals `1`. -/
@[simp]
theorem svNumPolyZ_eval_zero (m : ℕ) : (svNumPolyZ m).coeff 0 = 1 := by
  rw [svNumPolyZ_def, Polynomial.coeff_add, svDenPolyZ_eval_zero, Polynomial.coeff_X_mul_zero,
    add_zero]

/-- `svDenPolyZ m` is a unit in the integer formal power series ring `ℤ⟦X⟧`. -/
theorem isUnit_svDenPolyZ (m : ℕ) : IsUnit (svDenPolyZ m : PowerSeries ℤ) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe, svDenPolyZ_eval_zero]
  exact isUnit_one

/-- `svDenPolyZ m` mapped over `ℚ` is a unit in `ℚ⟦X⟧`. -/
theorem isUnit_svDenPolyQ (m : ℕ) :
    IsUnit (((svDenPolyZ m).map (Int.castRingHom ℚ) : Polynomial ℚ) : PowerSeries ℚ) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe, Polynomial.coeff_map,
    svDenPolyZ_eval_zero, map_one]
  exact isUnit_one

/-- The degree of `svDenPolyZ m = det(I - X M_m)` is at most `2 ^ (m - 1)`. -/
theorem natDegree_svDenPolyZ_le (m : ℕ) : (svDenPolyZ m).natDegree ≤ 2 ^ (m - 1) := by
  rw [svDenPolyZ_def, svResolventPoly_eq_X_smul_add_one]
  simpa using Polynomial.natDegree_det_X_add_C_le (-svMatrixM m)
    (1 : Matrix (Fin (2 ^ (m - 1))) (Fin (2 ^ (m - 1))) ℤ)

private lemma natDegree_svResolventPoly_entry_le (m : ℕ) (i j : Fin (2 ^ (m - 1))) :
    (svResolventPoly m i j).natDegree ≤ 1 := by
  rw [svResolventPoly_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · by_cases h : i = j <;> simp [Matrix.one_apply, h]
  · exact Polynomial.natDegree_mul_le.trans (by simp [Polynomial.natDegree_X])

private lemma natDegree_adjugate_svResolventPoly_le (m : ℕ) (i j : Fin (2 ^ (m - 1))) :
    ((svResolventPoly m).adjugate i j).natDegree ≤ 2 ^ (m - 1) - 1 := by
  let N := 2 ^ (m - 1)
  rw [Matrix.adjugate_apply, Matrix.det_apply]
  refine (Polynomial.natDegree_sum_le _ _).trans (Multiset.max_le_of_forall_le _ _ ?_)
  simp only [Multiset.mem_map, Finset.mem_univ_val, true_and, forall_exists_index]
  rintro p σ rfl
  have hsign : (Equiv.Perm.sign σ • ∏ k : Fin N,
        (svResolventPoly m).updateRow j (Pi.single i 1) (σ k) k).natDegree ≤
      (∏ k : Fin N, (svResolventPoly m).updateRow j (Pi.single i 1) (σ k) k).natDegree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
    · rw [hs, one_smul]
    · rw [hs, Units.neg_smul, one_smul, Polynomial.natDegree_neg]
  refine hsign.trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  let k₀ : Fin N := σ.symm j
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
  have hk₀ : ((svResolventPoly m).updateRow j (Pi.single i 1) (σ k₀) k₀).natDegree = 0 := by
    have hσ : σ k₀ = j := σ.apply_symm_apply j
    rw [hσ, Matrix.updateRow_self, Pi.single_apply]; split_ifs <;> simp
  rw [hk₀, zero_add]
  calc ∑ x ∈ Finset.univ.erase k₀,
        ((svResolventPoly m).updateRow j (Pi.single i 1) (σ x) x).natDegree
    _ ≤ (Finset.univ.erase k₀).card • 1 := Finset.sum_le_card_nsmul _ _ 1 fun x hx ↦ by
        have hne : σ x ≠ j := fun hEq ↦ (Finset.mem_erase.mp hx).1
          (by dsimp only [k₀]; rw [← hEq, σ.symm_apply_apply])
        rw [Matrix.updateRow_ne hne]; exact natDegree_svResolventPoly_entry_le m (σ x) x
    _ = N - 1 := by
        rw [smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ,
          Fintype.card_fin]

/-- The degree of `svNumPolyZ m` is at most `2 ^ (m - 1)`. -/
theorem natDegree_svNumPolyZ_le (m : ℕ) : (svNumPolyZ m).natDegree ≤ 2 ^ (m - 1) := by
  have hN : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
  rw [svNumPolyZ_def]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le (natDegree_svDenPolyZ_le m) ?_)
  have hquad : (dotProduct ((Polynomial.C ∘ onesVec (2 ^ (m - 1))) ᵥ* (svResolventPoly m).adjugate)
      (Polynomial.C ∘ onesVec (2 ^ (m - 1)))).natDegree ≤ 2 ^ (m - 1) - 1 := by
    simp only [dotProduct, Matrix.vecMul, Function.comp_apply, onesVec_apply, map_one, one_mul,
      mul_one]
    refine (Polynomial.natDegree_sum_le _ _).trans (Multiset.max_le_of_forall_le _ _ ?_)
    simp only [Multiset.mem_map, Finset.mem_univ_val, true_and, forall_exists_index]
    rintro _ j rfl
    refine (Polynomial.natDegree_sum_le _ _).trans (Multiset.max_le_of_forall_le _ _ ?_)
    simp only [Multiset.mem_map, Finset.mem_univ_val, true_and, forall_exists_index]
    rintro _ i rfl; exact natDegree_adjugate_svResolventPoly_le m i j
  calc (Polynomial.X * dotProduct
        ((Polynomial.C ∘ onesVec (2 ^ (m - 1))) ᵥ* (svResolventPoly m).adjugate)
        (Polynomial.C ∘ onesVec (2 ^ (m - 1)))).natDegree
    _ ≤ Polynomial.X.natDegree +
        (dotProduct ((Polynomial.C ∘ onesVec (2 ^ (m - 1))) ᵥ* (svResolventPoly m).adjugate)
          (Polynomial.C ∘ onesVec (2 ^ (m - 1)))).natDegree := Polynomial.natDegree_mul_le
    _ ≤ 1 + (2 ^ (m - 1) - 1) := by rw [Polynomial.natDegree_X]; omega
    _ = 2 ^ (m - 1) := by omega

private lemma mapMatrix_coe_svResolventPoly (m : ℕ) :
    (Polynomial.coeToPowerSeries.ringHom (R := ℤ)).mapMatrix (svResolventPoly m) =
      1 - (PowerSeries.X : PowerSeries ℤ) • (svMatrixM m).map PowerSeries.C := by
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, svResolventPoly_def, Matrix.sub_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.map_apply,
    smul_eq_mul, smul_eq_mul, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_sub,
    Polynomial.coe_mul, Polynomial.coe_X, Polynomial.coe_C]
  congr 1; by_cases h : i = j <;> simp [Matrix.one_apply, h]

private lemma det_smul_inv_resolvent_eq_adjugate (m : ℕ) :
    let R := (1 : Matrix (Fin (2 ^ (m - 1))) (Fin (2 ^ (m - 1))) (PowerSeries ℤ)) -
      (PowerSeries.X : PowerSeries ℤ) • (svMatrixM m).map PowerSeries.C
    R.det • R⁻¹ = R.adjugate := by
  intro R
  calc R.det • R⁻¹
    _ = matrixGeomSeries (svMatrixM m) *
          (R.det • (1 : Matrix (Fin (2 ^ (m - 1))) (Fin (2 ^ (m - 1))) (PowerSeries ℤ))) := by
        rw [inv_one_sub_X_smul_map_C, Matrix.mul_smul, Matrix.mul_one]
    _ = matrixGeomSeries (svMatrixM m) * (R * R.adjugate) := by rw [Matrix.mul_adjugate]
    _ = (matrixGeomSeries (svMatrixM m) * R) * R.adjugate := by rw [← Matrix.mul_assoc]
    _ = R.adjugate := by rw [matrixGeomSeries_mul_one_sub_X_smul_map_C, Matrix.one_mul]

/-- Universal polynomial-series identity `(svDenPolyZ m : PowerSeries ℤ) * svSeriesZ m =
(svNumPolyZ m : PowerSeries ℤ)` over `ℤ⟦X⟧`. -/
theorem svDenPolyZ_mul_svSeriesZ (m : ℕ) :
    (svDenPolyZ m : PowerSeries ℤ) * svSeriesZ m = (svNumPolyZ m : PowerSeries ℤ) := by
  let R := (1 : Matrix (Fin (2 ^ (m - 1))) (Fin (2 ^ (m - 1))) (PowerSeries ℤ)) -
    (PowerSeries.X : PowerSeries ℤ) • (svMatrixM m).map PowerSeries.C
  have hdet : (svDenPolyZ m : PowerSeries ℤ) = R.det := by
    rw [svDenPolyZ_def, ← Polynomial.coeToPowerSeries.ringHom_apply, RingHom.map_det,
      mapMatrix_coe_svResolventPoly]
  have hadj : (Polynomial.coeToPowerSeries.ringHom (R := ℤ)).mapMatrix
      (svResolventPoly m).adjugate = R.adjugate := by
    rw [RingHom.map_adjugate, mapMatrix_coe_svResolventPoly]
  have hquad_coe :
      ((dotProduct ((Polynomial.C ∘ onesVec (2 ^ (m - 1))) ᵥ* (svResolventPoly m).adjugate)
          (Polynomial.C ∘ onesVec (2 ^ (m - 1))) : Polynomial ℤ) : PowerSeries ℤ) =
        dotProduct ((PowerSeries.C ∘ onesVec (2 ^ (m - 1))) ᵥ* R.adjugate)
          (PowerSeries.C ∘ onesVec (2 ^ (m - 1))) := by
    simp only [dotProduct, Matrix.vecMul, Function.comp_apply, onesVec_apply, map_one, one_mul,
      mul_one, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    simpa [RingHom.mapMatrix_apply, Matrix.map_apply] using congrArg (fun M ↦ M i j) hadj
  rw [svSeriesZ_eq_one_add_resolvent, mul_add, mul_one, svNumPolyZ_def, Polynomial.coe_add,
    Polynomial.coe_mul, Polynomial.coe_X, hquad_coe]
  congr 1; rw [hdet, ← mul_assoc, mul_comm R.det PowerSeries.X, mul_assoc]; congr 1
  calc R.det * dotProduct ((PowerSeries.C ∘ onesVec (2 ^ (m - 1))) ᵥ* R⁻¹)
        (PowerSeries.C ∘ onesVec (2 ^ (m - 1)))
    _ = dotProduct (R.det • ((PowerSeries.C ∘ onesVec (2 ^ (m - 1))) ᵥ* R⁻¹))
        (PowerSeries.C ∘ onesVec (2 ^ (m - 1))) := by rw [smul_dotProduct, smul_eq_mul]
    _ = dotProduct ((PowerSeries.C ∘ onesVec (2 ^ (m - 1))) ᵥ* (R.det • R⁻¹))
        (PowerSeries.C ∘ onesVec (2 ^ (m - 1))) := by rw [Matrix.vecMul_smul]
    _ = dotProduct ((PowerSeries.C ∘ onesVec (2 ^ (m - 1))) ᵥ* R.adjugate)
        (PowerSeries.C ∘ onesVec (2 ^ (m - 1))) := by rw [det_smul_inv_resolvent_eq_adjugate]

/-- For every fixed height `1 ≤ m`, multiplying `tilingSeriesZ m` by the integer polynomial
`svDenPolyZ m = det(I - X M_m)` yields the integer polynomial `svNumPolyZ m`. -/
theorem svDenPolyZ_mul_tilingSeriesZ {m : ℕ} (hm : 1 ≤ m) :
    (svDenPolyZ m : PowerSeries ℤ) * tilingSeriesZ m = (svNumPolyZ m : PowerSeries ℤ) := by
  rw [tilingSeriesZ_eq_svSeriesZ hm, svDenPolyZ_mul_svSeriesZ]

/-- Universal rationality of `tilingSeries m` in `ℚ⟦X⟧` for every fixed height `1 ≤ m`:
`F_m(X) = svNumPolyZ_m(X) / svDenPolyZ_m(X)`. -/
theorem tilingSeries_eq_svNum_div_svDen {m : ℕ} (hm : 1 ≤ m) :
    tilingSeries m =
      ((svNumPolyZ m).map (Int.castRingHom ℚ) : PowerSeries ℚ) *
        (((svDenPolyZ m).map (Int.castRingHom ℚ) : PowerSeries ℚ))⁻¹ := by
  have hmul : (((svDenPolyZ m).map (Int.castRingHom ℚ) : Polynomial ℚ) : PowerSeries ℚ) *
      tilingSeries m =
      (((svNumPolyZ m).map (Int.castRingHom ℚ) : Polynomial ℚ) : PowerSeries ℚ) := by
    have hZ := congrArg (PowerSeries.map (Int.castRingHom ℚ)) (svDenPolyZ_mul_tilingSeriesZ hm)
    rwa [map_mul, ← tilingSeries_eq_map_tilingSeriesZ, ← Polynomial.polynomial_map_coe,
      ← Polynomial.polynomial_map_coe] at hZ
  have h0 : PowerSeries.constantCoeff
      (((svDenPolyZ m).map (Int.castRingHom ℚ) : Polynomial ℚ) : PowerSeries ℚ) ≠ 0 := by
    rw [Polynomial.constantCoeff_coe, Polynomial.coeff_map, svDenPolyZ_eval_zero, map_one]
    exact one_ne_zero
  exact (PowerSeries.eq_mul_inv_iff_mul_eq h0).mpr (by rw [mul_comm]; exact hmul)

/-- Explicit denominator `svDenPolyZ 1 = 1 - 2 X` at height `m = 1`. -/
@[simp]
theorem svDenPolyZ_one : svDenPolyZ 1 = 1 - 2 * Polynomial.X := by
  rw [svDenPolyZ_def, Matrix.det_fin_one, svResolventPoly_def, Matrix.sub_apply,
    Matrix.one_apply_eq, Matrix.smul_apply, Matrix.map_apply, svMatrixM_one, smul_eq_mul]
  simp only [map_ofNat]; ring

/-- Explicit numerator `svNumPolyZ 1 = 1 - X` at height `m = 1`. -/
@[simp]
theorem svNumPolyZ_one : svNumPolyZ 1 = 1 - Polynomial.X := by
  rw [svNumPolyZ_def, svDenPolyZ_one, Matrix.adjugate_fin_one]
  simp only [dotProduct, Matrix.vecMul, Function.comp_apply, onesVec_apply, map_one, one_mul,
    mul_one]
  have h1 : (∑ x : Fin 1, ∑ y : Fin 1, (1 : Matrix (Fin 1) (Fin 1) (Polynomial ℤ)) y x) = 1 := by
    simp
  change 1 - 2 * Polynomial.X +
      Polynomial.X * (∑ x : Fin 1, ∑ y : Fin 1, (1 : Matrix (Fin 1) (Fin 1) (Polynomial ℤ)) y x) =
    1 - Polynomial.X
  rw [h1]; ring

/-- Polynomial-series identity `(1 - 2 X) · F_1(X) = 1 - X` over `ℤ⟦X⟧`. -/
theorem one_sub_two_X_mul_tilingSeriesZ_one :
    (1 - 2 * PowerSeries.X : PowerSeries ℤ) * tilingSeriesZ 1 = 1 - PowerSeries.X := by
  have h := svDenPolyZ_mul_tilingSeriesZ (m := 1) le_rfl
  have h2 : ((2 : Polynomial ℤ) : PowerSeries ℤ) = 2 := by
    rw [← map_ofNat Polynomial.C 2, Polynomial.coe_C, map_ofNat]
  rwa [svDenPolyZ_one, svNumPolyZ_one, Polynomial.coe_sub, Polynomial.coe_sub, Polynomial.coe_mul,
    Polynomial.coe_one, Polynomial.coe_X, h2] at h

/-- Polynomial-series identity `(1 - 2 X) · F_1(X) = 1 - X` over `ℚ⟦X⟧`. -/
theorem one_sub_two_X_mul_tilingSeries_one :
    (1 - 2 * PowerSeries.X : PowerSeries ℚ) * tilingSeries 1 = 1 - PowerSeries.X := by
  have h := congrArg (PowerSeries.map (Int.castRingHom ℚ)) one_sub_two_X_mul_tilingSeriesZ_one
  rw [map_mul, ← tilingSeries_eq_map_tilingSeriesZ] at h
  simpa [map_ofNat] using h

/-- Explicit rational generating function `F_1(X) = (1 - X) / (1 - 2 X)` over `ℚ⟦X⟧`. -/
theorem tilingSeries_one_eq :
    tilingSeries 1 =
      (1 - PowerSeries.X : PowerSeries ℚ) * (1 - 2 * PowerSeries.X : PowerSeries ℚ)⁻¹ := by
  have h0 : PowerSeries.constantCoeff (1 - 2 * PowerSeries.X : PowerSeries ℚ) ≠ 0 := by simp
  exact (PowerSeries.eq_mul_inv_iff_mul_eq h0).mpr
    (by rw [mul_comm]; exact one_sub_two_X_mul_tilingSeries_one)

/-- Polynomial-series identity `(7 X ^ 2 - 6 X + 1) · F_2(X) = 3 X ^ 2 - 4 X + 1` for geometric
grid tilings. -/
theorem denPoly2_mul_tilingSeries :
    (denPoly2 : PowerSeries ℚ) * tilingSeries 2 = (numPoly2 : PowerSeries ℚ) := by
  rw [tilingSeries_eq_svSeries (by omega), denPoly2_mul_svSeries]

/-- Explicit reduced rational generating function
`F_2(X) = (3 X ^ 2 - 4 X + 1) / (7 X ^ 2 - 6 X + 1)` for `tilingSeries 2`. -/
theorem tilingSeries_two_eq :
    tilingSeries 2 = (numPoly2 : PowerSeries ℚ) * (denPoly2 : PowerSeries ℚ)⁻¹ := by
  rw [tilingSeries_eq_svSeries (by omega), svSeries_two_eq]

/-- Polynomial-series identity
`(51 X ^ 3 - 55 X ^ 2 + 15 X - 1) · F_3(X) = 19 X ^ 3 - 29 X ^ 2 + 11 X - 1` for geometric grid
tilings. -/
theorem denPoly3_mul_tilingSeries :
    (denPoly3 : PowerSeries ℚ) * tilingSeries 3 = (numPoly3 : PowerSeries ℚ) := by
  rw [tilingSeries_eq_svSeries (by omega), denPoly3_mul_svSeries]

/-- Explicit reduced rational generating function
`F_3(X) = (19 X ^ 3 - 29 X ^ 2 + 11 X - 1) / (51 X ^ 3 - 55 X ^ 2 + 15 X - 1)` for
`tilingSeries 3`. -/
theorem tilingSeries_three_eq :
    tilingSeries 3 = (numPoly3 : PowerSeries ℚ) * (denPoly3 : PowerSeries ℚ)⁻¹ := by
  rw [tilingSeries_eq_svSeries (by omega), svSeries_three_eq]

/-- Polynomial-series identity `denPoly4 · F_4(X) = numPoly4` for geometric grid tilings. -/
theorem denPoly4_mul_tilingSeries :
    (denPoly4 : PowerSeries ℚ) * tilingSeries 4 = (numPoly4 : PowerSeries ℚ) := by
  rw [tilingSeries_eq_svSeries (by omega), denPoly4_mul_svSeries]

/-- Explicit reduced rational generating function `F_4(X) = numPoly4 / denPoly4` for
`tilingSeries 4`. -/
theorem tilingSeries_four_eq :
    tilingSeries 4 = (numPoly4 : PowerSeries ℚ) * (denPoly4 : PowerSeries ℚ)⁻¹ := by
  rw [tilingSeries_eq_svSeries (by omega), svSeries_four_eq]

/-- Polynomial-series identity `D_5(X) · F_5(X) = N_5(X)` for geometric grid tilings. -/
theorem denPoly5_mul_tilingSeries :
    (denPoly5 : PowerSeries ℚ) * tilingSeries 5 = (numPoly5 : PowerSeries ℚ) := by
  rw [tilingSeries_eq_svSeries (by omega), denPoly5_mul_svSeries]

/-- Explicit reduced rational generating function `F_5(X) = N_5(X) / D_5(X)` for
`tilingSeries 5`. -/
theorem tilingSeries_five_eq :
    tilingSeries 5 = (numPoly5 : PowerSeries ℚ) * (denPoly5 : PowerSeries ℚ)⁻¹ := by
  rw [tilingSeries_eq_svSeries (by omega), svSeries_five_eq]

end UniversalRationality

/-! ### Part 5: C-Finite Linear Recurrences for `tilingCount` -/

section CFiniteRecurrences

private lemma coeff_poly_mul_shift {R : Type*} [CommRing R] (P : Polynomial R)
    (f : PowerSeries R) (D n : ℕ) (hdeg : P.natDegree ≤ D) :
    PowerSeries.coeff (n + D) ((P : PowerSeries R) * f) =
      ∑ k ∈ Finset.range (D + 1), P.coeff k * PowerSeries.coeff (n + (D - k)) f := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [← Finset.sum_subset (Finset.range_mono (by omega : D + 1 ≤ n + D + 1))]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hidx : n + D - k = n + (D - k) := by omega
    rw [Polynomial.coeff_coe, hidx]
  · intro k _ hk_not
    have hk_gt : D < k := by simp only [Finset.mem_range, not_lt] at hk_not; omega
    rw [Polynomial.coeff_coe,
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hk_gt), zero_mul]

/-- General C-finite linear recurrence of order at most `2 ^ (m - 1)` for `tilingCount m` (`1 ≤ m`,
`1 ≤ n`): the sequence `n ↦ a(m, n)` satisfies the constant-coefficient linear recurrence whose
characteristic coefficients are `(svDenPolyZ m).coeff k`. -/
theorem tilingCount_cfinite_recurrence {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (tilingCount m (n + 2 ^ (m - 1)) : ℤ) =
      - ∑ k ∈ Finset.Icc 1 (2 ^ (m - 1)),
          (svDenPolyZ m).coeff k * (tilingCount m (n + 2 ^ (m - 1) - k) : ℤ) := by
  have hpos : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
  have hlt : (svNumPolyZ m).natDegree < n + 2 ^ (m - 1) :=
    lt_of_le_of_lt (natDegree_svNumPolyZ_le m) (by omega)
  have hcoeff := congrArg (PowerSeries.coeff (n + 2 ^ (m - 1))) (svDenPolyZ_mul_tilingSeriesZ hm)
  rw [coeff_poly_mul_shift (svDenPolyZ m) (tilingSeriesZ m) (2 ^ (m - 1)) n
    (natDegree_svDenPolyZ_le m), Polynomial.coeff_coe,
    Polynomial.coeff_eq_zero_of_natDegree_lt hlt] at hcoeff
  have hrange : Finset.range (2 ^ (m - 1) + 1) = insert 0 (Finset.Icc 1 (2 ^ (m - 1))) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp), svDenPolyZ_eval_zero, one_mul, Nat.sub_zero,
    coeff_tilingSeriesZ] at hcoeff
  have hsum_eq : ∑ k ∈ Finset.Icc 1 (2 ^ (m - 1)),
        (svDenPolyZ m).coeff k * PowerSeries.coeff (n + (2 ^ (m - 1) - k)) (tilingSeriesZ m) =
      ∑ k ∈ Finset.Icc 1 (2 ^ (m - 1)),
        (svDenPolyZ m).coeff k * (tilingCount m (n + 2 ^ (m - 1) - k) : ℤ) :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hk_le : k ≤ 2 ^ (m - 1) := (Finset.mem_Icc.mp hk).2
      have hidx : n + (2 ^ (m - 1) - k) = n + 2 ^ (m - 1) - k := by omega
      rw [coeff_tilingSeriesZ, hidx]
  rw [hsum_eq] at hcoeff; linarith

/-- First-order C-finite recurrence `a(1, n + 1) = 2 · a(1, n)` for `1 ≤ n`. -/
theorem tilingCount_one_recurrence {n : ℕ} (hn : 1 ≤ n) :
    tilingCount 1 (n + 1) = 2 * tilingCount 1 n := by
  rw [tilingCount_one_left (by omega), tilingCount_one_left hn]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn; simp [pow_succ']

/-- Second-order C-finite linear recurrence `a(2, n + 2) = 6 a(2, n + 1) - 7 a(2, n)` for
`1 ≤ n`. -/
theorem tilingCount_two_recurrence {n : ℕ} (hn : 1 ≤ n) :
    (tilingCount 2 (n + 2) : ℤ) = 6 * tilingCount 2 (n + 1) - 7 * tilingCount 2 n := by
  have h := congrArg (PowerSeries.coeff (n + 2)) denPoly2_mul_tilingSeries
  have hden : denPoly2.natDegree ≤ 2 := by rw [denPoly2_def]; compute_degree!
  have hnum : numPoly2.natDegree ≤ 2 := by rw [numPoly2_def]; compute_degree!
  rw [coeff_poly_mul_shift denPoly2 _ 2 n hden, Polynomial.coeff_coe,
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : numPoly2.natDegree < n + 2)] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_tilingSeries] at h
  rw [denPoly2_def] at h; norm_num [Polynomial.coeff_X, Polynomial.coeff_one] at h
  exact Int.cast_injective (α := ℚ) (by push_cast; linarith)

/-- Third-order C-finite linear recurrence
`a(3, n + 3) = 15 a(3, n + 2) - 55 a(3, n + 1) + 51 a(3, n)` for `1 ≤ n`. -/
theorem tilingCount_three_recurrence {n : ℕ} (hn : 1 ≤ n) :
    (tilingCount 3 (n + 3) : ℤ) =
      15 * tilingCount 3 (n + 2) - 55 * tilingCount 3 (n + 1) + 51 * tilingCount 3 n := by
  have h := congrArg (PowerSeries.coeff (n + 3)) denPoly3_mul_tilingSeries
  have hden : denPoly3.natDegree ≤ 3 := by rw [denPoly3_def]; compute_degree!
  have hnum : numPoly3.natDegree ≤ 3 := by rw [numPoly3_def]; compute_degree!
  rw [coeff_poly_mul_shift denPoly3 _ 3 n hden, Polynomial.coeff_coe,
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : numPoly3.natDegree < n + 3)] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_tilingSeries] at h
  rw [denPoly3_def] at h; norm_num [Polynomial.coeff_X, Polynomial.coeff_one] at h
  exact Int.cast_injective (α := ℚ) (by push_cast; linarith)

/-- Sixth-order C-finite linear recurrence for `a(4, n + 6)` (`1 ≤ n`). -/
theorem tilingCount_four_recurrence {n : ℕ} (hn : 1 ≤ n) :
    (tilingCount 4 (n + 6) : ℤ) =
      44 * tilingCount 4 (n + 5) - 645 * tilingCount 4 (n + 4) +
        4280 * tilingCount 4 (n + 3) - 13840 * tilingCount 4 (n + 2) +
        20980 * tilingCount 4 (n + 1) - 11680 * tilingCount 4 n := by
  have h := congrArg (PowerSeries.coeff (n + 6)) denPoly4_mul_tilingSeries
  have hden : denPoly4.natDegree ≤ 6 := by rw [denPoly4_def]; compute_degree!
  have hnum : numPoly4.natDegree ≤ 6 := by rw [numPoly4_def]; compute_degree!
  rw [coeff_poly_mul_shift denPoly4 _ 6 n hden, Polynomial.coeff_coe,
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : numPoly4.natDegree < n + 6)] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_tilingSeries] at h
  rw [denPoly4_def] at h; norm_num [Polynomial.coeff_X, Polynomial.coeff_one] at h
  exact Int.cast_injective (α := ℚ) (by push_cast; linarith)

/-- Tenth-order C-finite linear recurrence for `a(5, n + 10)` (`1 ≤ n`). -/
theorem tilingCount_five_recurrence {n : ℕ} (hn : 1 ≤ n) :
    (tilingCount 5 (n + 10) : ℤ) =
      116 * tilingCount 5 (n + 9) - 4975 * tilingCount 5 (n + 8) +
        109292 * tilingCount 5 (n + 7) - 1395665 * tilingCount 5 (n + 6) +
        11002298 * tilingCount 5 (n + 5) - 54776249 * tilingCount 5 (n + 4) +
        170972730 * tilingCount 5 (n + 3) - 320708934 * tilingCount 5 (n + 2) +
        326041524 * tilingCount 5 (n + 1) - 135762480 * tilingCount 5 n := by
  have h := congrArg (PowerSeries.coeff (n + 10)) denPoly5_mul_tilingSeries
  have hden : denPoly5.natDegree ≤ 10 := by rw [denPoly5_def]; compute_degree!
  have hnum : numPoly5.natDegree ≤ 10 := by rw [numPoly5_def]; compute_degree!
  rw [coeff_poly_mul_shift denPoly5 _ 10 n hden, Polynomial.coeff_coe,
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : numPoly5.natDegree < n + 10)] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_tilingSeries] at h
  rw [denPoly5_def] at h; norm_num [Polynomial.coeff_X, Polynomial.coeff_one] at h
  exact Int.cast_injective (α := ℚ) (by push_cast; linarith)

end CFiniteRecurrences

end Papers.arxiv_2606_05439
