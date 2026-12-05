module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael J. Collins, "Computing with
   Continued Logarithms", arXiv:2602.07245, https://arxiv.org/abs/2602.07245. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2602_07245.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bihomographic Matrix Transformations and Continued Logarithm Arithmetic

Formalization of Section 2 (`sec:arithAlg`) and the `prod_{-1}` operator of Section 3.3 of
Michael J. Collins, *Computing with Continued Logarithms* (`arXiv:2602.07245`, 2026):
- Bihomographic rational expressions `M(x, y) = (a x y + b x + c y + d) / (e x y + f x + g y + h)`
  represented as `2 × 4` matrices `Matrix (Fin 2) (Fin 4) R` (`eq:bihomographic`).
- Output-production matrix operators `prod₀`, `prod₁`, and `prodNeg₁` (`prod_{-1}`).
- Input-consumption matrix operators `conX₀`, `conX₁`, `conY₀`, `conY₁`, and terminal substitutions
  `termX₁`, `termX₂`, `termY₁`, `termY₂` to `2 × 2` homographic matrices.
- Standard arithmetic initial matrices (`+`, `×`, `-`, `/`), the worked first digit of `π / e`,
  corner extrema bounds on `[x₀, x₁] × [y₀, y₁]`, and boundary stalling when `M(x, y) = 2`.

## Source correspondence
- Section 2 (`eq:bihomographic`): `bihomMat`, `bihomNum`, `bihomDen`, `bihomEval`, `bihomEvalZ`,
  `prod₀`, `prod₁`, `conX₀`, `conX₁`, `conY₀`, `conY₁`, `termX₁`, `termX₂`, `termY₁`, `termY₂`,
  `addMatrix`, `mulMatrix`, `subMatrix`, `divMatrix`, `pi_div_e_first_step`,
  `bihomEval_mem_corners`, `bihomEval_boundary_stall`.
- Section 3.3: `prodNeg₁`, `bihomEval_prodNeg₁`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2602_07245

/-! ### Bihomographic and Homographic Matrices (`eq:bihomographic`) -/

/-- Constructs a `2 × 4` bihomographic matrix `((a, b, c, d), (e, f, g, h))`. -/
def bihomMat {R : Type*} (a b c d e f g h : R) : Matrix (Fin 2) (Fin 4) R :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 0, 2 => c
    | 0, 3 => d
    | 1, 0 => e
    | 1, 1 => f
    | 1, 2 => g
    | 1, 3 => h

theorem bihomMat_def {R : Type*} (a b c d e f g h : R) :
    bihomMat a b c d e f g h =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => a
        | 0, 1 => b
        | 0, 2 => c
        | 0, 3 => d
        | 1, 0 => e
        | 1, 1 => f
        | 1, 2 => g
        | 1, 3 => h := rfl

/-- Constructs a `2 × 2` homographic matrix `((p, q), (r, s))`. -/
def homogMat {R : Type*} (p q r s : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => p
    | 0, 1 => q
    | 1, 0 => r
    | 1, 1 => s

/-- Numerator `a x y + b x + c y + d` of a `2 × 4` bihomographic matrix `M`. -/
def bihomNum (M : Matrix (Fin 2) (Fin 4) ℝ) (x y : ℝ) : ℝ :=
  M 0 0 * x * y + M 0 1 * x + M 0 2 * y + M 0 3

theorem bihomNum_def (M : Matrix (Fin 2) (Fin 4) ℝ) (x y : ℝ) :
    bihomNum M x y = M 0 0 * x * y + M 0 1 * x + M 0 2 * y + M 0 3 := rfl

/-- Denominator `e x y + f x + g y + h` of a `2 × 4` bihomographic matrix `M`. -/
def bihomDen (M : Matrix (Fin 2) (Fin 4) ℝ) (x y : ℝ) : ℝ :=
  M 1 0 * x * y + M 1 1 * x + M 1 2 * y + M 1 3

theorem bihomDen_def (M : Matrix (Fin 2) (Fin 4) ℝ) (x y : ℝ) :
    bihomDen M x y = M 1 0 * x * y + M 1 1 * x + M 1 2 * y + M 1 3 := rfl

/-- Evaluation `M(x, y) = (a x y + b x + c y + d) / (e x y + f x + g y + h)` of a real `2 × 4`
bihomographic matrix (`eq:bihomographic`). -/
noncomputable def bihomEval (M : Matrix (Fin 2) (Fin 4) ℝ) (x y : ℝ) : ℝ :=
  bihomNum M x y / bihomDen M x y

theorem bihomEval_def (M : Matrix (Fin 2) (Fin 4) ℝ) (x y : ℝ) :
    bihomEval M x y = bihomNum M x y / bihomDen M x y := rfl

/-- Evaluation of an integer `2 × 4` bihomographic matrix at real inputs `(x, y)`. -/
noncomputable def bihomEvalZ (M : Matrix (Fin 2) (Fin 4) ℤ) (x y : ℝ) : ℝ :=
  bihomEval (M.map (Int.cast : ℤ → ℝ)) x y

theorem bihomEvalZ_def (M : Matrix (Fin 2) (Fin 4) ℤ) (x y : ℝ) :
    bihomEvalZ M x y = bihomEval (M.map (Int.cast : ℤ → ℝ)) x y := rfl

/-- Evaluation `(p z + q) / (r z + s)` of a real `2 × 2` homographic matrix. -/
noncomputable def homogEval (H : Matrix (Fin 2) (Fin 2) ℝ) (z : ℝ) : ℝ :=
  (H 0 0 * z + H 0 1) / (H 1 0 * z + H 1 1)

@[simp]
theorem bihomEval_bihomMat (a b c d e f g h x y : ℝ) :
    bihomEval (bihomMat a b c d e f g h) x y =
      (a * x * y + b * x + c * y + d) / (e * x * y + f * x + g * y + h) := by
  simp [bihomEval, bihomNum, bihomDen, bihomMat]

@[simp]
theorem bihomEvalZ_bihomMat (a b c d e f g h : ℤ) (x y : ℝ) :
    bihomEvalZ (bihomMat a b c d e f g h) x y =
      ((a : ℝ) * x * y + (b : ℝ) * x + (c : ℝ) * y + (d : ℝ)) /
        ((e : ℝ) * x * y + (f : ℝ) * x + (g : ℝ) * y + (h : ℝ)) := by
  simp [bihomEvalZ, bihomEval, bihomNum, bihomDen, bihomMat]

/-! ### Produce-Output Matrix Operators (`prod₀`, `prod₁`, `prod_{-1}`) -/

/-- Matrix operator `prod₀` emitting output bit `0` (`M ↦ (M - 1)⁻¹`). -/
def prod₀ {R : Type*} [Sub R] (M : Matrix (Fin 2) (Fin 4) R) : Matrix (Fin 2) (Fin 4) R :=
  bihomMat (M 1 0) (M 1 1) (M 1 2) (M 1 3)
    (M 0 0 - M 1 0) (M 0 1 - M 1 1) (M 0 2 - M 1 2) (M 0 3 - M 1 3)

/-- Matrix operator `prod₁` emitting output bit `1` (`M ↦ M / 2`). -/
def prod₁ {R : Type*} [Mul R] [OfNat R 2] (M : Matrix (Fin 2) (Fin 4) R) :
    Matrix (Fin 2) (Fin 4) R :=
  bihomMat (M 0 0) (M 0 1) (M 0 2) (M 0 3)
    (2 * M 1 0) (2 * M 1 1) (2 * M 1 2) (2 * M 1 3)

/-- Matrix operator `prod_{-1}` emitting impatient output `-1` (`M ↦ M⁻¹`). -/
def prodNeg₁ {R : Type*} (M : Matrix (Fin 2) (Fin 4) R) : Matrix (Fin 2) (Fin 4) R :=
  bihomMat (M 1 0) (M 1 1) (M 1 2) (M 1 3) (M 0 0) (M 0 1) (M 0 2) (M 0 3)

/-- Dispatches `prod₀` on `b = 0` and `prod₁` on `b = 1`. -/
def prodBit {R : Type*} [Sub R] [Mul R] [OfNat R 2] (b : Fin 2)
    (M : Matrix (Fin 2) (Fin 4) R) : Matrix (Fin 2) (Fin 4) R :=
  if b = 1 then prod₁ M else prod₀ M

@[simp]
theorem map_prod₀_int (M : Matrix (Fin 2) (Fin 4) ℤ) :
    (prod₀ M).map (Int.cast : ℤ → ℝ) = prod₀ (M.map (Int.cast : ℤ → ℝ)) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [prod₀, bihomMat]

@[simp]
theorem map_prod₁_int (M : Matrix (Fin 2) (Fin 4) ℤ) :
    (prod₁ M).map (Int.cast : ℤ → ℝ) = prod₁ (M.map (Int.cast : ℤ → ℝ)) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [prod₁, bihomMat]

@[simp]
theorem map_prodNeg₁_int (M : Matrix (Fin 2) (Fin 4) ℤ) :
    (prodNeg₁ M).map (Int.cast : ℤ → ℝ) = prodNeg₁ (M.map (Int.cast : ℤ → ℝ)) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [prodNeg₁, bihomMat]

@[simp]
theorem map_iterate_prod₁_int (m : ℕ) (M : Matrix (Fin 2) (Fin 4) ℤ) :
    (prod₁^[m] M).map (Int.cast : ℤ → ℝ) = prod₁^[m] (M.map (Int.cast : ℤ → ℝ)) := by
  induction m generalizing M with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply, map_prod₁_int]

/-- Algebraic correctness of `prod₀`: `(prod₀ M)(x, y) = (M(x, y) - 1)⁻¹` whenever
`bihomDen M x y ≠ 0` and `bihomEval M x y ≠ 1`. -/
theorem bihomEval_prod₀ (M : Matrix (Fin 2) (Fin 4) ℝ) {x y : ℝ}
    (hden : bihomDen M x y ≠ 0) (hne1 : bihomEval M x y ≠ 1) :
    bihomEval (prod₀ M) x y = (bihomEval M x y - 1)⁻¹ := by
  have hden_prod : bihomDen (prod₀ M) x y ≠ 0 := by
    intro h0
    have hsub : bihomNum M x y - bihomDen M x y = 0 := by
      simp only [prod₀, bihomNum, bihomDen, bihomMat, Matrix.of_apply] at h0 ⊢
      linarith
    apply hne1
    simp only [bihomEval, sub_eq_zero.mp hsub, div_self hden]
  have hden' : M 1 0 * x * y + M 1 1 * x + M 1 2 * y + M 1 3 ≠ 0 := hden
  simp only [bihomEval, prod₀, bihomNum, bihomDen, bihomMat, Matrix.of_apply] at hden_prod ⊢
  rw [div_sub_one hden', inv_div]
  congr 1
  ring

/-- Algebraic correctness of `prod₁`: `(prod₁ M)(x, y) = M(x, y) / 2`. -/
theorem bihomEval_prod₁ (M : Matrix (Fin 2) (Fin 4) ℝ) (x y : ℝ) :
    bihomEval (prod₁ M) x y = bihomEval M x y / 2 := by
  simp only [bihomEval, prod₁, bihomNum, bihomDen, bihomMat, Matrix.of_apply]
  have hfactor :
      2 * M 1 0 * x * y + 2 * M 1 1 * x + 2 * M 1 2 * y + 2 * M 1 3 =
        (M 1 0 * x * y + M 1 1 * x + M 1 2 * y + M 1 3) * 2 := by ring
  rw [hfactor, div_div]

/-- Iterated `prod₁`: `(prod₁^[k] M)(x, y) = M(x, y) / 2 ^ k`. -/
theorem bihomEval_iterate_prod₁ (M : Matrix (Fin 2) (Fin 4) ℝ) (x y : ℝ) (k : ℕ) :
    bihomEval (prod₁^[k] M) x y = bihomEval M x y / (2 : ℝ) ^ k := by
  induction k generalizing M with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, bihomEval_prod₁, div_div, pow_succ']

/-- Algebraic correctness of `prodNeg₁`: `(prodNeg₁ M)(x, y) = (M(x, y))⁻¹`. -/
theorem bihomEval_prodNeg₁ (M : Matrix (Fin 2) (Fin 4) ℝ) (x y : ℝ) :
    bihomEval (prodNeg₁ M) x y = (bihomEval M x y)⁻¹ := by
  simp only [bihomEval, prodNeg₁, bihomNum, bihomDen, bihomMat, Matrix.of_apply, inv_div]

/-- Denominator of `prodNeg₁ M` equals the numerator of `M`. -/
theorem bihomDen_prodNeg₁ (M : Matrix (Fin 2) (Fin 4) ℝ) (x y : ℝ) :
    bihomDen (prodNeg₁ M) x y = bihomNum M x y := by
  simp only [bihomDen, bihomNum, prodNeg₁, bihomMat, Matrix.of_apply]

/-! ### Consume-Input Matrix Operators (`con_{x,0}`, `con_{x,1}`, `con_{y,0}`, `con_{y,1}`) -/

/-- Consumes input bit `0` from `x` (`x ← 1 + 1 / x`). -/
def conX₀ {R : Type*} [Add R] (M : Matrix (Fin 2) (Fin 4) R) : Matrix (Fin 2) (Fin 4) R :=
  bihomMat (M 0 0 + M 0 2) (M 0 1 + M 0 3) (M 0 0) (M 0 1)
    (M 1 0 + M 1 2) (M 1 1 + M 1 3) (M 1 0) (M 1 1)

/-- Consumes input bit `1` from `x` (`x ← 2 x`). -/
def conX₁ {R : Type*} [Mul R] [OfNat R 2] (M : Matrix (Fin 2) (Fin 4) R) :
    Matrix (Fin 2) (Fin 4) R :=
  bihomMat (2 * M 0 0) (2 * M 0 1) (M 0 2) (M 0 3)
    (2 * M 1 0) (2 * M 1 1) (M 1 2) (M 1 3)

/-- Consumes input bit `0` from `y` (`y ← 1 + 1 / y`). -/
def conY₀ {R : Type*} [Add R] (M : Matrix (Fin 2) (Fin 4) R) : Matrix (Fin 2) (Fin 4) R :=
  bihomMat (M 0 0 + M 0 1) (M 0 0) (M 0 2 + M 0 3) (M 0 2)
    (M 1 0 + M 1 1) (M 1 0) (M 1 2 + M 1 3) (M 1 2)

/-- Consumes input bit `1` from `y` (`y ← 2 y`). -/
def conY₁ {R : Type*} [Mul R] [OfNat R 2] (M : Matrix (Fin 2) (Fin 4) R) :
    Matrix (Fin 2) (Fin 4) R :=
  bihomMat (2 * M 0 0) (M 0 1) (2 * M 0 2) (M 0 3)
    (2 * M 1 0) (M 1 1) (2 * M 1 2) (M 1 3)

/-- Correctness of `conX₀`: `(conX₀ M)(x, y) = M(1 + x⁻¹, y)` for `x ≠ 0`. -/
theorem bihomEval_conX₀ (M : Matrix (Fin 2) (Fin 4) ℝ) {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    bihomEval (conX₀ M) x y = bihomEval M (1 + x⁻¹) y := by
  simp only [bihomEval, conX₀, bihomNum, bihomDen, bihomMat, Matrix.of_apply]
  have hnum :
      (M 0 0 + M 0 2) * x * y + (M 0 1 + M 0 3) * x + M 0 0 * y + M 0 1 =
        (M 0 0 * (1 + x⁻¹) * y + M 0 1 * (1 + x⁻¹) + M 0 2 * y + M 0 3) * x := by
    field_simp [hx]; ring
  have hden :
      (M 1 0 + M 1 2) * x * y + (M 1 1 + M 1 3) * x + M 1 0 * y + M 1 1 =
        (M 1 0 * (1 + x⁻¹) * y + M 1 1 * (1 + x⁻¹) + M 1 2 * y + M 1 3) * x := by
    field_simp [hx]; ring
  rw [hnum, hden, mul_div_mul_right _ _ hx]

/-- Correctness of `conX₁`: `(conX₁ M)(x, y) = M(2 x, y)`. -/
theorem bihomEval_conX₁ (M : Matrix (Fin 2) (Fin 4) ℝ) (x y : ℝ) :
    bihomEval (conX₁ M) x y = bihomEval M (2 * x) y := by
  simp only [bihomEval, conX₁, bihomNum, bihomDen, bihomMat, Matrix.of_apply]
  congr 1 <;> ring

/-- Correctness of `conY₀`: `(conY₀ M)(x, y) = M(x, 1 + y⁻¹)` for `y ≠ 0`. -/
theorem bihomEval_conY₀ (M : Matrix (Fin 2) (Fin 4) ℝ) (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    bihomEval (conY₀ M) x y = bihomEval M x (1 + y⁻¹) := by
  simp only [bihomEval, conY₀, bihomNum, bihomDen, bihomMat, Matrix.of_apply]
  have hnum :
      (M 0 0 + M 0 1) * x * y + M 0 0 * x + (M 0 2 + M 0 3) * y + M 0 2 =
        (M 0 0 * x * (1 + y⁻¹) + M 0 1 * x + M 0 2 * (1 + y⁻¹) + M 0 3) * y := by
    field_simp [hy]; ring
  have hden :
      (M 1 0 + M 1 1) * x * y + M 1 0 * x + (M 1 2 + M 1 3) * y + M 1 2 =
        (M 1 0 * x * (1 + y⁻¹) + M 1 1 * x + M 1 2 * (1 + y⁻¹) + M 1 3) * y := by
    field_simp [hy]; ring
  rw [hnum, hden, mul_div_mul_right _ _ hy]

/-- Correctness of `conY₁`: `(conY₁ M)(x, y) = M(x, 2 y)`. -/
theorem bihomEval_conY₁ (M : Matrix (Fin 2) (Fin 4) ℝ) (x y : ℝ) :
    bihomEval (conY₁ M) x y = bihomEval M x (2 * y) := by
  simp only [bihomEval, conY₁, bihomNum, bihomDen, bihomMat, Matrix.of_apply]
  congr 1 <;> ring

/-- Terminal substitution `x ← 1` reducing a `2 × 4` bihomographic matrix to a `2 × 2` homographic
matrix in `y` (line 226). -/
def termX₁ {R : Type*} [Add R] (M : Matrix (Fin 2) (Fin 4) R) : Matrix (Fin 2) (Fin 2) R :=
  homogMat (M 0 0 + M 0 2) (M 0 1 + M 0 3) (M 1 0 + M 1 2) (M 1 1 + M 1 3)

/-- Terminal substitution `x ← 2` reducing a `2 × 4` bihomographic matrix to a `2 × 2` homographic
matrix in `y` (line 226). -/
def termX₂ {R : Type*} [Add R] [Mul R] [OfNat R 2] (M : Matrix (Fin 2) (Fin 4) R) :
    Matrix (Fin 2) (Fin 2) R :=
  homogMat (2 * M 0 0 + M 0 2) (2 * M 0 1 + M 0 3) (2 * M 1 0 + M 1 2) (2 * M 1 1 + M 1 3)

/-- Terminal substitution `y ← 1` reducing a `2 × 4` bihomographic matrix to a `2 × 2` homographic
matrix in `x`. -/
def termY₁ {R : Type*} [Add R] (M : Matrix (Fin 2) (Fin 4) R) : Matrix (Fin 2) (Fin 2) R :=
  homogMat (M 0 0 + M 0 1) (M 0 2 + M 0 3) (M 1 0 + M 1 1) (M 1 2 + M 1 3)

/-- Terminal substitution `y ← 2` reducing a `2 × 4` bihomographic matrix to a `2 × 2` homographic
matrix in `x`. -/
def termY₂ {R : Type*} [Add R] [Mul R] [OfNat R 2] (M : Matrix (Fin 2) (Fin 4) R) :
    Matrix (Fin 2) (Fin 2) R :=
  homogMat (2 * M 0 0 + M 0 1) (2 * M 0 2 + M 0 3) (2 * M 1 0 + M 1 1) (2 * M 1 2 + M 1 3)

@[simp]
theorem homogEval_termX₁ (M : Matrix (Fin 2) (Fin 4) ℝ) (y : ℝ) :
    homogEval (termX₁ M) y = bihomEval M 1 y := by
  simp only [homogEval, termX₁, homogMat, bihomEval, bihomNum, bihomDen, Matrix.of_apply]
  congr 1 <;> ring

@[simp]
theorem homogEval_termX₂ (M : Matrix (Fin 2) (Fin 4) ℝ) (y : ℝ) :
    homogEval (termX₂ M) y = bihomEval M 2 y := by
  simp only [homogEval, termX₂, homogMat, bihomEval, bihomNum, bihomDen, Matrix.of_apply]
  congr 1 <;> ring

@[simp]
theorem homogEval_termY₁ (M : Matrix (Fin 2) (Fin 4) ℝ) (x : ℝ) :
    homogEval (termY₁ M) x = bihomEval M x 1 := by
  simp only [homogEval, termY₁, homogMat, bihomEval, bihomNum, bihomDen, Matrix.of_apply]
  congr 1 <;> ring

@[simp]
theorem homogEval_termY₂ (M : Matrix (Fin 2) (Fin 4) ℝ) (x : ℝ) :
    homogEval (termY₂ M) x = bihomEval M x 2 := by
  simp only [homogEval, termY₂, homogMat, bihomEval, bihomNum, bihomDen, Matrix.of_apply]
  congr 1 <;> ring

/-! ### Arithmetic Initial Matrices and Worked `π / e` Step (Lines 163–179, 228–240) -/

/-- Bihomographic matrix for addition `x + y`. -/
def addMatrix : Matrix (Fin 2) (Fin 4) ℤ := bihomMat 0 1 1 0 0 0 0 1

/-- Bihomographic matrix for multiplication `x * y`. -/
def mulMatrix : Matrix (Fin 2) (Fin 4) ℤ := bihomMat 1 0 0 0 0 0 0 1

/-- Bihomographic matrix for subtraction `x - y`. -/
def subMatrix : Matrix (Fin 2) (Fin 4) ℤ := bihomMat 0 1 (-1) 0 0 0 0 1

/-- Bihomographic matrix for division `x / y`. -/
def divMatrix : Matrix (Fin 2) (Fin 4) ℤ := bihomMat 0 1 0 0 0 0 1 0

@[simp]
theorem bihomEvalZ_addMatrix (x y : ℝ) : bihomEvalZ addMatrix x y = x + y := by
  simp [addMatrix]

@[simp]
theorem bihomEvalZ_mulMatrix (x y : ℝ) : bihomEvalZ mulMatrix x y = x * y := by
  simp [mulMatrix]

@[simp]
theorem bihomEvalZ_subMatrix (x y : ℝ) : bihomEvalZ subMatrix x y = x - y := by
  simp [subMatrix, sub_eq_add_neg]

@[simp]
theorem bihomEvalZ_divMatrix (x y : ℝ) : bihomEvalZ divMatrix x y = x / y := by
  simp [divMatrix]

/-- Section 2 worked example (lines 163–179): starting from `divMatrix` (`x / y`), consuming
`[1, 0, 0]` from `x` (`π`) and `[1, 0, 1]` from `y` (`e`) yields `bihomMat 8 0 4 0 4 2 4 2`,
whose reduced form `M₁ = bihomMat 4 0 2 0 2 1 2 1` evaluates to
`(4 x' y' + 2 y') / (2 x' y' + x' + 2 y' + 1) ∈ (1, 2)` for all `x' > 1, y' > 1`, so `z₀ = 0` and
`prod₀ M₁ = bihomMat 2 1 2 1 2 (-1) 0 (-1)`. -/
theorem pi_div_e_first_step {x' y' : ℝ} (hx : 1 < x') (hy : 1 < y') :
    let M₁ := bihomMat (4 : ℤ) 0 2 0 2 1 2 1
    conY₁ (conX₀ (conY₀ (conX₀ (conY₁ (conX₁ divMatrix))))) = bihomMat 8 0 4 0 4 2 4 2 ∧
    bihomEvalZ (conY₁ (conX₀ (conY₀ (conX₀ (conY₁ (conX₁ divMatrix)))))) x' y' =
      bihomEvalZ M₁ x' y' ∧
    1 < bihomEvalZ M₁ x' y' ∧
    bihomEvalZ M₁ x' y' < 2 ∧
    prod₀ M₁ = bihomMat 2 1 2 1 2 (-1) 0 (-1) := by
  have hraw : conY₁ (conX₀ (conY₀ (conX₀ (conY₁ (conX₁ divMatrix))))) =
      bihomMat 8 0 4 0 4 2 4 2 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hprod : prod₀ (bihomMat (4 : ℤ) 0 2 0 2 1 2 1) = bihomMat 2 1 2 1 2 (-1) 0 (-1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hden_pos : 0 < 2 * x' * y' + x' + 2 * y' + 1 := by nlinarith
  refine ⟨hraw, ?_, ?_, ?_, hprod⟩
  · rw [hraw, bihomEvalZ_bihomMat, bihomEvalZ_bihomMat]
    norm_num
    field_simp [hden_pos.ne']
    ring
  · rw [bihomEvalZ_bihomMat]
    norm_num
    rw [lt_div_iff₀ hden_pos]
    nlinarith
  · rw [bihomEvalZ_bihomMat]
    norm_num
    rw [div_lt_iff₀ hden_pos]
    nlinarith

/-! ### Rectangle Range Bounds and Boundary Stalling (Lines 189–191, 242–246) -/

private lemma homog_mem_endpoints {p q r s t₀ t₁ t : ℝ} (ht₀ : t₀ ≤ t) (ht₁ : t ≤ t₁)
    (hden : ∀ u, t₀ ≤ u → u ≤ t₁ → 0 < r * u + s) :
    min ((p * t₀ + q) / (r * t₀ + s)) ((p * t₁ + q) / (r * t₁ + s)) ≤
      (p * t + q) / (r * t + s) ∧
    (p * t + q) / (r * t + s) ≤
      max ((p * t₀ + q) / (r * t₀ + s)) ((p * t₁ + q) / (r * t₁ + s)) := by
  have hd₀ : 0 < r * t₀ + s := hden t₀ le_rfl (ht₀.trans ht₁)
  have hd : 0 < r * t + s := hden t ht₀ ht₁
  have hd₁ : 0 < r * t₁ + s := hden t₁ (ht₀.trans ht₁) le_rfl
  by_cases hdet : 0 ≤ p * s - q * r
  · have hle1 : (p * t₀ + q) / (r * t₀ + s) ≤ (p * t + q) / (r * t + s) := by
      rw [div_le_div_iff₀ hd₀ hd]
      have : ((p * t + q) * (r * t₀ + s) - (p * t₀ + q) * (r * t + s)) =
          (p * s - q * r) * (t - t₀) := by ring
      nlinarith
    have hle2 : (p * t + q) / (r * t + s) ≤ (p * t₁ + q) / (r * t₁ + s) := by
      rw [div_le_div_iff₀ hd hd₁]
      have : ((p * t₁ + q) * (r * t + s) - (p * t + q) * (r * t₁ + s)) =
          (p * s - q * r) * (t₁ - t) := by ring
      nlinarith
    exact ⟨le_trans (min_le_left _ _) hle1, le_trans hle2 (le_max_right _ _)⟩
  · push Not at hdet
    have hle1 : (p * t + q) / (r * t + s) ≤ (p * t₀ + q) / (r * t₀ + s) := by
      rw [div_le_div_iff₀ hd hd₀]
      have : ((p * t₀ + q) * (r * t + s) - (p * t + q) * (r * t₀ + s)) =
          (q * r - p * s) * (t - t₀) := by ring
      nlinarith
    have hle2 : (p * t₁ + q) / (r * t₁ + s) ≤ (p * t + q) / (r * t + s) := by
      rw [div_le_div_iff₀ hd₁ hd]
      have : ((p * t + q) * (r * t₁ + s) - (p * t₁ + q) * (r * t + s)) =
          (q * r - p * s) * (t₁ - t) := by ring
      nlinarith
    exact ⟨le_trans (min_le_right _ _) hle2, le_trans hle1 (le_max_left _ _)⟩

/-- Corner enclosure theorem (Section 2, lines 189–191): if `bihomDen M x y > 0` across the
rectangle `[x₀, x₁] × [y₀, y₁]`, then `bihomEval M x y` lies between the minimum and maximum of
`bihomEval M` at the four corners `(x₀, y₀)`, `(x₀, y₁)`, `(x₁, y₀)`, `(x₁, y₁)`. -/
theorem bihomEval_mem_corners (M : Matrix (Fin 2) (Fin 4) ℝ) {x₀ x₁ y₀ y₁ x y : ℝ}
    (hx₀ : x₀ ≤ x) (hx₁ : x ≤ x₁) (hy₀ : y₀ ≤ y) (hy₁ : y ≤ y₁)
    (hden : ∀ u v, x₀ ≤ u → u ≤ x₁ → y₀ ≤ v → v ≤ y₁ → 0 < bihomDen M u v) :
    min (min (bihomEval M x₀ y₀) (bihomEval M x₀ y₁))
        (min (bihomEval M x₁ y₀) (bihomEval M x₁ y₁)) ≤ bihomEval M x y ∧
    bihomEval M x y ≤
      max (max (bihomEval M x₀ y₀) (bihomEval M x₀ y₁))
          (max (bihomEval M x₁ y₀) (bihomEval M x₁ y₁)) := by
  have hx01 : x₀ ≤ x₁ := hx₀.trans hx₁
  have hy01 : y₀ ≤ y₁ := hy₀.trans hy₁
  have hslice_x := homog_mem_endpoints (p := M 0 0 * y + M 0 1) (q := M 0 2 * y + M 0 3)
    (r := M 1 0 * y + M 1 1) (s := M 1 2 * y + M 1 3) hx₀ hx₁ (fun u hu₀ hu₁ ↦ by
      have := hden u y hu₀ hu₁ hy₀ hy₁
      simp only [bihomDen] at this
      linarith)
  have hslice_y₀ := homog_mem_endpoints (p := M 0 0 * x₀ + M 0 2) (q := M 0 1 * x₀ + M 0 3)
    (r := M 1 0 * x₀ + M 1 2) (s := M 1 1 * x₀ + M 1 3) hy₀ hy₁ (fun v hv₀ hv₁ ↦ by
      have := hden x₀ v le_rfl hx01 hv₀ hv₁
      simp only [bihomDen] at this
      linarith)
  have hslice_y₁ := homog_mem_endpoints (p := M 0 0 * x₁ + M 0 2) (q := M 0 1 * x₁ + M 0 3)
    (r := M 1 0 * x₁ + M 1 2) (s := M 1 1 * x₁ + M 1 3) hy₀ hy₁ (fun v hv₀ hv₁ ↦ by
      have := hden x₁ v hx01 le_rfl hv₀ hv₁
      simp only [bihomDen] at this
      linarith)
  have heq_xy : ((M 0 0 * y + M 0 1) * x + (M 0 2 * y + M 0 3)) /
      ((M 1 0 * y + M 1 1) * x + (M 1 2 * y + M 1 3)) = bihomEval M x y := by
    simp only [bihomEval, bihomNum, bihomDen]; congr 1 <;> ring
  have heq_x₀y : ((M 0 0 * y + M 0 1) * x₀ + (M 0 2 * y + M 0 3)) /
      ((M 1 0 * y + M 1 1) * x₀ + (M 1 2 * y + M 1 3)) = bihomEval M x₀ y := by
    simp only [bihomEval, bihomNum, bihomDen]; congr 1 <;> ring
  have heq_x₁y : ((M 0 0 * y + M 0 1) * x₁ + (M 0 2 * y + M 0 3)) /
      ((M 1 0 * y + M 1 1) * x₁ + (M 1 2 * y + M 1 3)) = bihomEval M x₁ y := by
    simp only [bihomEval, bihomNum, bihomDen]; congr 1 <;> ring
  have heq_y₀ : ∀ u, ((M 0 0 * u + M 0 2) * y₀ + (M 0 1 * u + M 0 3)) /
      ((M 1 0 * u + M 1 2) * y₀ + (M 1 1 * u + M 1 3)) = bihomEval M u y₀ := by
    intro u; simp only [bihomEval, bihomNum, bihomDen]; congr 1 <;> ring
  have heq_y₁ : ∀ u, ((M 0 0 * u + M 0 2) * y₁ + (M 0 1 * u + M 0 3)) /
      ((M 1 0 * u + M 1 2) * y₁ + (M 1 1 * u + M 1 3)) = bihomEval M u y₁ := by
    intro u; simp only [bihomEval, bihomNum, bihomDen]; congr 1 <;> ring
  rw [heq_xy, heq_x₀y, heq_x₁y] at hslice_x
  rw [heq_y₀ x₀, heq_y₁ x₀, show ((M 0 0 * x₀ + M 0 2) * y + (M 0 1 * x₀ + M 0 3)) /
      ((M 1 0 * x₀ + M 1 2) * y + (M 1 1 * x₀ + M 1 3)) = bihomEval M x₀ y by
    simp only [bihomEval, bihomNum, bihomDen]; congr 1 <;> ring] at hslice_y₀
  rw [heq_y₀ x₁, heq_y₁ x₁, show ((M 0 0 * x₁ + M 0 2) * y + (M 0 1 * x₁ + M 0 3)) /
      ((M 1 0 * x₁ + M 1 2) * y + (M 1 1 * x₁ + M 1 3)) = bihomEval M x₁ y by
    simp only [bihomEval, bihomNum, bihomDen]; congr 1 <;> ring] at hslice_y₁
  refine ⟨?_, ?_⟩
  · exact le_trans (min_le_min hslice_y₀.1 hslice_y₁.1) hslice_x.1
  · exact le_trans hslice_x.2 (max_le_max hslice_y₀.2 hslice_y₁.2)

/-- Boundary stalling theorem (Section 2, lines 242–246): when `M(x, y) = 2` (for instance
`M = divMatrix` on `x = 2 y` with infinite non-terminating CL inputs), any finite prefixes
`bsX, bsY` of `x, y` admit perturbations `(x_lo, y_lo)` and `(x_hi, y_hi)` sharing those exact
prefixes such that `1 < M(x_lo, y_lo) < 2` (output bit `0`) and `2 < M(x_hi, y_hi)` (output bit
`1`). Thus no finite prefix determines the next CL output bit. -/
theorem bihomEval_boundary_stall {x y : ℝ} (hy : 1 < y)
    (heq : bihomEvalZ divMatrix x y = 2) (bsX bsY : List (Fin 2))
    (hx_gt : ∀ i ≤ bsX.length, 1 < dynOrbit i x)
    (hx_bit : ∀ (i : ℕ) (hi : i < bsX.length), dynCLStream x i = bsX[i])
    (hy_gt : ∀ i ≤ bsY.length, 1 < dynOrbit i y)
    (hy_bit : ∀ (i : ℕ) (hi : i < bsY.length), dynCLStream y i = bsY[i]) :
    ∃ x_lo y_lo x_hi y_hi : ℝ,
      (∀ (i : ℕ) (hi : i < bsX.length), dynCLStream x_lo i = bsX[i]) ∧
      (∀ (i : ℕ) (hi : i < bsY.length), dynCLStream y_lo i = bsY[i]) ∧
      (∀ (i : ℕ) (hi : i < bsX.length), dynCLStream x_hi i = bsX[i]) ∧
      (∀ (i : ℕ) (hi : i < bsY.length), dynCLStream y_hi i = bsY[i]) ∧
      1 < bihomEvalZ divMatrix x_lo y_lo ∧ bihomEvalZ divMatrix x_lo y_lo < 2 ∧
      2 < bihomEvalZ divMatrix x_hi y_hi := by
  have hy0 : 0 < y := zero_lt_one.trans hy
  have hxy : x = 2 * y := by
    rw [bihomEvalZ_divMatrix, div_eq_iff hy0.ne'] at heq
    exact heq
  have hopen : ∀ (z : ℝ) (bs : List (Fin 2)),
      (∀ i ≤ bs.length, 1 < dynOrbit i z) →
      (∀ (i : ℕ) (hi : i < bs.length), dynCLStream z i = bs[i]) →
      ∃ δ > 0, ∀ z', |z' - z| < δ →
        (∀ i ≤ bs.length, 1 < dynOrbit i z') ∧
        (∀ (i : ℕ) (hi : i < bs.length), dynCLStream z' i = bs[i]) := by
    intro z bs
    induction bs generalizing z with
    | nil =>
      intro hgt _
      have hz1 : 1 < z := by simpa only [dynOrbit_zero] using hgt 0 le_rfl
      refine ⟨(z - 1) / 2, by linarith, fun z' hz' ↦ ?_⟩
      rw [abs_lt] at hz'
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ by simp at hi⟩
      obtain rfl : i = 0 := Nat.le_zero.mp hi
      simpa only [dynOrbit_zero] using (by linarith : 1 < z')
    | cons b bs ih =>
      intro hgt hbit
      have hz1 : 1 < z := by simpa only [dynOrbit_zero] using hgt 0 (Nat.zero_le _)
      have hb0 : dynBit z = b := by
        have h0 : dynCLStream z 0 = b := hbit 0 (by simp)
        simpa only [dynCLStream_def, dynOrbit_zero] using h0
      obtain ⟨δ₁, hδ₁, ih_rec⟩ := ih (z := dynStep z)
        (fun i hi ↦ by simpa only [dynOrbit_succ] using hgt (i + 1) (Nat.succ_le_succ hi))
        (fun i hi ↦ by
          simpa only [dynCLStream_def, dynOrbit_succ, List.getElem_cons_succ] using
            hbit (i + 1) (Nat.succ_lt_succ hi))
      fin_cases b
      · have hz2 : ¬ (2 ≤ z) := by
          by_contra h2; simp [dynBit_def, h2] at hb0
        have hz2_lt : z < 2 := lt_of_not_ge hz2
        have hsub_pos : 0 < z - 1 := by linarith
        let δ := min ((z - 1) / 2) (min (2 - z) (δ₁ * (z - 1) ^ 2 / 2))
        have hδ : 0 < δ := by positivity
        refine ⟨δ, hδ, fun z' hz' ↦ ?_⟩
        have h1 : |z' - z| < (z - 1) / 2 := lt_of_lt_of_le hz' (min_le_left _ _)
        have h2 : |z' - z| < 2 - z :=
          lt_of_lt_of_le hz' (le_trans (min_le_right _ _) (min_le_left _ _))
        have h3 : |z' - z| < δ₁ * (z - 1) ^ 2 / 2 :=
          lt_of_lt_of_le hz' (le_trans (min_le_right _ _) (min_le_right _ _))
        rw [abs_lt] at h1 h2 h3
        have hz'1 : 1 < z' := by linarith
        have hz'2 : z' < 2 := by linarith
        have hstep_z : dynStep z = (z - 1)⁻¹ := by simp [dynStep_def, hz2, hz1]
        have hstep_z' : dynStep z' = (z' - 1)⁻¹ := by simp [dynStep_def, not_le.mpr hz'2, hz'1]
        have hstep_dist : |dynStep z' - dynStep z| < δ₁ := by
          rw [hstep_z', hstep_z, inv_sub_inv (by linarith) hsub_pos.ne', abs_div,
            abs_of_pos (mul_pos (by linarith) hsub_pos),
            div_lt_iff₀ (mul_pos (by linarith) hsub_pos), abs_lt]
          have : δ₁ * (z - 1) ^ 2 / 2 < δ₁ * ((z' - 1) * (z - 1)) := by nlinarith
          constructor <;> linarith
        obtain ⟨hrec_gt, hrec_bit⟩ := ih_rec (dynStep z') hstep_dist
        refine ⟨?_, ?_⟩
        · intro i hi
          cases i with
          | zero => simpa only [dynOrbit_zero] using hz'1
          | succ i => simpa only [dynOrbit_succ] using hrec_gt i (Nat.le_of_succ_le_succ hi)
        · intro i hi
          cases i with
          | zero => simp [dynCLStream_def, dynOrbit_zero, dynBit_def, not_le.mpr hz'2]
          | succ i =>
            simpa only [dynCLStream_def, dynOrbit_succ, List.getElem_cons_succ] using
              hrec_bit i (Nat.lt_of_succ_lt_succ hi)
      · have hz2 : 2 ≤ z := by
          by_contra h2; simp [dynBit_def, h2] at hb0
        have hstep_gt : 1 < dynStep z := by
          simpa only [dynOrbit_succ, dynOrbit_zero] using hgt 1 (by simp)
        have hz2_gt : 2 < z := by
          simp only [dynStep_def, hz2, ↓reduceIte] at hstep_gt
          linarith
        let δ := min (z - 2) (2 * δ₁)
        have hδ : 0 < δ := by positivity
        refine ⟨δ, hδ, fun z' hz' ↦ ?_⟩
        have h1 : |z' - z| < z - 2 := lt_of_lt_of_le hz' (min_le_left _ _)
        have h2 : |z' - z| < 2 * δ₁ := lt_of_lt_of_le hz' (min_le_right _ _)
        rw [abs_lt] at h1
        have hz'2 : 2 ≤ z' := by linarith
        have hstep_z : dynStep z = z / 2 := by simp [dynStep_def, hz2]
        have hstep_z' : dynStep z' = z' / 2 := by simp [dynStep_def, hz'2]
        have hstep_dist : |dynStep z' - dynStep z| < δ₁ := by
          rw [hstep_z', hstep_z, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
        obtain ⟨hrec_gt, hrec_bit⟩ := ih_rec (dynStep z') hstep_dist
        refine ⟨?_, ?_⟩
        · intro i hi
          cases i with
          | zero => simpa only [dynOrbit_zero] using (by linarith : 1 < z')
          | succ i => simpa only [dynOrbit_succ] using hrec_gt i (Nat.le_of_succ_le_succ hi)
        · intro i hi
          cases i with
          | zero => simp [dynCLStream_def, dynOrbit_zero, dynBit_def, hz'2]
          | succ i =>
            simpa only [dynCLStream_def, dynOrbit_succ, List.getElem_cons_succ] using
              hrec_bit i (Nat.lt_of_succ_lt_succ hi)
  obtain ⟨δx, hδx, hball_x⟩ := hopen x bsX hx_gt hx_bit
  obtain ⟨δy, hδy, hball_y⟩ := hopen y bsY hy_gt hy_bit
  let εy := min (δy / 2) (y / 2)
  have hεy : 0 < εy := by positivity
  let εx := δx / 2
  have hεx : 0 < εx := by positivity
  refine ⟨x, y + εy, x + εx, y, hx_bit, ?_, ?_, hy_bit, ?_, ?_, ?_⟩
  · exact (hball_y (y + εy) (by
      rw [add_sub_cancel_left, abs_of_pos hεy]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδy))).2
  · exact (hball_x (x + εx) (by
      rw [add_sub_cancel_left, abs_of_pos hεx]
      exact half_lt_self hδx)).2
  · rw [bihomEvalZ_divMatrix, hxy, one_lt_div (by linarith)]
    have : εy ≤ y / 2 := min_le_right _ _
    linarith
  · rw [bihomEvalZ_divMatrix, hxy, div_lt_iff₀ (by linarith)]
    linarith
  · rw [bihomEvalZ_divMatrix, hxy, lt_div_iff₀ hy0]
    linarith

end Papers.arxiv_2602_07245
