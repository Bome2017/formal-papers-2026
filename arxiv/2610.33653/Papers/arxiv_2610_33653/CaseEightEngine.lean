module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Javaheri, "A new arrangement
   inequality (revised and extended version)", arXiv:2610.33653 (v1),
   https://arxiv.org/abs/2610.33653. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Papers.arxiv_2610_33653.BernsteinCert
public import Papers.arxiv_2610_33653.CaseEightBoxes

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Rational Bernstein and Local Quadratic Verification Engine

This module provides kernel-reducible integer-pair (`QPair = ℤ × ℕ`) arithmetic bridged to `ℚ`,
univariate and bivariate affine Bernstein coefficient transforms (`bernsteinCoeffs1D`,
`bernsteinCoeffs2D`), contiguous interval and recursive 2D box coverage verifiers
(`checkIntervals1D`, `coversBox2D`, `checkBoxes2D`), and local quadratic-form Taylor neighborhood
certification (`checkLocalQuad2D`, `pos_on_box_excise_cert`) supporting Section 5.3 of Mohammad
Javaheri, "A new arrangement inequality (revised and extended version)" (`arXiv:2610.33653v1`),
proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.33653».qAdd`, `Papers.«arxiv-2610.33653».qSub`,
  `Papers.«arxiv-2610.33653».qMul`, `Papers.«arxiv-2610.33653».qPos`,
  `Papers.«arxiv-2610.33653».qLt`, `Papers.«arxiv-2610.33653».qLe`,
  `Papers.«arxiv-2610.33653».qEq`: kernel-reducible rational arithmetic on `QPair`.
- `Papers.«arxiv-2610.33653».evalPoly1D`, `Papers.«arxiv-2610.33653».revPoly1D`,
  `Papers.«arxiv-2610.33653».bernsteinCoeffs1D`, `Papers.«arxiv-2610.33653».checkIntervals1D`,
  `Papers.«arxiv-2610.33653».pos_on_Icc_of_checkIntervals1D`,
  `Papers.«arxiv-2610.33653».pos_on_Ici_of_checkIntervals1D`: exact 1D Bernstein verifier.
- `Papers.«arxiv-2610.33653».evalBivPoly`, `Papers.«arxiv-2610.33653».revPoly2D`,
  `Papers.«arxiv-2610.33653».bernsteinCoeffs2D`, `Papers.«arxiv-2610.33653».coversBox2D`,
  `Papers.«arxiv-2610.33653».checkBoxes2D`, `Papers.«arxiv-2610.33653».pos_on_box_of_checkBoxes2D`:
  exact 2D Bernstein box verifier.
- `Papers.«arxiv-2610.33653».homogPart2D`, `Papers.«arxiv-2610.33653».homogNorm1`,
  `Papers.«arxiv-2610.33653».checkLocalQuad2D`, `Papers.«arxiv-2610.33653».pos_on_box_excise_cert`:
  local quadratic-form Taylor verifier around isolated zeros.

## Source correspondence

From `arrangement_revised.tex` (`arXiv:2610.33653v1`):
- Section 5.3 (`Bernstein bounds` and `Local lemma`): `evalPoly1D`, `bernsteinCoeffs1D`,
  `checkIntervals1D`, `evalBivPoly`, `bernsteinCoeffs2D`, `coversBox2D`, `checkBoxes2D`,
  `checkLocalQuad2D`, `pos_on_box_excise_cert`.

-/

@[expose] public section

namespace Papers.arxiv_2610_33653

/-! ### 0. Kernel-Reducible `QPair` Arithmetic Bridged to `ℚ` -/

/-- Embed an integer `n : ℤ` into `QPair`. -/
def qOfInt (n : ℤ) : QPair := (n, 1)

/-- Negate a `QPair`. -/
def qNeg (x : QPair) : QPair := (-x.1, x.2)

/-- Absolute value of a `QPair`. -/
def qAbs (x : QPair) : QPair := (Int.natAbs x.1, x.2)

lemma qAbs_def (x : QPair) : qAbs x = ((Int.natAbs x.1 : ℤ), x.2) := rfl

/-- Sum of two `QPair` values. -/
def qAdd (x y : QPair) : QPair := (x.1 * (y.2 : ℤ) + y.1 * (x.2 : ℤ), x.2 * y.2)

lemma qAdd_def (x y : QPair) : qAdd x y = (x.1 * (y.2 : ℤ) + y.1 * (x.2 : ℤ), x.2 * y.2) := rfl

/-- Difference of two `QPair` values. -/
def qSub (x y : QPair) : QPair := (x.1 * (y.2 : ℤ) - y.1 * (x.2 : ℤ), x.2 * y.2)

/-- Product of two `QPair` values. -/
def qMul (x y : QPair) : QPair := (x.1 * y.1, x.2 * y.2)

/-- Square of a `QPair` value. -/
def qSq (x : QPair) : QPair := qMul x x

/-- Cube of a `QPair` value. -/
def qCube (x : QPair) : QPair := qMul (qSq x) x

/-- Fourth power of a `QPair` value. -/
def qPow4 (x : QPair) : QPair := qMul (qSq x) (qSq x)

/-- Decide `0 < x` for `x : QPair`. -/
def qPos (x : QPair) : Bool := decide (0 < x.1 ∧ 0 < x.2)

/-- Decide `0 ≤ x` for `x : QPair`. -/
def qNonneg (x : QPair) : Bool := decide (0 ≤ x.1 ∧ 0 < x.2)

/-- Decide `x < y` for `x, y : QPair`. -/
def qLt (x y : QPair) : Bool :=
  decide (0 < x.2 ∧ 0 < y.2 ∧ x.1 * (y.2 : ℤ) < y.1 * (x.2 : ℤ))

/-- Decide `x ≤ y` for `x, y : QPair`. -/
def qLe (x y : QPair) : Bool :=
  decide (0 < x.2 ∧ 0 < y.2 ∧ x.1 * (y.2 : ℤ) ≤ y.1 * (x.2 : ℤ))

/-- Decide `x = y` for `x, y : QPair`. -/
def qEq (x y : QPair) : Bool :=
  decide (0 < x.2 ∧ 0 < y.2 ∧ x.1 * (y.2 : ℤ) = y.1 * (x.2 : ℤ))

lemma qOfInt_den (n : ℤ) : 0 < (qOfInt n).2 := Nat.one_pos
lemma qNeg_den {x : QPair} (hx : 0 < x.2) : 0 < (qNeg x).2 := hx
lemma qAbs_den {x : QPair} (hx : 0 < x.2) : 0 < (qAbs x).2 := hx
lemma qAdd_den {x y : QPair} (hx : 0 < x.2) (hy : 0 < y.2) : 0 < (qAdd x y).2 :=
  Nat.mul_pos hx hy
lemma qSub_den {x y : QPair} (hx : 0 < x.2) (hy : 0 < y.2) : 0 < (qSub x y).2 :=
  Nat.mul_pos hx hy
lemma qMul_den {x y : QPair} (hx : 0 < x.2) (hy : 0 < y.2) : 0 < (qMul x y).2 :=
  Nat.mul_pos hx hy
lemma qSq_den {x : QPair} (hx : 0 < x.2) : 0 < (qSq x).2 := qMul_den hx hx
lemma qCube_den {x : QPair} (hx : 0 < x.2) : 0 < (qCube x).2 := qMul_den (qSq_den hx) hx
lemma qPow4_den {x : QPair} (hx : 0 < x.2) : 0 < (qPow4 x).2 := qMul_den (qSq_den hx) (qSq_den hx)

lemma qToRat_ofInt (n : ℤ) : qToRat (qOfInt n) = (n : ℚ) := by
  simp [qToRat_def, qOfInt]

lemma qToRat_neg (x : QPair) : qToRat (qNeg x) = -qToRat x := by
  simp [qToRat_def, qNeg, neg_div]

lemma qToRat_abs (x : QPair) : qToRat (qAbs x) = |qToRat x| := by
  simp [qToRat_def, qAbs, abs_div]

lemma qToRat_add {x y : QPair} (hx : 0 < x.2) (hy : 0 < y.2) :
    qToRat (qAdd x y) = qToRat x + qToRat y := by
  simp only [qToRat_def, qAdd]
  have hx' : (x.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx.ne'
  have hy' : (y.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
  field_simp; push_cast; ring

lemma qToRat_sub {x y : QPair} (hx : 0 < x.2) (hy : 0 < y.2) :
    qToRat (qSub x y) = qToRat x - qToRat y := by
  simp only [qToRat_def, qSub]
  have hx' : (x.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx.ne'
  have hy' : (y.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
  field_simp; push_cast; ring

lemma qToRat_mul {x y : QPair} (hx : 0 < x.2) (hy : 0 < y.2) :
    qToRat (qMul x y) = qToRat x * qToRat y := by
  simp only [qToRat_def, qMul]
  have hx' : (x.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx.ne'
  have hy' : (y.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
  field_simp; push_cast; ring

lemma qToRat_sq {x : QPair} (hx : 0 < x.2) : qToRat (qSq x) = (qToRat x) ^ 2 := by
  rw [qSq, qToRat_mul hx hx, sq]

lemma qToRat_cube {x : QPair} (hx : 0 < x.2) : qToRat (qCube x) = (qToRat x) ^ 3 := by
  rw [qCube, qToRat_mul (qSq_den hx) hx, qToRat_sq hx]; ring

lemma qToRat_pow4 {x : QPair} (hx : 0 < x.2) : qToRat (qPow4 x) = (qToRat x) ^ 4 := by
  rw [qPow4, qToRat_mul (qSq_den hx) (qSq_den hx), qToRat_sq hx]; ring

lemma qPos_sound {x : QPair} (h : qPos x = true) : 0 < qToRat x := by
  simp only [qPos, decide_eq_true_eq] at h
  exact div_pos (Int.cast_pos.mpr h.1) (Nat.cast_pos.mpr h.2)

lemma qNonneg_sound {x : QPair} (h : qNonneg x = true) : 0 ≤ qToRat x := by
  simp only [qNonneg, decide_eq_true_eq] at h
  exact div_nonneg (by exact_mod_cast h.1) (Nat.cast_nonneg _)

lemma qLt_sound {x y : QPair} (h : qLt x y = true) : qToRat x < qToRat y := by
  simp only [qLt, decide_eq_true_eq] at h
  rw [qToRat_def, qToRat_def, div_lt_div_iff₀ (Nat.cast_pos.mpr h.1) (Nat.cast_pos.mpr h.2.1)]
  exact_mod_cast h.2.2

lemma qLe_sound {x y : QPair} (h : qLe x y = true) : qToRat x ≤ qToRat y := by
  simp only [qLe, decide_eq_true_eq] at h
  rw [qToRat_def, qToRat_def, div_le_div_iff₀ (Nat.cast_pos.mpr h.1) (Nat.cast_pos.mpr h.2.1)]
  exact_mod_cast h.2.2

lemma qEq_sound {x y : QPair} (h : qEq x y = true) : qToRat x = qToRat y := by
  simp only [qEq, decide_eq_true_eq] at h
  rw [qToRat_def, qToRat_def,
    div_eq_div_iff (Nat.cast_ne_zero.mpr h.1.ne') (Nat.cast_ne_zero.mpr h.2.1.ne')]
  exact_mod_cast h.2.2

/-! ### 1. Exact Rational 1D Bernstein Verifier -/

/-- Evaluate a degree-`≤ 6` rational polynomial `p : Fin 7 → QPair` on `ℝ`. -/
noncomputable def evalPoly1D (p : Fin 7 → QPair) (x : ℝ) : ℝ :=
  ∑ i : Fin 7, ((p i).1 : ℝ) / ((p i).2 : ℝ) * x ^ i.val

lemma evalPoly1D_def (p : Fin 7 → QPair) (x : ℝ) :
    evalPoly1D p x = ∑ i : Fin 7, ((p i).1 : ℝ) / ((p i).2 : ℝ) * x ^ i.val := rfl

lemma evalPoly1D_eq_qToRat (p : Fin 7 → QPair) (x : ℝ) :
    evalPoly1D p x = ∑ i : Fin 7, (qToRat (p i) : ℝ) * x ^ i.val := by
  simp [evalPoly1D_def, qToRat_def]

/-- Degree-6 reciprocal polynomial `(revPoly1D p) j = p (6 - j)`. -/
def revPoly1D (p : Fin 7 → QPair) : Fin 7 → QPair :=
  fun j ↦ p ⟨6 - j.val, by omega⟩

lemma evalPoly1D_revPoly1D (p : Fin 7 → QPair) {t : ℝ} (ht : t ≠ 0) :
    t ^ 6 * evalPoly1D (revPoly1D p) (1 / t) = evalPoly1D p t := by
  simp only [evalPoly1D_def, revPoly1D, Fin.sum_univ_seven, one_div, inv_pow]
  norm_num
  field_simp
  ring

/-- Rational-level affine Bernstein coefficient transform of `p : Fin 7 → ℚ` on `[a, b]`. -/
def bernsteinCoeffs1DRat (p : Fin 7 → ℚ) (a b : ℚ) : Fin 7 → ℚ :=
  let d := b - a
  let a2 := a * a
  let a3 := a2 * a
  let a4 := a3 * a
  let a5 := a4 * a
  let a6 := a5 * a
  let d2 := d * d
  let d3 := d2 * d
  let d4 := d3 * d
  let d5 := d4 * d
  fun j ↦ match j.val with
    | 0 => p 0 + p 1 * a + p 2 * a2 + p 3 * a3 + p 4 * a4 + p 5 * a5 + p 6 * a6
    | 1 => 6 * p 0 + p 1 * (6 * a + d) + p 2 * (6 * a2 + 2 * a * d) +
        p 3 * (6 * a3 + 3 * a2 * d) + p 4 * (6 * a4 + 4 * a3 * d) +
        p 5 * (6 * a5 + 5 * a4 * d) + p 6 * (6 * a6 + 6 * a5 * d)
    | 2 => 15 * p 0 + p 1 * (15 * a + 5 * d) + p 2 * (15 * a2 + 10 * a * d + d2) +
        p 3 * (15 * a3 + 15 * a2 * d + 3 * a * d2) +
        p 4 * (15 * a4 + 20 * a3 * d + 6 * a2 * d2) +
        p 5 * (15 * a5 + 25 * a4 * d + 10 * a3 * d2) +
        p 6 * (15 * a6 + 30 * a5 * d + 15 * a4 * d2)
    | 3 => 20 * p 0 + p 1 * (20 * a + 10 * d) + p 2 * (20 * a2 + 20 * a * d + 4 * d2) +
        p 3 * (20 * a3 + 30 * a2 * d + 12 * a * d2 + d3) +
        p 4 * (20 * a4 + 40 * a3 * d + 24 * a2 * d2 + 4 * a * d3) +
        p 5 * (20 * a5 + 50 * a4 * d + 40 * a3 * d2 + 10 * a2 * d3) +
        p 6 * (20 * a6 + 60 * a5 * d + 60 * a4 * d2 + 20 * a3 * d3)
    | 4 => 15 * p 0 + p 1 * (15 * a + 10 * d) + p 2 * (15 * a2 + 20 * a * d + 6 * d2) +
        p 3 * (15 * a3 + 30 * a2 * d + 18 * a * d2 + 3 * d3) +
        p 4 * (15 * a4 + 40 * a3 * d + 36 * a2 * d2 + 12 * a * d3 + d4) +
        p 5 * (15 * a5 + 50 * a4 * d + 60 * a3 * d2 + 30 * a2 * d3 + 5 * a * d4) +
        p 6 * (15 * a6 + 60 * a5 * d + 90 * a4 * d2 + 60 * a3 * d3 + 15 * a2 * d4)
    | 5 => 6 * p 0 + p 1 * (6 * a + 5 * d) + p 2 * (6 * a2 + 10 * a * d + 4 * d2) +
        p 3 * (6 * a3 + 15 * a2 * d + 12 * a * d2 + 3 * d3) +
        p 4 * (6 * a4 + 20 * a3 * d + 24 * a2 * d2 + 12 * a * d3 + 2 * d4) +
        p 5 * (6 * a5 + 25 * a4 * d + 40 * a3 * d2 + 30 * a2 * d3 + 10 * a * d4 + d5) +
        p 6 * (6 * a6 + 30 * a5 * d + 60 * a4 * d2 + 60 * a3 * d3 + 30 * a2 * d4 + 6 * a * d5)
    | _ => p 0 + p 1 * b + p 2 * (b * b) + p 3 * (b * b * b) + p 4 * (b * b * b * b) +
        p 5 * (b * b * b * b * b) + p 6 * (b * b * b * b * b * b)

/-- Kernel-reducible `QPair` affine Bernstein coefficient transform of `p` on `[a, b]`. -/
def bernsteinCoeffs1D (p : Fin 7 → QPair) (a b : QPair) : Fin 7 → QPair :=
  let d := qSub b a
  let a2 := qMul a a
  let a3 := qMul a2 a
  let a4 := qMul a3 a
  let a5 := qMul a4 a
  let a6 := qMul a5 a
  let d2 := qMul d d
  let d3 := qMul d2 d
  let d4 := qMul d3 d
  let d5 := qMul d4 d
  let b2 := qMul b b
  let b3 := qMul b2 b
  let b4 := qMul b3 b
  let b5 := qMul b4 b
  let b6 := qMul b5 b
  fun j ↦ match j.val with
    | 0 =>
        qAdd (qAdd (qAdd (qAdd (qAdd (qAdd (p 0) (qMul (p 1) a)) (qMul (p 2) a2))
          (qMul (p 3) a3)) (qMul (p 4) a4)) (qMul (p 5) a5)) (qMul (p 6) a6)
    | 1 =>
        let t0 := qMul (qOfInt 6) (p 0)
        let t1 := qMul (p 1) (qAdd (qMul (qOfInt 6) a) d)
        let t2 := qMul (p 2) (qAdd (qMul (qOfInt 6) a2) (qMul (qMul (qOfInt 2) a) d))
        let t3 := qMul (p 3) (qAdd (qMul (qOfInt 6) a3) (qMul (qMul (qOfInt 3) a2) d))
        let t4 := qMul (p 4) (qAdd (qMul (qOfInt 6) a4) (qMul (qMul (qOfInt 4) a3) d))
        let t5 := qMul (p 5) (qAdd (qMul (qOfInt 6) a5) (qMul (qMul (qOfInt 5) a4) d))
        let t6 := qMul (p 6) (qAdd (qMul (qOfInt 6) a6) (qMul (qMul (qOfInt 6) a5) d))
        qAdd (qAdd (qAdd (qAdd (qAdd (qAdd t0 t1) t2) t3) t4) t5) t6
    | 2 =>
        let t0 := qMul (qOfInt 15) (p 0)
        let t1 := qMul (p 1) (qAdd (qMul (qOfInt 15) a) (qMul (qOfInt 5) d))
        let t2 := qMul (p 2)
          (qAdd (qAdd (qMul (qOfInt 15) a2) (qMul (qMul (qOfInt 10) a) d)) d2)
        let t3 := qMul (p 3)
          (qAdd (qAdd (qMul (qOfInt 15) a3) (qMul (qMul (qOfInt 15) a2) d))
            (qMul (qMul (qOfInt 3) a) d2))
        let t4 := qMul (p 4)
          (qAdd (qAdd (qMul (qOfInt 15) a4) (qMul (qMul (qOfInt 20) a3) d))
            (qMul (qMul (qOfInt 6) a2) d2))
        let t5 := qMul (p 5)
          (qAdd (qAdd (qMul (qOfInt 15) a5) (qMul (qMul (qOfInt 25) a4) d))
            (qMul (qMul (qOfInt 10) a3) d2))
        let t6 := qMul (p 6)
          (qAdd (qAdd (qMul (qOfInt 15) a6) (qMul (qMul (qOfInt 30) a5) d))
            (qMul (qMul (qOfInt 15) a4) d2))
        qAdd (qAdd (qAdd (qAdd (qAdd (qAdd t0 t1) t2) t3) t4) t5) t6
    | 3 =>
        let t0 := qMul (qOfInt 20) (p 0)
        let t1 := qMul (p 1) (qAdd (qMul (qOfInt 20) a) (qMul (qOfInt 10) d))
        let t2 := qMul (p 2)
          (qAdd (qAdd (qMul (qOfInt 20) a2) (qMul (qMul (qOfInt 20) a) d)) (qMul (qOfInt 4) d2))
        let t3 := qMul (p 3)
          (qAdd (qAdd (qAdd (qMul (qOfInt 20) a3) (qMul (qMul (qOfInt 30) a2) d))
            (qMul (qMul (qOfInt 12) a) d2)) d3)
        let t4 := qMul (p 4)
          (qAdd (qAdd (qAdd (qMul (qOfInt 20) a4) (qMul (qMul (qOfInt 40) a3) d))
            (qMul (qMul (qOfInt 24) a2) d2)) (qMul (qMul (qOfInt 4) a) d3))
        let t5 := qMul (p 5)
          (qAdd (qAdd (qAdd (qMul (qOfInt 20) a5) (qMul (qMul (qOfInt 50) a4) d))
            (qMul (qMul (qOfInt 40) a3) d2)) (qMul (qMul (qOfInt 10) a2) d3))
        let t6 := qMul (p 6)
          (qAdd (qAdd (qAdd (qMul (qOfInt 20) a6) (qMul (qMul (qOfInt 60) a5) d))
            (qMul (qMul (qOfInt 60) a4) d2)) (qMul (qMul (qOfInt 20) a3) d3))
        qAdd (qAdd (qAdd (qAdd (qAdd (qAdd t0 t1) t2) t3) t4) t5) t6
    | 4 =>
        let t0 := qMul (qOfInt 15) (p 0)
        let t1 := qMul (p 1) (qAdd (qMul (qOfInt 15) a) (qMul (qOfInt 10) d))
        let t2 := qMul (p 2)
          (qAdd (qAdd (qMul (qOfInt 15) a2) (qMul (qMul (qOfInt 20) a) d)) (qMul (qOfInt 6) d2))
        let t3 := qMul (p 3)
          (qAdd (qAdd (qAdd (qMul (qOfInt 15) a3) (qMul (qMul (qOfInt 30) a2) d))
            (qMul (qMul (qOfInt 18) a) d2)) (qMul (qOfInt 3) d3))
        let t4 := qMul (p 4)
          (qAdd (qAdd (qAdd (qAdd (qMul (qOfInt 15) a4) (qMul (qMul (qOfInt 40) a3) d))
            (qMul (qMul (qOfInt 36) a2) d2)) (qMul (qMul (qOfInt 12) a) d3)) d4)
        let t5 := qMul (p 5)
          (qAdd (qAdd (qAdd (qAdd (qMul (qOfInt 15) a5) (qMul (qMul (qOfInt 50) a4) d))
            (qMul (qMul (qOfInt 60) a3) d2)) (qMul (qMul (qOfInt 30) a2) d3))
            (qMul (qMul (qOfInt 5) a) d4))
        let t6 := qMul (p 6)
          (qAdd (qAdd (qAdd (qAdd (qMul (qOfInt 15) a6) (qMul (qMul (qOfInt 60) a5) d))
            (qMul (qMul (qOfInt 90) a4) d2)) (qMul (qMul (qOfInt 60) a3) d3))
            (qMul (qMul (qOfInt 15) a2) d4))
        qAdd (qAdd (qAdd (qAdd (qAdd (qAdd t0 t1) t2) t3) t4) t5) t6
    | 5 =>
        let t0 := qMul (qOfInt 6) (p 0)
        let t1 := qMul (p 1) (qAdd (qMul (qOfInt 6) a) (qMul (qOfInt 5) d))
        let t2 := qMul (p 2)
          (qAdd (qAdd (qMul (qOfInt 6) a2) (qMul (qMul (qOfInt 10) a) d)) (qMul (qOfInt 4) d2))
        let t3 := qMul (p 3)
          (qAdd (qAdd (qAdd (qMul (qOfInt 6) a3) (qMul (qMul (qOfInt 15) a2) d))
            (qMul (qMul (qOfInt 12) a) d2)) (qMul (qOfInt 3) d3))
        let t4 := qMul (p 4)
          (qAdd (qAdd (qAdd (qAdd (qMul (qOfInt 6) a4) (qMul (qMul (qOfInt 20) a3) d))
            (qMul (qMul (qOfInt 24) a2) d2)) (qMul (qMul (qOfInt 12) a) d3))
            (qMul (qOfInt 2) d4))
        let t5 := qMul (p 5)
          (qAdd (qAdd (qAdd (qAdd (qAdd (qMul (qOfInt 6) a5) (qMul (qMul (qOfInt 25) a4) d))
            (qMul (qMul (qOfInt 40) a3) d2)) (qMul (qMul (qOfInt 30) a2) d3))
            (qMul (qMul (qOfInt 10) a) d4)) d5)
        let t6 := qMul (p 6)
          (qAdd (qAdd (qAdd (qAdd (qAdd (qMul (qOfInt 6) a6) (qMul (qMul (qOfInt 30) a5) d))
            (qMul (qMul (qOfInt 60) a4) d2)) (qMul (qMul (qOfInt 60) a3) d3))
            (qMul (qMul (qOfInt 30) a2) d4)) (qMul (qMul (qOfInt 6) a) d5))
        qAdd (qAdd (qAdd (qAdd (qAdd (qAdd t0 t1) t2) t3) t4) t5) t6
    | _ =>
        qAdd (qAdd (qAdd (qAdd (qAdd (qAdd (p 0) (qMul (p 1) b)) (qMul (p 2) b2))
          (qMul (p 3) b3)) (qMul (p 4) b4)) (qMul (p 5) b5)) (qMul (p 6) b6)

lemma bernsteinCoeffs1D_den {p : Fin 7 → QPair} (hp : ∀ i, 0 < (p i).2)
    {a b : QPair} (ha : 0 < a.2) (hb : 0 < b.2) (j : Fin 7) :
    0 < (bernsteinCoeffs1D p a b j).2 := by
  have hd : 0 < (qSub b a).2 := qSub_den hb ha
  have ha2 := qMul_den ha ha; have ha3 := qMul_den ha2 ha; have ha4 := qMul_den ha3 ha
  have ha5 := qMul_den ha4 ha; have ha6 := qMul_den ha5 ha
  have hd2 := qMul_den hd hd; have hd3 := qMul_den hd2 hd; have hd4 := qMul_den hd3 hd
  have hd5 := qMul_den hd4 hd
  have hb2 := qMul_den hb hb; have hb3 := qMul_den hb2 hb; have hb4 := qMul_den hb3 hb
  have hb5 := qMul_den hb4 hb; have hb6 := qMul_den hb5 hb
  have h1 := qOfInt_den
  have hp0 := hp 0; have hp1 := hp 1; have hp2 := hp 2; have hp3 := hp 3
  have hp4 := hp 4; have hp5 := hp 5; have hp6 := hp 6
  fin_cases j <;>
    (simp only [bernsteinCoeffs1D]; repeat first | apply qAdd_den | exact h1 _ | assumption)

lemma qToRat_sum7 {a0 a1 a2 a3 a4 a5 a6 : QPair}
    (h0 : 0 < a0.2) (h1 : 0 < a1.2) (h2 : 0 < a2.2) (h3 : 0 < a3.2)
    (h4 : 0 < a4.2) (h5 : 0 < a5.2) (h6 : 0 < a6.2) :
    qToRat (qAdd (qAdd (qAdd (qAdd (qAdd (qAdd a0 a1) a2) a3) a4) a5) a6) =
      qToRat a0 + qToRat a1 + qToRat a2 + qToRat a3 + qToRat a4 + qToRat a5 + qToRat a6 := by
  have d01 := qAdd_den h0 h1
  have d02 := qAdd_den d01 h2
  have d03 := qAdd_den d02 h3
  have d04 := qAdd_den d03 h4
  have d05 := qAdd_den d04 h5
  rw [qToRat_add d05 h6, qToRat_add d04 h5, qToRat_add d03 h4, qToRat_add d02 h3,
    qToRat_add d01 h2, qToRat_add h0 h1]

private lemma qToRat_bernsteinCoeffs1D_0 {p : Fin 7 → QPair} (hp : ∀ i, 0 < (p i).2)
    {a b : QPair} (ha : 0 < a.2) :
    qToRat (bernsteinCoeffs1D p a b 0) =
      bernsteinCoeffs1DRat (fun i ↦ qToRat (p i)) (qToRat a) (qToRat b) 0 := by
  have ha2 := qMul_den ha ha; have ha3 := qMul_den ha2 ha; have ha4 := qMul_den ha3 ha
  have ha5 := qMul_den ha4 ha; have ha6 := qMul_den ha5 ha
  simp only [bernsteinCoeffs1D, bernsteinCoeffs1DRat, Fin.val_zero]
  rw [qToRat_sum7 (hp 0) (qMul_den (hp 1) ha) (qMul_den (hp 2) ha2) (qMul_den (hp 3) ha3)
    (qMul_den (hp 4) ha4) (qMul_den (hp 5) ha5) (qMul_den (hp 6) ha6),
    qToRat_mul (hp 1) ha, qToRat_mul (hp 2) ha2, qToRat_mul (hp 3) ha3, qToRat_mul (hp 4) ha4,
    qToRat_mul (hp 5) ha5, qToRat_mul (hp 6) ha6,
    qToRat_mul ha5 ha, qToRat_mul ha4 ha, qToRat_mul ha3 ha, qToRat_mul ha2 ha, qToRat_mul ha ha]

private lemma qToRat_bernsteinCoeffs1D_1 {p : Fin 7 → QPair} (hp : ∀ i, 0 < (p i).2)
    {a b : QPair} (ha : 0 < a.2) (hb : 0 < b.2) :
    qToRat (bernsteinCoeffs1D p a b 1) =
      bernsteinCoeffs1DRat (fun i ↦ qToRat (p i)) (qToRat a) (qToRat b) 1 := by
  have hd : 0 < (qSub b a).2 := qSub_den hb ha
  have ha2 := qMul_den ha ha; have ha3 := qMul_den ha2 ha; have ha4 := qMul_den ha3 ha
  have ha5 := qMul_den ha4 ha; have ha6 := qMul_den ha5 ha
  have h1 := qOfInt_den
  have hp0 := hp 0; have hp1 := hp 1; have hp2 := hp 2; have hp3 := hp 3
  have hp4 := hp 4; have hp5 := hp 5; have hp6 := hp 6
  simp only [bernsteinCoeffs1D, bernsteinCoeffs1DRat, Fin.val_one]
  rw [qToRat_sum7 (qMul_den (h1 6) hp0)
    (qMul_den hp1 (qAdd_den (qMul_den (h1 6) ha) hd))
    (qMul_den hp2 (qAdd_den (qMul_den (h1 6) ha2) (qMul_den (qMul_den (h1 2) ha) hd)))
    (qMul_den hp3 (qAdd_den (qMul_den (h1 6) ha3) (qMul_den (qMul_den (h1 3) ha2) hd)))
    (qMul_den hp4 (qAdd_den (qMul_den (h1 6) ha4) (qMul_den (qMul_den (h1 4) ha3) hd)))
    (qMul_den hp5 (qAdd_den (qMul_den (h1 6) ha5) (qMul_den (qMul_den (h1 5) ha4) hd)))
    (qMul_den hp6 (qAdd_den (qMul_den (h1 6) ha6) (qMul_den (qMul_den (h1 6) ha5) hd)))]
  repeat' first
    | rw [qToRat_ofInt] | rw [qToRat_add] | rw [qToRat_mul] | rw [qToRat_sub]
    | apply qAdd_den | exact h1 _ | assumption
  push_cast; ring

private lemma qToRat_bernsteinCoeffs1D_2 {p : Fin 7 → QPair} (hp : ∀ i, 0 < (p i).2)
    {a b : QPair} (ha : 0 < a.2) (hb : 0 < b.2) :
    qToRat (bernsteinCoeffs1D p a b 2) =
      bernsteinCoeffs1DRat (fun i ↦ qToRat (p i)) (qToRat a) (qToRat b) 2 := by
  have hd : 0 < (qSub b a).2 := qSub_den hb ha
  have ha2 := qMul_den ha ha; have ha3 := qMul_den ha2 ha; have ha4 := qMul_den ha3 ha
  have ha5 := qMul_den ha4 ha; have ha6 := qMul_den ha5 ha
  have hd2 := qMul_den hd hd
  have h1 := qOfInt_den
  have hp0 := hp 0; have hp1 := hp 1; have hp2 := hp 2; have hp3 := hp 3
  have hp4 := hp 4; have hp5 := hp 5; have hp6 := hp 6
  simp only [bernsteinCoeffs1D, bernsteinCoeffs1DRat, Fin.val_two]
  rw [qToRat_sum7 (qMul_den (h1 15) hp0)
    (qMul_den hp1 (qAdd_den (qMul_den (h1 15) ha) (qMul_den (h1 5) hd)))
    (qMul_den hp2
      (qAdd_den (qAdd_den (qMul_den (h1 15) ha2) (qMul_den (qMul_den (h1 10) ha) hd)) hd2))
    (qMul_den hp3 (qAdd_den (qAdd_den (qMul_den (h1 15) ha3) (qMul_den (qMul_den (h1 15) ha2) hd))
      (qMul_den (qMul_den (h1 3) ha) hd2)))
    (qMul_den hp4 (qAdd_den (qAdd_den (qMul_den (h1 15) ha4) (qMul_den (qMul_den (h1 20) ha3) hd))
      (qMul_den (qMul_den (h1 6) ha2) hd2)))
    (qMul_den hp5 (qAdd_den (qAdd_den (qMul_den (h1 15) ha5) (qMul_den (qMul_den (h1 25) ha4) hd))
      (qMul_den (qMul_den (h1 10) ha3) hd2)))
    (qMul_den hp6 (qAdd_den (qAdd_den (qMul_den (h1 15) ha6) (qMul_den (qMul_den (h1 30) ha5) hd))
      (qMul_den (qMul_den (h1 15) ha4) hd2)))]
  repeat' first
    | rw [qToRat_ofInt] | rw [qToRat_add] | rw [qToRat_mul] | rw [qToRat_sub]
    | apply qAdd_den | exact h1 _ | assumption
  push_cast; ring

private lemma qToRat_bernsteinCoeffs1D_3 {p : Fin 7 → QPair} (hp : ∀ i, 0 < (p i).2)
    {a b : QPair} (ha : 0 < a.2) (hb : 0 < b.2) :
    qToRat (bernsteinCoeffs1D p a b 3) =
      bernsteinCoeffs1DRat (fun i ↦ qToRat (p i)) (qToRat a) (qToRat b) 3 := by
  have hd : 0 < (qSub b a).2 := qSub_den hb ha
  have ha2 := qMul_den ha ha; have ha3 := qMul_den ha2 ha; have ha4 := qMul_den ha3 ha
  have ha5 := qMul_den ha4 ha; have ha6 := qMul_den ha5 ha
  have hd2 := qMul_den hd hd; have hd3 := qMul_den hd2 hd
  have h1 := qOfInt_den
  have hp0 := hp 0; have hp1 := hp 1; have hp2 := hp 2; have hp3 := hp 3
  have hp4 := hp 4; have hp5 := hp 5; have hp6 := hp 6
  simp only [bernsteinCoeffs1D, bernsteinCoeffs1DRat]; norm_num
  rw [qToRat_sum7 (qMul_den (h1 20) hp0)
    (qMul_den hp1 (qAdd_den (qMul_den (h1 20) ha) (qMul_den (h1 10) hd)))
    (qMul_den hp2 (qAdd_den (qAdd_den (qMul_den (h1 20) ha2) (qMul_den (qMul_den (h1 20) ha) hd))
      (qMul_den (h1 4) hd2)))
    (qMul_den hp3 (qAdd_den (qAdd_den (qAdd_den (qMul_den (h1 20) ha3)
      (qMul_den (qMul_den (h1 30) ha2) hd)) (qMul_den (qMul_den (h1 12) ha) hd2)) hd3))
    (qMul_den hp4 (qAdd_den (qAdd_den (qAdd_den (qMul_den (h1 20) ha4)
      (qMul_den (qMul_den (h1 40) ha3) hd)) (qMul_den (qMul_den (h1 24) ha2) hd2))
      (qMul_den (qMul_den (h1 4) ha) hd3)))
    (qMul_den hp5 (qAdd_den (qAdd_den (qAdd_den (qMul_den (h1 20) ha5)
      (qMul_den (qMul_den (h1 50) ha4) hd)) (qMul_den (qMul_den (h1 40) ha3) hd2))
      (qMul_den (qMul_den (h1 10) ha2) hd3)))
    (qMul_den hp6 (qAdd_den (qAdd_den (qAdd_den (qMul_den (h1 20) ha6)
      (qMul_den (qMul_den (h1 60) ha5) hd)) (qMul_den (qMul_den (h1 60) ha4) hd2))
      (qMul_den (qMul_den (h1 20) ha3) hd3)))]
  repeat' first
    | rw [qToRat_ofInt] | rw [qToRat_add] | rw [qToRat_mul] | rw [qToRat_sub]
    | apply qAdd_den | exact h1 _ | assumption
  push_cast; ring

private lemma qToRat_bernsteinCoeffs1D_4 {p : Fin 7 → QPair} (hp : ∀ i, 0 < (p i).2)
    {a b : QPair} (ha : 0 < a.2) (hb : 0 < b.2) :
    qToRat (bernsteinCoeffs1D p a b 4) =
      bernsteinCoeffs1DRat (fun i ↦ qToRat (p i)) (qToRat a) (qToRat b) 4 := by
  have hd : 0 < (qSub b a).2 := qSub_den hb ha
  have ha2 := qMul_den ha ha; have ha3 := qMul_den ha2 ha; have ha4 := qMul_den ha3 ha
  have ha5 := qMul_den ha4 ha; have ha6 := qMul_den ha5 ha
  have hd2 := qMul_den hd hd; have hd3 := qMul_den hd2 hd; have hd4 := qMul_den hd3 hd
  have h1 := qOfInt_den
  have hp0 := hp 0; have hp1 := hp 1; have hp2 := hp 2; have hp3 := hp 3
  have hp4 := hp 4; have hp5 := hp 5; have hp6 := hp 6
  simp only [bernsteinCoeffs1D, bernsteinCoeffs1DRat]; norm_num
  rw [qToRat_sum7 (qMul_den (h1 15) hp0)
    (qMul_den hp1 (qAdd_den (qMul_den (h1 15) ha) (qMul_den (h1 10) hd)))
    (qMul_den hp2 (qAdd_den (qAdd_den (qMul_den (h1 15) ha2) (qMul_den (qMul_den (h1 20) ha) hd))
      (qMul_den (h1 6) hd2)))
    (qMul_den hp3 (qAdd_den (qAdd_den (qAdd_den (qMul_den (h1 15) ha3)
      (qMul_den (qMul_den (h1 30) ha2) hd)) (qMul_den (qMul_den (h1 18) ha) hd2))
      (qMul_den (h1 3) hd3)))
    (qMul_den hp4 (qAdd_den (qAdd_den (qAdd_den (qAdd_den (qMul_den (h1 15) ha4)
      (qMul_den (qMul_den (h1 40) ha3) hd)) (qMul_den (qMul_den (h1 36) ha2) hd2))
      (qMul_den (qMul_den (h1 12) ha) hd3)) hd4))
    (qMul_den hp5 (qAdd_den (qAdd_den (qAdd_den (qAdd_den (qMul_den (h1 15) ha5)
      (qMul_den (qMul_den (h1 50) ha4) hd)) (qMul_den (qMul_den (h1 60) ha3) hd2))
      (qMul_den (qMul_den (h1 30) ha2) hd3)) (qMul_den (qMul_den (h1 5) ha) hd4)))
    (qMul_den hp6 (qAdd_den (qAdd_den (qAdd_den (qAdd_den (qMul_den (h1 15) ha6)
      (qMul_den (qMul_den (h1 60) ha5) hd)) (qMul_den (qMul_den (h1 90) ha4) hd2))
      (qMul_den (qMul_den (h1 60) ha3) hd3)) (qMul_den (qMul_den (h1 15) ha2) hd4)))]
  repeat' first
    | rw [qToRat_ofInt] | rw [qToRat_add] | rw [qToRat_mul] | rw [qToRat_sub]
    | apply qAdd_den | exact h1 _ | assumption
  push_cast; ring

private lemma qToRat_bernsteinCoeffs1D_5 {p : Fin 7 → QPair} (hp : ∀ i, 0 < (p i).2)
    {a b : QPair} (ha : 0 < a.2) (hb : 0 < b.2) :
    qToRat (bernsteinCoeffs1D p a b 5) =
      bernsteinCoeffs1DRat (fun i ↦ qToRat (p i)) (qToRat a) (qToRat b) 5 := by
  have hd : 0 < (qSub b a).2 := qSub_den hb ha
  have ha2 := qMul_den ha ha; have ha3 := qMul_den ha2 ha; have ha4 := qMul_den ha3 ha
  have ha5 := qMul_den ha4 ha; have ha6 := qMul_den ha5 ha
  have hd2 := qMul_den hd hd; have hd3 := qMul_den hd2 hd; have hd4 := qMul_den hd3 hd
  have hd5 := qMul_den hd4 hd
  have h1 := qOfInt_den
  have hp0 := hp 0; have hp1 := hp 1; have hp2 := hp 2; have hp3 := hp 3
  have hp4 := hp 4; have hp5 := hp 5; have hp6 := hp 6
  simp only [bernsteinCoeffs1D, bernsteinCoeffs1DRat]; norm_num
  rw [qToRat_sum7 (qMul_den (h1 6) hp0)
    (qMul_den hp1 (qAdd_den (qMul_den (h1 6) ha) (qMul_den (h1 5) hd)))
    (qMul_den hp2 (qAdd_den (qAdd_den (qMul_den (h1 6) ha2) (qMul_den (qMul_den (h1 10) ha) hd))
      (qMul_den (h1 4) hd2)))
    (qMul_den hp3 (qAdd_den (qAdd_den (qAdd_den (qMul_den (h1 6) ha3)
      (qMul_den (qMul_den (h1 15) ha2) hd)) (qMul_den (qMul_den (h1 12) ha) hd2))
      (qMul_den (h1 3) hd3)))
    (qMul_den hp4 (qAdd_den (qAdd_den (qAdd_den (qAdd_den (qMul_den (h1 6) ha4)
      (qMul_den (qMul_den (h1 20) ha3) hd)) (qMul_den (qMul_den (h1 24) ha2) hd2))
      (qMul_den (qMul_den (h1 12) ha) hd3)) (qMul_den (h1 2) hd4)))
    (qMul_den hp5 (qAdd_den (qAdd_den (qAdd_den (qAdd_den (qAdd_den (qMul_den (h1 6) ha5)
      (qMul_den (qMul_den (h1 25) ha4) hd)) (qMul_den (qMul_den (h1 40) ha3) hd2))
      (qMul_den (qMul_den (h1 30) ha2) hd3)) (qMul_den (qMul_den (h1 10) ha) hd4)) hd5))
    (qMul_den hp6 (qAdd_den (qAdd_den (qAdd_den (qAdd_den (qAdd_den (qMul_den (h1 6) ha6)
      (qMul_den (qMul_den (h1 30) ha5) hd)) (qMul_den (qMul_den (h1 60) ha4) hd2))
      (qMul_den (qMul_den (h1 60) ha3) hd3)) (qMul_den (qMul_den (h1 30) ha2) hd4))
      (qMul_den (qMul_den (h1 6) ha) hd5)))]
  repeat' first
    | rw [qToRat_ofInt] | rw [qToRat_add] | rw [qToRat_mul] | rw [qToRat_sub]
    | apply qAdd_den | exact h1 _ | assumption
  push_cast; ring

private lemma qToRat_bernsteinCoeffs1D_6 {p : Fin 7 → QPair} (hp : ∀ i, 0 < (p i).2)
    {a b : QPair} (hb : 0 < b.2) :
    qToRat (bernsteinCoeffs1D p a b 6) =
      bernsteinCoeffs1DRat (fun i ↦ qToRat (p i)) (qToRat a) (qToRat b) 6 := by
  have hb2 := qMul_den hb hb; have hb3 := qMul_den hb2 hb; have hb4 := qMul_den hb3 hb
  have hb5 := qMul_den hb4 hb; have hb6 := qMul_den hb5 hb
  simp only [bernsteinCoeffs1D, bernsteinCoeffs1DRat]
  rw [qToRat_sum7 (hp 0) (qMul_den (hp 1) hb) (qMul_den (hp 2) hb2) (qMul_den (hp 3) hb3)
    (qMul_den (hp 4) hb4) (qMul_den (hp 5) hb5) (qMul_den (hp 6) hb6),
    qToRat_mul (hp 1) hb, qToRat_mul (hp 2) hb2, qToRat_mul (hp 3) hb3, qToRat_mul (hp 4) hb4,
    qToRat_mul (hp 5) hb5, qToRat_mul (hp 6) hb6,
    qToRat_mul hb5 hb, qToRat_mul hb4 hb, qToRat_mul hb3 hb, qToRat_mul hb2 hb, qToRat_mul hb hb]

lemma qToRat_bernsteinCoeffs1D {p : Fin 7 → QPair} (hp : ∀ i, 0 < (p i).2)
    {a b : QPair} (ha : 0 < a.2) (hb : 0 < b.2) (j : Fin 7) :
    qToRat (bernsteinCoeffs1D p a b j) =
      bernsteinCoeffs1DRat (fun i ↦ qToRat (p i)) (qToRat a) (qToRat b) j := by
  fin_cases j
  · exact qToRat_bernsteinCoeffs1D_0 hp ha
  · exact qToRat_bernsteinCoeffs1D_1 hp ha hb
  · exact qToRat_bernsteinCoeffs1D_2 hp ha hb
  · exact qToRat_bernsteinCoeffs1D_3 hp ha hb
  · exact qToRat_bernsteinCoeffs1D_4 hp ha hb
  · exact qToRat_bernsteinCoeffs1D_5 hp ha hb
  · exact qToRat_bernsteinCoeffs1D_6 hp hb

lemma evalPoly1D_affine_eq_bernsteinEval1D (p : Fin 7 → QPair) (hp : ∀ i, 0 < (p i).2)
    (a b : QPair) (ha : 0 < a.2) (hb : 0 < b.2) (t : ℝ) :
    evalPoly1D p ((qToRat a : ℝ) + ((qToRat b : ℝ) - (qToRat a : ℝ)) * t) =
      bernsteinEval1D (List.ofFn (fun j ↦ qToRat (bernsteinCoeffs1D p a b j))) t := by
  rw [evalPoly1D_eq_qToRat, bernsteinEval1D_ofFn, Fin.sum_univ_seven, Fin.sum_univ_seven]
  simp only [qToRat_bernsteinCoeffs1D hp ha hb, bernsteinCoeffs1DRat]
  push_cast
  norm_num
  ring

/-- Check that `ivs` contiguously covers `[u0, u1]` with strictly positive 1D Bernstein
coefficients on every subinterval. -/
def checkIntervals1DList (p : Fin 7 → QPair) (u0 u1 : QPair) : List (QPair × QPair) → Bool
  | [] => false
  | [(a, b)] =>
      qEq u0 a && qLt a b && qEq b u1 &&
      (List.finRange 7).all (fun j ↦ qPos (bernsteinCoeffs1D p a b j))
  | (a, b) :: c :: rest =>
      qEq u0 a && qLt a b &&
      (List.finRange 7).all (fun j ↦ qPos (bernsteinCoeffs1D p a b j)) &&
      checkIntervals1DList p b u1 (c :: rest)

/-- Check polynomial denominator positivity and contiguous positive Bernstein intervals on
`[u0, u1]`. -/
def checkIntervals1D (p : Fin 7 → QPair) (u0 u1 : QPair) (ivs : List (QPair × QPair)) : Bool :=
  decide (0 < u0.2 ∧ 0 < u1.2) &&
  (List.finRange 7).all (fun i ↦ decide (0 < (p i).2)) &&
  checkIntervals1DList p u0 u1 ivs

private lemma pos_on_Icc_of_checkIntervals1DList (p : Fin 7 → QPair) (hp : ∀ i, 0 < (p i).2)
    (u0 u1 : QPair) (ivs : List (QPair × QPair))
    (hcheck : checkIntervals1DList p u0 u1 ivs = true) :
    ∀ x ∈ Set.Icc (qToRat u0 : ℝ) (qToRat u1 : ℝ), 0 < evalPoly1D p x := by
  induction ivs generalizing u0 with
  | nil => simp [checkIntervals1DList] at hcheck
  | cons hd tl ih =>
      rcases hd with ⟨a, b⟩
      cases tl with
      | nil =>
          simp only [checkIntervals1DList, Bool.and_eq_true, List.all_eq_true,
            List.mem_finRange, forall_true_left] at hcheck
          rcases hcheck with ⟨⟨⟨heq1, hlt⟩, heq2⟩, hall⟩
          have ha_den : 0 < a.2 := by
            simp only [qLt, decide_eq_true_eq] at hlt; exact hlt.1
          have hb_den : 0 < b.2 := by
            simp only [qLt, decide_eq_true_eq] at hlt; exact hlt.2.1
          have heq1' : qToRat u0 = qToRat a := qEq_sound heq1
          have heq2' : qToRat b = qToRat u1 := qEq_sound heq2
          rw [heq1', ← heq2']
          refine pos_on_Icc_of_bernstein1D (by exact_mod_cast qLt_sound hlt)
            (evalPoly1D_affine_eq_bernsteinEval1D p hp a b ha_den hb_den) (by simp) fun q hq ↦ ?_
          rw [List.mem_ofFn] at hq
          rcases hq with ⟨j, rfl⟩
          exact qPos_sound (hall j)
      | cons hd2 rest =>
          simp only [checkIntervals1DList, Bool.and_eq_true, List.all_eq_true,
            List.mem_finRange, forall_true_left] at hcheck
          rcases hcheck with ⟨⟨⟨heq1, hlt⟩, hall⟩, hrest⟩
          have ha_den : 0 < a.2 := by
            simp only [qLt, decide_eq_true_eq] at hlt; exact hlt.1
          have hb_den : 0 < b.2 := by
            simp only [qLt, decide_eq_true_eq] at hlt; exact hlt.2.1
          have heq1' : qToRat u0 = qToRat a := qEq_sound heq1
          rw [heq1']
          refine pos_on_Icc_split ?_ (ih b hrest)
          refine pos_on_Icc_of_bernstein1D (by exact_mod_cast qLt_sound hlt)
            (evalPoly1D_affine_eq_bernsteinEval1D p hp a b ha_den hb_den) (by simp) fun q hq ↦ ?_
          rw [List.mem_ofFn] at hq
          rcases hq with ⟨j, rfl⟩
          exact qPos_sound (hall j)

theorem pos_on_Icc_of_checkIntervals1D (p : Fin 7 → QPair) (u0 u1 : QPair)
    (ivs : List (QPair × QPair)) (hcheck : checkIntervals1D p u0 u1 ivs = true) :
    ∀ x ∈ Set.Icc (qToRat u0 : ℝ) (qToRat u1 : ℝ), 0 < evalPoly1D p x := by
  simp only [checkIntervals1D, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, forall_true_left] at hcheck
  rcases hcheck with ⟨⟨_, hp⟩, hlist⟩
  exact pos_on_Icc_of_checkIntervals1DList p hp u0 u1 ivs hlist

theorem pos_on_Ici_of_checkIntervals1D (p : Fin 7 → QPair)
    (ivs02 ivsInf : List (QPair × QPair))
    (h02 : checkIntervals1D p (0, 1) (2, 1) ivs02 = true)
    (hinf : checkIntervals1D (revPoly1D p) (0, 1) (1, 2) ivsInf = true) :
    ∀ t : ℝ, 0 ≤ t → 0 < evalPoly1D p t := by
  intro t ht0
  have hq0 : (qToRat (0, 1) : ℝ) = 0 := by simp [qToRat_def]
  have hq2 : (qToRat (2, 1) : ℝ) = 2 := by simp [qToRat_def]
  have hq12 : (qToRat (1, 2) : ℝ) = 1 / 2 := by simp [qToRat_def]
  rcases le_or_gt t 2 with ht2 | ht2
  · have hmem : t ∈ Set.Icc (qToRat (0, 1) : ℝ) (qToRat (2, 1) : ℝ) := by
      rw [hq0, hq2]; exact ⟨ht0, ht2⟩
    exact pos_on_Icc_of_checkIntervals1D p (0, 1) (2, 1) ivs02 h02 t hmem
  · have ht_pos : 0 < t := by linarith
    have hinv_mem : 1 / t ∈ Set.Icc (qToRat (0, 1) : ℝ) (qToRat (1, 2) : ℝ) := by
      rw [hq0, hq12]
      exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) ht2.le⟩
    have hrev :=
      pos_on_Icc_of_checkIntervals1D (revPoly1D p) (0, 1) (1, 2) ivsInf hinf (1 / t) hinv_mem
    have hmul : 0 < t ^ 6 * evalPoly1D (revPoly1D p) (1 / t) := mul_pos (pow_pos ht_pos 6) hrev
    rwa [evalPoly1D_revPoly1D p ht_pos.ne'] at hmul

/-! ### 2. Exact Rational 2D Bernstein Box Verifier -/

/-- Evaluate a bivariate polynomial `P : Fin 7 → Fin 7 → QPair` of bidegree `≤ (6, 6)` on `ℝ × ℝ`.
-/
noncomputable def evalBivPoly (P : Fin 7 → Fin 7 → QPair) (x y : ℝ) : ℝ :=
  ∑ i : Fin 7, ∑ j : Fin 7, ((P i j).1 : ℝ) / ((P i j).2 : ℝ) * x ^ i.val * y ^ j.val

lemma evalBivPoly_def (P : Fin 7 → Fin 7 → QPair) (x y : ℝ) :
    evalBivPoly P x y =
      ∑ i : Fin 7, ∑ j : Fin 7, ((P i j).1 : ℝ) / ((P i j).2 : ℝ) * x ^ i.val * y ^ j.val :=
  rfl

lemma evalBivPoly_eq_qToRat (P : Fin 7 → Fin 7 → QPair) (x y : ℝ) :
    evalBivPoly P x y = ∑ i : Fin 7, ∑ j : Fin 7, (qToRat (P i j) : ℝ) * x ^ i.val * y ^ j.val := by
  simp [evalBivPoly_def, qToRat_def]

/-- Degree-6 reciprocal in the second variable `(revPoly2D P) i j = P i (6 - j)`. -/
def revPoly2D (P : Fin 7 → Fin 7 → QPair) : Fin 7 → Fin 7 → QPair :=
  fun i j ↦ P i ⟨6 - j.val, by omega⟩

lemma evalBivPoly_revPoly2D (P : Fin 7 → Fin 7 → QPair) (p : ℝ) {t : ℝ} (ht : t ≠ 0) :
    t ^ 6 * evalBivPoly (revPoly2D P) p (1 / t) = evalBivPoly P p t := by
  simp only [evalBivPoly_def, revPoly2D, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 := evalPoly1D_revPoly1D (fun j ↦ P i j) ht
  simp only [evalPoly1D_def, revPoly1D, Finset.mul_sum] at h1
  calc ∑ j : Fin 7, t ^ 6 *
          (((P i ⟨6 - j.val, by omega⟩).1 : ℝ) / ((P i ⟨6 - j.val, by omega⟩).2 : ℝ) *
            p ^ i.val * (1 / t) ^ j.val)
      = (∑ j : Fin 7, t ^ 6 *
          (((P i ⟨6 - j.val, by omega⟩).1 : ℝ) / ((P i ⟨6 - j.val, by omega⟩).2 : ℝ) *
            (1 / t) ^ j.val)) * p ^ i.val := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (∑ j : Fin 7, ((P i j).1 : ℝ) / ((P i j).2 : ℝ) * t ^ j.val) * p ^ i.val := by rw [h1]
    _ = ∑ j : Fin 7, ((P i j).1 : ℝ) / ((P i j).2 : ℝ) * p ^ i.val * t ^ j.val := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Intermediate 1D Bernstein transform along the first coordinate. -/
def bernsteinStep1 (P : Fin 7 → Fin 7 → QPair) (u0 u1 : QPair) : Fin 7 → Fin 7 → QPair :=
  fun i j ↦ bernsteinCoeffs1D (fun a ↦ P a j) u0 u1 i

/-- Bivariate affine Bernstein coefficient transform of `P` on `[u0, u1] × [v0, v1]`. -/
def bernsteinCoeffs2D (P : Fin 7 → Fin 7 → QPair) (u0 u1 v0 v1 : QPair) :
    Fin 7 → Fin 7 → QPair :=
  fun i j ↦ bernsteinCoeffs1D (fun b ↦ bernsteinStep1 P u0 u1 i b) v0 v1 j

lemma bernsteinStep1_den {P : Fin 7 → Fin 7 → QPair} (hP : ∀ i j, 0 < (P i j).2)
    {u0 u1 : QPair} (hu0 : 0 < u0.2) (hu1 : 0 < u1.2) (i j : Fin 7) :
    0 < (bernsteinStep1 P u0 u1 i j).2 :=
  bernsteinCoeffs1D_den (fun a ↦ hP a j) hu0 hu1 i

lemma evalBivPoly_affine_eq_bernsteinEval2D (P : Fin 7 → Fin 7 → QPair)
    (hP : ∀ i j, 0 < (P i j).2)
    (u0 u1 v0 v1 : QPair) (hu0 : 0 < u0.2) (hu1 : 0 < u1.2) (hv0 : 0 < v0.2) (hv1 : 0 < v1.2)
    (s r : ℝ) :
    evalBivPoly P ((qToRat u0 : ℝ) + ((qToRat u1 : ℝ) - (qToRat u0 : ℝ)) * s)
      ((qToRat v0 : ℝ) + ((qToRat v1 : ℝ) - (qToRat v0 : ℝ)) * r) =
      bernsteinEval2D 6 6 (fun i j ↦ qToRat (bernsteinCoeffs2D P u0 u1 v0 v1 i j)) s r := by
  set x := (qToRat u0 : ℝ) + ((qToRat u1 : ℝ) - (qToRat u0 : ℝ)) * s
  set y := (qToRat v0 : ℝ) + ((qToRat v1 : ℝ) - (qToRat v0 : ℝ)) * r
  have h1 : evalBivPoly P x y =
      ∑ i : Fin 7, s ^ i.val * (1 - s) ^ (6 - i.val) *
        evalPoly1D (fun b ↦ bernsteinStep1 P u0 u1 i b) y := by
    calc evalBivPoly P x y
        = ∑ j : Fin 7, evalPoly1D (fun a ↦ P a j) x * y ^ j.val := by
            rw [evalBivPoly_eq_qToRat, Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [evalPoly1D_eq_qToRat, Finset.sum_mul]
      _ = ∑ j : Fin 7,
            bernsteinEval1D (List.ofFn (fun i ↦ qToRat (bernsteinStep1 P u0 u1 i j))) s *
              y ^ j.val := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [evalPoly1D_affine_eq_bernsteinEval1D (fun a ↦ P a j) (fun a ↦ hP a j)
              u0 u1 hu0 hu1]; rfl
      _ = ∑ i : Fin 7, s ^ i.val * (1 - s) ^ (6 - i.val) *
            evalPoly1D (fun b ↦ bernsteinStep1 P u0 u1 i b) y := by
            simp_rw [bernsteinEval1D_ofFn, Finset.sum_mul, evalPoly1D_eq_qToRat, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, bernsteinEval2D_eq_sum_bernsteinEval1D]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [evalPoly1D_affine_eq_bernsteinEval1D (fun b ↦ bernsteinStep1 P u0 u1 i b)
    (fun b ↦ bernsteinStep1_den hP hu0 hu1 i b) v0 v1 hv0 hv1]; rfl

/-- Coordinate box `[a0, a1] × [b0, b1]` encoded as `(a0, a1, b0, b1)`. -/
abbrev Box2D := QPair × QPair × QPair × QPair

/-- Check whether box `b` contains `[u0, u1] × [v0, v1]`. -/
def boxContains (b : Box2D) (u0 u1 v0 v1 : QPair) : Bool :=
  qLe b.1 u0 && qLe u1 b.2.1 && qLe b.2.2.1 v0 && qLe v1 b.2.2.2

/-- Find an interior horizontal split point from box endpoints in `(u0, u1)`. -/
def findSplitU (u0 u1 : QPair) : List Box2D → Option QPair
  | [] => none
  | b :: bs =>
      if qLt u0 b.1 && qLt b.1 u1 then some b.1
      else if qLt u0 b.2.1 && qLt b.2.1 u1 then some b.2.1
      else findSplitU u0 u1 bs

/-- Find an interior vertical split point from box endpoints in `(v0, v1)`. -/
def findSplitV (v0 v1 : QPair) : List Box2D → Option QPair
  | [] => none
  | b :: bs =>
      if qLt v0 b.2.2.1 && qLt b.2.2.1 v1 then some b.2.2.1
      else if qLt v0 b.2.2.2 && qLt b.2.2.2 v1 then some b.2.2.2
      else findSplitV v0 v1 bs

/-- Recursive 2D rectangle coverage checker with explicit step bound `fuel`. -/
def coversBox2D : ℕ → QPair → QPair → QPair → QPair → List Box2D → Bool
  | 0, _, _, _, _, _ => false
  | fuel + 1, u0, u1, v0, v1, boxes =>
      if qLt u1 u0 || qLt v1 v0 then true
      else if boxes.any (fun b ↦ boxContains b u0 u1 v0 v1) then true
      else match findSplitU u0 u1 boxes with
        | some um =>
            let left := boxes.filter (fun b ↦ qLt b.1 um && qLt u0 b.2.1)
            let right := boxes.filter (fun b ↦ qLt b.1 u1 && qLt um b.2.1)
            coversBox2D fuel u0 um v0 v1 left && coversBox2D fuel um u1 v0 v1 right
        | none =>
            match findSplitV v0 v1 boxes with
            | some vm =>
                let bot := boxes.filter (fun b ↦ qLt b.2.2.1 vm && qLt v0 b.2.2.2)
                let top := boxes.filter (fun b ↦ qLt b.2.2.1 v1 && qLt vm b.2.2.2)
                coversBox2D fuel u0 u1 v0 vm bot && coversBox2D fuel u0 u1 vm v1 top
            | none => false

theorem coversBox2D_sound (fuel : ℕ) (u0 u1 v0 v1 : QPair) (boxes : List Box2D)
    (F : ℝ → ℝ → ℝ)
    (hbox : ∀ b ∈ boxes, ∀ p ∈ Set.Icc (qToRat b.1 : ℝ) (qToRat b.2.1),
      ∀ q ∈ Set.Icc (qToRat b.2.2.1 : ℝ) (qToRat b.2.2.2), 0 < F p q)
    (hcov : coversBox2D fuel u0 u1 v0 v1 boxes = true) :
    ∀ p ∈ Set.Icc (qToRat u0 : ℝ) (qToRat u1),
      ∀ q ∈ Set.Icc (qToRat v0 : ℝ) (qToRat v1), 0 < F p q := by
  induction fuel generalizing u0 u1 v0 v1 boxes with
  | zero => simp [coversBox2D] at hcov
  | succ n ih =>
      simp only [coversBox2D] at hcov
      split_ifs at hcov with hemp hcont
      · intro p hp q hq
        simp only [Bool.or_eq_true] at hemp
        rcases hemp with hu | hv
        · have : (qToRat u1 : ℝ) < qToRat u0 := by exact_mod_cast qLt_sound hu
          linarith [hp.1, hp.2]
        · have : (qToRat v1 : ℝ) < qToRat v0 := by exact_mod_cast qLt_sound hv
          linarith [hq.1, hq.2]
      · simp only [List.any_eq_true, boxContains, Bool.and_eq_true] at hcont
        rcases hcont with ⟨b, hb, ⟨⟨⟨ha0, ha1⟩, hb0⟩, hb1⟩⟩
        intro p hp q hq
        exact hbox b hb p ⟨le_trans (by exact_mod_cast qLe_sound ha0) hp.1,
          le_trans hp.2 (by exact_mod_cast qLe_sound ha1)⟩
          q ⟨le_trans (by exact_mod_cast qLe_sound hb0) hq.1,
            le_trans hq.2 (by exact_mod_cast qLe_sound hb1)⟩
      · cases hsu : findSplitU u0 u1 boxes with
        | some um =>
            rw [hsu] at hcov
            simp only [Bool.and_eq_true] at hcov
            refine pos_on_box_split_fst (um := (qToRat um : ℝ)) ?_ ?_
            · exact ih u0 um v0 v1 _ (fun b hb ↦ hbox b (List.mem_of_mem_filter hb)) hcov.1
            · exact ih um u1 v0 v1 _ (fun b hb ↦ hbox b (List.mem_of_mem_filter hb)) hcov.2
        | none =>
            rw [hsu] at hcov
            cases hsv : findSplitV v0 v1 boxes with
            | some vm =>
                rw [hsv] at hcov
                simp only [Bool.and_eq_true] at hcov
                refine pos_on_box_split_snd (vm := (qToRat vm : ℝ)) ?_ ?_
                · exact ih u0 u1 v0 vm _ (fun b hb ↦ hbox b (List.mem_of_mem_filter hb)) hcov.1
                · exact ih u0 u1 vm v1 _ (fun b hb ↦ hbox b (List.mem_of_mem_filter hb)) hcov.2
            | none => rw [hsv] at hcov; simp at hcov

/-- Check non-degeneracy and strict positivity of all `7 × 7` Bernstein coefficients on `b`. -/
def allBernstein2DPos (P : Fin 7 → Fin 7 → QPair) (b : Box2D) : Bool :=
  qLt b.1 b.2.1 && qLt b.2.2.1 b.2.2.2 &&
  (List.finRange 7).all fun i ↦ (List.finRange 7).all fun j ↦
    qPos (bernsteinCoeffs2D P b.1 b.2.1 b.2.2.1 b.2.2.2 i j)

/-- Check that `boxes` covers `[u0, u1] × [v0, v1]` with strictly positive 2D Bernstein
coefficients on every box. -/
def checkBoxes2D (P : Fin 7 → Fin 7 → QPair) (u0 u1 v0 v1 : QPair)
    (boxes : List Box2D) : Bool :=
  (List.finRange 7).all (fun i ↦ (List.finRange 7).all (fun j ↦ decide (0 < (P i j).2))) &&
  boxes.all (allBernstein2DPos P) &&
  coversBox2D (boxes.length * 4 + 2) u0 u1 v0 v1 boxes

theorem pos_on_box_of_checkBoxes2D (P : Fin 7 → Fin 7 → QPair) (u0 u1 v0 v1 : QPair)
    (boxes : List Box2D) (hcheck : checkBoxes2D P u0 u1 v0 v1 boxes = true) :
    ∀ p ∈ Set.Icc (qToRat u0 : ℝ) (qToRat u1),
      ∀ q ∈ Set.Icc (qToRat v0 : ℝ) (qToRat v1), 0 < evalBivPoly P p q := by
  simp only [checkBoxes2D, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, forall_true_left] at hcheck
  rcases hcheck with ⟨⟨hP, hall⟩, hcov⟩
  refine coversBox2D_sound _ u0 u1 v0 v1 boxes (evalBivPoly P) ?_ hcov
  intro b hb
  have hbi := hall b hb
  simp only [allBernstein2DPos, Bool.and_eq_true, List.all_eq_true,
    List.mem_finRange, forall_true_left] at hbi
  rcases hbi with ⟨⟨hu, hv⟩, hpos⟩
  have hb1 : 0 < b.1.2 := by simp only [qLt, decide_eq_true_eq] at hu; exact hu.1
  have hb2 : 0 < b.2.1.2 := by simp only [qLt, decide_eq_true_eq] at hu; exact hu.2.1
  have hb3 : 0 < b.2.2.1.2 := by simp only [qLt, decide_eq_true_eq] at hv; exact hv.1
  have hb4 : 0 < b.2.2.2.2 := by simp only [qLt, decide_eq_true_eq] at hv; exact hv.2.1
  refine pos_on_box_of_bernstein2D (by exact_mod_cast qLt_sound hu)
    (by exact_mod_cast qLt_sound hv)
    (evalBivPoly_affine_eq_bernsteinEval2D P hP b.1 b.2.1 b.2.2.1 b.2.2.2 hb1 hb2 hb3 hb4)
    fun i j ↦ ?_
  exact qPos_sound (hpos i j)

/-! ### 3. Local Quadratic Certificate Verifier -/

/-- Homogeneous degree-`deg` part of a bivariate rational polynomial `G`. -/
def homogPart2D (G : Fin 7 → Fin 7 → QPair) (deg : ℕ) (u v : ℝ) : ℝ :=
  ∑ i : Fin 7, ∑ j : Fin 7,
    if i.val + j.val = deg then (qToRat (G i j) : ℝ) * u ^ i.val * v ^ j.val else 0

/-- Sum 7 `QPair` terms `f 0 + ... + f 6`. -/
def fin7QSum (f : Fin 7 → QPair) : QPair :=
  qAdd (qAdd (qAdd (qAdd (qAdd (qAdd (f 0) (f 1)) (f 2)) (f 3)) (f 4)) (f 5)) (f 6)

lemma fin7QSum_def (f : Fin 7 → QPair) :
    fin7QSum f =
      qAdd (qAdd (qAdd (qAdd (qAdd (qAdd (f 0) (f 1)) (f 2)) (f 3)) (f 4)) (f 5)) (f 6) :=
  rfl

lemma fin7QSum_den {f : Fin 7 → QPair} (hf : ∀ i, 0 < (f i).2) : 0 < (fin7QSum f).2 :=
  qAdd_den (qAdd_den (qAdd_den (qAdd_den (qAdd_den (qAdd_den (hf 0) (hf 1)) (hf 2)) (hf 3))
    (hf 4)) (hf 5)) (hf 6)

lemma qToRat_fin7QSum {f : Fin 7 → QPair} (hf : ∀ i, 0 < (f i).2) :
    qToRat (fin7QSum f) = ∑ i : Fin 7, qToRat (f i) := by
  rw [fin7QSum, qToRat_sum7 (hf 0) (hf 1) (hf 2) (hf 3) (hf 4) (hf 5) (hf 6),
    Fin.sum_univ_seven]

/-- `ℓ¹` coefficient norm of the homogeneous degree-`deg` part of `G` in `QPair`. -/
def homogNorm1Q (G : Fin 7 → Fin 7 → QPair) (deg : ℕ) : QPair :=
  fin7QSum fun i ↦ fin7QSum fun j ↦ if i.val + j.val = deg then qAbs (G i j) else (0, 1)

lemma homogNorm1Q_def (G : Fin 7 → Fin 7 → QPair) (deg : ℕ) :
    homogNorm1Q G deg =
      fin7QSum fun i ↦ fin7QSum fun j ↦ if i.val + j.val = deg then qAbs (G i j) else (0, 1) :=
  rfl

lemma homogNorm1Q_den {G : Fin 7 → Fin 7 → QPair} (hG : ∀ i j, 0 < (G i j).2) (deg : ℕ) :
    0 < (homogNorm1Q G deg).2 :=
  fin7QSum_den fun i ↦ fin7QSum_den fun j ↦ by
    split_ifs
    · exact qAbs_den (hG i j)
    · exact Nat.one_pos

lemma qToRat_homogNorm1Q {G : Fin 7 → Fin 7 → QPair} (hG : ∀ i j, 0 < (G i j).2) (deg : ℕ) :
    qToRat (homogNorm1Q G deg) =
      ∑ i : Fin 7, ∑ j : Fin 7, if i.val + j.val = deg then |qToRat (G i j)| else 0 := by
  have hden : ∀ i j : Fin 7,
      0 < (if i.val + j.val = deg then qAbs (G i j) else (0, 1)).2 := by
    intro i j
    split_ifs
    · exact qAbs_den (hG i j)
    · exact Nat.one_pos
  rw [homogNorm1Q, qToRat_fin7QSum fun i ↦ fin7QSum_den (hden i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [qToRat_fin7QSum (hden i)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with h
  · exact qToRat_abs (G i j)
  · simp [qToRat_def]

lemma homogNorm1Q_nonneg (G : Fin 7 → Fin 7 → QPair) (hG : ∀ i j, 0 < (G i j).2) (deg : ℕ) :
    0 ≤ (qToRat (homogNorm1Q G deg) : ℝ) := by
  have hq : 0 ≤ qToRat (homogNorm1Q G deg) := by
    rw [qToRat_homogNorm1Q hG deg]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
      split_ifs <;> positivity
  exact_mod_cast hq

lemma abs_homogPart2D_le (G : Fin 7 → Fin 7 → QPair) (hG : ∀ i j, 0 < (G i j).2)
    {deg : ℕ} (hdeg : 2 ≤ deg) (u v : ℝ) :
    |homogPart2D G deg u v| ≤
      (qToRat (homogNorm1Q G deg) : ℝ) * max |u| |v| ^ (deg - 2) * (u ^ 2 + v ^ 2) := by
  have hnorm : (qToRat (homogNorm1Q G deg) : ℝ) =
      ∑ i : Fin 7, ∑ j : Fin 7, if i.val + j.val = deg then |(qToRat (G i j) : ℝ)| else 0 := by
    rw [qToRat_homogNorm1Q hG deg]
    simp only [Fin.sum_univ_seven, Rat.cast_add, apply_ite (Rat.cast : ℚ → ℝ),
      Rat.cast_abs, Rat.cast_zero]
  have hterm : ∀ i j : Fin 7,
      |(if i.val + j.val = deg then (qToRat (G i j) : ℝ) * u ^ i.val * v ^ j.val else 0)| ≤
        (if i.val + j.val = deg then |(qToRat (G i j) : ℝ)| else 0) *
          (max |u| |v| ^ (deg - 2) * (u ^ 2 + v ^ 2)) := by
    intro i j
    split_ifs with h
    · rw [← mul_assoc]
      simpa [h] using @abs_monomial_mul_le_max_pow (qToRat (G i j) : ℝ) i.val j.val (by omega) u v
    · simp
  calc |homogPart2D G deg u v|
      ≤ ∑ i : Fin 7, |∑ j : Fin 7,
          if i.val + j.val = deg then (qToRat (G i j) : ℝ) * u ^ i.val * v ^ j.val else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 7, ∑ j : Fin 7,
          |(if i.val + j.val = deg then (qToRat (G i j) : ℝ) * u ^ i.val * v ^ j.val else 0)| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 7, ∑ j : Fin 7,
          (if i.val + j.val = deg then |(qToRat (G i j) : ℝ)| else 0) *
            (max |u| |v| ^ (deg - 2) * (u ^ 2 + v ^ 2)) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
    _ = (qToRat (homogNorm1Q G deg) : ℝ) * max |u| |v| ^ (deg - 2) * (u ^ 2 + v ^ 2) := by
        rw [hnorm, mul_assoc]
        simp_rw [← Finset.sum_mul]

lemma homogPart2D_two (G : Fin 7 → Fin 7 → QPair) (u v : ℝ) :
    homogPart2D G 2 u v =
      (qToRat (G 2 0) : ℝ) * u ^ 2 + (qToRat (G 1 1) : ℝ) * u * v +
        (qToRat (G 0 2) : ℝ) * v ^ 2 := by
  simp only [homogPart2D, Fin.sum_univ_seven]
  norm_num
  ring

lemma evalBivPoly_eq_sum_homogPart2D (G : Fin 7 → Fin 7 → QPair)
    (hlow : qToRat (G 0 0) = 0 ∧ qToRat (G 1 0) = 0 ∧ qToRat (G 0 1) = 0)
    (hhigh : ∀ i j : Fin 7, 6 < i.val + j.val → qToRat (G i j) = 0) (u v : ℝ) :
    evalBivPoly G u v =
      homogPart2D G 2 u v + homogPart2D G 3 u v + homogPart2D G 4 u v +
        homogPart2D G 5 u v + homogPart2D G 6 u v := by
  rcases hlow with ⟨h00, h10, h01⟩
  have h16 : (qToRat (G 1 6) : ℝ) = 0 := by exact_mod_cast hhigh 1 6 (by decide)
  have h25 : (qToRat (G 2 5) : ℝ) = 0 := by exact_mod_cast hhigh 2 5 (by decide)
  have h26 : (qToRat (G 2 6) : ℝ) = 0 := by exact_mod_cast hhigh 2 6 (by decide)
  have h34 : (qToRat (G 3 4) : ℝ) = 0 := by exact_mod_cast hhigh 3 4 (by decide)
  have h35 : (qToRat (G 3 5) : ℝ) = 0 := by exact_mod_cast hhigh 3 5 (by decide)
  have h36 : (qToRat (G 3 6) : ℝ) = 0 := by exact_mod_cast hhigh 3 6 (by decide)
  have h43 : (qToRat (G 4 3) : ℝ) = 0 := by exact_mod_cast hhigh 4 3 (by decide)
  have h44 : (qToRat (G 4 4) : ℝ) = 0 := by exact_mod_cast hhigh 4 4 (by decide)
  have h45 : (qToRat (G 4 5) : ℝ) = 0 := by exact_mod_cast hhigh 4 5 (by decide)
  have h46 : (qToRat (G 4 6) : ℝ) = 0 := by exact_mod_cast hhigh 4 6 (by decide)
  have h52 : (qToRat (G 5 2) : ℝ) = 0 := by exact_mod_cast hhigh 5 2 (by decide)
  have h53 : (qToRat (G 5 3) : ℝ) = 0 := by exact_mod_cast hhigh 5 3 (by decide)
  have h54 : (qToRat (G 5 4) : ℝ) = 0 := by exact_mod_cast hhigh 5 4 (by decide)
  have h55 : (qToRat (G 5 5) : ℝ) = 0 := by exact_mod_cast hhigh 5 5 (by decide)
  have h56 : (qToRat (G 5 6) : ℝ) = 0 := by exact_mod_cast hhigh 5 6 (by decide)
  have h61 : (qToRat (G 6 1) : ℝ) = 0 := by exact_mod_cast hhigh 6 1 (by decide)
  have h62 : (qToRat (G 6 2) : ℝ) = 0 := by exact_mod_cast hhigh 6 2 (by decide)
  have h63 : (qToRat (G 6 3) : ℝ) = 0 := by exact_mod_cast hhigh 6 3 (by decide)
  have h64 : (qToRat (G 6 4) : ℝ) = 0 := by exact_mod_cast hhigh 6 4 (by decide)
  have h65 : (qToRat (G 6 5) : ℝ) = 0 := by exact_mod_cast hhigh 6 5 (by decide)
  have h66 : (qToRat (G 6 6) : ℝ) = 0 := by exact_mod_cast hhigh 6 6 (by decide)
  have h00' : (qToRat (G 0 0) : ℝ) = 0 := by exact_mod_cast h00
  have h10' : (qToRat (G 1 0) : ℝ) = 0 := by exact_mod_cast h10
  have h01' : (qToRat (G 0 1) : ℝ) = 0 := by exact_mod_cast h01
  simp only [evalBivPoly_eq_qToRat, homogPart2D, Fin.sum_univ_seven, h00', h10', h01',
    h16, h25, h26, h34, h35, h36, h43, h44, h45, h46, h52, h53, h54, h55, h56,
    h61, h62, h63, h64, h65, h66]
  norm_num
  ring

/-- Check a local quadratic certificate + 4 outer Bernstein box lists on `[u0, u1] × [v0, v1]`. -/
def checkLocalQuad2D (P : Fin 7 → Fin 7 → QPair) (cert : LocalQuadCert2D)
    (u0 u1 v0 v1 : QPair) : Bool :=
  let G := cert.shiftedPoly
  let c20 := G 2 0
  let c11 := G 1 1
  let c02 := G 0 2
  let m := cert.m
  let ρ := cert.rho
  let M3 := homogNorm1Q G 3
  let M4 := homogNorm1Q G 4
  let M5 := homogNorm1Q G 5
  let M6 := homogNorm1Q G 6
  decide (0 < cert.p0.2 ∧ 0 < cert.q0.2 ∧ 0 < ρ.2 ∧ 0 < m.2) &&
  (List.finRange 7).all (fun i ↦ (List.finRange 7).all (fun j ↦ decide (0 < (G i j).2))) &&
  qEq (G 0 0) (0, 1) && qEq (G 1 0) (0, 1) && qEq (G 0 1) (0, 1) &&
  (List.finRange 7).all (fun i ↦ (List.finRange 7).all (fun j ↦
    decide (i.val + j.val ≤ 6) || qEq (G i j) (0, 1))) &&
  qPos ρ && qPos m && qPos (qSub c20 m) &&
  qNonneg (qSub (qMul (qMul (qOfInt 4) (qSub c20 m)) (qSub c02 m)) (qSq c11)) &&
  qLt (qAdd (qAdd (qAdd (qMul M3 ρ) (qMul M4 (qSq ρ))) (qMul M5 (qCube ρ)))
    (qMul M6 (qPow4 ρ))) m &&
  checkBoxes2D P u0 (qSub cert.p0 ρ) v0 v1 cert.boxesLeft &&
  checkBoxes2D P (qAdd cert.p0 ρ) u1 v0 v1 cert.boxesRight &&
  checkBoxes2D P (qSub cert.p0 ρ) (qAdd cert.p0 ρ) v0 (qSub cert.q0 ρ) cert.boxesBot &&
  checkBoxes2D P (qSub cert.p0 ρ) (qAdd cert.p0 ρ) (qAdd cert.q0 ρ) v1 cert.boxesTop

theorem pos_on_box_excise_cert (P : Fin 7 → Fin 7 → QPair) (cert : LocalQuadCert2D)
    (u0 u1 v0 v1 : QPair)
    (htaylor : ∀ u v : ℝ,
      evalBivPoly P ((qToRat cert.p0 : ℝ) + u) ((qToRat cert.q0 : ℝ) + v) =
        evalBivPoly cert.shiftedPoly u v)
    (hcheck : checkLocalQuad2D P cert u0 u1 v0 v1 = true) :
    ∀ p ∈ Set.Icc (qToRat u0 : ℝ) (qToRat u1),
      ∀ q ∈ Set.Icc (qToRat v0 : ℝ) (qToRat v1),
      (p ≠ (qToRat cert.p0 : ℝ) ∨ q ≠ (qToRat cert.q0 : ℝ)) → 0 < evalBivPoly P p q := by
  simp only [checkLocalQuad2D, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, forall_true_left] at hcheck
  rcases hcheck with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0d, hq0d, hρd, hmd⟩, hGd⟩, h00⟩, h10⟩, h01⟩, hhigh⟩,
    hρ⟩, hm⟩, hc20⟩, hdisc⟩, hrem⟩, hL⟩, hR⟩, hB⟩, hT⟩
  have h00' : qToRat (cert.shiftedPoly 0 0) = 0 := by
    simpa [qToRat_def] using qEq_sound h00
  have h10' : qToRat (cert.shiftedPoly 1 0) = 0 := by
    simpa [qToRat_def] using qEq_sound h10
  have h01' : qToRat (cert.shiftedPoly 0 1) = 0 := by
    simpa [qToRat_def] using qEq_sound h01
  have hhigh' : ∀ i j : Fin 7, 6 < i.val + j.val → qToRat (cert.shiftedPoly i j) = 0 := by
    intro i j hij
    have hor := hhigh i j
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hor
    have heq := hor.resolve_left (by omega)
    simpa [qToRat_def] using qEq_sound heq
  have hc20' : 0 < qToRat (cert.shiftedPoly 2 0) - qToRat cert.m := by
    have h := qPos_sound hc20
    rwa [qToRat_sub (hGd 2 0) hmd] at h
  have hdisc' : 0 ≤ 4 * (qToRat (cert.shiftedPoly 2 0) - qToRat cert.m) *
      (qToRat (cert.shiftedPoly 0 2) - qToRat cert.m) -
      (qToRat (cert.shiftedPoly 1 1)) ^ 2 := by
    have h := qNonneg_sound hdisc
    rw [qToRat_sub (qMul_den (qMul_den (qOfInt_den 4) (qSub_den (hGd 2 0) hmd))
      (qSub_den (hGd 0 2) hmd)) (qSq_den (hGd 1 1)),
      qToRat_mul (qMul_den (qOfInt_den 4) (qSub_den (hGd 2 0) hmd)) (qSub_den (hGd 0 2) hmd),
      qToRat_mul (qOfInt_den 4) (qSub_den (hGd 2 0) hmd),
      qToRat_ofInt, qToRat_sub (hGd 2 0) hmd, qToRat_sub (hGd 0 2) hmd,
      qToRat_sq (hGd 1 1)] at h
    exact_mod_cast h
  have hM3d := homogNorm1Q_den hGd 3
  have hM4d := homogNorm1Q_den hGd 4
  have hM5d := homogNorm1Q_den hGd 5
  have hM6d := homogNorm1Q_den hGd 6
  have hrem' :
      qToRat (homogNorm1Q cert.shiftedPoly 3) * qToRat cert.rho +
        qToRat (homogNorm1Q cert.shiftedPoly 4) * (qToRat cert.rho) ^ 2 +
        qToRat (homogNorm1Q cert.shiftedPoly 5) * (qToRat cert.rho) ^ 3 +
        qToRat (homogNorm1Q cert.shiftedPoly 6) * (qToRat cert.rho) ^ 4 <
      qToRat cert.m := by
    have h := qLt_sound hrem
    rw [qToRat_add (qAdd_den (qAdd_den (qMul_den hM3d hρd) (qMul_den hM4d (qSq_den hρd)))
      (qMul_den hM5d (qCube_den hρd))) (qMul_den hM6d (qPow4_den hρd)),
      qToRat_add (qAdd_den (qMul_den hM3d hρd) (qMul_den hM4d (qSq_den hρd)))
      (qMul_den hM5d (qCube_den hρd)),
      qToRat_add (qMul_den hM3d hρd) (qMul_den hM4d (qSq_den hρd)),
      qToRat_mul hM3d hρd, qToRat_mul hM4d (qSq_den hρd), qToRat_mul hM5d (qCube_den hρd),
      qToRat_mul hM6d (qPow4_den hρd),
      qToRat_sq hρd, qToRat_cube hρd, qToRat_pow4 hρd] at h
    exact h
  have hL_q : qToRat (qSub cert.p0 cert.rho) = qToRat cert.p0 - qToRat cert.rho :=
    qToRat_sub hp0d hρd
  have hR_q : qToRat (qAdd cert.p0 cert.rho) = qToRat cert.p0 + qToRat cert.rho :=
    qToRat_add hp0d hρd
  have hB_q : qToRat (qSub cert.q0 cert.rho) = qToRat cert.q0 - qToRat cert.rho :=
    qToRat_sub hq0d hρd
  have hT_q : qToRat (qAdd cert.q0 cert.rho) = qToRat cert.q0 + qToRat cert.rho :=
    qToRat_add hq0d hρd
  refine pos_on_box_excise_square (ρ := (qToRat cert.rho : ℝ)) ?_
    (fun p hp q hq ↦
      pos_on_box_of_checkBoxes2D P u0 (qSub cert.p0 cert.rho) v0 v1 cert.boxesLeft hL
        p (by rw [hL_q]; push_cast; exact hp) q hq)
    (fun p hp q hq ↦
      pos_on_box_of_checkBoxes2D P (qAdd cert.p0 cert.rho) u1 v0 v1 cert.boxesRight hR
        p (by rw [hR_q]; push_cast; exact hp) q hq)
    (fun p hp q hq ↦
      pos_on_box_of_checkBoxes2D P (qSub cert.p0 cert.rho) (qAdd cert.p0 cert.rho)
        v0 (qSub cert.q0 cert.rho) cert.boxesBot hB
        p (by rw [hL_q, hR_q]; push_cast; exact hp)
        q (by rw [hB_q]; push_cast; exact hq))
    (fun p hp q hq ↦
      pos_on_box_of_checkBoxes2D P (qSub cert.p0 cert.rho) (qAdd cert.p0 cert.rho)
        (qAdd cert.q0 cert.rho) v1 cert.boxesTop hT
        p (by rw [hL_q, hR_q]; push_cast; exact hp)
        q (by rw [hT_q]; push_cast; exact hq))
  intro p q hp hq hpq
  have hpq' : p - (qToRat cert.p0 : ℝ) ≠ 0 ∨ q - (qToRat cert.q0 : ℝ) ≠ 0 :=
    hpq.imp sub_ne_zero.mpr sub_ne_zero.mpr
  have hloc := local_quad2D_pos
    (c20 := (qToRat (cert.shiftedPoly 2 0) : ℝ)) (c11 := (qToRat (cert.shiftedPoly 1 1) : ℝ))
    (c02 := (qToRat (cert.shiftedPoly 0 2) : ℝ)) (m := (qToRat cert.m : ℝ))
    (M3 := (qToRat (homogNorm1Q cert.shiftedPoly 3) : ℝ))
    (M4 := (qToRat (homogNorm1Q cert.shiftedPoly 4) : ℝ))
    (M5 := (qToRat (homogNorm1Q cert.shiftedPoly 5) : ℝ))
    (M6 := (qToRat (homogNorm1Q cert.shiftedPoly 6) : ℝ))
    (ρ := (qToRat cert.rho : ℝ))
    (evalBivPoly_eq_sum_homogPart2D cert.shiftedPoly ⟨h00', h10', h01'⟩ hhigh')
    (homogPart2D_two cert.shiftedPoly)
    (by exact_mod_cast qPos_sound hm) (by exact_mod_cast hc20') (by exact_mod_cast hdisc')
    (homogNorm1Q_nonneg cert.shiftedPoly hGd 3) (homogNorm1Q_nonneg cert.shiftedPoly hGd 4)
    (homogNorm1Q_nonneg cert.shiftedPoly hGd 5) (homogNorm1Q_nonneg cert.shiftedPoly hGd 6)
    (abs_homogPart2D_le cert.shiftedPoly hGd (by norm_num))
    (abs_homogPart2D_le cert.shiftedPoly hGd (by norm_num))
    (abs_homogPart2D_le cert.shiftedPoly hGd (by norm_num))
    (abs_homogPart2D_le cert.shiftedPoly hGd (by norm_num))
    (by exact_mod_cast qPos_sound hρ) (by exact_mod_cast hrem') hp hq hpq'
  have hshift := htaylor (p - (qToRat cert.p0 : ℝ)) (q - (qToRat cert.q0 : ℝ))
  simp only [add_sub_cancel] at hshift
  rwa [hshift]

end Papers.arxiv_2610_33653
