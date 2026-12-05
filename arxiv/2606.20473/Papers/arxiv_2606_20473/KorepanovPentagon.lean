module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Illia E. Rohozhkin, "Invariants of the
   Colored Braid Groupoid", arXiv:2606.20473, https://arxiv.org/abs/2606.20473. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Korepanov Angles and the Universal Pentagon Equation

This module formalizes the quadrilateral classification, Korepanov complex-orthogonal flip
matrices, the Appendix A pentagon computation, and the universal 120-permutation pentagon
identity for real distinct vertex parameters `z : Fin 5 → ℝ`.

## Main declarations

- `cSqrtRat`: real-or-imaginary square root on `ℝ → ℂ` matching the positive principal branch on
  positive rationals and `i * √(-x)` on negative rationals.
- `QuadType`, `quadTypeFromOrder`, `quadTypeOf`, `sBit`, `rBit`: the six oriented quadrilateral
  types `A`–`F` and their sign conventions.
- `kCos`, `kSin`, `kCos_sq_add_kSin_sq`: Korepanov trigonometric functions and the complex
  Pythagorean identity `cos² + sin² = 1`.
- `rot2`, `flipMat3`: `2 × 2` and `3 × 3` complex-orthogonal flip blocks (`Mᵀ * M = 1`).
- `appAMatrix1`–`appAMatrix5`, `appAMatrices_orthog`, `appA_pentagon_eq`: the explicit `3 × 3`
  matrices and pentagon identity for `z 4 < z 3 < z 2 < z 1 < z 0`.
- `pentagonStepMatrix`, `pentagonStepMatrix_orthog`, `pentagon_product_eq_one`: the 5-cycle of
  pentagon flip matrices and the proof that `M₄ * M₃ * M₂ * M₁ * M₀ = 1` for every injective
  `z : Fin 5 → ℝ`.

## Source correspondence

Formalizes Section 2.3 (`eq:pentagon_korep`, `eq:operator-1`–`eq:jl_ik_matrix`, Remark
`rem:alg_2`, and the pentagon relation in `theo:col_braids_repr`'s orthogonal counterpart)
and Appendix A (`appendix:pentagon`) of `main-en.tex`
(`arXiv:2606.20473`).

## Formalization Notes

Section 2.3 states `ζ_i ∈ ℂ` while Remark `rem:alg_2` relies on a strict total order `<`
and positive square roots; `pentagon_product_eq_one` is formalized for injective `z : Fin 5 → ℝ`
with matrix entries in `ℂ`.
-/

public section

namespace Papers.arxiv_2606_20473

open Matrix

/-! ## Complex Square Root and Quadrilateral Classification -/

/-- Branch of square root on `ℝ → ℂ` returning `√x` for `0 ≤ x` and `i * √(-x)` for `x < 0`. -/
noncomputable def cSqrtRat (x : ℝ) : ℂ :=
  if 0 ≤ x then (Real.sqrt x : ℂ) else Complex.I * (Real.sqrt (-x) : ℂ)

theorem cSqrtRat_def (x : ℝ) : cSqrtRat x =
    if 0 ≤ x then (Real.sqrt x : ℂ) else Complex.I * (Real.sqrt (-x) : ℂ) := by rw [cSqrtRat]

@[simp] theorem cSqrtRat_nonneg {x : ℝ} (hx : 0 ≤ x) : cSqrtRat x = (Real.sqrt x : ℂ) := by
  rw [cSqrtRat_def, ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]

@[simp] theorem cSqrtRat_neg {x : ℝ} (hx : x < 0) :
    cSqrtRat x = Complex.I * (Real.sqrt (-x) : ℂ) := by
  rw [cSqrtRat_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hx))]

theorem cSqrtRat_zero : cSqrtRat 0 = 0 := by simp

@[simp] theorem cSqrtRat_sq (x : ℝ) : cSqrtRat x ^ 2 = (x : ℂ) := by
  by_cases hx : 0 ≤ x
  · rw [cSqrtRat_nonneg hx, ← Complex.ofReal_pow, Real.sq_sqrt hx]
  · rw [cSqrtRat_neg (lt_of_not_ge hx), mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
      Real.sq_sqrt (by linarith)]
    push_cast; ring

@[simp] theorem cSqrtRat_mul_self (x : ℝ) : cSqrtRat x * cSqrtRat x = (x : ℂ) := by
  rw [← sq, cSqrtRat_sq]

private theorem cSqrtRat_mul_div_mul (a b c d : ℝ) :
    cSqrtRat ((a * b) / (c * d)) =
      (if 0 ≤ (a * b) / (c * d) then (1 : ℂ) else Complex.I) *
        ((Real.sqrt |a| : ℂ) * (Real.sqrt |b| : ℂ)) /
        ((Real.sqrt |c| : ℂ) * (Real.sqrt |d| : ℂ)) := by
  have habs : Real.sqrt |(a * b) / (c * d)| =
      (Real.sqrt |a| * Real.sqrt |b|) / (Real.sqrt |c| * Real.sqrt |d|) := by
    rw [abs_div, abs_mul, abs_mul, Real.sqrt_div (mul_nonneg (abs_nonneg a) (abs_nonneg b)),
      Real.sqrt_mul (abs_nonneg a), Real.sqrt_mul (abs_nonneg c)]
  by_cases h : 0 ≤ (a * b) / (c * d)
  · rw [cSqrtRat_nonneg h, ite_eq_left_iff.mpr (fun h' ↦ absurd h h'), one_mul,
      ← abs_of_nonneg h, habs]; push_cast; rfl
  · have hlt : (a * b) / (c * d) < 0 := lt_of_not_ge h
    rw [cSqrtRat_neg hlt, ite_eq_right_iff.mpr (fun h' ↦ absurd h' h), ← abs_of_neg hlt, habs]
    push_cast; ring

/-- The six planar quadrilateral configurations `(i, v₁, k, v₃)` up to cyclic rotation, where `i`
has the smallest parameter, `k` is opposite `i`, and `{j, l} = {v₁, v₃}` with `ζ_j < ζ_l`. -/
inductive QuadType : Type
  | A | B | C | D | E | F
  deriving DecidableEq, Repr

/-- Classifies a quadrilateral from its orientation flag (`isIJKL = true` for counterclockwise
`(i, j, k, l)`, `false` for `(i, l, k, j)`) and the rank `rk : Fin 3` of `ζ_k` among
`{ζ_j, ζ_k, ζ_l}` (`0` for `ζ_k < ζ_j < ζ_l`, `1` for `ζ_j < ζ_k < ζ_l`,
`2` for `ζ_j < ζ_l < ζ_k`). -/
@[expose] def quadTypeFromOrder (isIJKL : Bool) (rk : Fin 3) : QuadType :=
  match isIJKL, rk with
  | true, 0 => .B  | true, 1 => .A  | true, 2 => .C
  | false, 0 => .E | false, 1 => .D | false, 2 => .F

theorem quadTypeFromOrder_true_zero : quadTypeFromOrder true 0 = .B := rfl
theorem quadTypeFromOrder_true_one : quadTypeFromOrder true 1 = .A := rfl
theorem quadTypeFromOrder_true_two : quadTypeFromOrder true 2 = .C := rfl
theorem quadTypeFromOrder_false_zero : quadTypeFromOrder false 0 = .E := rfl
theorem quadTypeFromOrder_false_one : quadTypeFromOrder false 1 = .D := rfl
theorem quadTypeFromOrder_false_two : quadTypeFromOrder false 2 = .F := rfl

/-- Classifies a quadrilateral directly from the orientation flag (`isIJKL = true` for
counterclockwise `(i, j, k, l)`) and parameters `zj, zk, zl` (assuming `zj < zl`). -/
noncomputable def quadTypeOf (isIJKL : Bool) (zj zk zl : ℝ) : QuadType :=
  if isIJKL then if zk < zj then .B else if zl < zk then .C else .A
  else if zk < zj then .E else if zl < zk then .F else .D

theorem quadTypeOf_eq_fromOrder (isIJKL : Bool) (zj zk zl : ℝ) :
    quadTypeOf isIJKL zj zk zl =
      quadTypeFromOrder isIJKL (if zk < zj then 0 else if zl < zk then 2 else 1) := by
  cases isIJKL <;> simp only [quadTypeOf, quadTypeFromOrder, Bool.false_eq_true, ↓reduceIte] <;>
    split_ifs <;> rfl

/-- Sign exponent `(-1)^s` for Korepanov cosine (`-1` for type `B`, `1` otherwise). -/
@[expose] def sBit (q : QuadType) : ℤ := if q = .B then -1 else 1

/-- Sign exponent `(-1)^r` for Korepanov sine (`-1` for type `C`, `1` otherwise). -/
@[expose] def rBit (q : QuadType) : ℤ := if q = .C then -1 else 1

@[simp] theorem sBit_A : sBit .A = 1 := rfl
@[simp] theorem sBit_B : sBit .B = -1 := rfl
@[simp] theorem sBit_C : sBit .C = 1 := rfl
@[simp] theorem sBit_D : sBit .D = 1 := rfl
@[simp] theorem sBit_E : sBit .E = 1 := rfl
@[simp] theorem sBit_F : sBit .F = 1 := rfl
@[simp] theorem rBit_A : rBit .A = 1 := rfl
@[simp] theorem rBit_B : rBit .B = 1 := rfl
@[simp] theorem rBit_C : rBit .C = -1 := rfl
@[simp] theorem rBit_D : rBit .D = 1 := rfl
@[simp] theorem rBit_E : rBit .E = 1 := rfl
@[simp] theorem rBit_F : rBit .F = 1 := rfl

@[simp] theorem sBit_sq_cast (q : QuadType) : ((sBit q : ℂ) ^ 2) = 1 := by cases q <;> simp
@[simp] theorem rBit_sq_cast (q : QuadType) : ((rBit q : ℂ) ^ 2) = 1 := by cases q <;> simp

/-- Korepanov cosine `(-1)^s √(((z_i - z_l)(z_j - z_k)) / ((z_i - z_k)(z_j - z_l)))`. -/
noncomputable def kCos (q : QuadType) (zi zj zk zl : ℝ) : ℂ :=
  (sBit q : ℂ) * cSqrtRat (((zi - zl) * (zj - zk)) / ((zi - zk) * (zj - zl)))

/-- Korepanov sine `(-1)^r √(((z_i - z_j)(z_k - z_l)) / ((z_i - z_k)(z_j - z_l)))`. -/
noncomputable def kSin (q : QuadType) (zi zj zk zl : ℝ) : ℂ :=
  (rBit q : ℂ) * cSqrtRat (((zi - zj) * (zk - zl)) / ((zi - zk) * (zj - zl)))

theorem kCos_def (q : QuadType) (zi zj zk zl : ℝ) : kCos q zi zj zk zl =
    (sBit q : ℂ) * cSqrtRat (((zi - zl) * (zj - zk)) / ((zi - zk) * (zj - zl))) := by rw [kCos]

theorem kSin_def (q : QuadType) (zi zj zk zl : ℝ) : kSin q zi zj zk zl =
    (rBit q : ℂ) * cSqrtRat (((zi - zj) * (zk - zl)) / ((zi - zk) * (zj - zl))) := by rw [kSin]

/-- Complex Pythagorean identity `kCos² + kSin² = 1` whenever `zi ≠ zk` and `zj ≠ zl`. -/
theorem kCos_sq_add_kSin_sq (q : QuadType) {zi zj zk zl : ℝ} (hik : zi ≠ zk) (hjl : zj ≠ zl) :
    kCos q zi zj zk zl ^ 2 + kSin q zi zj zk zl ^ 2 = 1 := by
  have h1 : (zi : ℂ) - zk ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne hik)
  have h2 : (zj : ℂ) - zl ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne hjl)
  rw [kCos_def, kSin_def, mul_pow, mul_pow, sBit_sq_cast, rBit_sq_cast, one_mul, one_mul,
    cSqrtRat_sq, cSqrtRat_sq]
  push_cast; field_simp; ring

/-! ## Complex-Orthogonal 2×2 and 3×3 Flip Matrices -/

/-- The `2 × 2` complex rotation block `[[c, s], [-s, c]]`. -/
def rot2 (c s : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => c | 0, 1 => s | 1, 0 => -s | 1, 1 => c

@[simp] theorem rot2_apply (c s : ℂ) (i j : Fin 2) :
    rot2 c s i j = match i, j with | 0, 0 => c | 0, 1 => s | 1, 0 => -s | 1, 1 => c := by
  rw [rot2]; rfl

theorem rot2_transpose_mul_self {c s : ℂ} (h : c ^ 2 + s ^ 2 = 1) :
    (rot2 c s)ᵀ * rot2 c s = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, rot2_apply, Matrix.one_apply,
      Fin.sum_univ_two, Fin.mk.injEq, Nat.zero_ne_one, Nat.one_ne_zero, ↓reduceIte] <;>
    ((try rw [← h]); ring)

theorem rot2_mul_transpose_self {c s : ℂ} (h : c ^ 2 + s ^ 2 = 1) :
    rot2 c s * (rot2 c s)ᵀ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, rot2_apply, Matrix.one_apply,
      Fin.sum_univ_two, Fin.mk.injEq, Nat.zero_ne_one, Nat.one_ne_zero, ↓reduceIte] <;>
    ((try rw [← h]); ring)

theorem rot2_det {c s : ℂ} (h : c ^ 2 + s ^ 2 = 1) : (rot2 c s).det = 1 := by
  rw [Matrix.det_fin_two]; simp only [rot2_apply, ← h]; ring

/-- A `3 × 3` flip matrix mapping basis index `c₀` to `r₀` with weight `1`, and `(c₁, c₂)` to
`(r₁, r₂)` via `[[c, s], [-s, c]]`. -/
def flipMat3 (r₀ r₁ r₂ c₀ c₁ c₂ : Fin 3) (c s : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun r col ↦
    if r = r₀ ∧ col = c₀ then 1
    else if r = r₁ ∧ col = c₁ then c else if r = r₁ ∧ col = c₂ then s
    else if r = r₂ ∧ col = c₁ then -s else if r = r₂ ∧ col = c₂ then c else 0

@[simp] theorem flipMat3_apply (r₀ r₁ r₂ c₀ c₁ c₂ : Fin 3) (c s : ℂ) (r col : Fin 3) :
    flipMat3 r₀ r₁ r₂ c₀ c₁ c₂ c s r col =
      if r = r₀ ∧ col = c₀ then 1
      else if r = r₁ ∧ col = c₁ then c else if r = r₁ ∧ col = c₂ then s
      else if r = r₂ ∧ col = c₁ then -s else if r = r₂ ∧ col = c₂ then c else 0 := by
  rw [flipMat3]; rfl

private theorem fin3_mem_of_ne {x₀ x₁ x₂ : Fin 3} (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂)
    (h12 : x₁ ≠ x₂) (x : Fin 3) : x = x₀ ∨ x = x₁ ∨ x = x₂ := by
  fin_cases x₀ <;> fin_cases x₁ <;> fin_cases x₂ <;> fin_cases x <;> simp_all

theorem flipMat3_transpose (r₀ r₁ r₂ c₀ c₁ c₂ : Fin 3) (c s : ℂ)
    (hr₀₁ : r₀ ≠ r₁) (hr₀₂ : r₀ ≠ r₂) (hr₁₂ : r₁ ≠ r₂)
    (hc₀₁ : c₀ ≠ c₁) (hc₀₂ : c₀ ≠ c₂) (hc₁₂ : c₁ ≠ c₂) :
    (flipMat3 r₀ r₁ r₂ c₀ c₁ c₂ c s)ᵀ = flipMat3 c₀ c₁ c₂ r₀ r₁ r₂ c (-s) := by
  ext i j; simp only [Matrix.transpose_apply, flipMat3_apply]
  have := hr₀₁.symm; have := hr₀₂.symm; have := hr₁₂.symm
  have := hc₀₁.symm; have := hc₀₂.symm; have := hc₁₂.symm
  rcases fin3_mem_of_ne hr₀₁ hr₀₂ hr₁₂ j with rfl | rfl | rfl <;>
    rcases fin3_mem_of_ne hc₀₁ hc₀₂ hc₁₂ i with rfl | rfl | rfl <;> simp_all

private theorem sum_univ_three_of_ne {α : Type*} [AddCommMonoid α]
    {x₀ x₁ x₂ : Fin 3} (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h12 : x₁ ≠ x₂) (f : Fin 3 → α) :
    (∑ x : Fin 3, f x) = f x₀ + f x₁ + f x₂ := by
  fin_cases x₀ <;> fin_cases x₁ <;> fin_cases x₂ <;> simp_all [Fin.sum_univ_three] <;> abel

theorem flipMat3_transpose_mul_self {r₀ r₁ r₂ c₀ c₁ c₂ : Fin 3} {c s : ℂ}
    (hr₀₁ : r₀ ≠ r₁) (hr₀₂ : r₀ ≠ r₂) (hr₁₂ : r₁ ≠ r₂)
    (hc₀₁ : c₀ ≠ c₁) (hc₀₂ : c₀ ≠ c₂) (hc₁₂ : c₁ ≠ c₂) (hcs : c ^ 2 + s ^ 2 = 1) :
    (flipMat3 r₀ r₁ r₂ c₀ c₁ c₂ c s)ᵀ * flipMat3 r₀ r₁ r₂ c₀ c₁ c₂ c s = 1 := by
  ext i j; rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, flipMat3_apply,
    sum_univ_three_of_ne hr₀₁ hr₀₂ hr₁₂, Matrix.one_apply]
  have := hr₀₁.symm; have := hr₀₂.symm; have := hr₁₂.symm
  have := hc₀₁.symm; have := hc₀₂.symm; have := hc₁₂.symm
  rcases fin3_mem_of_ne hc₀₁ hc₀₂ hc₁₂ i with rfl | rfl | rfl <;>
    rcases fin3_mem_of_ne hc₀₁ hc₀₂ hc₁₂ j with rfl | rfl | rfl <;>
    simp only [hr₀₁, hr₀₂, hr₁₂, hr₀₁.symm, hr₀₂.symm, hr₁₂.symm, hc₀₁, hc₀₂, hc₁₂,
      hc₀₁.symm, hc₀₂.symm, hc₁₂.symm, and_true, and_false, ↓reduceIte, mul_one, mul_zero,
      zero_mul, add_zero, zero_add] <;> ((try rw [← hcs]); ring)

theorem flipMat3_mul_transpose_self {r₀ r₁ r₂ c₀ c₁ c₂ : Fin 3} {c s : ℂ}
    (hr₀₁ : r₀ ≠ r₁) (hr₀₂ : r₀ ≠ r₂) (hr₁₂ : r₁ ≠ r₂)
    (hc₀₁ : c₀ ≠ c₁) (hc₀₂ : c₀ ≠ c₂) (hc₁₂ : c₁ ≠ c₂) (hcs : c ^ 2 + s ^ 2 = 1) :
    flipMat3 r₀ r₁ r₂ c₀ c₁ c₂ c s * (flipMat3 r₀ r₁ r₂ c₀ c₁ c₂ c s)ᵀ = 1 := by
  have ht := flipMat3_transpose r₀ r₁ r₂ c₀ c₁ c₂ c s hr₀₁ hr₀₂ hr₁₂ hc₀₁ hc₀₂ hc₁₂
  have ht2 := flipMat3_transpose c₀ c₁ c₂ r₀ r₁ r₂ c (-s) hc₀₁ hc₀₂ hc₁₂ hr₀₁ hr₀₂ hr₁₂
  rw [neg_neg] at ht2; rw [ht, ← ht2]
  exact flipMat3_transpose_mul_self hc₀₁ hc₀₂ hc₁₂ hr₀₁ hr₀₂ hr₁₂ (by rw [neg_sq]; exact hcs)

private theorem flipMat3_orthog {r₀ r₁ r₂ c₀ c₁ c₂ : Fin 3} {c s : ℂ}
    (h : r₀ ≠ r₁ ∧ r₀ ≠ r₂ ∧ r₁ ≠ r₂ ∧ c₀ ≠ c₁ ∧ c₀ ≠ c₂ ∧ c₁ ≠ c₂) (hcs : c ^ 2 + s ^ 2 = 1) :
    (flipMat3 r₀ r₁ r₂ c₀ c₁ c₂ c s)ᵀ * flipMat3 r₀ r₁ r₂ c₀ c₁ c₂ c s = 1 ∧
    flipMat3 r₀ r₁ r₂ c₀ c₁ c₂ c s * (flipMat3 r₀ r₁ r₂ c₀ c₁ c₂ c s)ᵀ = 1 :=
  ⟨flipMat3_transpose_mul_self h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 hcs,
    flipMat3_mul_transpose_self h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 hcs⟩

private theorem flipMat3_congr {r₀ r₁ r₂ c₀ c₁ c₂ r₀' r₁' r₂' c₀' c₁' c₂' : Fin 3}
    (hr0 : r₀ = r₀') (hr1 : r₁ = r₁') (hr2 : r₂ = r₂') (hc0 : c₀ = c₀') (hc1 : c₁ = c₁')
    (hc2 : c₂ = c₂') (c s : ℂ) :
    flipMat3 r₀ r₁ r₂ c₀ c₁ c₂ c s = flipMat3 r₀' r₁' r₂' c₀' c₁' c₂' c s := by
  subst hr0 hr1 hr2 hc0 hc1 hc2; rfl

/-! ## Pentagon Triangulations and Step Matrices -/

/-- Lexicographically ordered triangle triples `(a, b, c)` (`a < b < c`) for each of the five
triangulations `T₀, …, T₄` around the pentagon `(0, 1, 2, 3, 4)` in counterclockwise order. -/
@[expose] def pentagonTriang (step : Fin 5) : Fin 3 → Fin 5 × Fin 5 × Fin 5 :=
  match step with
  | 0 => fun | 0 => (0, 1, 2) | 1 => (0, 2, 3) | 2 => (0, 3, 4)
  | 1 => fun | 0 => (0, 1, 3) | 1 => (0, 3, 4) | 2 => (1, 2, 3)
  | 2 => fun | 0 => (0, 1, 4) | 1 => (1, 2, 3) | 2 => (1, 3, 4)
  | 3 => fun | 0 => (0, 1, 4) | 1 => (1, 2, 4) | 2 => (2, 3, 4)
  | 4 => fun | 0 => (0, 1, 2) | 1 => (0, 2, 4) | 2 => (2, 3, 4)

theorem pentagonTriang_apply (step : Fin 5) (k : Fin 3) :
    pentagonTriang step k =
      if step = 0 then if k = 0 then (0, 1, 2) else if k = 1 then (0, 2, 3) else (0, 3, 4)
      else if step = 1 then if k = 0 then (0, 1, 3) else if k = 1 then (0, 3, 4) else (1, 2, 3)
      else if step = 2 then if k = 0 then (0, 1, 4) else if k = 1 then (1, 2, 3) else (1, 3, 4)
      else if step = 3 then if k = 0 then (0, 1, 4) else if k = 1 then (1, 2, 4) else (2, 3, 4)
      else if k = 0 then (0, 1, 2) else if k = 1 then (0, 2, 4) else (2, 3, 4) := by
  fin_cases step <;> fin_cases k <;> rfl

/-- Sorts three vertices of `Fin 5` into ascending order. -/
@[expose] def sortTri (a b c : Fin 5) : Fin 5 × Fin 5 × Fin 5 :=
  let (x, y) := if a ≤ b then (a, b) else (b, a)
  if c ≤ x then (c, x, y)
  else if c ≤ y then (x, c, y)
  else (x, y, c)

/-- Finds the index in `T` of a sorted triangle triple (returning `2` if absent). -/
@[expose] def triIdx (T : Fin 3 → Fin 5 × Fin 5 × Fin 5) (t : Fin 5 × Fin 5 × Fin 5) : Fin 3 :=
  if T 0 == t then 0 else if T 1 == t then 1 else 2

/-- Helper `3 × 3` pentagon step matrix for `(i, v₁, k, v₃)` with smallest parameter at `i`. -/
@[expose] noncomputable def stepMatrixFromVerts (step : Fin 5) (i v₁ k v₃ : Fin 5)
    (isForward : Bool) (z : Fin 5 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let (j, l, isIJKL) := if z v₁ < z v₃ then (v₁, v₃, true) else (v₃, v₁, false)
  let q := quadTypeOf isIJKL (z j) (z k) (z l)
  let c := kCos q (z i) (z j) (z k) (z l); let s := kSin q (z i) (z j) (z k) (z l)
  let Tsrc := pentagonTriang step; let Tdst := pentagonTriang (step + 1)
  let cSrc := triIdx Tsrc (sortTri (3 * step) (3 * step + 3) (3 * step + 4))
  let cDst := triIdx Tdst (sortTri (3 * step) (3 * step + 3) (3 * step + 4))
  if isForward then
    flipMat3 cDst (triIdx Tdst (sortTri i j l)) (triIdx Tdst (sortTri j k l))
      cSrc (triIdx Tsrc (sortTri i j k)) (triIdx Tsrc (sortTri i k l)) c s
  else
    flipMat3 cDst (triIdx Tdst (sortTri i j k)) (triIdx Tdst (sortTri i k l))
      cSrc (triIdx Tsrc (sortTri i j l)) (triIdx Tsrc (sortTri j k l)) c (-s)

theorem stepMatrixFromVerts_def (step : Fin 5) (i v₁ k v₃ : Fin 5)
    (isForward : Bool) (z : Fin 5 → ℝ) :
    stepMatrixFromVerts step i v₁ k v₃ isForward z =
      let (j, l, isIJKL) := if z v₁ < z v₃ then (v₁, v₃, true) else (v₃, v₁, false)
      let q := quadTypeOf isIJKL (z j) (z k) (z l)
      let c := kCos q (z i) (z j) (z k) (z l); let s := kSin q (z i) (z j) (z k) (z l)
      let Tsrc := pentagonTriang step; let Tdst := pentagonTriang (step + 1)
      let cSrc := triIdx Tsrc (sortTri (3 * step) (3 * step + 3) (3 * step + 4))
      let cDst := triIdx Tdst (sortTri (3 * step) (3 * step + 3) (3 * step + 4))
      if isForward then
        flipMat3 cDst (triIdx Tdst (sortTri i j l)) (triIdx Tdst (sortTri j k l))
          cSrc (triIdx Tsrc (sortTri i j k)) (triIdx Tsrc (sortTri i k l)) c s
      else
        flipMat3 cDst (triIdx Tdst (sortTri i j k)) (triIdx Tdst (sortTri i k l))
          cSrc (triIdx Tsrc (sortTri i j l)) (triIdx Tsrc (sortTri j k l)) c (-s) := rfl

/-- The `3 × 3` complex-orthogonal step matrix for flip `step : Fin 5` (`T_{step} → T_{step + 1}`)
around the pentagon `(0, 1, 2, 3, 4)` with real vertex parameters `z : Fin 5 → ℝ`, constructed
from Remark `rem:alg_2`, `QuadType`, `kCos`/`kSin`, and transpose inversion for `jl → ik`. -/
@[expose] noncomputable def pentagonStepMatrix (step : Fin 5) (z : Fin 5 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  let u₀ := 3 * step; let u₁ := 3 * step + 1; let u₂ := 3 * step + 2; let u₃ := 3 * step + 3
  if z u₀ ≤ z u₁ ∧ z u₀ ≤ z u₂ ∧ z u₀ ≤ z u₃ then stepMatrixFromVerts step u₀ u₁ u₂ u₃ true z
  else if z u₁ ≤ z u₂ ∧ z u₁ ≤ z u₃ then stepMatrixFromVerts step u₁ u₂ u₃ u₀ false z
  else if z u₂ ≤ z u₃ then stepMatrixFromVerts step u₂ u₃ u₀ u₁ true z
  else stepMatrixFromVerts step u₃ u₀ u₁ u₂ false z

theorem pentagonStepMatrix_def (step : Fin 5) (z : Fin 5 → ℝ) :
    pentagonStepMatrix step z =
      let u₀ := 3 * step; let u₁ := 3 * step + 1; let u₂ := 3 * step + 2; let u₃ := 3 * step + 3
      if z u₀ ≤ z u₁ ∧ z u₀ ≤ z u₂ ∧ z u₀ ≤ z u₃ then stepMatrixFromVerts step u₀ u₁ u₂ u₃ true z
      else if z u₁ ≤ z u₂ ∧ z u₁ ≤ z u₃ then stepMatrixFromVerts step u₁ u₂ u₃ u₀ false z
      else if z u₂ ≤ z u₃ then stepMatrixFromVerts step u₂ u₃ u₀ u₁ true z
      else stepMatrixFromVerts step u₃ u₀ u₁ u₂ false z := rfl

/-- Product of all five step matrices around the pentagon `T₀ → T₁ → T₂ → T₃ → T₄ → T₀`. -/
@[expose] noncomputable def pentagonProduct (z : Fin 5 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  pentagonStepMatrix 4 z * pentagonStepMatrix 3 z * pentagonStepMatrix 2 z *
    pentagonStepMatrix 1 z * pentagonStepMatrix 0 z

private def triIn (T : Fin 3 → Fin 5 × Fin 5 × Fin 5) (t : Fin 5 × Fin 5 × Fin 5) : Bool :=
  (T 0 == t) || (T 1 == t) || (T 2 == t)

private theorem triIn_eq_mem {T : Fin 3 → Fin 5 × Fin 5 × Fin 5} {t : Fin 5 × Fin 5 × Fin 5}
    (h : triIn T t = true) : t = T 0 ∨ t = T 1 ∨ t = T 2 := by
  simp only [triIn, Bool.or_eq_true, beq_iff_eq] at h; rcases h with (h | h) | h <;> simp [h]

private def quadStepValid (step : Fin 5) (isFw : Bool) (i j k l : Fin 5) : Bool :=
  let Tsrc := pentagonTriang step; let Tdst := pentagonTriang (step + 1)
  let cSrc := triIdx Tsrc (sortTri (3 * step) (3 * step + 3) (3 * step + 4))
  let cDst := triIdx Tdst (sortTri (3 * step) (3 * step + 3) (3 * step + 4))
  if isFw then
    let r1 := triIdx Tdst (sortTri i j l); let r2 := triIdx Tdst (sortTri j k l)
    let c1 := triIdx Tsrc (sortTri i j k); let c2 := triIdx Tsrc (sortTri i k l)
    cDst != r1 && cDst != r2 && r1 != r2 && cSrc != c1 && cSrc != c2 && c1 != c2 &&
      triIn Tdst (sortTri i j l) && triIn Tdst (sortTri j k l) &&
      triIn Tsrc (sortTri i j k) && triIn Tsrc (sortTri i k l)
  else
    let r1 := triIdx Tdst (sortTri i j k); let r2 := triIdx Tdst (sortTri i k l)
    let c1 := triIdx Tsrc (sortTri i j l); let c2 := triIdx Tsrc (sortTri j k l)
    cDst != r1 && cDst != r2 && r1 != r2 && cSrc != c1 && cSrc != c2 && c1 != c2 &&
      triIn Tdst (sortTri i j k) && triIn Tdst (sortTri i k l) &&
      triIn Tsrc (sortTri i j l) && triIn Tsrc (sortTri j k l)

private theorem quadStepValid_cases (step : Fin 5) :
    quadStepValid step true (3 * step) (3 * step + 1) (3 * step + 2) (3 * step + 3) &&
    quadStepValid step true (3 * step) (3 * step + 3) (3 * step + 2) (3 * step + 1) &&
    quadStepValid step true (3 * step + 2) (3 * step + 3) (3 * step) (3 * step + 1) &&
    quadStepValid step true (3 * step + 2) (3 * step + 1) (3 * step) (3 * step + 3) &&
    quadStepValid step false (3 * step + 1) (3 * step + 2) (3 * step + 3) (3 * step) &&
    quadStepValid step false (3 * step + 1) (3 * step) (3 * step + 3) (3 * step + 2) &&
    quadStepValid step false (3 * step + 3) (3 * step) (3 * step + 1) (3 * step + 2) &&
    quadStepValid step false (3 * step + 3) (3 * step + 2) (3 * step + 1) (3 * step) =
      true := by
  fin_cases step <;> decide

private theorem stepMatrixFromVerts_orthog {step : Fin 5} {i v₁ k v₃ : Fin 5} {isFw : Bool}
    {z : Fin 5 → ℝ} (hik : z i ≠ z k) (hv : z v₁ ≠ z v₃)
    (hd1 : quadStepValid step isFw i v₁ k v₃ = true)
    (hd2 : quadStepValid step isFw i v₃ k v₁ = true) :
    (stepMatrixFromVerts step i v₁ k v₃ isFw z)ᵀ *
        stepMatrixFromVerts step i v₁ k v₃ isFw z = 1 ∧
      stepMatrixFromVerts step i v₁ k v₃ isFw z *
        (stepMatrixFromVerts step i v₁ k v₃ isFw z)ᵀ = 1 := by
  rw [stepMatrixFromVerts]; dsimp only
  cases isFw
  · simp only [quadStepValid, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne]
      at hd1 hd2
    by_cases hjl : z v₁ < z v₃ <;> simp only [hjl, ↓reduceIte, Bool.false_eq_true]
    · obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, _⟩, _⟩, _⟩, _⟩ := hd1
      exact flipMat3_orthog ⟨h1, h2, h3, h4, h5, h6⟩
        (by simpa [neg_sq] using kCos_sq_add_kSin_sq _ hik hv)
    · obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, _⟩, _⟩, _⟩, _⟩ := hd2
      exact flipMat3_orthog ⟨h1, h2, h3, h4, h5, h6⟩
        (by simpa [neg_sq] using kCos_sq_add_kSin_sq _ hik hv.symm)
  · simp only [quadStepValid, ↓reduceIte, Bool.and_eq_true, bne_iff_ne] at hd1 hd2
    by_cases hjl : z v₁ < z v₃ <;> simp only [hjl, ↓reduceIte]
    · obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, _⟩, _⟩, _⟩, _⟩ := hd1
      exact flipMat3_orthog ⟨h1, h2, h3, h4, h5, h6⟩ (kCos_sq_add_kSin_sq _ hik hv)
    · obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, _⟩, _⟩, _⟩, _⟩ := hd2
      exact flipMat3_orthog ⟨h1, h2, h3, h4, h5, h6⟩ (kCos_sq_add_kSin_sq _ hik hv.symm)

private theorem fin5_quad_distinct (step : Fin 5) :
    (3 * step ≠ 3 * step + 1) ∧ (3 * step ≠ 3 * step + 2) ∧ (3 * step ≠ 3 * step + 3) ∧
    (3 * step + 1 ≠ 3 * step + 2) ∧ (3 * step + 1 ≠ 3 * step + 3) ∧
    (3 * step + 2 ≠ 3 * step + 3) := by
  fin_cases step <;> decide

/-- Each `3 × 3` pentagon step matrix is complex orthogonal (`Mᵀ * M = 1` and `M * Mᵀ = 1`)
whenever `z : Fin 5 → ℝ` is injective. -/
theorem pentagonStepMatrix_orthog (step : Fin 5) {z : Fin 5 → ℝ} (hz : Function.Injective z) :
    (pentagonStepMatrix step z)ᵀ * pentagonStepMatrix step z = 1 ∧
    pentagonStepMatrix step z * (pentagonStepMatrix step z)ᵀ = 1 := by
  obtain ⟨_, hd02, _, _, hd13, _⟩ := fin5_quad_distinct step
  have hcases := quadStepValid_cases step
  simp only [Bool.and_eq_true] at hcases
  rcases hcases with ⟨⟨⟨⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hc4⟩, hc5⟩, hc6⟩, hc7⟩
  rw [pentagonStepMatrix]; split_ifs
  · exact stepMatrixFromVerts_orthog (hz.ne hd02) (hz.ne hd13) hc0 hc1
  · exact stepMatrixFromVerts_orthog (hz.ne hd13) (hz.ne hd02.symm) hc4 hc5
  · exact stepMatrixFromVerts_orthog (hz.ne hd02.symm) (hz.ne hd13.symm) hc2 hc3
  · exact stepMatrixFromVerts_orthog (hz.ne hd13.symm) (hz.ne hd02) hc6 hc7

/-! ## Cyclic Shift Equivariance -/

private def shiftTri (t : Fin 5 × Fin 5 × Fin 5) : Fin 5 × Fin 5 × Fin 5 :=
  sortTri (t.1 + 3) (t.2.1 + 3) (t.2.2 + 3)

private def shiftIdx (step : Fin 5) (i : Fin 3) : Fin 3 :=
  triIdx (pentagonTriang (step + 1)) (shiftTri (pentagonTriang step i))

private def shiftPermMat (step : Fin 5) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun r c ↦ if r = shiftIdx step c then 1 else 0

private theorem shiftIdx_inj (step : Fin 5) : Function.Injective (shiftIdx step) := by
  fin_cases step <;> intro a b <;> fin_cases a <;> fin_cases b <;> decide

private theorem shiftPermMat_orthog (step : Fin 5) :
    (shiftPermMat step)ᵀ * shiftPermMat step = 1 ∧
    shiftPermMat step * (shiftPermMat step)ᵀ = 1 := by
  have hinj := shiftIdx_inj step
  have hsurj : Function.Surjective (shiftIdx step) := Finite.injective_iff_surjective.mp hinj
  constructor <;> ext i j
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, shiftPermMat, Matrix.of_apply,
      Matrix.one_apply, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, hinj.eq_iff]
  · rcases hsurj i with ⟨a, rfl⟩; rcases hsurj j with ⟨b, rfl⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, shiftPermMat, Matrix.of_apply,
      Matrix.one_apply, hinj.eq_iff, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, eq_comm]

private theorem shiftPermMat_conj_flipMat3 (stepDst stepSrc : Fin 5)
    (r₀ r₁ r₂ c₀ c₁ c₂ : Fin 3) (c s : ℂ) :
    shiftPermMat stepDst * flipMat3 r₀ r₁ r₂ c₀ c₁ c₂ c s * (shiftPermMat stepSrc)ᵀ =
      flipMat3 (shiftIdx stepDst r₀) (shiftIdx stepDst r₁) (shiftIdx stepDst r₂)
        (shiftIdx stepSrc c₀) (shiftIdx stepSrc c₁) (shiftIdx stepSrc c₂) c s := by
  have hinjD := shiftIdx_inj stepDst; have hinjS := shiftIdx_inj stepSrc
  rcases Finite.injective_iff_surjective.mp hinjD with hsurjD
  rcases Finite.injective_iff_surjective.mp hinjS with hsurjS
  ext row col; rcases hsurjD row with ⟨r, rfl⟩; rcases hsurjS col with ⟨col', rfl⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, shiftPermMat, Matrix.of_apply,
    flipMat3_apply, Fin.sum_univ_three, hinjD.eq_iff, hinjS.eq_iff]
  fin_cases r <;> fin_cases col' <;> simp

private theorem sortTri_shift (a b c : Fin 5) :
    sortTri (a + 3) (b + 3) (c + 3) = shiftTri (sortTri a b c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private theorem shiftIdx_triIdx_src (step : Fin 5) (a b c : Fin 5)
    (hmem : sortTri a b c = pentagonTriang step 0 ∨ sortTri a b c = pentagonTriang step 1 ∨
      sortTri a b c = pentagonTriang step 2) :
    shiftIdx step (triIdx (pentagonTriang step) (sortTri a b c)) =
      triIdx (pentagonTriang (step + 1)) (sortTri (a + 3) (b + 3) (c + 3)) := by
  rw [sortTri_shift]; rcases hmem with h | h | h <;> rw [h] <;> fin_cases step <;> decide

private theorem fixed_tri_mem (step : Fin 5) :
    triIn (pentagonTriang step) (sortTri (3 * step) (3 * step + 3) (3 * step + 4)) = true := by
  fin_cases step <;> decide

private theorem fixed_tri_mem_dst (step : Fin 5) :
    triIn (pentagonTriang (step + 1))
      (sortTri (3 * step) (3 * step + 3) (3 * step + 4)) = true := by
  fin_cases step <;> decide

private def shiftVerts (z : Fin 5 → ℝ) : Fin 5 → ℝ := fun v ↦ z (v + 3)

private theorem shiftVerts_inj {z : Fin 5 → ℝ} (hz : Function.Injective z) :
    Function.Injective (shiftVerts z) := fun _ _ hab ↦ by simpa using hz hab

private theorem stepMatrixFromVerts_shift (step : Fin 5) (i v₁ k v₃ : Fin 5) (isFw : Bool)
    (z : Fin 5 → ℝ) (hd1 : quadStepValid step isFw i v₁ k v₃ = true)
    (hd2 : quadStepValid step isFw i v₃ k v₁ = true) :
    stepMatrixFromVerts (step + 1) (i + 3) (v₁ + 3) (k + 3) (v₃ + 3) isFw z =
      shiftPermMat (step + 1) * stepMatrixFromVerts step i v₁ k v₃ isFw (shiftVerts z) *
        (shiftPermMat step)ᵀ := by
  have h3s : 3 * (step + 1) + 3 = (3 * step + 3) + 3 ∧
      3 * (step + 1) + 4 = (3 * step + 4) + 3 ∧ 3 * (step + 1) = 3 * step + 3 := by
    fin_cases step <;> decide
  have hfSrc := triIn_eq_mem (fixed_tri_mem step)
  have hfDst := triIn_eq_mem (fixed_tri_mem_dst step)
  rw [stepMatrixFromVerts, stepMatrixFromVerts]; dsimp only [shiftVerts]
  rw [h3s.1, h3s.2.1, h3s.2.2]
  (cases isFw <;>
    [(simp only [quadStepValid, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hd1 hd2
      by_cases hjl : z (v₁ + 3) < z (v₃ + 3) <;>
        simp only [hjl, ↓reduceIte, Bool.false_eq_true] <;>
        [obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, hm1⟩, hm2⟩, hm3⟩, hm4⟩ := hd1;
         obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, hm1⟩, hm2⟩, hm3⟩, hm4⟩ := hd2]);
     (simp only [quadStepValid, ↓reduceIte, Bool.and_eq_true] at hd1 hd2
      by_cases hjl : z (v₁ + 3) < z (v₃ + 3) <;> simp only [hjl, ↓reduceIte] <;>
        [obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, hm1⟩, hm2⟩, hm3⟩, hm4⟩ := hd1;
         obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, hm1⟩, hm2⟩, hm3⟩, hm4⟩ := hd2])]) <;>
  (rw [shiftPermMat_conj_flipMat3]
   exact flipMat3_congr (shiftIdx_triIdx_src _ _ _ _ hfDst).symm
     (shiftIdx_triIdx_src _ _ _ _ (triIn_eq_mem hm1)).symm
     (shiftIdx_triIdx_src _ _ _ _ (triIn_eq_mem hm2)).symm
     (shiftIdx_triIdx_src _ _ _ _ hfSrc).symm
     (shiftIdx_triIdx_src _ _ _ _ (triIn_eq_mem hm3)).symm
     (shiftIdx_triIdx_src _ _ _ _ (triIn_eq_mem hm4)).symm _ _)

private theorem pentagonStepMatrix_shift (step : Fin 5) (z : Fin 5 → ℝ) :
    pentagonStepMatrix (step + 1) z =
      shiftPermMat (step + 1) * pentagonStepMatrix step (shiftVerts z) *
        (shiftPermMat step)ᵀ := by
  have h3 : 3 * (step + 1) + 1 = (3 * step + 1) + 3 ∧ 3 * (step + 1) + 2 = (3 * step + 2) + 3 ∧
      3 * (step + 1) + 3 = (3 * step + 3) + 3 ∧ 3 * (step + 1) = 3 * step + 3 := by
    fin_cases step <;> decide
  have hcases := quadStepValid_cases step; simp only [Bool.and_eq_true] at hcases
  rcases hcases with ⟨⟨⟨⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hc4⟩, hc5⟩, hc6⟩, hc7⟩
  rw [pentagonStepMatrix, pentagonStepMatrix]; dsimp only [shiftVerts]
  rw [h3.1, h3.2.1, h3.2.2.1, h3.2.2.2]
  by_cases ha : z (3 * step + 3) ≤ z (3 * step + 1 + 3) ∧
      z (3 * step + 3) ≤ z (3 * step + 2 + 3) ∧ z (3 * step + 3) ≤ z (3 * step + 3 + 3)
  · simp only [ha]; exact stepMatrixFromVerts_shift step _ _ _ _ true z hc0 hc1
  · simp only [ha, ↓reduceIte]
    by_cases hb : z (3 * step + 1 + 3) ≤ z (3 * step + 2 + 3) ∧
        z (3 * step + 1 + 3) ≤ z (3 * step + 3 + 3)
    · simp only [hb]; exact stepMatrixFromVerts_shift step _ _ _ _ false z hc4 hc5
    · simp only [hb, ↓reduceIte]
      by_cases hc : z (3 * step + 2 + 3) ≤ z (3 * step + 3 + 3)
      · simp only [hc, ↓reduceIte]; exact stepMatrixFromVerts_shift step _ _ _ _ true z hc2 hc3
      · simp only [hc, ↓reduceIte]; exact stepMatrixFromVerts_shift step _ _ _ _ false z hc6 hc7

private theorem step_conj_cancel {A B P Q R : Matrix (Fin 3) (Fin 3) ℂ} (hQ : Qᵀ * Q = 1) :
    (P * A * Qᵀ) * (Q * B * Rᵀ) = P * (A * B) * Rᵀ := by
  calc (P * A * Qᵀ) * (Q * B * Rᵀ) = P * A * (Qᵀ * Q) * B * Rᵀ := by simp only [Matrix.mul_assoc]
    _ = P * (A * B) * Rᵀ := by rw [hQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]

private theorem orthog_conj_eq_one_iff {P X : Matrix (Fin 3) (Fin 3) ℂ}
    (hL : Pᵀ * P = 1) (hR : P * Pᵀ = 1) : P * X * Pᵀ = 1 ↔ X = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Matrix.mul_one, hR]⟩
  have h1 : Pᵀ * (P * X * Pᵀ) * P = X := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Pᵀ P, hL, Matrix.one_mul, Matrix.mul_one]
  rw [← h1, h, Matrix.mul_one, hL]

private theorem orthog_mul_comm_eq_one {A B : Matrix (Fin 3) (Fin 3) ℂ}
    (hL : Aᵀ * A = 1) (hR : A * Aᵀ = 1) : B * A = 1 ↔ A * B = 1 :=
  ⟨fun h ↦ by
    have hB : B = Aᵀ := by calc B = B * A * Aᵀ := by rw [Matrix.mul_assoc, hR, Matrix.mul_one]
      _ = Aᵀ := by rw [h, Matrix.one_mul]
    rw [hB, hR], fun h ↦ by
    have hB : B = Aᵀ := by calc B = Aᵀ * (A * B) := by rw [← Matrix.mul_assoc, hL, Matrix.one_mul]
      _ = Aᵀ := by rw [h, Matrix.mul_one]
    rw [hB, hL]⟩

private theorem pentagonProduct_shift_step (z : Fin 5 → ℝ) (hz : Function.Injective z) :
    pentagonProduct z = 1 ↔ pentagonProduct (shiftVerts z) = 1 := by
  have h4 := pentagonStepMatrix_shift 3 z; have h3 := pentagonStepMatrix_shift 2 z
  have h2 := pentagonStepMatrix_shift 1 z; have h1 := pentagonStepMatrix_shift 0 z
  have h0 := pentagonStepMatrix_shift 4 z
  simp only [Fin.reduceAdd] at h4 h3 h2 h1 h0
  have hconj : pentagonProduct z =
      shiftPermMat 4 * ((pentagonStepMatrix 3 (shiftVerts z) * pentagonStepMatrix 2 (shiftVerts z) *
        pentagonStepMatrix 1 (shiftVerts z) * pentagonStepMatrix 0 (shiftVerts z)) *
        pentagonStepMatrix 4 (shiftVerts z)) * (shiftPermMat 4)ᵀ := by
    rw [pentagonProduct, h4, h3, h2, h1, h0, step_conj_cancel (shiftPermMat_orthog 3).1,
      step_conj_cancel (shiftPermMat_orthog 2).1, step_conj_cancel (shiftPermMat_orthog 1).1,
      step_conj_cancel (shiftPermMat_orthog 0).1]
  rw [hconj, orthog_conj_eq_one_iff (shiftPermMat_orthog 4).1 (shiftPermMat_orthog 4).2]
  have ho4 := pentagonStepMatrix_orthog 4 (shiftVerts_inj hz)
  rw [orthog_mul_comm_eq_one ho4.1 ho4.2, pentagonProduct]; simp only [Matrix.mul_assoc]

private theorem pentagonProduct_shift_iter (k : ℕ) (z : Fin 5 → ℝ) (hz : Function.Injective z) :
    pentagonProduct (shiftVerts^[k] z) = 1 ↔ pentagonProduct z = 1 := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact (ih (shiftVerts z) (shiftVerts_inj hz)).trans (pentagonProduct_shift_step z hz).symm

/-! ## Universal 120-Permutation Pentagon Theorem -/

private def pairEnds (k : Fin 10) : Fin 5 × Fin 5 :=
  match k with
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (0, 4) | 4 => (1, 2)
  | 5 => (1, 3) | 6 => (1, 4) | 7 => (2, 3) | 8 => (2, 4) | 9 => (3, 4)

private def pairIdx (a b : Fin 5) : Fin 10 :=
  match (if a ≤ b then a else b), (if a ≤ b then b else a) with
  | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 2 | 0, 4 => 3 | 1, 2 => 4
  | 1, 3 => 5 | 1, 4 => 6 | 2, 3 => 7 | 2, 4 => 8 | _, _ => 9

private theorem pairEnds_lt (k : Fin 10) : (pairEnds k).1 < (pairEnds k).2 := by
  fin_cases k <;> decide

private theorem pairEnds_pairIdx {a b : Fin 5} (hab : a ≠ b) :
    pairEnds (pairIdx a b) = (min a b, max a b) := by revert a b hab; decide

private noncomputable def sVal (u : Fin 5 → ℝ) (k : Fin 10) : ℂ :=
  (Real.sqrt (u (pairEnds k).2 - u (pairEnds k).1) : ℂ)

private theorem sVal_sq {u : Fin 5 → ℝ} (hu : StrictMono u) (k : Fin 10) :
    sVal u k ^ 2 = (u (pairEnds k).2 : ℂ) - (u (pairEnds k).1 : ℂ) := by
  rw [sVal, ← Complex.ofReal_pow, Real.sq_sqrt (sub_nonneg.mpr (le_of_lt (hu (pairEnds_lt k))))]
  push_cast; ring

private theorem sVal_ne_zero {u : Fin 5 → ℝ} (hu : StrictMono u) (k : Fin 10) : sVal u k ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (sub_pos.mpr (hu (pairEnds_lt k)))))

private theorem sqrt_abs_sub_eq_sVal {u : Fin 5 → ℝ} (hu : StrictMono u)
    {a b : Fin 5} (hab : a ≠ b) : (Real.sqrt |u a - u b| : ℂ) = sVal u (pairIdx a b) := by
  rw [sVal, pairEnds_pairIdx hab]
  rcases lt_or_gt_of_ne hab with h | h
  · rw [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h), abs_of_neg (sub_neg.mpr (hu h)),
      neg_sub]
  · rw [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h),
      abs_of_nonneg (sub_nonneg.mpr (le_of_lt (hu h)))]

private structure SMonom where
  sgn : Int
  hasI : Bool
  p1 : Fin 10
  p2 : Fin 10
  deriving DecidableEq

private noncomputable def evalSMonom (u : Fin 5 → ℝ) (m : SMonom) : ℂ :=
  (m.sgn : ℂ) * (if m.hasI then Complex.I else 1) * sVal u m.p1 * sVal u m.p2

private noncomputable def evalOptSMonom (u : Fin 5 → ℝ) : Option SMonom → ℂ
  | none => 0
  | some m => evalSMonom u m

private def quadTypeRk (isIJKL : Bool) (rkj rkk rkl : Fin 5) : QuadType :=
  if isIJKL then if rkk < rkj then .B else if rkl < rkk then .C else .A
  else if rkk < rkj then .E else if rkl < rkk then .F else .D

private def ltB (a b : Fin 5) : Bool := a.val < b.val

private def crossPosBool (a1 b1 a2 b2 a3 b3 a4 b4 : Fin 5) : Bool :=
  (xor (ltB a1 b1) (ltB a2 b2)) == (xor (ltB a3 b3) (ltB a4 b4))

private theorem mul_neg_iff_xor {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a * b < 0 ↔ xor (decide (a < 0)) (decide (b < 0)) = true := by
  classical
  rcases lt_or_gt_of_ne ha with ha | ha <;> rcases lt_or_gt_of_ne hb with hb | hb
  · simp [ha, hb, not_lt_of_gt (mul_pos_of_neg_of_neg ha hb)]
  · simp [ha, mul_neg_of_neg_of_pos ha hb, not_lt_of_gt hb]
  · simp [hb, mul_neg_of_pos_of_neg ha hb, not_lt_of_gt ha]
  · simp [not_lt_of_gt (mul_pos ha hb), not_lt_of_gt ha, not_lt_of_gt hb]

private theorem cross_sign_eq {u : Fin 5 → ℝ} (hu : StrictMono u)
    {a1 b1 a2 b2 a3 b3 a4 b4 : Fin 5}
    (h1 : a1 ≠ b1) (h2 : a2 ≠ b2) (h3 : a3 ≠ b3) (h4 : a4 ≠ b4) :
    (if 0 ≤ ((u a1 - u b1) * (u a2 - u b2)) / ((u a3 - u b3) * (u a4 - u b4))
      then (1 : ℂ) else Complex.I) =
      (if !(crossPosBool a1 b1 a2 b2 a3 b3 a4 b4) then Complex.I else 1) := by
  have hd : ∀ {x y : Fin 5}, x ≠ y → u x - u y ≠ 0 := fun h ↦ sub_ne_zero.mpr (hu.injective.ne h)
  have hlt : ∀ x y : Fin 5, decide (u x - u y < 0) = ltB x y := fun x y ↦ by
    simp only [ltB, sub_neg, hu.lt_iff_lt, Fin.lt_def]
  have hdiv : 0 ≤ ((u a1 - u b1) * (u a2 - u b2)) / ((u a3 - u b3) * (u a4 - u b4)) ↔
      ((u a1 - u b1) * (u a2 - u b2) < 0 ↔ (u a3 - u b3) * (u a4 - u b4) < 0) := by
    rcases lt_or_gt_of_ne (mul_ne_zero (hd h1) (hd h2)) with hp | hp <;>
      rcases lt_or_gt_of_ne (mul_ne_zero (hd h3) (hd h4)) with hq | hq
    · simp [hp, hq, le_of_lt (div_pos_of_neg_of_neg hp hq)]
    · simp [hp, not_le_of_gt (div_neg_of_neg_of_pos hp hq), not_lt_of_gt hq]
    · simp [hq, not_le_of_gt (div_neg_of_pos_of_neg hp hq), not_lt_of_gt hp]
    · simp [le_of_lt (div_pos hp hq), not_lt_of_gt hp, not_lt_of_gt hq]
  rw [mul_neg_iff_xor (hd h1) (hd h2), mul_neg_iff_xor (hd h3) (hd h4), hlt, hlt, hlt, hlt]
    at hdiv
  have hiff : 0 ≤ ((u a1 - u b1) * (u a2 - u b2)) / ((u a3 - u b3) * (u a4 - u b4)) ↔
      crossPosBool a1 b1 a2 b2 a3 b3 a4 b4 = true := by
    rw [hdiv, crossPosBool]
    cases xor (ltB a1 b1) (ltB a2 b2) <;> cases xor (ltB a3 b3) (ltB a4 b4) <;> simp
  by_cases hc : crossPosBool a1 b1 a2 b2 a3 b3 a4 b4 = true
  · simp [hiff.mpr hc, hc]
  · simp [mt hiff.mp hc, Bool.eq_false_iff.mpr hc]

private structure StepMat where
  d1 : Fin 10
  d2 : Fin 10
  cDst : Fin 3
  r1 : Fin 3
  r2 : Fin 3
  cSrc : Fin 3
  c1 : Fin 3
  c2 : Fin 3
  dM : SMonom
  cM : SMonom
  sM : SMonom
  nsM : SMonom

private def StepMat.get (m : StepMat) (r col : Fin 3) : Option SMonom :=
  if r == m.cDst && col == m.cSrc then some m.dM
  else if r == m.r1 && col == m.c1 then some m.cM
  else if r == m.r1 && col == m.c2 then some m.sM
  else if r == m.r2 && col == m.c1 then some m.nsM
  else if r == m.r2 && col == m.c2 then some m.cM else none

private def stepFromVertsRk (step : Fin 5) (rk : Fin 5 → Fin 5)
    (i v₁ k v₃ : Fin 5) (isFw : Bool) : StepMat :=
  let Tsrc := pentagonTriang step; let Tdst := pentagonTriang (step + 1)
  let cSrc := triIdx Tsrc (sortTri (3 * step) (3 * step + 3) (3 * step + 4))
  let cDst := triIdx Tdst (sortTri (3 * step) (3 * step + 3) (3 * step + 4))
  let (j, l, isIJKL) := if rk v₁ < rk v₃ then (v₁, v₃, true) else (v₃, v₁, false)
  let q := quadTypeRk isIJKL (rk j) (rk k) (rk l)
  let ri := rk i; let rj := rk j; let rkk := rk k; let rl := rk l
  let d1 := pairIdx ri rkk; let d2 := pairIdx rj rl
  let cI := !(crossPosBool ri rl rj rkk ri rkk rj rl)
  let sI := !(crossPosBool ri rj rkk rl ri rkk rj rl)
  let sSgn : Int := if isFw then rBit q else -(rBit q)
  let (r₁, r₂, c₁, c₂) :=
    if isFw then (triIdx Tdst (sortTri i j l), triIdx Tdst (sortTri j k l),
      triIdx Tsrc (sortTri i j k), triIdx Tsrc (sortTri i k l))
    else (triIdx Tdst (sortTri i j k), triIdx Tdst (sortTri i k l),
      triIdx Tsrc (sortTri i j l), triIdx Tsrc (sortTri j k l))
  ⟨d1, d2, cDst, r₁, r₂, cSrc, c₁, c₂, ⟨1, false, d1, d2⟩, ⟨sBit q, cI, pairIdx ri rl,
    pairIdx rj rkk⟩, ⟨sSgn, sI, pairIdx ri rj, pairIdx rkk rl⟩,
    ⟨-sSgn, sI, pairIdx ri rj, pairIdx rkk rl⟩⟩

private def stepDataRk (step : Fin 5) (rk : Fin 5 → Fin 5) : StepMat :=
  let u₀ := 3 * step; let u₁ := 3 * step + 1; let u₂ := 3 * step + 2; let u₃ := 3 * step + 3
  if rk u₀ ≤ rk u₁ ∧ rk u₀ ≤ rk u₂ ∧ rk u₀ ≤ rk u₃ then stepFromVertsRk step rk u₀ u₁ u₂ u₃ true
  else if rk u₁ ≤ rk u₂ ∧ rk u₁ ≤ rk u₃ then stepFromVertsRk step rk u₁ u₂ u₃ u₀ false
  else if rk u₂ ≤ rk u₃ then stepFromVertsRk step rk u₂ u₃ u₀ u₁ true
  else stepFromVertsRk step rk u₃ u₀ u₁ u₂ false

private theorem stepFromVertsRk_spec {step : Fin 5} {z u : Fin 5 → ℝ} {rk : Fin 5 → Fin 5}
    (hu : StrictMono u) (hrk : Function.Injective rk) (hz : ∀ v, z v = u (rk v))
    {i v₁ k v₃ : Fin 5} (isFw : Bool)
    (hd : i ≠ v₁ ∧ i ≠ k ∧ i ≠ v₃ ∧ v₁ ≠ k ∧ v₁ ≠ v₃ ∧ k ≠ v₃) (r col : Fin 3) :
    (sVal u (stepFromVertsRk step rk i v₁ k v₃ isFw).d1 *
        sVal u (stepFromVertsRk step rk i v₁ k v₃ isFw).d2) *
      stepMatrixFromVerts step i v₁ k v₃ isFw z r col =
      evalOptSMonom u ((stepFromVertsRk step rk i v₁ k v₃ isFw).get r col) := by
  obtain ⟨hiv1, hik, hiv3, hv1k, hv1v3, hkv3⟩ := hd
  have hQuad : ∀ {j l : Fin 5} {isIJKL : Bool}
      (hij : i ≠ j) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l),
      let q := quadTypeOf isIJKL (z j) (z k) (z l); let ri := rk i; let rj := rk j
      let rkk := rk k; let rl := rk l; let cI := !(crossPosBool ri rl rj rkk ri rkk rj rl)
      let d := sVal u (pairIdx ri rkk) * sVal u (pairIdx rj rl)
      let sI := !(crossPosBool ri rj rkk rl ri rkk rj rl)
      let sSgn : Int := if isFw then rBit q else -(rBit q)
      ∀ r₀ r₁ r₂ c₀ c₁ c₂ : Fin 3,
      d * flipMat3 r₀ r₁ r₂ c₀ c₁ c₂ (kCos q (z i) (z j) (z k) (z l))
          (if isFw then kSin q (z i) (z j) (z k) (z l)
            else -kSin q (z i) (z j) (z k) (z l)) r col =
        evalOptSMonom u (StepMat.get ⟨pairIdx ri rkk, pairIdx rj rl, r₀, r₁, r₂, c₀, c₁, c₂,
          ⟨1, false, pairIdx ri rkk, pairIdx rj rl⟩, ⟨sBit q, cI, pairIdx ri rl, pairIdx rj rkk⟩,
          ⟨sSgn, sI, pairIdx ri rj, pairIdx rkk rl⟩,
          ⟨-sSgn, sI, pairIdx ri rj, pairIdx rkk rl⟩⟩ r col) := by
    intro j l isIJKL hij hil hjk hjl hkl q ri rj rkk rl cI d sI sSgn r₀ r₁ r₂ c₀ c₁ c₂
    have h1 := sVal_ne_zero hu (pairIdx ri rkk); have h2 := sVal_ne_zero hu (pairIdx rj rl)
    dsimp only [ri, rj, rkk, rl] at h1 h2
    have hc : d * kCos q (z i) (z j) (z k) (z l) =
        evalSMonom u ⟨sBit q, cI, pairIdx ri rl, pairIdx rj rkk⟩ := by
      dsimp only [d, ri, rj, rkk, rl, cI, evalSMonom]; rw [kCos_def, hz i, hz j, hz k, hz l,
        cSqrtRat_mul_div_mul, cross_sign_eq hu (hrk.ne hil) (hrk.ne hjk) (hrk.ne hik) (hrk.ne hjl),
        sqrt_abs_sub_eq_sVal hu (hrk.ne hil), sqrt_abs_sub_eq_sVal hu (hrk.ne hjk),
        sqrt_abs_sub_eq_sVal hu (hrk.ne hik), sqrt_abs_sub_eq_sVal hu (hrk.ne hjl)]
      field_simp [h1, h2]
    have hs : d * kSin q (z i) (z j) (z k) (z l) = (rBit q : ℂ) *
        (if sI then Complex.I else 1) * sVal u (pairIdx ri rj) * sVal u (pairIdx rkk rl) := by
      dsimp only [d, ri, rj, rkk, rl, sI]; rw [kSin_def, hz i, hz j, hz k, hz l,
        cSqrtRat_mul_div_mul, cross_sign_eq hu (hrk.ne hij) (hrk.ne hkl) (hrk.ne hik) (hrk.ne hjl),
        sqrt_abs_sub_eq_sVal hu (hrk.ne hij), sqrt_abs_sub_eq_sVal hu (hrk.ne hkl),
        sqrt_abs_sub_eq_sVal hu (hrk.ne hik), sqrt_abs_sub_eq_sVal hu (hrk.ne hjl)]
      field_simp [h1, h2]
    have hs1 : d * (if isFw then kSin q (z i) (z j) (z k) (z l)
        else -kSin q (z i) (z j) (z k) (z l)) =
        evalSMonom u ⟨sSgn, sI, pairIdx ri rj, pairIdx rkk rl⟩ := by
      cases isFw <;> simp only [sSgn, evalSMonom, Bool.false_eq_true, ↓reduceIte,
        Int.cast_neg, neg_mul, mul_neg] <;> rw [hs]
    rw [flipMat3_apply]; simp only [StepMat.get, Bool.and_eq_true, beq_iff_eq]
    by_cases h0 : r = r₀ ∧ col = c₀
    · simp only [eq_true h0, ↓reduceIte, evalOptSMonom, d, evalSMonom, Bool.false_eq_true,
        Int.cast_one]; ring
    by_cases h1' : r = r₁ ∧ col = c₁
    · simp only [eq_false h0, eq_true h1', ↓reduceIte, evalOptSMonom]; exact hc
    by_cases h2' : r = r₁ ∧ col = c₂
    · simp only [eq_false h0, eq_false h1', eq_true h2', ↓reduceIte, evalOptSMonom]; exact hs1
    by_cases h3' : r = r₂ ∧ col = c₁
    · simp only [eq_false h0, eq_false h1', eq_false h2', eq_true h3', ↓reduceIte, evalOptSMonom]
      rw [mul_neg, hs1]; simp only [evalSMonom, Int.cast_neg]; ring
    by_cases h4' : r = r₂ ∧ col = c₂
    · simp only [eq_false h0, eq_false h1', eq_false h2', eq_false h3', eq_true h4', ↓reduceIte,
        evalOptSMonom]; exact hc
    · simp only [eq_false h0, eq_false h1', eq_false h2', eq_false h3', eq_false h4', ↓reduceIte,
        evalOptSMonom, mul_zero]
  rw [stepMatrixFromVerts, stepFromVertsRk]; dsimp only
  have hlt : z v₁ < z v₃ ↔ rk v₁ < rk v₃ := by rw [hz v₁, hz v₃, hu.lt_iff_lt]
  have hq : ∀ b x y, quadTypeOf b (z x) (z k) (z y) = quadTypeRk b (rk x) (rk k) (rk y) :=
    fun b x y ↦ by simp only [quadTypeOf, quadTypeRk, hz, hu.lt_iff_lt]
  by_cases hv : rk v₁ < rk v₃
  · cases isFw <;> simp only [hv, hlt.mpr hv, Bool.false_eq_true, ↓reduceIte] <;>
      (rw [← hq]; exact hQuad (isIJKL := true) hiv1 hiv3 hv1k hv1v3 hkv3 _ _ _ _ _ _)
  · have hvz : ¬ z v₁ < z v₃ := fun h ↦ hv (hlt.mp h)
    cases isFw <;> simp only [hv, hvz, Bool.false_eq_true, ↓reduceIte] <;>
      (rw [← hq]; exact hQuad (isIJKL := false) hiv3 hiv1 hkv3.symm hv1v3.symm hv1k.symm
        _ _ _ _ _ _)

private theorem stepDataRk_spec {step : Fin 5} {z u : Fin 5 → ℝ} {rk : Fin 5 → Fin 5}
    (hu : StrictMono u) (hrk : Function.Injective rk) (hz : ∀ v, z v = u (rk v))
    (r col : Fin 3) :
    (sVal u (stepDataRk step rk).d1 * sVal u (stepDataRk step rk).d2) *
      pentagonStepMatrix step z r col = evalOptSMonom u ((stepDataRk step rk).get r col) := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := fin5_quad_distinct step
  have hle : ∀ a b : Fin 5, z a ≤ z b ↔ rk a ≤ rk b := fun a b ↦ by rw [hz a, hz b, hu.le_iff_le]
  simp only [pentagonStepMatrix, stepDataRk, hle]; split_ifs
  · exact stepFromVertsRk_spec hu hrk hz true ⟨h01, h02, h03, h12, h13, h23⟩ r col
  · exact stepFromVertsRk_spec hu hrk hz false
      ⟨h12, h13, h01.symm, h23, h02.symm, h03.symm⟩ r col
  · exact stepFromVertsRk_spec hu hrk hz true
      ⟨h23, h02.symm, h12.symm, h03.symm, h13.symm, h01⟩ r col
  · exact stepFromVertsRk_spec hu hrk hz false ⟨h03.symm, h13.symm, h23.symm, h01, h02, h12⟩ r col

private noncomputable def evalSList (u : Fin 5 → ℝ) (l : List (Fin 10)) : ℂ :=
  (l.map (sVal u)).prod

private noncomputable def evalPairsList (u : Fin 5 → ℝ) (l : List (Fin 10)) : ℂ :=
  (l.map fun k ↦ sVal u k ^ 2).prod

private def toggleS (x : Fin 10) : List (Fin 10) → Bool × List (Fin 10)
  | [] => (false, [x])
  | y :: ys =>
    if x == y then (true, ys) else if x.val < y.val then (false, x :: y :: ys)
    else let r := toggleS x ys; (r.1, y :: r.2)

private theorem evalSList_toggleS (u : Fin 5 → ℝ) (x : Fin 10) (l : List (Fin 10)) :
    evalSList u l * sVal u x =
      (if (toggleS x l).1 then sVal u x ^ 2 else 1) * evalSList u (toggleS x l).2 := by
  induction l with
  | nil => simp [toggleS, evalSList]
  | cons y ys ih =>
    by_cases h1 : x = y
    · subst h1; simp [toggleS, evalSList]; ring
    · have hbeq : (x == y) = false := beq_false_of_ne h1
      by_cases h2 : x.val < y.val
      · simp [toggleS, hbeq, h2, evalSList]; ring
      · simp only [toggleS, hbeq, h2, Bool.false_eq_true, ↓reduceIte]
        have hmul : evalSList u (y :: ys) * sVal u x = sVal u y * (evalSList u ys * sVal u x) := by
          simp [evalSList]; ring
        rw [hmul, ih]; cases (toggleS x ys).1 <;> simp [evalSList]; ring

private def reduceStep (acc : List (Fin 10) × List (Fin 10)) (x : Fin 10) :
    List (Fin 10) × List (Fin 10) :=
  let r := toggleS x acc.1; if r.1 then (r.2, x :: acc.2) else (r.2, acc.2)

private def reduceSList (sList : List (Fin 10)) : List (Fin 10) × List (Fin 10) :=
  sList.foldl reduceStep ([], [])

private theorem evalSList_reduceSList (u : Fin 5 → ℝ) (sList : List (Fin 10)) :
    evalSList u sList =
      evalSList u (reduceSList sList).1 * evalPairsList u (reduceSList sList).2 := by
  have hfold : ∀ (xs : List (Fin 10)) (acc : List (Fin 10) × List (Fin 10)),
      evalSList u acc.1 * evalPairsList u acc.2 * evalSList u xs =
        evalSList u (xs.foldl reduceStep acc).1 * evalPairsList u (xs.foldl reduceStep acc).2 := by
    intro xs; induction xs with
    | nil => intro acc; simp [evalSList]
    | cons x xs ih =>
      intro acc; simp only [List.foldl_cons]
      have h1 : evalSList u acc.1 * evalPairsList u acc.2 * evalSList u (x :: xs) =
          (evalSList u acc.1 * sVal u x) * evalPairsList u acc.2 * evalSList u xs := by
        simp [evalSList]; ring
      rw [h1, evalSList_toggleS u x acc.1, show (if (toggleS x acc.1).1 then sVal u x ^ 2 else 1) *
          evalSList u (toggleS x acc.1).2 * evalPairsList u acc.2 =
          evalSList u (reduceStep acc x).1 * evalPairsList u (reduceStep acc x).2 by
        simp only [reduceStep]; cases (toggleS x acc.1).1 <;> simp [evalPairsList]; ring]
      exact ih (reduceStep acc x)
  simpa [reduceSList, evalSList, evalPairsList] using hfold sList ([], [])

private structure QMonom where
  hasI : Bool
  sRem : List (Fin 10)
  e0 : Nat
  e1 : Nat
  e2 : Nat
  e3 : Nat
  e4 : Nat

private theorem eq_of_ordIf {a b : Nat} {k : Ordering}
    (h : (if a == b then k else if a < b then .lt else .gt) = .eq) : a = b ∧ k = .eq := by
  by_cases h1 : a = b
  · simp only [h1, beq_self_eq_true, ↓reduceIte] at h; exact ⟨h1, h⟩
  · by_cases h2 : a < b <;> simp [beq_false_of_ne h1, h2] at h

private def cmpListFin10 : List (Fin 10) → List (Fin 10) → Ordering
  | [], [] => .eq | [], _ :: _ => .lt | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    if x.val == y.val then cmpListFin10 xs ys else if x.val < y.val then .lt else .gt

private theorem eq_of_cmpList_eq : ∀ {a b : List (Fin 10)}, cmpListFin10 a b = .eq → a = b
  | [], [], _ => rfl | [], _ :: _, h => by simp [cmpListFin10] at h
  | _ :: _, [], h => by simp [cmpListFin10] at h
  | x :: xs, y :: ys, h => by
    obtain ⟨h1, h2⟩ := eq_of_ordIf h; rw [Fin.ext h1, eq_of_cmpList_eq h2]

private def QMonom.cmp (a b : QMonom) : Ordering :=
  match a.hasI, b.hasI with
  | false, true => .lt | true, false => .gt
  | _, _ =>
    match cmpListFin10 a.sRem b.sRem with
    | .eq =>
      if a.e0 == b.e0 then if a.e1 == b.e1 then if a.e2 == b.e2 then
        if a.e3 == b.e3 then if a.e4 == b.e4 then .eq else if a.e4 < b.e4 then .lt else .gt
        else if a.e3 < b.e3 then .lt else .gt
      else if a.e2 < b.e2 then .lt else .gt
      else if a.e1 < b.e1 then .lt else .gt
      else if a.e0 < b.e0 then .lt else .gt
    | o => o

private theorem QMonom.eq_of_cmp_eq {a b : QMonom} (h : a.cmp b = .eq) : a = b := by
  rcases a with ⟨ha, sa, a0, a1, a2, a3, a4⟩; rcases b with ⟨hb, sb, b0, b1, b2, b3, b4⟩
  simp only [QMonom.cmp] at h
  have hI : ha = hb := by cases ha <;> cases hb <;> first | rfl | (simp at h)
  subst hI
  have hmt : ∀ (x : Bool) (y : Ordering),
      (match x, x with | false, true => Ordering.lt | true, false => Ordering.gt | _, _ => y) =
        y := fun | false, _ => rfl | true, _ => rfl
  rw [hmt] at h
  cases hcm : cmpListFin10 sa sb with
  | lt => rw [hcm] at h; cases h
  | gt => rw [hcm] at h; cases h
  | eq =>
    rw [hcm] at h
    obtain ⟨h0, h⟩ := eq_of_ordIf h; obtain ⟨h1, h⟩ := eq_of_ordIf h
    obtain ⟨h2, h⟩ := eq_of_ordIf h; obtain ⟨h3, h⟩ := eq_of_ordIf h
    obtain ⟨h4, _⟩ := eq_of_ordIf h
    rw [eq_of_cmpList_eq hcm, h0, h1, h2, h3, h4]

private def QMonom.inc (i : Fin 5) (m : QMonom) : QMonom :=
  match i with
  | 0 => { m with e0 := m.e0 + 1 } | 1 => { m with e1 := m.e1 + 1 }
  | 2 => { m with e2 := m.e2 + 1 } | 3 => { m with e3 := m.e3 + 1 }
  | 4 => { m with e4 := m.e4 + 1 }

private noncomputable def QMonom.eval (u : Fin 5 → ℝ) (m : QMonom) : ℂ :=
  (if m.hasI then Complex.I else 1) * evalSList u m.sRem *
    ((u 0 : ℂ) ^ m.e0 * (u 1 : ℂ) ^ m.e1 * (u 2 : ℂ) ^ m.e2 *
      (u 3 : ℂ) ^ m.e3 * (u 4 : ℂ) ^ m.e4)

private theorem QMonom.eval_inc (u : Fin 5 → ℝ) (i : Fin 5) (m : QMonom) :
    (m.inc i).eval u = (u i : ℂ) * m.eval u := by
  rcases m with ⟨_ | _, _, _, _, _, _, _⟩ <;> fin_cases i <;>
    simp [QMonom.inc, QMonom.eval] <;> ring

private abbrev QPoly := List (QMonom × Int)

private noncomputable def evalQPoly (u : Fin 5 → ℝ) : QPoly → ℂ
  | [] => 0
  | (m, c) :: rest => (c : ℂ) * m.eval u + evalQPoly u rest

private def insertQPoly (m : QMonom) (c : Int) : QPoly → QPoly
  | [] => if c == 0 then [] else [(m, c)]
  | (m1, c1) :: rest =>
    match m.cmp m1 with
    | .eq => let c' := c + c1; if c' == 0 then rest else (m1, c') :: rest
    | .lt => if c == 0 then (m1, c1) :: rest else (m, c) :: (m1, c1) :: rest
    | .gt => (m1, c1) :: insertQPoly m c rest

private theorem evalQPoly_insert (u : Fin 5 → ℝ) (m : QMonom) (c : Int) (q : QPoly) :
    evalQPoly u (insertQPoly m c q) = (c : ℂ) * m.eval u + evalQPoly u q := by
  induction q with
  | nil => by_cases hc : c = 0 <;> simp [insertQPoly, evalQPoly, hc, beq_false_of_ne]
  | cons hd tl ih =>
    rcases hd with ⟨m1, c1⟩; simp only [insertQPoly]
    cases hcmp : m.cmp m1 with
    | eq =>
      rw [QMonom.eq_of_cmp_eq hcmp]
      by_cases hc : c + c1 = 0
      · simp only [beq_iff_eq.mpr hc, ↓reduceIte, evalQPoly, ← add_assoc, ← add_mul]
        rw [show (c : ℂ) + c1 = 0 by exact_mod_cast hc, zero_mul, zero_add]
      · simp [beq_false_of_ne hc, evalQPoly, Int.cast_add]; ring
    | lt => by_cases hc : c = 0 <;> simp [hc, beq_false_of_ne, evalQPoly]
    | gt => simp only [evalQPoly, ih]; ring

private def addQPoly (p q : QPoly) : QPoly :=
  p.foldl (fun acc (m, c) ↦ insertQPoly m c acc) q

private theorem evalQPoly_add (u : Fin 5 → ℝ) (p q : QPoly) :
    evalQPoly u (addQPoly p q) = evalQPoly u p + evalQPoly u q := by
  induction p generalizing q with
  | nil => simp [addQPoly, evalQPoly]
  | cons hd tl ih =>
    simp only [addQPoly, List.foldl_cons, evalQPoly]
    change evalQPoly u (addQPoly tl (insertQPoly hd.1 hd.2 q)) = _
    rw [ih, evalQPoly_insert]; ring

private def mulDiffQPoly (b a : Fin 5) (p : QPoly) : QPoly :=
  addQPoly (p.map fun (m, c) ↦ (m.inc b, c)) (p.map fun (m, c) ↦ (m.inc a, -c))

private theorem evalQPoly_mulDiff (u : Fin 5 → ℝ) (b a : Fin 5) (p : QPoly) :
    evalQPoly u (mulDiffQPoly b a p) = ((u b : ℂ) - (u a : ℂ)) * evalQPoly u p := by
  have hvar : ∀ (i : Fin 5) (s : Int),
      evalQPoly u (p.map fun (m, c) ↦ (m.inc i, s * c)) = (s : ℂ) * (u i : ℂ) * evalQPoly u p := by
    intro i s; induction p with
    | nil => simp [evalQPoly]
    | cons hd tl ih =>
      simp only [List.map_cons, evalQPoly, QMonom.eval_inc, Int.cast_mul]; rw [ih]; ring
  rw [mulDiffQPoly, evalQPoly_add]
  have h1 := hvar b 1; have h2 := hvar a (-1)
  simp only [one_mul, Int.cast_one, neg_mul, Int.cast_neg] at h1 h2; rw [h1, h2]; ring

private def pairsToQPoly (sgn : Int) (hasI : Bool) (rem pairs : List (Fin 10)) : QPoly :=
  pairs.foldl (fun p k ↦ mulDiffQPoly (pairEnds k).2 (pairEnds k).1 p)
    (if sgn == 0 then [] else [(⟨hasI, rem, 0, 0, 0, 0, 0⟩, sgn)])

private theorem evalQPoly_pairsToQPoly {u : Fin 5 → ℝ} (hu : StrictMono u)
    (sgn : Int) (hasI : Bool) (rem pairs : List (Fin 10)) :
    evalQPoly u (pairsToQPoly sgn hasI rem pairs) =
      (sgn : ℂ) * (if hasI then Complex.I else 1) * evalSList u rem * evalPairsList u pairs := by
  have hfold : ∀ (ks : List (Fin 10)) (p : QPoly),
      evalQPoly u (ks.foldl (fun p k ↦ mulDiffQPoly (pairEnds k).2 (pairEnds k).1 p) p) =
        evalQPoly u p * evalPairsList u ks := by
    intro ks; induction ks with
    | nil => intro p; simp [evalPairsList]
    | cons k ks ih =>
      intro p; simp only [List.foldl_cons, evalPairsList, List.map_cons, List.prod_cons]
      rw [ih, evalQPoly_mulDiff, ← sVal_sq hu k]; simp only [evalPairsList]; ring
  rw [pairsToQPoly, hfold]
  by_cases hs : sgn = 0
  · subst hs; simp [evalQPoly]
  · cases hasI <;> simp [hs, evalQPoly, QMonom.eval, mul_assoc]

private def mulBoolI (a b : Bool) : Bool × Int := (xor a b, if a && b then -1 else 1)

private def collectOptSMonoms (sgn : Int) (hasI : Bool) (acc : List (Fin 10)) :
    List (Option SMonom) → Option (Int × Bool × List (Fin 10))
  | [] => some (sgn, hasI, acc) | none :: _ => none
  | some m :: rest =>
    let r := mulBoolI hasI m.hasI
    collectOptSMonoms (sgn * m.sgn * r.2) r.1 (m.p1 :: m.p2 :: acc) rest

private def mulOptSMonomsQPoly (sgn : Int) (sExtra : List (Fin 10))
    (ms : List (Option SMonom)) : QPoly :=
  match collectOptSMonoms sgn false sExtra ms with
  | none => []
  | some (s, b, sl) => let (rem, pairs) := reduceSList sl; pairsToQPoly s b rem pairs

private theorem evalQPoly_mulOptSMonoms {u : Fin 5 → ℝ} (hu : StrictMono u)
    (sgn : Int) (sExtra : List (Fin 10)) (ms : List (Option SMonom)) :
    evalQPoly u (mulOptSMonomsQPoly sgn sExtra ms) =
      (sgn : ℂ) * evalSList u sExtra * (ms.map (evalOptSMonom u)).prod := by
  have hmI : ∀ a b : Bool, ((mulBoolI a b).2 : ℂ) *
      (if (mulBoolI a b).1 then Complex.I else 1) =
      (if a then Complex.I else 1) * (if b then Complex.I else 1) := by
    intro a b; cases a <;> cases b <;> simp [mulBoolI]
  have hcol : ∀ (xs : List (Option SMonom)) (s : Int) (b : Bool) (acc : List (Fin 10)),
      (match collectOptSMonoms s b acc xs with
        | none => (0 : ℂ)
        | some (s', b', sl) => (s' : ℂ) * (if b' then Complex.I else 1) * evalSList u sl) =
        (s : ℂ) * (if b then Complex.I else 1) * evalSList u acc *
          (xs.map (evalOptSMonom u)).prod := by
    intro xs; induction xs with
    | nil => intro s b acc; simp [collectOptSMonoms]
    | cons x xs ih =>
      intro s b acc; cases x with
      | none => simp [collectOptSMonoms, evalOptSMonom]
      | some m =>
        simp only [collectOptSMonoms, List.map_cons, List.prod_cons, evalOptSMonom]
        rw [ih]; have hm := hmI b m.hasI
        simp only [evalSList, List.map_cons, List.prod_cons, evalSMonom, Int.cast_mul] at hm ⊢
        rw [mul_assoc ((s : ℂ) * m.sgn), hm]; ring
  rw [mulOptSMonomsQPoly]
  have h0 := hcol ms sgn false sExtra
  simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at h0
  cases h : collectOptSMonoms sgn false sExtra ms with
  | none => rw [h] at h0; simpa [evalQPoly] using h0
  | some val =>
    rcases val with ⟨s, b, sl⟩; rw [h] at h0; dsimp only at h0 ⊢
    rw [evalQPoly_pairsToQPoly hu, mul_assoc ((s : ℂ) * _), ← evalSList_reduceSList u sl, h0]

private def entryDiffQPoly (s0 s1 s2 s3 s4 : StepMat) (r c : Fin 3) : QPoly :=
  let lhs := ([0, 1, 2] : List (Fin 3)).foldl (fun acc i1 ↦
    ([0, 1, 2] : List (Fin 3)).foldl (fun acc2 i2 ↦
      addQPoly acc2 (mulOptSMonomsQPoly 1 [s4.d1, s4.d2, s0.d1, s0.d2]
        [s3.get r i1, s2.get i1 i2, s1.get i2 c])) acc) []
  let rhs := ([0, 1, 2] : List (Fin 3)).foldl (fun acc i1 ↦
    addQPoly acc (mulOptSMonomsQPoly (-1) [s3.d1, s3.d2, s2.d1, s2.d2, s1.d1, s1.d2]
      [s4.get i1 r, s0.get c i1])) []
  addQPoly lhs rhs

private theorem evalQPoly_entryDiff {u : Fin 5 → ℝ} (hu : StrictMono u)
    (rk : Fin 5 → Fin 5) (r c : Fin 3) :
    let s0 := stepDataRk 0 rk; let s1 := stepDataRk 1 rk; let s2 := stepDataRk 2 rk
    let s3 := stepDataRk 3 rk; let s4 := stepDataRk 4 rk
    evalQPoly u (entryDiffQPoly s0 s1 s2 s3 s4 r c) =
      let d := fun s : StepMat ↦ sVal u s.d1 * sVal u s.d2
      d s4 * d s0 * (∑ i1 : Fin 3, ∑ i2 : Fin 3, evalOptSMonom u (s3.get r i1) *
          evalOptSMonom u (s2.get i1 i2) * evalOptSMonom u (s1.get i2 c)) -
        d s3 * d s2 * d s1 * (∑ i1 : Fin 3,
          evalOptSMonom u (s4.get i1 r) * evalOptSMonom u (s0.get c i1)) := by
  simp only [entryDiffQPoly, List.foldl_cons, List.foldl_nil, evalQPoly_add, evalQPoly, zero_add,
    evalQPoly_mulOptSMonoms hu, evalSList, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, Fin.sum_univ_three]
  ring

private def perms6_0 : List (Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  [(1, 2, 3, 4), (1, 2, 4, 3), (1, 3, 2, 4), (1, 3, 4, 2), (1, 4, 2, 3), (1, 4, 3, 2)]
private def perms6_1 : List (Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  [(2, 1, 3, 4), (2, 1, 4, 3), (2, 3, 1, 4), (2, 3, 4, 1), (2, 4, 1, 3), (2, 4, 3, 1)]
private def perms6_2 : List (Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  [(3, 1, 2, 4), (3, 1, 4, 2), (3, 2, 1, 4), (3, 2, 4, 1), (3, 4, 1, 2), (3, 4, 2, 1)]
private def perms6_3 : List (Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  [(4, 1, 2, 3), (4, 1, 3, 2), (4, 2, 1, 3), (4, 2, 3, 1), (4, 3, 1, 2), (4, 3, 2, 1)]
private def perms24 : List (Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  perms6_0 ++ perms6_1 ++ perms6_2 ++ perms6_3

private def rankOfTuple (t : Fin 5 × Fin 5 × Fin 5 × Fin 5) (v : Fin 5) : Fin 5 :=
  if v == 0 then 0 else if v == t.1 then 1 else if v == t.2.1 then 2
  else if v == t.2.2.1 then 3 else 4

private def tuplePropsOk (t : Fin 5 × Fin 5 × Fin 5 × Fin 5) : Bool :=
  rankOfTuple t 0 == 0 && rankOfTuple t t.1 == 1 && rankOfTuple t t.2.1 == 2 &&
  rankOfTuple t t.2.2.1 == 3 && rankOfTuple t t.2.2.2 == 4 &&
  ([0, 1, 2, 3, 4] : List (Fin 5)).all (fun x ↦ ([0, 1, 2, 3, 4] : List (Fin 5)).all
    (fun y ↦ (rankOfTuple t x != rankOfTuple t y) || x == y)) &&
  ([0, 1, 2, 3, 4] : List (Fin 5)).all (fun v ↦
    v == 0 || v == t.1 || v == t.2.1 || v == t.2.2.1 || v == t.2.2.2)

private def checkPerm (t : Fin 5 × Fin 5 × Fin 5 × Fin 5) : Bool :=
  let rk := rankOfTuple t
  ([0, 1, 2] : List (Fin 3)).all fun r ↦ ([0, 1, 2] : List (Fin 3)).all fun c ↦
    (entryDiffQPoly (stepDataRk 0 rk) (stepDataRk 1 rk) (stepDataRk 2 rk)
      (stepDataRk 3 rk) (stepDataRk 4 rk) r c).isEmpty

private theorem mem_1234_of_ne_zero {x : Fin 5} (hx : x ≠ 0) :
    x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by fin_cases x <;> simp_all

private theorem mem_perms24 (a b c d : Fin 5)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (a, b, c, d) ∈ perms24 := by
  rcases mem_1234_of_ne_zero ha with rfl | rfl | rfl | rfl <;>
    rcases mem_1234_of_ne_zero hb with rfl | rfl | rfl | rfl <;>
    rcases mem_1234_of_ne_zero hc with rfl | rfl | rfl | rfl <;>
    rcases mem_1234_of_ne_zero hd with rfl | rfl | rfl | rfl <;> first | contradiction | decide

private theorem mem_1234_ne_zero {x : Fin 5}
    (hx : x ∈ ([1, 2, 3, 4] : List (Fin 5))) : x ≠ 0 := by revert x hx; decide

private theorem all_tupleProps_ok : perms24.all tuplePropsOk = true := by decide
private theorem perms6_0_ok : perms6_0.all checkPerm = true := by decide
private theorem perms6_1_ok : perms6_1.all checkPerm = true := by decide
private theorem perms6_2_ok : perms6_2.all checkPerm = true := by decide
private theorem perms6_3_ok : perms6_3.all checkPerm = true := by decide

private theorem all_perms24_ok : perms24.all checkPerm = true := by
  simp only [perms24, List.all_append, perms6_0_ok, perms6_1_ok, perms6_2_ok, perms6_3_ok,
    Bool.and_self]

private theorem rankOfTuple_props {t : Fin 5 × Fin 5 × Fin 5 × Fin 5} (ht : t ∈ perms24) :
    rankOfTuple t 0 = 0 ∧ rankOfTuple t t.1 = 1 ∧ rankOfTuple t t.2.1 = 2 ∧
    rankOfTuple t t.2.2.1 = 3 ∧ rankOfTuple t t.2.2.2 = 4 ∧
    Function.Injective (rankOfTuple t) ∧
    (∀ v : Fin 5, v = 0 ∨ v = t.1 ∨ v = t.2.1 ∨ v = t.2.2.1 ∨ v = t.2.2.2) := by
  have h := List.all_eq_true.mp all_tupleProps_ok t ht
  simp only [tuplePropsOk, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, hinj⟩, hcov⟩
  simp only [List.all_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hinj hcov
  refine ⟨h0, h1, h2, h3, h4, fun x y hxy ↦ ?_, fun v ↦ ?_⟩
  · rcases hinj x (by fin_cases x <;> decide) y (by fin_cases y <;> decide) with hne | heq <;>
      [exact absurd hxy hne; exact heq]
  · rcases hcov v (by fin_cases v <;> decide) with (((h | h) | h) | h) | h <;> simp [h]

private theorem entryDiffQPoly_eq_nil {t : Fin 5 × Fin 5 × Fin 5 × Fin 5}
    (ht : t ∈ perms24) (r c : Fin 3) :
    let rk := rankOfTuple t
    entryDiffQPoly (stepDataRk 0 rk) (stepDataRk 1 rk) (stepDataRk 2 rk)
      (stepDataRk 3 rk) (stepDataRk 4 rk) r c = [] := by
  have h := List.all_eq_true.mp all_perms24_ok t ht
  simp only [checkPerm, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at h
  exact List.isEmpty_iff.mp (by fin_cases r <;> fin_cases c <;> simp [h])

private theorem strictMono_fin5 {a b c d e : ℝ}
    (h0 : a < b) (h1 : b < c) (h2 : c < d) (h3 : d < e) : StrictMono ![a, b, c, d, e] :=
  Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> assumption

private theorem pentagonProduct_eq_one_of_min_zero {z : Fin 5 → ℝ}
    (hz : Function.Injective z) (h0 : ∀ v : Fin 5, z 0 ≤ z v) : pentagonProduct z = 1 := by
  classical
  let r : Fin 5 → Fin 5 → Prop := fun x y ↦ z x ≤ z y
  have : Std.Total r := ⟨fun x y ↦ le_total (z x) (z y)⟩
  have : IsTrans (Fin 5) r := ⟨fun _ _ _ ↦ le_trans⟩
  let L := ([1, 2, 3, 4] : List (Fin 5)).insertionSort r
  have hperm : L.Perm [1, 2, 3, 4] := List.perm_insertionSort r _
  have hlen := hperm.length_eq
  have hpw : L.Pairwise r := List.pairwise_insertionSort r ([1, 2, 3, 4] : List _)
  have hnd : L.Nodup := hperm.nodup_iff.mpr (by decide)
  rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | e⟩⟩⟩⟩ <;>
    try (simp only [List.length_nil, List.length_cons] at hlen; linarith)
  have hmem : ∀ x ∈ ([a, b, c, d] : List (Fin 5)), x ∈ ([1, 2, 3, 4] : List (Fin 5)) :=
    fun x hx ↦ hperm.mem_iff.mp hx
  have ha0 := mem_1234_ne_zero (hmem a (by simp)); have hb0 := mem_1234_ne_zero (hmem b (by simp))
  have hc0 := mem_1234_ne_zero (hmem c (by simp)); have hd0 := mem_1234_ne_zero (hmem d (by simp))
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd
  rcases hnd with ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩
  have htmem := mem_perms24 a b c d ha0 hb0 hc0 hd0 hab hac had hbc hbd hcd
  obtain ⟨hr0, hra, hrb, hrc, hrd, hrinj, hcover⟩ := rankOfTuple_props htmem
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hpw
  let u : Fin 5 → ℝ := ![z 0, z a, z b, z c, z d]
  have hu : StrictMono u := strictMono_fin5 (lt_of_le_of_ne (h0 a) (hz.ne ha0.symm))
    (lt_of_le_of_ne hpw.1.1 (hz.ne hab)) (lt_of_le_of_ne hpw.2.1.1 (hz.ne hbc))
    (lt_of_le_of_ne hpw.2.2.1 (hz.ne hcd))
  have hzu : ∀ v : Fin 5, z v = u (rankOfTuple (a, b, c, d) v) := fun v ↦ by
    rcases hcover v with rfl | rfl | rfl | rfl | rfl <;> simp [u, hr0, hra, hrb, hrc, hrd]
  let rk := rankOfTuple (a, b, c, d)
  let d_ : Fin 5 → ℂ := fun s ↦ sVal u (stepDataRk s rk).d1 * sVal u (stepDataRk s rk).d2
  have hd_ne : ∀ s : Fin 5, d_ s ≠ 0 := fun s ↦ mul_ne_zero (sVal_ne_zero hu _) (sVal_ne_zero hu _)
  have hmid : pentagonStepMatrix 3 z * pentagonStepMatrix 2 z * pentagonStepMatrix 1 z =
      (pentagonStepMatrix 4 z)ᵀ * (pentagonStepMatrix 0 z)ᵀ := by
    ext r c; have hrc := evalQPoly_entryDiff hu rk r c; dsimp only at hrc
    rw [entryDiffQPoly_eq_nil htmem r c, evalQPoly] at hrc
    have hsub := sub_eq_zero.mp hrc.symm
    have hlhs : ∑ i1 : Fin 3, ∑ i2 : Fin 3, evalOptSMonom u ((stepDataRk 3 rk).get r i1) *
        evalOptSMonom u ((stepDataRk 2 rk).get i1 i2) *
        evalOptSMonom u ((stepDataRk 1 rk).get i2 c) = d_ 3 * d_ 2 * d_ 1 *
        ((pentagonStepMatrix 3 z * pentagonStepMatrix 2 z * pentagonStepMatrix 1 z) r c) := by
      simp only [Matrix.mul_apply, Fin.sum_univ_three, d_]; dsimp only [rk]
      simp only [← stepDataRk_spec (z := z) hu hrinj hzu]; ring
    have hrhs : ∑ i1 : Fin 3, evalOptSMonom u ((stepDataRk 4 rk).get i1 r) *
        evalOptSMonom u ((stepDataRk 0 rk).get c i1) =
        d_ 4 * d_ 0 * (((pentagonStepMatrix 4 z)ᵀ * (pentagonStepMatrix 0 z)ᵀ) r c) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, d_]; dsimp only [rk]
      simp only [← stepDataRk_spec (z := z) hu hrinj hzu]; ring
    rw [hlhs, hrhs] at hsub
    refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (hd_ne 4) (hd_ne 0))
      (mul_ne_zero (mul_ne_zero (hd_ne 3) (hd_ne 2)) (hd_ne 1))) ?_
    rw [mul_assoc (d_ 4 * d_ 0), mul_assoc (d_ 4 * d_ 0), hsub]; ring
  have ho4 := pentagonStepMatrix_orthog 4 hz; have ho0 := pentagonStepMatrix_orthog 0 hz
  calc pentagonProduct z = pentagonStepMatrix 4 z *
        (pentagonStepMatrix 3 z * pentagonStepMatrix 2 z * pentagonStepMatrix 1 z) *
        pentagonStepMatrix 0 z := by simp only [pentagonProduct, Matrix.mul_assoc]
    _ = (pentagonStepMatrix 4 z * (pentagonStepMatrix 4 z)ᵀ) *
        ((pentagonStepMatrix 0 z)ᵀ * pentagonStepMatrix 0 z) := by
        rw [hmid]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [ho4.2, ho0.1, Matrix.mul_one]

private theorem fin5_ofNat_succ (k : ℕ) : Fin.ofNat 5 (k + 1) = Fin.ofNat 5 k + 1 :=
  Fin.ext (by simp only [Fin.val_add, Fin.val_ofNat, Nat.mod_add_mod]; rfl)

private theorem shiftVerts_iterate (k : ℕ) (z : Fin 5 → ℝ) (w : Fin 5) :
    shiftVerts^[k] z w = z (w + 3 * Fin.ofNat 5 k) := by
  induction k generalizing w with
  | zero => simp [Fin.ofNat_eq_cast]
  | succ k ih =>
    rw [Function.iterate_succ_apply', shiftVerts, ih, fin5_ofNat_succ]
    congr 1; generalize Fin.ofNat 5 k = a; fin_cases w <;> fin_cases a <;> decide

private theorem shiftVerts_iterate_inj (k : ℕ) {z : Fin 5 → ℝ} (hz : Function.Injective z) :
    Function.Injective (shiftVerts^[k] z) := by
  induction k generalizing z with
  | zero => exact hz
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih (shiftVerts_inj hz)

/-- Universal 120-permutation pentagon identity: for any injective `z : Fin 5 → ℝ`, the
product of all five step matrices around the pentagon equals the identity matrix. -/
theorem pentagon_product_eq_one {z : Fin 5 → ℝ} (hz : Function.Injective z) :
    pentagonProduct z = 1 := by
  obtain ⟨v₀, _, hv₀⟩ := Finset.exists_min_image Finset.univ z Finset.univ_nonempty
  let k : ℕ := (2 * v₀ : Fin 5).val
  have hk : 3 * Fin.ofNat 5 k = v₀ := by fin_cases v₀ <;> decide
  have hmin : ∀ v : Fin 5, shiftVerts^[k] z 0 ≤ shiftVerts^[k] z v := fun v ↦ by
    rw [shiftVerts_iterate, shiftVerts_iterate, zero_add, hk]
    exact hv₀ (v + v₀) (Finset.mem_univ _)
  exact (pentagonProduct_shift_iter k z hz).mp
    (pentagonProduct_eq_one_of_min_zero (shiftVerts_iterate_inj k hz) hmin)

/-! ## Appendix A Pentagon Computation -/

/-- First explicit `3 × 3` matrix from Appendix A (angle `φ₁₂₃₄`). -/
@[expose] noncomputable def appAMatrix1 (z : Fin 5 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let c := cSqrtRat (((z 0 - z 3) * (z 1 - z 2)) / ((z 0 - z 2) * (z 1 - z 3)))
  let s := cSqrtRat (((z 0 - z 1) * (z 2 - z 3)) / ((z 0 - z 2) * (z 1 - z 3)))
  Matrix.of ![![c, 0, -s], ![s, 0, c], ![0, 1, 0]]
theorem appAMatrix1_def (z : Fin 5 → ℝ) : appAMatrix1 z =
  let c := cSqrtRat (((z 0 - z 3) * (z 1 - z 2)) / ((z 0 - z 2) * (z 1 - z 3)))
  let s := cSqrtRat (((z 0 - z 1) * (z 2 - z 3)) / ((z 0 - z 2) * (z 1 - z 3)))
  Matrix.of ![![c, 0, -s], ![s, 0, c], ![0, 1, 0]] := rfl
/-- Second explicit `3 × 3` matrix from Appendix A (angle `φ₁₃₄₅`). -/
@[expose] noncomputable def appAMatrix2 (z : Fin 5 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let c := cSqrtRat (((z 0 - z 4) * (z 2 - z 3)) / ((z 0 - z 3) * (z 2 - z 4)))
  let s := cSqrtRat (((z 0 - z 2) * (z 3 - z 4)) / ((z 0 - z 3) * (z 2 - z 4)))
  Matrix.of ![![1, 0, 0], ![0, c, s], ![0, -s, c]]
/-- Third explicit `3 × 3` matrix from Appendix A (angle `φ₁₂₄₅`). -/
@[expose] noncomputable def appAMatrix3 (z : Fin 5 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let c := cSqrtRat (((z 0 - z 4) * (z 1 - z 3)) / ((z 0 - z 3) * (z 1 - z 4)))
  let s := cSqrtRat (((z 0 - z 1) * (z 3 - z 4)) / ((z 0 - z 3) * (z 1 - z 4)))
  Matrix.of ![![c, s, 0], ![0, 0, 1], ![-s, c, 0]]
theorem appAMatrix3_def (z : Fin 5 → ℝ) : appAMatrix3 z =
  let c := cSqrtRat (((z 0 - z 4) * (z 1 - z 3)) / ((z 0 - z 3) * (z 1 - z 4)))
  let s := cSqrtRat (((z 0 - z 1) * (z 3 - z 4)) / ((z 0 - z 3) * (z 1 - z 4)))
  Matrix.of ![![c, s, 0], ![0, 0, 1], ![-s, c, 0]] := rfl
/-- Fourth explicit `3 × 3` matrix from Appendix A (angle `φ₂₃₄₅`). -/
@[expose] noncomputable def appAMatrix4 (z : Fin 5 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let c := cSqrtRat (((z 1 - z 4) * (z 2 - z 3)) / ((z 1 - z 3) * (z 2 - z 4)))
  let s := cSqrtRat (((z 1 - z 2) * (z 3 - z 4)) / ((z 1 - z 3) * (z 2 - z 4)))
  Matrix.of ![![1, 0, 0], ![0, c, s], ![0, -s, c]]
/-- Fifth explicit `3 × 3` matrix from Appendix A (angle `φ₁₂₃₅`). -/
@[expose] noncomputable def appAMatrix5 (z : Fin 5 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let c := cSqrtRat (((z 0 - z 4) * (z 1 - z 2)) / ((z 0 - z 2) * (z 1 - z 4)))
  let s := cSqrtRat (((z 0 - z 1) * (z 2 - z 4)) / ((z 0 - z 2) * (z 1 - z 4)))
  Matrix.of ![![c, -s, 0], ![s, c, 0], ![0, 0, 1]]

private theorem appAMatrices_flipMat3 (z : Fin 5 → ℝ) :
    appAMatrix1 z = flipMat3 2 1 0 1 2 0
      (cSqrtRat (((z 0 - z 3) * (z 1 - z 2)) / ((z 0 - z 2) * (z 1 - z 3))))
      (cSqrtRat (((z 0 - z 1) * (z 2 - z 3)) / ((z 0 - z 2) * (z 1 - z 3)))) ∧
    appAMatrix2 z = flipMat3 0 1 2 0 1 2
      (cSqrtRat (((z 0 - z 4) * (z 2 - z 3)) / ((z 0 - z 3) * (z 2 - z 4))))
      (cSqrtRat (((z 0 - z 2) * (z 3 - z 4)) / ((z 0 - z 3) * (z 2 - z 4)))) ∧
    appAMatrix3 z = flipMat3 1 0 2 2 0 1
      (cSqrtRat (((z 0 - z 4) * (z 1 - z 3)) / ((z 0 - z 3) * (z 1 - z 4))))
      (cSqrtRat (((z 0 - z 1) * (z 3 - z 4)) / ((z 0 - z 3) * (z 1 - z 4)))) ∧
    appAMatrix4 z = flipMat3 0 1 2 0 1 2
      (cSqrtRat (((z 1 - z 4) * (z 2 - z 3)) / ((z 1 - z 3) * (z 2 - z 4))))
      (cSqrtRat (((z 1 - z 2) * (z 3 - z 4)) / ((z 1 - z 3) * (z 2 - z 4)))) ∧
    appAMatrix5 z = flipMat3 2 1 0 2 1 0
      (cSqrtRat (((z 0 - z 4) * (z 1 - z 2)) / ((z 0 - z 2) * (z 1 - z 4))))
      (cSqrtRat (((z 0 - z 1) * (z 2 - z 4)) / ((z 0 - z 2) * (z 1 - z 4)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp [appAMatrix1, appAMatrix2, appAMatrix3, appAMatrix4, appAMatrix5, flipMat3_apply])

/-- All five matrices from Appendix A are complex orthogonal (`Mᵀ * M = 1` and `M * Mᵀ = 1`)
for any injective `z : Fin 5 → ℝ`. -/
theorem appAMatrices_orthog {z : Fin 5 → ℝ} (hz : Function.Injective z) :
    ((appAMatrix1 z)ᵀ * appAMatrix1 z = 1 ∧ appAMatrix1 z * (appAMatrix1 z)ᵀ = 1) ∧
    ((appAMatrix2 z)ᵀ * appAMatrix2 z = 1 ∧ appAMatrix2 z * (appAMatrix2 z)ᵀ = 1) ∧
    ((appAMatrix3 z)ᵀ * appAMatrix3 z = 1 ∧ appAMatrix3 z * (appAMatrix3 z)ᵀ = 1) ∧
    ((appAMatrix4 z)ᵀ * appAMatrix4 z = 1 ∧ appAMatrix4 z * (appAMatrix4 z)ᵀ = 1) ∧
    ((appAMatrix5 z)ᵀ * appAMatrix5 z = 1 ∧ appAMatrix5 z * (appAMatrix5 z)ᵀ = 1) := by
  obtain ⟨hf1, hf2, hf3, hf4, hf5⟩ := appAMatrices_flipMat3 z
  have horth : ∀ {r₀ r₁ r₂ c₀ c₁ c₂ : Fin 3} {a b c d : Fin 5},
      r₀ ≠ r₁ ∧ r₀ ≠ r₂ ∧ r₁ ≠ r₂ ∧ c₀ ≠ c₁ ∧ c₀ ≠ c₂ ∧ c₁ ≠ c₂ → a ≠ c → b ≠ d →
      let cs := cSqrtRat (((z a - z d) * (z b - z c)) / ((z a - z c) * (z b - z d)))
      let sn := cSqrtRat (((z a - z b) * (z c - z d)) / ((z a - z c) * (z b - z d)))
      (flipMat3 r₀ r₁ r₂ c₀ c₁ c₂ cs sn)ᵀ * flipMat3 r₀ r₁ r₂ c₀ c₁ c₂ cs sn = 1 ∧
      flipMat3 r₀ r₁ r₂ c₀ c₁ c₂ cs sn * (flipMat3 r₀ r₁ r₂ c₀ c₁ c₂ cs sn)ᵀ = 1 :=
    fun hne hac hbd ↦ flipMat3_orthog hne (by
      simpa [kCos, kSin] using kCos_sq_add_kSin_sq QuadType.A (hz.ne hac) (hz.ne hbd))
  rw [hf1, hf2, hf3, hf4, hf5]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact horth (by decide) (by decide) (by decide)

private theorem flipMat3_eq_swap {r₀ r₁ r₂ c₀ c₁ c₂ r₀' r₁' r₂' c₀' c₁' c₂' : Fin 3} (c s : ℂ)
    (hr0 : r₀ = r₀') (hr1 : r₁ = r₂') (hr2 : r₂ = r₁')
    (hc0 : c₀ = c₀') (hc1 : c₁ = c₂') (hc2 : c₂ = c₁')
    (hr01 : r₀' ≠ r₁') (hr02 : r₀' ≠ r₂') (hr12 : r₁' ≠ r₂')
    (hc01 : c₀' ≠ c₁') (hc02 : c₀' ≠ c₂') (hc12 : c₁' ≠ c₂') :
    flipMat3 r₀ r₁ r₂ c₀ c₁ c₂ c (-s) = flipMat3 r₀' r₁' r₂' c₀' c₁' c₂' c s := by
  subst hr0 hr1 hr2 hc0 hc1 hc2; ext i j; simp only [flipMat3_apply]
  rcases fin3_mem_of_ne hr01 hr02 hr12 i with rfl | rfl | rfl <;>
    rcases fin3_mem_of_ne hc01 hc02 hc12 j with rfl | rfl | rfl <;>
    simp [hr01, hr02, hr12, hr01.symm, hr02.symm, hr12.symm,
      hc01, hc02, hc12, hc01.symm, hc02.symm, hc12.symm]

private theorem stepMatrixFromVerts_eq_D {step i v₁ k v₃ : Fin 5} {isFw : Bool}
    {z : Fin 5 → ℝ} (h13 : z v₃ < z v₁) (hk3 : z v₃ < z k) (hk1 : z k < z v₁) :
    stepMatrixFromVerts step i v₁ k v₃ isFw z =
      let Ts := pentagonTriang step; let Td := pentagonTriang (step + 1)
      let cS := triIdx Ts (sortTri (3 * step) (3 * step + 3) (3 * step + 4))
      let cD := triIdx Td (sortTri (3 * step) (3 * step + 3) (3 * step + 4))
      let c := cSqrtRat (((z i - z v₁) * (z v₃ - z k)) / ((z i - z k) * (z v₃ - z v₁)))
      let s := cSqrtRat (((z i - z v₃) * (z k - z v₁)) / ((z i - z k) * (z v₃ - z v₁)))
      if isFw then flipMat3 cD (triIdx Td (sortTri i v₃ v₁)) (triIdx Td (sortTri v₃ k v₁))
        cS (triIdx Ts (sortTri i v₃ k)) (triIdx Ts (sortTri i k v₁)) c s
      else flipMat3 cD (triIdx Td (sortTri i v₃ k)) (triIdx Td (sortTri i k v₁))
        cS (triIdx Ts (sortTri i v₃ v₁)) (triIdx Ts (sortTri v₃ k v₁)) c (-s) := by
  rw [stepMatrixFromVerts]
  simp only [not_lt.mpr (le_of_lt h13), not_lt.mpr (le_of_lt hk3), not_lt.mpr (le_of_lt hk1),
    ↓reduceIte, quadTypeOf, Bool.false_eq_true, kCos_def, kSin_def, sBit_D, rBit_D,
    Int.cast_one, one_mul]

private theorem pentagonSteps_eq_appAMatrices {z : Fin 5 → ℝ}
    (hz : z 4 < z 3 ∧ z 3 < z 2 ∧ z 2 < z 1 ∧ z 1 < z 0) :
    (pentagonStepMatrix 0 z)ᵀ = appAMatrix1 z ∧ (pentagonStepMatrix 4 z)ᵀ = appAMatrix2 z ∧
    pentagonStepMatrix 1 z = appAMatrix3 z ∧ pentagonStepMatrix 2 z = appAMatrix4 z ∧
    pentagonStepMatrix 3 z = appAMatrix5 z := by
  obtain ⟨h43, h32, h21, h10⟩ := hz
  have h20 := lt_trans h21 h10; have h30 := lt_trans h32 h20; have h31 := lt_trans h32 h21
  have h40 := lt_trans h43 h30; have h41 := lt_trans h43 h31; have h42 := lt_trans h43 h32
  obtain ⟨hf1, hf2, hf3, hf4, hf5⟩ := appAMatrices_flipMat3 z
  have hc1 : ∀ a b c d : ℝ, cSqrtRat (((d - a) * (c - b)) / ((d - b) * (c - a))) =
      cSqrtRat (((a - d) * (b - c)) / ((a - c) * (b - d))) := fun _ _ _ _ ↦ by congr 1; ring
  have hc2 : ∀ a b c d : ℝ, cSqrtRat (((d - c) * (b - a)) / ((d - b) * (c - a))) =
      cSqrtRat (((a - b) * (c - d)) / ((a - c) * (b - d))) := fun _ _ _ _ ↦ by congr 1; ring
  have ht : ∀ {r₀ r₁ r₂ c₀ c₁ c₂ : Fin 3} (c s : ℂ),
      r₀ ≠ r₁ ∧ r₀ ≠ r₂ ∧ r₁ ≠ r₂ ∧ c₀ ≠ c₁ ∧ c₀ ≠ c₂ ∧ c₁ ≠ c₂ →
      (flipMat3 r₀ r₁ r₂ c₀ c₁ c₂ c s)ᵀ = flipMat3 c₀ c₁ c₂ r₀ r₁ r₂ c (-s) :=
    fun c s ⟨h1, h2, h3, h4, h5, h6⟩ ↦ flipMat3_transpose _ _ _ _ _ _ c s h1 h2 h3 h4 h5 h6
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [pentagonStepMatrix]; simp only [Fin.reduceMul, Fin.reduceAdd, not_le.mpr h10,
      not_le.mpr h21, not_le.mpr h32, false_and, ↓reduceIte, stepMatrixFromVerts_eq_D h20 h21 h10,
      Bool.false_eq_true]
    rw [ht _ _ (by decide), neg_neg, hc1, hc2, hf1]; apply flipMat3_congr <;> decide
  · rw [pentagonStepMatrix]; simp only [Fin.reduceMul, Fin.reduceAdd, not_le.mpr h32,
      not_le.mpr h43, le_of_lt h40, false_and, ↓reduceIte, stepMatrixFromVerts_eq_D h30 h32 h20,
      hc1, hc2]
    rw [ht _ _ (by decide), hf2]; apply flipMat3_eq_swap <;> decide
  · rw [pentagonStepMatrix]; simp only [Fin.reduceMul, Fin.reduceAdd, not_le.mpr h43, le_of_lt h40,
      le_of_lt h41, false_and, and_self, ↓reduceIte, stepMatrixFromVerts_eq_D h30 h31 h10,
      Bool.false_eq_true, hc1, hc2, hf3]; apply flipMat3_eq_swap <;> decide
  · rw [pentagonStepMatrix]; simp only [Fin.reduceMul, Fin.reduceAdd, not_le.mpr h21,
      not_le.mpr h32, not_le.mpr h43, false_and, ↓reduceIte, stepMatrixFromVerts_eq_D h31 h32 h21,
      Bool.false_eq_true, hc1, hc2, hf4]; apply flipMat3_eq_swap <;> decide
  · rw [pentagonStepMatrix]; simp only [Fin.reduceMul, Fin.reduceAdd, le_of_lt h40, le_of_lt h41,
      le_of_lt h42, and_self, ↓reduceIte, stepMatrixFromVerts_eq_D h20 h21 h10, hc1, hc2, hf5]
    apply flipMat3_congr <;> decide

/-- Appendix A pentagon identity: when `ζ₁ > ζ₂ > ζ₃ > ζ₄ > ζ₅` (i.e. `z 4 < z 3 < z 2 < z 1
< z 0`), `appAMatrix2 z * appAMatrix1 z = appAMatrix5 z * appAMatrix4 z * appAMatrix3 z`. -/
theorem appA_pentagon_eq {z : Fin 5 → ℝ}
    (hz : z 4 < z 3 ∧ z 3 < z 2 ∧ z 2 < z 1 ∧ z 1 < z 0) :
    appAMatrix2 z * appAMatrix1 z = appAMatrix5 z * appAMatrix4 z * appAMatrix3 z := by
  have hinj : Function.Injective z := (Fin.strictAnti_iff_succ_lt.mpr fun i ↦ by
    rcases hz with ⟨h43, h32, h21, h10⟩; fin_cases i <;> assumption).injective
  have ho4 := (pentagonStepMatrix_orthog 4 hinj).1
  have ho0 := (pentagonStepMatrix_orthog 0 hinj).2
  obtain ⟨hs0, hs4, hs1, hs2, hs3⟩ := pentagonSteps_eq_appAMatrices hz
  rw [← hs4, ← hs0, ← hs3, ← hs2, ← hs1]
  calc (pentagonStepMatrix 4 z)ᵀ * (pentagonStepMatrix 0 z)ᵀ
      = (pentagonStepMatrix 4 z)ᵀ * pentagonProduct z * (pentagonStepMatrix 0 z)ᵀ := by
        rw [pentagon_product_eq_one hinj, Matrix.mul_one]
    _ = ((pentagonStepMatrix 4 z)ᵀ * pentagonStepMatrix 4 z) *
        (pentagonStepMatrix 3 z * pentagonStepMatrix 2 z * pentagonStepMatrix 1 z) *
        (pentagonStepMatrix 0 z * (pentagonStepMatrix 0 z)ᵀ) := by
      simp only [pentagonProduct, Matrix.mul_assoc]
    _ = _ := by rw [ho4, ho0, Matrix.one_mul, Matrix.mul_one]

end Papers.arxiv_2606_20473
