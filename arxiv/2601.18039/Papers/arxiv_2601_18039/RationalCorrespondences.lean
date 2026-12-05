module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Koshevoy, Vadim Schechtman, Alexander
   Varchenko, "Quaternities, correspondences, and tetrahedron equations (Summa tetralogiae)",
   arXiv:2601.18039, https://arxiv.org/abs/2601.18039. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Variety.BorelOrbit
public import Papers.arxiv_2601_18039.Combinatorics
public import Papers.arxiv_2601_18039.MatrixEmbed
public import Papers.arxiv_2601_18039.Quaternity

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# $R$-Correspondences and Elementary 18-Coordinate Steps ($c$-Upper Triangular Case)

This module formalizes Sections 6.1--6.4 and 6.8--6.13 of the paper under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), excluding §6.5 (`Combinatorics.lean`) and the full
18-coordinate birational sonnet equation (`SonnetEquation18.lean`):

1. Explicit double and triple $3 \times 3$ matrix products of $A(a, b, c) = \begin{pmatrix} a & b \\
   c & 0 \end{pmatrix}$ (`matABC`) and their $c$-upper triangularity (§6.1–§6.2).
2. The $R$-correspondence $R \subset \mathbb{A}^9 \times \mathbb{A}^9$ (`R6`), its generic nonzero
   open cell `R6Open`, the $12$-dimensional rational parametrization `r6Param`, goodness in `Corr`
   (`isGoodAffineCorr_R6`, `isGoodAffineCorr_R6Open`), and Zariski irreducibility over infinite
   fields (`isIrreducible_affineZariski_R6Open`) (§6.3–§6.4).
3. The 18-coordinate correspondences `bR18`, `bR18Open`, `bL18`, `bL5L2`, and the explicit cell
   formulas `bR1_formula`, `bR3_formula`, `bR3_comp_bR1_eq`, `bL5L2_eq`, `bL5L2R3R1_eq`
   (§6.6–§6.13).

## Main declarations

* `Papers.arxiv_2601_18039.matABC`, `matABC_0_mul_1`, `matABC_1_mul_0`, `triple121`, `triple212`.
* `Papers.arxiv_2601_18039.R6`, `R6Open`, `r6Param`, `r6ParamDom`, `r6Open_eq_image_r6Param`,
  `isGoodAffineCorr_R6`, `isGoodAffineCorr_R6Open`, `isIrreducible_affineZariski_R6Open`.
* `Papers.arxiv_2601_18039.bR18`, `bR18Open`, `bL18`, `bL5L2`, `bR1_formula`, `bR3_formula`,
  `bR3_comp_bR1_eq`, `bL5L2_eq`, `bL5L2R3R1_eq`.

## Source correspondence

* Section 6.1–6.2 (`bz-wronskians6.tex:950-1010`): `matABC`, `matABC_0_mul_1`, `matABC_1_mul_0`,
  `triple121`, `triple212`.
* Section 6.3–6.4 (`bz-wronskians6.tex:1012-1061`): `R6`, `R6Open`, `r6Param`, `r6ParamDom`,
  `r6Open_eq_image_r6Param`, `isGoodAffineCorr_R6`, `isGoodAffineCorr_R6Open`,
  `isIrreducible_affineZariski_R6Open`.
* Section 6.6–6.13 (`bz-wronskians6.tex:1087-1447`): `bR18`, `bR18Open`, `bL18`, `bL5L2`,
  `bR1_formula`, `bR3_formula`, `bR3_comp_bR1_eq`, `bL5L2_eq`, `bL5L2R3R1_eq`.

## Formalization Notes

* None in §6.1–6.4 or §6.7–6.13 (the $|A(4,2)| = 14$ remark at `L1088` is recorded in
  `Combinatorics.lean`). Note that `R6Open (ZMod 2) = ∅` (since `1 * 1 + 1 * 1 * 1 = 0`), so
  `isGoodAffineCorr_R6Open` requires `[Infinite K]`.
-/

@[expose] public section

namespace Papers.arxiv_2601_18039

open AlgebraicGeometry Matrix

/-! ### 1. Double and Triple Matrix Products (§6.1–§6.2) -/

section MatrixProducts

variable {R : Type*}

/-- The $2 \times 2$ $c$-upper triangular matrix $A(a, b, c) = \begin{pmatrix} a & b \\ c & 0
\end{pmatrix}$ (§6.2, L965–968). -/
def matABC [Zero R] (a b c : R) : Matrix (Fin 2) (Fin 2) R :=
  !![a, b; c, 0]

/-- Definitional formula for `matABC`. -/
theorem matABC_def [Zero R] (a b c : R) :
    matABC a b c = !![a, b; c, 0] :=
  rfl

@[simp] theorem matABC_00 [Zero R] (a b c : R) : matABC a b c 0 0 = a := rfl
@[simp] theorem matABC_01 [Zero R] (a b c : R) : matABC a b c 0 1 = b := rfl
@[simp] theorem matABC_10 [Zero R] (a b c : R) : matABC a b c 1 0 = c := rfl
@[simp] theorem matABC_11 [Zero R] (a b c : R) : matABC a b c 1 1 = 0 := rfl

private lemma phiEmbed3_0_matABC [Zero R] [One R] (a b c : R) :
    phiEmbed 3 0 (matABC a b c) = !![a, b, 0; c, 0, 0; 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [phiEmbed_def]

private lemma phiEmbed3_1_matABC [Zero R] [One R] (a b c : R) :
    phiEmbed 3 1 (matABC a b c) = !![1, 0, 0; 0, a, b; 0, c, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [phiEmbed_def]

/-- Explicit $3 \times 3$ product $A(a_1, b_1, c_1)_1 A(a_2, b_2, c_2)_2$ (`L972–976`). -/
theorem matABC_0_mul_1 [CommRing R] (a₁ b₁ c₁ a₂ b₂ c₂ : R) :
    phiEmbed 3 0 (matABC a₁ b₁ c₁) * phiEmbed 3 1 (matABC a₂ b₂ c₂) =
      !![a₁, b₁ * a₂, b₁ * b₂; c₁, 0, 0; 0, c₂, 0] := by
  rw [phiEmbed3_0_matABC, phiEmbed3_1_matABC]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Swapping rows $1$ and $2$ in `matABC_0_mul_1` yields a $c$-upper triangular matrix (`L978`). -/
theorem isCUpperTriangular_matABC_0_mul_1_swapRow [CommRing R] (a₁ b₁ c₁ a₂ b₂ c₂ : R) :
    IsCUpperTriangular
      ((phiEmbed 3 0 (matABC a₁ b₁ c₁) * phiEmbed 3 1 (matABC a₂ b₂ c₂)).submatrix
        (Equiv.swap (1 : Fin 3) 2) id) := by
  rw [matABC_0_mul_1]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- Swapping columns $0$ and $1$ in `matABC_0_mul_1` yields a $c$-upper triangular matrix
(`L978`). -/
theorem isCUpperTriangular_matABC_0_mul_1_swapCol [CommRing R] (a₁ b₁ c₁ a₂ b₂ c₂ : R) :
    IsCUpperTriangular
      ((phiEmbed 3 0 (matABC a₁ b₁ c₁) * phiEmbed 3 1 (matABC a₂ b₂ c₂)).submatrix
        id (Equiv.swap (0 : Fin 3) 1)) := by
  rw [matABC_0_mul_1]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_def] at hij ⊢

/-- Explicit $3 \times 3$ product $A(a_1, b_1, c_1)_2 A(a_2, b_2, c_2)_1$ (`L991–995`). -/
theorem matABC_1_mul_0 [CommRing R] (a₁ b₁ c₁ a₂ b₂ c₂ : R) :
    phiEmbed 3 1 (matABC a₁ b₁ c₁) * phiEmbed 3 0 (matABC a₂ b₂ c₂) =
      !![a₂, b₂, 0; a₁ * c₂, 0, b₁; c₁ * c₂, 0, 0] := by
  rw [phiEmbed3_1_matABC, phiEmbed3_0_matABC]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Swapping columns $1$ and $2$ in `matABC_1_mul_0` yields a $c$-upper triangular matrix
(`L997–998`). -/
theorem isCUpperTriangular_matABC_1_mul_0_swapCol [CommRing R] (a₁ b₁ c₁ a₂ b₂ c₂ : R) :
    IsCUpperTriangular
      ((phiEmbed 3 1 (matABC a₁ b₁ c₁) * phiEmbed 3 0 (matABC a₂ b₂ c₂)).submatrix
        id (Equiv.swap (1 : Fin 3) 2)) := by
  rw [matABC_1_mul_0]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- Swapping rows $0$ and $1$ in `matABC_1_mul_0` yields a $c$-upper triangular matrix
(`L997–998`). -/
theorem isCUpperTriangular_matABC_1_mul_0_swapRow [CommRing R] (a₁ b₁ c₁ a₂ b₂ c₂ : R) :
    IsCUpperTriangular
      ((phiEmbed 3 1 (matABC a₁ b₁ c₁) * phiEmbed 3 0 (matABC a₂ b₂ c₂)).submatrix
        (Equiv.swap (0 : Fin 3) 1) id) := by
  rw [matABC_1_mul_0]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_def] at hij ⊢

/-- Explicit $3 \times 3$ triple product $A(a_1, b_1, c_1)_1 A(a_2, b_2, c_2)_2
A(a_3, b_3, c_3)_1$ (`L982–987`). -/
theorem triple121 [CommRing R] (a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : R) :
    phiEmbed 3 0 (matABC a₁ b₁ c₁) * phiEmbed 3 1 (matABC a₂ b₂ c₂) *
        phiEmbed 3 0 (matABC a₃ b₃ c₃) =
      !![a₁ * a₃ + b₁ * a₂ * c₃, a₁ * b₃, b₁ * b₂;
         c₁ * a₃, c₁ * b₃, 0;
         c₂ * c₃, 0, 0] := by
  rw [matABC_0_mul_1, phiEmbed3_0_matABC]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, mul_assoc]

/-- The triple product `triple121` is $c$-upper triangular (`L982–987`). -/
theorem isCUpperTriangular_triple121 [CommRing R] (a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : R) :
    IsCUpperTriangular (phiEmbed 3 0 (matABC a₁ b₁ c₁) *
      phiEmbed 3 1 (matABC a₂ b₂ c₂) * phiEmbed 3 0 (matABC a₃ b₃ c₃)) := by
  rw [triple121]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- Explicit $3 \times 3$ triple product $A(a_1, b_1, c_1)_2 A(a_2, b_2, c_2)_1
A(a_3, b_3, c_3)_2$ (`L1004–1009`). -/
theorem triple212 [CommRing R] (a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : R) :
    phiEmbed 3 1 (matABC a₁ b₁ c₁) * phiEmbed 3 0 (matABC a₂ b₂ c₂) *
        phiEmbed 3 1 (matABC a₃ b₃ c₃) =
      !![a₂, b₂ * a₃, b₂ * b₃;
         a₁ * c₂, b₁ * c₃, 0;
         c₁ * c₂, 0, 0] := by
  rw [matABC_1_mul_0, phiEmbed3_1_matABC]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- The triple product `triple212` is $c$-upper triangular (`L1004–1009`). -/
theorem isCUpperTriangular_triple212 [CommRing R] (a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : R) :
    IsCUpperTriangular (phiEmbed 3 1 (matABC a₁ b₁ c₁) *
      phiEmbed 3 0 (matABC a₂ b₂ c₂) * phiEmbed 3 1 (matABC a₃ b₃ c₃)) := by
  rw [triple212]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

end MatrixProducts

/-! ### 2. $R$-Correspondence in $\mathbb{A}^9 \times \mathbb{A}^9$ (§6.3–§6.4) -/

section R6Section

/-- Construct a length-9 vector from explicit scalar coordinates. -/
def of9 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 : α) : Fin 9 → α :=
  fun i ↦ match i.val with
    | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4
    | 5 => x5 | 6 => x6 | 7 => x7 | _ => x8

@[simp] theorem of9_0 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 : α) :
    of9 x0 x1 x2 x3 x4 x5 x6 x7 x8 0 = x0 := rfl
@[simp] theorem of9_1 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 : α) :
    of9 x0 x1 x2 x3 x4 x5 x6 x7 x8 1 = x1 := rfl
@[simp] theorem of9_2 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 : α) :
    of9 x0 x1 x2 x3 x4 x5 x6 x7 x8 2 = x2 := rfl
@[simp] theorem of9_3 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 : α) :
    of9 x0 x1 x2 x3 x4 x5 x6 x7 x8 3 = x3 := rfl
@[simp] theorem of9_4 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 : α) :
    of9 x0 x1 x2 x3 x4 x5 x6 x7 x8 4 = x4 := rfl
@[simp] theorem of9_5 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 : α) :
    of9 x0 x1 x2 x3 x4 x5 x6 x7 x8 5 = x5 := rfl
@[simp] theorem of9_6 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 : α) :
    of9 x0 x1 x2 x3 x4 x5 x6 x7 x8 6 = x6 := rfl
@[simp] theorem of9_7 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 : α) :
    of9 x0 x1 x2 x3 x4 x5 x6 x7 x8 7 = x7 := rfl
@[simp] theorem of9_8 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 : α) :
    of9 x0 x1 x2 x3 x4 x5 x6 x7 x8 8 = x8 := rfl

/-- Construct a length-18 vector from explicit scalar coordinates. -/
def of18 {α : Type*}
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 : α) : Fin 18 → α :=
  fun i ↦ match i.val with
    | 0 => x0   | 1 => x1   | 2 => x2   | 3 => x3   | 4 => x4   | 5 => x5
    | 6 => x6   | 7 => x7   | 8 => x8   | 9 => x9   | 10 => x10 | 11 => x11
    | 12 => x12 | 13 => x13 | 14 => x14 | 15 => x15 | 16 => x16 | _ => x17

@[simp] theorem of18_0 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16
    x17 : α) : of18 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 0 = x0 := rfl
@[simp] theorem of18_1 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16
    x17 : α) : of18 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 1 = x1 := rfl
@[simp] theorem of18_2 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16
    x17 : α) : of18 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 2 = x2 := rfl
@[simp] theorem of18_3 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16
    x17 : α) : of18 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 3 = x3 := rfl
@[simp] theorem of18_4 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16
    x17 : α) : of18 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 4 = x4 := rfl
@[simp] theorem of18_5 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16
    x17 : α) : of18 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 5 = x5 := rfl
@[simp] theorem of18_6 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16
    x17 : α) : of18 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 6 = x6 := rfl
@[simp] theorem of18_7 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16
    x17 : α) : of18 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 7 = x7 := rfl
@[simp] theorem of18_8 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16
    x17 : α) : of18 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 8 = x8 := rfl
@[simp] theorem of18_9 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16
    x17 : α) : of18 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 9 = x9 := rfl
@[simp] theorem of18_10 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16
    x17 : α) : of18 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 10 = x10 := rfl
@[simp] theorem of18_11 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16
    x17 : α) : of18 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 11 = x11 := rfl
@[simp] theorem of18_12 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16
    x17 : α) : of18 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 12 = x12 := rfl
@[simp] theorem of18_13 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16
    x17 : α) : of18 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 13 = x13 := rfl
@[simp] theorem of18_14 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16
    x17 : α) : of18 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 14 = x14 := rfl
@[simp] theorem of18_15 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16
    x17 : α) : of18 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 15 = x15 := rfl
@[simp] theorem of18_16 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16
    x17 : α) : of18 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 16 = x16 := rfl
@[simp] theorem of18_17 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16
    x17 : α) : of18 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 17 = x17 := rfl

/-- Canonical identification of `((Fin m → K) × (Fin n → K))` with `Fin (m + n) → K`. -/
def pairFinEquiv (m n : ℕ) (K : Type*) : ((Fin m → K) × (Fin n → K)) ≃ (Fin (m + n) → K) where
  toFun p i := if h : i.val < m then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - m, by omega⟩
  invFun x := (fun i ↦ x ⟨i.val, by omega⟩, fun i ↦ x ⟨m + i.val, by omega⟩)
  left_inv p := by
    ext i <;> simp
  right_inv x := by
    ext i
    dsimp only
    split_ifs with h
    · rfl
    · exact congrArg x (Fin.ext (by dsimp; omega))

/-- Coordinate evaluation formula for `pairFinEquiv`. -/
theorem pairFinEquiv_apply {m n : ℕ} {K : Type*} (p : (Fin m → K) × (Fin n → K))
    (i : Fin (m + n)) :
    pairFinEquiv m n K p i =
      if h : i.val < m then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - m, by omega⟩ :=
  rfl

@[simp]
theorem pairFinEquiv_apply_lt {m n : ℕ} {K : Type*} (p : (Fin m → K) × (Fin n → K))
    {i : Fin (m + n)} (hi : i.val < m) :
    pairFinEquiv m n K p i = p.1 ⟨i.val, hi⟩ := by
  simp [pairFinEquiv, hi]

@[simp]
theorem pairFinEquiv_apply_ge {m n : ℕ} {K : Type*} (p : (Fin m → K) × (Fin n → K))
    {i : Fin (m + n)} (hi : m ≤ i.val) :
    pairFinEquiv m n K p i = p.2 ⟨i.val - m, by omega⟩ := by
  simp [pairFinEquiv, show ¬ i.val < m by omega]

@[simp]
theorem pairFinEquiv_symm_fst {m n : ℕ} {K : Type*} (x : Fin (m + n) → K) (i : Fin m) :
    ((pairFinEquiv m n K).symm x).1 i = x ⟨i.val, by omega⟩ :=
  rfl

@[simp]
theorem pairFinEquiv_symm_snd {m n : ℕ} {K : Type*} (x : Fin (m + n) → K) (i : Fin n) :
    ((pairFinEquiv m n K).symm x).2 i = x ⟨m + i.val, by omega⟩ :=
  rfl

/-- The $R$-correspondence $R \subset \mathbb{A}^9 \times \mathbb{A}^9$ defined by
$A_1 A_2 A_1 = A'_2 A'_1 A'_2$ (`L1019–1020`). -/
def R6 (K : Type*) [Field K] : Set ((Fin 9 → K) × (Fin 9 → K)) :=
  {p | phiEmbed 3 0 (matABC (p.1 0) (p.1 1) (p.1 2)) *
        phiEmbed 3 1 (matABC (p.1 3) (p.1 4) (p.1 5)) *
        phiEmbed 3 0 (matABC (p.1 6) (p.1 7) (p.1 8)) =
      phiEmbed 3 1 (matABC (p.2 0) (p.2 1) (p.2 2)) *
        phiEmbed 3 0 (matABC (p.2 3) (p.2 4) (p.2 5)) *
        phiEmbed 3 1 (matABC (p.2 6) (p.2 7) (p.2 8))}

/-- Explicit six-equation characterization `RC1–RC6` of `R6` (`L1023–1040`). -/
theorem mem_R6_iff {K : Type*} [Field K] {x y : Fin 9 → K} :
    (x, y) ∈ R6 K ↔
      x 0 * x 6 + x 3 * x 1 * x 8 = y 3 ∧
      x 0 * x 7 = y 4 * y 6 ∧
      x 1 * x 4 = y 4 * y 7 ∧
      x 2 * x 6 = y 0 * y 5 ∧
      x 5 * x 8 = y 2 * y 5 ∧
      x 2 * x 7 = y 1 * y 8 := by
  simp only [R6, Set.mem_ofPred_eq, triple121, triple212]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h00 := congrFun (congrFun h 0) 0; simp at h00; linear_combination h00
    · have h01 := congrFun (congrFun h 0) 1; simpa using h01
    · have h02 := congrFun (congrFun h 0) 2; simpa using h02
    · have h10 := congrFun (congrFun h 1) 0; simpa using h10
    · have h20 := congrFun (congrFun h 2) 0; simpa using h20
    · have h11 := congrFun (congrFun h 1) 1; simpa using h11
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val]
    · linear_combination h1
    · exact h2
    · exact h3
    · exact h4
    · exact h6
    · exact h5

/-- Generic nonzero open cell of `R6 K` (`L1042–1061`). -/
def R6Open (K : Type*) [Field K] : Set ((Fin 9 → K) × (Fin 9 → K)) :=
  {p ∈ R6 K | (∀ i, p.1 i ≠ 0) ∧ (∀ i, p.2 i ≠ 0)}

@[simp]
theorem mem_R6Open_iff {K : Type*} [Field K] {p : (Fin 9 → K) × (Fin 9 → K)} :
    p ∈ R6Open K ↔ p ∈ R6 K ∧ (∀ i, p.1 i ≠ 0) ∧ (∀ i, p.2 i ≠ 0) :=
  Iff.rfl

/-- Rational parametrization of `R6` from `12` coordinates
`(a₁, b₁, c₁, a₂, b₂, c₂, a₃, b₃, c₃, a'₁, a'₃, b'₁)` (`L1055–1060`). -/
def r6Param {K : Type*} [Field K] (u : Fin 12 → K) : (Fin 9 → K) × (Fin 9 → K) :=
  (fun i ↦ u ⟨i.val, by omega⟩,
    of9 (u 9) (u 11) (u 9 * u 5 * u 8 / (u 6 * u 2))
      (u 0 * u 6 + u 3 * u 1 * u 8) (u 0 * u 7 / u 10) (u 6 * u 2 / u 9)
      (u 10) (u 10 * u 1 * u 4 / (u 0 * u 7)) (u 7 * u 2 / u 11))

@[simp]
theorem r6Param_fst {K : Type*} [Field K] (u : Fin 12 → K) (i : Fin 9) :
    (r6Param u).1 i = u ⟨i.val, by omega⟩ :=
  rfl

/-- Definitional formula for `r6Param`. -/
theorem r6Param_def {K : Type*} [Field K] (u : Fin 12 → K) :
    r6Param u =
      (fun i ↦ u ⟨i.val, by omega⟩,
        of9 (u 9) (u 11) (u 9 * u 5 * u 8 / (u 6 * u 2))
          (u 0 * u 6 + u 3 * u 1 * u 8) (u 0 * u 7 / u 10) (u 6 * u 2 / u 9)
          (u 10) (u 10 * u 1 * u 4 / (u 0 * u 7)) (u 7 * u 2 / u 11)) :=
  rfl

/-- Domain of regularity for `r6Param`: all `12` parameters nonzero and
`a₁ a₃ + a₂ b₁ c₃ ≠ 0`. -/
def r6ParamDom (K : Type*) [Field K] : Set (Fin 12 → K) :=
  {u | (∀ i, u i ≠ 0) ∧ u 0 * u 6 + u 3 * u 1 * u 8 ≠ 0}

@[simp]
theorem mem_r6ParamDom_iff {K : Type*} [Field K] {u : Fin 12 → K} :
    u ∈ r6ParamDom K ↔ (∀ i, u i ≠ 0) ∧ u 0 * u 6 + u 3 * u 1 * u 8 ≠ 0 :=
  Iff.rfl

/-- On nonvanishing of the denominators `(a₃, c₁, a'₁, a₁, b₃, a'₃, b'₁)`, `r6Param u`
satisfies `R6 K` (`L1055–1060`). -/
theorem r6Param_mem_R6 {K : Type*} [Field K] {u : Fin 12 → K}
    (ha3 : u 6 ≠ 0) (hc1 : u 2 ≠ 0) (hap1 : u 9 ≠ 0)
    (ha1 : u 0 ≠ 0) (hb3 : u 7 ≠ 0) (hap3 : u 10 ≠ 0) (hbp1 : u 11 ≠ 0) :
    r6Param u ∈ R6 K := by
  rw [mem_R6_iff]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · change u 0 * u 7 = (u 0 * u 7 / u 10) * u 10; field_simp
  · change u 1 * u 4 = (u 0 * u 7 / u 10) * (u 10 * u 1 * u 4 / (u 0 * u 7)); field_simp
  · change u 2 * u 6 = u 9 * (u 6 * u 2 / u 9); field_simp
  · change u 5 * u 8 = (u 9 * u 5 * u 8 / (u 6 * u 2)) * (u 6 * u 2 / u 9); field_simp
  · change u 2 * u 7 = u 11 * (u 7 * u 2 / u 11); field_simp

/-- The $12$-dimensional rational parametrization identifies `R6Open K` with
`r6Param '' r6ParamDom K` (`L1042–1061`). -/
theorem r6Open_eq_image_r6Param (K : Type*) [Field K] :
    R6Open K = r6Param '' r6ParamDom K := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨hR6, hx, hy⟩
    rw [mem_R6_iff] at hR6
    rcases hR6 with ⟨h1, h2, h3, h4, h5, h6⟩
    let u : Fin 12 → K := fun i ↦
      if h : i.val < 9 then x ⟨i.val, h⟩
      else if i.val = 9 then y 0
      else if i.val = 10 then y 6
      else y 1
    have hu : u ∈ r6ParamDom K := by
      refine ⟨fun i ↦ ?_, ?_⟩
      · fin_cases i
        · exact hx 0
        · exact hx 1
        · exact hx 2
        · exact hx 3
        · exact hx 4
        · exact hx 5
        · exact hx 6
        · exact hx 7
        · exact hx 8
        · exact hy 0
        · exact hy 6
        · exact hy 1
      · change x 0 * x 6 + x 3 * x 1 * x 8 ≠ 0
        rw [h1]
        exact hy 3
    refine ⟨u, hu, ?_⟩
    ext i
    · fin_cases i <;> rfl
    · have ha1 : x 0 ≠ 0 := hx 0; have hc1 : x 2 ≠ 0 := hx 2
      have ha3 : x 6 ≠ 0 := hx 6; have hb3 : x 7 ≠ 0 := hx 7
      have hy0 : y 0 ≠ 0 := hy 0; have hy1 : y 1 ≠ 0 := hy 1
      have hy6 : y 6 ≠ 0 := hy 6
      fin_cases i
      · rfl
      · rfl
      · change y 0 * x 5 * x 8 / (x 6 * x 2) = y 2
        rw [div_eq_iff (mul_ne_zero ha3 hc1)]
        calc y 0 * x 5 * x 8 = y 0 * (x 5 * x 8) := by ring
          _ = y 0 * (y 2 * y 5) := by rw [h5]
          _ = y 2 * (y 0 * y 5) := by ring
          _ = y 2 * (x 2 * x 6) := by rw [h4]
          _ = y 2 * (x 6 * x 2) := by ring
      · exact h1
      · change x 0 * x 7 / y 6 = y 4
        rw [div_eq_iff hy6, h2]
      · change x 6 * x 2 / y 0 = y 5
        rw [div_eq_iff hy0, mul_comm (x 6), h4]
        ring
      · rfl
      · change y 6 * x 1 * x 4 / (x 0 * x 7) = y 7
        rw [div_eq_iff (mul_ne_zero ha1 hb3)]
        calc y 6 * x 1 * x 4 = y 6 * (x 1 * x 4) := by ring
          _ = y 6 * (y 4 * y 7) := by rw [h3]
          _ = y 4 * y 6 * y 7 := by ring
          _ = x 0 * x 7 * y 7 := by rw [h2]
          _ = y 7 * (x 0 * x 7) := by ring
      · change x 7 * x 2 / y 1 = y 8
        rw [div_eq_iff hy1, mul_comm (x 7), h6]
        ring
  · rintro ⟨u, ⟨hu, hdet⟩, hxy⟩
    have hx' : x = (r6Param u).1 := (congrArg Prod.fst hxy).symm
    have hy' : y = (r6Param u).2 := (congrArg Prod.snd hxy).symm
    rw [hx', hy']
    refine ⟨r6Param_mem_R6 (hu 6) (hu 2) (hu 9) (hu 0) (hu 7) (hu 10) (hu 11),
      fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i
      · exact hu 0
      · exact hu 1
      · exact hu 2
      · exact hu 3
      · exact hu 4
      · exact hu 5
      · exact hu 6
      · exact hu 7
      · exact hu 8
    · fin_cases i
      · exact hu 9
      · exact hu 11
      · exact div_ne_zero (mul_ne_zero (mul_ne_zero (hu 9) (hu 5)) (hu 8))
          (mul_ne_zero (hu 6) (hu 2))
      · exact hdet
      · exact div_ne_zero (mul_ne_zero (hu 0) (hu 7)) (hu 10)
      · exact div_ne_zero (mul_ne_zero (hu 6) (hu 2)) (hu 9)
      · exact hu 10
      · exact div_ne_zero (mul_ne_zero (mul_ne_zero (hu 10) (hu 1)) (hu 4))
          (mul_ne_zero (hu 0) (hu 7))
      · exact div_ne_zero (mul_ne_zero (hu 7) (hu 2)) (hu 11)

/-- Principal open locus where a multivariate polynomial does not vanish is Zariski open. -/
theorem isOpen_affineZariski_aeval_ne_zero {K σ : Type*} [Field K]
    (F : MvPolynomial σ K) :
    @IsOpen (σ → K) (affineZariskiTopology K σ) {u | MvPolynomial.aeval u F ≠ 0} := by
  refine AlgebraicGeometry.isOpen_affineZariski_iff.2 ⟨Ideal.span {F}, ?_⟩
  ext u
  simp [MvPolynomial.zeroLocus_span]

/-- Reusable topological irreducibility lemma: if `S` is Zariski irreducible, `U` is Zariski open,
and `(S ∩ U).Nonempty`, then `S ⊆ MvPolynomial.zariskiClosure K (S ∩ U)`. -/
theorem isIrreducible_affineZariski_subset_zariskiClosure_inter_of_isOpen {K σ : Type*} [Field K]
    {S U : Set (σ → K)}
    (hS : @IsIrreducible (σ → K) (affineZariskiTopology K σ) S)
    (hU : @IsOpen (σ → K) (affineZariskiTopology K σ) U) (hne : (S ∩ U).Nonempty) :
    S ⊆ MvPolynomial.zariskiClosure K (S ∩ U) := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  rw [← AlgebraicGeometry.closure_affineZariski_eq_zariskiClosure]
  intro x hx
  rw [mem_closure_iff]
  intro O hO hxO
  obtain ⟨z, hzS, hzO, hzU⟩ := hS.isPreirreducible O U hO hU ⟨x, hx, hxO⟩ hne
  exact ⟨z, hzO, hzS, hzU⟩

/-- Both coordinate projections of `R6 K` contain the Zariski-open torus `{x | ∀ i, x i ≠ 0}`, so
`R6 K` is a good affine correspondence over every field `K`. -/
theorem isGoodAffineCorr_R6 (K : Type*) [Field K] : IsGoodAffineCorr K (R6 K) := by
  let T : Set (Fin 9 → K) := {x | ∀ i, x i ≠ 0}
  have hT_open : @IsOpen (Fin 9 → K) (affineZariskiTopology K (Fin 9)) T := by
    convert isOpen_affineZariski_aeval_ne_zero (∏ i : Fin 9, MvPolynomial.X i) using 1
    ext x
    simp [T, Finset.prod_ne_zero_iff]
  have hT_ne : T.Nonempty := ⟨fun _ ↦ 1, fun _ ↦ one_ne_zero⟩
  refine ⟨⟨T, hT_open, hT_ne, fun x hx ↦ ?_⟩, ⟨T, hT_open, hT_ne, fun y hy ↦ ?_⟩⟩
  · let u : Fin 12 → K := fun i ↦ if h : i.val < 9 then x ⟨i.val, h⟩ else 1
    refine ⟨r6Param u, r6Param_mem_R6 (hx 6) (hx 2) (by simp [u]) (hx 0) (hx 7)
      (by simp [u]) (by simp [u]), ?_⟩
    ext i; simp [u, r6Param]
  · let x : Fin 9 → K :=
      of9 (y 4 * y 6 / (y 1 * y 8)) 1 1
        (y 3 - y 0 * y 6 * y 4 * y 5 / (y 1 * y 8)) (y 4 * y 7) (y 2 * y 5)
        (y 0 * y 5) (y 1 * y 8) 1
    refine ⟨(x, y), ?_, rfl⟩
    rw [mem_R6_iff]
    have hy1 : y 1 ≠ 0 := hy 1
    have hy8 : y 8 ≠ 0 := hy 8
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [x, of9_0, of9_1, of9_2, of9_3, of9_4, of9_5, of9_6, of9_7, of9_8] <;>
      field_simp
    ring

/-- Over any infinite field `K`, there exists an element avoiding both `0` and `-1`. -/
theorem exists_ne_zero_ne_neg_one (K : Type*) [Field K] [Infinite K] :
    ∃ t : K, t ≠ 0 ∧ t ≠ -1 := by
  classical
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, -1} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
  exact ⟨t, ht.1, ht.2⟩

private lemma exists_ne_zero_ne_one (K : Type*) [Field K] [Infinite K] :
    ∃ t : K, t ≠ 0 ∧ t ≠ 1 := by
  classical
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
  exact ⟨t, ht.1, ht.2⟩

/-- Over an infinite field `K`, `R6Open K` is a good affine correspondence. -/
theorem isGoodAffineCorr_R6Open (K : Type*) [Field K] [Infinite K] :
    IsGoodAffineCorr K (R6Open K) := by
  let U : Set (Fin 9 → K) := {x | (∀ i, x i ≠ 0) ∧ x 0 * x 6 + x 3 * x 1 * x 8 ≠ 0}
  let V : Set (Fin 9 → K) :=
    {y | (∀ i, y i ≠ 0) ∧ y 3 * y 1 * y 8 - y 0 * y 6 * y 4 * y 5 ≠ 0}
  have hU_open : @IsOpen (Fin 9 → K) (affineZariskiTopology K (Fin 9)) U := by
    convert isOpen_affineZariski_aeval_ne_zero
      ((∏ i : Fin 9, MvPolynomial.X i) * (MvPolynomial.X 0 * MvPolynomial.X 6 +
        MvPolynomial.X 3 * MvPolynomial.X 1 * MvPolynomial.X 8)) using 1
    ext x
    simp [U, Finset.prod_ne_zero_iff]
  have hV_open : @IsOpen (Fin 9 → K) (affineZariskiTopology K (Fin 9)) V := by
    convert isOpen_affineZariski_aeval_ne_zero
      ((∏ i : Fin 9, MvPolynomial.X i) * (MvPolynomial.X 3 * MvPolynomial.X 1 * MvPolynomial.X 8 -
        MvPolynomial.X 0 * MvPolynomial.X 6 * MvPolynomial.X 4 * MvPolynomial.X 5)) using 1
    ext y
    simp [V, Finset.prod_ne_zero_iff]
  obtain ⟨t, ht0, ht1⟩ := exists_ne_zero_ne_neg_one K
  have hU_ne : U.Nonempty := by
    refine ⟨of9 1 1 1 t 1 1 1 1 1, fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [of9, ht0]
    · simp only [of9_0, of9_1, of9_3, of9_6, of9_8]; exact fun h ↦ ht1 (by linear_combination h)
  obtain ⟨s, hs0, hs1⟩ := exists_ne_zero_ne_one K
  have hV_ne : V.Nonempty := by
    refine ⟨of9 1 1 1 s 1 1 1 1 1, fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [of9, hs0]
    · simp only [of9_0, of9_1, of9_3, of9_4, of9_5, of9_6, of9_8]
      exact fun h ↦ hs1 (by linear_combination h)
  refine ⟨⟨U, hU_open, hU_ne, fun x ⟨hx, hdet⟩ ↦ ?_⟩,
    ⟨V, hV_open, hV_ne, fun y ⟨hy, hdet⟩ ↦ ?_⟩⟩
  · let u : Fin 12 → K := fun i ↦ if h : i.val < 9 then x ⟨i.val, h⟩ else 1
    have hu : u ∈ r6ParamDom K := by
      refine ⟨fun i ↦ ?_, by simpa [u] using hdet⟩
      fin_cases i <;> simp [u, hx]
    refine ⟨r6Param u, (r6Open_eq_image_r6Param K).symm ▸ ⟨u, hu, rfl⟩, ?_⟩
    ext i; simp [u, r6Param]
  · have hy1 : y 1 ≠ 0 := hy 1
    have hy8 : y 8 ≠ 0 := hy 8
    let x : Fin 9 → K :=
      of9 (y 4 * y 6 / (y 1 * y 8)) 1 1
        ((y 3 * y 1 * y 8 - y 0 * y 6 * y 4 * y 5) / (y 1 * y 8)) (y 4 * y 7) (y 2 * y 5)
        (y 0 * y 5) (y 1 * y 8) 1
    refine ⟨(x, y), ⟨?_, fun i ↦ ?_, hy⟩, rfl⟩
    · rw [mem_R6_iff]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [x, of9_0, of9_1, of9_2, of9_3, of9_4, of9_5, of9_6, of9_7, of9_8] <;>
        field_simp
      ring
    · fin_cases i <;> simp only [x, of9]
      · exact div_ne_zero (mul_ne_zero (hy 4) (hy 6)) (mul_ne_zero hy1 hy8)
      · exact one_ne_zero
      · exact one_ne_zero
      · exact div_ne_zero hdet (mul_ne_zero hy1 hy8)
      · exact mul_ne_zero (hy 4) (hy 7)
      · exact mul_ne_zero (hy 2) (hy 5)
      · exact mul_ne_zero (hy 0) (hy 5)
      · exact mul_ne_zero hy1 hy8
      · exact one_ne_zero

private noncomputable def r6Num (K : Type*) [Field K] : Fin 18 → MvPolynomial (Fin 12) K :=
  let X := MvPolynomial.X (R := K)
  fun i ↦
    if _ : i.val < 9 then X ⟨i.val, by omega⟩
    else of9 (X 9) (X 11) (X 9 * X 5 * X 8) (X 0 * X 6 + X 3 * X 1 * X 8)
      (X 0 * X 7) (X 6 * X 2) (X 10) (X 10 * X 1 * X 4) (X 7 * X 2) ⟨i.val - 9, by omega⟩

private noncomputable def r6Den (K : Type*) [Field K] : Fin 18 → MvPolynomial (Fin 12) K :=
  let X := MvPolynomial.X (R := K)
  fun i ↦
    if _ : i.val < 9 then 1
    else of9 1 1 (X 6 * X 2) 1 (X 10) (X 9) 1 (X 0 * X 7) (X 11) ⟨i.val - 9, by omega⟩

/-- Over an infinite field `K`, `R6Open K` (viewed in `Fin 18 → K`) is irreducible in the
classical affine Zariski topology (`L1061`). -/
theorem isIrreducible_affineZariski_R6Open (K : Type*) [Field K] [Infinite K] :
    @IsIrreducible (Fin 18 → K) (affineZariskiTopology K (Fin 18))
      (pairFinEquiv 9 9 K '' R6Open K) := by
  have hdom_open : @IsOpen (Fin 12 → K) (affineZariskiTopology K (Fin 12)) (r6ParamDom K) := by
    convert isOpen_affineZariski_aeval_ne_zero
      ((∏ i : Fin 12, MvPolynomial.X i) * (MvPolynomial.X 0 * MvPolynomial.X 6 +
        MvPolynomial.X 3 * MvPolynomial.X 1 * MvPolynomial.X 8)) using 1
    ext u
    simp [r6ParamDom, Finset.prod_ne_zero_iff]
  obtain ⟨t, ht0, ht1⟩ := exists_ne_zero_ne_neg_one K
  have hdom_ne : (r6ParamDom K).Nonempty := by
    let u : Fin 12 → K := fun i ↦ if i = 3 then t else 1
    refine ⟨u, fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [u, ht0]
    · simp only [u]
      intro h
      apply ht1
      simp at h
      linear_combination h
  have hdom_irr := AlgebraicGeometry.isIrreducible_affineZariski_open_nonempty hdom_open hdom_ne
  have hQ : ∀ u ∈ r6ParamDom K, ∀ i : Fin 18, MvPolynomial.aeval u (r6Den K i) ≠ 0 := by
    intro u ⟨hu, _⟩ i
    fin_cases i <;> simp [r6Den, of9, hu]
  have himg :
      pairFinEquiv 9 9 K '' R6Open K =
        (fun u i ↦ MvPolynomial.aeval u (r6Num K i) / MvPolynomial.aeval u (r6Den K i)) ''
          r6ParamDom K := by
    rw [r6Open_eq_image_r6Param, Set.image_image]
    refine Set.image_congr fun u _ ↦ ?_
    ext i
    fin_cases i <;> simp [pairFinEquiv, r6Param, r6Num, r6Den, of9]
  rw [himg]
  exact AlgebraicGeometry.isIrreducible_affineZariski_image_rat (r6Num K) (r6Den K) hdom_irr hQ

/-- Explicit inverse rational map `R6Open K → r6ParamDom K` extracting `(x, a'₁, a'₃, b'₁)`
(`L1055–1061`). -/
def r6ParamInv {K : Type*} (p : (Fin 9 → K) × (Fin 9 → K)) : Fin 12 → K :=
  fun i ↦
    if h : i.val < 9 then p.1 ⟨i.val, h⟩
    else if i.val = 9 then p.2 0
    else if i.val = 10 then p.2 6
    else p.2 1

@[simp]
theorem r6ParamInv_r6Param {K : Type*} [Field K] (u : Fin 12 → K) :
    r6ParamInv (r6Param u) = u := by
  ext i
  fin_cases i <;> rfl

theorem r6Param_mem_R6Open {K : Type*} [Field K] {u : Fin 12 → K} (hu : u ∈ r6ParamDom K) :
    r6Param u ∈ R6Open K :=
  (r6Open_eq_image_r6Param K).symm ▸ ⟨u, hu, rfl⟩

theorem r6ParamInv_mem_r6ParamDom {K : Type*} [Field K] {p : (Fin 9 → K) × (Fin 9 → K)}
    (hp : p ∈ R6Open K) :
    r6ParamInv p ∈ r6ParamDom K := by
  rcases hp with ⟨hR6, hx, hy⟩
  rw [mem_R6_iff] at hR6
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> simp only [r6ParamInv] <;>
      first | exact hx _ | exact hy 0 | exact hy 6 | exact hy 1
  · change p.1 0 * p.1 6 + p.1 3 * p.1 1 * p.1 8 ≠ 0
    rw [hR6.1]
    exact hy 3

theorem r6Param_r6ParamInv {K : Type*} [Field K] {p : (Fin 9 → K) × (Fin 9 → K)}
    (hp : p ∈ R6Open K) :
    r6Param (r6ParamInv p) = p := by
  rcases p with ⟨x, y⟩
  have hx := hp.2.1
  have hy := hp.2.2
  have hR6 := mem_R6_iff.mp hp.1
  have ha1 : x 0 ≠ 0 := hx 0; have hc1 : x 2 ≠ 0 := hx 2
  have ha3 : x 6 ≠ 0 := hx 6; have hb3 : x 7 ≠ 0 := hx 7
  have hy0 : y 0 ≠ 0 := hy 0; have hy1 : y 1 ≠ 0 := hy 1; have hy6 : y 6 ≠ 0 := hy 6
  ext i
  · fin_cases i <;> rfl
  · fin_cases i
    · rfl
    · rfl
    · change y 0 * x 5 * x 8 / (x 6 * x 2) = y 2
      rw [div_eq_iff (mul_ne_zero ha3 hc1)]
      calc y 0 * x 5 * x 8 = y 0 * (x 5 * x 8) := by ring
        _ = y 0 * (y 2 * y 5) := by rw [hR6.2.2.2.2.1]
        _ = y 2 * (y 0 * y 5) := by ring
        _ = y 2 * (x 2 * x 6) := by rw [hR6.2.2.2.1]
        _ = y 2 * (x 6 * x 2) := by ring
    · exact hR6.1
    · change x 0 * x 7 / y 6 = y 4
      rw [div_eq_iff hy6, hR6.2.1]
    · change x 6 * x 2 / y 0 = y 5
      rw [div_eq_iff hy0, mul_comm (x 6), hR6.2.2.2.1]; ring
    · rfl
    · change y 6 * x 1 * x 4 / (x 0 * x 7) = y 7
      rw [div_eq_iff (mul_ne_zero ha1 hb3)]
      calc y 6 * x 1 * x 4 = y 6 * (x 1 * x 4) := by ring
        _ = y 6 * (y 4 * y 7) := by rw [hR6.2.2.1]
        _ = y 4 * y 6 * y 7 := by ring
        _ = x 0 * x 7 * y 7 := by rw [hR6.2.1]
        _ = y 7 * (x 0 * x 7) := by ring
    · change x 7 * x 2 / y 1 = y 8
      rw [div_eq_iff hy1, mul_comm (x 7), hR6.2.2.2.2.2]; ring

/-- Explicit birational equivalence between the Zariski-open domain `r6ParamDom K ⊆ 𝔸¹²` and
`R6Open K ⊆ 𝔸⁹ × 𝔸⁹` (`§6.4, L1042–1061`). -/
def r6ParamEquiv (K : Type*) [Field K] : r6ParamDom K ≃ R6Open K where
  toFun u := ⟨r6Param u.1, r6Param_mem_R6Open u.2⟩
  invFun p := ⟨r6ParamInv p.1, r6ParamInv_mem_r6ParamDom p.2⟩
  left_inv u := Subtype.ext (r6ParamInv_r6Param u.1)
  right_inv p := Subtype.ext (r6Param_r6ParamInv p.2)

@[simp]
theorem r6ParamEquiv_apply {K : Type*} [Field K] (u : r6ParamDom K) :
    (r6ParamEquiv K u).1 = r6Param u.1 :=
  rfl

@[simp]
theorem r6ParamEquiv_symm_apply {K : Type*} [Field K] (p : R6Open K) :
    ((r6ParamEquiv K).symm p).1 = r6ParamInv p.1 :=
  rfl

/-- Zariski continuity of the forward rational parametrization `r6ParamDom K → 𝔸¹⁸_K` (`L1061`). -/
theorem continuousOn_r6Param (K : Type*) [Field K] :
    @ContinuousOn (Fin 12 → K) (Fin 18 → K)
      (affineZariskiTopology K (Fin 12)) (affineZariskiTopology K (Fin 18))
      (fun u ↦ pairFinEquiv 9 9 K (r6Param u)) (r6ParamDom K) := by
  have hQ : ∀ u ∈ r6ParamDom K, ∀ i : Fin 18, MvPolynomial.aeval u (r6Den K i) ≠ 0 := by
    intro u ⟨hu, _⟩ i
    fin_cases i <;> simp [r6Den, of9, hu]
  refine @ContinuousOn.congr (Fin 12 → K) (Fin 18 → K)
      (affineZariskiTopology K (Fin 12)) (affineZariskiTopology K (Fin 18))
      _ _ _ (continuousOn_affineZariski_rat (r6Num K) (r6Den K) hQ) fun u _ ↦ ?_
  ext i
  fin_cases i <;> simp [pairFinEquiv, r6Param, r6Num, r6Den, of9]

/-- Zariski continuity of the inverse rational parametrization `𝔸¹⁸_K → 𝔸¹²_K` (`L1061`). -/
theorem continuous_r6ParamInv (K : Type*) [Field K] :
    @Continuous (Fin 18 → K) (Fin 12 → K)
      (affineZariskiTopology K (Fin 18)) (affineZariskiTopology K (Fin 12))
      (fun z ↦ r6ParamInv ((pairFinEquiv 9 9 K).symm z)) := by
  let P : Fin 12 → MvPolynomial (Fin 18) K := fun i ↦
    if h : i.val < 9 then MvPolynomial.X ⟨i.val, by omega⟩
    else if i.val = 9 then MvPolynomial.X 9
    else if i.val = 10 then MvPolynomial.X 15
    else MvPolynomial.X 10
  have hfn : (fun z : Fin 18 → K ↦ r6ParamInv ((pairFinEquiv 9 9 K).symm z)) =
      fun z i ↦ MvPolynomial.eval z (P i) := by
    ext z i
    fin_cases i <;> simp [P, r6ParamInv, pairFinEquiv]
  rw [hfn]
  exact AlgebraicGeometry.continuous_affineZariski_poly (K := K) (σ := Fin 12) (τ := Fin 18) P

end R6Section

/-! ### 3. 18-Coordinate Correspondences and Sonnet Steps (§6.8–§6.13) -/

section Correspondences18

/-- Extract the $9$-coordinate slice of `x : Fin 18 → K` at triples `(k, k+1, k+2)`. -/
def slice9 {K : Type*} (k : Fin 4) (x : Fin 18 → K) : Fin 9 → K :=
  fun i ↦ x ⟨3 * k.val + i.val, by omega⟩

@[simp]
theorem slice9_apply {K : Type*} (k : Fin 4) (x : Fin 18 → K) (i : Fin 9) :
    slice9 k x i = x ⟨3 * k.val + i.val, by omega⟩ :=
  rfl

/-- Elementary $R(k + 1)$ correspondence in $\mathbb{A}^{18} \times \mathbb{A}^{18}$ without
nonzero restriction. -/
def bR18 (K : Type*) [Field K] (k : Fin 4) : Set ((Fin 18 → K) × (Fin 18 → K)) :=
  {p | (slice9 k p.1, slice9 k p.2) ∈ R6 K ∧
    ∀ j : Fin 18, j.val < 3 * k.val ∨ 3 * k.val + 9 ≤ j.val → p.1 j = p.2 j}

/-- Generic nonzero open cell of `bR18 K k` (`L1178–1252`). -/
def bR18Open (K : Type*) [Field K] (k : Fin 4) : Set ((Fin 18 → K) × (Fin 18 → K)) :=
  {p ∈ bR18 K k | (∀ j, p.1 j ≠ 0) ∧ (∀ j, p.2 j ≠ 0)}

/-- Swap adjacent triples `k` and `k + 1` in `Fin 18 → K` (`L1131–1135`). -/
def swapTriples {K : Type*} (k : Fin 5) (x : Fin 18 → K) : Fin 18 → K :=
  fun j ↦
    if _ : 3 * k.val ≤ j.val ∧ j.val < 3 * k.val + 3 then x ⟨j.val + 3, by omega⟩
    else if _ : 3 * k.val + 3 ≤ j.val ∧ j.val < 3 * k.val + 6 then x ⟨j.val - 3, by omega⟩
    else x j

@[simp]
theorem swapTriples_involutive {K : Type*} (k : Fin 5) (x : Fin 18 → K) :
    swapTriples k (swapTriples k x) = x := by
  ext j
  dsimp only [swapTriples]
  split_ifs <;> first | rfl | omega | exact congrArg x (Fin.ext (by dsimp; omega))

/-- Coordinate evaluation formula for `swapTriples`. -/
theorem swapTriples_apply {K : Type*} (k : Fin 5) (x : Fin 18 → K) (j : Fin 18) :
    swapTriples k x j =
      if _ : 3 * k.val ≤ j.val ∧ j.val < 3 * k.val + 3 then x ⟨j.val + 3, by omega⟩
      else if _ : 3 * k.val + 3 ≤ j.val ∧ j.val < 3 * k.val + 6 then x ⟨j.val - 3, by omega⟩
      else x j :=
  rfl

/-- Elementary swap correspondence $\mathbf{L}(k + 1)$ in $\mathbb{A}^{18} \times \mathbb{A}^{18}$
(`L1131–1135`). -/
def bL18 (K : Type*) (k : Fin 5) : Set ((Fin 18 → K) × (Fin 18 → K)) :=
  {p | p.2 = swapTriples k p.1}

@[simp]
theorem mem_bL18_iff {K : Type*} (k : Fin 5) {p : (Fin 18 → K) × (Fin 18 → K)} :
    p ∈ bL18 K k ↔ p.2 = swapTriples k p.1 :=
  Iff.rfl

/-- Composite swap correspondence $\mathbf{L}(5)\mathbf{L}(2)$ (§6.12, `L1392–1414`). -/
def bL5L2 (K : Type*) : Set ((Fin 18 → K) × (Fin 18 → K)) :=
  corrComp (bL18 K 4) (bL18 K 1)

/-- Parametrized update step `r6Step k x p₀ p₁ p₂` applying `r6Param` to triples `(k, k+1, k+2)`
with free output parameters `(a'_{k}, a'_{k+2}, b'_{k}) = (p₀, p₁, p₂)`. -/
def r6Step {K : Type*} [Field K] (k : Fin 4) (x : Fin 18 → K) (p₀ p₁ p₂ : K) :
    Fin 18 → K :=
  fun j ↦
    if _ : 3 * k.val ≤ j.val ∧ j.val < 3 * k.val + 9 then
      let s := slice9 k x
      let u : Fin 12 → K := fun i ↦
        if hi : i.val < 9 then s ⟨i.val, hi⟩
        else if i.val = 9 then p₀ else if i.val = 10 then p₁ else p₂
      (r6Param u).2 ⟨j.val - 3 * k.val, by omega⟩
    else x j

/-- Coordinatewise evaluation formula for `r6Step`. -/
theorem r6Step_eq {K : Type*} [Field K] (k : Fin 4) (x : Fin 18 → K) (p₀ p₁ p₂ : K) :
    let s := slice9 k x
    let u : Fin 12 → K := fun i ↦
      if hi : i.val < 9 then s ⟨i.val, hi⟩
      else if i.val = 9 then p₀ else if i.val = 10 then p₁ else p₂
    ∀ j : Fin 18,
      r6Step k x p₀ p₁ p₂ j =
        if _ : 3 * k.val ≤ j.val ∧ j.val < 3 * k.val + 9 then
          (r6Param u).2 ⟨j.val - 3 * k.val, by omega⟩
        else x j :=
  fun _ ↦ rfl

private lemma slice9_r6Step {K : Type*} [Field K] (k : Fin 4) (x : Fin 18 → K)
    (p₀ p₁ p₂ : K) :
    let u : Fin 12 → K := fun i ↦
      if hi : i.val < 9 then slice9 k x ⟨i.val, hi⟩
      else if i.val = 9 then p₀ else if i.val = 10 then p₁ else p₂
    slice9 k (r6Step k x p₀ p₁ p₂) = (r6Param u).2 := by
  intro u
  ext i
  rw [slice9_apply, r6Step_eq]
  split_ifs with hi
  · exact congrArg (r6Param u).2 (Fin.ext (by dsimp; omega))
  · exact absurd (by dsimp; omega) hi

/-- General characterization of `bR18Open K k` for every `k : Fin 4`. -/
theorem mem_bR18Open_iff {K : Type*} [Field K] (k : Fin 4) {x y : Fin 18 → K} :
    (x, y) ∈ bR18Open K k ↔
      (∀ i, x i ≠ 0) ∧
      y ⟨3 * k.val, by omega⟩ ≠ 0 ∧
      y ⟨3 * k.val + 6, by omega⟩ ≠ 0 ∧
      y ⟨3 * k.val + 1, by omega⟩ ≠ 0 ∧
      x ⟨3 * k.val, by omega⟩ * x ⟨3 * k.val + 6, by omega⟩ +
        x ⟨3 * k.val + 3, by omega⟩ * x ⟨3 * k.val + 1, by omega⟩ *
          x ⟨3 * k.val + 8, by omega⟩ ≠ 0 ∧
      y = r6Step k x (y ⟨3 * k.val, by omega⟩) (y ⟨3 * k.val + 6, by omega⟩)
        (y ⟨3 * k.val + 1, by omega⟩) := by
  constructor
  · rintro ⟨⟨hR6, hout⟩, hx, hy⟩
    have hslice : (slice9 k x, slice9 k y) ∈ R6Open K :=
      ⟨hR6, fun i ↦ hx _, fun i ↦ hy _⟩
    rw [r6Open_eq_image_r6Param] at hslice
    obtain ⟨u, ⟨hu, _⟩, huxy⟩ := hslice
    have hux : ∀ i : Fin 9, u ⟨i.val, by omega⟩ = slice9 k x i := by
      intro i
      have h := congrFun (congrArg Prod.fst huxy) i
      simpa [r6Param] using h
    have huy0 : u 9 = y ⟨3 * k.val, by omega⟩ := by
      have h := congrFun (congrArg Prod.snd huxy) 0
      simpa [r6Param, of9] using h
    have huy6 : u 10 = y ⟨3 * k.val + 6, by omega⟩ := by
      have h := congrFun (congrArg Prod.snd huxy) 6
      simpa [r6Param, of9] using h
    have huy1 : u 11 = y ⟨3 * k.val + 1, by omega⟩ := by
      have h := congrFun (congrArg Prod.snd huxy) 1
      simpa [r6Param, of9] using h
    have hdet : x ⟨3 * k.val, by omega⟩ * x ⟨3 * k.val + 6, by omega⟩ +
        x ⟨3 * k.val + 3, by omega⟩ * x ⟨3 * k.val + 1, by omega⟩ *
          x ⟨3 * k.val + 8, by omega⟩ ≠ 0 := by
      have h := (mem_R6_iff.mp hR6).1
      simpa [slice9] using h.symm ▸ hy ⟨3 * k.val + 3, by omega⟩
    refine ⟨hx, hy _, hy _, hy _, hdet, ?_⟩
    ext j
    rw [r6Step_eq]
    split_ifs with hj
    · have hj9 : (⟨j.val - 3 * k.val, by omega⟩ : Fin 9).val < 9 := by omega
      have hsub := congrFun (congrArg Prod.snd huxy) ⟨j.val - 3 * k.val, by omega⟩
      dsimp only at hsub
      have hj_eq : (⟨3 * k.val + (j.val - 3 * k.val), by omega⟩ : Fin 18) = j :=
        Fin.ext (by dsimp; omega)
      have hslice_y : slice9 k y ⟨j.val - 3 * k.val, by omega⟩ = y j := by
        simp [slice9, hj_eq]
      rw [hslice_y] at hsub
      rw [← hsub]
      exact congrFun (congrArg (fun f ↦ (r6Param f).2) (funext fun m ↦ by
        fin_cases m
        · exact hux ⟨0, by decide⟩
        · exact hux ⟨1, by decide⟩
        · exact hux ⟨2, by decide⟩
        · exact hux ⟨3, by decide⟩
        · exact hux ⟨4, by decide⟩
        · exact hux ⟨5, by decide⟩
        · exact hux ⟨6, by decide⟩
        · exact hux ⟨7, by decide⟩
        · exact hux ⟨8, by decide⟩
        · exact huy0
        · exact huy6
        · exact huy1)) _
    · exact (hout j (by omega)).symm
  · rintro ⟨hx, hp0, hp1, hp2, hdet, hy⟩
    let u : Fin 12 → K := fun i ↦
      if hi : i.val < 9 then slice9 k x ⟨i.val, hi⟩
      else if i.val = 9 then y ⟨3 * k.val, by omega⟩
      else if i.val = 10 then y ⟨3 * k.val + 6, by omega⟩
      else y ⟨3 * k.val + 1, by omega⟩
    have hu : u ∈ r6ParamDom K := by
      refine ⟨fun i ↦ ?_, by simpa [u] using hdet⟩
      fin_cases i <;> simp [u, hx, hp0, hp1, hp2]
    have hs : (slice9 k x, slice9 k y) ∈ R6Open K := by
      rw [hy, slice9_r6Step, r6Open_eq_image_r6Param]
      refine ⟨u, hu, ?_⟩
      ext i <;> simp [r6Param, u]
    refine ⟨⟨hs.1, fun j hj ↦ ?_⟩, hx, fun j ↦ ?_⟩
    · dsimp only
      rw [hy, r6Step_eq]
      have hnot : ¬ (3 * k.val ≤ j.val ∧ j.val < 3 * k.val + 9) := by omega
      simp [hnot]
    · by_cases hj : 3 * k.val ≤ j.val ∧ j.val < 3 * k.val + 9
      · have hmem := hs.2.2 ⟨j.val - 3 * k.val, by omega⟩
        have hj_eq : (⟨3 * k.val + (j.val - 3 * k.val), by omega⟩ : Fin 18) = j :=
          Fin.ext (by dsimp; omega)
        simpa [slice9, hj_eq] using hmem
      · dsimp only
        rw [hy, r6Step_eq]
        simp [hj, hx j]

/-- Exact coordinate formula for $\mathbf{R}(1)$ (`L1187–1213`). -/
theorem bR1_formula {K : Type*} [Field K] {x y : Fin 18 → K} :
    (x, y) ∈ bR18Open K 0 ↔
      (∀ i, x i ≠ 0) ∧ y 0 ≠ 0 ∧ y 6 ≠ 0 ∧ y 1 ≠ 0 ∧
      x 0 * x 6 + x 3 * x 1 * x 8 ≠ 0 ∧
      y = of18 (y 0) (y 1) (y 0 * x 5 * x 8 / (x 6 * x 2))
        (x 0 * x 6 + x 3 * x 1 * x 8) (x 0 * x 7 / y 6) (x 6 * x 2 / y 0)
        (y 6) (y 6 * x 1 * x 4 / (x 0 * x 7)) (x 7 * x 2 / y 1)
        (x 9) (x 10) (x 11) (x 12) (x 13) (x 14) (x 15) (x 16) (x 17) := by
  rw [mem_bR18Open_iff 0]
  refine and_congr Iff.rfl <| and_congr Iff.rfl <| and_congr Iff.rfl <|
    and_congr Iff.rfl <| and_congr Iff.rfl ?_
  constructor
  · intro hy; rw [hy]; ext j; fin_cases j <;> simp [r6Step_eq, r6Param, of9, of18]
  · intro hy; rw [hy]; ext j; fin_cases j <;> simp [r6Step_eq, r6Param, of9, of18]

/-- Exact coordinate formula for $\mathbf{R}(3)$ (`L1215–1252`). -/
theorem bR3_formula {K : Type*} [Field K] {x y : Fin 18 → K} :
    (x, y) ∈ bR18Open K 2 ↔
      (∀ i, x i ≠ 0) ∧ y 6 ≠ 0 ∧ y 12 ≠ 0 ∧ y 7 ≠ 0 ∧
      x 6 * x 12 + x 9 * x 7 * x 14 ≠ 0 ∧
      y = of18 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
        (y 6) (y 7) (y 6 * x 11 * x 14 / (x 12 * x 8))
        (x 6 * x 12 + x 9 * x 7 * x 14) (x 6 * x 13 / y 12) (x 12 * x 8 / y 6)
        (y 12) (y 12 * x 7 * x 10 / (x 6 * x 13)) (x 13 * x 8 / y 7)
        (x 15) (x 16) (x 17) := by
  rw [mem_bR18Open_iff 2]
  refine and_congr Iff.rfl <| and_congr Iff.rfl <| and_congr Iff.rfl <|
    and_congr Iff.rfl <| and_congr Iff.rfl ?_
  constructor
  · intro hy; rw [hy]; ext j; fin_cases j <;> simp [r6Step_eq, r6Param, of9, of18]
  · intro hy; rw [hy]; ext j; fin_cases j <;> simp [r6Step_eq, r6Param, of9, of18]

/-- Exact coordinate characterization of $\mathbf{R}(3)\mathbf{R}(1)$ matching `R3R1-resume`
(`L1372–1390`). -/
theorem bR3_comp_bR1_eq {K : Type*} [Field K] {x z : Fin 18 → K} :
    (x, z) ∈ corrComp (bR18Open K 2) (bR18Open K 0) ↔
      (∀ i, x i ≠ 0) ∧ x 0 * x 6 + x 3 * x 1 * x 8 ≠ 0 ∧
      x 0 * x 12 * x 7 + x 9 * x 1 * x 4 * x 14 ≠ 0 ∧
      ∃ ap₁ ap₃ bp₁ app₃ app₅ bpp₃ : K,
        ap₁ ≠ 0 ∧ ap₃ ≠ 0 ∧ bp₁ ≠ 0 ∧ app₃ ≠ 0 ∧ app₅ ≠ 0 ∧ bpp₃ ≠ 0 ∧
        z = of18 ap₁ bp₁ (ap₁ * x 5 * x 8 / (x 6 * x 2))
          (x 0 * x 6 + x 3 * x 1 * x 8) (x 0 * x 7 / ap₃) (x 6 * x 2 / ap₁)
          app₃ bpp₃ (app₃ * bp₁ * x 11 * x 14 / (x 12 * x 7 * x 2))
          (ap₃ * (x 12 + x 9 * x 1 * x 4 * x 14 / (x 0 * x 7)))
          (ap₃ * x 13 / app₅) (x 12 * x 7 * x 2 / (app₃ * bp₁))
          app₅ (app₅ * x 1 * x 4 * x 10 / (x 0 * x 7 * x 13))
          (x 7 * x 13 * x 2 / (bp₁ * bpp₃))
          (x 15) (x 16) (x 17) := by
  constructor
  · rintro ⟨y, hy1, hy3⟩
    dsimp only at hy1 hy3
    rw [bR1_formula] at hy1
    rw [bR3_formula] at hy3
    rcases hy1 with ⟨hx, hy0, hy6, hy1, hP1, hy_eq⟩
    rcases hy3 with ⟨hy, hz6, hz12, hz7, hP2y, hz_eq⟩
    have ha1 : x 0 ≠ 0 := hx 0; have hb3 : x 7 ≠ 0 := hx 7
    have hc1 : x 2 ≠ 0 := hx 2; have ha3 : x 6 ≠ 0 := hx 6
    have ha5 : x 12 ≠ 0 := hx 12; have hb5 : x 13 ≠ 0 := hx 13
    have hy_at : y 6 = y 6 ∧ y 7 = y 6 * x 1 * x 4 / (x 0 * x 7) ∧
        y 8 = x 7 * x 2 / y 1 ∧ y 9 = x 9 ∧ y 10 = x 10 ∧ y 11 = x 11 ∧
        y 12 = x 12 ∧ y 13 = x 13 ∧ y 14 = x 14 := by
      rw [hy_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hP2_eq : y 6 * y 12 + y 9 * y 7 * y 14 =
        y 6 * (x 0 * x 12 * x 7 + x 9 * x 1 * x 4 * x 14) / (x 0 * x 7) := by
      rw [hy_at.2.1, hy_at.2.2.2.1, hy_at.2.2.2.2.2.2.1, hy_at.2.2.2.2.2.2.2.2]
      field_simp
    have hP2 : x 0 * x 12 * x 7 + x 9 * x 1 * x 4 * x 14 ≠ 0 := by
      intro h0
      rw [h0, mul_zero, zero_div] at hP2_eq
      exact hP2y hP2_eq
    refine ⟨hx, hP1, hP2, y 0, y 6, y 1, z 6, z 12, z 7, hy0, hy6, hy1, hz6, hz12, hz7, ?_⟩
    rw [hz_eq, hy_eq]
    ext j
    fin_cases j <;>
      simp only [Fin.isValue, Fin.reduceFinMk, of18_0, of18_1, of18_2, of18_3, of18_4,
        of18_5, of18_6, of18_7, of18_8, of18_9, of18_10, of18_11, of18_12, of18_13,
        of18_14, of18_15, of18_16, of18_17] <;>
      field_simp
  · rintro ⟨hx, hP1, hP2, ap₁, ap₃, bp₁, app₃, app₅, bpp₃,
      hap1, hap3, hbp1, happ3, happ5, hbpp3, rfl⟩
    let y : Fin 18 → K := of18 ap₁ bp₁ (ap₁ * x 5 * x 8 / (x 6 * x 2))
      (x 0 * x 6 + x 3 * x 1 * x 8) (x 0 * x 7 / ap₃) (x 6 * x 2 / ap₁)
      ap₃ (ap₃ * x 1 * x 4 / (x 0 * x 7)) (x 7 * x 2 / bp₁)
      (x 9) (x 10) (x 11) (x 12) (x 13) (x 14) (x 15) (x 16) (x 17)
    have ha1 : x 0 ≠ 0 := hx 0; have hc1 : x 2 ≠ 0 := hx 2
    have ha3 : x 6 ≠ 0 := hx 6; have hb3 : x 7 ≠ 0 := hx 7
    have ha5 : x 12 ≠ 0 := hx 12; have hb5 : x 13 ≠ 0 := hx 13
    have hy1 : (x, y) ∈ bR18Open K 0 := by
      rw [bR1_formula]
      exact ⟨hx, hap1, hap3, hbp1, hP1, rfl⟩
    have hy_nz : ∀ i, y i ≠ 0 := by
      intro i
      fin_cases i <;> simp only [y, of18] <;>
        first
        | exact hx _
        | exact hap1
        | exact hbp1
        | exact hap3
        | exact hP1
        | exact div_ne_zero (mul_ne_zero (hx _) (hx _)) (by assumption)
        | exact div_ne_zero (mul_ne_zero (mul_ne_zero (by assumption) (hx _)) (hx _))
            (mul_ne_zero (hx _) (hx _))
    have hP2y : y 6 * y 12 + y 9 * y 7 * y 14 ≠ 0 := by
      simp only [y, of18_6, of18_7, of18_9, of18_12, of18_14]
      rw [show ap₃ * x 12 + x 9 * (ap₃ * x 1 * x 4 / (x 0 * x 7)) * x 14 =
          ap₃ * (x 0 * x 12 * x 7 + x 9 * x 1 * x 4 * x 14) / (x 0 * x 7) by field_simp]
      exact div_ne_zero (mul_ne_zero hap3 hP2) (mul_ne_zero ha1 hb3)
    refine ⟨y, hy1, ?_⟩
    rw [bR3_formula]
    refine ⟨hy_nz, happ3, happ5, hbpp3, hP2y, ?_⟩
    ext j
    fin_cases j <;>
      simp only [Fin.isValue, Fin.reduceFinMk, y, of18_0, of18_1, of18_2, of18_3, of18_4,
        of18_5, of18_6, of18_7, of18_8, of18_9, of18_10, of18_11, of18_12, of18_13,
        of18_14, of18_15, of18_16, of18_17] <;>
      field_simp

/-- Exact formula for $\mathbf{L}(5)\mathbf{L}(2)$ (`L1392–1414`). -/
theorem bL5L2_eq {K : Type*} {x z : Fin 18 → K} :
    (x, z) ∈ bL5L2 K ↔
      z = of18 (x 0) (x 1) (x 2) (x 6) (x 7) (x 8) (x 3) (x 4) (x 5)
        (x 9) (x 10) (x 11) (x 15) (x 16) (x 17) (x 12) (x 13) (x 14) := by
  constructor
  · rintro ⟨y, hy1, hy2⟩
    rw [mem_bL18_iff] at hy1 hy2
    dsimp only at hy1 hy2
    rw [hy2, hy1]
    ext j
    fin_cases j <;> rfl
  · intro hz
    refine ⟨swapTriples 1 x, rfl, ?_⟩
    rw [hz]
    ext j
    fin_cases j <;> rfl

/-- Exact coordinate characterization of $\mathbf{L}(5)\mathbf{L}(2)\mathbf{R}(3)\mathbf{R}(1)$
matching `L5L2R3R1` (`L1426–1444`). -/
theorem bL5L2R3R1_eq {K : Type*} [Field K] {x z : Fin 18 → K} :
    (x, z) ∈ corrComp (bL5L2 K) (corrComp (bR18Open K 2) (bR18Open K 0)) ↔
      (∀ i, x i ≠ 0) ∧ x 0 * x 6 + x 3 * x 1 * x 8 ≠ 0 ∧
      x 0 * x 12 * x 7 + x 9 * x 1 * x 4 * x 14 ≠ 0 ∧
      ∃ ap₁ ap₃ bp₁ app₃ app₅ bpp₃ : K,
        ap₁ ≠ 0 ∧ ap₃ ≠ 0 ∧ bp₁ ≠ 0 ∧ app₃ ≠ 0 ∧ app₅ ≠ 0 ∧ bpp₃ ≠ 0 ∧
        z = of18 ap₁ bp₁ (ap₁ * x 5 * x 8 / (x 6 * x 2))
          app₃ bpp₃ (app₃ * bp₁ * x 11 * x 14 / (x 12 * x 7 * x 2))
          (x 0 * x 6 + x 3 * x 1 * x 8) (x 0 * x 7 / ap₃) (x 6 * x 2 / ap₁)
          (ap₃ * (x 12 + x 9 * x 1 * x 4 * x 14 / (x 0 * x 7)))
          (ap₃ * x 13 / app₅) (x 12 * x 7 * x 2 / (app₃ * bp₁))
          (x 15) (x 16) (x 17)
          app₅ (app₅ * x 1 * x 4 * x 10 / (x 0 * x 7 * x 13))
          (x 7 * x 13 * x 2 / (bp₁ * bpp₃)) := by
  constructor
  · rintro ⟨y, hy, hz⟩
    dsimp only at hy hz
    rw [bR3_comp_bR1_eq] at hy
    rw [bL5L2_eq] at hz
    rcases hy with ⟨hx, hP1, hP2, ap₁, ap₃, bp₁, app₃, app₅, bpp₃,
      h1, h2, h3, h4, h5, h6, rfl⟩
    refine ⟨hx, hP1, hP2, ap₁, ap₃, bp₁, app₃, app₅, bpp₃, h1, h2, h3, h4, h5, h6, ?_⟩
    rw [hz]; ext j; fin_cases j <;> rfl
  · rintro ⟨hx, hP1, hP2, ap₁, ap₃, bp₁, app₃, app₅, bpp₃,
      h1, h2, h3, h4, h5, h6, hz⟩
    refine ⟨_, (bR3_comp_bR1_eq).mpr ⟨hx, hP1, hP2, ap₁, ap₃, bp₁, app₃, app₅, bpp₃,
      h1, h2, h3, h4, h5, h6, rfl⟩, ?_⟩
    rw [bL5L2_eq, hz]; ext j; fin_cases j <;> rfl

/-- Coordinate permutation on `Fin 18` underlying `swapTriples k`. -/
def swapTriplesEquiv (k : Fin 5) : Fin 18 ≃ Fin 18 where
  toFun j :=
    if _ : 3 * k.val ≤ j.val ∧ j.val < 3 * k.val + 3 then ⟨j.val + 3, by omega⟩
    else if _ : 3 * k.val + 3 ≤ j.val ∧ j.val < 3 * k.val + 6 then ⟨j.val - 3, by omega⟩
    else j
  invFun j :=
    if _ : 3 * k.val ≤ j.val ∧ j.val < 3 * k.val + 3 then ⟨j.val + 3, by omega⟩
    else if _ : 3 * k.val + 3 ≤ j.val ∧ j.val < 3 * k.val + 6 then ⟨j.val - 3, by omega⟩
    else j
  left_inv j := by fin_cases k <;> fin_cases j <;> decide
  right_inv j := by fin_cases k <;> fin_cases j <;> decide

lemma bL18_eq_graph (K : Type*) (k : Fin 5) :
    bL18 K k = {p : (Fin 18 → K) × (Fin 18 → K) | p.2 = p.1 ∘ swapTriplesEquiv k} := by
  ext ⟨x, y⟩
  simp only [bL18, Set.mem_ofPred_eq]
  have hcomp : swapTriples k x = x ∘ swapTriplesEquiv k := by
    ext j
    dsimp only [swapTriples, Function.comp_apply, swapTriplesEquiv, Equiv.coe_fn_mk]
    split_ifs <;> rfl
  rw [hcomp]

/-- Every elementary swap correspondence `bL18 K k` is a good affine correspondence. -/
theorem isGoodAffineCorr_bL18 (K : Type*) [Field K] (k : Fin 5) :
    IsGoodAffineCorr K (bL18 K k) := by
  rw [bL18_eq_graph]
  exact isGoodAffineCorr_of_equiv (swapTriplesEquiv k)

/-- The composite swap correspondence `bL5L2 K` is a good affine correspondence. -/
theorem isGoodAffineCorr_bL5L2 (K : Type*) [Field K] :
    IsGoodAffineCorr K (bL5L2 K) := by
  dsimp only [bL5L2]
  rw [bL18_eq_graph K 4]
  exact isGoodAffineCorr_corrComp_equiv_left (swapTriplesEquiv 4) (isGoodAffineCorr_bL18 K 1)

private def bR18Back {K : Type*} [Field K] (k : Fin 4) (y : Fin 18 → K) : Fin 18 → K :=
  fun j ↦
    if _ : 3 * k.val ≤ j.val ∧ j.val < 3 * k.val + 9 then
      let s := slice9 k y
      of9 (s 4 * s 6 / (s 1 * s 8)) 1 1
        ((s 3 * s 1 * s 8 - s 0 * s 6 * s 4 * s 5) / (s 1 * s 8))
        (s 4 * s 7) (s 2 * s 5) (s 0 * s 5) (s 1 * s 8) 1 ⟨j.val - 3 * k.val, by omega⟩
    else y j

/-- Over any infinite field `K`, every elementary correspondence `bR18Open K k` is a good affine
correspondence. -/
theorem isGoodAffineCorr_bR18Open (K : Type*) [Field K] [Infinite K] (k : Fin 4) :
    IsGoodAffineCorr K (bR18Open K k) := by
  let X := MvPolynomial.X (R := K) (σ := Fin 18)
  let U : Set (Fin 18 → K) :=
    {x | (∀ i, x i ≠ 0) ∧
      x ⟨3 * k.val, by omega⟩ * x ⟨3 * k.val + 6, by omega⟩ +
        x ⟨3 * k.val + 3, by omega⟩ * x ⟨3 * k.val + 1, by omega⟩ *
          x ⟨3 * k.val + 8, by omega⟩ ≠ 0}
  let V : Set (Fin 18 → K) :=
    {y | (∀ i, y i ≠ 0) ∧
      y ⟨3 * k.val + 3, by omega⟩ * y ⟨3 * k.val + 1, by omega⟩ *
          y ⟨3 * k.val + 8, by omega⟩ -
        y ⟨3 * k.val, by omega⟩ * y ⟨3 * k.val + 6, by omega⟩ *
          y ⟨3 * k.val + 4, by omega⟩ * y ⟨3 * k.val + 5, by omega⟩ ≠ 0}
  have hU_open : @IsOpen (Fin 18 → K) (affineZariskiTopology K (Fin 18)) U := by
    convert isOpen_affineZariski_aeval_ne_zero
      ((∏ i : Fin 18, X i) *
        (X ⟨3 * k.val, by omega⟩ * X ⟨3 * k.val + 6, by omega⟩ +
          X ⟨3 * k.val + 3, by omega⟩ * X ⟨3 * k.val + 1, by omega⟩ *
            X ⟨3 * k.val + 8, by omega⟩)) using 1
    ext x; simp [U, X, Finset.prod_ne_zero_iff]
  have hV_open : @IsOpen (Fin 18 → K) (affineZariskiTopology K (Fin 18)) V := by
    convert isOpen_affineZariski_aeval_ne_zero
      ((∏ i : Fin 18, X i) *
        (X ⟨3 * k.val + 3, by omega⟩ * X ⟨3 * k.val + 1, by omega⟩ *
            X ⟨3 * k.val + 8, by omega⟩ -
          X ⟨3 * k.val, by omega⟩ * X ⟨3 * k.val + 6, by omega⟩ *
            X ⟨3 * k.val + 4, by omega⟩ * X ⟨3 * k.val + 5, by omega⟩)) using 1
    ext y; simp [V, X, Finset.prod_ne_zero_iff]
  obtain ⟨t, ht0, ht1⟩ := exists_ne_zero_ne_neg_one K
  have hU_ne : U.Nonempty := by
    let x : Fin 18 → K := fun j ↦ if j.val = 3 * k.val + 3 then t else 1
    refine ⟨x, fun i ↦ by dsimp [x]; split_ifs <;> simp [ht0], ?_⟩
    have h0 : x ⟨3 * k.val, by omega⟩ = 1 := by simp [x]
    have h1 : x ⟨3 * k.val + 1, by omega⟩ = 1 := by simp [x]
    have h3 : x ⟨3 * k.val + 3, by omega⟩ = t := by simp [x]
    have h6 : x ⟨3 * k.val + 6, by omega⟩ = 1 := by simp [x]
    have h8 : x ⟨3 * k.val + 8, by omega⟩ = 1 := by simp [x]
    rw [h0, h1, h3, h6, h8]
    exact fun h ↦ ht1 (by linear_combination h)
  obtain ⟨s, hs0, hs1⟩ := exists_ne_zero_ne_one K
  have hV_ne : V.Nonempty := by
    let y : Fin 18 → K := fun j ↦ if j.val = 3 * k.val + 3 then s else 1
    refine ⟨y, fun i ↦ by dsimp [y]; split_ifs <;> simp [hs0], ?_⟩
    have h0 : y ⟨3 * k.val, by omega⟩ = 1 := by simp [y]
    have h1 : y ⟨3 * k.val + 1, by omega⟩ = 1 := by simp [y]
    have h3 : y ⟨3 * k.val + 3, by omega⟩ = s := by simp [y]
    have h4 : y ⟨3 * k.val + 4, by omega⟩ = 1 := by simp [y]
    have h5 : y ⟨3 * k.val + 5, by omega⟩ = 1 := by simp [y]
    have h6 : y ⟨3 * k.val + 6, by omega⟩ = 1 := by simp [y]
    have h8 : y ⟨3 * k.val + 8, by omega⟩ = 1 := by simp [y]
    rw [h0, h1, h3, h4, h5, h6, h8]
    exact fun h ↦ hs1 (by linear_combination h)
  refine ⟨⟨U, hU_open, hU_ne, fun x ⟨hx, hdet⟩ ↦ ?_⟩,
    ⟨V, hV_open, hV_ne, fun y ⟨hy, hdet⟩ ↦ ?_⟩⟩
  · refine ⟨(x, r6Step k x 1 1 1), (mem_bR18Open_iff k).mpr ?_, rfl⟩
    have hsl := slice9_r6Step k x 1 1 1
    have e0 : r6Step k x 1 1 1 ⟨3 * k.val, by omega⟩ = 1 := by
      have h := congrFun hsl 0
      simpa [slice9, r6Param] using h
    have e6 : r6Step k x 1 1 1 ⟨3 * k.val + 6, by omega⟩ = 1 := by
      have h := congrFun hsl 6
      simpa [slice9, r6Param] using h
    have e1 : r6Step k x 1 1 1 ⟨3 * k.val + 1, by omega⟩ = 1 := by
      have h := congrFun hsl 1
      simpa [slice9, r6Param] using h
    rw [e0, e6, e1]
    exact ⟨hx, one_ne_zero, one_ne_zero, one_ne_zero, hdet, rfl⟩
  · have hslice_R6 : (slice9 k (bR18Back k y), slice9 k y) ∈ R6 K := by
      rw [mem_R6_iff]
      have hs : slice9 k (bR18Back k y) =
          of9 (slice9 k y 4 * slice9 k y 6 / (slice9 k y 1 * slice9 k y 8)) 1 1
            ((slice9 k y 3 * slice9 k y 1 * slice9 k y 8 -
              slice9 k y 0 * slice9 k y 6 * slice9 k y 4 * slice9 k y 5) /
              (slice9 k y 1 * slice9 k y 8))
            (slice9 k y 4 * slice9 k y 7) (slice9 k y 2 * slice9 k y 5)
            (slice9 k y 0 * slice9 k y 5) (slice9 k y 1 * slice9 k y 8) 1 := by
        ext i
        dsimp only [slice9, bR18Back]
        split_ifs with h
        · exact congrArg (of9 _ _ _ _ _ _ _ _ _) (Fin.ext (by simp))
        · exfalso; exact h ⟨by omega, by omega⟩
      rw [hs]
      have hy1 : slice9 k y 1 ≠ 0 := hy _
      have hy8 : slice9 k y 8 ≠ 0 := hy _
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [of9_0, of9_1, of9_2, of9_3, of9_4, of9_5, of9_6, of9_7, of9_8] <;>
        field_simp
      ring
    have hout : ∀ j : Fin 18, j.val < 3 * k.val ∨ 3 * k.val + 9 ≤ j.val →
        bR18Back k y j = y j := by
      intro j hj
      rw [bR18Back]
      split_ifs with h
      · omega
      · rfl
    have hback_nz : ∀ j : Fin 18, bR18Back k y j ≠ 0 := by
      intro j
      rw [bR18Back]
      split_ifs with h
      · have hd1 : (slice9 k y 1 * slice9 k y 8) ≠ 0 := mul_ne_zero (hy _) (hy _)
        have hdet' : slice9 k y 3 * slice9 k y 1 * slice9 k y 8 -
            slice9 k y 0 * slice9 k y 6 * slice9 k y 4 * slice9 k y 5 ≠ 0 := hdet
        have hslice_nz : ∀ m : Fin 9,
            of9 (slice9 k y 4 * slice9 k y 6 / (slice9 k y 1 * slice9 k y 8)) 1 1
              ((slice9 k y 3 * slice9 k y 1 * slice9 k y 8 -
                slice9 k y 0 * slice9 k y 6 * slice9 k y 4 * slice9 k y 5) /
                (slice9 k y 1 * slice9 k y 8))
              (slice9 k y 4 * slice9 k y 7) (slice9 k y 2 * slice9 k y 5)
              (slice9 k y 0 * slice9 k y 5) (slice9 k y 1 * slice9 k y 8) 1 m ≠ 0 := by
          intro m
          fin_cases m <;> simp only [of9]
          · exact div_ne_zero (mul_ne_zero (hy _) (hy _)) hd1
          · exact one_ne_zero
          · exact one_ne_zero
          · exact div_ne_zero hdet' hd1
          · exact mul_ne_zero (hy _) (hy _)
          · exact mul_ne_zero (hy _) (hy _)
          · exact mul_ne_zero (hy _) (hy _)
          · exact hd1
          · exact one_ne_zero
        exact hslice_nz ⟨j.val - 3 * k.val, by omega⟩
      · exact hy j
    exact ⟨(bR18Back k y, y), ⟨⟨hslice_R6, hout⟩, hback_nz, hy⟩, rfl⟩

end Correspondences18

end Papers.arxiv_2601_18039
