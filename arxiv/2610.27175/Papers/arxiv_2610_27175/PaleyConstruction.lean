module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronan Egan, Ilias S. Kotsireas, Stephen
   London, Pádraig Ó Catháin, "Recent progress in the construction of Hadamard matrices",
   arXiv:2610.27175 (v1), https://arxiv.org/abs/2610.27175. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LegendreSymbol.PaleySeidel
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Paley Constructions of Hadamard and Conference Matrices

Formalization of the Jacobsthal matrix, skew Hadamard matrices, conference matrices, and Paley's
Type I and Type II constructions over finite fields of odd characteristic, verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Jacobsthal matrix**: `jacobsthalMatrix F` with entries $Q_{x,y} = \chi_F(y - x)$, its bridge
   `(jacobsthalMatrix F).map Int.cast = -(FiniteField.paleySeidelMatrix F)ᵀ`, and the
   odd-characteristic identities $\sum_z \chi_F(z)\chi_F(z + s) = -1$ ($s \neq 0$),
   $Q Q^{\mathsf{T}} = |F| I - J$, $Q J = J Q = 0$, and $Q^{\mathsf{T}} = \chi_F(-1) Q$.
2. **Skew Hadamard and conference matrices**: `IsSkewHadamard` ($H$ Hadamard with
   $H + H^{\mathsf{T}} = 2I$) and `IsConferenceMatrix` (zero diagonal, off-diagonal $\pm 1$,
   $C C^{\mathsf{T}} = (n - 1)I_n$), plus dual orthogonality $C^{\mathsf{T}} C = (n - 1)I_n$.
3. **Paley Type I & II constructions**: `paleyCoreMatrix F` ($S$ of order $|F| + 1$) is a
   conference matrix in odd characteristic; when $|F| \equiv 3 \pmod{4}$, $S$ is skew-symmetric and
   `paleyTypeIMatrix F` ($I + S$) is skew Hadamard of order $|F| + 1$; when $|F| \equiv 1 \pmod{4}$,
   $S$ is a symmetric conference matrix and `paleyTypeIIMatrix F` is Hadamard of order $2(|F| + 1)$.
4. **Concrete witnesses**: skew Hadamard matrices of orders $4$ (`ZMod 3`) and $8$ (`ZMod 7`),
   symmetric conference matrix of order $6$ and Hadamard matrix of order $12$ (`ZMod 5`), and
   sharpness separations on `ZMod 3`, `ZMod 5`, and `ZMod 2`.

## Main declarations

- `jacobsthalMatrix`, `jacobsthalMatrix_def`, `jacobsthalMatrix_apply`, `jacobsthalMatrix_diag`,
  `jacobsthalMatrix_map_intCast`, `sum_quadraticChar_mul_shift`, `jacobsthalMatrix_mul_transpose`,
  `jacobsthalMatrix_mul_allOnes`, `allOnes_mul_jacobsthalMatrix`, `jacobsthalMatrix_transpose`.
- `IsSkewHadamard`, `isSkewHadamard_def`, `isSkewHadamard_iff`, `IsSkewHadamard.isHadamard`,
  `IsSkewHadamard.diag_eq_one`, `IsSkewHadamard.offDiag_skew`.
- `IsConferenceMatrix`, `isConferenceMatrix_def`, `isConferenceMatrix_iff`,
  `IsConferenceMatrix.transpose_mul_self`.
- `paleyCoreMatrix`, `paleyTypeIMatrix`, `paleySignPlus`, `paleySignMinus`, `paleyTypeIIMatrix`,
  `paleyCoreMatrix_skew_of_card_mod_four_eq_three`, `paley_typeI_skew_hadamard`,
  `paleyCoreMatrix_symm_conference_of_card_mod_four_eq_one`, `paley_typeII_hadamard`.
- `isSkewHadamard_paleyTypeIMatrix_zmod_three`, `isSkewHadamard_paleyTypeIMatrix_zmod_seven`,
  `isConferenceMatrix_paleyCoreMatrix_zmod_five`, `isHadamard_paleyTypeIIMatrix_zmod_five`.

## Source correspondence

`surveyV1_Oct2026.tex` (`arXiv:2610.27175v1`):
- `\label{sec:optimisation}` (lines 156–165): `jacobsthalMatrix`, `IsSkewHadamard`,
  `IsConferenceMatrix`, and the Jacobsthal orthogonality/transpose identities.
- `\label{thm:paley}` (lines 166–178): `paleyCoreMatrix`, `paleyTypeIMatrix`, `paleySignPlus`,
  `paleySignMinus`, `paleyTypeIIMatrix`, `paleyCoreMatrix_skew_of_card_mod_four_eq_three`,
  `paley_typeI_skew_hadamard`, `paleyCoreMatrix_symm_conference_of_card_mod_four_eq_one`,
  `paley_typeII_hadamard`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_27175

open scoped Matrix Kronecker

/-! ### 1. The Jacobsthal Matrix -/

private lemma map_intCast_mul {l m k : Type*} [Fintype m]
    (A : Matrix l m ℤ) (B : Matrix m k ℤ) :
    (A * B).map (Int.cast : ℤ → ℝ) =
      A.map (Int.cast : ℤ → ℝ) * B.map (Int.cast : ℤ → ℝ) := by
  ext i j
  simp [Matrix.mul_apply]

private lemma allOnes_map_intCast {F : Type*} :
    (Matrix.of (fun _ _ ↦ (1 : ℤ)) : Matrix F F ℤ).map (Int.cast : ℤ → ℝ) =
      Matrix.of fun _ _ ↦ (1 : ℝ) := by
  ext; simp

section JacobsthalMatrix

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

variable (F) in
/-- The **Jacobsthal matrix** of a finite field `F`: the integer matrix `Q` indexed by `F` with
entries `Q x y = quadraticChar F (y - x)`. -/
def jacobsthalMatrix : Matrix F F ℤ :=
  Matrix.of fun x y ↦ quadraticChar F (y - x)

/-- Definitional expansion of `jacobsthalMatrix`. -/
theorem jacobsthalMatrix_def :
    jacobsthalMatrix F = Matrix.of fun x y ↦ quadraticChar F (y - x) := rfl

/-- Entrywise evaluation of `jacobsthalMatrix`. -/
@[simp, grind =]
theorem jacobsthalMatrix_apply (x y : F) :
    jacobsthalMatrix F x y = quadraticChar F (y - x) := rfl

/-- Every diagonal entry of `jacobsthalMatrix` vanishes. -/
theorem jacobsthalMatrix_diag (x : F) : jacobsthalMatrix F x x = 0 := by
  simp

/-- Every off-diagonal entry of `jacobsthalMatrix` equals `1` or `-1`. -/
theorem jacobsthalMatrix_apply_ne {x y : F} (hxy : x ≠ y) :
    jacobsthalMatrix F x y = 1 ∨ jacobsthalMatrix F x y = -1 := by
  rw [jacobsthalMatrix_apply]
  exact quadraticChar_dichotomy (sub_ne_zero.mpr hxy.symm)

/-- Real-cast bridge between `jacobsthalMatrix F` and `FiniteField.paleySeidelMatrix F`:
mapping entries to `ℝ` yields `-(FiniteField.paleySeidelMatrix F)ᵀ`. -/
theorem jacobsthalMatrix_map_intCast :
    (jacobsthalMatrix F).map (Int.cast : ℤ → ℝ) = -(FiniteField.paleySeidelMatrix F)ᵀ := by
  ext x y
  rw [Matrix.map_apply, Matrix.neg_apply, Matrix.transpose_apply, jacobsthalMatrix_apply,
    FiniteField.paleySeidelMatrix_apply, neg_neg]

/-- Real-cast bridge when `|F| ≡ 3 (mod 4)`: `(jacobsthalMatrix F).map Int.cast` coincides with
`FiniteField.paleySeidelMatrix F`. -/
theorem jacobsthalMatrix_map_intCast_of_card_mod_four_eq_three (hF : Fintype.card F % 4 = 3) :
    (jacobsthalMatrix F).map (Int.cast : ℤ → ℝ) = FiniteField.paleySeidelMatrix F := by
  rw [jacobsthalMatrix_map_intCast,
    FiniteField.paleySeidelMatrix_transpose_of_card_mod_four_eq_three hF, neg_neg]

/-- Shifted quadratic-character correlation in odd characteristic: for `s ≠ 0`,
`∑ z : F, quadraticChar F z * quadraticChar F (z + s) = -1`. -/
theorem sum_quadraticChar_mul_shift (hF : ringChar F ≠ 2) {s : F} (hs : s ≠ 0) :
    ∑ z : F, quadraticChar F z * quadraticChar F (z + s) = -1 := by
  have hreal := FiniteField.sum_quadraticChar_sub_mul_sub hF (x := (0 : F)) (y := -s)
    (by simpa [eq_comm] using hs)
  have hsq : quadraticChar F (-1) * quadraticChar F (-1) = 1 := by
    simpa only [pow_two] using quadraticChar_sq_one (neg_ne_zero.mpr (one_ne_zero' F))
  have hint :
      ∑ z : F, (quadraticChar F ((0 : F) - z) : ℝ) * (quadraticChar F (-s - z) : ℝ) =
        ∑ z : F, ((quadraticChar F z * quadraticChar F (z + s) : ℤ) : ℝ) := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [show (0 : F) - z = (-1 : F) * z by ring, show -s - z = (-1 : F) * (z + s) by ring,
      map_mul, map_mul]
    push_cast
    have hmul :
        quadraticChar F (-1) * quadraticChar F z *
            (quadraticChar F (-1) * quadraticChar F (z + s)) =
          quadraticChar F z * quadraticChar F (z + s) := by
      calc _ = (quadraticChar F (-1) * quadraticChar F (-1)) *
            (quadraticChar F z * quadraticChar F (z + s)) := by ring
        _ = quadraticChar F z * quadraticChar F (z + s) := by rw [hsq, one_mul]
    exact_mod_cast hmul
  rw [hint, ← Int.cast_sum] at hreal
  exact Int.cast_injective (by simpa only [Int.cast_neg, Int.cast_one] using hreal)

/-- Odd-characteristic Gram identity for the Jacobsthal matrix:
`jacobsthalMatrix F * (jacobsthalMatrix F)ᵀ = |F| • 1 - J`. -/
theorem jacobsthalMatrix_mul_transpose (hF : ringChar F ≠ 2) :
    jacobsthalMatrix F * (jacobsthalMatrix F)ᵀ =
      (Fintype.card F : ℤ) • (1 : Matrix F F ℤ) - Matrix.of fun _ _ ↦ 1 := by
  refine Matrix.map_injective (Int.cast_injective (α := ℝ)) ?_
  dsimp only
  rw [map_intCast_mul, Matrix.transpose_map, jacobsthalMatrix_map_intCast,
    Matrix.transpose_neg, neg_mul_neg, Matrix.transpose_transpose,
    FiniteField.paleySeidelMatrix_transpose_mul_self hF]
  ext x y
  simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.of_apply, smul_eq_mul]
  by_cases hxy : x = y <;> simp [hxy]

/-- Right multiplication of `jacobsthalMatrix F` by the all-ones matrix vanishes in odd
characteristic: `Q * J = 0`. -/
theorem jacobsthalMatrix_mul_allOnes (hF : ringChar F ≠ 2) :
    jacobsthalMatrix F * Matrix.of (fun _ _ ↦ (1 : ℤ)) = 0 := by
  refine Matrix.map_injective (Int.cast_injective (α := ℝ)) ?_
  dsimp only
  rw [map_intCast_mul, jacobsthalMatrix_map_intCast, allOnes_map_intCast, Matrix.neg_mul,
    show (FiniteField.paleySeidelMatrix F)ᵀ * Matrix.of (fun _ _ ↦ (1 : ℝ)) =
      (Matrix.of (fun _ _ ↦ (1 : ℝ)) * FiniteField.paleySeidelMatrix F)ᵀ by
      rw [Matrix.transpose_mul]; rfl,
    FiniteField.of_one_mul_paleySeidelMatrix hF, Matrix.transpose_zero, neg_zero]
  ext x y; simp

/-- Left multiplication of `jacobsthalMatrix F` by the all-ones matrix vanishes in odd
characteristic: `J * Q = 0`. -/
theorem allOnes_mul_jacobsthalMatrix (hF : ringChar F ≠ 2) :
    Matrix.of (fun _ _ ↦ (1 : ℤ)) * jacobsthalMatrix F = 0 := by
  refine Matrix.map_injective (Int.cast_injective (α := ℝ)) ?_
  dsimp only
  rw [map_intCast_mul, jacobsthalMatrix_map_intCast, allOnes_map_intCast, Matrix.mul_neg,
    show Matrix.of (fun _ _ ↦ (1 : ℝ)) * (FiniteField.paleySeidelMatrix F)ᵀ =
      (FiniteField.paleySeidelMatrix F * Matrix.of (fun _ _ ↦ (1 : ℝ)))ᵀ by
      rw [Matrix.transpose_mul]; rfl,
    FiniteField.paleySeidelMatrix_mul_of_one hF, Matrix.transpose_zero, neg_zero]
  ext x y; simp

/-- Every row sum of `jacobsthalMatrix F` vanishes in odd characteristic. -/
theorem sum_jacobsthalMatrix_row (hF : ringChar F ≠ 2) (x : F) :
    ∑ y : F, jacobsthalMatrix F x y = 0 := by
  have h := congrArg (fun M : Matrix F F ℤ ↦ M x (0 : F)) (jacobsthalMatrix_mul_allOnes hF)
  simpa only [Matrix.mul_apply, Matrix.of_apply, mul_one, Matrix.zero_apply] using h

/-- Every column sum of `jacobsthalMatrix F` vanishes in odd characteristic. -/
theorem sum_jacobsthalMatrix_col (hF : ringChar F ≠ 2) (y : F) :
    ∑ x : F, jacobsthalMatrix F x y = 0 := by
  have h := congrArg (fun M : Matrix F F ℤ ↦ M (0 : F) y) (allOnes_mul_jacobsthalMatrix hF)
  simpa only [Matrix.mul_apply, Matrix.of_apply, one_mul, Matrix.zero_apply] using h

/-- Transpose relation for the Jacobsthal matrix:
`(jacobsthalMatrix F)ᵀ = quadraticChar F (-1) • jacobsthalMatrix F`. -/
theorem jacobsthalMatrix_transpose :
    (jacobsthalMatrix F)ᵀ = quadraticChar F (-1) • jacobsthalMatrix F := by
  ext x y
  rw [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, jacobsthalMatrix_apply,
    jacobsthalMatrix_apply, show x - y = (-1 : F) * (y - x) by ring, map_mul]

end JacobsthalMatrix

/-! ### 2. Skew Hadamard Matrices and Conference Matrices -/

section MatrixPredicates

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A square integer matrix `H` is a **skew Hadamard matrix** if `H` is Hadamard and satisfies
`H + Hᵀ = 2 • 1`. -/
def IsSkewHadamard (H : Matrix n n ℤ) : Prop :=
  H.IsHadamard ∧ H + Hᵀ = 2 • (1 : Matrix n n ℤ)

/-- Definitional expansion of `IsSkewHadamard`. -/
theorem isSkewHadamard_def (H : Matrix n n ℤ) :
    IsSkewHadamard H = (H.IsHadamard ∧ H + Hᵀ = 2 • (1 : Matrix n n ℤ)) := rfl

/-- Characterization of `IsSkewHadamard`. -/
@[simp, grind =]
theorem isSkewHadamard_iff {H : Matrix n n ℤ} :
    IsSkewHadamard H ↔ H.IsHadamard ∧ H + Hᵀ = 2 • (1 : Matrix n n ℤ) := Iff.rfl

/-- A skew Hadamard matrix is a Hadamard matrix. -/
theorem IsSkewHadamard.isHadamard {H : Matrix n n ℤ} (hH : IsSkewHadamard H) : H.IsHadamard :=
  hH.1

/-- Every diagonal entry of a skew Hadamard matrix equals `1`. -/
theorem IsSkewHadamard.diag_eq_one {H : Matrix n n ℤ} (hH : IsSkewHadamard H) (i : n) :
    H i i = 1 := by
  have hdiag := congrArg (fun M : Matrix n n ℤ ↦ M i i) hH.2
  simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    ite_true, nsmul_eq_mul, Nat.cast_ofNat, mul_one] at hdiag
  omega

/-- Every off-diagonal entry of a skew Hadamard matrix satisfies `H i j = -H j i`. -/
theorem IsSkewHadamard.offDiag_skew {H : Matrix n n ℤ} (hH : IsSkewHadamard H) {i j : n}
    (hij : i ≠ j) : H i j = -H j i := by
  have hoff := congrArg (fun M : Matrix n n ℤ ↦ M i j) hH.2
  simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    hij, ite_false, smul_zero] at hoff
  omega

/-- A square integer matrix `C` of order `|n|` is a **conference matrix** if its diagonal is
zero, its off-diagonal entries lie in `{1, -1}`, and `C * Cᵀ = (|n| - 1) • 1`. -/
def IsConferenceMatrix (C : Matrix n n ℤ) : Prop :=
  (∀ i, C i i = 0) ∧ (∀ i j, i ≠ j → C i j = 1 ∨ C i j = -1) ∧
    C * Cᵀ = ((Fintype.card n : ℤ) - 1) • (1 : Matrix n n ℤ)

/-- Definitional expansion of `IsConferenceMatrix`. -/
theorem isConferenceMatrix_def (C : Matrix n n ℤ) :
    IsConferenceMatrix C =
      ((∀ i, C i i = 0) ∧ (∀ i j, i ≠ j → C i j = 1 ∨ C i j = -1) ∧
        C * Cᵀ = ((Fintype.card n : ℤ) - 1) • (1 : Matrix n n ℤ)) := rfl

/-- Characterization of `IsConferenceMatrix`. -/
@[simp, grind =]
theorem isConferenceMatrix_iff {C : Matrix n n ℤ} :
    IsConferenceMatrix C ↔
      (∀ i, C i i = 0) ∧ (∀ i j, i ≠ j → C i j = 1 ∨ C i j = -1) ∧
        C * Cᵀ = ((Fintype.card n : ℤ) - 1) • (1 : Matrix n n ℤ) := Iff.rfl

/-- For a conference matrix `C` of order `|n| ≥ 2`, the transpose product also satisfies
`Cᵀ * C = (|n| - 1) • 1`. -/
theorem IsConferenceMatrix.transpose_mul_self {C : Matrix n n ℤ} (hC : IsConferenceMatrix C)
    (hn : 2 ≤ Fintype.card n) :
    Cᵀ * C = ((Fintype.card n : ℤ) - 1) • (1 : Matrix n n ℤ) := by
  have hk_ne : ((Fintype.card n : ℤ) - 1) ≠ 0 := by omega
  have hmul : C * Cᵀ = ((Fintype.card n : ℤ) - 1) • (1 : Matrix n n ℤ) := hC.2.2
  have hdet : IsRegular (C.det * Cᵀ.det) := by
    have hd := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one] at hd
    rw [hd]
    exact (IsRegular.of_ne_zero hk_ne).pow _
  have hreg : IsLeftRegular C := (Matrix.isRegular_of_isLeftRegular_det hdet.of_mul_left.left).left
  exact hreg <| show C * (Cᵀ * C) = C * (((Fintype.card n : ℤ) - 1) • 1) by
    rw [← Matrix.mul_assoc, hmul, smul_mul_assoc, Matrix.one_mul, mul_smul_comm, Matrix.mul_one]

end MatrixPredicates

/-! ### 3. Paley Type I and Type II Constructions -/

section PaleySignMatrices

/-- The `2 × 2` symmetric sign matrix `[[1, 1], [1, -1]]` in the Paley Type II construction. -/
def paleySignPlus : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i.1 = 1 ∧ j.1 = 1 then -1 else 1

/-- Entrywise evaluation of `paleySignPlus`. -/
@[simp]
theorem paleySignPlus_apply (i j : Fin 2) :
    paleySignPlus i j = if i.1 = 1 ∧ j.1 = 1 then -1 else 1 := rfl

/-- The `2 × 2` symmetric sign matrix `[[1, -1], [-1, -1]]` in the Paley Type II construction. -/
def paleySignMinus : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then 1 else -1

/-- Entrywise evaluation of `paleySignMinus`. -/
@[simp]
theorem paleySignMinus_apply (i j : Fin 2) :
    paleySignMinus i j = if i.1 = 0 ∧ j.1 = 0 then 1 else -1 := rfl

private lemma paleySignPlus_transpose : paleySignPlusᵀ = paleySignPlus := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma paleySignMinus_transpose : paleySignMinusᵀ = paleySignMinus := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma paleySignPlus_mul_self :
    paleySignPlus * paleySignPlus = (2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma paleySignMinus_mul_self :
    paleySignMinus * paleySignMinus = (2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma paleySignPlus_mul_minus_add :
    paleySignPlus * paleySignMinus + paleySignMinus * paleySignPlus = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma paleySignPlus_mem (i j : Fin 2) :
    paleySignPlus i j = 1 ∨ paleySignPlus i j = -1 := by
  fin_cases i <;> fin_cases j <;> decide

private lemma paleySignMinus_mem (i j : Fin 2) :
    paleySignMinus i j = 1 ∨ paleySignMinus i j = -1 := by
  fin_cases i <;> fin_cases j <;> decide

end PaleySignMatrices

section PaleyConstructions

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

variable (F) in
/-- The bordered matrix `S = [[0, j], [χ(-1) jᵀ, Q]]` of order `|F| + 1` over a finite field `F`,
where `Q` is `jacobsthalMatrix F`. -/
def paleyCoreMatrix : Matrix (Unit ⊕ F) (Unit ⊕ F) ℤ :=
  Matrix.fromBlocks 0 (Matrix.of fun _ _ ↦ 1)
    (Matrix.of fun _ _ ↦ quadraticChar F (-1)) (jacobsthalMatrix F)

/-- Definitional expansion of `paleyCoreMatrix`. -/
theorem paleyCoreMatrix_def :
    paleyCoreMatrix F =
      Matrix.fromBlocks 0 (Matrix.of fun _ _ ↦ 1)
        (Matrix.of fun _ _ ↦ quadraticChar F (-1)) (jacobsthalMatrix F) := rfl

@[simp] private lemma paleyCoreMatrix_inl_inl (u v : Unit) :
    paleyCoreMatrix F (Sum.inl u) (Sum.inl v) = 0 := rfl

@[simp] private lemma paleyCoreMatrix_inl_inr (u : Unit) (y : F) :
    paleyCoreMatrix F (Sum.inl u) (Sum.inr y) = 1 := rfl

@[simp] private lemma paleyCoreMatrix_inr_inl (x : F) (v : Unit) :
    paleyCoreMatrix F (Sum.inr x) (Sum.inl v) = quadraticChar F (-1) := rfl

@[simp] private lemma paleyCoreMatrix_inr_inr (x y : F) :
    paleyCoreMatrix F (Sum.inr x) (Sum.inr y) = jacobsthalMatrix F x y := rfl

variable (F) in
/-- The **Paley Type I matrix** `1 + paleyCoreMatrix F` of order `|F| + 1`. -/
def paleyTypeIMatrix : Matrix (Unit ⊕ F) (Unit ⊕ F) ℤ :=
  1 + paleyCoreMatrix F

/-- Definitional expansion of `paleyTypeIMatrix`. -/
theorem paleyTypeIMatrix_def : paleyTypeIMatrix F = 1 + paleyCoreMatrix F := rfl

variable (F) in
/-- The **Paley Type II matrix**
`paleyCoreMatrix F ⊗ₖ paleySignPlus + 1 ⊗ₖ paleySignMinus` of order `2 * (|F| + 1)`. -/
def paleyTypeIIMatrix : Matrix ((Unit ⊕ F) × Fin 2) ((Unit ⊕ F) × Fin 2) ℤ :=
  paleyCoreMatrix F ⊗ₖ paleySignPlus + (1 : Matrix (Unit ⊕ F) (Unit ⊕ F) ℤ) ⊗ₖ paleySignMinus

/-- Definitional expansion of `paleyTypeIIMatrix`. -/
theorem paleyTypeIIMatrix_def :
    paleyTypeIIMatrix F =
      paleyCoreMatrix F ⊗ₖ paleySignPlus +
        (1 : Matrix (Unit ⊕ F) (Unit ⊕ F) ℤ) ⊗ₖ paleySignMinus := rfl

omit [DecidableEq F] in
private lemma ringChar_ne_two_of_card_mod_four_eq_three (hF : Fintype.card F % 4 = 3) :
    ringChar F ≠ 2 := by
  intro h2
  have heven : Fintype.card F % 2 = 0 := FiniteField.even_card_of_char_two h2
  omega

private lemma quadraticChar_neg_one_of_card_mod_four_eq_three (hF : Fintype.card F % 4 = 3) :
    quadraticChar F (-1) = -1 := by
  rw [quadraticChar_neg_one_iff_not_isSquare, FiniteField.isSquare_neg_one_iff, not_not]
  exact hF

private lemma quadraticChar_neg_one_of_card_mod_four_eq_one (hF : Fintype.card F % 4 = 1) :
    quadraticChar F (-1) = 1 :=
  (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr
    (FiniteField.isSquare_neg_one_iff.mpr (by omega))

private lemma paleyCoreMatrix_mul_transpose (hF : ringChar F ≠ 2) :
    paleyCoreMatrix F * (paleyCoreMatrix F)ᵀ =
      (Fintype.card F : ℤ) • (1 : Matrix (Unit ⊕ F) (Unit ⊕ F) ℤ) := by
  rw [paleyCoreMatrix_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  have h11 :
      (0 : Matrix Unit Unit ℤ) * 0ᵀ + Matrix.of (fun (_ : Unit) (_ : F) ↦ (1 : ℤ)) *
        (Matrix.of (fun (_ : Unit) (_ : F) ↦ (1 : ℤ)))ᵀ = (Fintype.card F : ℤ) • 1 := by
    ext ⟨⟩ ⟨⟩; simp [Matrix.mul_apply]
  have h12 :
      (0 : Matrix Unit Unit ℤ) * (Matrix.of (fun (_ : F) (_ : Unit) ↦ quadraticChar F (-1)))ᵀ +
        Matrix.of (fun (_ : Unit) (_ : F) ↦ (1 : ℤ)) * (jacobsthalMatrix F)ᵀ = 0 := by
    ext ⟨⟩ y
    simp only [Matrix.add_apply, Matrix.zero_mul, Matrix.zero_apply, zero_add, Matrix.mul_apply,
      Matrix.of_apply, one_mul, Matrix.transpose_apply]
    exact sum_jacobsthalMatrix_row hF y
  have h21 :
      Matrix.of (fun (_ : F) (_ : Unit) ↦ quadraticChar F (-1)) * (0 : Matrix Unit Unit ℤ)ᵀ +
        jacobsthalMatrix F * (Matrix.of (fun (_ : Unit) (_ : F) ↦ (1 : ℤ)))ᵀ = 0 := by
    ext x ⟨⟩
    simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_apply, zero_add,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, mul_one]
    exact sum_jacobsthalMatrix_row hF x
  have h22 :
      Matrix.of (fun (_ : F) (_ : Unit) ↦ quadraticChar F (-1)) *
          (Matrix.of (fun (_ : F) (_ : Unit) ↦ quadraticChar F (-1)))ᵀ +
        jacobsthalMatrix F * (jacobsthalMatrix F)ᵀ = (Fintype.card F : ℤ) • 1 := by
    have hsq : quadraticChar F (-1) * quadraticChar F (-1) = 1 := by
      simpa only [pow_two] using quadraticChar_sq_one (neg_ne_zero.mpr (one_ne_zero' F))
    have houter :
        Matrix.of (fun (_ : F) (_ : Unit) ↦ quadraticChar F (-1)) *
            (Matrix.of (fun (_ : F) (_ : Unit) ↦ quadraticChar F (-1)))ᵀ =
          Matrix.of (fun _ _ ↦ (1 : ℤ)) := by
      ext x y
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Fintype.sum_unique]
      exact hsq
    rw [houter, jacobsthalMatrix_mul_transpose hF, add_sub_cancel]
  rw [h11, h12, h21, h22, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]
  simp only [smul_zero]

/-- In odd characteristic, `paleyCoreMatrix F` is a conference matrix of order `|F| + 1`. -/
theorem isConferenceMatrix_paleyCoreMatrix (hF : ringChar F ≠ 2) :
    IsConferenceMatrix (paleyCoreMatrix F) := by
  refine ⟨fun i ↦ by rcases i with ⟨⟩ | x <;> simp, fun i j hij ↦ ?_, ?_⟩
  · rcases i with ⟨⟩ | x <;> rcases j with ⟨⟩ | y
    · exact (hij rfl).elim
    · exact Or.inl rfl
    · simpa only [paleyCoreMatrix_inr_inl] using
        quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero' F))
    · exact jacobsthalMatrix_apply_ne (fun h ↦ hij (congrArg Sum.inr h))
  · have hcard : ((Fintype.card (Unit ⊕ F) : ℤ) - 1) = (Fintype.card F : ℤ) := by
      rw [Fintype.card_sum, Fintype.card_unit]; omega
    rw [hcard]
    exact paleyCoreMatrix_mul_transpose hF

/-- When `|F| ≡ 3 (mod 4)`, `paleyCoreMatrix F` is skew-symmetric (`Sᵀ = -S`) and is a
conference matrix of order `|F| + 1`. -/
theorem paleyCoreMatrix_skew_of_card_mod_four_eq_three (hF : Fintype.card F % 4 = 3) :
    (paleyCoreMatrix F)ᵀ = -paleyCoreMatrix F ∧ IsConferenceMatrix (paleyCoreMatrix F) := by
  refine ⟨?_, isConferenceMatrix_paleyCoreMatrix (ringChar_ne_two_of_card_mod_four_eq_three hF)⟩
  rw [paleyCoreMatrix_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg,
    jacobsthalMatrix_transpose, quadraticChar_neg_one_of_card_mod_four_eq_three hF]
  ext i j; rcases i with ⟨⟩ | x <;> rcases j with ⟨⟩ | y <;> simp

/-- **Paley Type I construction**: if `|F| ≡ 3 (mod 4)`, then `paleyTypeIMatrix F` is a skew
Hadamard matrix of order `|F| + 1`. -/
theorem paley_typeI_skew_hadamard (hF : Fintype.card F % 4 = 3) :
    IsSkewHadamard (paleyTypeIMatrix F) := by
  obtain ⟨hskew, hconf⟩ := paleyCoreMatrix_skew_of_card_mod_four_eq_three hF
  have hadd : paleyTypeIMatrix F + (paleyTypeIMatrix F)ᵀ = 2 • (1 : Matrix _ _ ℤ) := by
    rw [paleyTypeIMatrix_def, Matrix.transpose_add, Matrix.transpose_one, hskew]
    ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, nsmul_eq_mul,
      Nat.cast_ofNat]
    ring
  refine ⟨Matrix.IsHadamard.of_mul_conjTranspose ?_ ?_ ?_, hadd⟩
  · intro i j
    rw [Unitary.mem_iff_eq_one_or_eq_neg_one, paleyTypeIMatrix_def, Matrix.add_apply]
    by_cases hij : i = j
    · subst hij; simp [hconf.1 i]
    · simp only [Matrix.one_apply, hij, ite_false, zero_add]; exact hconf.2.1 i j hij
  · rw [Matrix.conjTranspose_eq_transpose_of_trivial, paleyTypeIMatrix_def,
      Matrix.transpose_add, Matrix.transpose_one, hskew, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add, Matrix.mul_neg, Matrix.mul_neg, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one]
    have hSS : paleyCoreMatrix F * paleyCoreMatrix F =
        -(((Fintype.card (Unit ⊕ F) : ℤ) - 1) • (1 : Matrix (Unit ⊕ F) (Unit ⊕ F) ℤ)) := by
      have hc := hconf.2.2
      rw [hskew, Matrix.mul_neg] at hc
      exact neg_eq_iff_eq_neg.mp hc
    rw [hSS, neg_neg, sub_smul, one_smul]; abel
  · exact IsRegular.of_ne_zero (by simp [Fintype.card_sum]; omega)

/-- When `|F| ≡ 1 (mod 4)`, `paleyCoreMatrix F` is a symmetric conference matrix of order
`|F| + 1`. -/
theorem paleyCoreMatrix_symm_conference_of_card_mod_four_eq_one (hF : Fintype.card F % 4 = 1) :
    (paleyCoreMatrix F).IsSymm ∧ IsConferenceMatrix (paleyCoreMatrix F) := by
  refine ⟨?_, isConferenceMatrix_paleyCoreMatrix
    (FiniteField.ringChar_ne_two_of_card_mod_four_eq_one hF)⟩
  rw [Matrix.IsSymm, paleyCoreMatrix_def, Matrix.fromBlocks_transpose, jacobsthalMatrix_transpose,
    quadraticChar_neg_one_of_card_mod_four_eq_one hF, one_smul]
  ext i j; rcases i with ⟨⟩ | x <;> rcases j with ⟨⟩ | y <;> simp

/-- **Paley Type II construction**: if `|F| ≡ 1 (mod 4)`, then `paleyTypeIIMatrix F` is a
Hadamard matrix of order `2 * (|F| + 1)`. -/
theorem paley_typeII_hadamard (hF : Fintype.card F % 4 = 1) :
    (paleyTypeIIMatrix F).IsHadamard := by
  obtain ⟨hsymm, hconf⟩ := paleyCoreMatrix_symm_conference_of_card_mod_four_eq_one hF
  have hsymm_II : (paleyTypeIIMatrix F)ᵀ = paleyTypeIIMatrix F := by
    rw [paleyTypeIIMatrix_def, Matrix.transpose_add, ← Matrix.kroneckerMap_transpose,
      ← Matrix.kroneckerMap_transpose, hsymm.eq, Matrix.transpose_one,
      paleySignPlus_transpose, paleySignMinus_transpose]
  have hmul :
      paleyTypeIIMatrix F * (paleyTypeIIMatrix F)ᴴ =
        (Fintype.card ((Unit ⊕ F) × Fin 2) : ℤ) • 1 := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hsymm_II, paleyTypeIIMatrix_def,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, paleySignPlus_mul_self,
      paleySignMinus_mul_self]
    have hSS :
        paleyCoreMatrix F * paleyCoreMatrix F =
          ((Fintype.card (Unit ⊕ F) : ℤ) - 1) • (1 : Matrix (Unit ⊕ F) (Unit ⊕ F) ℤ) := by
      conv_rhs => rw [← hconf.2.2, hsymm.eq]
    rw [hSS, Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one, smul_smul]
    have hcross :
        paleyCoreMatrix F ⊗ₖ (paleySignPlus * paleySignMinus) +
          paleyCoreMatrix F ⊗ₖ (paleySignMinus * paleySignPlus) = 0 := by
      rw [← Matrix.kronecker_add, paleySignPlus_mul_minus_add, Matrix.kronecker_zero]
    calc
      (((Fintype.card (Unit ⊕ F) : ℤ) - 1) * 2) • (1 : Matrix ((Unit ⊕ F) × Fin 2) _ ℤ) +
          paleyCoreMatrix F ⊗ₖ (paleySignPlus * paleySignMinus) +
          (paleyCoreMatrix F ⊗ₖ (paleySignMinus * paleySignPlus) +
            (2 : ℤ) • (1 : Matrix ((Unit ⊕ F) × Fin 2) _ ℤ))
        = ((((Fintype.card (Unit ⊕ F) : ℤ) - 1) * 2) •
              (1 : Matrix ((Unit ⊕ F) × Fin 2) _ ℤ) +
            (2 : ℤ) • (1 : Matrix ((Unit ⊕ F) × Fin 2) _ ℤ)) +
            (paleyCoreMatrix F ⊗ₖ (paleySignPlus * paleySignMinus) +
              paleyCoreMatrix F ⊗ₖ (paleySignMinus * paleySignPlus)) := by abel
      _ = (Fintype.card ((Unit ⊕ F) × Fin 2) : ℤ) • 1 := by
          rw [← add_smul, hcross, add_zero, Fintype.card_prod, Fintype.card_fin]
          congr 1; push_cast; ring
  refine ⟨?_, hmul, ?_⟩
  · rintro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    rw [Unitary.mem_iff_eq_one_or_eq_neg_one, paleyTypeIIMatrix_def, Matrix.add_apply,
      Matrix.kronecker_apply, Matrix.kronecker_apply]
    by_cases hij : i₁ = j₁
    · subst hij
      simp only [hconf.1 i₁, zero_mul, Matrix.one_apply_eq, one_mul, zero_add]
      exact paleySignMinus_mem i₂ j₂
    · simp only [Matrix.one_apply_ne hij, zero_mul, add_zero]
      rcases hconf.2.1 i₁ j₁ hij with hS | hS <;> rcases paleySignPlus_mem i₂ j₂ with hA | hA <;>
        · rw [hS, hA]; decide
  · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hsymm_II] using hmul

end PaleyConstructions

/-! ### 4. Concrete `[Nontrivial]` and Sharpness Witnesses -/

section Witnesses

/-- Concrete witness on `ZMod 3`: `paleyTypeIMatrix (ZMod 3)` is a skew Hadamard matrix of
order `4`. -/
theorem isSkewHadamard_paleyTypeIMatrix_zmod_three :
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    IsSkewHadamard (paleyTypeIMatrix (ZMod 3)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact paley_typeI_skew_hadamard (F := ZMod 3) (by simp)

/-- Concrete witness on `ZMod 7`: `paleyTypeIMatrix (ZMod 7)` is a skew Hadamard matrix of
order `8`. -/
theorem isSkewHadamard_paleyTypeIMatrix_zmod_seven :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    IsSkewHadamard (paleyTypeIMatrix (ZMod 7)) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact paley_typeI_skew_hadamard (F := ZMod 7) (by simp)

/-- Concrete witness on `ZMod 5`: `paleyCoreMatrix (ZMod 5)` is symmetric. -/
theorem isSymm_paleyCoreMatrix_zmod_five :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    (paleyCoreMatrix (ZMod 5)).IsSymm := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact (paleyCoreMatrix_symm_conference_of_card_mod_four_eq_one (F := ZMod 5) (by simp)).1

/-- Concrete witness on `ZMod 5`: `paleyCoreMatrix (ZMod 5)` is a conference matrix of order `6`. -/
theorem isConferenceMatrix_paleyCoreMatrix_zmod_five :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    IsConferenceMatrix (paleyCoreMatrix (ZMod 5)) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact (paleyCoreMatrix_symm_conference_of_card_mod_four_eq_one (F := ZMod 5) (by simp)).2

/-- Concrete witness on `ZMod 5`: `paleyTypeIIMatrix (ZMod 5)` is a Hadamard matrix of order
`12`. -/
theorem isHadamard_paleyTypeIIMatrix_zmod_five :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    (paleyTypeIIMatrix (ZMod 5)).IsHadamard := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact paley_typeII_hadamard (F := ZMod 5) (by simp)

/-- Verification of the concrete witness matrix orders (`4`, `8`, `6`, and `12`). -/
theorem paley_witness_orders :
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    IsSkewHadamard (paleyTypeIMatrix (ZMod 3)) ∧ Fintype.card (Unit ⊕ ZMod 3) = 4 ∧
      IsSkewHadamard (paleyTypeIMatrix (ZMod 7)) ∧ Fintype.card (Unit ⊕ ZMod 7) = 8 ∧
      (paleyCoreMatrix (ZMod 5)).IsSymm ∧ IsConferenceMatrix (paleyCoreMatrix (ZMod 5)) ∧
      Fintype.card (Unit ⊕ ZMod 5) = 6 ∧
      (paleyTypeIIMatrix (ZMod 5)).IsHadamard ∧
      Fintype.card ((Unit ⊕ ZMod 5) × Fin 2) = 12 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact ⟨isSkewHadamard_paleyTypeIMatrix_zmod_three, by simp,
    isSkewHadamard_paleyTypeIMatrix_zmod_seven, by simp, isSymm_paleyCoreMatrix_zmod_five,
    isConferenceMatrix_paleyCoreMatrix_zmod_five, by simp,
    isHadamard_paleyTypeIIMatrix_zmod_five, by simp⟩

/-- Sharpness witness on `ZMod 3` (`|F| ≡ 3 (mod 4)`): `paleyCoreMatrix (ZMod 3)` is not
symmetric. -/
theorem not_isSymm_paleyCoreMatrix_zmod_three :
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    ¬ (paleyCoreMatrix (ZMod 3)).IsSymm := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  dsimp only
  intro hsymm
  have h10 := hsymm.apply (Sum.inl ()) (Sum.inr (0 : ZMod 3))
  simp only [paleyCoreMatrix_inr_inl, paleyCoreMatrix_inl_inr] at h10
  have hneg : quadraticChar (ZMod 3) (-1) = -1 :=
    quadraticChar_neg_one_of_card_mod_four_eq_three (F := ZMod 3) (by simp)
  omega

/-- Sharpness witness on `ZMod 5` (`|F| ≡ 1 (mod 4)`): `paleyTypeIMatrix (ZMod 5)` is not a
skew Hadamard matrix. -/
theorem not_isSkewHadamard_paleyTypeIMatrix_zmod_five :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    ¬ IsSkewHadamard (paleyTypeIMatrix (ZMod 5)) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  dsimp only
  intro hskew
  have hoff := hskew.offDiag_skew (i := Sum.inl ()) (j := Sum.inr (0 : ZMod 5)) (by simp)
  have hpos : quadraticChar (ZMod 5) (-1) = 1 :=
    quadraticChar_neg_one_of_card_mod_four_eq_one (F := ZMod 5) (by simp)
  simp only [paleyTypeIMatrix_def, Matrix.add_apply, Matrix.one_apply, paleyCoreMatrix_inl_inr,
    paleyCoreMatrix_inr_inl, hpos] at hoff
  norm_num at hoff

/-- Sharpness witness in characteristic `2` (`ZMod 2`): `paleyCoreMatrix (ZMod 2)` is not a
conference matrix. -/
theorem not_isConferenceMatrix_paleyCoreMatrix_zmod_two :
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    ¬ IsConferenceMatrix (paleyCoreMatrix (ZMod 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  dsimp only
  intro hconf
  have h01 := congrArg (fun M : Matrix (Unit ⊕ ZMod 2) (Unit ⊕ ZMod 2) ℤ ↦
    M (Sum.inl ()) (Sum.inr (0 : ZMod 2))) hconf.2.2
  have hsum :
      ((paleyCoreMatrix (ZMod 2) * (paleyCoreMatrix (ZMod 2))ᵀ)
        (Sum.inl ()) (Sum.inr (0 : ZMod 2))) = 1 := by
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_eq_add (0 : ZMod 2)
      (1 : ZMod 2) zero_ne_one fun a ⟨ha0, ha1⟩ ↦ by
        fin_cases a
        · exact (ha0 rfl).elim
        · exact (ha1 rfl).elim]
    simp [show (1 : ZMod 2) - 0 = 1 by rfl]
  simp only [hsum, Matrix.smul_apply, Matrix.one_apply, reduceCtorEq, ite_false, smul_zero] at h01
  omega

end Witnesses

end Papers.arxiv_2610_27175
