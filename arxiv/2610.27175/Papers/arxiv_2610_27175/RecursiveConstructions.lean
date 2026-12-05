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

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2610_27175.ComplementarySequences
public import Papers.arxiv_2610_27175.GroupDevelopedAndGS
public import Papers.arxiv_2610_27175.HadamardDeterminant

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recursive Constructions: Cooper–Wallis, Seberry–Yamada, Turyn BH(n,4), and Modular Hadamard

Formalization of the recursive Hadamard matrix constructions in Sections 4 and 5 of
`surveyV1_Oct2026.tex` (`arXiv:2610.27175v1`), proved under
standard Lean axioms:

1. **Cooper–Wallis construction** (`\label{tab:ingredients}`, lines
   655–660): combining `T`-matrices `(T₁, T₂, T₃, T₄)` of order `t` with Williamson matrices
   `(A, B, C, D)` of order `w` into four `{±1}`-blocks `cooperWallisBlocks` over `Fin t × Fin w`
   whose Goethals–Seidel array is a Hadamard matrix of order `4tw`
   (`isHadamard_cooperWallis_williamson`).
2. **Seberry–Yamada product theorem** (`\label{tab:constructions}`, lines 820–825): combining
   `T`-matrices of order `t` with a `4 × 4` array `N` of `s × s` circulants forming a Hadamard
   matrix of order `4s` (`IsCirculantBlockHadamard`) via `A_j = ∑_k T_k ⊗ N_{kj}` to produce a
   Hadamard matrix of order `4st` (`isHadamard_seberryYamada`).
3. **Turyn's `BH(n, 4) → H(2n)` morphism** (Section 5.3, line 985): decomposing any Butson
   Hadamard matrix `H ∈ BH(n, 4)` into real and imaginary ternary parts `H = A + i B` and forming
   `[[A + B, A - B], [-A + B, A + B]]` (`bh4ToRealMatrix`, `isHadamard_bh4ToRealMatrix`).
4. **`m`-Modular Hadamard matrices** (Section 5.4, lines 1020–1027): `IsModularHadamard`, the
   entry-bound theorem `IsModularHadamard.isHadamard_of_card_lt` (`n < m → IsHadamard`), and the
   equivalence `hadamardConjecture_iff_infinitely_many_modular` between the Hadamard conjecture
   and the `m`-modular Hadamard conjecture holding for infinitely many `m`.

## Main declarations

- `cooperWallisBlocks`, `cooperWallisBlocks_mem_pm_one`, `cooperWallisBlocks_sum_mul_transpose`,
  `isHadamard_cooperWallis_williamson`.
- `IsCirculantBlockHadamard`, `seberryYamadaBlocks`, `seberryYamadaBlocks_groupDev`,
  `seberryYamadaBlocks_mem_pm_one`, `seberryYamadaBlocks_sum_mul_transpose`,
  `isHadamard_seberryYamada`.
- `bh4RealPart`, `bh4ImagPart`, `bh4ToRealMatrix`, `isHadamard_bh4ToRealMatrix`.
- `IsModularHadamard`, `IsModularHadamard.of_isHadamard`,
  `IsModularHadamard.isHadamard_of_card_lt`, `MModularHadamardConjecture`, `HadamardConjecture`,
  `hadamardConjecture_iff_infinitely_many_modular`.

## Source correspondence

`surveyV1_Oct2026.tex` (`arXiv:2610.27175v1`):
- Cooper–Wallis theorem (lines 655–660, Table 4 `\label{tab:constructions}`):
  `cooperWallisBlocks`, `isHadamard_cooperWallis_williamson`.
- Seberry–Yamada product theorem (lines 820–825, citing `[SeberryYamada1990, Theorem 4]`):
  `IsCirculantBlockHadamard`, `seberryYamadaBlocks`, `isHadamard_seberryYamada`.
- Turyn's `BH(n, 4) → H(2n)` construction (line 985, citing `[Turyn]`):
  `bh4ToRealMatrix`, `isHadamard_bh4ToRealMatrix`.
- `m`-Modular Hadamard matrices & conjecture equivalence (lines 1020–1027, citing
  `[MarreroButson72, MarreroButson73]`): `IsModularHadamard`,
  `IsModularHadamard.isHadamard_of_card_lt`, `hadamardConjecture_iff_infinitely_many_modular`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_27175

open scoped Matrix Kronecker

private lemma isHadamard_int_of_pm_mul_kronecker {m : Type*} [Fintype m] [DecidableEq m]
    {H : Matrix m m ℤ} (hpm : ∀ i j, H i j = 1 ∨ H i j = -1)
    (hmul : H * Hᵀ = (Fintype.card m : ℤ) • (1 : Matrix m m ℤ)) : H.IsHadamard := by
  have hmem : ∀ i j, H i j ∈ unitary ℤ :=
    fun i j ↦ Unitary.mem_iff_eq_one_or_eq_neg_one.mpr (hpm i j)
  have hmul' : H * Hᴴ = (Fintype.card m : ℤ) • (1 : Matrix m m ℤ) := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hmul
  rcases Nat.eq_zero_or_pos (Fintype.card m) with hc | hc
  · exact ⟨hmem, hmul', by ext i; exact (Fintype.card_eq_zero_iff.mp hc).elim i⟩
  · exact Matrix.IsHadamard.of_mul_conjTranspose hmem hmul'
      (IsRegular.of_ne_zero (by exact_mod_cast hc.ne'))

private lemma kronecker_circulant_isGroupDev {t w : ℕ}
    {T : Matrix (Fin t) (Fin t) ℤ} {W : Matrix (Fin w) (Fin w) ℤ}
    (hT : IsCirculant T) (hW : IsCirculant W) :
    IsGroupDev (T ⊗ₖ W) := by
  rcases hT.isGroupDev with ⟨ft, rfl⟩
  rcases hW.isGroupDev with ⟨fw, rfl⟩
  refine ⟨fun p ↦ ft p.1 * fw p.2, ?_⟩
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp [Matrix.kroneckerMap_apply, groupDevMatrix_apply]

private lemma groupDev_add {G R : Type*} [Sub G] [Add R] {M N : Matrix G G R}
    (hM : IsGroupDev M) (hN : IsGroupDev N) : IsGroupDev (M + N) := by
  rcases hM with ⟨f, rfl⟩; rcases hN with ⟨g, rfl⟩
  exact ⟨fun x ↦ f x + g x, by ext x y; simp [groupDevMatrix_apply]⟩

private lemma groupDev_sub {G R : Type*} [Sub G] [Sub R] {M N : Matrix G G R}
    (hM : IsGroupDev M) (hN : IsGroupDev N) : IsGroupDev (M - N) := by
  rcases hM with ⟨f, rfl⟩; rcases hN with ⟨g, rfl⟩
  exact ⟨fun x ↦ f x - g x, by ext x y; simp [groupDevMatrix_apply]⟩

private lemma groupDev_neg {G R : Type*} [Sub G] [Neg R] {M : Matrix G G R}
    (hM : IsGroupDev M) : IsGroupDev (-M) := by
  rcases hM with ⟨f, rfl⟩
  exact ⟨fun x ↦ -f x, by ext x y; simp [groupDevMatrix_apply]⟩

private lemma kronecker_transpose_int {l m n p : Type*} (A : Matrix l m ℤ) (B : Matrix n p ℤ) :
    (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ := by ext; rfl

private lemma neg_kronecker_int {l m n p : Type*} (A : Matrix l m ℤ) (B : Matrix n p ℤ) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by ext; simp

/-! ### 1. Cooper–Wallis Construction (`H(4tw)` from `T`-Matrices and Williamson Matrices) -/

section CooperWallis

/-- The four `tw × tw` Cooper–Wallis blocks built from `T`-matrices `(T₁, T₂, T₃, T₄)` of order
`t` and matrices `(A, B, C, D)` of order `w`. -/
def cooperWallisBlocks {t w : ℕ} (T₁ T₂ T₃ T₄ : Matrix (Fin t) (Fin t) ℤ)
    (A B C D : Matrix (Fin w) (Fin w) ℤ) :
    Matrix (Fin t × Fin w) (Fin t × Fin w) ℤ ×
    Matrix (Fin t × Fin w) (Fin t × Fin w) ℤ ×
    Matrix (Fin t × Fin w) (Fin t × Fin w) ℤ ×
    Matrix (Fin t × Fin w) (Fin t × Fin w) ℤ :=
  ( T₁ ⊗ₖ A + T₂ ⊗ₖ B + T₃ ⊗ₖ C + T₄ ⊗ₖ D,
   -T₁ ⊗ₖ B + T₂ ⊗ₖ A + T₃ ⊗ₖ D - T₄ ⊗ₖ C,
   -T₁ ⊗ₖ C - T₂ ⊗ₖ D + T₃ ⊗ₖ A + T₄ ⊗ₖ B,
   -T₁ ⊗ₖ D + T₂ ⊗ₖ C - T₃ ⊗ₖ B + T₄ ⊗ₖ A )

/-- Every entry of the four Cooper–Wallis blocks lies in `{±1}` when `(T₁, T₂, T₃, T₄)` are
`T`-matrices and `A, B, C, D` have entries in `{±1}`. -/
theorem cooperWallisBlocks_mem_pm_one {t w : ℕ}
    {T₁ T₂ T₃ T₄ : Matrix (Fin t) (Fin t) ℤ}
    (hT : IsTMatrices t T₁ T₂ T₃ T₄)
    {A B C D : Matrix (Fin w) (Fin w) ℤ}
    (hA : ∀ i j, A i j = 1 ∨ A i j = -1) (hB : ∀ i j, B i j = 1 ∨ B i j = -1)
    (hC : ∀ i j, C i j = 1 ∨ C i j = -1) (hD : ∀ i j, D i j = 1 ∨ D i j = -1) :
    let M := cooperWallisBlocks T₁ T₂ T₃ T₄ A B C D
    (∀ p q, M.1 p q = 1 ∨ M.1 p q = -1) ∧
    (∀ p q, M.2.1 p q = 1 ∨ M.2.1 p q = -1) ∧
    (∀ p q, M.2.2.1 p q = 1 ∨ M.2.2.1 p q = -1) ∧
    (∀ p q, M.2.2.2 p q = 1 ∨ M.2.2.2 p q = -1) := by
  have hcase : ∀ i₁ i₂ : Fin t,
      ((T₁ i₁ i₂ = 1 ∨ T₁ i₁ i₂ = -1) ∧ T₂ i₁ i₂ = 0 ∧ T₃ i₁ i₂ = 0 ∧ T₄ i₁ i₂ = 0) ∨
      (T₁ i₁ i₂ = 0 ∧ (T₂ i₁ i₂ = 1 ∨ T₂ i₁ i₂ = -1) ∧ T₃ i₁ i₂ = 0 ∧ T₄ i₁ i₂ = 0) ∨
      (T₁ i₁ i₂ = 0 ∧ T₂ i₁ i₂ = 0 ∧ (T₃ i₁ i₂ = 1 ∨ T₃ i₁ i₂ = -1) ∧ T₄ i₁ i₂ = 0) ∨
      (T₁ i₁ i₂ = 0 ∧ T₂ i₁ i₂ = 0 ∧ T₃ i₁ i₂ = 0 ∧ (T₄ i₁ i₂ = 1 ∨ T₄ i₁ i₂ = -1)) := by
    intro i₁ i₂
    have habs := hT.abs_sum_eq_one i₁ i₂
    rcases hT.2.1 i₁ i₂ with h1 | h1 | h1 <;>
    rcases hT.2.2.1 i₁ i₂ with h2 | h2 | h2 <;>
    rcases hT.2.2.2.1 i₁ i₂ with h3 | h3 | h3 <;>
    rcases hT.2.2.2.2.1 i₁ i₂ with h4 | h4 | h4 <;>
    simp [h1, h2, h3, h4] at habs ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [cooperWallisBlocks, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.kroneckerMap_apply]
    rcases hcase i₁ i₂ with ⟨h1 | h1, h2, h3, h4⟩ | ⟨h1, h2 | h2, h3, h4⟩ |
        ⟨h1, h2, h3 | h3, h4⟩ | ⟨h1, h2, h3, h4 | h4⟩
    all_goals
      simp only [h1, h2, h3, h4, one_mul, neg_one_mul, zero_mul, neg_zero, add_zero, zero_add,
        sub_zero, zero_sub, neg_neg]
      first
      | exact hA j₁ j₂ | exact hB j₁ j₂ | exact hC j₁ j₂ | exact hD j₁ j₂
      | (rcases hA j₁ j₂ with h | h <;> simp [h] <;> done)
      | (rcases hB j₁ j₂ with h | h <;> simp [h] <;> done)
      | (rcases hC j₁ j₂ with h | h <;> simp [h] <;> done)
      | (rcases hD j₁ j₂ with h | h <;> simp [h])

/-- The four Cooper–Wallis blocks satisfy `M₁ M₁ᵀ + M₂ M₂ᵀ + M₃ M₃ᵀ + M₄ M₄ᵀ = 4tw I_{tw}`
whenever `(T₁, T₂, T₃, T₄)` are `T`-matrices and `(A, B, C, D)` are Williamson-type matrices. -/
theorem cooperWallisBlocks_sum_mul_transpose {t w : ℕ}
    {T₁ T₂ T₃ T₄ : Matrix (Fin t) (Fin t) ℤ}
    (hT : IsTMatrices t T₁ T₂ T₃ T₄)
    {A B C D : Matrix (Fin w) (Fin w) ℤ}
    (hW : IsWilliamsonType A B C D) :
    let M := cooperWallisBlocks T₁ T₂ T₃ T₄ A B C D
    M.1 * M.1ᵀ + M.2.1 * M.2.1ᵀ + M.2.2.1 * M.2.2.1ᵀ + M.2.2.2 * M.2.2.2ᵀ =
      (4 * (t * w) : ℤ) • (1 : Matrix (Fin t × Fin w) (Fin t × Fin w) ℤ) := by
  have hTsum := hT.2.2.2.2.2.2
  rcases hW with ⟨_, _, _, _, hAB, hAC, hAD, hBC, hBD, hCD, hWsum⟩
  simp only [Fintype.card_fin] at hWsum
  dsimp [cooperWallisBlocks]
  simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_neg,
    kronecker_transpose_int,
    Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_kronecker_mul,
    hAB, hAC, hAD, hBC, hBD, hCD]
  have hdiag :
      (T₁ * T₁ᵀ) ⊗ₖ (A * Aᵀ) + (T₂ * T₂ᵀ) ⊗ₖ (B * Bᵀ) +
        (T₃ * T₃ᵀ) ⊗ₖ (C * Cᵀ) + (T₄ * T₄ᵀ) ⊗ₖ (D * Dᵀ) +
      ((T₁ * T₁ᵀ) ⊗ₖ (B * Bᵀ) + (T₂ * T₂ᵀ) ⊗ₖ (A * Aᵀ) +
        (T₃ * T₃ᵀ) ⊗ₖ (D * Dᵀ) + (T₄ * T₄ᵀ) ⊗ₖ (C * Cᵀ)) +
      ((T₁ * T₁ᵀ) ⊗ₖ (C * Cᵀ) + (T₂ * T₂ᵀ) ⊗ₖ (D * Dᵀ) +
        (T₃ * T₃ᵀ) ⊗ₖ (A * Aᵀ) + (T₄ * T₄ᵀ) ⊗ₖ (B * Bᵀ)) +
      ((T₁ * T₁ᵀ) ⊗ₖ (D * Dᵀ) + (T₂ * T₂ᵀ) ⊗ₖ (C * Cᵀ) +
        (T₃ * T₃ᵀ) ⊗ₖ (B * Bᵀ) + (T₄ * T₄ᵀ) ⊗ₖ (A * Aᵀ)) =
      (4 * (t * w) : ℤ) • (1 : Matrix (Fin t × Fin w) (Fin t × Fin w) ℤ) := by
    calc _ = (T₁ * T₁ᵀ) ⊗ₖ (A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ) +
            (T₂ * T₂ᵀ) ⊗ₖ (A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ) +
            (T₃ * T₃ᵀ) ⊗ₖ (A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ) +
            (T₄ * T₄ᵀ) ⊗ₖ (A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ) := by
          simp only [Matrix.kronecker_add]; abel
      _ = (T₁ * T₁ᵀ + T₂ * T₂ᵀ + T₃ * T₃ᵀ + T₄ * T₄ᵀ) ⊗ₖ
            (A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ) := by
          simp only [Matrix.add_kronecker]
      _ = ((t : ℤ) • (1 : Matrix (Fin t) (Fin t) ℤ)) ⊗ₖ
            ((4 * (w : ℤ)) • (1 : Matrix (Fin w) (Fin w) ℤ)) := by
          rw [hTsum, hWsum]
      _ = (4 * (t * w) : ℤ) • (1 : Matrix (Fin t × Fin w) (Fin t × Fin w) ℤ) := by
          rw [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one, smul_smul]
          congr 1; ring
  calc _ = (T₁ * T₁ᵀ) ⊗ₖ (A * Aᵀ) + (T₂ * T₂ᵀ) ⊗ₖ (B * Bᵀ) +
          (T₃ * T₃ᵀ) ⊗ₖ (C * Cᵀ) + (T₄ * T₄ᵀ) ⊗ₖ (D * Dᵀ) +
        ((T₁ * T₁ᵀ) ⊗ₖ (B * Bᵀ) + (T₂ * T₂ᵀ) ⊗ₖ (A * Aᵀ) +
          (T₃ * T₃ᵀ) ⊗ₖ (D * Dᵀ) + (T₄ * T₄ᵀ) ⊗ₖ (C * Cᵀ)) +
        ((T₁ * T₁ᵀ) ⊗ₖ (C * Cᵀ) + (T₂ * T₂ᵀ) ⊗ₖ (D * Dᵀ) +
          (T₃ * T₃ᵀ) ⊗ₖ (A * Aᵀ) + (T₄ * T₄ᵀ) ⊗ₖ (B * Bᵀ)) +
        ((T₁ * T₁ᵀ) ⊗ₖ (D * Dᵀ) + (T₂ * T₂ᵀ) ⊗ₖ (C * Cᵀ) +
          (T₃ * T₃ᵀ) ⊗ₖ (B * Bᵀ) + (T₄ * T₄ᵀ) ⊗ₖ (A * Aᵀ)) := by abel
    _ = (4 * (t * w) : ℤ) • (1 : Matrix (Fin t × Fin w) (Fin t × Fin w) ℤ) := hdiag

/-- **Cooper–Wallis theorem** (`\label{tab:constructions}`, lines 655–660): combining
`T`-matrices `(T₁, T₂, T₃, T₄)` of order `t` with Williamson matrices `(A, B, C, D)` of order `w`
in the Goethals–Seidel array over `Fin t × Fin w` yields a Hadamard matrix of order `4tw`. -/
theorem isHadamard_cooperWallis_williamson {t w : ℕ} [NeZero t] [NeZero w]
    {T₁ T₂ T₃ T₄ : Matrix (Fin t) (Fin t) ℤ}
    (hT : IsTMatrices t T₁ T₂ T₃ T₄)
    {A B C D : Matrix (Fin w) (Fin w) ℤ}
    (hW : IsWilliamson w A B C D) :
    let M := cooperWallisBlocks T₁ T₂ T₃ T₄ A B C D
    (goethalsSeidelArray M.1 M.2.1 M.2.2.1 M.2.2.2 (negPermMatrix (Fin t × Fin w))).IsHadamard := by
  intro M
  obtain ⟨v₁, v₂, v₃, v₄, hT1, hT2, hT3, hT4⟩ := hT.1
  have hc1 : IsCirculant T₁ := ⟨v₁, hT1⟩
  have hc2 : IsCirculant T₂ := ⟨v₂, hT2⟩
  have hc3 : IsCirculant T₃ := ⟨v₃, hT3⟩
  have hc4 : IsCirculant T₄ := ⟨v₄, hT4⟩
  rcases hW with ⟨hcA, hcB, hcC, hcD, hsymA, hsymB, hsymC, hsymD, hW'⟩
  have hWfull : IsWilliamson w A B C D :=
    ⟨hcA, hcB, hcC, hcD, hsymA, hsymB, hsymC, hsymD, hW'⟩
  have hWT : IsWilliamsonType A B C D := hWfull.isWilliamsonType
  have hpm := cooperWallisBlocks_mem_pm_one hT hWT.1 hWT.2.1 hWT.2.2.1 hWT.2.2.2.1
  have hsum := cooperWallisBlocks_sum_mul_transpose hT hWT
  have hg1 : IsGroupDev M.1 :=
    groupDev_add
      (groupDev_add
        (groupDev_add (kronecker_circulant_isGroupDev hc1 hcA)
          (kronecker_circulant_isGroupDev hc2 hcB))
        (kronecker_circulant_isGroupDev hc3 hcC))
      (kronecker_circulant_isGroupDev hc4 hcD)
  have hg2 : IsGroupDev M.2.1 :=
    groupDev_sub
      (groupDev_add
        (groupDev_add (groupDev_neg (kronecker_circulant_isGroupDev hc1 hcB))
          (kronecker_circulant_isGroupDev hc2 hcA))
        (kronecker_circulant_isGroupDev hc3 hcD))
      (kronecker_circulant_isGroupDev hc4 hcC)
  have hg3 : IsGroupDev M.2.2.1 :=
    groupDev_add
      (groupDev_add
        (groupDev_sub (groupDev_neg (kronecker_circulant_isGroupDev hc1 hcC))
          (kronecker_circulant_isGroupDev hc2 hcD))
        (kronecker_circulant_isGroupDev hc3 hcA))
      (kronecker_circulant_isGroupDev hc4 hcB)
  have hg4 : IsGroupDev M.2.2.2 :=
    groupDev_add
      (groupDev_sub
        (groupDev_add (groupDev_neg (kronecker_circulant_isGroupDev hc1 hcD))
          (kronecker_circulant_isGroupDev hc2 hcC))
        (kronecker_circulant_isGroupDev hc3 hcB))
      (kronecker_circulant_isGroupDev hc4 hcA)
  refine isHadamard_goethalsSeidelArray_groupDev hg1 hg2 hg3 hg4
    hpm.1 hpm.2.1 hpm.2.2.1 hpm.2.2.2 ?_
  simpa [Fintype.card_prod, Fintype.card_fin] using hsum

end CooperWallis

/-! ### 2. Seberry–Yamada Product Theorem (`H(4st)` from `T`-Matrices and Circulant Blocks) -/

section SeberryYamada

/-- A `4 × 4` block Hadamard matrix of order `4s` whose 16 blocks `N k j` are `s × s` circulant
matrices (`[SeberryYamada1990, Theorem 4]`, Section 4, lines 820–825). -/
def IsCirculantBlockHadamard (s : ℕ) (N : Fin 4 → Fin 4 → Matrix (Fin s) (Fin s) ℤ) : Prop :=
  (∀ k j, IsCirculant (N k j)) ∧ (block4x4 N).IsHadamard

/-- The four `ts × ts` Seberry–Yamada blocks `A_j = ∑_{k=0}^3 T_k ⊗ N_{k,j}`. -/
def seberryYamadaBlocks {t s : ℕ} (T₁ T₂ T₃ T₄ : Matrix (Fin t) (Fin t) ℤ)
    (N : Fin 4 → Fin 4 → Matrix (Fin s) (Fin s) ℤ) (j : Fin 4) :
    Matrix (Fin t × Fin s) (Fin t × Fin s) ℤ :=
  T₁ ⊗ₖ N 0 j + T₂ ⊗ₖ N 1 j + T₃ ⊗ₖ N 2 j + T₄ ⊗ₖ N 3 j

/-- Each Seberry–Yamada block `A_j` is group-developed over `Fin t × Fin s`. -/
theorem seberryYamadaBlocks_groupDev {t s : ℕ}
    {T₁ T₂ T₃ T₄ : Matrix (Fin t) (Fin t) ℤ}
    (hc1 : IsCirculant T₁) (hc2 : IsCirculant T₂) (hc3 : IsCirculant T₃) (hc4 : IsCirculant T₄)
    {N : Fin 4 → Fin 4 → Matrix (Fin s) (Fin s) ℤ}
    (hN : ∀ k j, IsCirculant (N k j)) (j : Fin 4) :
    IsGroupDev (seberryYamadaBlocks T₁ T₂ T₃ T₄ N j) :=
  groupDev_add
    (groupDev_add
      (groupDev_add (kronecker_circulant_isGroupDev hc1 (hN 0 j))
        (kronecker_circulant_isGroupDev hc2 (hN 1 j)))
      (kronecker_circulant_isGroupDev hc3 (hN 2 j)))
    (kronecker_circulant_isGroupDev hc4 (hN 3 j))

/-- Every entry of `seberryYamadaBlocks` lies in `{±1}`. -/
theorem seberryYamadaBlocks_mem_pm_one {t s : ℕ}
    {T₁ T₂ T₃ T₄ : Matrix (Fin t) (Fin t) ℤ}
    (hT : IsTMatrices t T₁ T₂ T₃ T₄)
    {N : Fin 4 → Fin 4 → Matrix (Fin s) (Fin s) ℤ}
    (hN : IsCirculantBlockHadamard s N) (j : Fin 4)
    (p q : Fin t × Fin s) :
    seberryYamadaBlocks T₁ T₂ T₃ T₄ N j p q = 1 ∨
      seberryYamadaBlocks T₁ T₂ T₃ T₄ N j p q = -1 := by
  have hcase : ∀ i₁ i₂ : Fin t,
      ((T₁ i₁ i₂ = 1 ∨ T₁ i₁ i₂ = -1) ∧ T₂ i₁ i₂ = 0 ∧ T₃ i₁ i₂ = 0 ∧ T₄ i₁ i₂ = 0) ∨
      (T₁ i₁ i₂ = 0 ∧ (T₂ i₁ i₂ = 1 ∨ T₂ i₁ i₂ = -1) ∧ T₃ i₁ i₂ = 0 ∧ T₄ i₁ i₂ = 0) ∨
      (T₁ i₁ i₂ = 0 ∧ T₂ i₁ i₂ = 0 ∧ (T₃ i₁ i₂ = 1 ∨ T₃ i₁ i₂ = -1) ∧ T₄ i₁ i₂ = 0) ∨
      (T₁ i₁ i₂ = 0 ∧ T₂ i₁ i₂ = 0 ∧ T₃ i₁ i₂ = 0 ∧ (T₄ i₁ i₂ = 1 ∨ T₄ i₁ i₂ = -1)) := by
    intro i₁ i₂
    have habs := hT.abs_sum_eq_one i₁ i₂
    rcases hT.2.1 i₁ i₂ with h1 | h1 | h1 <;>
    rcases hT.2.2.1 i₁ i₂ with h2 | h2 | h2 <;>
    rcases hT.2.2.2.1 i₁ i₂ with h3 | h3 | h3 <;>
    rcases hT.2.2.2.2.1 i₁ i₂ with h4 | h4 | h4 <;>
    simp [h1, h2, h3, h4] at habs ⊢
  have hNpm : ∀ k a b, N k j a b = 1 ∨ N k j a b = -1 := fun k a b ↦
    Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hN.2.apply_mem (k, a) (j, b))
  rcases p with ⟨i₁, a⟩; rcases q with ⟨i₂, b⟩
  simp only [seberryYamadaBlocks, Matrix.add_apply, Matrix.kroneckerMap_apply]
  rcases hcase i₁ i₂ with ⟨h1 | h1, h2, h3, h4⟩ | ⟨h1, h2 | h2, h3, h4⟩ |
      ⟨h1, h2, h3 | h3, h4⟩ | ⟨h1, h2, h3, h4 | h4⟩
  all_goals
    simp only [h1, h2, h3, h4, one_mul, neg_one_mul, zero_mul, add_zero, zero_add]
    first
    | (rcases hNpm 0 a b with h | h <;> simp [h] <;> done)
    | (rcases hNpm 1 a b with h | h <;> simp [h] <;> done)
    | (rcases hNpm 2 a b with h | h <;> simp [h] <;> done)
    | (rcases hNpm 3 a b with h | h <;> simp [h])

/-- The four Seberry–Yamada blocks satisfy `∑_{j=0}^3 A_j A_jᵀ = 4st I_{ts}`. -/
theorem seberryYamadaBlocks_sum_mul_transpose {t s : ℕ}
    {T₁ T₂ T₃ T₄ : Matrix (Fin t) (Fin t) ℤ}
    (hT : IsTMatrices t T₁ T₂ T₃ T₄)
    {N : Fin 4 → Fin 4 → Matrix (Fin s) (Fin s) ℤ}
    (hN : IsCirculantBlockHadamard s N) :
    seberryYamadaBlocks T₁ T₂ T₃ T₄ N 0 * (seberryYamadaBlocks T₁ T₂ T₃ T₄ N 0)ᵀ +
    seberryYamadaBlocks T₁ T₂ T₃ T₄ N 1 * (seberryYamadaBlocks T₁ T₂ T₃ T₄ N 1)ᵀ +
    seberryYamadaBlocks T₁ T₂ T₃ T₄ N 2 * (seberryYamadaBlocks T₁ T₂ T₃ T₄ N 2)ᵀ +
    seberryYamadaBlocks T₁ T₂ T₃ T₄ N 3 * (seberryYamadaBlocks T₁ T₂ T₃ T₄ N 3)ᵀ =
      (4 * (t * s) : ℤ) • (1 : Matrix (Fin t × Fin s) (Fin t × Fin s) ℤ) := by
  have hTsum := hT.2.2.2.2.2.2
  have hNmul : (block4x4 N) * (block4x4 N)ᵀ =
      (4 * (s : ℤ)) • (1 : Matrix (Fin 4 × Fin s) (Fin 4 × Fin s) ℤ) := by
    have hm := hN.2.mul_conjTranspose
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Fintype.card_prod,
      Fintype.card_fin] at hm
    convert hm using 2; push_cast; ring
  have hNorth : ∀ k l : Fin 4,
      N k 0 * (N l 0)ᵀ + N k 1 * (N l 1)ᵀ + N k 2 * (N l 2)ᵀ + N k 3 * (N l 3)ᵀ =
        if k = l then (4 * (s : ℤ)) • (1 : Matrix (Fin s) (Fin s) ℤ) else 0 := by
    intro k l
    ext a b
    have hkl := congrFun (congrFun hNmul (k, a)) (l, b)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, block4x4_apply,
      Fintype.sum_prod_type, Fin.sum_univ_four, Matrix.smul_apply, Matrix.one_apply,
      Prod.mk.injEq, smul_eq_mul] at hkl
    by_cases h : k = l
    · subst h
      simpa [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.smul_apply, Matrix.one_apply] using hkl
    · simpa [h, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply] using hkl
  have hstep : ∀ j : Fin 4,
      seberryYamadaBlocks T₁ T₂ T₃ T₄ N j * (seberryYamadaBlocks T₁ T₂ T₃ T₄ N j)ᵀ =
        ∑ k : Fin 4, ∑ l : Fin 4,
          ((![T₁, T₂, T₃, T₄] k) * (![T₁, T₂, T₃, T₄] l)ᵀ) ⊗ₖ (N k j * (N l j)ᵀ) := by
    intro j
    have h0 : ![T₁, T₂, T₃, T₄] 0 = T₁ := rfl
    have h1 : ![T₁, T₂, T₃, T₄] 1 = T₂ := rfl
    have h2 : ![T₁, T₂, T₃, T₄] 2 = T₃ := rfl
    have h3 : ![T₁, T₂, T₃, T₄] 3 = T₄ := rfl
    simp only [seberryYamadaBlocks, Fin.sum_univ_four, h0, h1, h2, h3,
      Matrix.transpose_add, kronecker_transpose_int,
      Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul]
    abel
  rw [hstep 0, hstep 1, hstep 2, hstep 3]
  have hswap :
      (∑ k : Fin 4, ∑ l : Fin 4,
        ((![T₁, T₂, T₃, T₄] k) * (![T₁, T₂, T₃, T₄] l)ᵀ) ⊗ₖ (N k 0 * (N l 0)ᵀ)) +
      (∑ k : Fin 4, ∑ l : Fin 4,
        ((![T₁, T₂, T₃, T₄] k) * (![T₁, T₂, T₃, T₄] l)ᵀ) ⊗ₖ (N k 1 * (N l 1)ᵀ)) +
      (∑ k : Fin 4, ∑ l : Fin 4,
        ((![T₁, T₂, T₃, T₄] k) * (![T₁, T₂, T₃, T₄] l)ᵀ) ⊗ₖ (N k 2 * (N l 2)ᵀ)) +
      (∑ k : Fin 4, ∑ l : Fin 4,
        ((![T₁, T₂, T₃, T₄] k) * (![T₁, T₂, T₃, T₄] l)ᵀ) ⊗ₖ (N k 3 * (N l 3)ᵀ)) =
      ∑ k : Fin 4, ∑ l : Fin 4,
        ((![T₁, T₂, T₃, T₄] k) * (![T₁, T₂, T₃, T₄] l)ᵀ) ⊗ₖ
          (N k 0 * (N l 0)ᵀ + N k 1 * (N l 1)ᵀ + N k 2 * (N l 2)ᵀ + N k 3 * (N l 3)ᵀ) := by
    simp only [← Finset.sum_add_distrib, ← Matrix.kronecker_add]
  have hdiag4 :
      (∑ k : Fin 4, ∑ l : Fin 4,
        ((![T₁, T₂, T₃, T₄] k) * (![T₁, T₂, T₃, T₄] l)ᵀ) ⊗ₖ
          (if k = l then (4 * (s : ℤ)) • (1 : Matrix (Fin s) (Fin s) ℤ) else 0)) =
      ((T₁ * T₁ᵀ) ⊗ₖ ((4 * (s : ℤ)) • (1 : Matrix (Fin s) (Fin s) ℤ))) +
      ((T₂ * T₂ᵀ) ⊗ₖ ((4 * (s : ℤ)) • (1 : Matrix (Fin s) (Fin s) ℤ))) +
      ((T₃ * T₃ᵀ) ⊗ₖ ((4 * (s : ℤ)) • (1 : Matrix (Fin s) (Fin s) ℤ))) +
      ((T₄ * T₄ᵀ) ⊗ₖ ((4 * (s : ℤ)) • (1 : Matrix (Fin s) (Fin s) ℤ))) := by
    simp [Fin.sum_univ_four]
  rw [hswap]
  simp_rw [hNorth]
  rw [hdiag4, ← Matrix.add_kronecker, ← Matrix.add_kronecker, ← Matrix.add_kronecker, hTsum,
    Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one, smul_smul]
  congr 1; ring

/-- **Seberry–Yamada product theorem** (`[SeberryYamada1990, Theorem 4]`, Section 4, lines
820–825): given `T`-matrices `(T₁, T₂, T₃, T₄)` of order `t` and a `4 × 4` array `N` of `s × s`
circulants forming a Hadamard matrix of order `4s`, the Goethals–Seidel array over
`Fin t × Fin s` applied to `A_j = ∑_k T_k ⊗ N_{k,j}` is a Hadamard matrix of order `4ts`. -/
theorem isHadamard_seberryYamada {t s : ℕ} [NeZero t] [NeZero s]
    {T₁ T₂ T₃ T₄ : Matrix (Fin t) (Fin t) ℤ}
    (hT : IsTMatrices t T₁ T₂ T₃ T₄)
    {N : Fin 4 → Fin 4 → Matrix (Fin s) (Fin s) ℤ}
    (hN : IsCirculantBlockHadamard s N) :
    (goethalsSeidelArray
      (seberryYamadaBlocks T₁ T₂ T₃ T₄ N 0)
      (seberryYamadaBlocks T₁ T₂ T₃ T₄ N 1)
      (seberryYamadaBlocks T₁ T₂ T₃ T₄ N 2)
      (seberryYamadaBlocks T₁ T₂ T₃ T₄ N 3)
      (negPermMatrix (Fin t × Fin s))).IsHadamard := by
  obtain ⟨v₁, v₂, v₃, v₄, hT1, hT2, hT3, hT4⟩ := hT.1
  have hc1 : IsCirculant T₁ := ⟨v₁, hT1⟩
  have hc2 : IsCirculant T₂ := ⟨v₂, hT2⟩
  have hc3 : IsCirculant T₃ := ⟨v₃, hT3⟩
  have hc4 : IsCirculant T₄ := ⟨v₄, hT4⟩
  refine isHadamard_goethalsSeidelArray_groupDev
    (seberryYamadaBlocks_groupDev hc1 hc2 hc3 hc4 hN.1 0)
    (seberryYamadaBlocks_groupDev hc1 hc2 hc3 hc4 hN.1 1)
    (seberryYamadaBlocks_groupDev hc1 hc2 hc3 hc4 hN.1 2)
    (seberryYamadaBlocks_groupDev hc1 hc2 hc3 hc4 hN.1 3)
    (seberryYamadaBlocks_mem_pm_one hT hN 0)
    (seberryYamadaBlocks_mem_pm_one hT hN 1)
    (seberryYamadaBlocks_mem_pm_one hT hN 2)
    (seberryYamadaBlocks_mem_pm_one hT hN 3) ?_
  simpa [Fintype.card_prod, Fintype.card_fin] using
    seberryYamadaBlocks_sum_mul_transpose hT hN

end SeberryYamada

/-! ### 3. Turyn's `BH(n, 4) → H(2n)` Morphism (Section 5.3, Line 985) -/

section TurynBH4

private lemma fourth_root_dichotomy {z : ℂ} (hz : z ^ 4 = 1) :
    z = 1 ∨ z = -1 ∨ z = Complex.I ∨ z = -Complex.I := by
  have hfact : (z - 1) * (z + 1) * (z - Complex.I) * (z + Complex.I) = 0 := by
    calc (z - 1) * (z + 1) * (z - Complex.I) * (z + Complex.I)
        = (z ^ 2 - 1) * (z ^ 2 - Complex.I ^ 2) := by ring
      _ = (z ^ 2 - 1) * (z ^ 2 + 1) := by rw [Complex.I_sq]; ring
      _ = z ^ 4 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr hz
  rcases mul_eq_zero.mp hfact with h123 | h4
  · rcases mul_eq_zero.mp h123 with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h2))
    · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h3)))
  · exact Or.inr (Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h4)))

/-- Real part `A ∈ {0, ±1}^{n × n}` of a `BH(n, 4)` matrix `H`. -/
noncomputable def bh4RealPart {n : Type*} (H : Matrix n n ℂ) : Matrix n n ℤ :=
  Matrix.of fun i j ↦ if (H i j).re = 1 then 1 else if (H i j).re = -1 then -1 else 0

/-- Imaginary part `B ∈ {0, ±1}^{n × n}` of a `BH(n, 4)` matrix `H`. -/
noncomputable def bh4ImagPart {n : Type*} (H : Matrix n n ℂ) : Matrix n n ℤ :=
  Matrix.of fun i j ↦ if (H i j).im = 1 then 1 else if (H i j).im = -1 then -1 else 0

/-- Turyn's `2n × 2n` real Hadamard matrix `[[A + B, A - B], [-A + B, A + B]]` associated to
`H = A + i B ∈ BH(n, 4)` (`[Turyn]`, Section 5.3, line 985). -/
noncomputable def bh4ToRealMatrix {n : Type*} (H : Matrix n n ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℤ :=
  let A := bh4RealPart H
  let B := bh4ImagPart H
  Matrix.fromBlocks (A + B) (A - B) (-A + B) (A + B)

/-- **Turyn's theorem** (`[Turyn]`, Section 5.3, line 985): every Butson Hadamard matrix
`H ∈ BH(n, 4)` yields a real Hadamard matrix `bh4ToRealMatrix H` of order `2n`. -/
theorem isHadamard_bh4ToRealMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : IsButsonHadamard 4 H) :
    (bh4ToRealMatrix H).IsHadamard := by
  let A := bh4RealPart H
  let B := bh4ImagPart H
  have hdecomp : ∀ i j,
      (((A i j = 1 ∨ A i j = -1) ∧ B i j = 0) ∨ (A i j = 0 ∧ (B i j = 1 ∨ B i j = -1))) ∧
      H i j = (A i j : ℂ) + (B i j : ℂ) * Complex.I := by
    intro i j
    rcases fourth_root_dichotomy (hH.1 i j) with h | h | h | h
    · refine ⟨Or.inl ⟨Or.inl ?_, ?_⟩, ?_⟩
      · simp [A, bh4RealPart, h]
      · simp [B, bh4ImagPart, h]
      · simp [A, B, bh4RealPart, bh4ImagPart, h]
    · refine ⟨Or.inl ⟨Or.inr ?_, ?_⟩, ?_⟩
      · simp [A, bh4RealPart, h]; norm_num
      · simp [B, bh4ImagPart, h]
      · simp [A, B, bh4RealPart, bh4ImagPart, h]; norm_num
    · refine ⟨Or.inr ⟨?_, Or.inl ?_⟩, ?_⟩
      · simp [A, bh4RealPart, h]
      · simp [B, bh4ImagPart, h]
      · simp [A, B, bh4RealPart, bh4ImagPart, h]
    · refine ⟨Or.inr ⟨?_, Or.inr ?_⟩, ?_⟩
      · simp [A, bh4RealPart, h]
      · simp [B, bh4ImagPart, h]; norm_num
      · simp [A, B, bh4RealPart, bh4ImagPart, h]; norm_num
  have hgramC : ∀ i j,
      (((A * Aᵀ + B * Bᵀ) i j : ℤ) : ℂ) +
        (((B * Aᵀ - A * Bᵀ) i j : ℤ) : ℂ) * Complex.I =
      if i = j then (Fintype.card n : ℂ) else 0 := by
    intro i j
    have hij := congrFun (congrFun hH.2 i) j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at hij
    change ∑ k : n, H i k * starRingEnd ℂ (H j k) =
      if i = j then (Fintype.card n : ℂ) else 0 at hij
    have hterm : ∀ k : n,
        H i k * starRingEnd ℂ (H j k) =
          ((A i k * A j k + B i k * B j k : ℤ) : ℂ) +
            ((B i k * A j k - A i k * B j k : ℤ) : ℂ) * Complex.I := fun k ↦ by
      rw [(hdecomp i k).2, (hdecomp j k).2]
      simp only [map_add, map_mul, map_intCast, Complex.conj_I, Int.cast_add, Int.cast_sub,
        Int.cast_mul]
      calc ((A i k : ℂ) + (B i k : ℂ) * Complex.I) * ((A j k : ℂ) + (B j k : ℂ) * -Complex.I)
          = (A i k : ℂ) * (A j k : ℂ) - (B i k : ℂ) * (B j k : ℂ) * Complex.I ^ 2 +
              ((B i k : ℂ) * (A j k : ℂ) - (A i k : ℂ) * (B j k : ℂ)) * Complex.I := by ring
        _ = (A i k : ℂ) * (A j k : ℂ) + (B i k : ℂ) * (B j k : ℂ) +
              ((B i k : ℂ) * (A j k : ℂ) - (A i k : ℂ) * (B j k : ℂ)) * Complex.I := by
            rw [Complex.I_sq]; ring
    have hsum_eq :
        ∑ k : n, H i k * starRingEnd ℂ (H j k) =
          ∑ k : n,
            (((A i k * A j k + B i k * B j k : ℤ) : ℂ) +
              ((B i k * A j k - A i k * B j k : ℤ) : ℂ) * Complex.I) :=
      Finset.sum_congr rfl fun k _ ↦ hterm k
    rw [hsum_eq, Finset.sum_add_distrib, ← Finset.sum_mul, ← Int.cast_sum] at hij
    simpa [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.sum_add_distrib] using hij
  have hdiag : A * Aᵀ + B * Bᵀ = (Fintype.card n : ℤ) • (1 : Matrix n n ℤ) := by
    ext i j
    have hre := congrArg Complex.re (hgramC i j)
    simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, apply_ite Complex.re, Complex.natCast_re, Complex.zero_re] at hre
    have hreZ : (A * Aᵀ + B * Bᵀ) i j + 0 = if i = j then (Fintype.card n : ℤ) else 0 := by
      exact_mod_cast hre
    rw [add_zero] at hreZ
    simpa [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using hreZ
  have hskew : A * Bᵀ = B * Aᵀ := by
    ext i j
    have him := congrArg Complex.im (hgramC i j)
    simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero, zero_add, apply_ite Complex.im, Complex.natCast_im,
      Complex.zero_im, ite_self] at him
    have himZ : (B * Aᵀ - A * Bᵀ) i j = 0 := by exact_mod_cast him
    simp only [Matrix.sub_apply] at himZ
    linarith
  refine isHadamard_int_of_pm_mul_kronecker ?_ ?_
  · rintro (i | i) (j | j)
    all_goals
      simp only [bh4ToRealMatrix, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.add_apply,
        Matrix.sub_apply, Matrix.neg_apply]
      rcases (hdecomp i j).1 with ⟨hA | hA, hB⟩ | ⟨hA, hB | hB⟩ <;> simp [A, B, hA, hB]
  · simp only [bh4ToRealMatrix, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_neg,
      Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.neg_mul, Matrix.mul_neg, neg_add, neg_neg]
    have h11 : (A * Aᵀ + B * Aᵀ + (A * Bᵀ + B * Bᵀ)) +
        (A * Aᵀ - B * Aᵀ - (A * Bᵀ - B * Bᵀ)) = (2 * (Fintype.card n : ℤ)) • 1 := by
      have : (A * Aᵀ + B * Aᵀ + (A * Bᵀ + B * Bᵀ)) +
          (A * Aᵀ - B * Aᵀ - (A * Bᵀ - B * Bᵀ)) = (2 : ℤ) • (A * Aᵀ + B * Bᵀ) := by
        rw [two_smul]; abel
      rw [this, hdiag, smul_smul]
    have h12 : (-(A * Aᵀ) + -(B * Aᵀ) + (A * Bᵀ + B * Bᵀ)) +
        (A * Aᵀ - B * Aᵀ + (A * Bᵀ - B * Bᵀ)) = 0 := by
      rw [hskew]; abel
    have h21 : (-(A * Aᵀ) + B * Aᵀ + (-(A * Bᵀ) + B * Bᵀ)) +
        (A * Aᵀ + B * Aᵀ - (A * Bᵀ + B * Bᵀ)) = 0 := by
      rw [hskew]; abel
    have h22 : (A * Aᵀ + -(B * Aᵀ) + (-(A * Bᵀ) + B * Bᵀ)) +
        (A * Aᵀ + B * Aᵀ + (A * Bᵀ + B * Bᵀ)) = (2 * (Fintype.card n : ℤ)) • 1 := by
      have : (A * Aᵀ + -(B * Aᵀ) + (-(A * Bᵀ) + B * Bᵀ)) +
          (A * Aᵀ + B * Aᵀ + (A * Bᵀ + B * Bᵀ)) = (2 : ℤ) • (A * Aᵀ + B * Bᵀ) := by
        rw [two_smul]; abel
      rw [this, hdiag, smul_smul]
    dsimp only [A, B] at h11 h12 h21 h22
    rw [h11, h12, h21, h22, ← smul_zero (2 * (Fintype.card n : ℤ)),
      ← Matrix.fromBlocks_one, ← Matrix.fromBlocks_smul]
    simp only [Fintype.card_sum]
    congr 1; push_cast; ring

end TurynBH4

/-! ### 4. `m`-Modular Hadamard Matrices (Section 5.4, Lines 1020–1027) -/

section ModularHadamard

/-- An **`m`-modular Hadamard matrix** (`[MarreroButson72, MarreroButson73]`, Section 5.4,
lines 1020–1022): an `n × n` `{±1}`-matrix `H` satisfying `H Hᵀ ≡ n I_n (mod m)`. -/
def IsModularHadamard (m : ℕ) {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℤ) : Prop :=
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
    ∀ i j, ((H * Hᵀ) i j - if i = j then (Fintype.card n : ℤ) else 0) % (m : ℤ) = 0

/-- Every ordinary Hadamard matrix is `m`-modular for every `m : ℕ`. -/
theorem IsModularHadamard.of_isHadamard (m : ℕ) {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℤ} (hH : H.IsHadamard) : IsModularHadamard m H := by
  refine ⟨fun i j ↦ Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hH.apply_mem i j), fun i j ↦ ?_⟩
  have hm := congrFun (congrFun hH.mul_conjTranspose i) j
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero] at hm
  rw [hm, sub_self, Int.zero_emod]

/-- **Marrero–Butson small-order theorem** (Section 5.4, lines 1022–1024): every `m`-modular
Hadamard matrix of order `n < m` is an ordinary Hadamard matrix. -/
theorem IsModularHadamard.isHadamard_of_card_lt {m : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℤ} (hmod : IsModularHadamard m H) (hlt : Fintype.card n < m) :
    H.IsHadamard := by
  rcases hmod with ⟨hpm, hcong⟩
  refine isHadamard_int_of_pm_mul_kronecker hpm ?_
  ext i j
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hmod_ij := hcong i j
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte] at hmod_ij ⊢
    have hdiag : (H * Hᵀ) i i = (Fintype.card n : ℤ) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      have h1 : ∀ k : n, H i k * H i k = 1 := fun k ↦ by rcases hpm i k with h | h <;> simp [h]
      simp [h1]
    exact hdiag
  · simp only [hij, ↓reduceIte] at hmod_ij ⊢
    rw [sub_zero] at hmod_ij
    have hbound : -(Fintype.card n : ℤ) ≤ (H * Hᵀ) i j ∧ (H * Hᵀ) i j ≤ (Fintype.card n : ℤ) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      have hterm : ∀ k : n, -(1 : ℤ) ≤ H i k * H j k ∧ H i k * H j k ≤ 1 := fun k ↦ by
        rcases hpm i k with h1 | h1 <;> rcases hpm j k with h2 | h2 <;> simp [h1, h2]
      have hlo : ∑ _k : n, (-1 : ℤ) ≤ ∑ k : n, H i k * H j k :=
        Finset.sum_le_sum fun k _ ↦ (hterm k).1
      have hhi : ∑ k : n, H i k * H j k ≤ ∑ _k : n, (1 : ℤ) :=
        Finset.sum_le_sum fun k _ ↦ (hterm k).2
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_neg, mul_one] at hlo hhi
      exact ⟨hlo, hhi⟩
    have hm_pos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast (by omega : 0 < m)
    have hltZ : (Fintype.card n : ℤ) < (m : ℤ) := by exact_mod_cast hlt
    obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hmod_ij
    have hq0 : q = 0 := by nlinarith
    rw [hq, hq0, mul_zero]

/-- The **Hadamard conjecture**: for every `k ≥ 1`, there exists a
Hadamard matrix of order `4k`. -/
def HadamardConjecture : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ H : Matrix (Fin (4 * k)) (Fin (4 * k)) ℤ, H.IsHadamard

/-- The **`m`-modular Hadamard conjecture** (Section 5.4, lines 1024–1025): for every `k ≥ 1`,
there exists an `m`-modular Hadamard matrix of order `4k`. -/
def MModularHadamardConjecture (m : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ H : Matrix (Fin (4 * k)) (Fin (4 * k)) ℤ, IsModularHadamard m H

/-- **Equivalence with the `m`-modular conjecture for infinitely many `m`** (Section 5.4,
lines 1026–1027): the Hadamard conjecture holds if and only if the `m`-modular Hadamard
conjecture holds for infinitely many `m`. -/
theorem hadamardConjecture_iff_infinitely_many_modular :
    HadamardConjecture ↔ ∀ N : ℕ, ∃ m ≥ N, MModularHadamardConjecture m := by
  refine ⟨fun hH N ↦ ⟨N, le_rfl, fun k hk ↦ ?_⟩, fun hM k hk ↦ ?_⟩
  · obtain ⟨H, hHk⟩ := hH k hk
    exact ⟨H, IsModularHadamard.of_isHadamard N hHk⟩
  · obtain ⟨m, hm, hMm⟩ := hM (4 * k + 1)
    obtain ⟨H, hHmod⟩ := hMm k hk
    refine ⟨H, hHmod.isHadamard_of_card_lt ?_⟩
    simp only [Fintype.card_fin]; omega

end ModularHadamard

end Papers.arxiv_2610_27175
