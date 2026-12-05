module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Dujella, Zrinka Franušić,
   "$D(N)$-quadruples in upper-triangular $2\times2$ integer matrices", arXiv:2608.29968 (v1),
   https://arxiv.org/abs/2608.29968v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Algebra.Symmetrized
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Matrix Analogues of Diophantine $D(N)$-$m$-Tuples

This module formalizes the foundational definitions, examples, and invariance properties for
matrix analogues of Diophantine $D(N)$-$m$-tuples in $M_2(\mathbb{Z})$ over both the standard
matrix product and the Jordan product $A \circ B = \frac{1}{2}(AB + BA)$.

## Main declarations

- `Papers.arxiv_2608_29968.mkMat2`, `Papers.arxiv_2608_29968.mkMat2Q`,
  `Papers.arxiv_2608_29968.mat2ToRat`: explicit $2 \times 2$ integer and rational matrix
  constructors and the entrywise ring embedding $M_2(\mathbb{Z}) \to+* M_2(\mathbb{Q})$.
- `Papers.arxiv_2608_29968.IsStandardDNMTupleAsc`,
  `Papers.arxiv_2608_29968.IsStandardDNMTupleDesc`,
  `Papers.arxiv_2608_29968.IsStandardDNMTuple`: ascending, descending, and two-sided standard
  $D(N)$ matrix $m$-tuples in $M_2(\mathbb{Z})$, together with their collapse under pairwise
  commutativity (`isStandardDNMTuple_iff_of_commute`) and the noncommuting parametric $D(I)$-triple
  (`ex1Triple`, `isStandardDNMTuple_ex1Triple_neg_two`, `isStandardDNMTuple_ex1Triple_zero`).
- `Papers.arxiv_2608_29968.invertibleTwoOfNeZero`, `Papers.arxiv_2608_29968.jordanMul`,
  `Papers.arxiv_2608_29968.jordanMulQ`, `Papers.arxiv_2608_29968.HasIntJordanMul`,
  `Papers.arxiv_2608_29968.JordanEq`: the symmetrized Jordan product on $M_2(\mathbb{F})$ for
  any field $\mathbb{F}$ of characteristic $\neq 2$ via `SymAlg (Matrix (Fin 2) (Fin 2) F)`,
  commutativity (`jordanMul_comm`), bilinearity, the Jordan identity (`jordanMul_jordan_identity`),
  non-associativity (`jordanMul_not_assoc`, `jordanMul_not_assoc_of_two_ne_zero`,
  `jordanMulQ_not_assoc`), and the integer characterization `A * B + B * A + 2 • N = 2 • X ^ 2`
  (`jordanEq_iff`).
- `Papers.arxiv_2608_29968.HasJordanDNProperty`, `Papers.arxiv_2608_29968.IsJordanDNMTuple`,
  `Papers.arxiv_2608_29968.IsNonDegenerateJordanDNMTuple`: Jordan $D(N)$-property, Jordan
  $D(N)$-$m$-tuples, order independence (`isJordanDNMTuple_perm`), Euler-type regular triple
  extensions (`hasJordanDNProperty_euler_add`, `hasJordanDNProperty_euler_sub`), nilpotent
  degenerate families (`nilpotentMat`, `isJordanDNMTuple_nilpotentFamily`), non-degeneracy,
  unimodular conjugation invariance (`isJordanDNMTuple_conj`,
  `isNonDegenerateJordanDNMTuple_conj`), and the unimodular parametric family (`unimodularConjGL`,
  `ex3Quadruple`, `isJordanDNMTuple_ex3Quadruple`, `isNonDegenerateJordanDNMTuple_ex3Quadruple`).

## Source correspondence

- `Jordan_quadruples_11.tex` (`arXiv:2608.29968v1`), Section 2:
  - `\label{defn:standard}`: `IsStandardDNMTupleAsc`, `IsStandardDNMTupleDesc`,
    `IsStandardDNMTuple`, `isStandardDNMTuple_iff_of_commute`.
  - Example 1 (Section 2.1): `ex1A`, `ex1B`, `ex1C`, `ex1Triple`,
    `ex1_cb_add_one_rat`, `isStandardDNMTuple_ex1Triple_neg_two`,
    `isStandardDNMTuple_ex1Triple_zero`.
  - Jordan product & Definition 2 (Section 2.2): `invertibleTwoOfNeZero`, `jordanMul`,
    `jordanMul_eq`, `jordanMul_comm`, `jordanMul_self`, `jordanMul_jordan_identity`,
    `jordanMul_not_assoc`, `jordanMul_not_assoc_of_two_ne_zero`, `jordanMulQ`,
    `jordanMulQ_jordan_identity`, `jordanMulQ_not_assoc`, `JordanEq`, `jordanEq_iff`,
    `HasJordanDNProperty`, `IsJordanDNMTuple`, `isJordanDNMTuple_perm`,
    `hasJordanDNProperty_euler_add`, `hasJordanDNProperty_euler_sub`.
  - `\label{exa:nilpotent}`: `nilpotentMat`, `hasJordanDNProperty_nilpotentFamily`,
    `isStandardDNMTuple_nilpotentFamily`, `isJordanDNMTuple_nilpotentFamily`,
    `not_isNonDegenerateJordanDNMTuple_nilpotentFamily`.
  - Definition 3 (Section 2.2): `IsNonDegenerateJordanDNMTuple`.
  - Lemma 1 (Section 2.2): `hasJordanDNProperty_conj`, `isJordanDNMTuple_conj`,
    `isNonDegenerateJordanDNMTuple_conj`.
  - Example 3 (Section 2.2): `unimodularConjGL`, `ex3N`, `ex3Quadruple`,
    `isJordanDNMTuple_ex3Quadruple`, `isNonDegenerateJordanDNMTuple_ex3Quadruple`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_29968

/-! ### 1. Explicit $2 \times 2$ integer and rational matrices -/

/-- Construct a $2 \times 2$ integer matrix from its four entries `a, b, c, d`. -/
def mkMat2 (a b c d : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | 1, 1 => d

theorem mkMat2_def (a b c d : ℤ) :
    mkMat2 a b c d = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => a
      | 0, 1 => b
      | 1, 0 => c
      | 1, 1 => d := rfl

@[simp, grind =]
theorem mkMat2_apply_zero_zero (a b c d : ℤ) : mkMat2 a b c d 0 0 = a := rfl

@[simp, grind =]
theorem mkMat2_apply_zero_one (a b c d : ℤ) : mkMat2 a b c d 0 1 = b := rfl

@[simp, grind =]
theorem mkMat2_apply_one_zero (a b c d : ℤ) : mkMat2 a b c d 1 0 = c := rfl

@[simp, grind =]
theorem mkMat2_apply_one_one (a b c d : ℤ) : mkMat2 a b c d 1 1 = d := rfl

/-- Every $2 \times 2$ integer matrix equals `mkMat2` of its four entries. -/
theorem mat2_eq_mkMat2 (A : Matrix (Fin 2) (Fin 2) ℤ) :
    A = mkMat2 (A 0 0) (A 0 1) (A 1 0) (A 1 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem mkMat2_inj {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℤ} :
    mkMat2 a₁ b₁ c₁ d₁ = mkMat2 a₂ b₂ c₂ d₂ ↔
      a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_, ?_⟩, fun ⟨ha, hb, hc, hd⟩ ↦ by rw [ha, hb, hc, hd]⟩
  · exact congrFun (congrFun h 0) 0
  · exact congrFun (congrFun h 0) 1
  · exact congrFun (congrFun h 1) 0
  · exact congrFun (congrFun h 1) 1

@[simp]
theorem mkMat2_zero : mkMat2 0 0 0 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp]
theorem mkMat2_one : mkMat2 1 0 0 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp]
theorem mkMat2_add (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℤ) :
    mkMat2 a₁ b₁ c₁ d₁ + mkMat2 a₂ b₂ c₂ d₂ =
      mkMat2 (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) (d₁ + d₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp]
theorem mkMat2_sub (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℤ) :
    mkMat2 a₁ b₁ c₁ d₁ - mkMat2 a₂ b₂ c₂ d₂ =
      mkMat2 (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) (d₁ - d₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp]
theorem mkMat2_neg (a b c d : ℤ) :
    -mkMat2 a b c d = mkMat2 (-a) (-b) (-c) (-d) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem mkMat2_smul (k a b c d : ℤ) :
    k • mkMat2 a b c d = mkMat2 (k * a) (k * b) (k * c) (k * d) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem two_nsmul_mkMat2 (a b c d : ℤ) :
    (2 : ℕ) • mkMat2 a b c d = mkMat2 (2 * a) (2 * b) (2 * c) (2 * d) := by
  rw [two_smul, mkMat2_add]
  congr 1 <;> ring

@[simp]
theorem mkMat2_mul (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℤ) :
    mkMat2 a₁ b₁ c₁ d₁ * mkMat2 a₂ b₂ c₂ d₂ =
      mkMat2 (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
        (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, mkMat2]

@[simp]
theorem mkMat2_sq (a b c d : ℤ) :
    mkMat2 a b c d ^ 2 =
      mkMat2 (a * a + b * c) (a * b + b * d)
        (c * a + d * c) (c * b + d * d) := by
  rw [sq, mkMat2_mul]

/-- Construct a $2 \times 2$ rational matrix from its four entries `a, b, c, d`. -/
def mkMat2Q (a b c d : ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | 1, 1 => d

theorem mkMat2Q_def (a b c d : ℚ) :
    mkMat2Q a b c d = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => a
      | 0, 1 => b
      | 1, 0 => c
      | 1, 1 => d := rfl

@[simp, grind =]
theorem mkMat2Q_apply_zero_zero (a b c d : ℚ) : mkMat2Q a b c d 0 0 = a := rfl

@[simp, grind =]
theorem mkMat2Q_apply_zero_one (a b c d : ℚ) : mkMat2Q a b c d 0 1 = b := rfl

@[simp, grind =]
theorem mkMat2Q_apply_one_zero (a b c d : ℚ) : mkMat2Q a b c d 1 0 = c := rfl

@[simp, grind =]
theorem mkMat2Q_apply_one_one (a b c d : ℚ) : mkMat2Q a b c d 1 1 = d := rfl

theorem mkMat2Q_inj {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℚ} :
    mkMat2Q a₁ b₁ c₁ d₁ = mkMat2Q a₂ b₂ c₂ d₂ ↔
      a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_, ?_⟩, fun ⟨ha, hb, hc, hd⟩ ↦ by rw [ha, hb, hc, hd]⟩
  · exact congrFun (congrFun h 0) 0
  · exact congrFun (congrFun h 0) 1
  · exact congrFun (congrFun h 1) 0
  · exact congrFun (congrFun h 1) 1

@[simp]
theorem mkMat2Q_add (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℚ) :
    mkMat2Q a₁ b₁ c₁ d₁ + mkMat2Q a₂ b₂ c₂ d₂ =
      mkMat2Q (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) (d₁ + d₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp]
theorem mkMat2Q_smul (k a b c d : ℚ) :
    k • mkMat2Q a b c d = mkMat2Q (k * a) (k * b) (k * c) (k * d) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp]
theorem mkMat2Q_mul (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℚ) :
    mkMat2Q a₁ b₁ c₁ d₁ * mkMat2Q a₂ b₂ c₂ d₂ =
      mkMat2Q (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
        (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, mkMat2Q]

@[simp]
theorem mkMat2Q_sq (a b c d : ℚ) :
    mkMat2Q a b c d ^ 2 =
      mkMat2Q (a * a + b * c) (a * b + b * d)
        (c * a + d * c) (c * b + d * d) := by
  rw [sq, mkMat2Q_mul]

/-- Entrywise ring homomorphism embedding $M_2(\mathbb{Z})$ into $M_2(\mathbb{Q})$. -/
def mat2ToRat : Matrix (Fin 2) (Fin 2) ℤ →+* Matrix (Fin 2) (Fin 2) ℚ :=
  RingHom.mapMatrix (Int.castRingHom ℚ)

theorem mat2ToRat_def (A : Matrix (Fin 2) (Fin 2) ℤ) :
    mat2ToRat A = A.map (Int.castRingHom ℚ) := rfl

@[simp, grind =]
theorem mat2ToRat_apply (A : Matrix (Fin 2) (Fin 2) ℤ) (i j : Fin 2) :
    mat2ToRat A i j = (A i j : ℚ) := rfl

@[simp]
theorem mat2ToRat_mkMat2 (a b c d : ℤ) :
    mat2ToRat (mkMat2 a b c d) = mkMat2Q a b c d := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The entrywise embedding `mat2ToRat` is injective. -/
theorem mat2ToRat_injective : Function.Injective mat2ToRat := by
  intro A B h
  ext i j
  have hij : (A i j : ℚ) = (B i j : ℚ) := congrFun (congrFun h i) j
  exact Int.cast_injective hij

/-- Entrywise embedding `mat2ToRat` commutes with scalar multiplication by `2`. -/
theorem mat2ToRat_two_smul (A : Matrix (Fin 2) (Fin 2) ℤ) :
    mat2ToRat (2 • A) = (2 : ℚ) • mat2ToRat A := by
  rw [show (2 : ℕ) • A = A + A from two_smul _ A, map_add,
    show (2 : ℚ) • mat2ToRat A = mat2ToRat A + mat2ToRat A from two_smul ℚ _]

/-! ### 2. Standard-product $D(N)$ matrix $m$-tuples -/

/-- An ordered family $(A_1, \ldots, A_m)$ of distinct nonzero matrices in $M_2(\mathbb{Z})$ is a
$D(N)$ matrix $m$-tuple in ascending order if $A_i A_j + N$ is a square in $M_2(\mathbb{Z})$ for
all $i < j$. -/
def IsStandardDNMTupleAsc (N : Matrix (Fin 2) (Fin 2) ℤ) {m : ℕ}
    (A : Fin m → Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  Function.Injective A ∧ (∀ i, A i ≠ 0) ∧
    ∀ i j : Fin m, i < j → ∃ X : Matrix (Fin 2) (Fin 2) ℤ, A i * A j + N = X ^ 2

theorem isStandardDNMTupleAsc_def (N : Matrix (Fin 2) (Fin 2) ℤ) {m : ℕ}
    (A : Fin m → Matrix (Fin 2) (Fin 2) ℤ) :
    IsStandardDNMTupleAsc N A ↔
      Function.Injective A ∧ (∀ i, A i ≠ 0) ∧
        ∀ i j : Fin m, i < j → ∃ X : Matrix (Fin 2) (Fin 2) ℤ, A i * A j + N = X ^ 2 :=
  Iff.rfl

/-- An ordered family $(A_1, \ldots, A_m)$ of distinct nonzero matrices in $M_2(\mathbb{Z})$ is a
$D(N)$ matrix $m$-tuple in descending order if $A_j A_i + N$ is a square in $M_2(\mathbb{Z})$ for
all $i < j$. -/
def IsStandardDNMTupleDesc (N : Matrix (Fin 2) (Fin 2) ℤ) {m : ℕ}
    (A : Fin m → Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  Function.Injective A ∧ (∀ i, A i ≠ 0) ∧
    ∀ i j : Fin m, i < j → ∃ X : Matrix (Fin 2) (Fin 2) ℤ, A j * A i + N = X ^ 2

theorem isStandardDNMTupleDesc_def (N : Matrix (Fin 2) (Fin 2) ℤ) {m : ℕ}
    (A : Fin m → Matrix (Fin 2) (Fin 2) ℤ) :
    IsStandardDNMTupleDesc N A ↔
      Function.Injective A ∧ (∀ i, A i ≠ 0) ∧
        ∀ i j : Fin m, i < j → ∃ X : Matrix (Fin 2) (Fin 2) ℤ, A j * A i + N = X ^ 2 :=
  Iff.rfl

/-- An ordered family $(A_1, \ldots, A_m)$ in $M_2(\mathbb{Z})$ is a $D(N)$ matrix $m$-tuple if
it is a $D(N)$ matrix $m$-tuple in both ascending and descending order. -/
def IsStandardDNMTuple (N : Matrix (Fin 2) (Fin 2) ℤ) {m : ℕ}
    (A : Fin m → Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  IsStandardDNMTupleAsc N A ∧ IsStandardDNMTupleDesc N A

theorem isStandardDNMTuple_def (N : Matrix (Fin 2) (Fin 2) ℤ) {m : ℕ}
    (A : Fin m → Matrix (Fin 2) (Fin 2) ℤ) :
    IsStandardDNMTuple N A ↔ IsStandardDNMTupleAsc N A ∧ IsStandardDNMTupleDesc N A :=
  Iff.rfl

/-- When the matrices in a family pairwise commute, ascending, descending, and two-sided $D(N)$
matrix $m$-tuples coincide. -/
theorem isStandardDNMTuple_iff_of_commute {N : Matrix (Fin 2) (Fin 2) ℤ} {m : ℕ}
    {A : Fin m → Matrix (Fin 2) (Fin 2) ℤ} (hcomm : ∀ i j, Commute (A i) (A j)) :
    (IsStandardDNMTupleAsc N A ↔ IsStandardDNMTuple N A) ∧
      (IsStandardDNMTupleDesc N A ↔ IsStandardDNMTuple N A) := by
  refine ⟨⟨fun hasc ↦ ⟨hasc, hasc.1, hasc.2.1, fun i j hij ↦ ?_⟩, fun h ↦ h.1⟩,
    ⟨fun hdesc ↦ ⟨⟨hdesc.1, hdesc.2.1, fun i j hij ↦ ?_⟩, hdesc⟩, fun h ↦ h.2⟩⟩
  · rw [(hcomm j i).eq]
    exact hasc.2.2 i j hij
  · rw [(hcomm i j).eq]
    exact hdesc.2.2 i j hij

/-- First matrix $A(a) = \begin{pmatrix} a + 1 & a + 2 \\ a & a + 1 \end{pmatrix}$ of the
noncommuting $D(I)$-triple family. -/
def ex1A (a : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  mkMat2 (a + 1) (a + 2) a (a + 1)

/-- Second matrix $B(a) = \begin{pmatrix} -a - 1 & a + 1 \\ a & -a \end{pmatrix}$ of the
noncommuting $D(I)$-triple family. -/
def ex1B (a : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  mkMat2 (-a - 1) (a + 1) a (-a)

/-- Third matrix $C(a) = \begin{pmatrix} 0 & 2a + 3 \\ 0 & -2a - 1 \end{pmatrix}$ of the
noncommuting $D(I)$-triple family. -/
def ex1C (a : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  mkMat2 0 (2 * a + 3) 0 (-2 * a - 1)

/-- The parametric matrix triple $(A(a), B(a), C(a))$. -/
def ex1Triple (a : ℤ) : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => ex1A a
  | 1 => ex1B a
  | 2 => ex1C a

/-- Square identity for $A(a)B(a) + I$ for the parametric noncommuting triple. -/
theorem ex1_ab_add_one (a : ℤ) :
    ex1A a * ex1B a + 1 = mkMat2 0 1 0 1 ^ 2 := by
  rw [← mkMat2_one]; simp only [ex1A, ex1B, mkMat2_mul, mkMat2_add, mkMat2_sq]
  congr 1 <;> ring

/-- Square identity for $B(a)A(a) + I$ for the parametric noncommuting triple. -/
theorem ex1_ba_add_one (a : ℤ) :
    ex1B a * ex1A a + 1 = mkMat2 a (a + 1) (-a) (-a - 1) ^ 2 := by
  rw [← mkMat2_one]; simp only [ex1A, ex1B, mkMat2_mul, mkMat2_add, mkMat2_sq]
  congr 1 <;> ring

/-- Square identity for $A(a)C(a) + I$ for the parametric noncommuting triple. -/
theorem ex1_ac_add_one (a : ℤ) :
    ex1A a * ex1C a + 1 = mkMat2 1 1 0 0 ^ 2 := by
  rw [← mkMat2_one]; simp only [ex1A, ex1C, mkMat2_mul, mkMat2_add, mkMat2_sq]
  congr 1 <;> ring

/-- Square identity for $C(a)A(a) + I$ for the parametric noncommuting triple. -/
theorem ex1_ca_add_one (a : ℤ) :
    ex1C a * ex1A a + 1 =
      mkMat2 ((a + 1) * (2 * a + 1)) (2 * a ^ 2 + 5 * a + 3)
        (-a * (2 * a + 1)) (-a * (2 * a + 3)) ^ 2 := by
  rw [← mkMat2_one]; simp only [ex1A, ex1C, mkMat2_mul, mkMat2_add, mkMat2_sq]
  congr 1 <;> ring

/-- Square identity for $B(a)C(a) + I$ for the parametric noncommuting triple. -/
theorem ex1_bc_add_one (a : ℤ) :
    ex1B a * ex1C a + 1 = mkMat2 1 (-2 * (a + 1)) 0 (2 * a + 1) ^ 2 := by
  rw [← mkMat2_one]; simp only [ex1B, ex1C, mkMat2_mul, mkMat2_add, mkMat2_sq]
  congr 1 <;> ring

/-- For $a \neq -1$, $C(a)B(a) + I$ is the square of a rational matrix with denominator
$2(a + 1)$. -/
theorem ex1_cb_add_one_rat {a : ℤ} (ha : a ≠ -1) :
    mat2ToRat (ex1C a * ex1B a + 1) =
      ((1 / (2 * (1 + (a : ℚ)))) •
        mkMat2Q (2 * (a : ℚ) ^ 2 + 5 * a + 2) (-a * (2 * a + 3))
          (-a * (2 * a + 1)) (2 * a ^ 2 + 3 * a + 2)) ^ 2 := by
  have ha' : (1 : ℚ) + (a : ℚ) ≠ 0 := by
    intro h
    apply ha
    exact Int.cast_injective (by linarith : (a : ℚ) = (-1 : ℚ))
  have h2 : (2 : ℚ) * (1 + (a : ℚ)) ≠ 0 := mul_ne_zero two_ne_zero ha'
  rw [← mkMat2_one]
  simp only [ex1B, ex1C, mkMat2_mul, mkMat2_add, mat2ToRat_mkMat2]
  rw [sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hinv : (2 * (1 + (a : ℚ))) ^ 2 *
      (1 / (2 * (1 + (a : ℚ))) * (1 / (2 * (1 + (a : ℚ))))) = 1 := by
    field_simp [h2]
  have heq : (2 * (1 + (a : ℚ))) ^ 2 •
      mkMat2Q ((0 * (-a - 1) + (2 * a + 3) * a + 1 : ℤ) : ℚ)
        ((0 * (a + 1) + (2 * a + 3) * (-a) + 0 : ℤ) : ℚ)
        ((0 * (-a - 1) + (-2 * a - 1) * a + 0 : ℤ) : ℚ)
        ((0 * (a + 1) + (-2 * a - 1) * (-a) + 1 : ℤ) : ℚ) =
      (2 * (1 + (a : ℚ))) ^ 2 •
        ((1 / (2 * (1 + (a : ℚ))) * (1 / (2 * (1 + (a : ℚ))))) •
          (mkMat2Q (2 * (a : ℚ) ^ 2 + 5 * a + 2) (-a * (2 * a + 3))
            (-a * (2 * a + 1)) (2 * a ^ 2 + 3 * a + 2) *
          mkMat2Q (2 * (a : ℚ) ^ 2 + 5 * a + 2) (-a * (2 * a + 3))
            (-a * (2 * a + 1)) (2 * a ^ 2 + 3 * a + 2))) := by
    rw [smul_smul, hinv, one_smul, mkMat2Q_mul, mkMat2Q_smul]
    push_cast
    rw [mkMat2Q_inj]
    refine ⟨by ring, by ring, by ring, by ring⟩
  exact smul_right_injective (Matrix (Fin 2) (Fin 2) ℚ) (pow_ne_zero 2 h2) heq

/-- Integer square identity for $C(-2)B(-2) + I$ for the parametric noncommuting triple. -/
theorem ex1_cb_add_one_neg_two :
    ex1C (-2) * ex1B (-2) + 1 = mkMat2 0 1 3 (-2) ^ 2 := by
  rw [← mkMat2_one]; simp only [ex1B, ex1C, mkMat2_mul, mkMat2_add, mkMat2_sq]
  norm_num

/-- Integer square identity for $C(0)B(0) + I$ for the parametric noncommuting triple. -/
theorem ex1_cb_add_one_zero :
    ex1C 0 * ex1B 0 + 1 = mkMat2 1 0 0 1 ^ 2 := by
  rw [← mkMat2_one]; simp only [ex1B, ex1C, mkMat2_mul, mkMat2_add, mkMat2_sq]
  norm_num

/-- For every $a \in \mathbb{Z}$, the matrices $A(a)$ and $B(a)$ do not commute. -/
theorem ex1A_ex1B_not_commute (a : ℤ) : ex1A a * ex1B a ≠ ex1B a * ex1A a := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  simp only [ex1A, ex1B, mkMat2_mul, mkMat2_apply_zero_zero, mkMat2_apply_zero_one] at h00 h01
  have h00' : a = 0 := by
    have : 2 * a ^ 2 + 2 * a - (2 * a ^ 2) = 0 := by nlinarith
    linarith
  subst h00'
  norm_num at h01

private lemma ex1Triple_injective_and_nonzero (a : ℤ) :
    Function.Injective (ex1Triple a) ∧ ∀ i, ex1Triple a i ≠ 0 := by
  refine ⟨fun i j hij ↦ ?_, fun i h0 ↦ ?_⟩
  · fin_cases i <;> fin_cases j
    · rfl
    · simp only [ex1Triple, ex1A, ex1B, mkMat2_inj] at hij; omega
    · simp only [ex1Triple, ex1A, ex1C, mkMat2_inj] at hij; omega
    · simp only [ex1Triple, ex1B, ex1A, mkMat2_inj] at hij; omega
    · rfl
    · simp only [ex1Triple, ex1B, ex1C, mkMat2_inj] at hij; omega
    · simp only [ex1Triple, ex1C, ex1A, mkMat2_inj] at hij; omega
    · simp only [ex1Triple, ex1C, ex1B, mkMat2_inj] at hij; omega
    · rfl
  · fin_cases i
    · simp only [ex1Triple, ex1A, ← mkMat2_zero, mkMat2_inj] at h0; omega
    · simp only [ex1Triple, ex1B, ← mkMat2_zero, mkMat2_inj] at h0; omega
    · simp only [ex1Triple, ex1C, ← mkMat2_zero, mkMat2_inj] at h0; omega

/-- At $a = -2$, $(A(-2), B(-2), C(-2))$ is a noncommuting $D(I)$-triple in $M_2(\mathbb{Z})$. -/
theorem isStandardDNMTuple_ex1Triple_neg_two : IsStandardDNMTuple 1 (ex1Triple (-2)) := by
  obtain ⟨hinj, hne⟩ := ex1Triple_injective_and_nonzero (-2)
  refine ⟨⟨hinj, hne, fun i j hij ↦ ?_⟩, ⟨hinj, hne, fun i j hij ↦ ?_⟩⟩
  · fin_cases i <;> fin_cases j
    · exact absurd hij (by decide)
    · exact ⟨_, ex1_ab_add_one (-2)⟩
    · exact ⟨_, ex1_ac_add_one (-2)⟩
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact ⟨_, ex1_bc_add_one (-2)⟩
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
  · fin_cases i <;> fin_cases j
    · exact absurd hij (by decide)
    · exact ⟨_, ex1_ba_add_one (-2)⟩
    · exact ⟨_, ex1_ca_add_one (-2)⟩
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact ⟨_, ex1_cb_add_one_neg_two⟩
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)

/-- At $a = 0$, $(A(0), B(0), C(0))$ is a noncommuting $D(I)$-triple in $M_2(\mathbb{Z})$. -/
theorem isStandardDNMTuple_ex1Triple_zero : IsStandardDNMTuple 1 (ex1Triple 0) := by
  obtain ⟨hinj, hne⟩ := ex1Triple_injective_and_nonzero 0
  refine ⟨⟨hinj, hne, fun i j hij ↦ ?_⟩, ⟨hinj, hne, fun i j hij ↦ ?_⟩⟩
  · fin_cases i <;> fin_cases j
    · exact absurd hij (by decide)
    · exact ⟨_, ex1_ab_add_one 0⟩
    · exact ⟨_, ex1_ac_add_one 0⟩
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact ⟨_, ex1_bc_add_one 0⟩
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
  · fin_cases i <;> fin_cases j
    · exact absurd hij (by decide)
    · exact ⟨_, ex1_ba_add_one 0⟩
    · exact ⟨_, ex1_ca_add_one 0⟩
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact ⟨_, ex1_cb_add_one_zero⟩
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)

/-! ### 3. The Jordan product and Jordan $D(N)$-$m$-tuples -/

/-- Invertibility witness for `(2 : Matrix (Fin 2) (Fin 2) F)` over any field `F` with
`(2 : F) ≠ 0`. -/
@[instance_reducible]
def invertibleTwoOfNeZero {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    Invertible (2 : Matrix (Fin 2) (Fin 2) F) where
  invOf := (2 : F)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) F)
  invOf_mul_self := by
    rw [show (2 : Matrix (Fin 2) (Fin 2) F) = 1 + 1 from one_add_one_eq_two.symm,
      mul_add, mul_one, ← two_smul F, smul_smul, mul_inv_cancel₀ h2, one_smul]
  mul_invOf_self := by
    rw [show (2 : Matrix (Fin 2) (Fin 2) F) = 1 + 1 from one_add_one_eq_two.symm,
      add_mul, one_mul, ← two_smul F, smul_smul, mul_inv_cancel₀ h2, one_smul]

/-- The Jordan product $A \circ B = \frac{1}{2}(AB + BA)$ on $M_2(\mathbb{F})$ over any field
$\mathbb{F}$ of characteristic $\neq 2$, defined via Mathlib's symmetrized algebra
`SymAlg (Matrix (Fin 2) (Fin 2) F)`. -/
def jordanMul {F : Type*} [Field F] [NeZero (2 : F)]
    (A B : Matrix (Fin 2) (Fin 2) F) : Matrix (Fin 2) (Fin 2) F :=
  let _ : Invertible (2 : Matrix (Fin 2) (Fin 2) F) :=
    invertibleTwoOfNeZero (NeZero.ne (2 : F))
  SymAlg.unsym (SymAlg.sym A * SymAlg.sym B)

theorem jordanMul_def {F : Type*} [Field F] [NeZero (2 : F)]
    (A B : Matrix (Fin 2) (Fin 2) F) :
    jordanMul A B =
      let _ : Invertible (2 : Matrix (Fin 2) (Fin 2) F) :=
        invertibleTwoOfNeZero (NeZero.ne (2 : F))
      SymAlg.unsym (SymAlg.sym A * SymAlg.sym B) := rfl

/-- Explicit formula $A \circ B = 2^{-1}(AB + BA)$ in $M_2(\mathbb{F})$ for
$\mathrm{char}(\mathbb{F}) \neq 2$. -/
theorem jordanMul_eq {F : Type*} [Field F] [NeZero (2 : F)]
    (A B : Matrix (Fin 2) (Fin 2) F) :
    jordanMul A B = (2 : F)⁻¹ • (A * B + B * A) := by
  let _ : Invertible (2 : Matrix (Fin 2) (Fin 2) F) :=
    invertibleTwoOfNeZero (NeZero.ne (2 : F))
  change SymAlg.unsym (SymAlg.sym A * SymAlg.sym B) = _
  rw [SymAlg.sym_mul_sym, SymAlg.unsym_sym]
  change ((2 : F)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) F)) * (A * B + B * A) = _
  rw [smul_mul_assoc, one_mul]

theorem jordanMul_comm {F : Type*} [Field F] [NeZero (2 : F)]
    (A B : Matrix (Fin 2) (Fin 2) F) :
    jordanMul A B = jordanMul B A := by
  rw [jordanMul_eq, jordanMul_eq, add_comm]

theorem jordanMul_self {F : Type*} [Field F] [NeZero (2 : F)]
    (A : Matrix (Fin 2) (Fin 2) F) :
    jordanMul A A = A ^ 2 := by
  let _ : Invertible (2 : Matrix (Fin 2) (Fin 2) F) :=
    invertibleTwoOfNeZero (NeZero.ne (2 : F))
  change SymAlg.unsym (SymAlg.sym A * SymAlg.sym A) = A ^ 2
  rw [← SymAlg.sym_mul_self, SymAlg.unsym_sym, sq]

theorem jordanMul_add_left {F : Type*} [Field F] [NeZero (2 : F)]
    (A B C : Matrix (Fin 2) (Fin 2) F) :
    jordanMul (A + B) C = jordanMul A C + jordanMul B C := by
  simp only [jordanMul_eq, add_mul, mul_add, smul_add]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply]
  ring

theorem jordanMul_add_right {F : Type*} [Field F] [NeZero (2 : F)]
    (A B C : Matrix (Fin 2) (Fin 2) F) :
    jordanMul A (B + C) = jordanMul A B + jordanMul A C := by
  simp only [jordanMul_eq, mul_add, add_mul, smul_add]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply]
  ring

theorem jordanMul_smul_left {F : Type*} [Field F] [NeZero (2 : F)]
    (c : F) (A B : Matrix (Fin 2) (Fin 2) F) :
    jordanMul (c • A) B = c • jordanMul A B := by
  rw [jordanMul_eq, jordanMul_eq, smul_mul_assoc, mul_smul_comm, ← smul_add, smul_comm]

theorem jordanMul_smul_right {F : Type*} [Field F] [NeZero (2 : F)]
    (c : F) (A B : Matrix (Fin 2) (Fin 2) F) :
    jordanMul A (c • B) = c • jordanMul A B := by
  rw [jordanMul_comm, jordanMul_smul_left, jordanMul_comm]

/-- $(M_2(\mathbb{F}), \circ)$ satisfies the Jordan identity $(A \circ B) \circ A^2 = A \circ
(B \circ A^2)$ for any field $\mathbb{F}$ with $\mathrm{char}(\mathbb{F}) \neq 2$. -/
theorem jordanMul_jordan_identity {F : Type*} [Field F] [NeZero (2 : F)]
    (A B : Matrix (Fin 2) (Fin 2) F) :
    jordanMul (jordanMul A B) (A ^ 2) = jordanMul A (jordanMul B (A ^ 2)) := by
  let _ : Invertible (2 : Matrix (Fin 2) (Fin 2) F) :=
    invertibleTwoOfNeZero (NeZero.ne (2 : F))
  have hsu (x : (Matrix (Fin 2) (Fin 2) F)ˢʸᵐ) : SymAlg.sym (SymAlg.unsym x) = x := rfl
  have hsq : SymAlg.sym (A ^ 2) = SymAlg.sym A * SymAlg.sym A := by
    rw [sq, ← SymAlg.sym_mul_self]
  change SymAlg.unsym (SymAlg.sym (SymAlg.unsym (SymAlg.sym A * SymAlg.sym B)) *
      SymAlg.sym (A ^ 2)) =
    SymAlg.unsym (SymAlg.sym A * SymAlg.sym (SymAlg.unsym (SymAlg.sym B * SymAlg.sym (A ^ 2))))
  rw [hsu, hsu, hsq]
  exact congrArg SymAlg.unsym (IsCommJordan.lmul_comm_rmul_rmul (SymAlg.sym A) (SymAlg.sym B))

/-- Non-associativity of the Jordan product on $M_2(\mathbb{F})$ over any field $\mathbb{F}$
with $\mathrm{char}(\mathbb{F}) \neq 2$. -/
theorem jordanMul_not_assoc {F : Type*} [Field F] [NeZero (2 : F)] :
    ∃ A B C : Matrix (Fin 2) (Fin 2) F,
      jordanMul (jordanMul A B) C ≠ jordanMul A (jordanMul B C) := by
  let E00 : Matrix (Fin 2) (Fin 2) F := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1
    | _, _ => 0
  let E01 : Matrix (Fin 2) (Fin 2) F := Matrix.of fun i j ↦ match i, j with
    | 0, 1 => 1
    | _, _ => 0
  refine ⟨E00, E00, E01, fun h ↦ ?_⟩
  have h01 := congrFun (congrFun h 0) 1
  have hE00_sq : E00 * E00 = E00 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [E00, Matrix.mul_apply, Fin.sum_univ_two]
  have hE00_01 : E00 * E01 = E01 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [E00, E01, Matrix.mul_apply, Fin.sum_univ_two]
  have hE01_00 : E01 * E00 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [E00, E01, Matrix.mul_apply, Fin.sum_univ_two]
  have hJ00 : jordanMul E00 E00 = E00 := by
    rw [jordanMul_self, sq, hE00_sq]
  have hJ01 : jordanMul E00 E01 = (2 : F)⁻¹ • E01 := by
    rw [jordanMul_eq, hE00_01, hE01_00, add_zero]
  have hE01_01 : E01 0 1 = 1 := rfl
  rw [hJ00, hJ01, jordanMul_smul_right, hJ01] at h01
  simp only [Matrix.smul_apply, smul_eq_mul, hE01_01, mul_one] at h01
  have h2 : (2 : F) ≠ 0 := NeZero.ne 2
  have hinv : (2 : F)⁻¹ = 1 := by
    have hmul := congrArg ((2 : F) * ·) h01
    rw [mul_inv_cancel₀ h2, ← mul_assoc, mul_inv_cancel₀ h2, one_mul] at hmul
    exact hmul.symm
  have h2eq1 : (2 : F) = 1 := by
    have hmul := congrArg ((2 : F) * ·) hinv
    simpa [mul_inv_cancel₀ h2] using hmul.symm
  have h10 : (1 : F) = 0 := by
    have : (1 : F) + 1 = 1 + 0 := by
      rw [one_add_one_eq_two, add_zero]
      exact h2eq1
    exact add_left_cancel this
  exact one_ne_zero h10

/-- Non-associativity of the Jordan product on $M_2(\mathbb{F})$ over any field $\mathbb{F}$
satisfying `(2 : F) ≠ 0`. -/
theorem jordanMul_not_assoc_of_two_ne_zero {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    let _ : NeZero (2 : F) := ⟨h2⟩
    ∃ A B C : Matrix (Fin 2) (Fin 2) F,
      jordanMul (jordanMul A B) C ≠ jordanMul A (jordanMul B C) := by
  let _ : NeZero (2 : F) := ⟨h2⟩
  exact jordanMul_not_assoc

/-- Invertibility witness for `(2 : Matrix (Fin 2) (Fin 2) ℚ)` used by the symmetrized Jordan
algebra `SymAlg (Matrix (Fin 2) (Fin 2) ℚ)`. -/
scoped instance instInvertibleTwoMatrixRat : Invertible (2 : Matrix (Fin 2) (Fin 2) ℚ) where
  invOf := (1 / 2 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ)
  invOf_mul_self := by
    rw [show (2 : Matrix (Fin 2) (Fin 2) ℚ) = 1 + 1 from one_add_one_eq_two.symm]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.one_apply] <;> norm_num
  mul_invOf_self := by
    rw [show (2 : Matrix (Fin 2) (Fin 2) ℚ) = 1 + 1 from one_add_one_eq_two.symm]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.one_apply] <;> norm_num

/-- The Jordan product $A \circ B = \frac{1}{2}(AB + BA)$ on $M_2(\mathbb{Q})$, defined via
Mathlib's symmetrized algebra `SymAlg (Matrix (Fin 2) (Fin 2) ℚ)`. -/
def jordanMulQ (A B : Matrix (Fin 2) (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  SymAlg.unsym (SymAlg.sym A * SymAlg.sym B)

theorem jordanMulQ_def (A B : Matrix (Fin 2) (Fin 2) ℚ) :
    jordanMulQ A B = SymAlg.unsym (SymAlg.sym A * SymAlg.sym B) := rfl

/-- Explicit formula $A \circ B = \frac{1}{2}(AB + BA)$ in $M_2(\mathbb{Q})$. -/
theorem jordanMulQ_eq (A B : Matrix (Fin 2) (Fin 2) ℚ) :
    jordanMulQ A B = (1 / 2 : ℚ) • (A * B + B * A) := by
  rw [jordanMulQ, SymAlg.sym_mul_sym, SymAlg.unsym_sym]
  have h2 : (⅟(2 : Matrix (Fin 2) (Fin 2) ℚ)) =
      (1 / 2 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ) := rfl
  rw [h2, smul_mul_assoc, one_mul]

theorem jordanMulQ_comm (A B : Matrix (Fin 2) (Fin 2) ℚ) :
    jordanMulQ A B = jordanMulQ B A := by
  rw [jordanMulQ, SymAlg.mul_comm, ← jordanMulQ]

theorem jordanMulQ_self (A : Matrix (Fin 2) (Fin 2) ℚ) :
    jordanMulQ A A = A ^ 2 := by
  rw [jordanMulQ, ← SymAlg.sym_mul_self, SymAlg.unsym_sym, sq]

theorem jordanMulQ_add_left (A B C : Matrix (Fin 2) (Fin 2) ℚ) :
    jordanMulQ (A + B) C = jordanMulQ A C + jordanMulQ B C := by
  simp only [jordanMulQ_eq, add_mul, mul_add, smul_add]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply]
  ring

theorem jordanMulQ_add_right (A B C : Matrix (Fin 2) (Fin 2) ℚ) :
    jordanMulQ A (B + C) = jordanMulQ A B + jordanMulQ A C := by
  simp only [jordanMulQ_eq, mul_add, add_mul, smul_add]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply]
  ring

theorem jordanMulQ_smul_left (c : ℚ) (A B : Matrix (Fin 2) (Fin 2) ℚ) :
    jordanMulQ (c • A) B = c • jordanMulQ A B := by
  rw [jordanMulQ_eq, jordanMulQ_eq, smul_mul_assoc, mul_smul_comm, ← smul_add, smul_comm]

theorem jordanMulQ_smul_right (c : ℚ) (A B : Matrix (Fin 2) (Fin 2) ℚ) :
    jordanMulQ A (c • B) = c • jordanMulQ A B := by
  rw [jordanMulQ_comm, jordanMulQ_smul_left, jordanMulQ_comm]

/-- $(M_2(\mathbb{Q}), \circ)$ satisfies the Jordan identity $(A \circ B) \circ A^2 = A \circ
(B \circ A^2)$. -/
theorem jordanMulQ_jordan_identity (A B : Matrix (Fin 2) (Fin 2) ℚ) :
    jordanMulQ (jordanMulQ A B) (A ^ 2) = jordanMulQ A (jordanMulQ B (A ^ 2)) := by
  have hsu (x : (Matrix (Fin 2) (Fin 2) ℚ)ˢʸᵐ) : SymAlg.sym (SymAlg.unsym x) = x := rfl
  have hsq : SymAlg.sym (A ^ 2) = SymAlg.sym A * SymAlg.sym A := by
    rw [sq, ← SymAlg.sym_mul_self]
  change SymAlg.unsym (SymAlg.sym (SymAlg.unsym (SymAlg.sym A * SymAlg.sym B)) *
      SymAlg.sym (A ^ 2)) =
    SymAlg.unsym (SymAlg.sym A * SymAlg.sym (SymAlg.unsym (SymAlg.sym B * SymAlg.sym (A ^ 2))))
  rw [hsu, hsu, hsq]
  exact congrArg SymAlg.unsym (IsCommJordan.lmul_comm_rmul_rmul (SymAlg.sym A) (SymAlg.sym B))

theorem jordanMulQ_eq_jordanMul (A B : Matrix (Fin 2) (Fin 2) ℚ) :
    jordanMulQ A B = jordanMul A B := by
  rw [jordanMulQ_eq, jordanMul_eq]
  norm_num

/-- Non-associativity of `jordanMulQ` on $M_2(\mathbb{Q})$. -/
theorem jordanMulQ_not_assoc :
    ∃ A B C : Matrix (Fin 2) (Fin 2) ℚ,
      jordanMulQ (jordanMulQ A B) C ≠ jordanMulQ A (jordanMulQ B C) := by
  simpa only [jordanMulQ_eq_jordanMul] using (jordanMul_not_assoc (F := ℚ))

/-- Predicate asserting that the Jordan product $A \circ B$ of two integer matrices has integer
entries. -/
def HasIntJordanMul (A B : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  ∃ J : Matrix (Fin 2) (Fin 2) ℤ, mat2ToRat J = jordanMulQ (mat2ToRat A) (mat2ToRat B)

theorem hasIntJordanMul_def (A B : Matrix (Fin 2) (Fin 2) ℤ) :
    HasIntJordanMul A B ↔
      ∃ J : Matrix (Fin 2) (Fin 2) ℤ, mat2ToRat J = jordanMulQ (mat2ToRat A) (mat2ToRat B) :=
  Iff.rfl

/-- The Jordan Diophantine relation $A \circ B + N = X^2$ for integer matrices
$A, B, N, X \in M_2(\mathbb{Z})$, evaluated via the Jordan product in $M_2(\mathbb{Q})$. -/
def JordanEq (A B N X : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  jordanMulQ (mat2ToRat A) (mat2ToRat B) + mat2ToRat N = mat2ToRat (X ^ 2)

theorem jordanEq_def (A B N X : Matrix (Fin 2) (Fin 2) ℤ) :
    JordanEq A B N X ↔
      jordanMulQ (mat2ToRat A) (mat2ToRat B) + mat2ToRat N = mat2ToRat (X ^ 2) :=
  Iff.rfl

/-- Integer matrix characterization of $A \circ B + N = X^2$: it holds if and only if
$AB + BA + 2N = 2X^2$ in $M_2(\mathbb{Z})$. -/
@[simp, grind =]
theorem jordanEq_iff (A B N X : Matrix (Fin 2) (Fin 2) ℤ) :
    JordanEq A B N X ↔ A * B + B * A + 2 • N = 2 • X ^ 2 := by
  rw [JordanEq, jordanMulQ_eq]
  constructor
  · intro h
    apply mat2ToRat_injective
    have h2 : (2 : ℚ) • ((1 / 2 : ℚ) • (mat2ToRat A * mat2ToRat B + mat2ToRat B * mat2ToRat A) +
        mat2ToRat N) = (2 : ℚ) • mat2ToRat (X ^ 2) := congrArg ((2 : ℚ) • ·) h
    rw [smul_add, smul_smul, show (2 : ℚ) * (1 / 2 : ℚ) = 1 by norm_num, one_smul] at h2
    simpa only [map_add, map_mul, mat2ToRat_two_smul] using h2
  · intro h
    have hq : mat2ToRat (A * B + B * A + 2 • N) = mat2ToRat (2 • X ^ 2) :=
      congrArg mat2ToRat h
    simp only [map_add, map_mul, mat2ToRat_two_smul] at hq
    have hhalf := congrArg ((1 / 2 : ℚ) • ·) hq
    rw [smul_add, smul_smul, smul_smul, show (1 / 2 : ℚ) * 2 = 1 by norm_num, one_smul,
      one_smul] at hhalf
    exact hhalf

theorem jordanEq_comm (A B N X : Matrix (Fin 2) (Fin 2) ℤ) :
    JordanEq A B N X ↔ JordanEq B A N X := by
  rw [JordanEq, JordanEq, jordanMulQ_comm]

/-- Whenever $A \circ B + N = X^2$ holds for integer matrices $N, X$, the Jordan product
$A \circ B$ automatically has integer entries. -/
theorem hasIntJordanMul_of_jordanEq {A B N X : Matrix (Fin 2) (Fin 2) ℤ}
    (h : JordanEq A B N X) : HasIntJordanMul A B := by
  refine ⟨X ^ 2 - N, ?_⟩
  rw [map_sub, ← h, add_sub_cancel_right]

/-- A family $(A_1, \ldots, A_m)$ in $M_2(\mathbb{Z})$ has the Jordan $D(N)$-property if for
every $i < j$ there exists $X_{ij} \in M_2(\mathbb{Z})$ with $A_i \circ A_j + N = X_{ij}^2$. -/
def HasJordanDNProperty (N : Matrix (Fin 2) (Fin 2) ℤ) {m : ℕ}
    (A : Fin m → Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  ∀ i j : Fin m, i < j → ∃ X : Matrix (Fin 2) (Fin 2) ℤ, JordanEq (A i) (A j) N X

theorem hasJordanDNProperty_def (N : Matrix (Fin 2) (Fin 2) ℤ) {m : ℕ}
    (A : Fin m → Matrix (Fin 2) (Fin 2) ℤ) :
    HasJordanDNProperty N A ↔
      ∀ i j : Fin m, i < j → ∃ X : Matrix (Fin 2) (Fin 2) ℤ, JordanEq (A i) (A j) N X :=
  Iff.rfl

theorem hasJordanDNProperty_iff_ne (N : Matrix (Fin 2) (Fin 2) ℤ) {m : ℕ}
    (A : Fin m → Matrix (Fin 2) (Fin 2) ℤ) :
    HasJordanDNProperty N A ↔
      ∀ i j : Fin m, i ≠ j → ∃ X : Matrix (Fin 2) (Fin 2) ℤ, JordanEq (A i) (A j) N X := by
  refine ⟨fun h i j hij ↦ ?_, fun h i j hij ↦ h i j hij.ne⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact h i j hlt
  · obtain ⟨X, hX⟩ := h j i hgt
    exact ⟨X, (jordanEq_comm _ _ _ _).mp hX⟩

/-- The Jordan $D(N)$-property is invariant under arbitrary permutations of the family. -/
theorem hasJordanDNProperty_perm {N : Matrix (Fin 2) (Fin 2) ℤ} {m : ℕ}
    {A : Fin m → Matrix (Fin 2) (Fin 2) ℤ} (h : HasJordanDNProperty N A)
    (σ : Equiv.Perm (Fin m)) : HasJordanDNProperty N (A ∘ σ) := by
  rw [hasJordanDNProperty_iff_ne] at h ⊢
  intro i j hij
  exact h (σ i) (σ j) (σ.injective.ne hij)

/-- A family $(A_1, \ldots, A_m)$ of distinct nonzero matrices in $M_2(\mathbb{Z})$ is a Jordan
$D(N)$-$m$-tuple if it satisfies the Jordan $D(N)$-property. -/
def IsJordanDNMTuple (N : Matrix (Fin 2) (Fin 2) ℤ) {m : ℕ}
    (A : Fin m → Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  Function.Injective A ∧ (∀ i, A i ≠ 0) ∧ HasJordanDNProperty N A

theorem isJordanDNMTuple_def (N : Matrix (Fin 2) (Fin 2) ℤ) {m : ℕ}
    (A : Fin m → Matrix (Fin 2) (Fin 2) ℤ) :
    IsJordanDNMTuple N A ↔
      Function.Injective A ∧ (∀ i, A i ≠ 0) ∧ HasJordanDNProperty N A :=
  Iff.rfl

/-- Jordan $D(N)$-$m$-tuples are invariant under arbitrary permutations of the family. -/
theorem isJordanDNMTuple_perm {N : Matrix (Fin 2) (Fin 2) ℤ} {m : ℕ}
    {A : Fin m → Matrix (Fin 2) (Fin 2) ℤ} (h : IsJordanDNMTuple N A)
    (σ : Equiv.Perm (Fin m)) : IsJordanDNMTuple N (A ∘ σ) :=
  ⟨h.1.comp σ.injective, fun i ↦ h.2.1 (σ i), hasJordanDNProperty_perm h.2.2 σ⟩

/-- Euler-type regular Jordan extension with `+`: if $A \circ B + N = R^2$, then
$(A, B, A + B + 2R)$ has the Jordan $D(N)$-property. -/
theorem hasJordanDNProperty_euler_add {A B N R : Matrix (Fin 2) (Fin 2) ℤ}
    (h : JordanEq A B N R) : HasJordanDNProperty N ![A, B, A + B + 2 • R] := by
  rw [jordanEq_iff] at h
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd hij (by decide)
  · exact ⟨R, (jordanEq_iff A B N R).mpr h⟩
  · refine ⟨A + R, (jordanEq_iff A (A + B + 2 • R) N (A + R)).mpr ?_⟩
    have hcalc : A * (A + B + 2 • R) + (A + B + 2 • R) * A + 2 • N =
        (A * B + B * A + 2 • N) + 2 • (A * A + A * R + R * A) := by
      simp only [mul_add, add_mul, two_smul]
      abel
    rw [hcalc, h]
    simp only [sq, mul_add, add_mul, two_smul]
    abel
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · refine ⟨B + R, (jordanEq_iff B (A + B + 2 • R) N (B + R)).mpr ?_⟩
    have hcalc : B * (A + B + 2 • R) + (A + B + 2 • R) * B + 2 • N =
        (A * B + B * A + 2 • N) + 2 • (B * B + B * R + R * B) := by
      simp only [mul_add, add_mul, two_smul]
      abel
    rw [hcalc, h]
    simp only [sq, mul_add, add_mul, two_smul]
    abel
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)

/-- Euler-type regular Jordan extension with `-`: if $A \circ B + N = R^2$, then
$(A, B, A + B - 2R)$ has the Jordan $D(N)$-property. -/
theorem hasJordanDNProperty_euler_sub {A B N R : Matrix (Fin 2) (Fin 2) ℤ}
    (h : JordanEq A B N R) : HasJordanDNProperty N ![A, B, A + B - 2 • R] := by
  have hneg : JordanEq A B N (-R) := by
    rw [jordanEq_iff] at h ⊢
    simpa [sq] using h
  have hext := hasJordanDNProperty_euler_add hneg
  have hvec : (![A, B, A + B + 2 • (-R)] : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ) =
      ![A, B, A + B - 2 • R] := by
    ext i
    fin_cases i <;> simp [sub_eq_add_neg]
  rwa [hvec] at hext

/-! ### 4. Nilpotent degenerate families, non-degeneracy, and unimodular conjugation -/

/-- Strictly upper-triangular nilpotent matrix $\begin{pmatrix} 0 & k \\ 0 & 0 \end{pmatrix}$. -/
def nilpotentMat (k : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  mkMat2 0 k 0 0

@[simp]
theorem nilpotentMat_mul (k₁ k₂ : ℤ) : nilpotentMat k₁ * nilpotentMat k₂ = 0 := by
  simp [nilpotentMat]

@[simp]
theorem jordanMulQ_nilpotentMat (k₁ k₂ : ℤ) :
    jordanMulQ (mat2ToRat (nilpotentMat k₁)) (mat2ToRat (nilpotentMat k₂)) = 0 := by
  rw [jordanMulQ_eq, ← map_mul, ← map_mul, nilpotentMat_mul, nilpotentMat_mul, map_zero,
    add_zero, smul_zero]

/-- For any $N \in M_2(\mathbb{Z})$ and any integers $k_1, \ldots, k_m$, the nilpotent family
$A_i = \begin{pmatrix} 0 & k_i \\ 0 & 0 \end{pmatrix}$ has the Jordan $D(N^2)$-property. -/
theorem hasJordanDNProperty_nilpotentFamily (N : Matrix (Fin 2) (Fin 2) ℤ) {m : ℕ}
    (k : Fin m → ℤ) :
    HasJordanDNProperty (N ^ 2) (fun i ↦ nilpotentMat (k i)) := by
  intro i j _
  refine ⟨N, ?_⟩
  rw [jordanEq_iff, nilpotentMat_mul, nilpotentMat_mul, zero_add, zero_add]

/-- When $k_1, \ldots, k_m$ are pairwise distinct and nonzero, the nilpotent family is a standard
$D(N^2)$-$m$-tuple of arbitrary length $m$. -/
theorem isStandardDNMTuple_nilpotentFamily (N : Matrix (Fin 2) (Fin 2) ℤ) {m : ℕ}
    {k : Fin m → ℤ} (hinj : Function.Injective k) (hne : ∀ i, k i ≠ 0) :
    IsStandardDNMTuple (N ^ 2) (fun i ↦ nilpotentMat (k i)) := by
  have hAinj : Function.Injective (fun i ↦ nilpotentMat (k i)) := by
    intro i j hij
    apply hinj
    have h01 := congrFun (congrFun hij 0) 1
    simpa [nilpotentMat] using h01
  have hAne : ∀ i, nilpotentMat (k i) ≠ 0 := by
    intro i h0
    apply hne i
    have h01 := congrFun (congrFun h0 0) 1
    simpa [nilpotentMat] using h01
  refine ⟨⟨hAinj, hAne, fun i j _ ↦ ⟨N, ?_⟩⟩, ⟨hAinj, hAne, fun i j _ ↦ ⟨N, ?_⟩⟩⟩
  · rw [nilpotentMat_mul, zero_add]
  · rw [nilpotentMat_mul, zero_add]

/-- When $k_1, \ldots, k_m$ are pairwise distinct and nonzero, the nilpotent family is a Jordan
$D(N^2)$-$m$-tuple of arbitrary length $m$. -/
theorem isJordanDNMTuple_nilpotentFamily (N : Matrix (Fin 2) (Fin 2) ℤ) {m : ℕ}
    {k : Fin m → ℤ} (hinj : Function.Injective k) (hne : ∀ i, k i ≠ 0) :
    IsJordanDNMTuple (N ^ 2) (fun i ↦ nilpotentMat (k i)) := by
  have hstd := isStandardDNMTuple_nilpotentFamily N hinj hne
  exact ⟨hstd.1.1, hstd.1.2.1, hasJordanDNProperty_nilpotentFamily N k⟩

/-- A Jordan $D(N)$-$m$-tuple $(A_1, \ldots, A_m)$ is non-degenerate if all pairwise Jordan
products $A_i \circ A_j$ ($i \neq j$) are nonzero. -/
def IsNonDegenerateJordanDNMTuple (N : Matrix (Fin 2) (Fin 2) ℤ) {m : ℕ}
    (A : Fin m → Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  IsJordanDNMTuple N A ∧
    ∀ i j : Fin m, i ≠ j → jordanMulQ (mat2ToRat (A i)) (mat2ToRat (A j)) ≠ 0

theorem isNonDegenerateJordanDNMTuple_def (N : Matrix (Fin 2) (Fin 2) ℤ) {m : ℕ}
    (A : Fin m → Matrix (Fin 2) (Fin 2) ℤ) :
    IsNonDegenerateJordanDNMTuple N A ↔
      IsJordanDNMTuple N A ∧
        ∀ i j : Fin m, i ≠ j → jordanMulQ (mat2ToRat (A i)) (mat2ToRat (A j)) ≠ 0 :=
  Iff.rfl

/-- Non-degenerate Jordan $D(N)$-$m$-tuples are invariant under arbitrary permutations. -/
theorem isNonDegenerateJordanDNMTuple_perm {N : Matrix (Fin 2) (Fin 2) ℤ} {m : ℕ}
    {A : Fin m → Matrix (Fin 2) (Fin 2) ℤ} (h : IsNonDegenerateJordanDNMTuple N A)
    (σ : Equiv.Perm (Fin m)) : IsNonDegenerateJordanDNMTuple N (A ∘ σ) :=
  ⟨isJordanDNMTuple_perm h.1 σ, fun i j hij ↦ h.2 (σ i) (σ j) (σ.injective.ne hij)⟩

/-- Any nilpotent family of length $m \ge 2$ is degenerate. -/
theorem not_isNonDegenerateJordanDNMTuple_nilpotentFamily (N : Matrix (Fin 2) (Fin 2) ℤ) {m : ℕ}
    (hm : 2 ≤ m) (k : Fin m → ℤ) :
    ¬ IsNonDegenerateJordanDNMTuple (N ^ 2) (fun i ↦ nilpotentMat (k i)) := by
  intro h
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by
    intro heq
    have hv : (0 : ℕ) = 1 := congrArg Fin.val heq
    omega
  exact h.2 i₀ i₁ hne (jordanMulQ_nilpotentMat (k i₀) (k i₁))

private lemma gl2_conj_mul (E : Matrix.GeneralLinearGroup (Fin 2) ℤ)
    (X Y : Matrix (Fin 2) (Fin 2) ℤ) :
    (E.1 * X * (E⁻¹).1) * (E.1 * Y * (E⁻¹).1) = E.1 * (X * Y) * (E⁻¹).1 := by
  have hinv : (E⁻¹).1 * E.1 = 1 := congrArg Units.val (inv_mul_cancel E)
  calc
    (E.1 * X * (E⁻¹).1) * (E.1 * Y * (E⁻¹).1)
      = E.1 * X * ((E⁻¹).1 * E.1) * Y * (E⁻¹).1 := by simp only [Matrix.mul_assoc]
    _ = E.1 * (X * Y) * (E⁻¹).1 := by rw [hinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]

private lemma gl2_conj_sq (E : Matrix.GeneralLinearGroup (Fin 2) ℤ)
    (X : Matrix (Fin 2) (Fin 2) ℤ) :
    (E.1 * X * (E⁻¹).1) ^ 2 = E.1 * X ^ 2 * (E⁻¹).1 := by
  rw [sq, sq, gl2_conj_mul]

private lemma gl2_conj_injective (E : Matrix.GeneralLinearGroup (Fin 2) ℤ) :
    Function.Injective fun X : Matrix (Fin 2) (Fin 2) ℤ ↦ E.1 * X * (E⁻¹).1 := by
  have hleft : (E⁻¹).1 * E.1 = 1 := congrArg Units.val (inv_mul_cancel E)
  intro X Y h
  have h1 : (E⁻¹).1 * (E.1 * X * (E⁻¹).1) * E.1 =
      (E⁻¹).1 * (E.1 * Y * (E⁻¹).1) * E.1 := congrArg (fun M ↦ (E⁻¹).1 * M * E.1) h
  have hcancel (Z : Matrix (Fin 2) (Fin 2) ℤ) :
      (E⁻¹).1 * (E.1 * Z * (E⁻¹).1) * E.1 = Z := by
    calc
      (E⁻¹).1 * (E.1 * Z * (E⁻¹).1) * E.1
        = ((E⁻¹).1 * E.1) * Z * ((E⁻¹).1 * E.1) := by simp only [Matrix.mul_assoc]
      _ = Z := by rw [hleft, Matrix.one_mul, Matrix.mul_one]
  rwa [hcancel X, hcancel Y] at h1

/-- Unimodular conjugation invariance of the Jordan $D(N)$-property: if $(A_1, \ldots, A_m)$ has
the Jordan $D(N)$-property and $E \in GL_2(\mathbb{Z})$, then $(E A_1 E^{-1}, \ldots,
E A_m E^{-1})$ has the Jordan $D(E N E^{-1})$-property. -/
theorem hasJordanDNProperty_conj (E : Matrix.GeneralLinearGroup (Fin 2) ℤ)
    {N : Matrix (Fin 2) (Fin 2) ℤ} {m : ℕ} {A : Fin m → Matrix (Fin 2) (Fin 2) ℤ}
    (h : HasJordanDNProperty N A) :
    HasJordanDNProperty (E.1 * N * (E⁻¹).1) (fun i ↦ E.1 * A i * (E⁻¹).1) := by
  intro i j hij
  obtain ⟨X, hX⟩ := h i j hij
  refine ⟨E.1 * X * (E⁻¹).1, ?_⟩
  rw [jordanEq_iff] at hX ⊢
  rw [gl2_conj_mul, gl2_conj_mul, gl2_conj_sq]
  have hlin : E.1 * (A i * A j) * (E⁻¹).1 + E.1 * (A j * A i) * (E⁻¹).1 +
      2 • (E.1 * N * (E⁻¹).1) = E.1 * (A i * A j + A j * A i + 2 • N) * (E⁻¹).1 := by
    simp only [Matrix.mul_add, Matrix.add_mul, two_smul]
  rw [hlin, hX]
  simp only [two_smul, Matrix.mul_add, Matrix.add_mul]

/-- Unimodular conjugation invariance of Jordan $D(N)$-$m$-tuples: if $(A_1, \ldots, A_m)$ is a
Jordan $D(N)$-$m$-tuple and $E \in GL_2(\mathbb{Z})$, then $(E A_1 E^{-1}, \ldots, E A_m E^{-1})$
is a Jordan $D(E N E^{-1})$-$m$-tuple. -/
theorem isJordanDNMTuple_conj (E : Matrix.GeneralLinearGroup (Fin 2) ℤ)
    {N : Matrix (Fin 2) (Fin 2) ℤ} {m : ℕ} {A : Fin m → Matrix (Fin 2) (Fin 2) ℤ}
    (h : IsJordanDNMTuple N A) :
    IsJordanDNMTuple (E.1 * N * (E⁻¹).1) (fun i ↦ E.1 * A i * (E⁻¹).1) := by
  refine ⟨fun i j hij ↦ h.1 (gl2_conj_injective E hij), fun i h0 ↦ h.2.1 i ?_,
    hasJordanDNProperty_conj E h.2.2⟩
  apply gl2_conj_injective E
  simpa using h0

/-- Unimodular conjugation preserves non-degeneracy of Jordan $D(N)$-$m$-tuples. -/
theorem isNonDegenerateJordanDNMTuple_conj (E : Matrix.GeneralLinearGroup (Fin 2) ℤ)
    {N : Matrix (Fin 2) (Fin 2) ℤ} {m : ℕ} {A : Fin m → Matrix (Fin 2) (Fin 2) ℤ}
    (h : IsNonDegenerateJordanDNMTuple N A) :
    IsNonDegenerateJordanDNMTuple (E.1 * N * (E⁻¹).1) (fun i ↦ E.1 * A i * (E⁻¹).1) := by
  refine ⟨isJordanDNMTuple_conj E h.1, fun i j hij h0 ↦ h.2 i j hij ?_⟩
  have hconj : mat2ToRat ((E.1 * A i * (E⁻¹).1) * (E.1 * A j * (E⁻¹).1) +
      (E.1 * A j * (E⁻¹).1) * (E.1 * A i * (E⁻¹).1)) = 0 := by
    have hmul := congrArg ((2 : ℚ) • ·) h0
    rw [jordanMulQ_eq, smul_smul, show (2 : ℚ) * (1 / 2 : ℚ) = 1 by norm_num, one_smul,
      smul_zero] at hmul
    simpa only [map_add, map_mul, map_zero] using hmul
  have hinner : E.1 * (A i * A j + A j * A i) * (E⁻¹).1 = 0 := by
    have h1 : E.1 * (A i * A j) * (E⁻¹).1 + E.1 * (A j * A i) * (E⁻¹).1 = 0 := by
      have h0' : (E.1 * A i * (E⁻¹).1) * (E.1 * A j * (E⁻¹).1) +
          (E.1 * A j * (E⁻¹).1) * (E.1 * A i * (E⁻¹).1) = 0 :=
        mat2ToRat_injective (hconj.trans (map_zero mat2ToRat).symm)
      rwa [gl2_conj_mul, gl2_conj_mul] at h0'
    simpa only [Matrix.mul_add, Matrix.add_mul] using h1
  have hsum : A i * A j + A j * A i = 0 := by
    apply gl2_conj_injective E
    simpa using hinner
  rw [jordanMulQ_eq, ← map_mul, ← map_mul, ← map_add, hsum, map_zero, smul_zero]

/-- The unimodular matrix $E = \begin{pmatrix} 1 & k \\ m & 1 + km \end{pmatrix} \in
GL_2(\mathbb{Z})$ for integers $k, m$. -/
def unimodularConjGL (k m : ℤ) : Matrix.GeneralLinearGroup (Fin 2) ℤ where
  val := mkMat2 1 k m (1 + k * m)
  inv := mkMat2 (1 + k * m) (-k) (-m) 1
  val_inv := by
    rw [mkMat2_mul, ← mkMat2_one]
    congr 1 <;> ring
  inv_val := by
    rw [mkMat2_mul, ← mkMat2_one]
    congr 1 <;> ring

/-- Target matrix $N_m = \begin{pmatrix} 2(2 - m) & 2 \\ -2m^2 & 2(2 + m) \end{pmatrix}$
obtained by conjugating $\begin{pmatrix} 4 & 2 \\ 0 & 4 \end{pmatrix}$ by
`unimodularConjGL k m`. -/
def ex3N (m : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  mkMat2 (2 * (2 - m)) 2 (-2 * m ^ 2) (2 * (2 + m))

/-- The four conjugated matrices forming a Jordan $D(N_m)$-quadruple for arbitrary
$k, m \in \mathbb{Z}$. -/
def ex3Quadruple (k m : ℤ) : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => mkMat2 (-m) 1 (-m ^ 2) m
  | 1 => mkMat2 (-2 * (1 + 6 * k) * m) (2 * (1 + 6 * k))
      (-2 * m * (6 + m + 6 * k * m)) (2 * (6 + m + 6 * k * m))
  | 2 => mkMat2 (3 - 2 * m + 2 * k * m) (2 * (1 - k))
      (2 * m * (1 - m + k * m)) (1 + 2 * m - 2 * k * m)
  | 3 => mkMat2 (7 - m + 2 * k * m) (1 - 2 * k)
      (m * (2 - m + 2 * k * m)) (5 + m - 2 * k * m)

private def ex4BaseQuadruple : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => mkMat2 0 1 0 0
  | 1 => mkMat2 0 2 0 12
  | 2 => mkMat2 3 2 0 1
  | 3 => mkMat2 7 1 0 5

/-- Conjugating $\begin{pmatrix} 4 & 2 \\ 0 & 4 \end{pmatrix}$ by `unimodularConjGL k m` produces
`ex3N m`. -/
theorem unimodularConjGL_conj_ex4N (k m : ℤ) :
    (unimodularConjGL k m).1 * mkMat2 4 2 0 4 * (unimodularConjGL k m)⁻¹.1 = ex3N m := by
  change mkMat2 1 k m (1 + k * m) * mkMat2 4 2 0 4 * mkMat2 (1 + k * m) (-k) (-m) 1 = ex3N m
  simp only [mkMat2_mul, ex3N]
  congr 1 <;> ring

private lemma unimodularConjGL_conj_ex4Quadruple (k m : ℤ) :
    (fun i : Fin 4 ↦
      (unimodularConjGL k m).1 * ex4BaseQuadruple i * (unimodularConjGL k m)⁻¹.1) =
        ex3Quadruple k m := by
  ext i a b
  fin_cases i
  · change (mkMat2 1 k m (1 + k * m) * mkMat2 0 1 0 0 *
        mkMat2 (1 + k * m) (-k) (-m) 1) a b = (mkMat2 (-m) 1 (-m ^ 2) m) a b
    simp only [mkMat2_mul]; fin_cases a <;> fin_cases b <;> dsimp [mkMat2] <;> ring
  · change (mkMat2 1 k m (1 + k * m) * mkMat2 0 2 0 12 *
        mkMat2 (1 + k * m) (-k) (-m) 1) a b = (ex3Quadruple k m 1) a b
    simp only [ex3Quadruple, mkMat2_mul]; fin_cases a <;> fin_cases b <;> dsimp [mkMat2] <;> ring
  · change (mkMat2 1 k m (1 + k * m) * mkMat2 3 2 0 1 *
        mkMat2 (1 + k * m) (-k) (-m) 1) a b = (ex3Quadruple k m 2) a b
    simp only [ex3Quadruple, mkMat2_mul]; fin_cases a <;> fin_cases b <;> dsimp [mkMat2] <;> ring
  · change (mkMat2 1 k m (1 + k * m) * mkMat2 7 1 0 5 *
        mkMat2 (1 + k * m) (-k) (-m) 1) a b = (ex3Quadruple k m 3) a b
    simp only [ex3Quadruple, mkMat2_mul]; fin_cases a <;> fin_cases b <;> dsimp [mkMat2] <;> ring

private lemma jordanEq_mkMat2_of_entries {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ p q r s x y z w : ℤ}
    (h00 : a₁ * a₂ + b₁ * c₂ + (a₂ * a₁ + b₂ * c₁) + 2 * p = 2 * (x * x + y * z))
    (h01 : a₁ * b₂ + b₁ * d₂ + (a₂ * b₁ + b₂ * d₁) + 2 * q = 2 * (x * y + y * w))
    (h10 : c₁ * a₂ + d₁ * c₂ + (c₂ * a₁ + d₂ * c₁) + 2 * r = 2 * (z * x + w * z))
    (h11 : c₁ * b₂ + d₁ * d₂ + (c₂ * b₁ + d₂ * d₁) + 2 * s = 2 * (z * y + w * w)) :
    JordanEq (mkMat2 a₁ b₁ c₁ d₁) (mkMat2 a₂ b₂ c₂ d₂) (mkMat2 p q r s) (mkMat2 x y z w) := by
  rw [jordanEq_iff]
  simp only [mkMat2_mul, mkMat2_add, two_nsmul_mkMat2, mkMat2_sq]
  rw [mkMat2_inj]
  exact ⟨h00, h01, h10, h11⟩

private lemma isJordanDNMTuple_ex4Base :
    IsJordanDNMTuple (mkMat2 4 2 0 4) ex4BaseQuadruple := by
  refine ⟨fun i j hij ↦ ?_, fun i h0 ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> first | rfl | {
      simp only [ex4BaseQuadruple, mkMat2_inj] at hij
      omega
    }
  · fin_cases i <;> {
      simp only [ex4BaseQuadruple, ← mkMat2_zero, mkMat2_inj] at h0
      omega
    }
  · fin_cases i <;> fin_cases j
    · exact absurd hij (by decide)
    · exact ⟨mkMat2 2 2 0 2, jordanEq_mkMat2_of_entries rfl rfl rfl rfl⟩
    · exact ⟨mkMat2 2 1 0 2, jordanEq_mkMat2_of_entries rfl rfl rfl rfl⟩
    · exact ⟨mkMat2 2 2 0 2, jordanEq_mkMat2_of_entries rfl rfl rfl rfl⟩
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact ⟨mkMat2 2 3 0 4, jordanEq_mkMat2_of_entries rfl rfl rfl rfl⟩
    · exact ⟨mkMat2 2 2 0 8, jordanEq_mkMat2_of_entries rfl rfl rfl rfl⟩
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact ⟨mkMat2 5 2 0 3, jordanEq_mkMat2_of_entries rfl rfl rfl rfl⟩
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)

/-- For all $k, m \in \mathbb{Z}$, `ex3Quadruple k m` is a Jordan $D(N_m)$-quadruple in
$M_2(\mathbb{Z})$. -/
theorem isJordanDNMTuple_ex3Quadruple (k m : ℤ) :
    IsJordanDNMTuple (ex3N m) (ex3Quadruple k m) := by
  have hconj := isJordanDNMTuple_conj (unimodularConjGL k m) isJordanDNMTuple_ex4Base
  rwa [unimodularConjGL_conj_ex4N k m, unimodularConjGL_conj_ex4Quadruple k m] at hconj

private lemma jordanMulQ_mkMat2_ne_zero {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℤ}
    (h : mkMat2 (a₁ * a₂ + b₁ * c₂ + (a₂ * a₁ + b₂ * c₁))
      (a₁ * b₂ + b₁ * d₂ + (a₂ * b₁ + b₂ * d₁))
      (c₁ * a₂ + d₁ * c₂ + (c₂ * a₁ + d₂ * c₁))
      (c₁ * b₂ + d₁ * d₂ + (c₂ * b₁ + d₂ * d₁)) ≠ 0) :
    jordanMulQ (mat2ToRat (mkMat2 a₁ b₁ c₁ d₁))
      (mat2ToRat (mkMat2 a₂ b₂ c₂ d₂)) ≠ 0 := by
  intro h0
  apply h
  apply mat2ToRat_injective
  have hmul := congrArg ((2 : ℚ) • ·) h0
  rw [jordanMulQ_eq, smul_smul, show (2 : ℚ) * (1 / 2 : ℚ) = 1 by norm_num, one_smul,
    smul_zero] at hmul
  rw [← map_mul, ← map_mul, ← map_add, mkMat2_mul, mkMat2_mul, mkMat2_add] at hmul
  rwa [map_zero]

private lemma isNonDegenerateJordanDNMTuple_ex4Base :
    IsNonDegenerateJordanDNMTuple (mkMat2 4 2 0 4) ex4BaseQuadruple := by
  refine ⟨isJordanDNMTuple_ex4Base, fun i j hij ↦ ?_⟩
  have hlt : ∀ a b : Fin 4, a < b →
      jordanMulQ (mat2ToRat (ex4BaseQuadruple a)) (mat2ToRat (ex4BaseQuadruple b)) ≠ 0 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp only [ex4BaseQuadruple]
    all_goals first
      | exact absurd hab (by decide)
      | exact jordanMulQ_mkMat2_ne_zero (by rw [← mkMat2_zero, ne_eq, mkMat2_inj]; norm_num)
  rcases lt_or_gt_of_ne hij with hab | hba
  · exact hlt i j hab
  · rw [jordanMulQ_comm]
    exact hlt j i hba

/-- For all $k, m \in \mathbb{Z}$, `ex3Quadruple k m` is a non-degenerate Jordan $D(N_m)$-quadruple
in $M_2(\mathbb{Z})$. -/
theorem isNonDegenerateJordanDNMTuple_ex3Quadruple (k m : ℤ) :
    IsNonDegenerateJordanDNMTuple (ex3N m) (ex3Quadruple k m) := by
  have hconj := isNonDegenerateJordanDNMTuple_conj (unimodularConjGL k m)
    isNonDegenerateJordanDNMTuple_ex4Base
  rwa [unimodularConjGL_conj_ex4N k m, unimodularConjGL_conj_ex4Quadruple k m] at hconj

end Papers.arxiv_2608_29968
