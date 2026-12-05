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

public import Mathlib.LinearAlgebra.Matrix.Block
public import Papers.arxiv_2608_29968.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Upper-Triangular Jordan $D(N)$-$m$-Tuples in $UT_2(\mathbb{Z})$

This module formalizes Section 3.1 of the paper: the upper-triangular ring $UT_2(\mathbb{Z})$
via `Matrix.IsUpperTriangular`, closure under standard ring operations and over fields of
characteristic $\neq 2$ under the Jordan product, non-closure of the Jordan product in
$UT_2(\mathbb{Z})$, the square and Jordan product formulas on $UT_2(\mathbb{Z})$, the
non-upper-triangular square root example for $2I$, upper-triangular Jordan $D(N)$-$m$-tuples,
Euler-type regular extensions in $UT_2(\mathbb{Z})$, upper-right scaling invariance (Lemma 2)
including preservation of non-degeneracy, diagonal-swap symmetry, and Example 4.

## Main declarations

- `Papers.arxiv_2608_29968.mkUT`: constructor for upper-triangular $2 \times 2$ integer matrices.
- `Papers.arxiv_2608_29968.isUpperTriangular_iff_one_zero`,
  `Papers.arxiv_2608_29968.eq_mkUT_of_isUpperTriangular`,
  `Papers.arxiv_2608_29968.add_isUpperTriangular`,
  `Papers.arxiv_2608_29968.sub_isUpperTriangular`,
  `Papers.arxiv_2608_29968.neg_isUpperTriangular`,
  `Papers.arxiv_2608_29968.mul_isUpperTriangular`, `Papers.arxiv_2608_29968.mkUT_sq`,
  `Papers.arxiv_2608_29968.jordanMulQ_mkUT`,
  `Papers.arxiv_2608_29968.jordanMul_isUpperTriangular`,
  `Papers.arxiv_2608_29968.jordanMulQ_isUpperTriangular`: structural, closure, and algebraic
  identities in $UT_2$.
- `Papers.arxiv_2608_29968.not_hasIntJordanMul_ut_witness`: non-closure of the Jordan product
  in $UT_2(\mathbb{Z})$.
- `Papers.arxiv_2608_29968.two_identity_sq_in_mat2_not_ut`: $2I$ is a square in
  $M_2(\mathbb{Z})$ but not in $UT_2(\mathbb{Z})$.
- `Papers.arxiv_2608_29968.HasUTJordanDNProperty`,
  `Papers.arxiv_2608_29968.hasUTJordanDNProperty_euler_add`,
  `Papers.arxiv_2608_29968.hasUTJordanDNProperty_euler_sub`,
  `Papers.arxiv_2608_29968.IsUTJordanDNMTuple`,
  `Papers.arxiv_2608_29968.IsNonDegenerateUTJordanDNMTuple`,
  `Papers.arxiv_2608_29968.HasInfinitelyManyUTJordanDNQuadruples`,
  `Papers.arxiv_2608_29968.IsUTDiffOfSquares`: core upper-triangular Jordan $D(N)$ predicates
  and Euler-type regular extensions in $UT_2(\mathbb{Z})$.
- `Papers.arxiv_2608_29968.utJordanEq_iff`: entrywise characterization of
  $A \circ B + N = X^2$ for upper-triangular integer matrices.
- `Papers.arxiv_2608_29968.swapDiagUT`,
  `Papers.arxiv_2608_29968.hasUTJordanDNProperty_swapDiag`: anti-diagonal involution swapping
  the two diagonal entries while preserving the upper-triangular Jordan $D(N)$-property.
- `Papers.arxiv_2608_29968.scaleUT`, `Papers.arxiv_2608_29968.isUTJordanDNMTuple_scale`,
  `Papers.arxiv_2608_29968.isNonDegenerateUTJordanDNMTuple_scale`: Lemma 2 (scaling all
  upper-right entries by $m \neq 0$, including preservation of non-degeneracy).
- `Papers.arxiv_2608_29968.ex4N`, `Papers.arxiv_2608_29968.ex4Quadruple`,
  `Papers.arxiv_2608_29968.isUTJordanDNMTuple_ex4Quadruple`,
  `Papers.arxiv_2608_29968.not_isUTDiffOfSquares_ex4N`,
  `Papers.arxiv_2608_29968.ex4N_diff_of_squares_mat2`: Example 4.

## Source correspondence

- `Jordan_quadruples_11.tex` (`arXiv:2608.29968v1`), Section 3.1:
  - Ring closure & Jordan closure/non-closure in $UT_2$: `add_isUpperTriangular`,
    `sub_isUpperTriangular`, `neg_isUpperTriangular`, `mul_isUpperTriangular`,
    `jordanMul_isUpperTriangular`, `jordanMulQ_isUpperTriangular`,
    `not_hasIntJordanMul_ut_witness`.
  - Eq. `\eqref{kvadrat}` & $2I$ example: `mkUT_sq`, `jordanMulQ_mkUT`,
    `two_identity_sq_in_mat2_not_ut`.
  - Definition 4 & Euler regular extensions: `HasUTJordanDNProperty`,
    `hasUTJordanDNProperty_euler_add`, `hasUTJordanDNProperty_euler_sub`, `IsUTJordanDNMTuple`,
    `IsNonDegenerateUTJordanDNMTuple`.
  - `\label{lem:scale-m}` (Lemma 2): `scaleUT`, `hasUTJordanDNProperty_scale`,
    `isUTJordanDNMTuple_scale`, `isNonDegenerateUTJordanDNMTuple_scale`.
  - `\label{exa.duje}` (Example 4): `ex4N`, `ex4Quadruple`, `isUTJordanDNMTuple_ex4Quadruple`,
    `isNonDegenerateUTJordanDNMTuple_ex4Quadruple`, `not_isUTDiffOfSquares_ex4N`,
    `ex4N_diff_of_squares_mat2`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_29968

/-! ### 1. Upper-triangular $2 \times 2$ integer matrices -/

/-- Construct an upper-triangular $2 \times 2$ integer matrix
$\begin{pmatrix} a & b \\ 0 & c \end{pmatrix}$. -/
def mkUT (a b c : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  mkMat2 a b 0 c

theorem mkUT_def (a b c : ℤ) : mkUT a b c = mkMat2 a b 0 c := by rfl

@[simp, grind =]
theorem mkUT_apply_zero_zero (a b c : ℤ) : mkUT a b c 0 0 = a := by rfl

@[simp, grind =]
theorem mkUT_apply_zero_one (a b c : ℤ) : mkUT a b c 0 1 = b := by rfl

@[simp, grind =]
theorem mkUT_apply_one_zero (a b c : ℤ) : mkUT a b c 1 0 = 0 := by rfl

@[simp, grind =]
theorem mkUT_apply_one_one (a b c : ℤ) : mkUT a b c 1 1 = c := by rfl

/-- A $2 \times 2$ integer matrix is upper-triangular if and only if its $(1, 0)$ entry is zero. -/
theorem isUpperTriangular_iff_one_zero (M : Matrix (Fin 2) (Fin 2) ℤ) :
    M.IsUpperTriangular ↔ M 1 0 = 0 := by
  constructor
  · intro h
    exact h (by decide : (0 : Fin 2) < 1)
  · intro h i j hij
    fin_cases i <;> fin_cases j
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact h
    · exact absurd hij (by decide)

@[simp]
theorem mkUT_isUpperTriangular (a b c : ℤ) : (mkUT a b c).IsUpperTriangular := by
  rw [isUpperTriangular_iff_one_zero, mkUT_apply_one_zero]

/-- Every upper-triangular $2 \times 2$ integer matrix equals `mkUT` of its entries. -/
theorem eq_mkUT_of_isUpperTriangular {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : M.IsUpperTriangular) :
    M = mkUT (M 0 0) (M 0 1) (M 1 1) := by
  rw [isUpperTriangular_iff_one_zero] at hM
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · exact hM
  · rfl

/-- The sum of two upper-triangular $2 \times 2$ integer matrices is upper-triangular. -/
theorem add_isUpperTriangular {A B : Matrix (Fin 2) (Fin 2) ℤ}
    (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) : (A + B).IsUpperTriangular :=
  hA.add hB

/-- The difference of two upper-triangular $2 \times 2$ integer matrices is upper-triangular. -/
theorem sub_isUpperTriangular {A B : Matrix (Fin 2) (Fin 2) ℤ}
    (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) : (A - B).IsUpperTriangular :=
  hA.sub hB

/-- The negation of an upper-triangular $2 \times 2$ integer matrix is upper-triangular. -/
theorem neg_isUpperTriangular {A : Matrix (Fin 2) (Fin 2) ℤ}
    (hA : A.IsUpperTriangular) : (-A).IsUpperTriangular :=
  hA.neg

/-- The product of two upper-triangular $2 \times 2$ integer matrices is upper-triangular. -/
theorem mul_isUpperTriangular {A B : Matrix (Fin 2) (Fin 2) ℤ}
    (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) : (A * B).IsUpperTriangular :=
  hA.mul hB

theorem mkUT_inj {a₁ b₁ c₁ a₂ b₂ c₂ : ℤ} :
    mkUT a₁ b₁ c₁ = mkUT a₂ b₂ c₂ ↔ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  simp only [mkUT_def, mkMat2_inj, true_and]

@[simp]
theorem mkUT_zero : mkUT 0 0 0 = 0 := mkMat2_zero

@[simp]
theorem mkUT_one : mkUT 1 0 1 = 1 := mkMat2_one

@[simp]
theorem mkUT_add (a₁ b₁ c₁ a₂ b₂ c₂ : ℤ) :
    mkUT a₁ b₁ c₁ + mkUT a₂ b₂ c₂ = mkUT (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) := by
  simp [mkUT_def]

@[simp]
theorem mkUT_sub (a₁ b₁ c₁ a₂ b₂ c₂ : ℤ) :
    mkUT a₁ b₁ c₁ - mkUT a₂ b₂ c₂ = mkUT (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) := by
  simp [mkUT_def]

@[simp]
theorem mkUT_neg (a b c : ℤ) : -mkUT a b c = mkUT (-a) (-b) (-c) := by
  simp [mkUT_def]

@[simp]
theorem mkUT_mul (a₁ b₁ c₁ a₂ b₂ c₂ : ℤ) :
    mkUT a₁ b₁ c₁ * mkUT a₂ b₂ c₂ = mkUT (a₁ * a₂) (a₁ * b₂ + b₁ * c₂) (c₁ * c₂) := by
  simp [mkUT_def]

/-- Square formula in $UT_2(\mathbb{Z})$:
$\begin{pmatrix} a & b \\ 0 & c \end{pmatrix}^2 =
\begin{pmatrix} a^2 & b(a+c) \\ 0 & c^2 \end{pmatrix}$. -/
@[simp]
theorem mkUT_sq (a b c : ℤ) : mkUT a b c ^ 2 = mkUT (a ^ 2) (b * (a + c)) (c ^ 2) := by
  rw [sq, mkUT_mul, mkUT_inj]
  exact ⟨by ring, by ring, by ring⟩

/-- Jordan product formula in $UT_2(\mathbb{Q})$:
$\begin{pmatrix} a & b \\ 0 & c \end{pmatrix} \circ \begin{pmatrix} d & e \\ 0 & f \end{pmatrix}
= \begin{pmatrix} ad & \frac{1}{2}(e(a+c) + b(d+f)) \\ 0 & cf \end{pmatrix}$. -/
theorem jordanMulQ_mkUT (a b c d e f : ℤ) :
    jordanMulQ (mat2ToRat (mkUT a b c)) (mat2ToRat (mkUT d e f)) =
      mkMat2Q ((a * d : ℤ) : ℚ)
        ((1 / 2 : ℚ) * ((e : ℚ) * (a + c) + (b : ℚ) * (d + f))) 0 ((c * f : ℤ) : ℚ) := by
  rw [jordanMulQ_eq, mkUT_def, mkUT_def, mat2ToRat_mkMat2, mat2ToRat_mkMat2]
  simp only [mkMat2Q_mul, mkMat2Q_add, mkMat2Q_smul]
  rw [mkMat2Q_inj]
  push_cast
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- Over any field $\mathbb{F}$ with $\mathrm{char}(\mathbb{F}) \neq 2$, the Jordan product of
two upper-triangular $2 \times 2$ matrices is upper-triangular. -/
theorem jordanMul_isUpperTriangular {F : Type*} [Field F] [NeZero (2 : F)]
    {A B : Matrix (Fin 2) (Fin 2) F} (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) :
    (jordanMul A B).IsUpperTriangular := by
  rw [jordanMul_eq]
  intro i j hij
  have hi : i = 1 := Fin.ext (by have := i.isLt; have := j.isLt; have : j.1 < i.1 := hij; omega)
  have hj : j = 0 := Fin.ext (by have := i.isLt; have := j.isLt; have : j.1 < i.1 := hij; omega)
  subst hi hj
  have hA10 : A 1 0 = 0 := hA (by decide : (0 : Fin 2) < 1)
  have hB10 : B 1 0 = 0 := hB (by decide : (0 : Fin 2) < 1)
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
    hA10, hB10, mul_zero, zero_mul, add_zero, smul_zero]

/-- The Jordan product of two upper-triangular $2 \times 2$ rational matrices is
upper-triangular. -/
theorem jordanMulQ_isUpperTriangular {A B : Matrix (Fin 2) (Fin 2) ℚ}
    (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) :
    (jordanMulQ A B).IsUpperTriangular := by
  rw [jordanMulQ_eq_jordanMul]
  exact jordanMul_isUpperTriangular hA hB

/-- The Jordan product is not closed in $UT_2(\mathbb{Z})$: for example,
$\begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix} \circ \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$
has $(0, 1)$-entry $1/2 \notin \mathbb{Z}$. -/
theorem not_hasIntJordanMul_ut_witness :
    (mkUT 1 0 0).IsUpperTriangular ∧ (mkUT 0 1 0).IsUpperTriangular ∧
      ¬ HasIntJordanMul (mkUT 1 0 0) (mkUT 0 1 0) := by
  refine ⟨mkUT_isUpperTriangular 1 0 0, mkUT_isUpperTriangular 0 1 0, ?_⟩
  rintro ⟨J, hJ⟩
  have h01 := congrFun (congrFun hJ 0) 1
  rw [mat2ToRat_apply, jordanMulQ_mkUT, mkMat2Q_apply_zero_one] at h01
  norm_num at h01
  have htwoQ : ((2 * J 0 1 : ℤ) : ℚ) = (1 : ℚ) := by
    push_cast
    linarith
  have htwo : 2 * J 0 1 = 1 := Int.cast_injective htwoQ
  omega

/-- The matrix $2I \in UT_2(\mathbb{Z})$ is a square in $M_2(\mathbb{Z})$ (namely
$\begin{pmatrix} 0 & 2 \\ 1 & 0 \end{pmatrix}^2 = 2I$), yet has no square root in
$UT_2(\mathbb{Z})$. -/
theorem two_identity_sq_in_mat2_not_ut :
    mkMat2 0 2 1 0 ^ 2 = mkUT 2 0 2 ∧
      ¬ ∃ X : Matrix (Fin 2) (Fin 2) ℤ, X.IsUpperTriangular ∧ X ^ 2 = mkUT 2 0 2 := by
  refine ⟨?_, ?_⟩
  · rw [mkUT_def, mkMat2_sq, mkMat2_inj]
    norm_num
  · rintro ⟨X, hX, hsq⟩
    have h00 : (X 0 0) ^ 2 = 2 := by
      have hX' := eq_mkUT_of_isUpperTriangular hX
      rw [hX', mkUT_sq, mkUT_inj] at hsq
      exact hsq.1
    have hle : |X 0 0| ≤ 1 ∨ 2 ≤ |X 0 0| := by omega
    rcases hle with h1 | h2
    · have : (X 0 0) ^ 2 ≤ 1 := by nlinarith [abs_le.mp h1]
      omega
    · have : (X 0 0) ^ 2 ≥ 4 := by
        rcases le_abs.mp h2 with hpos | hneg <;> nlinarith
      omega

/-! ### 2. Upper-triangular Jordan $D(N)$-$m$-tuples and entrywise characterization -/

/-- Entrywise characterization of `JordanEq` for upper-triangular integer matrices:
$A \circ B + N = X^2$ holds if and only if $a_1 a_2 + p = x^2$, $d_1 d_2 + q = y^2$, and
$b_1(a_2 + d_2) + b_2(a_1 + d_1) + 2r = 2z(x + y)$. -/
theorem utJordanEq_iff (a₁ b₁ d₁ a₂ b₂ d₂ p r q x z y : ℤ) :
    JordanEq (mkUT a₁ b₁ d₁) (mkUT a₂ b₂ d₂) (mkUT p r q) (mkUT x z y) ↔
      a₁ * a₂ + p = x ^ 2 ∧
      d₁ * d₂ + q = y ^ 2 ∧
      b₁ * (a₂ + d₂) + b₂ * (a₁ + d₁) + 2 * r = 2 * z * (x + y) := by
  rw [jordanEq_iff, mkUT_mul, mkUT_mul, mkUT_add, mkUT_sq]
  rw [mkUT_def, mkUT_def, mkUT_def, two_nsmul_mkMat2, two_nsmul_mkMat2, mkMat2_add, mkMat2_inj]
  constructor
  · rintro ⟨h00, h01, _, h11⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h00, h11, h01⟩
    exact ⟨by linarith, by linarith, rfl, by linarith⟩

/-- A family $(A_1, \ldots, A_m)$ in $UT_2(\mathbb{Z})$ has the upper-triangular Jordan
$D(N)$-property if every $A_i$ is upper-triangular and for every $i < j$ there exists
$X_{ij} \in UT_2(\mathbb{Z})$ such that $A_i \circ A_j + N = X_{ij}^2$. -/
def HasUTJordanDNProperty (N : Matrix (Fin 2) (Fin 2) ℤ) {m : ℕ}
    (A : Fin m → Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  (∀ i, (A i).IsUpperTriangular) ∧
    ∀ i j : Fin m, i < j →
      ∃ X : Matrix (Fin 2) (Fin 2) ℤ, X.IsUpperTriangular ∧ JordanEq (A i) (A j) N X

theorem hasUTJordanDNProperty_def (N : Matrix (Fin 2) (Fin 2) ℤ) {m : ℕ}
    (A : Fin m → Matrix (Fin 2) (Fin 2) ℤ) :
    HasUTJordanDNProperty N A ↔
      (∀ i, (A i).IsUpperTriangular) ∧
        ∀ i j : Fin m, i < j →
          ∃ X : Matrix (Fin 2) (Fin 2) ℤ, X.IsUpperTriangular ∧ JordanEq (A i) (A j) N X :=
  Iff.rfl

theorem hasUTJordanDNProperty_iff_ne (N : Matrix (Fin 2) (Fin 2) ℤ) {m : ℕ}
    (A : Fin m → Matrix (Fin 2) (Fin 2) ℤ) :
    HasUTJordanDNProperty N A ↔
      (∀ i, (A i).IsUpperTriangular) ∧
        ∀ i j : Fin m, i ≠ j →
          ∃ X : Matrix (Fin 2) (Fin 2) ℤ, X.IsUpperTriangular ∧ JordanEq (A i) (A j) N X := by
  refine ⟨fun ⟨hut, h⟩ ↦ ⟨hut, fun i j hij ↦ ?_⟩, fun ⟨hut, h⟩ ↦ ⟨hut, fun i j hij ↦ h i j hij.ne⟩⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact h i j hlt
  · obtain ⟨X, hX, hJ⟩ := h j i hgt
    exact ⟨X, hX, (jordanEq_comm _ _ _ _).mp hJ⟩

theorem HasUTJordanDNProperty.hasJordanDNProperty {N : Matrix (Fin 2) (Fin 2) ℤ} {m : ℕ}
    {A : Fin m → Matrix (Fin 2) (Fin 2) ℤ} (h : HasUTJordanDNProperty N A) :
    HasJordanDNProperty N A := by
  intro i j hij
  obtain ⟨X, _, hJ⟩ := h.2 i j hij
  exact ⟨X, hJ⟩

theorem hasUTJordanDNProperty_perm {N : Matrix (Fin 2) (Fin 2) ℤ} {m : ℕ}
    {A : Fin m → Matrix (Fin 2) (Fin 2) ℤ} (h : HasUTJordanDNProperty N A)
    (σ : Equiv.Perm (Fin m)) : HasUTJordanDNProperty N (A ∘ σ) := by
  rw [hasUTJordanDNProperty_iff_ne] at h ⊢
  exact ⟨fun i ↦ h.1 (σ i), fun i j hij ↦ h.2 (σ i) (σ j) (σ.injective.ne hij)⟩

private lemma jordanEq_euler_add_left {A B N R : Matrix (Fin 2) (Fin 2) ℤ}
    (h : JordanEq A B N R) : JordanEq A (A + B + 2 • R) N (A + R) := by
  rw [jordanEq_iff] at h ⊢
  have hcalc : A * (A + B + 2 • R) + (A + B + 2 • R) * A + 2 • N =
      (A * B + B * A + 2 • N) + 2 • (A * A + A * R + R * A) := by
    simp only [mul_add, add_mul, two_smul]
    abel
  rw [hcalc, h]
  simp only [sq, mul_add, add_mul, two_smul]
  abel

/-- Euler-type regular Jordan extension with `+` in $UT_2(\mathbb{Z})$: if
$A, B, R \in UT_2(\mathbb{Z})$ satisfy $A \circ B + N = R^2$, then
$(A, B, A + B + 2R)$ has the upper-triangular Jordan $D(N)$-property. -/
theorem hasUTJordanDNProperty_euler_add {A B N R : Matrix (Fin 2) (Fin 2) ℤ}
    (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) (hR : R.IsUpperTriangular)
    (h : JordanEq A B N R) : HasUTJordanDNProperty N ![A, B, A + B + 2 • R] := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i
    · exact hA
    · exact hB
    · rw [two_smul]
      exact add_isUpperTriangular (add_isUpperTriangular hA hB) (add_isUpperTriangular hR hR)
  · fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    · exact ⟨R, hR, h⟩
    · exact ⟨A + R, add_isUpperTriangular hA hR, jordanEq_euler_add_left h⟩
    · refine ⟨B + R, add_isUpperTriangular hB hR, ?_⟩
      rw [add_comm A B]
      exact jordanEq_euler_add_left ((jordanEq_comm A B N R).mp h)

/-- Euler-type regular Jordan extension with `-` in $UT_2(\mathbb{Z})$: if
$A, B, R \in UT_2(\mathbb{Z})$ satisfy $A \circ B + N = R^2$, then
$(A, B, A + B - 2R)$ has the upper-triangular Jordan $D(N)$-property. -/
theorem hasUTJordanDNProperty_euler_sub {A B N R : Matrix (Fin 2) (Fin 2) ℤ}
    (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) (hR : R.IsUpperTriangular)
    (h : JordanEq A B N R) : HasUTJordanDNProperty N ![A, B, A + B - 2 • R] := by
  have hneg : JordanEq A B N (-R) := by
    rw [jordanEq_iff] at h ⊢
    rw [neg_sq]
    exact h
  have hext := hasUTJordanDNProperty_euler_add hA hB (neg_isUpperTriangular hR) hneg
  rwa [smul_neg, ← sub_eq_add_neg] at hext

/-- An upper-triangular Jordan $D(N)$-$m$-tuple is a family of $m$ distinct nonzero matrices in
$UT_2(\mathbb{Z})$ having the upper-triangular Jordan $D(N)$-property. -/
def IsUTJordanDNMTuple (N : Matrix (Fin 2) (Fin 2) ℤ) {m : ℕ}
    (A : Fin m → Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  Function.Injective A ∧ (∀ i, A i ≠ 0) ∧ HasUTJordanDNProperty N A

theorem isUTJordanDNMTuple_def (N : Matrix (Fin 2) (Fin 2) ℤ) {m : ℕ}
    (A : Fin m → Matrix (Fin 2) (Fin 2) ℤ) :
    IsUTJordanDNMTuple N A ↔
      Function.Injective A ∧ (∀ i, A i ≠ 0) ∧ HasUTJordanDNProperty N A :=
  Iff.rfl

theorem IsUTJordanDNMTuple.isJordanDNMTuple {N : Matrix (Fin 2) (Fin 2) ℤ} {m : ℕ}
    {A : Fin m → Matrix (Fin 2) (Fin 2) ℤ} (h : IsUTJordanDNMTuple N A) :
    IsJordanDNMTuple N A :=
  ⟨h.1, h.2.1, h.2.2.hasJordanDNProperty⟩

theorem isUTJordanDNMTuple_perm {N : Matrix (Fin 2) (Fin 2) ℤ} {m : ℕ}
    {A : Fin m → Matrix (Fin 2) (Fin 2) ℤ} (h : IsUTJordanDNMTuple N A)
    (σ : Equiv.Perm (Fin m)) : IsUTJordanDNMTuple N (A ∘ σ) :=
  ⟨h.1.comp σ.injective, fun i ↦ h.2.1 (σ i), hasUTJordanDNProperty_perm h.2.2 σ⟩

/-- A non-degenerate upper-triangular Jordan $D(N)$-$m$-tuple is an upper-triangular Jordan
$D(N)$-$m$-tuple whose pairwise Jordan products are all nonzero. -/
def IsNonDegenerateUTJordanDNMTuple (N : Matrix (Fin 2) (Fin 2) ℤ) {m : ℕ}
    (A : Fin m → Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  IsUTJordanDNMTuple N A ∧
    ∀ i j : Fin m, i ≠ j → jordanMulQ (mat2ToRat (A i)) (mat2ToRat (A j)) ≠ 0

theorem isNonDegenerateUTJordanDNMTuple_def (N : Matrix (Fin 2) (Fin 2) ℤ) {m : ℕ}
    (A : Fin m → Matrix (Fin 2) (Fin 2) ℤ) :
    IsNonDegenerateUTJordanDNMTuple N A ↔
      IsUTJordanDNMTuple N A ∧
        ∀ i j : Fin m, i ≠ j → jordanMulQ (mat2ToRat (A i)) (mat2ToRat (A j)) ≠ 0 :=
  Iff.rfl

theorem IsNonDegenerateUTJordanDNMTuple.isNonDegenerateJordanDNMTuple
    {N : Matrix (Fin 2) (Fin 2) ℤ} {m : ℕ} {A : Fin m → Matrix (Fin 2) (Fin 2) ℤ}
    (h : IsNonDegenerateUTJordanDNMTuple N A) : IsNonDegenerateJordanDNMTuple N A :=
  ⟨h.1.isJordanDNMTuple, h.2⟩

/-- Predicate asserting that $N \in UT_2(\mathbb{Z})$ is representable as a difference of two
squares $N = K^2 - A_0^2$ with $K, A_0 \in UT_2(\mathbb{Z})$. -/
def IsUTDiffOfSquares (N : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  ∃ K A₀ : Matrix (Fin 2) (Fin 2) ℤ,
    K.IsUpperTriangular ∧ A₀.IsUpperTriangular ∧ N = K ^ 2 - A₀ ^ 2

theorem isUTDiffOfSquares_def (N : Matrix (Fin 2) (Fin 2) ℤ) :
    IsUTDiffOfSquares N ↔
      ∃ K A₀ : Matrix (Fin 2) (Fin 2) ℤ,
        K.IsUpperTriangular ∧ A₀.IsUpperTriangular ∧ N = K ^ 2 - A₀ ^ 2 :=
  Iff.rfl

/-- Predicate asserting that $N$ admits infinitely many distinct upper-triangular Jordan
$D(N)$-quadruples (as unordered $4$-element subsets of $UT_2(\mathbb{Z})$). -/
def HasInfinitelyManyUTJordanDNQuadruples (N : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  Set.Infinite {S : Finset (Matrix (Fin 2) (Fin 2) ℤ) |
    ∃ A : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ,
      IsUTJordanDNMTuple N A ∧ Finset.image A Finset.univ = S}

theorem hasInfinitelyManyUTJordanDNQuadruples_def (N : Matrix (Fin 2) (Fin 2) ℤ) :
    HasInfinitelyManyUTJordanDNQuadruples N ↔
      Set.Infinite {S : Finset (Matrix (Fin 2) (Fin 2) ℤ) |
        ∃ A : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ,
          IsUTJordanDNMTuple N A ∧ Finset.image A Finset.univ = S} :=
  Iff.rfl

/-! ### 3. Diagonal-swap involution and upper-right scaling (Lemma 2) -/

/-- Diagonal-swap involution on $UT_2(\mathbb{Z})$:
$\begin{pmatrix} a & b \\ 0 & d \end{pmatrix} \mapsto
\begin{pmatrix} d & b \\ 0 & a \end{pmatrix}$. -/
def swapDiagUT (M : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  mkUT (M 1 1) (M 0 1) (M 0 0)

theorem swapDiagUT_def (M : Matrix (Fin 2) (Fin 2) ℤ) :
    swapDiagUT M = mkUT (M 1 1) (M 0 1) (M 0 0) := by rfl

@[simp]
theorem swapDiagUT_mkUT (a b c : ℤ) : swapDiagUT (mkUT a b c) = mkUT c b a := by rfl

@[simp]
theorem swapDiagUT_isUpperTriangular (M : Matrix (Fin 2) (Fin 2) ℤ) :
    (swapDiagUT M).IsUpperTriangular :=
  mkUT_isUpperTriangular _ _ _

/-- Swapping the two diagonal entries preserves the upper-triangular Jordan $D(N)$-property. -/
theorem hasUTJordanDNProperty_swapDiag {p r q : ℤ} {m : ℕ}
    {A : Fin m → Matrix (Fin 2) (Fin 2) ℤ}
    (h : HasUTJordanDNProperty (mkUT p r q) A) :
    HasUTJordanDNProperty (mkUT q r p) (fun i ↦ swapDiagUT (A i)) := by
  refine ⟨fun i ↦ swapDiagUT_isUpperTriangular (A i), fun i j hij ↦ ?_⟩
  obtain ⟨X, hX, hJ⟩ := h.2 i j hij
  refine ⟨swapDiagUT X, swapDiagUT_isUpperTriangular X, ?_⟩
  have hAi := eq_mkUT_of_isUpperTriangular (h.1 i)
  have hAj := eq_mkUT_of_isUpperTriangular (h.1 j)
  have hX' := eq_mkUT_of_isUpperTriangular hX
  rw [hAi, hAj, hX'] at hJ
  rw [utJordanEq_iff] at hJ
  dsimp only
  rw [swapDiagUT_def, swapDiagUT_def, swapDiagUT_def, utJordanEq_iff]
  refine ⟨hJ.2.1, hJ.1, ?_⟩
  linarith [hJ.2.2]

/-- Scale the upper-right entry of a $2 \times 2$ upper-triangular matrix by $k \in \mathbb{Z}$:
$\begin{pmatrix} a & b \\ 0 & c \end{pmatrix} \mapsto
\begin{pmatrix} a & kb \\ 0 & c \end{pmatrix}$. -/
def scaleUT (k : ℤ) (M : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  mkUT (M 0 0) (k * M 0 1) (M 1 1)

theorem scaleUT_def (k : ℤ) (M : Matrix (Fin 2) (Fin 2) ℤ) :
    scaleUT k M = mkUT (M 0 0) (k * M 0 1) (M 1 1) := by rfl

@[simp]
theorem scaleUT_mkUT (k a b c : ℤ) : scaleUT k (mkUT a b c) = mkUT a (k * b) c := by rfl

@[simp]
theorem scaleUT_isUpperTriangular (k : ℤ) (M : Matrix (Fin 2) (Fin 2) ℤ) :
    (scaleUT k M).IsUpperTriangular :=
  mkUT_isUpperTriangular _ _ _

/-- Scaling all upper-right entries by any integer $k$ preserves the upper-triangular Jordan
$D(N)$-property (with the upper-right entry of $N$ scaled by $k$). -/
theorem hasUTJordanDNProperty_scale {u r v : ℤ} {n : ℕ}
    {A : Fin n → Matrix (Fin 2) (Fin 2) ℤ}
    (h : HasUTJordanDNProperty (mkUT u r v) A) (k : ℤ) :
    HasUTJordanDNProperty (mkUT u (k * r) v) (fun i ↦ scaleUT k (A i)) := by
  refine ⟨fun i ↦ scaleUT_isUpperTriangular k (A i), fun i j hij ↦ ?_⟩
  obtain ⟨X, hX, hJ⟩ := h.2 i j hij
  refine ⟨scaleUT k X, scaleUT_isUpperTriangular k X, ?_⟩
  have hAi := eq_mkUT_of_isUpperTriangular (h.1 i)
  have hAj := eq_mkUT_of_isUpperTriangular (h.1 j)
  have hX' := eq_mkUT_of_isUpperTriangular hX
  rw [hAi, hAj, hX'] at hJ
  rw [utJordanEq_iff] at hJ
  dsimp only
  rw [scaleUT_def, scaleUT_def, scaleUT_def, utJordanEq_iff]
  refine ⟨hJ.1, hJ.2.1, ?_⟩
  calc
    k * A i 0 1 * (A j 0 0 + A j 1 1) + k * A j 0 1 * (A i 0 0 + A i 1 1) + 2 * (k * r)
      = k * (A i 0 1 * (A j 0 0 + A j 1 1) + A j 0 1 * (A i 0 0 + A i 1 1) + 2 * r) := by ring
    _ = k * (2 * X 0 1 * (X 0 0 + X 1 1)) := by rw [hJ.2.2]
    _ = 2 * (k * X 0 1) * (X 0 0 + X 1 1) := by ring

/-- Scaling invariance for upper-triangular Jordan $D(N)$-$n$-tuples: if $(A_1, \ldots, A_n)$
is an upper-triangular Jordan $D(N_r)$-$n$-tuple and $k \neq 0$, then scaling all upper-right
entries by $k$ yields an upper-triangular Jordan $D(N_{kr})$-$n$-tuple. -/
theorem isUTJordanDNMTuple_scale {u r v : ℤ} {n : ℕ}
    {A : Fin n → Matrix (Fin 2) (Fin 2) ℤ}
    (h : IsUTJordanDNMTuple (mkUT u r v) A) {k : ℤ} (hk : k ≠ 0) :
    IsUTJordanDNMTuple (mkUT u (k * r) v) (fun i ↦ scaleUT k (A i)) := by
  refine ⟨?_, ?_, hasUTJordanDNProperty_scale h.2.2 k⟩
  · intro i j hij
    apply h.1
    rw [eq_mkUT_of_isUpperTriangular (h.2.2.1 i), eq_mkUT_of_isUpperTriangular (h.2.2.1 j),
      mkUT_inj]
    dsimp only at hij
    rw [scaleUT_def, scaleUT_def, mkUT_inj] at hij
    exact ⟨hij.1, mul_left_cancel₀ hk hij.2.1, hij.2.2⟩
  · intro i h0
    apply h.2.1 i
    rw [eq_mkUT_of_isUpperTriangular (h.2.2.1 i), ← mkUT_zero, mkUT_inj]
    dsimp only at h0
    rw [scaleUT_def, ← mkUT_zero, mkUT_inj] at h0
    exact ⟨h0.1, (mul_eq_zero.mp h0.2.1).resolve_left hk, h0.2.2⟩

/-- Non-degeneracy preservation under Lemma 2 (`scaleUT`): if $(A_1, \ldots, A_n)$ is a
non-degenerate upper-triangular Jordan $D(N_r)$-$n$-tuple and $k \neq 0$, then scaling all
upper-right entries by $k$ yields a non-degenerate upper-triangular Jordan
$D(N_{kr})$-$n$-tuple. -/
theorem isNonDegenerateUTJordanDNMTuple_scale {u r v : ℤ} {n : ℕ}
    {A : Fin n → Matrix (Fin 2) (Fin 2) ℤ}
    (h : IsNonDegenerateUTJordanDNMTuple (mkUT u r v) A) {k : ℤ} (hk : k ≠ 0) :
    IsNonDegenerateUTJordanDNMTuple (mkUT u (k * r) v) (fun i ↦ scaleUT k (A i)) := by
  refine ⟨isUTJordanDNMTuple_scale h.1 hk, fun i j hij h0 ↦ h.2 i j hij ?_⟩
  have hAi := eq_mkUT_of_isUpperTriangular (h.1.2.2.1 i)
  have hAj := eq_mkUT_of_isUpperTriangular (h.1.2.2.1 j)
  have h00 := congrFun (congrFun h0 0) 0
  have h01 := congrFun (congrFun h0 0) 1
  have h11 := congrFun (congrFun h0 1) 1
  dsimp only at h00 h01 h11
  rw [hAi, hAj, scaleUT_mkUT, scaleUT_mkUT, jordanMulQ_mkUT] at h00 h01 h11
  simp only [mkMat2Q_apply_zero_zero, mkMat2Q_apply_zero_one, mkMat2Q_apply_one_one,
    Matrix.zero_apply] at h00 h01 h11
  have hkQ : (k : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have h01' :
      (1 / 2 : ℚ) * ((A j 0 1 : ℚ) * ((A i 0 0 : ℚ) + (A i 1 1 : ℚ)) +
        (A i 0 1 : ℚ) * ((A j 0 0 : ℚ) + (A j 1 1 : ℚ))) = 0 := by
    apply mul_left_cancel₀ hkQ
    calc
      (k : ℚ) * ((1 / 2 : ℚ) * ((A j 0 1 : ℚ) * ((A i 0 0 : ℚ) + (A i 1 1 : ℚ)) +
          (A i 0 1 : ℚ) * ((A j 0 0 : ℚ) + (A j 1 1 : ℚ))))
        = (1 / 2 : ℚ) * (((k * A j 0 1 : ℤ) : ℚ) * ((A i 0 0 : ℤ) + (A i 1 1 : ℤ)) +
            ((k * A i 0 1 : ℤ) : ℚ) * ((A j 0 0 : ℤ) + (A j 1 1 : ℤ))) := by
          push_cast; ring
      _ = 0 := h01
      _ = (k : ℚ) * 0 := by ring
  rw [hAi, hAj, jordanMulQ_mkUT]
  ext a b
  fin_cases a <;> fin_cases b
  · exact h00
  · exact h01'
  · rfl
  · exact h11

/-! ### 4. Explicit quadruple for $\begin{pmatrix} 4 & 2 \\ 0 & 4 \end{pmatrix}$ -/

/-- Target matrix $N = \begin{pmatrix} 4 & 2 \\ 0 & 4 \end{pmatrix} \in UT_2(\mathbb{Z})$. -/
def ex4N : Matrix (Fin 2) (Fin 2) ℤ :=
  mkUT 4 2 4

/-- Explicit family of four upper-triangular matrices for
$N = \begin{pmatrix} 4 & 2 \\ 0 & 4 \end{pmatrix}$. -/
def ex4Quadruple : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => mkUT 0 1 0
  | 1 => mkUT 0 2 12
  | 2 => mkUT 3 2 1
  | 3 => mkUT 7 1 5

/-- `ex4Quadruple` is an upper-triangular Jordan
$D(\begin{pmatrix} 4 & 2 \\ 0 & 4 \end{pmatrix})$-quadruple. -/
theorem isUTJordanDNMTuple_ex4Quadruple : IsUTJordanDNMTuple ex4N ex4Quadruple := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | {
      simp only [ex4Quadruple, mkUT_inj] at hij; omega
    }
  · intro i h0
    fin_cases i <;> {
      simp only [ex4Quadruple, ← mkUT_zero, mkUT_inj] at h0; omega
    }
  · intro i
    fin_cases i <;> exact mkUT_isUpperTriangular _ _ _
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd hij (by decide)
    · exact ⟨mkUT 2 2 2, mkUT_isUpperTriangular _ _ _,
        (utJordanEq_iff ..).mpr ⟨by norm_num, by norm_num, by norm_num⟩⟩
    · exact ⟨mkUT 2 1 2, mkUT_isUpperTriangular _ _ _,
        (utJordanEq_iff ..).mpr ⟨by norm_num, by norm_num, by norm_num⟩⟩
    · exact ⟨mkUT 2 2 2, mkUT_isUpperTriangular _ _ _,
        (utJordanEq_iff ..).mpr ⟨by norm_num, by norm_num, by norm_num⟩⟩
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact ⟨mkUT 2 3 4, mkUT_isUpperTriangular _ _ _,
        (utJordanEq_iff ..).mpr ⟨by norm_num, by norm_num, by norm_num⟩⟩
    · exact ⟨mkUT 2 2 8, mkUT_isUpperTriangular _ _ _,
        (utJordanEq_iff ..).mpr ⟨by norm_num, by norm_num, by norm_num⟩⟩
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact ⟨mkUT 5 2 3, mkUT_isUpperTriangular _ _ _,
        (utJordanEq_iff ..).mpr ⟨by norm_num, by norm_num, by norm_num⟩⟩
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)

/-- The upper-triangular Jordan $D(\begin{pmatrix} 4 & 2 \\ 0 & 4 \end{pmatrix})$-quadruple
`ex4Quadruple` is non-degenerate. -/
theorem isNonDegenerateUTJordanDNMTuple_ex4Quadruple :
    IsNonDegenerateUTJordanDNMTuple ex4N ex4Quadruple := by
  refine ⟨isUTJordanDNMTuple_ex4Quadruple, fun i j hij h0 ↦ ?_⟩
  have h01 := congrFun (congrFun h0 0) 1
  fin_cases i <;> fin_cases j <;>
    simp only [ex4Quadruple, jordanMulQ_mkUT, mkMat2Q_apply_zero_one, Matrix.zero_apply] at h01
  all_goals first | exact absurd rfl hij | norm_num at h01

private lemma sq_sub_sq_eq_four_mod_four {k a : ℤ} (h : k ^ 2 - a ^ 2 = 4) :
    k % 4 = 2 ∧ a % 4 = 0 := by
  have hk8 : k % 8 = 0 ∨ k % 8 = 1 ∨ k % 8 = 2 ∨ k % 8 = 3 ∨
      k % 8 = 4 ∨ k % 8 = 5 ∨ k % 8 = 6 ∨ k % 8 = 7 := by omega
  have ha8 : a % 8 = 0 ∨ a % 8 = 1 ∨ a % 8 = 2 ∨ a % 8 = 3 ∨
      a % 8 = 4 ∨ a % 8 = 5 ∨ a % 8 = 6 ∨ a % 8 = 7 := by omega
  have hsq : ∀ x : ℤ, (x ^ 2) % 16 = ((x % 8) ^ 2) % 16 := by
    intro x
    have hx : x = 8 * (x / 8) + x % 8 := by omega
    have hpow : x ^ 2 = 16 * (4 * (x / 8) ^ 2 + (x / 8) * (x % 8)) + (x % 8) ^ 2 := by
      calc x ^ 2 = (8 * (x / 8) + x % 8) ^ 2 := by rw [← hx]
        _ = 16 * (4 * (x / 8) ^ 2 + (x / 8) * (x % 8)) + (x % 8) ^ 2 := by ring
    rw [hpow]
    omega
  have hsub : ((k % 8) ^ 2 - (a % 8) ^ 2) % 16 = 4 := by
    have hk' := hsq k
    have ha' := hsq a
    omega
  rcases hk8 with hk8 | hk8 | hk8 | hk8 | hk8 | hk8 | hk8 | hk8 <;>
    rcases ha8 with ha8 | ha8 | ha8 | ha8 | ha8 | ha8 | ha8 | ha8 <;>
    rw [hk8, ha8] at hsub <;> norm_num at hsub <;> omega

/-- The matrix $N = \begin{pmatrix} 4 & 2 \\ 0 & 4 \end{pmatrix}$ cannot be represented as a
difference of two squares in $UT_2(\mathbb{Z})$. -/
theorem not_isUTDiffOfSquares_ex4N : ¬ IsUTDiffOfSquares ex4N := by
  rintro ⟨K, A₀, hK, hA₀, hN⟩
  rw [eq_mkUT_of_isUpperTriangular hK, eq_mkUT_of_isUpperTriangular hA₀, mkUT_sq, mkUT_sq,
    mkUT_sub, ex4N, mkUT_inj] at hN
  obtain ⟨h00, h01, h11⟩ := hN
  have ⟨hk0, ha0⟩ := sq_sub_sq_eq_four_mod_four h00.symm
  have ⟨hk1, ha1⟩ := sq_sub_sq_eq_four_mod_four h11.symm
  have h4k : 4 ∣ K 0 0 + K 1 1 := ⟨(K 0 0 + K 1 1) / 4, by omega⟩
  have h4a : 4 ∣ A₀ 0 0 + A₀ 1 1 := ⟨(A₀ 0 0 + A₀ 1 1) / 4, by omega⟩
  obtain ⟨u, hu⟩ := h4k
  obtain ⟨v, hv⟩ := h4a
  have h4 : 4 * (K 0 1 * u - A₀ 0 1 * v) = 2 := by
    rw [hu, hv] at h01
    linarith
  omega

/-- Five explicit representations of $N = \begin{pmatrix} 4 & 2 \\ 0 & 4 \end{pmatrix}$ as a
difference of two squares in $M_2(\mathbb{Z})$. -/
theorem ex4N_diff_of_squares_mat2 :
    ex4N = mkMat2 0 2 2 1 ^ 2 - mkMat2 0 0 2 1 ^ 2 ∧
    ex4N = mkMat2 0 3 2 1 ^ 2 - mkMat2 0 1 2 1 ^ 2 ∧
    ex4N = mkMat2 1 2 2 0 ^ 2 - mkMat2 1 0 2 0 ^ 2 ∧
    ex4N = mkMat2 1 3 2 0 ^ 2 - mkMat2 1 1 2 0 ^ 2 ∧
    ex4N = mkMat2 3 1 2 3 ^ 2 - mkMat2 2 1 3 2 ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [ex4N, mkUT_def, mkMat2_sq, mkMat2_sub, mkMat2_inj] <;> norm_num

end Papers.arxiv_2608_29968
