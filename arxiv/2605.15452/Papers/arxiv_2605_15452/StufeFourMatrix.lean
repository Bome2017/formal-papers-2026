module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Müller, "Explicitly combing hedgehogs
   over fields of Stufe 4", arXiv:2605.15452 (2026-05-14), https://arxiv.org/abs/2605.15452.
   Original paper copyright (c) 2026 Peter Müller, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Papers.arxiv_2605_15452.SphereVectorFields

import Mathlib.FieldTheory.Finite.Basic

/-!
# Explicit Unimodular Matrix Completion over Fields of Stufe at Most Four

For any commutative ring $R$ and $a, b, c, d \in R$, Peter Müller defines an explicit $3 \times 3$
matrix $M(a, b, c, d)$ over $R[x, y, z] = R[X, Y, Z] / (X^2 + Y^2 + Z^2 - 1)$ with first row
$(x, y, z)$ whose determinant reduces when $a^2 + b^2 + c^2 + d^2 = -1$ to the scalar
$2 a^2 (a^2 + d^2) (a^2 - b^2 - 2 a b c) \in R$. Combined with Pfister's power-of-two level theorem,
the bound $s(K) \le 2$ in prime characteristic, and the $(a, b)$-swap argument when $s(K) = 4$,
this produces explicit $\mathrm{SL}_3(K[x, y, z])$ completions of $(x, y, z)$ and nowhere-vanishing
algebraic tangent vector fields on $S(\bar{K})$ for all fields $K$ with `Ring.stufe K ≤ 4`.

## Main declarations

- `muellerPolyEntry1`–`muellerPolyEntry6`, `muellerPolyMatrix`, `muellerDetScalar`,
  `muellerCofactor1`, `muellerCofactor2`, `det_muellerPolyMatrix_sub_C`,
  `spherePoly_dvd_det_muellerPolyMatrix_sub_C`: polynomial matrix lift, scalar determinant formula,
  and exact two-cofactor identity in $R[X_0, X_1, X_2]$.
- `muellerEntry1`–`muellerEntry6`, `muellerMatrix`, `map_sphereQuotMk_muellerPolyMatrix`,
  `muellerMatrix_row_zero`, `det_muellerMatrix`, `det_muellerMatrix_eq_neg_printed`,
  `det_muellerMatrix_ne_printed_of_ne_zero`, `det_muellerMatrix_complex_I`,
  `det_muellerMatrix_complex_I_ne_printed`: coordinate-ring matrix, determinant evaluation, and
  characteristic-zero sign comparison.
- `stufe_le_four_iff`, `neg_one_mem_sumSqBounded_two_zmod_prime`, `stufe_zmod_prime_le_two`,
  `stufe_le_two_of_charP`, `charZero_of_two_lt_stufe`, `charZero_of_stufe_eq_four`,
  `two_ne_zero_of_stufe_eq_two`, `two_ne_zero_of_stufe_eq_four`: finite-Stufe $\le 4$ classification
  and characteristic-$0$ reduction for fields with `2 < Ring.stufe K`.
- `muellerSL3`, `coe_muellerSL3`, `muellerSL3_row_zero`, `muellerDetScalar_zero_zero_zero`,
  `det_muellerMatrix_zero_zero_zero`, `exists_mueller_sl3_of_stufe_eq_one`, `stufe_zmod_two`,
  `det_muellerMatrix_eq_zero_of_charP_two`, `det_muellerMatrix_zmod_two_eq_zero`,
  `exists_sq_add_sq_eq_neg_one_ne_zero_of_stufe_eq_two`, `muellerDetScalar_zero_zero`,
  `exists_mueller_sl3_of_stufe_eq_two`, `ne_zero_of_stufe_eq_four_of_sum_four_sq_eq_neg_one`,
  `sq_add_sq_ne_zero_of_stufe_eq_four_of_sum_four_sq_eq_neg_one`,
  `muellerDetScalar_ne_zero_or_swap`, `muellerStufeFourSL3`, `muellerStufeFourSL3_row_zero`,
  `exists_mueller_sl3_of_stufe_eq_four`, `exists_mueller_sl3_of_stufe_le_four_of_two_ne_zero`,
  `exists_sl3_sphereCoordRow_of_stufe_le_four`, `isCompletableRow_sphereCoordRow_of_stufe_le_four`,
  `exists_isNowhereVanishingAlgVecField_of_stufe_le_four`,
  `exists_isNowhereVanishingAlgVecField_algClosure_of_stufe_le_four`: Cases (a), (b), (c),
  unconditional $\mathrm{SL}_3$-completion, and sphere combing for `Ring.stufe K ≤ 4`.

## Source correspondence

- `combing.tex` (`arXiv:2605.15452`):
  - Section 1.1 (lines 104–106) and Section 3 (lines 300–301): `stufe_le_four_iff`,
    `stufe_zmod_prime_le_two`, `stufe_le_two_of_charP`, `charZero_of_two_lt_stufe`,
    `charZero_of_stufe_eq_four`.
  - Section 1.1, Theorem `\label{theo}` (lines 136–155) and Section 2 `\label{proof}`, Part 1
    (lines 252–274): `muellerPolyEntry1`–`muellerPolyEntry6`, `muellerPolyMatrix`,
    `muellerDetScalar`, `det_muellerPolyMatrix_sub_C`, `spherePoly_dvd_det_muellerPolyMatrix_sub_C`,
    `muellerEntry1`–`muellerEntry6`, `muellerMatrix`, `det_muellerMatrix`.
  - Section 1.1, Cases (a), (b), (c) (lines 156–169) and Section 1.2 (lines 197–220): `muellerSL3`,
    `exists_mueller_sl3_of_stufe_eq_one`, `exists_mueller_sl3_of_stufe_eq_two`,
    `muellerDetScalar_ne_zero_or_swap`, `muellerStufeFourSL3`,
    `exists_mueller_sl3_of_stufe_eq_four`, `exists_mueller_sl3_of_stufe_le_four_of_two_ne_zero`,
    `exists_sl3_sphereCoordRow_of_stufe_le_four`,
    `isCompletableRow_sphereCoordRow_of_stufe_le_four`,
    `exists_isNowhereVanishingAlgVecField_of_stufe_le_four`,
    `exists_isNowhereVanishingAlgVecField_algClosure_of_stufe_le_four`.

## Formalization Notes

- **Sign discrepancy in Theorem `\label{theo}` (`combing.tex`, line 153 vs. Section 2 line 268)**:
  Line 153 prints $\det(M) = 2 a^2 (a^2 + d^2) (2 a b c - a^2 + b^2)$, whereas the actual
  determinant in $K[x, y, z]$ when $a^2 + b^2 + c^2 + d^2 = -1$ is its negative
  $2 a^2 (a^2 + d^2) (a^2 - b^2 - 2 a b c)$, matching Section 2 line 268 (`det_muellerMatrix`,
  `det_muellerMatrix_eq_neg_printed`, `det_muellerMatrix_ne_printed_of_ne_zero`,
  `det_muellerMatrix_complex_I_ne_printed`).
- **Characteristic-$2$ specialization in Case (a) (`combing.tex`, lines 156–160)**:
  Over a field of characteristic $2$ (such as $\mathrm{ZMod}\,2$, where `Ring.stufe (ZMod 2) = 1`),
  the factor $2$ vanishes, so `muellerMatrix a b c d` has determinant $0$ (`stufe_zmod_two`,
  `det_muellerMatrix_eq_zero_of_charP_two`, `det_muellerMatrix_zmod_two_eq_zero`). Question
  `\label{que}` remains affirmative for all fields with `Ring.stufe K ≤ 4` via Zannier's matrix
  when `Ring.stufe K ≤ 2` (`exists_sl3_sphereCoordRow_of_stufe_le_four`).
-/

public section

namespace Papers.arxiv_2605_15452

/-! ### 1. Polynomial lift, cofactor identity, and determinant of Müller's matrix -/

section MuellerMatrixGeneral

open MvPolynomial

variable {R : Type*} [CommRing R]

/-- Polynomial lift $m_1(X, Y, Z) = (-2 a b c + a^2 - b^2) Y + (a^2 c - b^2 c + 2 a b) Z$. -/
noncomputable def muellerPolyEntry1 (a b c : R) : MvPolynomial (Fin 3) R :=
  C (-2 * a * b * c + a ^ 2 - b ^ 2) * X 1 + C (a ^ 2 * c - b ^ 2 * c + 2 * a * b) * X 2

theorem muellerPolyEntry1_def (a b c : R) :
    muellerPolyEntry1 a b c =
      C (-2 * a * b * c + a ^ 2 - b ^ 2) * X 1 +
        C (a ^ 2 * c - b ^ 2 * c + 2 * a * b) * X 2 := by rfl

/-- Polynomial lift $m_2(X, Y, Z)$ of entry $(1, 1)$ of Müller's matrix. -/
noncomputable def muellerPolyEntry2 (a b c d : R) : MvPolynomial (Fin 3) R :=
  C (a * b * c - a ^ 2 + c ^ 2 + 1) * X 0 + C (b * c ^ 2 + a * c + 2 * b) * X 1 +
    C (-a * c ^ 2 + b * c - 2 * a) * X 2 - C (a * c * d)

theorem muellerPolyEntry2_def (a b c d : R) :
    muellerPolyEntry2 a b c d =
      C (a * b * c - a ^ 2 + c ^ 2 + 1) * X 0 + C (b * c ^ 2 + a * c + 2 * b) * X 1 +
        C (-a * c ^ 2 + b * c - 2 * a) * X 2 - C (a * c * d) := by rfl

/-- Polynomial lift $m_3(X, Y, Z)$ of entry $(1, 2)$ of Müller's matrix. -/
noncomputable def muellerPolyEntry3 (a b c d : R) : MvPolynomial (Fin 3) R :=
  C (-a ^ 2 * c + c ^ 3 - a * b + c) * X 0 + C (2 * a * c ^ 2 + b * c + a) * X 1 +
    C (2 * b * c ^ 2 - a * c + b) * X 2 + C (a * d)

theorem muellerPolyEntry3_def (a b c d : R) :
    muellerPolyEntry3 a b c d =
      C (-a ^ 2 * c + c ^ 3 - a * b + c) * X 0 + C (2 * a * c ^ 2 + b * c + a) * X 1 +
        C (2 * b * c ^ 2 - a * c + b) * X 2 + C (a * d) := by rfl

/-- Polynomial lift $m_4(X, Y, Z) = (-a^2 b d - b^3 d) Z + 2 a^2 b c - a^3 + a b^2$. -/
noncomputable def muellerPolyEntry4 (a b c d : R) : MvPolynomial (Fin 3) R :=
  C (-a ^ 2 * b * d - b ^ 3 * d) * X 2 + C (2 * a ^ 2 * b * c - a ^ 3 + a * b ^ 2)

theorem muellerPolyEntry4_def (a b c d : R) :
    muellerPolyEntry4 a b c d =
      C (-a ^ 2 * b * d - b ^ 3 * d) * X 2 + C (2 * a ^ 2 * b * c - a ^ 3 + a * b ^ 2) := by rfl

/-- Polynomial lift $m_5(X, Y, Z)$ of entry $(2, 1)$ of Müller's matrix. -/
noncomputable def muellerPolyEntry5 (a b c d : R) : MvPolynomial (Fin 3) R :=
  C (a * b ^ 2 * d + b * c * d - a * d) * X 0 + C (b ^ 2 * c * d - 2 * a * b * d) * X 1 +
    C (-a * b * c * d + a ^ 2 * d + b ^ 2 * d) * X 2 +
    C (-a ^ 3 * b + a * b ^ 3 + a * b * c ^ 2 - a ^ 2 * c)

theorem muellerPolyEntry5_def (a b c d : R) :
    muellerPolyEntry5 a b c d =
      C (a * b ^ 2 * d + b * c * d - a * d) * X 0 + C (b ^ 2 * c * d - 2 * a * b * d) * X 1 +
        C (-a * b * c * d + a ^ 2 * d + b ^ 2 * d) * X 2 +
        C (-a ^ 3 * b + a * b ^ 3 + a * b * c ^ 2 - a ^ 2 * c) := by rfl

/-- Polynomial lift $m_6(X, Y, Z)$ of entry $(2, 2)$ of Müller's matrix. -/
noncomputable def muellerPolyEntry6 (a b c d : R) : MvPolynomial (Fin 3) R :=
  C (a ^ 2 * b * d + b * c ^ 2 * d - a * c * d) * X 0 + C (-a ^ 2 * d) * X 1 +
    C (2 * b ^ 2 * c * d - a * b * d) * X 2 + C (2 * a ^ 2 * b ^ 2 - a * b * c + a ^ 2)

theorem muellerPolyEntry6_def (a b c d : R) :
    muellerPolyEntry6 a b c d =
      C (a ^ 2 * b * d + b * c ^ 2 * d - a * c * d) * X 0 + C (-a ^ 2 * d) * X 1 +
        C (2 * b ^ 2 * c * d - a * b * d) * X 2 +
        C (2 * a ^ 2 * b ^ 2 - a * b * c + a ^ 2) := by rfl

/-- Polynomial $3 \times 3$ matrix lift over $R[X_0, X_1, X_2]$ with row $0$ equal to
$(X_0, X_1, X_2)$, row $1$ equal to $(m_1, m_2, m_3)$, and row $2$ equal to $(m_4, m_5, m_6)$. -/
noncomputable def muellerPolyMatrix (a b c d : R) :
    Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) R) :=
  Matrix.of ![![X 0, X 1, X 2],
    ![muellerPolyEntry1 a b c, muellerPolyEntry2 a b c d, muellerPolyEntry3 a b c d],
    ![muellerPolyEntry4 a b c d, muellerPolyEntry5 a b c d, muellerPolyEntry6 a b c d]]

theorem muellerPolyMatrix_def (a b c d : R) :
    muellerPolyMatrix a b c d = Matrix.of ![![X 0, X 1, X 2],
      ![muellerPolyEntry1 a b c, muellerPolyEntry2 a b c d, muellerPolyEntry3 a b c d],
      ![muellerPolyEntry4 a b c d, muellerPolyEntry5 a b c d, muellerPolyEntry6 a b c d]] := by rfl

@[simp]
theorem muellerPolyMatrix_row_zero (a b c d : R) :
    muellerPolyMatrix a b c d 0 = ![X 0, X 1, X 2] := by rfl

/-- Scalar determinant expression $2 a^2 (a^2 + d^2) (a^2 - b^2 - 2 a b c)$ to which the
determinant of Müller's matrix reduces modulo $X^2 + Y^2 + Z^2 - 1$ and
$a^2 + b^2 + c^2 + d^2 + 1$. -/
def muellerDetScalar (a b c d : R) : R :=
  2 * a ^ 2 * (a ^ 2 + d ^ 2) * (a ^ 2 - b ^ 2 - 2 * a * b * c)

theorem muellerDetScalar_def (a b c d : R) :
    muellerDetScalar a b c d = 2 * a ^ 2 * (a ^ 2 + d ^ 2) * (a ^ 2 - b ^ 2 - 2 * a * b * c) := by
  rfl

/-- Linear cofactor multiplying `spherePoly R` in
`(muellerPolyMatrix a b c d).det - C (muellerDetScalar a b c d)`. -/
noncomputable def muellerCofactor1 (a b c d : R) : MvPolynomial (Fin 3) R :=
  -C (a ^ 2 * (a ^ 2 - 2 * a * b * c - b ^ 2)) *
    (C (b * d) * X 0 - C d * X 1 - C (c * d) * X 2 + C (2 * b ^ 2 + 2 * c ^ 2 + 2))

theorem muellerCofactor1_def (a b c d : R) :
    muellerCofactor1 a b c d = -C (a ^ 2 * (a ^ 2 - 2 * a * b * c - b ^ 2)) *
      (C (b * d) * X 0 - C d * X 1 - C (c * d) * X 2 + C (2 * b ^ 2 + 2 * c ^ 2 + 2)) := by rfl

/-- Quadratic cofactor multiplying $C(a^2 + b^2 + c^2 + d^2 + 1)$ in
`(muellerPolyMatrix a b c d).det - C (muellerDetScalar a b c d)`. -/
noncomputable def muellerCofactor2 (a b c : R) : MvPolynomial (Fin 3) R :=
  -C (a * (a ^ 2 * b * c + a * b ^ 2 - a * c ^ 2 - a + b * c ^ 3 + b * c)) * X 0 ^ 2 +
    C (a * (a ^ 2 * c + 2 * a * b - b ^ 2 * c)) * X 0 * X 1 -
    C (a * (a ^ 2 - 2 * a * b * c + 2 * b ^ 2 * c ^ 2 + b ^ 2)) * X 0 * X 2 -
    C (a * b * (a ^ 2 + b ^ 2)) * X 1 * X 2 - C (a * b * c * (a ^ 2 + b ^ 2)) * X 2 ^ 2 -
    C (2 * a ^ 2 * (a ^ 2 - 2 * a * b * c - b ^ 2))

theorem muellerCofactor2_def (a b c : R) :
    muellerCofactor2 a b c =
      -C (a * (a ^ 2 * b * c + a * b ^ 2 - a * c ^ 2 - a + b * c ^ 3 + b * c)) * X 0 ^ 2 +
        C (a * (a ^ 2 * c + 2 * a * b - b ^ 2 * c)) * X 0 * X 1 -
        C (a * (a ^ 2 - 2 * a * b * c + 2 * b ^ 2 * c ^ 2 + b ^ 2)) * X 0 * X 2 -
        C (a * b * (a ^ 2 + b ^ 2)) * X 1 * X 2 - C (a * b * c * (a ^ 2 + b ^ 2)) * X 2 ^ 2 -
        C (2 * a ^ 2 * (a ^ 2 - 2 * a * b * c - b ^ 2)) := by rfl

/-- Exact polynomial cofactor identity over any commutative ring $R$:
$\det(\mathrm{muellerPolyMatrix}(a,b,c,d)) - 2 a^2 (a^2 + d^2) (a^2 - b^2 - 2 a b c)$ equals
`muellerCofactor1 a b c d * spherePoly R + muellerCofactor2 a b c * C (a^2 + b^2 + c^2 + d^2 + 1)`.
-/
theorem det_muellerPolyMatrix_sub_C (a b c d : R) :
    (muellerPolyMatrix a b c d).det - C (muellerDetScalar a b c d) =
      muellerCofactor1 a b c d * spherePoly R +
        muellerCofactor2 a b c * C (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + 1) := by
  rw [Matrix.det_fin_three, spherePoly_eq, muellerDetScalar_def, muellerCofactor1_def,
    muellerCofactor2_def]
  simp only [muellerPolyMatrix_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, muellerPolyEntry1_def, muellerPolyEntry2_def, muellerPolyEntry3_def,
    muellerPolyEntry4_def, muellerPolyEntry5_def, muellerPolyEntry6_def, map_add, map_sub,
    map_mul, map_pow, map_neg, map_one, map_ofNat]
  ring

/-- Whenever $a^2 + b^2 + c^2 + d^2 = -1$ in $R$, `spherePoly R` divides
`(muellerPolyMatrix a b c d).det - C (muellerDetScalar a b c d)`. -/
theorem spherePoly_dvd_det_muellerPolyMatrix_sub_C {a b c d : R}
    (habcd : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = -1) :
    spherePoly R ∣ (muellerPolyMatrix a b c d).det - C (muellerDetScalar a b c d) := by
  have hsum : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + 1 = 0 := by linear_combination habcd
  refine ⟨muellerCofactor1 a b c d, ?_⟩
  rw [det_muellerPolyMatrix_sub_C, hsum, map_zero, mul_zero, add_zero, mul_comm]

/-- Entry $(1, 0)$ of Müller's matrix in `SphereCoordRing R`. -/
noncomputable def muellerEntry1 (a b c : R) : SphereCoordRing R :=
  algebraMap R (SphereCoordRing R) (-2 * a * b * c + a ^ 2 - b ^ 2) * sphereCoordRow R 1 +
    algebraMap R (SphereCoordRing R) (a ^ 2 * c - b ^ 2 * c + 2 * a * b) * sphereCoordRow R 2

theorem muellerEntry1_def (a b c : R) :
    muellerEntry1 a b c =
      algebraMap R (SphereCoordRing R) (-2 * a * b * c + a ^ 2 - b ^ 2) * sphereCoordRow R 1 +
        algebraMap R (SphereCoordRing R) (a ^ 2 * c - b ^ 2 * c + 2 * a * b) *
          sphereCoordRow R 2 := by rfl

/-- Entry $(1, 1)$ of Müller's matrix in `SphereCoordRing R`. -/
noncomputable def muellerEntry2 (a b c d : R) : SphereCoordRing R :=
  algebraMap R (SphereCoordRing R) (a * b * c - a ^ 2 + c ^ 2 + 1) * sphereCoordRow R 0 +
    algebraMap R (SphereCoordRing R) (b * c ^ 2 + a * c + 2 * b) * sphereCoordRow R 1 +
    algebraMap R (SphereCoordRing R) (-a * c ^ 2 + b * c - 2 * a) * sphereCoordRow R 2 -
    algebraMap R (SphereCoordRing R) (a * c * d)

theorem muellerEntry2_def (a b c d : R) :
    muellerEntry2 a b c d =
      algebraMap R (SphereCoordRing R) (a * b * c - a ^ 2 + c ^ 2 + 1) * sphereCoordRow R 0 +
        algebraMap R (SphereCoordRing R) (b * c ^ 2 + a * c + 2 * b) * sphereCoordRow R 1 +
        algebraMap R (SphereCoordRing R) (-a * c ^ 2 + b * c - 2 * a) * sphereCoordRow R 2 -
        algebraMap R (SphereCoordRing R) (a * c * d) := by rfl

/-- Entry $(1, 2)$ of Müller's matrix in `SphereCoordRing R`. -/
noncomputable def muellerEntry3 (a b c d : R) : SphereCoordRing R :=
  algebraMap R (SphereCoordRing R) (-a ^ 2 * c + c ^ 3 - a * b + c) * sphereCoordRow R 0 +
    algebraMap R (SphereCoordRing R) (2 * a * c ^ 2 + b * c + a) * sphereCoordRow R 1 +
    algebraMap R (SphereCoordRing R) (2 * b * c ^ 2 - a * c + b) * sphereCoordRow R 2 +
    algebraMap R (SphereCoordRing R) (a * d)

theorem muellerEntry3_def (a b c d : R) :
    muellerEntry3 a b c d =
      algebraMap R (SphereCoordRing R) (-a ^ 2 * c + c ^ 3 - a * b + c) * sphereCoordRow R 0 +
        algebraMap R (SphereCoordRing R) (2 * a * c ^ 2 + b * c + a) * sphereCoordRow R 1 +
        algebraMap R (SphereCoordRing R) (2 * b * c ^ 2 - a * c + b) * sphereCoordRow R 2 +
        algebraMap R (SphereCoordRing R) (a * d) := by rfl

/-- Entry $(2, 0)$ of Müller's matrix in `SphereCoordRing R`. -/
noncomputable def muellerEntry4 (a b c d : R) : SphereCoordRing R :=
  algebraMap R (SphereCoordRing R) (-a ^ 2 * b * d - b ^ 3 * d) * sphereCoordRow R 2 +
    algebraMap R (SphereCoordRing R) (2 * a ^ 2 * b * c - a ^ 3 + a * b ^ 2)

theorem muellerEntry4_def (a b c d : R) :
    muellerEntry4 a b c d =
      algebraMap R (SphereCoordRing R) (-a ^ 2 * b * d - b ^ 3 * d) * sphereCoordRow R 2 +
        algebraMap R (SphereCoordRing R) (2 * a ^ 2 * b * c - a ^ 3 + a * b ^ 2) := by rfl

/-- Entry $(2, 1)$ of Müller's matrix in `SphereCoordRing R`. -/
noncomputable def muellerEntry5 (a b c d : R) : SphereCoordRing R :=
  algebraMap R (SphereCoordRing R) (a * b ^ 2 * d + b * c * d - a * d) * sphereCoordRow R 0 +
    algebraMap R (SphereCoordRing R) (b ^ 2 * c * d - 2 * a * b * d) * sphereCoordRow R 1 +
    algebraMap R (SphereCoordRing R) (-a * b * c * d + a ^ 2 * d + b ^ 2 * d) *
      sphereCoordRow R 2 +
    algebraMap R (SphereCoordRing R) (-a ^ 3 * b + a * b ^ 3 + a * b * c ^ 2 - a ^ 2 * c)

theorem muellerEntry5_def (a b c d : R) :
    muellerEntry5 a b c d =
      algebraMap R (SphereCoordRing R) (a * b ^ 2 * d + b * c * d - a * d) * sphereCoordRow R 0 +
        algebraMap R (SphereCoordRing R) (b ^ 2 * c * d - 2 * a * b * d) * sphereCoordRow R 1 +
        algebraMap R (SphereCoordRing R) (-a * b * c * d + a ^ 2 * d + b ^ 2 * d) *
          sphereCoordRow R 2 +
        algebraMap R (SphereCoordRing R)
          (-a ^ 3 * b + a * b ^ 3 + a * b * c ^ 2 - a ^ 2 * c) := by rfl

/-- Entry $(2, 2)$ of Müller's matrix in `SphereCoordRing R`. -/
noncomputable def muellerEntry6 (a b c d : R) : SphereCoordRing R :=
  algebraMap R (SphereCoordRing R) (a ^ 2 * b * d + b * c ^ 2 * d - a * c * d) *
      sphereCoordRow R 0 +
    algebraMap R (SphereCoordRing R) (-a ^ 2 * d) * sphereCoordRow R 1 +
    algebraMap R (SphereCoordRing R) (2 * b ^ 2 * c * d - a * b * d) * sphereCoordRow R 2 +
    algebraMap R (SphereCoordRing R) (2 * a ^ 2 * b ^ 2 - a * b * c + a ^ 2)

theorem muellerEntry6_def (a b c d : R) :
    muellerEntry6 a b c d =
      algebraMap R (SphereCoordRing R) (a ^ 2 * b * d + b * c ^ 2 * d - a * c * d) *
          sphereCoordRow R 0 +
        algebraMap R (SphereCoordRing R) (-a ^ 2 * d) * sphereCoordRow R 1 +
        algebraMap R (SphereCoordRing R) (2 * b ^ 2 * c * d - a * b * d) * sphereCoordRow R 2 +
        algebraMap R (SphereCoordRing R) (2 * a ^ 2 * b ^ 2 - a * b * c + a ^ 2) := by rfl

/-- Müller's explicit $3 \times 3$ matrix over `SphereCoordRing R` with first row $(x, y, z)$,
second row $(m_1, m_2, m_3)$, and third row $(m_4, m_5, m_6)$. -/
noncomputable def muellerMatrix (a b c d : R) : Matrix (Fin 3) (Fin 3) (SphereCoordRing R) :=
  Matrix.of ![sphereCoordRow R,
    ![muellerEntry1 a b c, muellerEntry2 a b c d, muellerEntry3 a b c d],
    ![muellerEntry4 a b c d, muellerEntry5 a b c d, muellerEntry6 a b c d]]

theorem muellerMatrix_def (a b c d : R) :
    muellerMatrix a b c d = Matrix.of ![sphereCoordRow R,
      ![muellerEntry1 a b c, muellerEntry2 a b c d, muellerEntry3 a b c d],
      ![muellerEntry4 a b c d, muellerEntry5 a b c d, muellerEntry6 a b c d]] := by rfl

@[simp]
theorem muellerMatrix_row_zero (a b c d : R) :
    muellerMatrix a b c d 0 = sphereCoordRow R := by rfl

/-- Mapping `muellerPolyMatrix a b c d` entrywise under `sphereQuotMk R` gives
`muellerMatrix a b c d`. -/
@[simp]
theorem map_sphereQuotMk_muellerPolyMatrix (a b c d : R) :
    (muellerPolyMatrix a b c d).map (sphereQuotMk R) = muellerMatrix a b c d := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [muellerPolyMatrix_def, muellerMatrix_def, muellerPolyEntry1_def, muellerPolyEntry2_def,
      muellerPolyEntry3_def, muellerPolyEntry4_def, muellerPolyEntry5_def, muellerPolyEntry6_def,
      muellerEntry1_def, muellerEntry2_def, muellerEntry3_def, muellerEntry4_def,
      muellerEntry5_def, muellerEntry6_def]

/-- Over any commutative ring $R$, if $a^2 + b^2 + c^2 + d^2 = -1$, then the determinant of
`muellerMatrix a b c d` in `SphereCoordRing R` equals
`algebraMap R (SphereCoordRing R) (muellerDetScalar a b c d)`. -/
theorem det_muellerMatrix {a b c d : R} (habcd : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = -1) :
    (muellerMatrix a b c d).det =
      algebraMap R (SphereCoordRing R) (muellerDetScalar a b c d) := by
  have hmap : muellerMatrix a b c d =
      (muellerPolyMatrix a b c d).map (sphereQuotMk R).toRingHom :=
    (map_sphereQuotMk_muellerPolyMatrix a b c d).symm
  have hdet : ((muellerPolyMatrix a b c d).map (sphereQuotMk R).toRingHom).det =
      sphereQuotMk R (muellerPolyMatrix a b c d).det :=
    (RingHom.map_det (sphereQuotMk R).toRingHom (muellerPolyMatrix a b c d)).symm
  rw [hmap, hdet, ← sphereQuotMk_C, sphereQuotMk_eq_iff_sub_dvd]
  exact spherePoly_dvd_det_muellerPolyMatrix_sub_C habcd

/-- Whenever $a^2 + b^2 + c^2 + d^2 = -1$ in $R$, the determinant of `muellerMatrix a b c d` is the
exact negative of the scalar $2 a^2 (a^2 + d^2) (2 a b c - a^2 + b^2)$. -/
theorem det_muellerMatrix_eq_neg_printed {a b c d : R}
    (habcd : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = -1) :
    (muellerMatrix a b c d).det =
      -algebraMap R (SphereCoordRing R)
        (2 * a ^ 2 * (a ^ 2 + d ^ 2) * (2 * a * b * c - a ^ 2 + b ^ 2)) := by
  rw [det_muellerMatrix habcd, ← map_neg]
  congr 1
  rw [muellerDetScalar_def]
  ring

end MuellerMatrixGeneral

section MuellerSignComparison

/-- Over any domain of characteristic zero, whenever $a^2 + b^2 + c^2 + d^2 = -1$ and
`muellerDetScalar a b c d ≠ 0`, the determinant of `muellerMatrix a b c d` differs from the
opposite-sign scalar $2 a^2 (a^2 + d^2) (2 a b c - a^2 + b^2)$. -/
theorem det_muellerMatrix_ne_printed_of_ne_zero {R : Type*} [CommRing R] [NoZeroDivisors R]
    [CharZero R] {a b c d : R} (habcd : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = -1)
    (hdet : muellerDetScalar a b c d ≠ 0) :
    (muellerMatrix a b c d).det ≠
      algebraMap R (SphereCoordRing R)
        (2 * a ^ 2 * (a ^ 2 + d ^ 2) * (2 * a * b * c - a ^ 2 + b ^ 2)) := by
  rw [det_muellerMatrix habcd]
  intro heq
  have hscalar := algebraMap_sphereCoordRing_injective R heq
  have htwo : (2 : R) * muellerDetScalar a b c d = 0 := by
    rw [muellerDetScalar_def] at hscalar ⊢
    linear_combination hscalar
  exact mul_ne_zero two_ne_zero hdet htwo

/-- Concrete evaluation at $(i, 0, 0, 0) \in \mathbb{C}^4$: the determinant of
`muellerMatrix Complex.I 0 0 0` in `SphereCoordRing ℂ` equals $-2$. -/
theorem det_muellerMatrix_complex_I :
    (muellerMatrix (Complex.I : ℂ) 0 0 0).det = algebraMap ℂ (SphereCoordRing ℂ) (-2) := by
  have hI : (Complex.I : ℂ) ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2 = -1 := by simp
  rw [det_muellerMatrix hI]
  congr 1
  simp [muellerDetScalar_def]

/-- Concrete sign-discrepancy witness over $\mathbb{C}$ at $(a, b, c, d) = (i, 0, 0, 0)$, where
$a^2 + b^2 + c^2 + d^2 = -1$: `muellerMatrix Complex.I 0 0 0` has determinant $-2 \ne 2$. -/
theorem det_muellerMatrix_complex_I_ne_printed :
    (muellerMatrix (Complex.I : ℂ) 0 0 0).det ≠
      algebraMap ℂ (SphereCoordRing ℂ)
        (2 * Complex.I ^ 2 * (Complex.I ^ 2 + 0 ^ 2) *
          (2 * Complex.I * 0 * 0 - Complex.I ^ 2 + 0 ^ 2)) := by
  have hI : (Complex.I : ℂ) ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2 = -1 := by simp
  refine det_muellerMatrix_ne_printed_of_ne_zero hI ?_
  simp [muellerDetScalar_def]

end MuellerSignComparison

/-! ### 2. Characteristic zero of fields of Stufe `> 2` and classification of `Stufe ≤ 4` -/

section CharacteristicAndStufeClassification

/-- Over any field $K$, `Ring.stufe K ≤ 4` holds if and only if `Ring.stufe K` is $1$, $2$, or $4$.
-/
theorem stufe_le_four_iff {K : Type*} [Field K] :
    Ring.stufe K ≤ 4 ↔ Ring.stufe K = 1 ∨ Ring.stufe K = 2 ∨ Ring.stufe K = 4 := by
  constructor
  · intro hle
    rcases Field.stufe_eq_top_or_exists_two_pow K with htop | ⟨k, hk⟩
    · rw [htop] at hle
      exact absurd hle (by decide)
    · have hk4 : 2 ^ k ≤ 4 :=
        Nat.cast_le.mp (show ((2 ^ k : ℕ) : ℕ∞) ≤ ((4 : ℕ) : ℕ∞) by simpa [hk] using hle)
      have hk_lt : k < 3 := by
        by_contra! hk3
        have hpow := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk3
        omega
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · exact .inl (by simpa using hk)
      · exact .inr (.inl (by simpa using hk))
      · exact .inr (.inr (by norm_num at hk; exact hk))
  · rintro (h | h | h) <;> rw [h] <;> decide

/-- Over `ZMod p` for any prime $p$, $-1$ is a sum of two squares. -/
theorem neg_one_mem_sumSqBounded_two_zmod_prime (p : ℕ) [Fact p.Prime] :
    (-1 : ZMod p) ∈ Ring.sumSqBounded (ZMod p) 2 := by
  rw [Ring.mem_sumSqBounded_two_iff]
  by_cases hp2 : p = 2
  · subst hp2
    exact ⟨1, 0, by simp⟩
  · have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
    have hcard : Fintype.card (ZMod p) % 2 = 1 := by
      rw [ZMod.card p]
      exact Nat.odd_iff.mp hp_odd
    have hf : (Polynomial.X ^ 2 : Polynomial (ZMod p)).degree = 2 := Polynomial.degree_X_pow 2
    have hg : (Polynomial.X ^ 2 + 1 : Polynomial (ZMod p)).degree = 2 := by
      rw [Polynomial.degree_add_eq_left_of_degree_lt]
      · exact Polynomial.degree_X_pow 2
      · rw [Polynomial.degree_one, Polynomial.degree_X_pow 2]
        decide
    obtain ⟨a, b, hab⟩ := FiniteField.exists_root_sum_quadratic hf hg hcard
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one] at hab
    exact ⟨a, b, by linear_combination -hab⟩

/-- For every prime $p$, the finite prime field `ZMod p` has `Ring.stufe (ZMod p) ≤ 2`. -/
theorem stufe_zmod_prime_le_two (p : ℕ) [Fact p.Prime] : Ring.stufe (ZMod p) ≤ 2 :=
  (Ring.stufe_le_nat_iff (m := 2) (by decide)).mpr (neg_one_mem_sumSqBounded_two_zmod_prime p)

/-- Every field $K$ of prime characteristic $p$ satisfies `Ring.stufe K ≤ 2`. -/
theorem stufe_le_two_of_charP {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    Ring.stufe K ≤ 2 :=
  (Ring.stufe_le_of_ringHom (ZMod.castHom dvd_rfl K)).trans (stufe_zmod_prime_le_two p)

/-- Every field $K$ with `2 < Ring.stufe K` has characteristic zero. -/
theorem charZero_of_two_lt_stufe {K : Type*} [Field K] (hs : 2 < Ring.stufe K) : CharZero K := by
  obtain ⟨p, _⟩ := CharP.exists K
  rcases CharP.char_is_prime_or_zero K p with hp | rfl
  · have : Fact p.Prime := ⟨hp⟩
    exact absurd (stufe_le_two_of_charP p (K := K)) (not_le_of_gt hs)
  · exact CharP.charP_to_charZero K

/-- Every field $K$ of Stufe $4$ has characteristic zero. -/
theorem charZero_of_stufe_eq_four {K : Type*} [Field K] (hs : Ring.stufe K = 4) : CharZero K :=
  charZero_of_two_lt_stufe (by rw [hs]; decide)

/-- In any field $K$ of Stufe $2$, $2 \ne 0$. -/
theorem two_ne_zero_of_stufe_eq_two {K : Type*} [Field K] (hs : Ring.stufe K = 2) :
    (2 : K) ≠ 0 := by
  intro h2
  have hs1 : Ring.stufe K = 1 :=
    Ring.stufe_eq_one_iff_isSquare_neg_one.mpr ⟨1, by linear_combination -h2⟩
  rw [hs] at hs1
  exact absurd hs1 (by decide)

/-- In any field $K$ of Stufe $4$, $2 \ne 0$. -/
theorem two_ne_zero_of_stufe_eq_four {K : Type*} [Field K] (hs : Ring.stufe K = 4) :
    (2 : K) ≠ 0 := by
  have := charZero_of_stufe_eq_four hs
  exact two_ne_zero

end CharacteristicAndStufeClassification

/-! ### 3. Explicit `SL₃(K[x, y, z])` completions and sphere combing for `Stufe ≤ 4` -/

section StufeLeFourCompletion

/-- Explicit matrix in $\mathrm{SL}_3(K[x, y, z])$ obtained from `muellerMatrix a b c d` by
rescaling row $1$ by `muellerDetScalar a b c d`⁻¹ whenever $a^2 + b^2 + c^2 + d^2 = -1$ and
`muellerDetScalar a b c d ≠ 0`. -/
noncomputable def muellerSL3 {K : Type*} [Field K] {a b c d : K}
    (habcd : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = -1) (hdet : muellerDetScalar a b c d ≠ 0) :
    Matrix.SpecialLinearGroup (Fin 3) (SphereCoordRing K) :=
  sl3OfUnitDet (muellerMatrix a b c d)
    ((Units.mk0 (muellerDetScalar a b c d) hdet).map (algebraMap K (SphereCoordRing K)).toMonoidHom)
    (by simpa using det_muellerMatrix habcd)

theorem muellerSL3_def {K : Type*} [Field K] {a b c d : K}
    (habcd : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = -1) (hdet : muellerDetScalar a b c d ≠ 0) :
    muellerSL3 habcd hdet = sl3OfUnitDet (muellerMatrix a b c d)
      ((Units.mk0 (muellerDetScalar a b c d) hdet).map
        (algebraMap K (SphereCoordRing K)).toMonoidHom)
      (by simpa using det_muellerMatrix habcd) := by rfl

@[simp]
theorem coe_muellerSL3 {K : Type*} [Field K] {a b c d : K}
    (habcd : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = -1) (hdet : muellerDetScalar a b c d ≠ 0) :
    (muellerSL3 habcd hdet : Matrix (Fin 3) (Fin 3) (SphereCoordRing K)) =
      scaleRowOne (algebraMap K (SphereCoordRing K) (muellerDetScalar a b c d)⁻¹)
        (muellerMatrix a b c d) := by
  have hinv : (↑(((Units.mk0 (muellerDetScalar a b c d) hdet).map
      (algebraMap K (SphereCoordRing K)).toMonoidHom)⁻¹) : SphereCoordRing K) =
      algebraMap K (SphereCoordRing K) (muellerDetScalar a b c d)⁻¹ := by
    rw [← map_inv]; rfl
  rw [muellerSL3_def, coe_sl3OfUnitDet, hinv]

@[simp]
theorem muellerSL3_row_zero {K : Type*} [Field K] {a b c d : K}
    (habcd : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = -1) (hdet : muellerDetScalar a b c d ≠ 0) :
    (muellerSL3 habcd hdet : Matrix (Fin 3) (Fin 3) (SphereCoordRing K)) 0 = sphereCoordRow K := by
  simp

/-- Stufe-$1$ scalar evaluation: when $a^2 = -1$, `muellerDetScalar a 0 0 0 = -2`. -/
theorem muellerDetScalar_zero_zero_zero {R : Type*} [CommRing R] {a : R} (ha : a ^ 2 = -1) :
    muellerDetScalar a 0 0 0 = -2 := by
  rw [muellerDetScalar_def]; linear_combination (2 * a ^ 4 - 2 * a ^ 2 + 2) * ha

/-- Stufe-$1$ determinant formula: when $a^2 = -1$, `muellerMatrix a 0 0 0` has determinant $-2$.
-/
theorem det_muellerMatrix_zero_zero_zero {R : Type*} [CommRing R] {a : R} (ha : a ^ 2 = -1) :
    (muellerMatrix a 0 0 0).det = algebraMap R (SphereCoordRing R) (-2) := by
  rw [det_muellerMatrix (by simpa using ha), muellerDetScalar_zero_zero_zero ha]

/-- Over `ZMod 2`, $-1 = 1^2$, so `Ring.stufe (ZMod 2) = 1`. -/
@[simp]
theorem stufe_zmod_two : Ring.stufe (ZMod 2) = 1 :=
  Ring.stufe_eq_one_iff_isSquare_neg_one.mpr ⟨1, by decide⟩

/-- Over any commutative ring $R$ of characteristic $2$, whenever $a^2 + b^2 + c^2 + d^2 = -1$,
the determinant of `muellerMatrix a b c d` vanishes in `SphereCoordRing R`. -/
theorem det_muellerMatrix_eq_zero_of_charP_two {R : Type*} [CommRing R] [CharP R 2] {a b c d : R}
    (habcd : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = -1) :
    (muellerMatrix a b c d).det = 0 := by
  rw [det_muellerMatrix habcd, muellerDetScalar_def, CharTwo.two_eq_zero]; simp

/-- Characteristic-$2$ vanishing over `ZMod 2`: for every tuple $a, b, c, d \in \mathrm{ZMod}\,2$
with $a^2 + b^2 + c^2 + d^2 = -1$, `muellerMatrix a b c d` has determinant $0$. -/
theorem det_muellerMatrix_zmod_two_eq_zero (a b c d : ZMod 2)
    (habcd : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = -1) :
    (muellerMatrix a b c d).det = 0 :=
  det_muellerMatrix_eq_zero_of_charP_two habcd

/-- Stufe-$2$ scalar evaluation: when $a^2 + d^2 = -1$ and $b = c = 0$,
`muellerDetScalar a 0 0 d = -2 * a ^ 4`. -/
theorem muellerDetScalar_zero_zero {R : Type*} [CommRing R] {a d : R} (had : a ^ 2 + d ^ 2 = -1) :
    muellerDetScalar a 0 0 d = -2 * a ^ 4 := by
  rw [muellerDetScalar_def]; linear_combination 2 * a ^ 4 * had

private lemma mem_sumSqBounded_four_iff {R : Type*} [CommSemiring R] {x : R} :
    x ∈ Ring.sumSqBounded R 4 ↔ ∃ a b c d : R, x = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  rw [Ring.mem_sumSqBounded_iff]
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨f 0, f 1, f 2, f 3, by rwa [Fin.sum_univ_four] at hf⟩,
    fun ⟨a, b, c, d, h⟩ ↦ ⟨![a, b, c, d], by rw [Fin.sum_univ_four]; simpa using h⟩⟩

private lemma not_sum_three_sq_eq_neg_one_of_stufe_eq_four {R : Type*} [CommRing R]
    (hs : Ring.stufe R = 4) {x y z : R} (hxyz : x ^ 2 + y ^ 2 + z ^ 2 = -1) : False := by
  have hle : Ring.stufe R ≤ 3 := (Ring.stufe_le_nat_iff (m := 3) (by decide)).mpr
    ⟨![x, y, z], by rw [Fin.sum_univ_three]; simpa using hxyz.symm⟩
  rw [hs] at hle; exact absurd hle (by decide)

/-- If a commutative ring $R$ has `Ring.stufe R = 4` and $a^2 + b^2 + c^2 + d^2 = -1$, then each of
$a, b, c, d$ is nonzero. -/
theorem ne_zero_of_stufe_eq_four_of_sum_four_sq_eq_neg_one {R : Type*} [CommRing R]
    (hs : Ring.stufe R = 4) {a b c d : R} (habcd : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = -1) :
    a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 :=
  ⟨fun ha ↦ not_sum_three_sq_eq_neg_one_of_stufe_eq_four hs (x := b) (y := c) (z := d)
      (by rw [ha] at habcd; linear_combination habcd),
    fun hb ↦ not_sum_three_sq_eq_neg_one_of_stufe_eq_four hs (x := a) (y := c) (z := d)
      (by rw [hb] at habcd; linear_combination habcd),
    fun hc ↦ not_sum_three_sq_eq_neg_one_of_stufe_eq_four hs (x := a) (y := b) (z := d)
      (by rw [hc] at habcd; linear_combination habcd),
    fun hd ↦ not_sum_three_sq_eq_neg_one_of_stufe_eq_four hs (x := a) (y := b) (z := c)
      (by rw [hd] at habcd; linear_combination habcd)⟩

/-- If a commutative ring $R$ has `Ring.stufe R = 4` and $a^2 + b^2 + c^2 + d^2 = -1$, then both
$a^2 + d^2$ and $b^2 + d^2$ are nonzero. -/
theorem sq_add_sq_ne_zero_of_stufe_eq_four_of_sum_four_sq_eq_neg_one {R : Type*} [CommRing R]
    (hs : Ring.stufe R = 4) {a b c d : R} (habcd : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = -1) :
    a ^ 2 + d ^ 2 ≠ 0 ∧ b ^ 2 + d ^ 2 ≠ 0 :=
  ⟨fun had ↦ not_sum_three_sq_eq_neg_one_of_stufe_eq_four hs (x := b) (y := c) (z := 0)
      (by linear_combination habcd - had),
    fun hbd ↦ not_sum_three_sq_eq_neg_one_of_stufe_eq_four hs (x := a) (y := c) (z := 0)
      (by linear_combination habcd - hbd)⟩

section FieldCases

variable {K : Type*} [Field K]

/-- Over any field $K$ with `Ring.stufe K = 1` and $2 \ne 0$, setting $b = c = d = 0$ and
$a^2 = -1$ produces an explicit $\mathrm{SL}_3(K[x, y, z])$ completion of `sphereCoordRow K`. -/
theorem exists_mueller_sl3_of_stufe_eq_one (hs : Ring.stufe K = 1) (h2 : (2 : K) ≠ 0) :
    ∃ a : K, a ^ 2 = -1 ∧ ∃ (u : (SphereCoordRing K)ˣ) (hdet : (muellerMatrix a 0 0 0).det = u),
      (sl3OfUnitDet (muellerMatrix a 0 0 0) u hdet :
        Matrix (Fin 3) (Fin 3) (SphereCoordRing K)) 0 = sphereCoordRow K := by
  obtain ⟨a, ha⟩ := Ring.stufe_eq_one_iff_isSquare_neg_one.mp hs
  have ha_sq : a ^ 2 = -1 := by rw [pow_two, ← ha]
  have habcd : a ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2 = -1 := by simpa using ha_sq
  have hdet_ne : muellerDetScalar a 0 0 0 ≠ 0 := by
    rw [muellerDetScalar_zero_zero_zero ha_sq]; exact neg_ne_zero.mpr h2
  exact ⟨a, ha_sq, (Units.mk0 (muellerDetScalar a 0 0 0) hdet_ne).map
    (algebraMap K (SphereCoordRing K)).toMonoidHom, by simpa using det_muellerMatrix habcd, by simp⟩

/-- If a field $K$ has `Ring.stufe K = 2`, there exist $a, d \in K$ with $a^2 + d^2 = -1$ and
$a \ne 0$. -/
theorem exists_sq_add_sq_eq_neg_one_ne_zero_of_stufe_eq_two (hs : Ring.stufe K = 2) :
    ∃ a d : K, a ^ 2 + d ^ 2 = -1 ∧ a ≠ 0 := by
  obtain ⟨a, d, had⟩ := Ring.mem_sumSqBounded_two_iff.mp
    ((Ring.stufe_le_nat_iff (m := 2) (by decide)).mp (by rw [hs]; rfl))
  refine ⟨a, d, had.symm, fun ha0 ↦ ?_⟩
  have hs1 : Ring.stufe K = 1 :=
    Ring.stufe_eq_one_iff_isSquare_neg_one.mpr ⟨d, by rw [had, ha0]; ring⟩
  rw [hs] at hs1; exact absurd hs1 (by decide)

/-- Over any field $K$ with `Ring.stufe K = 2`, choosing $a, d \in K$ with $a^2 + d^2 = -1$ and
$a \ne 0$ gives an explicit $\mathrm{SL}_3(K[x, y, z])$ completion of `sphereCoordRow K`. -/
theorem exists_mueller_sl3_of_stufe_eq_two (hs : Ring.stufe K = 2) :
    ∃ a d : K, a ^ 2 + d ^ 2 = -1 ∧ a ≠ 0 ∧ ∃ (u : (SphereCoordRing K)ˣ)
      (hdet : (muellerMatrix a 0 0 d).det = u),
      (sl3OfUnitDet (muellerMatrix a 0 0 d) u hdet :
        Matrix (Fin 3) (Fin 3) (SphereCoordRing K)) 0 = sphereCoordRow K := by
  obtain ⟨a, d, had, ha⟩ := exists_sq_add_sq_eq_neg_one_ne_zero_of_stufe_eq_two hs
  have habcd : a ^ 2 + 0 ^ 2 + 0 ^ 2 + d ^ 2 = -1 := by simpa using had
  have hdet_ne : muellerDetScalar a 0 0 d ≠ 0 := by
    rw [muellerDetScalar_zero_zero had]
    exact mul_ne_zero (neg_ne_zero.mpr (two_ne_zero_of_stufe_eq_two hs)) (pow_ne_zero 4 ha)
  exact ⟨a, d, had, ha, (Units.mk0 (muellerDetScalar a 0 0 d) hdet_ne).map
    (algebraMap K (SphereCoordRing K)).toMonoidHom, by simpa using det_muellerMatrix habcd, by simp⟩

/-- Parameter-swap nonvanishing dichotomy in Stufe $4$: over a field $K$ with `Ring.stufe K = 4`,
if $a^2 + b^2 + c^2 + d^2 = -1$, then at least one of `muellerDetScalar a b c d` and
`muellerDetScalar b a c d` is nonzero. -/
theorem muellerDetScalar_ne_zero_or_swap (hs : Ring.stufe K = 4) {a b c d : K}
    (habcd : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = -1) :
    muellerDetScalar a b c d ≠ 0 ∨ muellerDetScalar b a c d ≠ 0 := by
  obtain ⟨ha, hb, hc, _⟩ := ne_zero_of_stufe_eq_four_of_sum_four_sq_eq_neg_one hs habcd
  obtain ⟨had, hbd⟩ := sq_add_sq_ne_zero_of_stufe_eq_four_of_sum_four_sq_eq_neg_one hs habcd
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_stufe_eq_four hs
  by_contra! hboth
  rcases hboth with ⟨hdet1, hdet2⟩
  have hpre1 : 2 * a ^ 2 * (a ^ 2 + d ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h2 (pow_ne_zero 2 ha)) had
  have hpre2 : 2 * b ^ 2 * (b ^ 2 + d ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h2 (pow_ne_zero 2 hb)) hbd
  rw [muellerDetScalar_def] at hdet1 hdet2
  have hfac1 : a ^ 2 - b ^ 2 - 2 * a * b * c = 0 := (mul_eq_zero.mp hdet1).resolve_left hpre1
  have hfac2 : b ^ 2 - a ^ 2 - 2 * b * a * c = 0 := (mul_eq_zero.mp hdet2).resolve_left hpre2
  have habc0 : (2 : K) * ((2 : K) * (a * b * c)) = 0 := by linear_combination -(hfac1 + hfac2)
  exact mul_ne_zero h2 (mul_ne_zero h2 (mul_ne_zero (mul_ne_zero ha hb) hc)) habc0

/-- Explicit $\mathrm{SL}_3(K[x, y, z])$ matrix completing `sphereCoordRow K` over a field $K$ of
Stufe $4$ from any representation $a^2 + b^2 + c^2 + d^2 = -1$, using `muellerMatrix a b c d` when
its determinant is nonzero and `muellerMatrix b a c d` otherwise. -/
noncomputable def muellerStufeFourSL3 (hs : Ring.stufe K = 4) {a b c d : K}
    (habcd : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = -1) :
    Matrix.SpecialLinearGroup (Fin 3) (SphereCoordRing K) :=
  @dite _ (muellerDetScalar a b c d ≠ 0) (Classical.propDecidable _)
    (fun h ↦ muellerSL3 habcd h)
    (fun h ↦ muellerSL3 (by linear_combination habcd)
      ((muellerDetScalar_ne_zero_or_swap hs habcd).resolve_left h))

/-- When `muellerDetScalar a b c d ≠ 0`, `muellerStufeFourSL3 hs habcd` coincides with
`muellerSL3 habcd h`. -/
theorem muellerStufeFourSL3_of_ne_zero (hs : Ring.stufe K = 4) {a b c d : K}
    (habcd : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = -1) (h : muellerDetScalar a b c d ≠ 0) :
    muellerStufeFourSL3 hs habcd = muellerSL3 habcd h := by
  change @dite _ (muellerDetScalar a b c d ≠ 0) (Classical.propDecidable _) _ _ = _; simp [h]

/-- When `muellerDetScalar a b c d = 0`, `muellerStufeFourSL3 hs habcd` swaps $a$ and $b$. -/
theorem muellerStufeFourSL3_of_eq_zero (hs : Ring.stufe K = 4) {a b c d : K}
    (habcd : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = -1) (h : muellerDetScalar a b c d = 0) :
    muellerStufeFourSL3 hs habcd = muellerSL3 (by linear_combination habcd)
      ((muellerDetScalar_ne_zero_or_swap hs habcd).resolve_left (not_not.mpr h)) := by
  change @dite _ (muellerDetScalar a b c d ≠ 0) (Classical.propDecidable _) _ _ = _; simp [h]

@[simp]
theorem muellerStufeFourSL3_row_zero (hs : Ring.stufe K = 4) {a b c d : K}
    (habcd : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = -1) :
    (muellerStufeFourSL3 hs habcd : Matrix (Fin 3) (Fin 3) (SphereCoordRing K)) 0 =
      sphereCoordRow K := by
  by_cases h : muellerDetScalar a b c d ≠ 0
  · rw [muellerStufeFourSL3_of_ne_zero hs habcd h, muellerSL3_row_zero]
  · rw [muellerStufeFourSL3_of_eq_zero hs habcd (not_ne_iff.mp h), muellerSL3_row_zero]

/-- For every field $K$ with `Ring.stufe K = 4`, there exist $a, b, c, d \in K$ with
$a^2 + b^2 + c^2 + d^2 = -1$ and a unit $u \in (K[x, y, z])^\times$ such that rescaling row $1$ of
`muellerMatrix a b c d` by $u^{-1}$ completes `sphereCoordRow K` in $\mathrm{SL}_3(K[x, y, z])$. -/
theorem exists_mueller_sl3_of_stufe_eq_four (hs : Ring.stufe K = 4) :
    ∃ a b c d : K, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = -1 ∧ ∃ (u : (SphereCoordRing K)ˣ)
      (hdet : (muellerMatrix a b c d).det = u),
      (sl3OfUnitDet (muellerMatrix a b c d) u hdet :
        Matrix (Fin 3) (Fin 3) (SphereCoordRing K)) 0 = sphereCoordRow K := by
  obtain ⟨a, b, c, d, habcd_symm⟩ := mem_sumSqBounded_four_iff.mp
    ((Ring.stufe_le_nat_iff (m := 4) (by decide)).mp (by rw [hs]; rfl))
  have habcd : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = -1 := habcd_symm.symm
  rcases muellerDetScalar_ne_zero_or_swap hs habcd with hdet | hswap
  · exact ⟨a, b, c, d, habcd, (Units.mk0 (muellerDetScalar a b c d) hdet).map
      (algebraMap K (SphereCoordRing K)).toMonoidHom,
      by simpa using det_muellerMatrix habcd, by simp⟩
  · have hbacd : b ^ 2 + a ^ 2 + c ^ 2 + d ^ 2 = -1 := by linear_combination habcd
    exact ⟨b, a, c, d, hbacd, (Units.mk0 (muellerDetScalar b a c d) hswap).map
      (algebraMap K (SphereCoordRing K)).toMonoidHom,
      by simpa using det_muellerMatrix hbacd, by simp⟩

/-- For every field $K$ with `Ring.stufe K ≤ 4` and $2 \ne 0$, there exist $a, b, c, d \in K$ with
$a^2 + b^2 + c^2 + d^2 = -1$ and a unit $u \in (K[x, y, z])^\times$ such that
`sl3OfUnitDet (muellerMatrix a b c d) u _` completes `sphereCoordRow K` in
$\mathrm{SL}_3(K[x, y, z])$. -/
theorem exists_mueller_sl3_of_stufe_le_four_of_two_ne_zero (hs : Ring.stufe K ≤ 4)
    (h2 : (2 : K) ≠ 0) :
    ∃ a b c d : K, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = -1 ∧ ∃ (u : (SphereCoordRing K)ˣ)
      (hdet : (muellerMatrix a b c d).det = u),
      (sl3OfUnitDet (muellerMatrix a b c d) u hdet :
        Matrix (Fin 3) (Fin 3) (SphereCoordRing K)) 0 = sphereCoordRow K := by
  rcases stufe_le_four_iff.mp hs with hs1 | hs2 | hs4
  · obtain ⟨a, ha, u, hdet, hrow⟩ := exists_mueller_sl3_of_stufe_eq_one hs1 h2
    exact ⟨a, 0, 0, 0, by simpa using ha, u, hdet, hrow⟩
  · obtain ⟨a, d, had, _, u, hdet, hrow⟩ := exists_mueller_sl3_of_stufe_eq_two hs2
    exact ⟨a, 0, 0, d, by simpa using had, u, hdet, hrow⟩
  · exact exists_mueller_sl3_of_stufe_eq_four hs4

/-- Unconditional completion theorem for fields of Stufe at most $4$: for every field $K$ with
`Ring.stufe K ≤ 4` (in arbitrary characteristic), there exists an explicit matrix in
$\mathrm{SL}_3(K[x, y, z])$ whose first row is `sphereCoordRow K`. -/
theorem exists_sl3_sphereCoordRow_of_stufe_le_four (hs : Ring.stufe K ≤ 4) :
    ∃ M : Matrix.SpecialLinearGroup (Fin 3) (SphereCoordRing K),
      (M : Matrix (Fin 3) (Fin 3) (SphereCoordRing K)) 0 = sphereCoordRow K := by
  rcases stufe_le_four_iff.mp hs with hs1 | hs2 | hs4
  · exact exists_sl3_sphereCoordRow_of_stufe_le_two (by rw [hs1]; decide)
  · exact exists_sl3_sphereCoordRow_of_stufe_le_two (by rw [hs2])
  · obtain ⟨a, b, c, d, _, u, hdet, hrow⟩ := exists_mueller_sl3_of_stufe_eq_four hs4
    exact ⟨sl3OfUnitDet (muellerMatrix a b c d) u hdet, hrow⟩

/-- For every field $K$ with `Ring.stufe K ≤ 4`, the sphere coordinate row `sphereCoordRow K` is
completable in $\mathrm{GL}_3(K[x, y, z])$. -/
theorem isCompletableRow_sphereCoordRow_of_stufe_le_four (hs : Ring.stufe K ≤ 4) :
    Matrix.IsCompletableRow (sphereCoordRow K) :=
  (isCompletableRow_sphereCoordRow_iff_exists_sl K).mpr
    (exists_sl3_sphereCoordRow_of_stufe_le_four hs)

/-- For every field $K$ with `Ring.stufe K ≤ 4` and every field extension $L / K$, the algebraic
sphere $S(L)$ admits a nowhere-vanishing algebraic tangent vector field defined over
$K[x, y, z]$. -/
theorem exists_isNowhereVanishingAlgVecField_of_stufe_le_four {L : Type*} [Field L] [Algebra K L]
    (hs : Ring.stufe K ≤ 4) :
    ∃ v : Fin 3 → SphereCoordRing K, IsNowhereVanishingAlgVecField L v := by
  obtain ⟨M, hM⟩ := exists_sl3_sphereCoordRow_of_stufe_le_four hs
  exact ⟨projectedTangentVecField ((M : Matrix (Fin 3) (Fin 3) (SphereCoordRing K)) 1),
    isNowhereVanishingAlgVecField_projectedTangentVecField M hM⟩

/-- For every field $K$ with `Ring.stufe K ≤ 4`, the algebraic sphere $S(\bar{K})$ over an
algebraic closure $\bar{K} = \mathrm{AlgebraicClosure}\,K$ admits a nowhere-vanishing algebraic
tangent vector field defined over $K[x, y, z]$. -/
theorem exists_isNowhereVanishingAlgVecField_algClosure_of_stufe_le_four (hs : Ring.stufe K ≤ 4) :
    ∃ v : Fin 3 → SphereCoordRing K, IsNowhereVanishingAlgVecField (AlgebraicClosure K) v :=
  exists_isNowhereVanishingAlgVecField_of_stufe_le_four hs

end FieldCases

end StufeLeFourCompletion

end Papers.arxiv_2605_15452
