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

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2608_29968.UpperTriangular

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_29968.DiffOfSquares
import Papers.arxiv_2608_29968.ModSixteenObstructions
import Papers.arxiv_2608_29968.ModularObstructions

/-!
# Explicit Families, Section 4.5 Classification, and Polynomial Constructions

This module formalizes the explicit constructions and maximality results of Section 4 (Propositions
10, 11, 14, and 16, including non-degeneracy, order-independent quintuple non-extendability, and
difference-of-squares parity), the unified Section 4.5 / Table 1 classification and residual
witnesses, and the polynomial construction in Section 5 of the paper.

## Main declarations

- `Papers.arxiv_2608_29968.unitDiagQuadruple`,
  `Papers.arxiv_2608_29968.isUTJordanDNMTuple_unitDiagQuadruple`,
  `Papers.arxiv_2608_29968.unitDiagQuadruple_det_ne_zero`,
  `Papers.arxiv_2608_29968.isNonDegenerateUTJordanDNMTuple_unitDiagQuadruple`: nonsingular,
  non-degenerate upper-triangular Jordan $D(\begin{pmatrix} 1 & m \\ 0 & 1 \end{pmatrix})$-quadruple
  for every $m \in \mathbb{Z}$.
- `Papers.arxiv_2608_29968.unitDiagQuintuple`,
  `Papers.arxiv_2608_29968.isUTJordanDNMTuple_unitDiagQuintuple`,
  `Papers.arxiv_2608_29968.not_extend_unitDiagQuintuple`,
  `Papers.arxiv_2608_29968.not_extend_isUTJordanDNMTuple_unitDiagQuintuple`,
  `Papers.arxiv_2608_29968.not_extend_any_order_hasUTJordanDNProperty_unitDiagQuintuple`,
  `Papers.arxiv_2608_29968.not_extend_any_order_unitDiagQuintuple`: upper-triangular Jordan
  $D(\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix})$-quintuple that cannot be extended to a
  sixtuple in $UT_2(\mathbb{Z})$ in any order.
- `Papers.arxiv_2608_29968.sqDiag_gcd_dvd_two`,
  `Papers.arxiv_2608_29968.sqDiagQuadruple`,
  `Papers.arxiv_2608_29968.isUTJordanDNMTuple_sqDiagQuadruple`,
  `Papers.arxiv_2608_29968.isNonDegenerateUTJordanDNMTuple_sqDiagQuadruple`,
  `Papers.arxiv_2608_29968.hasInfinitelyManyUTJordanDNQuadruples_sq_diag`: gcd divisibility,
  explicit non-degenerate family for $N_1 = \begin{pmatrix} s^2 & 1 \\ 0 & t^2 \end{pmatrix}$,
  and infinitely many upper-triangular Jordan
  $D(\begin{pmatrix} s^2 & r \\ 0 & t^2 \end{pmatrix})$-quadruples for all $s, t, r \in \mathbb{Z}$.
- `Papers.arxiv_2608_29968.fourTwoFourQuadruple`,
  `Papers.arxiv_2608_29968.isUTJordanDNMTuple_fourTwoFourQuadruple`,
  `Papers.arxiv_2608_29968.isUTDiffOfSquares_fourTwoFourN_iff`,
  `Papers.arxiv_2608_29968.isNonDegenerateUTJordanDNMTuple_fourTwoFourQuadruple`: non-degenerate
  upper-triangular Jordan $D(\begin{pmatrix} 4 & 2t \\ 0 & 4 \end{pmatrix})$-quadruple for every
  $t \neq 0$, together with the difference-of-squares parity characterization.
- `Papers.arxiv_2608_29968.sec4_5_table1_classification`,
  `Papers.arxiv_2608_29968.sec4_5_residual_witnesses`,
  `Papers.arxiv_2608_29968.sec4_5_residual_explicit_witnesses`: unified Section 4.5 / Table 1
  classification of non-representable matrices and residual existence witnesses in Cases II and III.
- `Papers.arxiv_2608_29968.sec5B`, `Papers.arxiv_2608_29968.sec5Y`,
  `Papers.arxiv_2608_29968.sec5A`, `Papers.arxiv_2608_29968.sec5BMat`,
  `Papers.arxiv_2608_29968.sec5R`, `Papers.arxiv_2608_29968.sec5C`,
  `Papers.arxiv_2608_29968.sec5D`, `Papers.arxiv_2608_29968.sec5Quadruple`,
  `Papers.arxiv_2608_29968.hasUTJordanDNProperty_sec5Quadruple`,
  `Papers.arxiv_2608_29968.sec5Quadruple_ne_zero`,
  `Papers.arxiv_2608_29968.sec5Quadruple_injective_iff`,
  `Papers.arxiv_2608_29968.isUTJordanDNMTuple_sec5Quadruple`,
  `Papers.arxiv_2608_29968.hasInfinitelyManyUTJordanDNQuadruples_sec5`: polynomial family of
  upper-triangular Jordan $D(\begin{pmatrix} 4k+3 & 2m \\ 0 & 4n+3 \end{pmatrix})$-quadruples.

## Source correspondence

- `Jordan_quadruples_11.tex` (`arXiv:2608.29968v1`, shared theorem
  counter):
  - Section 4.2, `\label{prop:quadruple-1m1}` (Proposition 10): `unitDiagQuadruple`,
    `isUTJordanDNMTuple_unitDiagQuadruple`, `unitDiagQuadruple_det_ne_zero`,
    `isNonDegenerateUTJordanDNMTuple_unitDiagQuadruple`.
  - Section 4.2, `\label{prop:quintuple}` (Proposition 11): `unitDiagQuintuple`,
    `isUTJordanDNMTuple_unitDiagQuintuple`, `not_extend_unitDiagQuintuple`,
    `not_extend_isUTJordanDNMTuple_unitDiagQuintuple`,
    `not_extend_any_order_hasUTJordanDNProperty_unitDiagQuintuple`,
    `not_extend_any_order_unitDiagQuintuple`.
  - Section 4.2, `\label{prop:s2-m-t2}` (Proposition 14): `sqDiag_gcd_dvd_two`,
    `sqDiagQuadruple`, `isUTJordanDNMTuple_sqDiagQuadruple`,
    `isNonDegenerateUTJordanDNMTuple_sqDiagQuadruple`,
    `hasInfinitelyManyUTJordanDNQuadruples_sq_diag`.
  - Section 4.3, `\label{prop:4-2t-4}` (Proposition 16): `fourTwoFourQuadruple`,
    `isUTJordanDNMTuple_fourTwoFourQuadruple`, `isUTDiffOfSquares_fourTwoFourN_iff`,
    `isNonDegenerateUTJordanDNMTuple_fourTwoFourQuadruple`.
  - Section 4.5, `\label{tab1}` (Table 1): `sec4_5_table1_classification`,
    `sec4_5_residual_witnesses`, `sec4_5_residual_explicit_witnesses`.
  - Section 5 (Polynomial constructions): `sec5B`, `sec5Y`, `sec5A`, `sec5BMat`, `sec5R`,
    `sec5C`, `sec5D`, `sec5Quadruple`, `hasUTJordanDNProperty_sec5Quadruple`,
    `sec5Quadruple_ne_zero`, `sec5Quadruple_injective_iff`, `isUTJordanDNMTuple_sec5Quadruple`,
    `hasInfinitelyManyUTJordanDNQuadruples_sec5`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_29968

/-! ### 1. Nonsingular quadruple for $\begin{pmatrix} 1 & m \\ 0 & 1 \end{pmatrix}$ -/

/-- Explicit family of four nonsingular upper-triangular matrices forming an upper-triangular
Jordan $D(\begin{pmatrix} 1 & m \\ 0 & 1 \end{pmatrix})$-quadruple for every $m \in \mathbb{Z}$. -/
def unitDiagQuadruple (m : ℤ) : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => mkUT 1 (-24 * m) 8
  | 1 => mkUT 3 (12 * m) 120
  | 2 => mkUT 8 (-2 * m) 3
  | 3 => mkUT 120 (6 * m) 1

theorem unitDiagQuadruple_def (m : ℤ) :
    unitDiagQuadruple m =
      ![mkUT 1 (-24 * m) 8, mkUT 3 (12 * m) 120, mkUT 8 (-2 * m) 3, mkUT 120 (6 * m) 1] := by
  ext i; fin_cases i <;> rfl

@[simp, grind =]
theorem unitDiagQuadruple_zero (m : ℤ) : unitDiagQuadruple m 0 = mkUT 1 (-24 * m) 8 := by rfl

@[simp, grind =]
theorem unitDiagQuadruple_one (m : ℤ) : unitDiagQuadruple m 1 = mkUT 3 (12 * m) 120 := by rfl

@[simp, grind =]
theorem unitDiagQuadruple_two (m : ℤ) : unitDiagQuadruple m 2 = mkUT 8 (-2 * m) 3 := by rfl

@[simp, grind =]
theorem unitDiagQuadruple_three (m : ℤ) : unitDiagQuadruple m 3 = mkUT 120 (6 * m) 1 := by rfl

/-- For every $m \in \mathbb{Z}$, `unitDiagQuadruple m` is an upper-triangular Jordan
$D(\begin{pmatrix} 1 & m \\ 0 & 1 \end{pmatrix})$-quadruple. -/
theorem isUTJordanDNMTuple_unitDiagQuadruple (m : ℤ) :
    IsUTJordanDNMTuple (mkUT 1 m 1) (unitDiagQuadruple m) := by
  rw [isUTJordanDNMTuple_def, hasUTJordanDNProperty_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | {
      simp only [unitDiagQuadruple, mkUT_inj] at hij; omega
    }
  · intro i h0
    fin_cases i <;> {
      simp only [unitDiagQuadruple, ← mkUT_zero, mkUT_inj] at h0; omega
    }
  · intro i
    fin_cases i <;> exact mkUT_isUpperTriangular _ _ _
  · intro i j hij
    fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    · exact ⟨mkUT 2 (49 * m) (-31), mkUT_isUpperTriangular _ _ _,
        (utJordanEq_iff ..).mpr ⟨by ring, by ring, by ring⟩⟩
    · exact ⟨mkUT (-3) (-70 * m) 5, mkUT_isUpperTriangular _ _ _,
        (utJordanEq_iff ..).mpr ⟨by ring, by ring, by ring⟩⟩
    · exact ⟨mkUT 11 (-178 * m) (-3), mkUT_isUpperTriangular _ _ _,
        (utJordanEq_iff ..).mpr ⟨by ring, by ring, by ring⟩⟩
    · exact ⟨mkUT (-5) (-4 * m) 19, mkUT_isUpperTriangular _ _ _,
        (utJordanEq_iff ..).mpr ⟨by ring, by ring, by ring⟩⟩
    · exact ⟨mkUT 19 (137 * m) (-11), mkUT_isUpperTriangular _ _ _,
        (utJordanEq_iff ..).mpr ⟨by ring, by ring, by ring⟩⟩
    · exact ⟨mkUT (-31) (3 * m) 2, mkUT_isUpperTriangular _ _ _,
        (utJordanEq_iff ..).mpr ⟨by ring, by ring, by ring⟩⟩

/-- Every matrix in `unitDiagQuadruple m` is nonsingular. -/
theorem unitDiagQuadruple_det_ne_zero (m : ℤ) (i : Fin 4) : (unitDiagQuadruple m i).det ≠ 0 := by
  fin_cases i <;>
    simp [unitDiagQuadruple, Matrix.det_fin_two, mkUT_apply_zero_zero, mkUT_apply_zero_one,
      mkUT_apply_one_zero, mkUT_apply_one_one]

/-- For every $m \in \mathbb{Z}$, `unitDiagQuadruple m` is a non-degenerate upper-triangular
Jordan $D(\begin{pmatrix} 1 & m \\ 0 & 1 \end{pmatrix})$-quadruple. -/
theorem isNonDegenerateUTJordanDNMTuple_unitDiagQuadruple (m : ℤ) :
    IsNonDegenerateUTJordanDNMTuple (mkUT 1 m 1) (unitDiagQuadruple m) := by
  rw [isNonDegenerateUTJordanDNMTuple_def]
  refine ⟨isUTJordanDNMTuple_unitDiagQuadruple m, fun i j _ h0 ↦ ?_⟩
  have h00 := congrFun (congrFun h0 0) 0
  fin_cases i <;> fin_cases j <;>
    simp only [unitDiagQuadruple, jordanMulQ_mkUT, mkMat2Q_apply_zero_zero,
      Matrix.zero_apply] at h00 <;> norm_num at h00

/-! ### 2. Non-extendable quintuple for $\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ -/

/-- Explicit family of five upper-triangular matrices forming a maximal upper-triangular Jordan
$D(\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix})$-quintuple. -/
def unitDiagQuintuple : Fin 5 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => mkUT 0 0 1
  | 1 => mkUT 0 0 3
  | 2 => mkUT 0 2 0
  | 3 => mkUT 1 2 0
  | 4 => mkUT 3 2 0

theorem unitDiagQuintuple_def :
    unitDiagQuintuple = ![mkUT 0 0 1, mkUT 0 0 3, mkUT 0 2 0, mkUT 1 2 0, mkUT 3 2 0] := by
  ext i; fin_cases i <;> rfl

@[simp, grind =]
theorem unitDiagQuintuple_zero : unitDiagQuintuple 0 = mkUT 0 0 1 := by rfl

@[simp, grind =]
theorem unitDiagQuintuple_one : unitDiagQuintuple 1 = mkUT 0 0 3 := by rfl

@[simp, grind =]
theorem unitDiagQuintuple_two : unitDiagQuintuple 2 = mkUT 0 2 0 := by rfl

@[simp, grind =]
theorem unitDiagQuintuple_three : unitDiagQuintuple 3 = mkUT 1 2 0 := by rfl

@[simp, grind =]
theorem unitDiagQuintuple_four : unitDiagQuintuple 4 = mkUT 3 2 0 := by rfl

/-- `unitDiagQuintuple` is an upper-triangular Jordan
$D(\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix})$-quintuple. -/
theorem isUTJordanDNMTuple_unitDiagQuintuple :
    IsUTJordanDNMTuple (mkUT 1 1 1) unitDiagQuintuple := by
  rw [isUTJordanDNMTuple_def, hasUTJordanDNProperty_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | {
      simp only [unitDiagQuintuple, mkUT_inj] at hij; omega
    }
  · intro i h0
    fin_cases i <;> {
      simp only [unitDiagQuintuple, ← mkUT_zero, mkUT_inj] at h0; omega
    }
  · intro i
    fin_cases i <;> exact mkUT_isUpperTriangular _ _ _
  · intro i j hij
    fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    · exact ⟨mkUT (-1) 1 2, mkUT_isUpperTriangular _ _ _,
        (utJordanEq_iff ..).mpr ⟨by norm_num, by norm_num, by norm_num⟩⟩
    · exact ⟨mkUT 1 1 1, mkUT_isUpperTriangular _ _ _,
        (utJordanEq_iff ..).mpr ⟨by norm_num, by norm_num, by norm_num⟩⟩
    · exact ⟨mkUT 1 1 1, mkUT_isUpperTriangular _ _ _,
        (utJordanEq_iff ..).mpr ⟨by norm_num, by norm_num, by norm_num⟩⟩
    · exact ⟨mkUT 1 1 1, mkUT_isUpperTriangular _ _ _,
        (utJordanEq_iff ..).mpr ⟨by norm_num, by norm_num, by norm_num⟩⟩
    · exact ⟨mkUT 1 2 1, mkUT_isUpperTriangular _ _ _,
        (utJordanEq_iff ..).mpr ⟨by norm_num, by norm_num, by norm_num⟩⟩
    · exact ⟨mkUT 1 2 1, mkUT_isUpperTriangular _ _ _,
        (utJordanEq_iff ..).mpr ⟨by norm_num, by norm_num, by norm_num⟩⟩
    · exact ⟨mkUT 1 2 1, mkUT_isUpperTriangular _ _ _,
        (utJordanEq_iff ..).mpr ⟨by norm_num, by norm_num, by norm_num⟩⟩
    · exact ⟨mkUT 1 1 1, mkUT_isUpperTriangular _ _ _,
        (utJordanEq_iff ..).mpr ⟨by norm_num, by norm_num, by norm_num⟩⟩
    · exact ⟨mkUT 1 2 1, mkUT_isUpperTriangular _ _ _,
        (utJordanEq_iff ..).mpr ⟨by norm_num, by norm_num, by norm_num⟩⟩
    · exact ⟨mkUT 2 5 (-1), mkUT_isUpperTriangular _ _ _,
        (utJordanEq_iff ..).mpr ⟨by norm_num, by norm_num, by norm_num⟩⟩

private lemma sq_mod_four_ne_two (x : ℤ) : x ^ 2 % 4 ≠ 2 := by
  set q : ℤ := x / 2
  have h : x = 2 * q ∨ x = 2 * q + 1 := by omega
  rcases h with h0 | h1
  · have hx : x ^ 2 = 4 * q ^ 2 := by rw [h0]; ring
    omega
  · have hx : x ^ 2 = 4 * (q ^ 2 + q) + 1 := by rw [h1]; ring
    omega

private lemma even_of_add_one_and_three_mul_add_one_sq {a x y : ℤ}
    (h1 : a + 1 = x ^ 2) (h3 : 3 * a + 1 = y ^ 2) : a % 2 = 0 := by
  have hx := sq_mod_four_ne_two x
  have hy := sq_mod_four_ne_two y
  omega

/-- No upper-triangular integer matrix extends `unitDiagQuintuple` to a six-element family having
the upper-triangular Jordan $D(\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix})$-property. -/
theorem not_extend_unitDiagQuintuple (F : Matrix (Fin 2) (Fin 2) ℤ) (hF : F.IsUpperTriangular) :
    ¬ HasUTJordanDNProperty (mkUT 1 1 1) (Fin.snoc unitDiagQuintuple F) := by
  intro h
  rw [hasUTJordanDNProperty_def] at h
  have hF' := eq_mkUT_of_isUpperTriangular hF
  have hpair : ∀ (i : Fin 5), ∃ x z y : ℤ,
      JordanEq (unitDiagQuintuple i) (mkUT (F 0 0) (F 0 1) (F 1 1)) (mkUT 1 1 1) (mkUT x z y) := by
    intro i
    obtain ⟨X, hX, hJ⟩ := h.2 i.castSucc (Fin.last 5) (Fin.castSucc_lt_last i)
    rw [Fin.snoc_castSucc, Fin.snoc_last, hF', eq_mkUT_of_isUpperTriangular hX] at hJ
    exact ⟨X 0 0, X 0 1, X 1 1, hJ⟩
  obtain ⟨_, _, y0, h0⟩ := hpair 0
  obtain ⟨_, _, y1, h1⟩ := hpair 1
  obtain ⟨x2, z2, y2, h2⟩ := hpair 2
  obtain ⟨x3, _, _, h3⟩ := hpair 3
  obtain ⟨x4, _, _, h4⟩ := hpair 4
  rw [unitDiagQuintuple_zero, utJordanEq_iff] at h0
  rw [unitDiagQuintuple_one, utJordanEq_iff] at h1
  rw [unitDiagQuintuple_two, utJordanEq_iff] at h2
  rw [unitDiagQuintuple_three, utJordanEq_iff] at h3
  rw [unitDiagQuintuple_four, utJordanEq_iff] at h4
  have ha : F 0 0 % 2 = 0 :=
    even_of_add_one_and_three_mul_add_one_sq (x := x3) (y := x4)
      (by linarith [h3.1]) (by linarith [h4.1])
  have hd : F 1 1 % 2 = 0 :=
    even_of_add_one_and_three_mul_add_one_sq (x := y0) (y := y1)
      (by linarith [h0.2.1]) (by linarith [h1.2.1])
  have hx2 : x2 = 1 ∨ x2 = -1 := by
    have : (x2 - 1) * (x2 + 1) = 0 := by nlinarith [h2.1]
    rcases mul_eq_zero.mp this with h' | h' <;> omega
  have hy2 : y2 = 1 ∨ y2 = -1 := by
    have : (y2 - 1) * (y2 + 1) = 0 := by nlinarith [h2.2.1]
    rcases mul_eq_zero.mp this with h' | h' <;> omega
  have hsum : F 0 0 + F 1 1 + 1 = z2 * (x2 + y2) := by linarith [h2.2.2]
  rcases hx2 with rfl | rfl <;> rcases hy2 with rfl | rfl <;> omega

/-- No integer matrix extends `unitDiagQuintuple` to an upper-triangular Jordan
$D(\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix})$-sixtuple. -/
theorem not_extend_isUTJordanDNMTuple_unitDiagQuintuple (F : Matrix (Fin 2) (Fin 2) ℤ) :
    ¬ IsUTJordanDNMTuple (mkUT 1 1 1) (Fin.snoc unitDiagQuintuple F) := by
  intro h
  rw [isUTJordanDNMTuple_def] at h
  have hF : F.IsUpperTriangular := by
    have := ((hasUTJordanDNProperty_def ..).mp h.2.2).1 (Fin.last 5)
    rwa [Fin.snoc_last] at this
  exact not_extend_unitDiagQuintuple F hF h.2.2

/-- No six-element family in $UT_2(\mathbb{Z})$ containing the matrices of `unitDiagQuintuple`
in any order has the upper-triangular Jordan
$D(\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix})$-property. -/
theorem not_extend_any_order_hasUTJordanDNProperty_unitDiagQuintuple
    (A : Fin 6 → Matrix (Fin 2) (Fin 2) ℤ)
    (hsub : ∀ i : Fin 5, ∃ j : Fin 6, A j = unitDiagQuintuple i) :
    ¬ HasUTJordanDNProperty (mkUT 1 1 1) A := by
  intro h
  let f : Fin 5 → Fin 6 := fun i ↦ Classical.choose (hsub i)
  have hf : ∀ i : Fin 5, A (f i) = unitDiagQuintuple i := fun i ↦ Classical.choose_spec (hsub i)
  have hfinj : Function.Injective f := by
    intro i₁ i₂ hEq
    exact ((isUTJordanDNMTuple_def ..).mp isUTJordanDNMTuple_unitDiagQuintuple).1
      (by rw [← hf i₁, ← hf i₂, hEq])
  have hex : ∃ j₀ : Fin 6, j₀ ∉ Finset.univ.image f := by
    by_contra hnot
    push Not at hnot
    have hle : (Finset.univ : Finset (Fin 6)).card ≤ (Finset.univ.image f).card :=
      Finset.card_le_card (fun x _ ↦ hnot x)
    rw [Finset.card_image_of_injective _ hfinj] at hle
    simp at hle
  obtain ⟨j₀, hj₀⟩ := hex
  have hne : ∀ i : Fin 5, f i ≠ j₀ := fun i hEq ↦
    hj₀ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hEq⟩)
  let g : Fin 6 → Fin 6 := Fin.snoc f j₀
  have hg_inj : Function.Injective g := by
    intro u v hEq
    rcases Fin.eq_castSucc_or_eq_last u with ⟨i, rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last v with ⟨j, rfl⟩ | rfl
    · dsimp only [g] at hEq
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hEq
      exact congrArg Fin.castSucc (hfinj hEq)
    · dsimp only [g] at hEq
      rw [Fin.snoc_castSucc, Fin.snoc_last] at hEq
      exact absurd hEq (hne i)
    · dsimp only [g] at hEq
      rw [Fin.snoc_last, Fin.snoc_castSucc] at hEq
      exact absurd hEq.symm (hne j)
    · rfl
  have hcomp : A ∘ g = Fin.snoc unitDiagQuintuple (A j₀) := by
    funext u
    rcases Fin.eq_castSucc_or_eq_last u with ⟨i, rfl⟩ | rfl
    · dsimp only [Function.comp_def, g]
      rw [Fin.snoc_castSucc, hf i, Fin.snoc_castSucc]
    · dsimp only [Function.comp_def, g]
      rw [Fin.snoc_last, Fin.snoc_last]
  have hne' := (hasUTJordanDNProperty_iff_ne (mkUT 1 1 1) A).mp h
  have hsnoc : HasUTJordanDNProperty (mkUT 1 1 1) (Fin.snoc unitDiagQuintuple (A j₀)) := by
    rw [← hcomp, hasUTJordanDNProperty_iff_ne]
    exact ⟨fun u ↦ hne'.1 (g u), fun u v huv ↦ hne'.2 (g u) (g v) (hg_inj.ne huv)⟩
  exact not_extend_unitDiagQuintuple (A j₀) (((hasUTJordanDNProperty_def ..).mp h).1 j₀) hsnoc

/-- No six-element family in $UT_2(\mathbb{Z})$ containing the matrices of `unitDiagQuintuple`
in any order is an upper-triangular Jordan
$D(\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix})$-sixtuple. -/
theorem not_extend_any_order_unitDiagQuintuple
    (A : Fin 6 → Matrix (Fin 2) (Fin 2) ℤ)
    (hsub : ∀ i : Fin 5, ∃ j : Fin 6, A j = unitDiagQuintuple i) :
    ¬ IsUTJordanDNMTuple (mkUT 1 1 1) A :=
  fun hT ↦ not_extend_any_order_hasUTJordanDNProperty_unitDiagQuintuple A hsub
    ((isUTJordanDNMTuple_def ..).mp hT).2.2

/-! ### 3. Square-diagonal infinite family for $\begin{pmatrix} s^2 & r \\ 0 & t^2 \end{pmatrix}$ -/

/-- The greatest common divisor arising in the linear congruence for the square-diagonal
construction divides $2$ for all $s, t \in \mathbb{Z}$. -/
theorem sqDiag_gcd_dvd_two (s t : ℤ) :
    (Int.gcd
      (Int.gcd ((1 + s + t) * (2 + s + t) * (5 + 4 * s + 2 * t))
        ((1 + s + t) * (2 + s + t) * (5 + 2 * s + 4 * t)))
      (3 * (1 + s + t) + 1) : ℤ) ∣ 2 := by
  set S : ℤ := 1 + s + t
  set P : ℤ := 2 + 2 * s + t
  set Q : ℤ := 2 + s + 2 * t
  set g : ℕ :=
    Int.gcd (Int.gcd (S * (S + 1) * (2 * P + 1)) (S * (S + 1) * (2 * Q + 1))) (3 * S + 1)
  have hshow : (Int.gcd
      (Int.gcd ((1 + s + t) * (2 + s + t) * (5 + 4 * s + 2 * t))
        ((1 + s + t) * (2 + s + t) * (5 + 2 * s + 4 * t)))
      (3 * (1 + s + t) + 1) : ℤ) = (g : ℤ) := by
    congr 1
    have h1 : (1 + s + t) * (2 + s + t) * (5 + 4 * s + 2 * t) =
        S * (S + 1) * (2 * P + 1) := by dsimp only [S, P]; ring
    have h2 : (1 + s + t) * (2 + s + t) * (5 + 2 * s + 4 * t) =
        S * (S + 1) * (2 * Q + 1) := by dsimp only [S, Q]; ring
    rw [h1, h2]
  rw [hshow]
  have hg12 : (g : ℤ) ∣ Int.gcd (S * (S + 1) * (2 * P + 1)) (S * (S + 1) * (2 * Q + 1)) :=
    Int.gcd_dvd_left _ _
  have hg1 : (g : ℤ) ∣ S * (S + 1) * (2 * P + 1) := dvd_trans hg12 (Int.gcd_dvd_left _ _)
  have hg2 : (g : ℤ) ∣ S * (S + 1) * (2 * Q + 1) := dvd_trans hg12 (Int.gcd_dvd_right _ _)
  have hg3 : (g : ℤ) ∣ 3 * S + 1 := Int.gcd_dvd_right _ _
  have hg2S : (g : ℤ) ∣ 2 * S * (S + 1) := by
    have hid : 2 * S * (S + 1) =
        S * (S + 1) * (2 * P + 1) + S * (S + 1) * (2 * Q + 1) -
        2 * S * (S + 1) * (3 * S + 1) := by
      dsimp only [S, P, Q]; ring
    rw [hid]
    exact dvd_sub (dvd_add hg1 hg2) (dvd_mul_of_dvd_right hg3 _)
  have hg4 : (g : ℤ) ∣ 4 := by
    have hid : (4 : ℤ) = (3 * S + 1) * (6 * S + 4) - 9 * (2 * S * (S + 1)) := by ring
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_left hg3 _) (dvd_mul_of_dvd_right hg2S _)
  have hnot4 : ¬ (4 : ℤ) ∣ (g : ℤ) := by
    intro h4g
    have h4_3S : (4 : ℤ) ∣ 3 * S + 1 := dvd_trans h4g hg3
    have h4_prod : (4 : ℤ) ∣ S * (S + 1) * (2 * P + 1) := dvd_trans h4g hg1
    obtain ⟨u, hu⟩ := h4_3S
    set qS : ℤ := S / 4
    have hS : S = 4 * qS + 1 := by omega
    obtain ⟨v, hv⟩ := h4_prod
    have hmod : S * (S + 1) * (2 * P + 1) =
        4 * ((4 * qS + 1) * (2 * qS + 1) * P + qS * (4 * qS + 3)) + 2 := by
      rw [hS]; ring
    omega
  obtain ⟨c, hc⟩ := hg4
  have hg_cases : (g : ℤ) = 1 ∨ (g : ℤ) = 2 := by
    have hgnonneg : 0 ≤ (g : ℤ) := Int.natCast_nonneg g
    have hcpos : 1 ≤ c := by nlinarith
    have hgle : (g : ℤ) ≤ 4 := by nlinarith
    have hgne4 : (g : ℤ) ≠ 4 := fun h4 ↦ hnot4 (by rw [h4])
    have hgne3 : (g : ℤ) ≠ 3 := fun h3 ↦ by rw [h3] at hc; omega
    have hgne0 : (g : ℤ) ≠ 0 := fun h0 ↦ by rw [h0] at hc; omega
    omega
  rcases hg_cases with h1 | h2
  · rw [h1]; exact one_dvd 2
  · rw [h2]

/-- Explicit one-parameter family of upper-triangular Jordan
$D(\begin{pmatrix} s^2 & 1 \\ 0 & t^2 \end{pmatrix})$-quadruples for $s, t \ge 0$ and
$k \in \mathbb{Z}$. -/
def sqDiagQuadruple (s t k : ℤ) : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => mkUT 0 (-1) 1
  | 1 => mkUT 1 (-1) 0
  | 2 =>
      let S := 1 + s + t
      let P := 2 + 2 * s + t
      let Q := 2 + s + 2 * t
      let X := 9 * P * Q + (3 * S + 1) * k
      mkUT (2 * s + 1) ((2 + s + t) * (2 + 2 * X * (1 + s + t)) - 1 + 2 * t) (4 * t + 4)
  | 3 =>
      let P := 2 + 2 * s + t
      let Q := 2 + s + 2 * t
      let Y := -(9 * P * Q)
      mkUT (4 * s + 4) ((1 + s + t) * (4 - 2 * (2 + s + t) * Y) - 1 - 2 * t) (2 * t + 1)

theorem sqDiagQuadruple_def (s t k : ℤ) :
    sqDiagQuadruple s t k =
      ![mkUT 0 (-1) 1, mkUT 1 (-1) 0,
        mkUT (2 * s + 1)
          ((2 + s + t) *
            (2 + 2 * (9 * (2 + 2 * s + t) * (2 + s + 2 * t) + (3 * (1 + s + t) + 1) * k) *
              (1 + s + t)) - 1 + 2 * t)
          (4 * t + 4),
        mkUT (4 * s + 4)
          ((1 + s + t) *
            (4 - 2 * (2 + s + t) * (-(9 * (2 + 2 * s + t) * (2 + s + 2 * t)))) - 1 - 2 * t)
          (2 * t + 1)] := by
  ext i; fin_cases i <;> rfl

@[simp, grind =]
theorem sqDiagQuadruple_zero (s t k : ℤ) : sqDiagQuadruple s t k 0 = mkUT 0 (-1) 1 := by rfl

@[simp, grind =]
theorem sqDiagQuadruple_one (s t k : ℤ) : sqDiagQuadruple s t k 1 = mkUT 1 (-1) 0 := by rfl

@[simp, grind =]
theorem sqDiagQuadruple_two (s t k : ℤ) :
    sqDiagQuadruple s t k 2 =
      mkUT (2 * s + 1)
        ((2 + s + t) *
          (2 + 2 * (9 * (2 + 2 * s + t) * (2 + s + 2 * t) + (3 * (1 + s + t) + 1) * k) *
            (1 + s + t)) - 1 + 2 * t)
        (4 * t + 4) := by rfl

@[simp, grind =]
theorem sqDiagQuadruple_three (s t k : ℤ) :
    sqDiagQuadruple s t k 3 =
      mkUT (4 * s + 4)
        ((1 + s + t) *
          (4 - 2 * (2 + s + t) * (-(9 * (2 + 2 * s + t) * (2 + s + 2 * t)))) - 1 - 2 * t)
        (2 * t + 1) := by rfl

/-- For every $s, t \ge 0$ and every $k \in \mathbb{Z}$, `sqDiagQuadruple s t k` is an
upper-triangular Jordan $D(\begin{pmatrix} s^2 & 1 \\ 0 & t^2 \end{pmatrix})$-quadruple. -/
theorem isUTJordanDNMTuple_sqDiagQuadruple {s t : ℤ} (hs : 0 ≤ s) (ht : 0 ≤ t) (k : ℤ) :
    IsUTJordanDNMTuple (mkUT (s ^ 2) 1 (t ^ 2)) (sqDiagQuadruple s t k) := by
  let S : ℤ := 1 + s + t
  let P : ℤ := 2 + 2 * s + t
  let Q : ℤ := 2 + s + 2 * t
  let X : ℤ := 9 * P * Q + (3 * S + 1) * k
  let Y : ℤ := -(9 * P * Q)
  rw [isUTJordanDNMTuple_def, hasUTJordanDNProperty_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | {
      simp only [sqDiagQuadruple, mkUT_inj] at hij; omega
    }
  · intro i h0
    fin_cases i <;> {
      simp only [sqDiagQuadruple, ← mkUT_zero, mkUT_inj] at h0; omega
    }
  · intro i
    fin_cases i <;> exact mkUT_isUpperTriangular _ _ _
  · intro i j hij
    fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    · exact ⟨mkUT s 0 t, mkUT_isUpperTriangular _ _ _,
        (utJordanEq_iff ..).mpr ⟨by ring, by ring, by ring⟩⟩
    · exact ⟨mkUT s ((1 + s + t) * X) (t + 2), mkUT_isUpperTriangular _ _ _,
        (utJordanEq_iff ..).mpr ⟨by ring, by ring, by dsimp only [X, S, P, Q]; ring⟩⟩
    · exact ⟨mkUT s (-(2 + s + t) * Y) (t + 1), mkUT_isUpperTriangular _ _ _,
        (utJordanEq_iff ..).mpr ⟨by ring, by ring, by dsimp only [Y, P, Q]; ring⟩⟩
    · exact ⟨mkUT (s + 1) ((2 + s + t) * X) t, mkUT_isUpperTriangular _ _ _,
        (utJordanEq_iff ..).mpr ⟨by ring, by ring, by dsimp only [X, S, P, Q]; ring⟩⟩
    · exact ⟨mkUT (s + 2) (-(1 + s + t) * Y) t, mkUT_isUpperTriangular _ _ _,
        (utJordanEq_iff ..).mpr ⟨by ring, by ring, by dsimp only [Y, P, Q]; ring⟩⟩
    · exact ⟨mkUT (3 * s + 2)
        (S * (S + 1) * (2 * P + 1) * k + 18 * P * Q * S * (S + 1) + P * Q * (6 * S + 4))
        (3 * t + 2), mkUT_isUpperTriangular _ _ _,
        (utJordanEq_iff ..).mpr ⟨by ring, by ring, by dsimp only [S, P, Q]; ring⟩⟩

/-- For every $s, t \ge 0$ and every $k \in \mathbb{Z}$, `sqDiagQuadruple s t k` is a
non-degenerate upper-triangular Jordan
$D(\begin{pmatrix} s^2 & 1 \\ 0 & t^2 \end{pmatrix})$-quadruple. -/
theorem isNonDegenerateUTJordanDNMTuple_sqDiagQuadruple {s t : ℤ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (k : ℤ) :
    IsNonDegenerateUTJordanDNMTuple (mkUT (s ^ 2) 1 (t ^ 2)) (sqDiagQuadruple s t k) := by
  rw [isNonDegenerateUTJordanDNMTuple_def]
  refine ⟨isUTJordanDNMTuple_sqDiagQuadruple hs ht k, fun i j hij ↦ ?_⟩
  have hlt : ∀ u v : Fin 4, u < v →
      jordanMulQ (mat2ToRat (sqDiagQuadruple s t k u))
        (mat2ToRat (sqDiagQuadruple s t k v)) ≠ 0 := by
    intro u v huv h0
    fin_cases u <;> fin_cases v <;> try exact absurd huv (by decide)
    · have h01 := congrFun (congrFun h0 0) 1
      simp only [sqDiagQuadruple, jordanMulQ_mkUT, mkMat2Q_apply_zero_one,
        Matrix.zero_apply] at h01
      norm_num at h01
    · have h11 := congrFun (congrFun h0 1) 1
      simp only [sqDiagQuadruple, jordanMulQ_mkUT, mkMat2Q_apply_one_one,
        Matrix.zero_apply] at h11
      have hpos : (0 : ℚ) < ((1 * (4 * t + 4) : ℤ) : ℚ) := by
        exact_mod_cast (by omega : (0 : ℤ) < 1 * (4 * t + 4))
      linarith
    · have h11 := congrFun (congrFun h0 1) 1
      simp only [sqDiagQuadruple, jordanMulQ_mkUT, mkMat2Q_apply_one_one,
        Matrix.zero_apply] at h11
      have hpos : (0 : ℚ) < ((1 * (2 * t + 1) : ℤ) : ℚ) := by
        exact_mod_cast (by omega : (0 : ℤ) < 1 * (2 * t + 1))
      linarith
    · have h00 := congrFun (congrFun h0 0) 0
      simp only [sqDiagQuadruple, jordanMulQ_mkUT, mkMat2Q_apply_zero_zero,
        Matrix.zero_apply] at h00
      have hpos : (0 : ℚ) < ((1 * (2 * s + 1) : ℤ) : ℚ) := by
        exact_mod_cast (by omega : (0 : ℤ) < 1 * (2 * s + 1))
      linarith
    · have h00 := congrFun (congrFun h0 0) 0
      simp only [sqDiagQuadruple, jordanMulQ_mkUT, mkMat2Q_apply_zero_zero,
        Matrix.zero_apply] at h00
      have hpos : (0 : ℚ) < ((1 * (4 * s + 4) : ℤ) : ℚ) := by
        exact_mod_cast (by omega : (0 : ℤ) < 1 * (4 * s + 4))
      linarith
    · have h00 := congrFun (congrFun h0 0) 0
      simp only [sqDiagQuadruple, jordanMulQ_mkUT, mkMat2Q_apply_zero_zero,
        Matrix.zero_apply] at h00
      have hpos : (0 : ℚ) < (((2 * s + 1) * (4 * s + 4) : ℤ) : ℚ) := by
        exact_mod_cast (by nlinarith : (0 : ℤ) < (2 * s + 1) * (4 * s + 4))
      linarith
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt i j h
  · rw [jordanMulQ_comm]
    exact hlt j i h

/-- For all integers $s, t, r \in \mathbb{Z}$, the matrix
$\begin{pmatrix} s^2 & r \\ 0 & t^2 \end{pmatrix}$ admits infinitely many distinct upper-triangular
Jordan $D(N)$-quadruples. -/
theorem hasInfinitelyManyUTJordanDNQuadruples_sq_diag (s t r : ℤ) :
    HasInfinitelyManyUTJordanDNQuadruples (mkUT (s ^ 2) r (t ^ 2)) := by
  by_cases hr : r = 0
  · subst hr
    apply hasInfinitelyManyUTJordanDNQuadruples_of_isUTDiffOfSquares
    rw [isUTDiffOfSquares_def]
    refine ⟨mkUT s 0 t, mkUT 0 0 0, mkUT_isUpperTriangular _ _ _,
      mkUT_isUpperTriangular _ _ _, ?_⟩
    rw [mkUT_sq, mkUT_sq, mkUT_sub, mkUT_inj]
    exact ⟨by ring, by ring, by ring⟩
  · rw [← sq_abs s, ← sq_abs t]
    set s' : ℤ := |s|
    set t' : ℤ := |t|
    have hs' : 0 ≤ s' := abs_nonneg s
    have ht' : 0 ≤ t' := abs_nonneg t
    let fam : ℕ → Fin 4 → Matrix (Fin 2) (Fin 2) ℤ :=
      fun k i ↦ scaleUT r (sqDiagQuadruple s' t' (k : ℤ) i)
    let S : ℕ → Finset (Matrix (Fin 2) (Fin 2) ℤ) := fun k ↦ Finset.image (fam k) Finset.univ
    rw [hasInfinitelyManyUTJordanDNQuadruples_def]
    refine Set.infinite_of_injective_forall_mem (f := S) ?_ ?_
    · intro k₁ k₂ hS
      have hmem : fam k₁ 2 ∈ S k₂ := by
        rw [← hS]; exact Finset.mem_image.mpr ⟨2, Finset.mem_univ 2, rfl⟩
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
      have hj2 : j = 2 := by
        fin_cases j
        · simp only [fam, sqDiagQuadruple, scaleUT_mkUT, mkUT_inj] at hj; omega
        · simp only [fam, sqDiagQuadruple, scaleUT_mkUT, mkUT_inj] at hj; omega
        · rfl
        · simp only [fam, sqDiagQuadruple, scaleUT_mkUT, mkUT_inj] at hj; omega
      subst hj2
      simp only [fam, sqDiagQuadruple, scaleUT_mkUT, mkUT_inj] at hj
      have hb : (2 + s' + t') *
            (2 + 2 * (9 * (2 + 2 * s' + t') * (2 + s' + 2 * t') +
              (3 * (1 + s' + t') + 1) * (k₂ : ℤ)) * (1 + s' + t')) - 1 + 2 * t' =
          (2 + s' + t') *
            (2 + 2 * (9 * (2 + 2 * s' + t') * (2 + s' + 2 * t') +
              (3 * (1 + s' + t') + 1) * (k₁ : ℤ)) * (1 + s' + t')) - 1 + 2 * t' :=
        mul_left_cancel₀ hr hj.2.1
      have hcoef : 2 * (2 + s' + t') * (1 + s' + t') * (3 * (1 + s' + t') + 1) ≠ 0 := by
        have hpos : 0 < 2 * (2 + s' + t') * (1 + s' + t') * (3 * (1 + s' + t') + 1) := by
          positivity
        omega
      have hdiff : (2 * (2 + s' + t') * (1 + s' + t') * (3 * (1 + s' + t') + 1)) *
          ((k₂ : ℤ) - (k₁ : ℤ)) = 0 := by
        linarith
      have hkeq : (k₂ : ℤ) = (k₁ : ℤ) := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hcoef)
      exact (Int.natCast_inj.mp hkeq).symm
    · intro k
      refine ⟨fam k, ?_, rfl⟩
      have h1 := isUTJordanDNMTuple_scale (isUTJordanDNMTuple_sqDiagQuadruple hs' ht' (k : ℤ)) hr
      simpa only [mul_one] using h1

/-! ### 4. Scaled family for $\begin{pmatrix} 4 & 2t \\ 0 & 4 \end{pmatrix}$ -/

/-- Explicit family of four upper-triangular matrices forming an upper-triangular Jordan
$D(\begin{pmatrix} 4 & 2t \\ 0 & 4 \end{pmatrix})$-quadruple for every $t \neq 0$. -/
def fourTwoFourQuadruple (t : ℤ) : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => mkUT 0 t 0
  | 1 => mkUT 0 (2 * t) 12
  | 2 => mkUT 3 (2 * t) 1
  | 3 => mkUT 7 t 5

theorem fourTwoFourQuadruple_def (t : ℤ) :
    fourTwoFourQuadruple t = ![mkUT 0 t 0, mkUT 0 (2 * t) 12, mkUT 3 (2 * t) 1, mkUT 7 t 5] := by
  ext i; fin_cases i <;> rfl

@[simp, grind =]
theorem fourTwoFourQuadruple_zero (t : ℤ) : fourTwoFourQuadruple t 0 = mkUT 0 t 0 := by rfl

@[simp, grind =]
theorem fourTwoFourQuadruple_one (t : ℤ) : fourTwoFourQuadruple t 1 = mkUT 0 (2 * t) 12 := by rfl

@[simp, grind =]
theorem fourTwoFourQuadruple_two (t : ℤ) : fourTwoFourQuadruple t 2 = mkUT 3 (2 * t) 1 := by rfl

@[simp, grind =]
theorem fourTwoFourQuadruple_three (t : ℤ) : fourTwoFourQuadruple t 3 = mkUT 7 t 5 := by rfl

private lemma isUTJordanDNMTuple_fourTwoFour_one :
    IsUTJordanDNMTuple (mkUT 4 2 4) (fourTwoFourQuadruple 1) := by
  rw [isUTJordanDNMTuple_def, hasUTJordanDNProperty_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | {
      simp only [fourTwoFourQuadruple, mkUT_inj] at hij; omega
    }
  · intro i h0
    fin_cases i <;> {
      simp only [fourTwoFourQuadruple, ← mkUT_zero, mkUT_inj] at h0; omega
    }
  · intro i
    fin_cases i <;> exact mkUT_isUpperTriangular _ _ _
  · intro i j hij
    fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    · exact ⟨mkUT 2 2 2, mkUT_isUpperTriangular _ _ _,
        (utJordanEq_iff ..).mpr ⟨by norm_num, by norm_num, by norm_num⟩⟩
    · exact ⟨mkUT 2 1 2, mkUT_isUpperTriangular _ _ _,
        (utJordanEq_iff ..).mpr ⟨by norm_num, by norm_num, by norm_num⟩⟩
    · exact ⟨mkUT 2 2 2, mkUT_isUpperTriangular _ _ _,
        (utJordanEq_iff ..).mpr ⟨by norm_num, by norm_num, by norm_num⟩⟩
    · exact ⟨mkUT 2 3 4, mkUT_isUpperTriangular _ _ _,
        (utJordanEq_iff ..).mpr ⟨by norm_num, by norm_num, by norm_num⟩⟩
    · exact ⟨mkUT 2 2 8, mkUT_isUpperTriangular _ _ _,
        (utJordanEq_iff ..).mpr ⟨by norm_num, by norm_num, by norm_num⟩⟩
    · exact ⟨mkUT 5 2 3, mkUT_isUpperTriangular _ _ _,
        (utJordanEq_iff ..).mpr ⟨by norm_num, by norm_num, by norm_num⟩⟩

/-- For every nonzero integer $t$, `fourTwoFourQuadruple t` is an upper-triangular Jordan
$D(\begin{pmatrix} 4 & 2t \\ 0 & 4 \end{pmatrix})$-quadruple. -/
theorem isUTJordanDNMTuple_fourTwoFourQuadruple {t : ℤ} (ht : t ≠ 0) :
    IsUTJordanDNMTuple (mkUT 4 (2 * t) 4) (fourTwoFourQuadruple t) := by
  have h := isUTJordanDNMTuple_scale isUTJordanDNMTuple_fourTwoFour_one ht
  have hN : mkUT 4 (t * 2) 4 = mkUT 4 (2 * t) 4 := by rw [mul_comm]
  have hQ : (fun i ↦ scaleUT t (fourTwoFourQuadruple 1 i)) = fourTwoFourQuadruple t := by
    ext i
    fin_cases i <;> simp [fourTwoFourQuadruple, mul_comm]
  rwa [hN, hQ] at h

/-- The matrix $\begin{pmatrix} 4 & 2t \\ 0 & 4 \end{pmatrix}$ is representable as a
difference of two squares in $UT_2(\mathbb{Z})$ if and only if $t$ is even. -/
theorem isUTDiffOfSquares_fourTwoFourN_iff (t : ℤ) :
    IsUTDiffOfSquares (mkUT 4 (2 * t) 4) ↔ Even t := by
  rw [isUTDiffOfSquares_iff, Int.even_iff]
  simp only [Int.odd_iff]
  omega

private lemma isNonDegenerateUTJordanDNMTuple_fourTwoFour_one :
    IsNonDegenerateUTJordanDNMTuple (mkUT 4 2 4) (fourTwoFourQuadruple 1) := by
  rw [isNonDegenerateUTJordanDNMTuple_def]
  refine ⟨isUTJordanDNMTuple_fourTwoFour_one, fun i j hij h0 ↦ ?_⟩
  have h01 := congrFun (congrFun h0 0) 1
  fin_cases i <;> fin_cases j <;>
    simp only [fourTwoFourQuadruple, jordanMulQ_mkUT, mkMat2Q_apply_zero_one,
      Matrix.zero_apply] at h01
  all_goals first | exact absurd rfl hij | norm_num at h01

/-- For every nonzero integer $t$, `fourTwoFourQuadruple t` is a non-degenerate
upper-triangular Jordan $D(\begin{pmatrix} 4 & 2t \\ 0 & 4 \end{pmatrix})$-quadruple. -/
theorem isNonDegenerateUTJordanDNMTuple_fourTwoFourQuadruple {t : ℤ} (ht : t ≠ 0) :
    IsNonDegenerateUTJordanDNMTuple (mkUT 4 (2 * t) 4) (fourTwoFourQuadruple t) := by
  have h := isNonDegenerateUTJordanDNMTuple_scale isNonDegenerateUTJordanDNMTuple_fourTwoFour_one ht
  have hN : mkUT 4 (t * 2) 4 = mkUT 4 (2 * t) 4 := by rw [mul_comm]
  have hQ : (fun i ↦ scaleUT t (fourTwoFourQuadruple 1 i)) = fourTwoFourQuadruple t := by
    ext i
    fin_cases i <;> simp [fourTwoFourQuadruple, mul_comm]
  rwa [hN, hQ] at h

/-! ### 5. Section 4.5 classification and residual witnesses (Table 1) -/

/-- Unified classification of matrices $N = \begin{pmatrix} p & r \\ 0 & q \end{pmatrix}$ not
representable as a difference of two squares in $UT_2(\mathbb{Z})$: either $(p, q, r)$ falls
into one of the two partially solved residual congruence classes from Table 1, namely
$p \equiv q \equiv 1 \pmod 8$ with $r$ odd or $p \equiv q \equiv 4 \pmod{16}$ with $4 \nmid r$,
or no upper-triangular Jordan $D(N)$-quadruple exists. -/
theorem sec4_5_table1_classification (p r q : ℤ)
    (hnot : ¬ IsUTDiffOfSquares (mkUT p r q)) :
    ((p % 8 = 1 ∧ q % 8 = 1 ∧ r % 2 = 1) ∨ (p % 16 = 4 ∧ q % 16 = 4 ∧ r % 4 ≠ 0)) ∨
      ∀ A : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ, ¬ IsUTJordanDNMTuple (mkUT p r q) A := by
  rcases (not_isUTDiffOfSquares_iff_cases p r q).mp hnot with
    hI | ⟨hp, hq, hpq4, hr⟩ | ⟨hIII, hr4⟩ | ⟨hIV, hr⟩
  · exact Or.inr (not_isUTJordanDNMTuple_diag_two_mod_four hI)
  · rw [Int.odd_iff] at hp hq
    rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with hp1 | hp3
    · have hp8 : p % 8 = 1 ∨ p % 8 = 5 := by omega
      have hq8 : q % 8 = 1 ∨ q % 8 = 5 := by omega
      rcases hp8 with hp8 | hp8 <;> rcases hq8 with hq8 | hq8
      · exact Or.inl (Or.inl ⟨hp8, hq8, hr⟩)
      · rw [show p = 8 * (p / 8) + 1 by omega, show q = 8 * (q / 8) + 5 by omega,
          show r = 2 * (r / 2) + 1 by omega]
        exact Or.inr (not_isUTJordanDNMTuple_eight_one_five_odd (p / 8) (r / 2) (q / 8))
      · rw [show p = 8 * (p / 8) + 5 by omega, show q = 8 * (q / 8) + 1 by omega,
          show r = 2 * (r / 2) + 1 by omega]
        exact Or.inr (not_isUTJordanDNMTuple_eight_five_one_odd (p / 8) (r / 2) (q / 8))
      · rw [show p = 8 * (p / 8) + 5 by omega, show q = 8 * (q / 8) + 5 by omega,
          show r = 2 * (r / 2) + 1 by omega]
        exact Or.inr (not_isUTJordanDNMTuple_eight_five_five_odd (p / 8) (r / 2) (q / 8))
    · rw [show p = 4 * (p / 4) + 3 by omega, show q = 4 * (q / 4) + 3 by omega,
        show r = 2 * (r / 2) + 1 by omega]
      exact Or.inr (not_isUTJordanDNMTuple_four_add_three_odd (p / 4) (r / 2) (q / 4))
  · rcases hIII with ⟨hp16, hq16⟩ | ⟨hp16, hq16⟩
    · exact Or.inl (Or.inr ⟨hp16, hq16, hr4⟩)
    · rw [show p = 16 * (p / 16) + 12 by omega, show q = 16 * (q / 16) + 12 by omega]
      exact Or.inr (not_isUTJordanDNMTuple_sixteen_twelve_twelve
        (fun hdvd ↦ hr4 (Int.dvd_iff_emod_eq_zero.mp hdvd)))
  · rw [show r = 2 * (r / 2) + 1 by omega]
    rcases hIV with ⟨hp16, hq16⟩ | ⟨hp16, hq16⟩ | ⟨hp16, hq16⟩
    · rw [show p = 16 * (p / 16) + 4 by omega, show q = 16 * (q / 16) + 12 by omega]
      exact Or.inr (not_isUTJordanDNMTuple_sixteen_four_twelve_odd (p / 16) (r / 2) (q / 16))
    · rw [show p = 16 * (p / 16) + 8 by omega, show q = 16 * (q / 16) + 8 by omega]
      exact Or.inr (not_isUTJordanDNMTuple_sixteen_eight_eight_odd (p / 16) (r / 2) (q / 16))
    · rw [show p = 16 * (p / 16) + 12 by omega, show q = 16 * (q / 16) + 4 by omega]
      exact Or.inr (not_isUTJordanDNMTuple_sixteen_twelve_four_odd (p / 16) (r / 2) (q / 16))

private lemma odd_sq_emod_eight (k : ℤ) : (2 * k + 1) ^ 2 % 8 = 1 := by
  have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hk with hk | hk
  · have h : k = 2 * (k / 2) := by omega
    rw [h, show (2 * (2 * (k / 2)) + 1) ^ 2 = 8 * (2 * (k / 2) ^ 2 + k / 2) + 1 by ring]
    omega
  · have h : k = 2 * (k / 2) + 1 := by omega
    rw [h, show (2 * (2 * (k / 2) + 1) + 1) ^ 2 =
      8 * (2 * (k / 2) ^ 2 + 3 * (k / 2) + 1) + 1 by ring]
    omega

private lemma four_k_add_two_sq_emod_sixteen (k : ℤ) : (4 * k + 2) ^ 2 % 16 = 4 := by
  have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hk with hk | hk
  · have h : k = 2 * (k / 2) := by omega
    rw [h, show (4 * (2 * (k / 2)) + 2) ^ 2 = 16 * (4 * (k / 2) ^ 2 + 2 * (k / 2)) + 4 by ring]
    omega
  · have h : k = 2 * (k / 2) + 1 := by omega
    rw [h, show (4 * (2 * (k / 2) + 1) + 2) ^ 2 =
      16 * (4 * (k / 2) ^ 2 + 6 * (k / 2) + 2) + 4 by ring]
    omega

/-- Infinite existence witnesses inside both residual non-representable congruence classes of
Table 1: square-diagonal matrices in Case II ($(p, q) \equiv (1, 1) \pmod 8$, $r$ odd) and
Case III ($(p, q) \equiv (4, 4) \pmod{16}$, $r$ odd). -/
theorem sec4_5_residual_witnesses :
    (∀ k n m : ℤ,
      let s := 2 * k + 1
      let t := 2 * n + 1
      (s ^ 2 % 8 = 1 ∧ t ^ 2 % 8 = 1 ∧ (2 * m + 1) % 2 = 1) ∧
        ¬ IsUTDiffOfSquares (mkUT (s ^ 2) (2 * m + 1) (t ^ 2)) ∧
        HasInfinitelyManyUTJordanDNQuadruples (mkUT (s ^ 2) (2 * m + 1) (t ^ 2))) ∧
    (∀ k n m : ℤ,
      let s := 4 * k + 2
      let t := 4 * n + 2
      (s ^ 2 % 16 = 4 ∧ t ^ 2 % 16 = 4 ∧ (2 * m + 1) % 4 ≠ 0) ∧
        ¬ IsUTDiffOfSquares (mkUT (s ^ 2) (2 * m + 1) (t ^ 2)) ∧
        HasInfinitelyManyUTJordanDNQuadruples (mkUT (s ^ 2) (2 * m + 1) (t ^ 2))) := by
  refine ⟨fun k n m ↦ ?_, fun k n m ↦ ?_⟩
  · dsimp only
    have hs : (2 * k + 1) ^ 2 % 8 = 1 := odd_sq_emod_eight k
    have ht : (2 * n + 1) ^ 2 % 8 = 1 := odd_sq_emod_eight n
    have hnot : ¬ IsUTDiffOfSquares (mkUT ((2 * k + 1) ^ 2) (2 * m + 1) ((2 * n + 1) ^ 2)) := by
      rw [not_isUTDiffOfSquares_iff_cases, Int.odd_iff, Int.odd_iff]
      exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)
    exact ⟨⟨hs, ht, by omega⟩, hnot, hasInfinitelyManyUTJordanDNQuadruples_sq_diag _ _ _⟩
  · dsimp only
    have hs : (4 * k + 2) ^ 2 % 16 = 4 := four_k_add_two_sq_emod_sixteen k
    have ht : (4 * n + 2) ^ 2 % 16 = 4 := four_k_add_two_sq_emod_sixteen n
    have hnot : ¬ IsUTDiffOfSquares (mkUT ((4 * k + 2) ^ 2) (2 * m + 1) ((4 * n + 2) ^ 2)) := by
      rw [not_isUTDiffOfSquares_iff_cases]
      exact Or.inr (Or.inr (Or.inl ⟨Or.inl ⟨hs, ht⟩, by omega⟩))
    exact ⟨⟨hs, ht, by omega⟩, hnot, hasInfinitelyManyUTJordanDNQuadruples_sq_diag _ _ _⟩

/-- Explicit residual witnesses covering `unitDiagQuadruple` for $(1, 2m+1, 1)$,
`fourTwoFourQuadruple` for $(4, 2(2m+1), 4)$ ($r \equiv 2 \pmod 4$), and general square-diagonal
matrices with $s = 4k+2$, $t = 4n+2$, and $4 \nmid r$. -/
theorem sec4_5_residual_explicit_witnesses :
    (∀ m : ℤ,
      ¬ IsUTDiffOfSquares (mkUT 1 (2 * m + 1) 1) ∧
        IsNonDegenerateUTJordanDNMTuple (mkUT 1 (2 * m + 1) 1) (unitDiagQuadruple (2 * m + 1))) ∧
    (∀ m : ℤ,
      (4 % 16 = 4 ∧ 4 % 16 = 4 ∧ (2 * (2 * m + 1)) % 4 ≠ 0) ∧
        ¬ IsUTDiffOfSquares (mkUT 4 (2 * (2 * m + 1)) 4) ∧
        IsNonDegenerateUTJordanDNMTuple (mkUT 4 (2 * (2 * m + 1)) 4)
          (fourTwoFourQuadruple (2 * m + 1))) ∧
    (∀ k n r : ℤ, r % 4 ≠ 0 →
      let s := 4 * k + 2
      let t := 4 * n + 2
      (s ^ 2 % 16 = 4 ∧ t ^ 2 % 16 = 4 ∧ r % 4 ≠ 0) ∧
        ¬ IsUTDiffOfSquares (mkUT (s ^ 2) r (t ^ 2)) ∧
        HasInfinitelyManyUTJordanDNQuadruples (mkUT (s ^ 2) r (t ^ 2))) := by
  refine ⟨fun m ↦ ⟨?_, isNonDegenerateUTJordanDNMTuple_unitDiagQuadruple (2 * m + 1)⟩,
    fun m ↦ ⟨⟨by omega, by omega, by omega⟩, ?_,
      isNonDegenerateUTJordanDNMTuple_fourTwoFourQuadruple (by omega)⟩,
    fun k n r hr ↦ ?_⟩
  · rw [isUTDiffOfSquares_mkUT_one_one_iff, Int.even_iff]
    omega
  · rw [isUTDiffOfSquares_fourTwoFourN_iff, Int.even_iff]
    omega
  · dsimp only
    have hs : (4 * k + 2) ^ 2 % 16 = 4 := four_k_add_two_sq_emod_sixteen k
    have ht : (4 * n + 2) ^ 2 % 16 = 4 := four_k_add_two_sq_emod_sixteen n
    have hnot : ¬ IsUTDiffOfSquares (mkUT ((4 * k + 2) ^ 2) r ((4 * n + 2) ^ 2)) := by
      rw [not_isUTDiffOfSquares_iff_cases]
      exact Or.inr (Or.inr (Or.inl ⟨Or.inl ⟨hs, ht⟩, hr⟩))
    exact ⟨⟨hs, ht, hr⟩, hnot, hasInfinitelyManyUTJordanDNQuadruples_sq_diag _ _ _⟩

/-! ### 6. Polynomial construction for $\begin{pmatrix} 4k+3 & 2m \\ 0 & 4n+3 \end{pmatrix}$ -/

/-- Upper-right parameter $b = (4 + 3k + 3n)t + 3m - 2w$ for the polynomial construction. -/
def sec5B (k m n t w : ℤ) : ℤ :=
  (4 + 3 * k + 3 * n) * t + 3 * m - 2 * w

theorem sec5B_def (k m n t w : ℤ) :
    sec5B k m n t w = (4 + 3 * k + 3 * n) * t + 3 * m - 2 * w := by rfl

/-- Upper-right parameter $y = w(4 + 3k + 3n) - \frac{b}{2}(2 + 8k + 9k^2 + 8n + 9n^2) - 2m$
for the polynomial construction. -/
def sec5Y (k m n t w : ℤ) : ℤ :=
  w * (4 + 3 * k + 3 * n) -
    (sec5B k m n t w * (2 + 8 * k + 9 * k ^ 2 + 8 * n + 9 * n ^ 2)) / 2 - 2 * m

theorem sec5Y_def (k m n t w : ℤ) :
    sec5Y k m n t w =
      w * (4 + 3 * k + 3 * n) -
        (sec5B k m n t w * (2 + 8 * k + 9 * k ^ 2 + 8 * n + 9 * n ^ 2)) / 2 - 2 * m := by rfl

/-- First matrix $A = \begin{pmatrix} 1 & b \\ 0 & 1 \end{pmatrix}$ of the polynomial family. -/
def sec5A (k m n t w : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  mkUT 1 (sec5B k m n t w) 1

theorem sec5A_def (k m n t w : ℤ) : sec5A k m n t w = mkUT 1 (sec5B k m n t w) 1 := by rfl

/-- Second matrix $B = \begin{pmatrix} 9k^2+8k+1 & y \\ 0 & 9n^2+8n+1 \end{pmatrix}$ of the
polynomial family. -/
def sec5BMat (k m n t w : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  mkUT (9 * k ^ 2 + 8 * k + 1) (sec5Y k m n t w) (9 * n ^ 2 + 8 * n + 1)

theorem sec5BMat_def (k m n t w : ℤ) :
    sec5BMat k m n t w =
      mkUT (9 * k ^ 2 + 8 * k + 1) (sec5Y k m n t w) (9 * n ^ 2 + 8 * n + 1) := by rfl

/-- Auxiliary square root $R = \begin{pmatrix} 3k+2 & w \\ 0 & 3n+2 \end{pmatrix}$ satisfying
$A \circ B + N = R^2$. -/
def sec5R (k n w : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  mkUT (3 * k + 2) w (3 * n + 2)

theorem sec5R_def (k n w : ℤ) : sec5R k n w = mkUT (3 * k + 2) w (3 * n + 2) := by rfl

/-- Third matrix $C = A + B + 2R$ of the polynomial family. -/
def sec5C (k m n t w : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  sec5A k m n t w + sec5BMat k m n t w + 2 • sec5R k n w

theorem sec5C_def (k m n t w : ℤ) :
    sec5C k m n t w = sec5A k m n t w + sec5BMat k m n t w + 2 • sec5R k n w := by rfl

/-- Fourth matrix $D = A + 4B + 4R$ of the polynomial family. -/
def sec5D (k m n t w : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  sec5A k m n t w + 4 • sec5BMat k m n t w + 4 • sec5R k n w

theorem sec5D_def (k m n t w : ℤ) :
    sec5D k m n t w = sec5A k m n t w + 4 • sec5BMat k m n t w + 4 • sec5R k n w := by rfl

/-- The four-matrix polynomial family $(A, B, C, D)$ for
$N = \begin{pmatrix} 4k+3 & 2m \\ 0 & 4n+3 \end{pmatrix}$. -/
def sec5Quadruple (k m n t w : ℤ) : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => sec5A k m n t w
  | 1 => sec5BMat k m n t w
  | 2 => sec5C k m n t w
  | 3 => sec5D k m n t w

theorem sec5Quadruple_def (k m n t w : ℤ) :
    sec5Quadruple k m n t w =
      ![sec5A k m n t w, sec5BMat k m n t w, sec5C k m n t w, sec5D k m n t w] := by
  ext i; fin_cases i <;> rfl

@[simp, grind =]
theorem sec5Quadruple_zero (k m n t w : ℤ) :
    sec5Quadruple k m n t w 0 = sec5A k m n t w := by rfl

@[simp, grind =]
theorem sec5Quadruple_one (k m n t w : ℤ) :
    sec5Quadruple k m n t w 1 = sec5BMat k m n t w := by rfl

@[simp, grind =]
theorem sec5Quadruple_two (k m n t w : ℤ) :
    sec5Quadruple k m n t w 2 = sec5C k m n t w := by rfl

@[simp, grind =]
theorem sec5Quadruple_three (k m n t w : ℤ) :
    sec5Quadruple k m n t w 3 = sec5D k m n t w := by rfl

private lemma sec5C_eq_mkUT (k m n t w : ℤ) :
    sec5C k m n t w =
      mkUT (9 * k ^ 2 + 14 * k + 6) (sec5B k m n t w + sec5Y k m n t w + 2 * w)
        (9 * n ^ 2 + 14 * n + 6) := by
  rw [sec5C_def, sec5A_def, sec5BMat_def, sec5R_def, two_smul]
  simp only [mkUT_add, mkUT_inj]
  exact ⟨by ring, by ring, by ring⟩

private lemma sec5D_eq_mkUT (k m n t w : ℤ) :
    sec5D k m n t w =
      mkUT (36 * k ^ 2 + 44 * k + 13) (sec5B k m n t w + 4 * sec5Y k m n t w + 4 * w)
        (36 * n ^ 2 + 44 * n + 13) := by
  rw [sec5D_def, sec5A_def, sec5BMat_def, sec5R_def]
  have h4 : ∀ a b c : ℤ, (4 : ℕ) • mkUT a b c = mkUT (4 * a) (4 * b) (4 * c) := by
    intro a b c
    simp only [succ_nsmul, zero_nsmul, zero_add, mkUT_add, mkUT_inj]
    exact ⟨by ring, by ring, by ring⟩
  rw [h4, h4]
  simp only [mkUT_add, mkUT_inj]
  exact ⟨by ring, trivial, by ring⟩

private lemma sec5_two_mul_Y {k m n t w : ℤ} (hpar : (k + n) % 2 = 0 ∨ t % 2 = m % 2) :
    2 * sec5Y k m n t w =
      2 * w * (4 + 3 * k + 3 * n) -
        sec5B k m n t w * (2 + 8 * k + 9 * k ^ 2 + 8 * n + 9 * n ^ 2) - 4 * m := by
  have hdvd : (2 : ℤ) ∣ sec5B k m n t w * (2 + 8 * k + 9 * k ^ 2 + 8 * n + 9 * n ^ 2) := by
    by_cases hkn : (k + n) % 2 = 0
    · refine dvd_mul_of_dvd_right ?_ _
      obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hkn
      refine ⟨1 + 4 * (k + n) + 9 * (2 * q ^ 2 - k * n), ?_⟩
      have hsq : k ^ 2 + n ^ 2 = (k + n) ^ 2 - 2 * k * n := by ring
      linear_combination 9 * hsq + 9 * (k + n + 2 * q) * hq
    · have htm : t % 2 = m % 2 := hpar.resolve_left hkn
      refine dvd_mul_of_dvd_left ?_ _
      have hb : sec5B k m n t w = (4 + 3 * k + 3 * n) * t + 3 * m - 2 * w := rfl
      have hmod : sec5B k m n t w % 2 = 0 := by
        rw [hb]
        set qkn : ℤ := (4 + 3 * k + 3 * n) / 2
        set qt : ℤ := t / 2
        set qm : ℤ := m / 2
        have hkn1 : 4 + 3 * k + 3 * n = 2 * qkn + 1 := by omega
        have ht : t = 2 * qt + t % 2 := by omega
        have hm : m = 2 * qm + m % 2 := by omega
        have hrew : (4 + 3 * k + 3 * n) * t + 3 * m - 2 * w =
            2 * (qkn * t + qt + 3 * qm - w + t % 2) + (3 * (m % 2) - t % 2) := by
          linear_combination t * hkn1 + ht + 3 * hm
        omega
      exact Int.dvd_of_emod_eq_zero hmod
  rw [sec5Y_def]
  have hmul := Int.mul_ediv_cancel' hdvd
  linarith

private lemma jordanEq_regular_ext_left {A B N R : Matrix (Fin 2) (Fin 2) ℤ}
    (h : JordanEq A B N R) : JordanEq A (A + B + 2 • R) N (A + R) := by
  rw [jordanEq_iff] at h ⊢
  have hL : A * (A + B + 2 • R) + (A + B + 2 • R) * A + 2 • N =
      2 • (A * A) + (A * B + B * A + 2 • N) + 2 • (A * R + R * A) := by
    simp only [mul_add, add_mul, two_smul]; abel
  rw [hL, h]
  simp only [sq, mul_add, add_mul, two_smul]; abel

private lemma jordanEq_regular_ext_right {A B N R : Matrix (Fin 2) (Fin 2) ℤ}
    (h : JordanEq A B N R) : JordanEq B (A + B + 2 • R) N (B + R) := by
  rw [add_comm A B]
  exact jordanEq_regular_ext_left ((jordanEq_comm A B N R).mp h)

/-- Whenever $k + n$ is even or $t \equiv m \pmod 2$, the polynomial family `sec5Quadruple` has the
upper-triangular Jordan $D(\begin{pmatrix} 4k+3 & 2m \\ 0 & 4n+3 \end{pmatrix})$-property. -/
theorem hasUTJordanDNProperty_sec5Quadruple {k m n t w : ℤ}
    (hpar : (k + n) % 2 = 0 ∨ t % 2 = m % 2) :
    HasUTJordanDNProperty (mkUT (4 * k + 3) (2 * m) (4 * n + 3)) (sec5Quadruple k m n t w) := by
  have h2y := sec5_two_mul_Y (w := w) hpar
  set A := sec5A k m n t w
  set B := sec5BMat k m n t w
  set R := sec5R k n w
  set C := sec5C k m n t w
  set D := sec5D k m n t w
  set N := mkUT (4 * k + 3) (2 * m) (4 * n + 3)
  have hAB : JordanEq A B N R := by
    dsimp only [A, B, R, N]
    rw [sec5A_def, sec5BMat_def, sec5R_def, utJordanEq_iff]
    exact ⟨by ring, by ring, by linarith⟩
  have hAC : JordanEq A C N (A + R) := jordanEq_regular_ext_left hAB
  have hBC : JordanEq B C N (B + R) := jordanEq_regular_ext_right hAB
  have hD_ext : D = B + C + 2 • (B + R) := by
    dsimp only [D, C]
    rw [sec5D_def, sec5C_def]
    have h4B : (4 : ℕ) • B = B + B + B + B := by simp only [succ_nsmul, zero_nsmul, zero_add]
    have h4R : (4 : ℕ) • R = R + R + R + R := by simp only [succ_nsmul, zero_nsmul, zero_add]
    rw [h4B, h4R]; simp only [two_smul]; abel
  have hBD : JordanEq B D N (B + (B + R)) := by
    rw [hD_ext]; exact jordanEq_regular_ext_left hBC
  have hCD : JordanEq C D N (C + (B + R)) := by
    rw [hD_ext]; exact jordanEq_regular_ext_right hBC
  have hAD : JordanEq A D N
      (mkUT (2 * (3 * k + 2)) ((5 + 3 * k + 3 * n) * t + 3 * m) (2 * (3 * n + 2))) := by
    dsimp only [A, D, N]
    rw [sec5A_def, sec5D_eq_mkUT, utJordanEq_iff]
    refine ⟨by ring, by ring, ?_⟩
    have hb : sec5B k m n t w = (4 + 3 * k + 3 * n) * t + 3 * m - 2 * w := rfl
    linear_combination 4 * h2y + (20 + 12 * k + 12 * n) * hb
  have hAut : A.IsUpperTriangular := by
    dsimp only [A]; rw [sec5A_def]; exact mkUT_isUpperTriangular _ _ _
  have hBut : B.IsUpperTriangular := by
    dsimp only [B]; rw [sec5BMat_def]; exact mkUT_isUpperTriangular _ _ _
  have hRut : R.IsUpperTriangular := by
    dsimp only [R]; rw [sec5R_def]; exact mkUT_isUpperTriangular _ _ _
  have hCut : C.IsUpperTriangular := by
    dsimp only [C]; rw [sec5C_eq_mkUT]; exact mkUT_isUpperTriangular _ _ _
  have hDut : D.IsUpperTriangular := by
    dsimp only [D]; rw [sec5D_eq_mkUT]; exact mkUT_isUpperTriangular _ _ _
  have hutAdd : ∀ {X Y : Matrix (Fin 2) (Fin 2) ℤ},
      X.IsUpperTriangular → Y.IsUpperTriangular → (X + Y).IsUpperTriangular := by
    intro X Y hX hY
    rw [isUpperTriangular_iff_one_zero] at hX hY ⊢
    simp [hX, hY]
  rw [hasUTJordanDNProperty_def]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i
    · exact hAut
    · exact hBut
    · exact hCut
    · exact hDut
  · fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    · exact ⟨R, hRut, hAB⟩
    · exact ⟨A + R, hutAdd hAut hRut, hAC⟩
    · exact ⟨_, mkUT_isUpperTriangular _ _ _, hAD⟩
    · exact ⟨B + R, hutAdd hBut hRut, hBC⟩
    · exact ⟨B + (B + R), hutAdd hBut (hutAdd hBut hRut), hBD⟩
    · exact ⟨C + (B + R), hutAdd hCut (hutAdd hBut hRut), hCD⟩

private lemma sec5_poly2_ne_zero (x : ℤ) : 9 * x ^ 2 + 8 * x + 1 ≠ 0 := by
  rcases le_or_gt 0 x with h | h
  · nlinarith
  · have : 9 * x ^ 2 + 8 * x + 1 = 9 * (x + 1) ^ 2 - 10 * (x + 1) + 2 := by ring
    nlinarith

private lemma sec5_poly3_ne_zero (x : ℤ) : 9 * x ^ 2 + 14 * x + 6 ≠ 0 := by
  have : 9 * (9 * x ^ 2 + 14 * x + 6) = (9 * x + 7) ^ 2 + 5 := by ring
  nlinarith

private lemma sec5_poly4_ne_zero (x : ℤ) : 36 * x ^ 2 + 44 * x + 13 ≠ 0 := by
  have hfac : 36 * x ^ 2 + 44 * x + 13 = (2 * x + 1) * (18 * x + 13) := by ring
  rw [hfac]
  intro h
  rcases mul_eq_zero.mp h with h1 | h2 <;> omega

private lemma sec5_poly1_eq_poly2_iff (x : ℤ) : 1 = 9 * x ^ 2 + 8 * x + 1 ↔ x = 0 := by
  constructor
  · intro h
    have : x * (9 * x + 8) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h2
    · exact h1
    · omega
  · rintro rfl; norm_num

private lemma sec5_poly1_eq_poly3_iff (x : ℤ) : 1 = 9 * x ^ 2 + 14 * x + 6 ↔ x = -1 := by
  constructor
  · intro h
    have : (x + 1) * (9 * x + 5) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h2 <;> omega
  · rintro rfl; norm_num

private lemma sec5_poly1_ne_poly4 (x : ℤ) : 1 ≠ 36 * x ^ 2 + 44 * x + 13 := by
  intro h
  have h0 : 9 * x ^ 2 + 11 * x + 3 = 0 := by linarith
  rcases le_or_gt 0 x with hx | hx
  · nlinarith
  · have : 9 * x ^ 2 + 11 * x + 3 = 9 * (x + 1) ^ 2 - 7 * (x + 1) + 1 := by ring
    nlinarith

private lemma sec5_poly2_ne_poly3 (x : ℤ) :
    9 * x ^ 2 + 8 * x + 1 ≠ 9 * x ^ 2 + 14 * x + 6 := by
  omega

private lemma sec5_poly2_ne_poly4 (x : ℤ) :
    9 * x ^ 2 + 8 * x + 1 ≠ 36 * x ^ 2 + 44 * x + 13 := by
  intro h
  have : (3 * x + 2) ^ 2 = 0 := by linarith
  have : 3 * x + 2 = 0 := sq_eq_zero_iff.mp this
  omega

private lemma sec5_poly3_ne_poly4 (x : ℤ) :
    9 * x ^ 2 + 14 * x + 6 ≠ 36 * x ^ 2 + 44 * x + 13 := by
  intro h
  have : (3 * x + 1) * (9 * x + 7) = 0 := by linarith
  rcases mul_eq_zero.mp this with h1 | h2 <;> omega

/-- None of the four matrices in `sec5Quadruple k m n t w` is the zero matrix. -/
theorem sec5Quadruple_ne_zero (k m n t w : ℤ) (i : Fin 4) :
    sec5Quadruple k m n t w i ≠ 0 := by
  fin_cases i
  · intro h
    simp only [sec5Quadruple, sec5A_def, ← mkUT_zero, mkUT_inj] at h
    omega
  · intro h
    simp only [sec5Quadruple, sec5BMat_def, ← mkUT_zero, mkUT_inj] at h
    exact sec5_poly2_ne_zero k h.1
  · intro h
    simp only [sec5Quadruple, sec5C_eq_mkUT, ← mkUT_zero, mkUT_inj] at h
    exact sec5_poly3_ne_zero k h.1
  · intro h
    simp only [sec5Quadruple, sec5D_eq_mkUT, ← mkUT_zero, mkUT_inj] at h
    exact sec5_poly4_ne_zero k h.1

/-- The four matrices of `sec5Quadruple k m n t w` are pairwise distinct if and only if neither of
the two exceptional cases $(k = n = 0 \land w = t + m)$ nor $(k = n = -1 \land t + w = 2m)$
occurs. -/
theorem sec5Quadruple_injective_iff (k m n t w : ℤ) :
    Function.Injective (sec5Quadruple k m n t w) ↔
      ¬ (k = 0 ∧ n = 0 ∧ w = t + m) ∧ ¬ (k = -1 ∧ n = -1 ∧ t + w = 2 * m) := by
  have hAB : sec5A k m n t w = sec5BMat k m n t w ↔ k = 0 ∧ n = 0 ∧ w = t + m := by
    rw [sec5A_def, sec5BMat_def, mkUT_inj, sec5_poly1_eq_poly2_iff, sec5_poly1_eq_poly2_iff]
    constructor
    · rintro ⟨rfl, hb, rfl⟩
      rw [sec5B_def, sec5Y_def, sec5B_def] at hb
      have hdiv : ((4 + 3 * 0 + 3 * 0) * t + 3 * m - 2 * w) *
            (2 + 8 * 0 + 9 * 0 ^ 2 + 8 * 0 + 9 * 0 ^ 2) / 2 =
          4 * t + 3 * m - 2 * w := by omega
      exact ⟨rfl, rfl, by omega⟩
    · rintro ⟨rfl, rfl, rfl⟩
      refine ⟨rfl, ?_, rfl⟩
      rw [sec5B_def, sec5Y_def, sec5B_def]
      omega
  have hAC : sec5A k m n t w = sec5C k m n t w ↔ k = -1 ∧ n = -1 ∧ t + w = 2 * m := by
    rw [sec5A_def, sec5C_eq_mkUT, mkUT_inj, sec5_poly1_eq_poly3_iff, sec5_poly1_eq_poly3_iff]
    constructor
    · rintro ⟨rfl, hb, rfl⟩
      rw [sec5B_def, sec5Y_def, sec5B_def] at hb
      have hdiv : ((4 + 3 * (-1) + 3 * (-1)) * t + 3 * m - 2 * w) *
            (2 + 8 * (-1) + 9 * (-1) ^ 2 + 8 * (-1) + 9 * (-1) ^ 2) / 2 =
          2 * (-2 * t + 3 * m - 2 * w) := by omega
      exact ⟨rfl, rfl, by omega⟩
    · rintro ⟨rfl, rfl, hw⟩
      refine ⟨rfl, ?_, rfl⟩
      rw [sec5B_def, sec5Y_def, sec5B_def]
      omega
  have hAD : sec5A k m n t w ≠ sec5D k m n t w := by
    intro h; rw [sec5A_def, sec5D_eq_mkUT, mkUT_inj] at h; exact sec5_poly1_ne_poly4 k h.1
  have hBC : sec5BMat k m n t w ≠ sec5C k m n t w := by
    intro h; rw [sec5BMat_def, sec5C_eq_mkUT, mkUT_inj] at h; exact sec5_poly2_ne_poly3 k h.1
  have hBD : sec5BMat k m n t w ≠ sec5D k m n t w := by
    intro h; rw [sec5BMat_def, sec5D_eq_mkUT, mkUT_inj] at h; exact sec5_poly2_ne_poly4 k h.1
  have hCD : sec5C k m n t w ≠ sec5D k m n t w := by
    intro h; rw [sec5C_eq_mkUT, sec5D_eq_mkUT, mkUT_inj] at h; exact sec5_poly3_ne_poly4 k h.1
  constructor
  · intro hinj
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have : (0 : Fin 4) = 1 := hinj (hAB.mpr h)
      exact absurd this (by decide)
    · have : (0 : Fin 4) = 2 := hinj (hAC.mpr h)
      exact absurd this (by decide)
  · rintro ⟨h1, h2⟩ i j hij
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact absurd (hAB.mp hij) h1
      | exact absurd (hAB.mp hij.symm) h1
      | exact absurd (hAC.mp hij) h2
      | exact absurd (hAC.mp hij.symm) h2
      | exact absurd hij hAD
      | exact absurd hij.symm hAD
      | exact absurd hij hBC
      | exact absurd hij.symm hBC
      | exact absurd hij hBD
      | exact absurd hij.symm hBD
      | exact absurd hij hCD
      | exact absurd hij.symm hCD

/-- Under the parity condition and outside the two exceptional affine lines, `sec5Quadruple` is an
upper-triangular Jordan $D(\begin{pmatrix} 4k+3 & 2m \\ 0 & 4n+3 \end{pmatrix})$-quadruple. -/
theorem isUTJordanDNMTuple_sec5Quadruple {k m n t w : ℤ}
    (hpar : (k + n) % 2 = 0 ∨ t % 2 = m % 2)
    (h1 : ¬ (k = 0 ∧ n = 0 ∧ w = t + m))
    (h2 : ¬ (k = -1 ∧ n = -1 ∧ t + w = 2 * m)) :
    IsUTJordanDNMTuple (mkUT (4 * k + 3) (2 * m) (4 * n + 3)) (sec5Quadruple k m n t w) :=
  (isUTJordanDNMTuple_def ..).mpr
    ⟨(sec5Quadruple_injective_iff k m n t w).mpr ⟨h1, h2⟩,
      sec5Quadruple_ne_zero k m n t w,
      hasUTJordanDNProperty_sec5Quadruple hpar⟩

/-- For all integers $k, m, n \in \mathbb{Z}$, the polynomial construction yields infinitely many
distinct upper-triangular Jordan
$D(\begin{pmatrix} 4k+3 & 2m \\ 0 & 4n+3 \end{pmatrix})$-quadruples. -/
theorem hasInfinitelyManyUTJordanDNQuadruples_sec5 (k m n : ℤ) :
    HasInfinitelyManyUTJordanDNQuadruples (mkUT (4 * k + 3) (2 * m) (4 * n + 3)) := by
  let P₂ : ℤ := 2 + 8 * k + 9 * k ^ 2 + 8 * n + 9 * n ^ 2
  let C₀ : ℤ := (7 + 3 * k + 3 * n) * m
  let C₁ : ℤ := C₀ * P₂ + 4 * m
  let α : ℤ := 9 * k ^ 2 + 11 * k + 9 * n ^ 2 + 11 * n + 6
  have hα : 2 ≤ α := by
    have hk : -2 ≤ 9 * k ^ 2 + 11 * k := by
      rcases le_or_gt 0 k with h | h
      · nlinarith
      · have : 9 * k ^ 2 + 11 * k + 2 = (k + 1) * (9 * k + 2) := by ring
        nlinarith
    have hn : -2 ≤ 9 * n ^ 2 + 11 * n := by
      rcases le_or_gt 0 n with h | h
      · nlinarith
      · have : 9 * n ^ 2 + 11 * n + 2 = (n + 1) * (9 * n + 2) := by ring
        nlinarith
    dsimp only [α]; linarith
  let W₀ : ℤ := |2 * C₀| + |C₁| + |2 * m| + |m| + 1
  have hW₀ : 0 < W₀ := by positivity
  let wSeq : ℕ → ℤ := fun j ↦ W₀ + (j : ℤ)
  let S : ℕ → Finset (Matrix (Fin 2) (Fin 2) ℤ) :=
    fun j ↦ Finset.image (sec5Quadruple k m n m (wSeq j)) Finset.univ
  have h2y : ∀ j, 2 * sec5Y k m n m (wSeq j) = 2 * α * wSeq j - C₁ := by
    intro j
    have h := sec5_two_mul_Y (k := k) (m := m) (n := n) (t := m) (w := wSeq j) (Or.inr rfl)
    have hb : sec5B k m n m (wSeq j) = C₀ - 2 * wSeq j := by
      rw [sec5B_def]; dsimp only [C₀]; ring
    rw [h, hb]; dsimp only [α, P₂, C₁]; ring
  have hmin : ∀ j i,
      (sec5Quadruple k m n m (wSeq j) 0) 0 1 ≤ (sec5Quadruple k m n m (wSeq j) i) 0 1 := by
    intro j i
    have hw : W₀ ≤ wSeq j := by dsimp only [wSeq]; omega
    have h2yj := h2y j
    have hbj : sec5B k m n m (wSeq j) = C₀ - 2 * wSeq j := by
      rw [sec5B_def]; dsimp only [C₀]; ring
    have hC0 := le_abs_self (2 * C₀)
    have hC0_nn := abs_nonneg (2 * C₀)
    have hC1 := le_abs_self C₁
    have h2m := abs_nonneg (2 * m)
    have hm := abs_nonneg m
    fin_cases i
    · exact le_refl _
    · simp only [sec5Quadruple, sec5A_def, sec5BMat_def, mkUT_apply_zero_one]
      nlinarith
    · simp only [sec5Quadruple, sec5A_def, sec5C_eq_mkUT, mkUT_apply_zero_one]
      nlinarith
    · simp only [sec5Quadruple, sec5A_def, sec5D_eq_mkUT, mkUT_apply_zero_one]
      nlinarith
  rw [hasInfinitelyManyUTJordanDNQuadruples_def]
  refine Set.infinite_of_injective_forall_mem (f := S) ?_ ?_
  · intro j₁ j₂ hS
    have hle : ∀ a b, S a = S b → wSeq a ≤ wSeq b := by
      intro a b hab
      have hmem : sec5Quadruple k m n m (wSeq a) 0 ∈ S b := by
        rw [← hab]; exact Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
      have h01 : (sec5Quadruple k m n m (wSeq b) i) 0 1 = sec5B k m n m (wSeq a) := by
        rw [hi, sec5Quadruple_zero, sec5A_def, mkUT_apply_zero_one]
      have hmi := hmin b i
      rw [h01, sec5Quadruple_zero, sec5A_def, mkUT_apply_zero_one, sec5B_def, sec5B_def] at hmi
      linarith
    have heq : wSeq j₁ = wSeq j₂ := le_antisymm (hle j₁ j₂ hS) (hle j₂ j₁ hS.symm)
    dsimp only [wSeq] at heq
    exact Int.natCast_inj.mp (by linarith)
  · intro j
    refine ⟨sec5Quadruple k m n m (wSeq j), ?_, rfl⟩
    have hw : W₀ ≤ wSeq j := by dsimp only [wSeq]; omega
    have h2m := le_abs_self (2 * m)
    have hm := le_abs_self m
    have hC0 := abs_nonneg (2 * C₀)
    have hC1 := abs_nonneg C₁
    exact isUTJordanDNMTuple_sec5Quadruple (Or.inr rfl)
      (fun h ↦ by linarith [h.2.2]) (fun h ↦ by linarith [h.2.2])

end Papers.arxiv_2608_29968
