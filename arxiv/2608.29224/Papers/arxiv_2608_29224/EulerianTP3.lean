module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianxi Mao, "Eulerian triangle is totally
   positive of order 3", arXiv:2608.29224, https://arxiv.org/abs/2608.29224. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_29224/README.md.
-/

public import Papers.arxiv_2608_29224.OrderTwo
public import Papers.arxiv_2608_29224.LocalCoefficients

import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Total Positivity of Order 3 of the Eulerian Triangle

This module completes the proof of Theorem 1.1 of Jianxi Mao, *Eulerian triangle is totally
positive of order 3* (`arXiv:2608.29224`), all inside `namespace Papers.arxiv_2608_29224` and
proved under standard Lean axioms.

## Main declarations

* **Row generating polynomial identities in the root-deletion basis** (eqs. (3.3)–(3.4)):
  `eulerianPoly_succ_eq_rootDeletion` and `eulerianPoly_succ_succ_eq_rootDeletion`.
* **Three-row minor decomposition** (eq. (3.5)):
  `eulerianPoly_coeffMinor_eq_three_split` and `eulerianPoly_coeffMinor_split`.
* **Strict positivity of contiguous `3 × 3` minors and Theorem 1.1**:
  `eulerianTriangle_contiguous_three_pos` and `theorem_1_1_eulerianTriangle_tp3`.
* **Concrete `3 × 3` sanity check**:
  `eulerianTriangle_minor_two_zero_det` and `eulerianTriangle_minor_two_zero_pos`.
-/

public section

namespace Papers.arxiv_2608_29224

open scoped BigOperators Matrix Polynomial

/-! ### 1. Row polynomial identities in the root-deletion basis -/

section RootDeletionIdentities

/-- Expression for `eulerianPoly (n + 1)` in the root-deletion basis of `eulerianPoly n`:
`A_{n+1}(x) = (1 + x) f(x) + x G_1(x)` when `A_n(x) = f(x) = ∏ (1 + r_i x)`. -/
theorem eulerianPoly_succ_eq_rootDeletion {n : ℕ} {r : Fin n → ℝ}
    (hfac : eulerianPoly n = Polynomial.rootDeletionPoly r ∅) :
    eulerianPoly (n + 1) =
      (1 + Polynomial.X) * Polynomial.rootDeletionPoly r ∅ +
        Polynomial.X * Polynomial.rootDeletionSum r 1 := by
  rw [eulerianPoly_recurrence n, hfac, lemma_2_6_j0 r]
  simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]
  ring

/-- Expression for `eulerianPoly (n + 2)` in the root-deletion basis of `eulerianPoly n`:
`A_{n+2}(x) = (1 + 4x + x^2) f(x) + 3x(1 + x) G_1(x) + 2x^2 G_2(x)` when
`A_n(x) = f(x) = ∏ (1 + r_i x)`. -/
theorem eulerianPoly_succ_succ_eq_rootDeletion {n : ℕ} {r : Fin n → ℝ}
    (hfac : eulerianPoly n = Polynomial.rootDeletionPoly r ∅) :
    eulerianPoly (n + 2) =
      (1 + Polynomial.C 4 * Polynomial.X + Polynomial.X ^ 2) *
          Polynomial.rootDeletionPoly r ∅ +
        Polynomial.C 3 * Polynomial.X * (1 + Polynomial.X) *
          Polynomial.rootDeletionSum r 1 +
        Polynomial.C 2 * Polynomial.X ^ 2 * Polynomial.rootDeletionSum r 2 := by
  have hsucc := eulerianPoly_succ_eq_rootDeletion hfac
  cases n with
  | zero =>
    have hf : Polynomial.rootDeletionPoly r ∅ = 1 := by
      rw [← hfac, eulerianPoly_zero]
    have hG1 : Polynomial.rootDeletionSum r 1 = 0 :=
      Polynomial.rootDeletionSum_of_gt r (by omega)
    have hG2 : Polynomial.rootDeletionSum r 2 = 0 :=
      Polynomial.rootDeletionSum_of_gt r (by omega)
    rw [eulerianPoly_recurrence 1, hsucc, hf, hG1, hG2]
    have h4 : (Polynomial.C (4 : ℝ) : ℝ[X]) = 4 := map_ofNat Polynomial.C 4
    have h2 : (Polynomial.C ((1 + 1 : ℕ) : ℝ) : ℝ[X]) = 2 := by
      have : ((1 + 1 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
      rw [this, map_ofNat]
    simp only [mul_one, mul_zero, add_zero, Polynomial.derivative_add, Polynomial.derivative_one,
      Polynomial.derivative_X, zero_add, h4, h2]
    ring
  | succ m =>
    have hrec := eulerianPoly_recurrence (m + 2)
    have hderiv :
        (eulerianPoly (m + 2)).derivative =
          Polynomial.rootDeletionPoly r ∅ +
            (1 + Polynomial.X) * (Polynomial.rootDeletionPoly r ∅).derivative +
            Polynomial.rootDeletionSum r 1 +
            Polynomial.X * (Polynomial.rootDeletionSum r 1).derivative := by
      rw [hsucc]
      simp only [Polynomial.derivative_add, Polynomial.derivative_mul,
        Polynomial.derivative_one, Polynomial.derivative_X, zero_add, one_mul]
      ring
    have hj0 :
        (1 - Polynomial.X) * (Polynomial.rootDeletionPoly r ∅).derivative =
          Polynomial.rootDeletionSum r 1 -
            Polynomial.C ((m + 1 : ℕ) : ℝ) * Polynomial.rootDeletionPoly r ∅ := by
      have h := lemma_2_6_j0 r
      exact eq_sub_of_add_eq' h.symm
    have hj1 :
        (1 - Polynomial.X) * (Polynomial.rootDeletionSum r 1).derivative =
          Polynomial.C (2 : ℝ) * Polynomial.rootDeletionSum r 2 -
            Polynomial.C (m : ℝ) * Polynomial.rootDeletionSum r 1 := by
      have h := lemma_2_6_j1 r
      simp only [Nat.add_sub_cancel] at h
      exact eq_sub_of_add_eq' h.symm
    rw [hrec, hderiv, hsucc]
    have hsplit :
        Polynomial.X * (1 - Polynomial.X) *
            (Polynomial.rootDeletionPoly r ∅ +
              (1 + Polynomial.X) * (Polynomial.rootDeletionPoly r ∅).derivative +
              Polynomial.rootDeletionSum r 1 +
              Polynomial.X * (Polynomial.rootDeletionSum r 1).derivative) =
          Polynomial.X * (1 - Polynomial.X) * Polynomial.rootDeletionPoly r ∅ +
            Polynomial.X * (1 + Polynomial.X) *
              ((1 - Polynomial.X) * (Polynomial.rootDeletionPoly r ∅).derivative) +
            Polynomial.X * (1 - Polynomial.X) * Polynomial.rootDeletionSum r 1 +
            Polynomial.X ^ 2 *
              ((1 - Polynomial.X) * (Polynomial.rootDeletionSum r 1).derivative) := by
      ring
    rw [hsplit, hj0, hj1]
    have hC2 : (Polynomial.C (2 : ℝ) : ℝ[X]) = 2 := map_ofNat Polynomial.C 2
    have hC3 : (Polynomial.C (3 : ℝ) : ℝ[X]) = 3 := map_ofNat Polynomial.C 3
    have hC4 : (Polynomial.C (4 : ℝ) : ℝ[X]) = 4 := map_ofNat Polynomial.C 4
    have hCm1 :
        (Polynomial.C ((m + 1 : ℕ) : ℝ) : ℝ[X]) = Polynomial.C (m : ℝ) + 1 := by
      simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]
    have hCm3 :
        (Polynomial.C ((m + 2 + 1 : ℕ) : ℝ) : ℝ[X]) = Polynomial.C (m : ℝ) + 3 := by
      push_cast
      rw [map_add, map_add, map_ofNat, map_one]
      ring
    rw [hC2, hC3, hC4, hCm1, hCm3]
    ring

end RootDeletionIdentities

/-! ### 2. Three-row minor decomposition -/

section MinorSplit

/-- Three-row minor decomposition via elementary row operations and linearity in the third row:
`D_K(A_n, A_{n+1}, A_{n+2}) = D_K(f, V_1, V_2) + D_K(f, V_1, V_3)`, where
`V_1 = x (f + G_1)`, `V_2 = x f`, and `V_3 = x^2 (f + 3 G_1 + 2 G_2)`. -/
theorem eulerianPoly_coeffMinor_eq_three_split {n : ℕ} {r : Fin n → ℝ}
    (hfac : eulerianPoly n = Polynomial.rootDeletionPoly r ∅) (K : Fin 3 → ℕ) :
    coeffMinor ![eulerianPoly n, eulerianPoly (n + 1), eulerianPoly (n + 2)] K =
      coeffMinor ![Polynomial.rootDeletionPoly r ∅,
        Polynomial.X *
          (Polynomial.rootDeletionPoly r ∅ + Polynomial.rootDeletionSum r 1),
        Polynomial.X * Polynomial.rootDeletionPoly r ∅] K +
      coeffMinor ![Polynomial.rootDeletionPoly r ∅,
        Polynomial.X *
          (Polynomial.rootDeletionPoly r ∅ + Polynomial.rootDeletionSum r 1),
        Polynomial.X ^ 2 *
          (Polynomial.rootDeletionPoly r ∅ +
            Polynomial.C 3 * Polynomial.rootDeletionSum r 1 +
            Polynomial.C 2 * Polynomial.rootDeletionSum r 2)] K := by
  set f := Polynomial.rootDeletionPoly r ∅
  set G₁ := Polynomial.rootDeletionSum r 1
  set G₂ := Polynomial.rootDeletionSum r 2
  set V₁ := Polynomial.X * (f + G₁)
  set V₂ := Polynomial.X * f
  set V₃ := Polynomial.X ^ 2 * (f + Polynomial.C 3 * G₁ + Polynomial.C 2 * G₂)
  have h1 : eulerianPoly (n + 1) = V₁ + Polynomial.C (1 : ℝ) * f := by
    rw [eulerianPoly_succ_eq_rootDeletion hfac]
    simp only [V₁, f, G₁, map_one, one_mul]
    ring
  have h2 :
      eulerianPoly (n + 2) =
        ((V₂ + V₃) + Polynomial.C (3 : ℝ) * V₁) + Polynomial.C (1 : ℝ) * f := by
    rw [eulerianPoly_succ_succ_eq_rootDeletion hfac]
    have hC2 : (Polynomial.C (2 : ℝ) : ℝ[X]) = 2 := map_ofNat Polynomial.C 2
    have hC3 : (Polynomial.C (3 : ℝ) : ℝ[X]) = 3 := map_ofNat Polynomial.C 3
    have hC4 : (Polynomial.C (4 : ℝ) : ℝ[X]) = 4 := map_ofNat Polynomial.C 4
    simp only [V₁, V₂, V₃, f, G₁, G₂, map_one, one_mul, hC2, hC3, hC4]
    ring
  rw [hfac, h1, h2]
  rw [coeffMinor_three_add_smul_fst_to_snd 1 f V₁ _ K]
  rw [coeffMinor_three_add_smul_fst_to_thd 1 f V₁ _ K]
  rw [coeffMinor_three_add_smul_snd_to_thd 3 f V₁ (V₂ + V₃) K]
  rw [coeffMinor_three_add_thd f V₁ V₂ V₃ K]

/-- Simplified two-summand decomposition of `D_K(A_n, A_{n+1}, A_{n+2})` matching the
first-summand and second-summand positivity theorems. -/
theorem eulerianPoly_coeffMinor_split {n : ℕ} {r : Fin n → ℝ}
    (hfac : eulerianPoly n = Polynomial.rootDeletionPoly r ∅) (K : Fin 3 → ℕ) :
    coeffMinor ![eulerianPoly n, eulerianPoly (n + 1), eulerianPoly (n + 2)] K =
      coeffMinor ![Polynomial.rootDeletionPoly r ∅,
        Polynomial.X * Polynomial.rootDeletionSum r 1,
        Polynomial.X * Polynomial.rootDeletionPoly r ∅] K +
      coeffMinor ![Polynomial.rootDeletionPoly r ∅,
        Polynomial.X *
          (Polynomial.C 1 * Polynomial.rootDeletionPoly r ∅ +
            Polynomial.C 1 * Polynomial.rootDeletionSum r 1),
        Polynomial.X ^ 2 *
          (Polynomial.C 1 * Polynomial.rootDeletionPoly r ∅ +
            Polynomial.C 3 * Polynomial.rootDeletionSum r 1 +
            Polynomial.C 2 * Polynomial.rootDeletionSum r 2)] K := by
  rw [eulerianPoly_coeffMinor_eq_three_split hfac K]
  congr 1
  · have hmul :
        Polynomial.X *
            (Polynomial.rootDeletionPoly r ∅ + Polynomial.rootDeletionSum r 1) =
          Polynomial.X * Polynomial.rootDeletionPoly r ∅ +
            Polynomial.X * Polynomial.rootDeletionSum r 1 := by
      ring
    rw [hmul, coeffMinor_three_add_snd, coeffMinor_three_snd_eq_thd_eq_zero, zero_add]
  · simp only [map_one, one_mul]

end MinorSplit

/-! ### 3. Strict positivity of contiguous `3 × 3` minors and Theorem 1.1 -/

section MainTheorem

private lemma strictMono_consec_three (k : ℕ) : StrictMono ![k, k + 1, k + 2] := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all

private lemma eulerianTriangle_submatrix_three_det_eq_coeffMinor (n k : ℕ) :
    (eulerianTriangle.submatrix
        (fun a : Fin 3 ↦ n + a.1) (fun b : Fin 3 ↦ k + b.1)).det =
      coeffMinor ![eulerianPoly n, eulerianPoly (n + 1), eulerianPoly (n + 2)]
        ![k, k + 1, k + 2] := by
  rw [coeffMinor_eq_det]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coeff_eulerianPoly]

/-- Strict positivity of every admissible contiguous `3 × 3` minor of the Eulerian triangle. -/
theorem eulerianTriangle_contiguous_three_pos {n k : ℕ} (hk : k ≤ n) :
    0 < (eulerianTriangle.submatrix
      (fun a : Fin 3 ↦ n + a.1) (fun b : Fin 3 ↦ k + b.1)).det := by
  rw [eulerianTriangle_submatrix_three_det_eq_coeffMinor]
  obtain ⟨r, hr, hprod⟩ := lemma_3_1_eulerianPoly_factorization n
  have hfac : eulerianPoly n = Polynomial.rootDeletionPoly r ∅ := by
    rw [Polynomial.rootDeletionPoly_empty]
    exact hprod
  rw [eulerianPoly_coeffMinor_split hfac]
  have hfirst :
      0 ≤ coeffMinor ![Polynomial.rootDeletionPoly r ∅,
        Polynomial.X * Polynomial.rootDeletionSum r 1,
        Polynomial.X * Polynomial.rootDeletionPoly r ∅] ![k, k + 1, k + 2] :=
    coeffMinor_first_summand_nonneg hr (strictMono_consec_three k)
  have hsecond :
      0 < coeffMinor ![Polynomial.rootDeletionPoly r ∅,
        Polynomial.X *
          (Polynomial.C 1 * Polynomial.rootDeletionPoly r ∅ +
            Polynomial.C 1 * Polynomial.rootDeletionSum r 1),
        Polynomial.X ^ 2 *
          (Polynomial.C 1 * Polynomial.rootDeletionPoly r ∅ +
            Polynomial.C 3 * Polynomial.rootDeletionSum r 1 +
            Polynomial.C 2 * Polynomial.rootDeletionSum r 2)] ![k, k + 1, k + 2] :=
    coeffMinor_second_summand_pos hr
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hk
  exact add_pos_of_nonneg_of_pos hfirst hsecond

/-- The Eulerian triangle is totally nonnegative of order `3`, and every admissible minor of order
at most `3` is strictly positive. -/
theorem theorem_1_1_eulerianTriangle_tp3 :
    eulerianTriangle.IsTotallyNonnegOfOrder 3 ∧
      ∀ ⦃s : ℕ⦄, s ≤ 3 → ∀ ⦃rows cols : Fin s → ℕ⦄,
        StrictMono rows → StrictMono cols → Matrix.IsAdmissibleMinor rows cols →
        0 < (eulerianTriangle.submatrix rows cols).det := by
  have h := theorem_2_5_structural_fekete_nat (r := 3) isLowerTriangular_eulerianTriangle ?_
  · exact ⟨h.2, h.1⟩
  · intro s hs1 hs3 n₀ k₀ hk
    have hs_cases : s = 1 ∨ s = 2 ∨ s = 3 := by omega
    rcases hs_cases with rfl | rfl | rfl
    · rw [Matrix.det_fin_one]
      simp only [Matrix.submatrix_apply, eulerianTriangle_apply, Fin.val_zero, add_zero]
      exact eulerianEntry_pos hk
    · exact eulerianTriangle_contiguous_two_pos hk
    · exact eulerianTriangle_contiguous_three_pos hk

end MainTheorem

/-! ### 4. Concrete `3 × 3` sanity check -/

section SanityCheck

/-- Exact value of the `3 × 3` contiguous Eulerian minor on rows `{2, 3, 4}` and columns
`{0, 1, 2}`: `det [[1, 4, 1], [1, 11, 11], [1, 26, 66]] = 235`. -/
theorem eulerianTriangle_minor_two_zero_det :
    (eulerianTriangle.submatrix ![2, 3, 4] ![0, 1, 2]).det = 235 := by
  have h21 : eulerianEntry 2 1 = 4 := by
    rw [eulerianEntry_recurrence 1 0, eulerianEntry_self, eulerianEntry_zero_right]
    norm_num
  have h31 : eulerianEntry 3 1 = 11 := by
    rw [eulerianEntry_recurrence 2 0, h21, eulerianEntry_zero_right]
    norm_num
  have h32 : eulerianEntry 3 2 = 11 := by
    rw [eulerianEntry_recurrence 2 1, eulerianEntry_self, h21]
    norm_num
  have h41 : eulerianEntry 4 1 = 26 := by
    rw [eulerianEntry_recurrence 3 0, h31, eulerianEntry_zero_right]
    norm_num
  have h42 : eulerianEntry 4 2 = 66 := by
    rw [eulerianEntry_recurrence 3 1, h32, h31]
    norm_num
  rw [Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, eulerianTriangle_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    eulerianEntry_zero_right, eulerianEntry_self, h21, h31, h32, h41, h42]
  norm_num

/-- Strict positivity of the concrete `3 × 3` Eulerian minor on rows `{2, 3, 4}` and columns
`{0, 1, 2}`. -/
theorem eulerianTriangle_minor_two_zero_pos :
    0 < (eulerianTriangle.submatrix ![2, 3, 4] ![0, 1, 2]).det := by
  rw [eulerianTriangle_minor_two_zero_det]
  norm_num

end SanityCheck

end Papers.arxiv_2608_29224
