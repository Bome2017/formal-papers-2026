module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael J. W. Hall, "Matrices with integer
   eigenvalues for all permutations of coefficients (thanks to Pythagoras!)", arXiv:2601.01083
   (v2), https://arxiv.org/abs/2601.01083. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_01083.BasicEquations
public import Papers.arxiv_2601_01083.PythagoreanSolutions
public import Papers.arxiv_2601_01083.PropertiesAndFamilies
public import Papers.arxiv_2601_01083.EigenvalueFormulas

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Family Eigenvalue Specializations and Formalization Notes

This module specializes the explicit eigenvalue formulas of `EigenvalueFormulas` to the remaining
Pythagorean solution families from `PropertiesAndFamilies` and formalizes counterexamples and
adjusted formulations for two minor source discrepancies in Michael J. W. Hall, *Matrices with
integer eigenvalues for all permutations of coefficients (thanks to Pythagoras!)*
(`arXiv:2601.01083v2`, Parabola 61(3), 2025). All results are proved under standard Lean axioms.

## Main declarations

- `charpoly_altCanQuad_permRep`, `hasEigenvalue_altCanQuad_permRep`,
  `hasEigenvalue_altCanQuad_all_perms`, `charpoly_smul_altCanQuad_permRep`,
  `hasEigenvalue_smul_altCanQuad_permRep`, `hasEigenvalue_smul_altCanQuad_all_perms`: exact
  characteristic polynomials and complex eigenvalues for Eq. (17) and its integer scalar
  multiples.
- `charpoly_oddHypNoncanQuad_permRep`, `hasEigenvalue_oddHypNoncanQuad_permRep`,
  `hasEigenvalue_oddHypNoncanQuad_all_perms`: exact eigenvalues for the odd-hypotenuse
  noncanonical family Eq. (19).
- `charpoly_ratScaledQuad_permRep`, `hasEigenvalue_ratScaledQuad_permRep`,
  `hasEigenvalue_ratScaledQuad_all_perms`, `ratScaledQuad_cast_rat_eigenvalues`: exact
  eigenvalues for Eq. (22) matching `2 * p * q` times Eq. (26).
- `erratum1_counterexample_3_4_5_1_1` and `erratum1_noninteger_pq_3_4_5_1_2`: counterexamples
  showing that Eq. (22) scales Eqs. (13) and (26) by `2 * p * q` rather than `p * q`.
- `legSwappedCanQuad`, `smul_legSwappedCanQuad_eq_canQuad`,
  `legSwappedCanQuad_all_perms_hasIntegerEigenvalues`, `erratum2_counterexample_16_12_20`, and
  `canQuad_classification`: counterexample `(16, 12, 20)` and sharp two-branch classification of
  `canQuad r s t` up to common integer scaling and entry permutations (handling leg-swapped
  Euclid triples when `4 ∣ h`).

## Source correspondence

- Eigenvalues of Eqs. (17), (19), and (22):
  `hasEigenvalue_altCanQuad_all_perms`, `hasEigenvalue_smul_altCanQuad_all_perms`,
  `hasEigenvalue_oddHypNoncanQuad_all_perms`, `hasEigenvalue_ratScaledQuad_all_perms`,
  `ratScaledQuad_cast_rat_eigenvalues`.
- Rational scaling factor note (Eq. (22) vs. Eqs. (13) and (26)):
  `erratum1_counterexample_3_4_5_1_1`, `erratum1_noninteger_pq_3_4_5_1_2`,
  `ratScaledQuad_eigenvalues_eq_two_mul`.
- Leg-swapped canonical branch note (Eqs. (14), (16), and (17)):
  `legSwappedCanQuad`, `erratum2_counterexample_16_12_20`, `canQuad_classification`.
-/

public section

namespace Papers.arxiv_2601_01083

private theorem fin4_fun_eq' {q₁ q₂ : Fin 4 → ℤ}
    (h0 : q₁ 0 = q₂ 0) (h1 : q₁ 1 = q₂ 1) (h2 : q₁ 2 = q₂ 2) (h3 : q₁ 3 = q₂ 3) :
    q₁ = q₂ := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private theorem hasEigenvalue_complex_mat2_of_charpoly_eq' {a b c d μ₁ μ₂ : ℤ}
    (h : (mat2 a b c d).charpoly =
      (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂)) (μ : ℂ) :
    Module.End.HasEigenvalue (Matrix.toLin' ((mat2 a b c d).map (Int.castRingHom ℂ))) μ ↔
      μ = (μ₁ : ℂ) ∨ μ = (μ₂ : ℂ) := by
  obtain ⟨htr, hdet⟩ := (charpoly_mat2_eq_mul_iff a b c d μ₁ μ₂).mp h
  exact hasEigenvalue_complex_mat2_of_trace_det htr hdet μ

private theorem exists_mul_eq_or_iff (h μ₁ μ₂ : ℤ) (μ : ℂ) :
    (∃ μ₀ : ℂ, (μ₀ = (μ₁ : ℂ) ∨ μ₀ = (μ₂ : ℂ)) ∧ μ = (h : ℂ) * μ₀) ↔
      μ = ((h * μ₁ : ℤ) : ℂ) ∨ μ = ((h * μ₂ : ℤ) : ℂ) := by
  constructor
  · rintro ⟨μ₀, rfl | rfl, rfl⟩
    · left; push_cast; ring
    · right; push_cast; ring
  · rintro (rfl | rfl)
    · exact ⟨μ₁, Or.inl rfl, by push_cast; ring⟩
    · exact ⟨μ₂, Or.inr rfl, by push_cast; ring⟩

/-! ### Eigenvalues for the alternative canonical family (Eq. (17)) -/

private theorem altCanQuad_canQuad_params (m n h : ℤ) :
    PythagoreanTriple ((4 * m ^ 2 - n ^ 2) * h) (4 * m * n * h) ((4 * m ^ 2 + n ^ 2) * h) ∧
    ((4 * m ^ 2 - n ^ 2) * h) % 2 = ((4 * m ^ 2 + n ^ 2) * h) % 2 ∧
    4 ∣ 4 * m * n * h := by
  refine ⟨by rw [PythagoreanTriple]; ring, ?_, ⟨m * n * h, by ring⟩⟩
  have hdiff : (4 * m ^ 2 + n ^ 2) * h - (4 * m ^ 2 - n ^ 2) * h = 2 * (n ^ 2 * h) := by ring
  omega

/-- Exact characteristic polynomial factorizations of the six representatives for
`h • altCanQuad m n`. -/
theorem charpoly_smul_altCanQuad_permRep (m n h : ℤ) :
    ((permMat (h • altCanQuad m n) (permRep 0)).charpoly =
      (Polynomial.X - Polynomial.C (h * (2 * m * (2 * m + n)))) *
        (Polynomial.X - Polynomial.C (h * (n * (n - 2 * m))))) ∧
    ((permMat (h • altCanQuad m n) (permRep 1)).charpoly =
      (Polynomial.X - Polynomial.C (h * (2 * m * (2 * m - n)))) *
        (Polynomial.X - Polynomial.C (h * (n * (n + 2 * m))))) ∧
    ((permMat (h • altCanQuad m n) (permRep 2)).charpoly =
      (Polynomial.X - Polynomial.C (h * (4 * m ^ 2 + n ^ 2))) *
        (Polynomial.X - Polynomial.C (h * (4 * m ^ 2 - n ^ 2)))) ∧
    ((permMat (h • altCanQuad m n) (permRep 3)).charpoly =
      (Polynomial.X - Polynomial.C (h * (4 * m ^ 2 + n ^ 2))) *
        (Polynomial.X - Polynomial.C (h * -(4 * m ^ 2 - n ^ 2)))) ∧
    ((permMat (h • altCanQuad m n) (permRep 4)).charpoly =
      (Polynomial.X - Polynomial.C (h * (4 * m ^ 2 + n ^ 2))) *
        (Polynomial.X - Polynomial.C (h * (2 * m * n)))) ∧
    ((permMat (h • altCanQuad m n) (permRep 5)).charpoly =
      (Polynomial.X - Polynomial.C (h * (4 * m ^ 2 + n ^ 2))) *
        (Polynomial.X - Polynomial.C (h * -(2 * m * n)))) := by
  obtain ⟨hpy, hpar, hdvd⟩ := altCanQuad_canQuad_params m n h
  have hcp := charpoly_canQuad_permRep hpy hpar hdvd
  rw [← smul_altCanQuad_eq_canQuad] at hcp
  have e0a : ((4 * m ^ 2 + n ^ 2) * h + (4 * m ^ 2 - n ^ 2) * h + 4 * m * n * h) / 2 =
      h * (2 * m * (2 * m + n)) := by
    rw [show (4 * m ^ 2 + n ^ 2) * h + (4 * m ^ 2 - n ^ 2) * h + 4 * m * n * h =
      2 * (h * (2 * m * (2 * m + n))) by ring]
    exact Int.mul_ediv_cancel_left _ (by norm_num)
  have e0b : ((4 * m ^ 2 + n ^ 2) * h - ((4 * m ^ 2 - n ^ 2) * h + 4 * m * n * h)) / 2 =
      h * (n * (n - 2 * m)) := by
    rw [show (4 * m ^ 2 + n ^ 2) * h - ((4 * m ^ 2 - n ^ 2) * h + 4 * m * n * h) =
      2 * (h * (n * (n - 2 * m))) by ring]
    exact Int.mul_ediv_cancel_left _ (by norm_num)
  have e1a : ((4 * m ^ 2 + n ^ 2) * h + ((4 * m ^ 2 - n ^ 2) * h - 4 * m * n * h)) / 2 =
      h * (2 * m * (2 * m - n)) := by
    rw [show (4 * m ^ 2 + n ^ 2) * h + ((4 * m ^ 2 - n ^ 2) * h - 4 * m * n * h) =
      2 * (h * (2 * m * (2 * m - n))) by ring]
    exact Int.mul_ediv_cancel_left _ (by norm_num)
  have e1b : ((4 * m ^ 2 + n ^ 2) * h - ((4 * m ^ 2 - n ^ 2) * h - 4 * m * n * h)) / 2 =
      h * (n * (n + 2 * m)) := by
    rw [show (4 * m ^ 2 + n ^ 2) * h - ((4 * m ^ 2 - n ^ 2) * h - 4 * m * n * h) =
      2 * (h * (n * (n + 2 * m))) by ring]
    exact Int.mul_ediv_cancel_left _ (by norm_num)
  have e4b : 4 * m * n * h / 2 = h * (2 * m * n) := by
    rw [show 4 * m * n * h = 2 * (h * (2 * m * n)) by ring]
    exact Int.mul_ediv_cancel_left _ (by norm_num)
  rw [e0a, e0b, e1a, e1b, e4b] at hcp
  rcases hcp with ⟨c0, c1, c2, c3, c4, c5⟩
  refine ⟨c0, c1, ?_, ?_, ?_, ?_⟩
  · simpa only [mul_comm] using c2
  · rw [show -((4 * m ^ 2 - n ^ 2) * h) = h * -(4 * m ^ 2 - n ^ 2) by ring,
      show (4 * m ^ 2 + n ^ 2) * h = h * (4 * m ^ 2 + n ^ 2) by ring] at c3
    exact c3
  · rw [show (4 * m ^ 2 + n ^ 2) * h = h * (4 * m ^ 2 + n ^ 2) by ring] at c4
    exact c4
  · rw [show -(h * (2 * m * n)) = h * -(2 * m * n) by ring,
      show (4 * m ^ 2 + n ^ 2) * h = h * (4 * m ^ 2 + n ^ 2) by ring] at c5
    exact c5

/-- Exact characteristic polynomial factorizations of the six representatives for
`altCanQuad m n`. -/
theorem charpoly_altCanQuad_permRep (m n : ℤ) :
    ((permMat (altCanQuad m n) (permRep 0)).charpoly =
      (Polynomial.X - Polynomial.C (2 * m * (2 * m + n))) *
        (Polynomial.X - Polynomial.C (n * (n - 2 * m)))) ∧
    ((permMat (altCanQuad m n) (permRep 1)).charpoly =
      (Polynomial.X - Polynomial.C (2 * m * (2 * m - n))) *
        (Polynomial.X - Polynomial.C (n * (n + 2 * m)))) ∧
    ((permMat (altCanQuad m n) (permRep 2)).charpoly =
      (Polynomial.X - Polynomial.C (4 * m ^ 2 + n ^ 2)) *
        (Polynomial.X - Polynomial.C (4 * m ^ 2 - n ^ 2))) ∧
    ((permMat (altCanQuad m n) (permRep 3)).charpoly =
      (Polynomial.X - Polynomial.C (4 * m ^ 2 + n ^ 2)) *
        (Polynomial.X - Polynomial.C (-(4 * m ^ 2 - n ^ 2)))) ∧
    ((permMat (altCanQuad m n) (permRep 4)).charpoly =
      (Polynomial.X - Polynomial.C (4 * m ^ 2 + n ^ 2)) *
        (Polynomial.X - Polynomial.C (2 * m * n))) ∧
    ((permMat (altCanQuad m n) (permRep 5)).charpoly =
      (Polynomial.X - Polynomial.C (4 * m ^ 2 + n ^ 2)) *
        (Polynomial.X - Polynomial.C (-(2 * m * n)))) := by
  simpa only [one_smul, one_mul] using charpoly_smul_altCanQuad_permRep m n 1

/-- Exact complex eigenvalues of the six representatives for `altCanQuad m n`. -/
theorem hasEigenvalue_altCanQuad_permRep (m n : ℤ) :
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (altCanQuad m n) (permRep 0)).map (Int.castRingHom ℂ))) μ ↔
      μ = ((2 * m * (2 * m + n) : ℤ) : ℂ) ∨ μ = ((n * (n - 2 * m) : ℤ) : ℂ)) ∧
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (altCanQuad m n) (permRep 1)).map (Int.castRingHom ℂ))) μ ↔
      μ = ((2 * m * (2 * m - n) : ℤ) : ℂ) ∨ μ = ((n * (n + 2 * m) : ℤ) : ℂ)) ∧
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (altCanQuad m n) (permRep 2)).map (Int.castRingHom ℂ))) μ ↔
      μ = ((4 * m ^ 2 + n ^ 2 : ℤ) : ℂ) ∨ μ = ((4 * m ^ 2 - n ^ 2 : ℤ) : ℂ)) ∧
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (altCanQuad m n) (permRep 3)).map (Int.castRingHom ℂ))) μ ↔
      μ = ((4 * m ^ 2 + n ^ 2 : ℤ) : ℂ) ∨ μ = ((-(4 * m ^ 2 - n ^ 2) : ℤ) : ℂ)) ∧
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (altCanQuad m n) (permRep 4)).map (Int.castRingHom ℂ))) μ ↔
      μ = ((4 * m ^ 2 + n ^ 2 : ℤ) : ℂ) ∨ μ = ((2 * m * n : ℤ) : ℂ)) ∧
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (altCanQuad m n) (permRep 5)).map (Int.castRingHom ℂ))) μ ↔
      μ = ((4 * m ^ 2 + n ^ 2 : ℤ) : ℂ) ∨ μ = ((-(2 * m * n) : ℤ) : ℂ)) := by
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := charpoly_altCanQuad_permRep m n
  rw [permMat_permRep_0] at c0; rw [permMat_permRep_1] at c1; rw [permMat_permRep_2] at c2
  rw [permMat_permRep_3] at c3; rw [permMat_permRep_4] at c4; rw [permMat_permRep_5] at c5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro μ; rw [permMat_permRep_0]; exact hasEigenvalue_complex_mat2_of_charpoly_eq' c0 μ
  · intro μ; rw [permMat_permRep_1]; exact hasEigenvalue_complex_mat2_of_charpoly_eq' c1 μ
  · intro μ; rw [permMat_permRep_2]; exact hasEigenvalue_complex_mat2_of_charpoly_eq' c2 μ
  · intro μ; rw [permMat_permRep_3]; exact hasEigenvalue_complex_mat2_of_charpoly_eq' c3 μ
  · intro μ; rw [permMat_permRep_4]; exact hasEigenvalue_complex_mat2_of_charpoly_eq' c4 μ
  · intro μ; rw [permMat_permRep_5]; exact hasEigenvalue_complex_mat2_of_charpoly_eq' c5 μ

/-- Exact complex eigenvalue classification across all `24` permutations of `altCanQuad m n`. -/
theorem hasEigenvalue_altCanQuad_all_perms (m n : ℤ) (σ : Equiv.Perm (Fin 4)) :
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (altCanQuad m n) σ).map (Int.castRingHom ℂ))) μ ↔
      μ = ((2 * m * (2 * m + n) : ℤ) : ℂ) ∨ μ = ((n * (n - 2 * m) : ℤ) : ℂ)) ∨
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (altCanQuad m n) σ).map (Int.castRingHom ℂ))) μ ↔
      μ = ((2 * m * (2 * m - n) : ℤ) : ℂ) ∨ μ = ((n * (n + 2 * m) : ℤ) : ℂ)) ∨
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (altCanQuad m n) σ).map (Int.castRingHom ℂ))) μ ↔
      μ = ((4 * m ^ 2 + n ^ 2 : ℤ) : ℂ) ∨ μ = ((4 * m ^ 2 - n ^ 2 : ℤ) : ℂ)) ∨
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (altCanQuad m n) σ).map (Int.castRingHom ℂ))) μ ↔
      μ = ((4 * m ^ 2 + n ^ 2 : ℤ) : ℂ) ∨ μ = ((-(4 * m ^ 2 - n ^ 2) : ℤ) : ℂ)) ∨
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (altCanQuad m n) σ).map (Int.castRingHom ℂ))) μ ↔
      μ = ((4 * m ^ 2 + n ^ 2 : ℤ) : ℂ) ∨ μ = ((2 * m * n : ℤ) : ℂ)) ∨
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (altCanQuad m n) σ).map (Int.castRingHom ℂ))) μ ↔
      μ = ((4 * m ^ 2 + n ^ 2 : ℤ) : ℂ) ∨ μ = ((-(2 * m * n) : ℤ) : ℂ)) := by
  obtain ⟨i, hi⟩ := klein4_hasEigenvalue_partition σ
  have heq := hi (altCanQuad m n)
  have hrep := hasEigenvalue_altCanQuad_permRep m n
  fin_cases i
  · left; intro μ; rw [heq]; exact hrep.1 μ
  · right; left; intro μ; rw [heq]; exact hrep.2.1 μ
  · right; right; left; intro μ; rw [heq]; exact hrep.2.2.1 μ
  · right; right; right; left; intro μ; rw [heq]; exact hrep.2.2.2.1 μ
  · right; right; right; right; left; intro μ; rw [heq]; exact hrep.2.2.2.2.1 μ
  · right; right; right; right; right; intro μ; rw [heq]; exact hrep.2.2.2.2.2 μ

/-- Exact complex eigenvalues of the six representatives for `h • altCanQuad m n`. -/
theorem hasEigenvalue_smul_altCanQuad_permRep (m n h : ℤ) :
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin'
          ((permMat (h • altCanQuad m n) (permRep 0)).map (Int.castRingHom ℂ))) μ ↔
      μ = ((h * (2 * m * (2 * m + n)) : ℤ) : ℂ) ∨
        μ = ((h * (n * (n - 2 * m)) : ℤ) : ℂ)) ∧
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin'
          ((permMat (h • altCanQuad m n) (permRep 1)).map (Int.castRingHom ℂ))) μ ↔
      μ = ((h * (2 * m * (2 * m - n)) : ℤ) : ℂ) ∨
        μ = ((h * (n * (n + 2 * m)) : ℤ) : ℂ)) ∧
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin'
          ((permMat (h • altCanQuad m n) (permRep 2)).map (Int.castRingHom ℂ))) μ ↔
      μ = ((h * (4 * m ^ 2 + n ^ 2) : ℤ) : ℂ) ∨
        μ = ((h * (4 * m ^ 2 - n ^ 2) : ℤ) : ℂ)) ∧
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin'
          ((permMat (h • altCanQuad m n) (permRep 3)).map (Int.castRingHom ℂ))) μ ↔
      μ = ((h * (4 * m ^ 2 + n ^ 2) : ℤ) : ℂ) ∨
        μ = ((h * -(4 * m ^ 2 - n ^ 2) : ℤ) : ℂ)) ∧
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin'
          ((permMat (h • altCanQuad m n) (permRep 4)).map (Int.castRingHom ℂ))) μ ↔
      μ = ((h * (4 * m ^ 2 + n ^ 2) : ℤ) : ℂ) ∨ μ = ((h * (2 * m * n) : ℤ) : ℂ)) ∧
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin'
          ((permMat (h • altCanQuad m n) (permRep 5)).map (Int.castRingHom ℂ))) μ ↔
      μ = ((h * (4 * m ^ 2 + n ^ 2) : ℤ) : ℂ) ∨ μ = ((h * -(2 * m * n) : ℤ) : ℂ)) := by
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := charpoly_smul_altCanQuad_permRep m n h
  rw [permMat_permRep_0] at c0; rw [permMat_permRep_1] at c1; rw [permMat_permRep_2] at c2
  rw [permMat_permRep_3] at c3; rw [permMat_permRep_4] at c4; rw [permMat_permRep_5] at c5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro μ; rw [permMat_permRep_0]; exact hasEigenvalue_complex_mat2_of_charpoly_eq' c0 μ
  · intro μ; rw [permMat_permRep_1]; exact hasEigenvalue_complex_mat2_of_charpoly_eq' c1 μ
  · intro μ; rw [permMat_permRep_2]; exact hasEigenvalue_complex_mat2_of_charpoly_eq' c2 μ
  · intro μ; rw [permMat_permRep_3]; exact hasEigenvalue_complex_mat2_of_charpoly_eq' c3 μ
  · intro μ; rw [permMat_permRep_4]; exact hasEigenvalue_complex_mat2_of_charpoly_eq' c4 μ
  · intro μ; rw [permMat_permRep_5]; exact hasEigenvalue_complex_mat2_of_charpoly_eq' c5 μ

/-- Exact complex eigenvalue classification across all `24` permutations of
`h • altCanQuad m n`. -/
theorem hasEigenvalue_smul_altCanQuad_all_perms (m n h : ℤ) (σ : Equiv.Perm (Fin 4)) :
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (h • altCanQuad m n) σ).map (Int.castRingHom ℂ))) μ ↔
      μ = ((h * (2 * m * (2 * m + n)) : ℤ) : ℂ) ∨
        μ = ((h * (n * (n - 2 * m)) : ℤ) : ℂ)) ∨
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (h • altCanQuad m n) σ).map (Int.castRingHom ℂ))) μ ↔
      μ = ((h * (2 * m * (2 * m - n)) : ℤ) : ℂ) ∨
        μ = ((h * (n * (n + 2 * m)) : ℤ) : ℂ)) ∨
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (h • altCanQuad m n) σ).map (Int.castRingHom ℂ))) μ ↔
      μ = ((h * (4 * m ^ 2 + n ^ 2) : ℤ) : ℂ) ∨
        μ = ((h * (4 * m ^ 2 - n ^ 2) : ℤ) : ℂ)) ∨
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (h • altCanQuad m n) σ).map (Int.castRingHom ℂ))) μ ↔
      μ = ((h * (4 * m ^ 2 + n ^ 2) : ℤ) : ℂ) ∨
        μ = ((h * -(4 * m ^ 2 - n ^ 2) : ℤ) : ℂ)) ∨
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (h • altCanQuad m n) σ).map (Int.castRingHom ℂ))) μ ↔
      μ = ((h * (4 * m ^ 2 + n ^ 2) : ℤ) : ℂ) ∨ μ = ((h * (2 * m * n) : ℤ) : ℂ)) ∨
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (h • altCanQuad m n) σ).map (Int.castRingHom ℂ))) μ ↔
      μ = ((h * (4 * m ^ 2 + n ^ 2) : ℤ) : ℂ) ∨
        μ = ((h * -(2 * m * n) : ℤ) : ℂ)) := by
  have hsc : ∀ μ : ℂ,
      Module.End.HasEigenvalue
          (Matrix.toLin' ((permMat (h • altCanQuad m n) σ).map (Int.castRingHom ℂ))) μ ↔
        ∃ μ₀ : ℂ,
          Module.End.HasEigenvalue
            (Matrix.toLin' ((permMat (altCanQuad m n) σ).map (Int.castRingHom ℂ))) μ₀ ∧
          μ = (h : ℂ) * μ₀ :=
    fun μ ↦ hasEigenvalue_complex_permMat_smul h (altCanQuad m n) σ μ
  rcases hasEigenvalue_altCanQuad_all_perms m n σ with h0 | h1 | h2 | h3 | h4 | h5
  · left; intro μ; simp only [hsc μ, h0, exists_mul_eq_or_iff]
  · right; left; intro μ; simp only [hsc μ, h1, exists_mul_eq_or_iff]
  · right; right; left; intro μ; simp only [hsc μ, h2, exists_mul_eq_or_iff]
  · right; right; right; left; intro μ; simp only [hsc μ, h3, exists_mul_eq_or_iff]
  · right; right; right; right; left; intro μ; simp only [hsc μ, h4, exists_mul_eq_or_iff]
  · right; right; right; right; right; intro μ; simp only [hsc μ, h5, exists_mul_eq_or_iff]

/-! ### Eigenvalues for the odd-hypotenuse noncanonical family (Eq. (19)) -/

/-- Exact characteristic polynomial factorizations of the six representatives for
`oddHypNoncanQuad r s t`. -/
theorem charpoly_oddHypNoncanQuad_permRep {r s t : ℤ}
    (hpy : PythagoreanTriple r s t) (ht : t % 2 = 1) :
    ((permMat (oddHypNoncanQuad r s t) (permRep 0)).charpoly =
      (Polynomial.X - Polynomial.C ((t + r + s) / 2)) *
        (Polynomial.X - Polynomial.C ((t - (r + s)) / 2))) ∧
    ((permMat (oddHypNoncanQuad r s t) (permRep 1)).charpoly =
      (Polynomial.X - Polynomial.C ((t + (r - s)) / 2)) *
        (Polynomial.X - Polynomial.C ((t - (r - s)) / 2))) ∧
    ((permMat (oddHypNoncanQuad r s t) (permRep 2)).charpoly =
      (Polynomial.X - Polynomial.C t) * (Polynomial.X - Polynomial.C (r * s / 2))) ∧
    ((permMat (oddHypNoncanQuad r s t) (permRep 3)).charpoly =
      (Polynomial.X - Polynomial.C t) * (Polynomial.X - Polynomial.C (-(r * s / 2)))) ∧
    ((permMat (oddHypNoncanQuad r s t) (permRep 4)).charpoly =
      (Polynomial.X - Polynomial.C t) * (Polynomial.X - Polynomial.C 1)) ∧
    ((permMat (oddHypNoncanQuad r s t) (permRep 5)).charpoly =
      (Polynomial.X - Polynomial.C t) * (Polynomial.X - Polynomial.C (-1))) := by
  obtain ⟨_, hdiv, hkl⟩ := oddHypNoncanQuad_params hpy ht
  rw [oddHypNoncanQuad_def]
  exact ⟨charpoly_solQuad_permRep_0 hpy hkl hdiv, charpoly_solQuad_permRep_1 hpy hkl hdiv,
    charpoly_solQuad_permRep_2 hdiv, charpoly_solQuad_permRep_3 hdiv,
    charpoly_solQuad_permRep_4 hdiv, charpoly_solQuad_permRep_5 hdiv⟩

/-- Exact complex eigenvalues of the six representatives for `oddHypNoncanQuad r s t`. -/
theorem hasEigenvalue_oddHypNoncanQuad_permRep {r s t : ℤ}
    (hpy : PythagoreanTriple r s t) (ht : t % 2 = 1) :
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin'
          ((permMat (oddHypNoncanQuad r s t) (permRep 0)).map (Int.castRingHom ℂ))) μ ↔
      μ = (((t + r + s) / 2 : ℤ) : ℂ) ∨ μ = (((t - (r + s)) / 2 : ℤ) : ℂ)) ∧
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin'
          ((permMat (oddHypNoncanQuad r s t) (permRep 1)).map (Int.castRingHom ℂ))) μ ↔
      μ = (((t + (r - s)) / 2 : ℤ) : ℂ) ∨ μ = (((t - (r - s)) / 2 : ℤ) : ℂ)) ∧
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin'
          ((permMat (oddHypNoncanQuad r s t) (permRep 2)).map (Int.castRingHom ℂ))) μ ↔
      μ = (t : ℂ) ∨ μ = ((r * s / 2 : ℤ) : ℂ)) ∧
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin'
          ((permMat (oddHypNoncanQuad r s t) (permRep 3)).map (Int.castRingHom ℂ))) μ ↔
      μ = (t : ℂ) ∨ μ = (-(r * s / 2 : ℤ) : ℂ)) ∧
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin'
          ((permMat (oddHypNoncanQuad r s t) (permRep 4)).map (Int.castRingHom ℂ))) μ ↔
      μ = (t : ℂ) ∨ μ = (1 : ℂ)) ∧
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin'
          ((permMat (oddHypNoncanQuad r s t) (permRep 5)).map (Int.castRingHom ℂ))) μ ↔
      μ = (t : ℂ) ∨ μ = (-1 : ℂ)) := by
  obtain ⟨_, hdiv, hkl⟩ := oddHypNoncanQuad_params hpy ht
  rw [oddHypNoncanQuad_def]
  have h1 : ((1 : ℤ) : ℂ) = 1 := Int.cast_one
  refine ⟨hasEigenvalue_solQuad_permRep_0 hpy hkl hdiv,
    hasEigenvalue_solQuad_permRep_1 hpy hkl hdiv,
    hasEigenvalue_solQuad_permRep_2 hdiv, hasEigenvalue_solQuad_permRep_3 hdiv,
    fun μ ↦ ?_, fun μ ↦ ?_⟩
  · simpa only [h1] using hasEigenvalue_solQuad_permRep_4 hdiv μ
  · simpa only [h1] using hasEigenvalue_solQuad_permRep_5 hdiv μ

/-- Exact complex eigenvalue classification across all `24` permutations of
`oddHypNoncanQuad r s t`. -/
theorem hasEigenvalue_oddHypNoncanQuad_all_perms {r s t : ℤ}
    (hpy : PythagoreanTriple r s t) (ht : t % 2 = 1) (σ : Equiv.Perm (Fin 4)) :
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (oddHypNoncanQuad r s t) σ).map (Int.castRingHom ℂ))) μ ↔
      μ = (((t + r + s) / 2 : ℤ) : ℂ) ∨ μ = (((t - (r + s)) / 2 : ℤ) : ℂ)) ∨
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (oddHypNoncanQuad r s t) σ).map (Int.castRingHom ℂ))) μ ↔
      μ = (((t + (r - s)) / 2 : ℤ) : ℂ) ∨ μ = (((t - (r - s)) / 2 : ℤ) : ℂ)) ∨
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (oddHypNoncanQuad r s t) σ).map (Int.castRingHom ℂ))) μ ↔
      μ = (t : ℂ) ∨ μ = ((r * s / 2 : ℤ) : ℂ)) ∨
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (oddHypNoncanQuad r s t) σ).map (Int.castRingHom ℂ))) μ ↔
      μ = (t : ℂ) ∨ μ = (-(r * s / 2 : ℤ) : ℂ)) ∨
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (oddHypNoncanQuad r s t) σ).map (Int.castRingHom ℂ))) μ ↔
      μ = (t : ℂ) ∨ μ = (1 : ℂ)) ∨
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (oddHypNoncanQuad r s t) σ).map (Int.castRingHom ℂ))) μ ↔
      μ = (t : ℂ) ∨ μ = (-1 : ℂ)) := by
  obtain ⟨_, hdiv, hkl⟩ := oddHypNoncanQuad_params hpy ht
  rw [oddHypNoncanQuad_def]
  have h1 : ((1 : ℤ) : ℂ) = 1 := Int.cast_one
  rcases hasEigenvalue_solQuad_all_perms hpy hkl hdiv σ with h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl fun μ ↦ by simpa only [h1] using h μ))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun μ ↦ by simpa only [h1] using h μ))))

/-! ### Eigenvalues for the rational family (Eq. (22)) -/

/-- Exact `2 * p * q` scaling identities relating `ratScaledQuad` eigenvalues for the first
two representatives to `(2 * p * q) * ((t ± (r ± s)) / 2)`. -/
theorem ratScaledQuad_eigenvalues_eq_two_mul {r s t : ℤ} (hpy : PythagoreanTriple r s t)
    (p q : ℤ) :
    p * q * (t + r + s) = (2 * p * q) * ((t + r + s) / 2) ∧
    p * q * (t - (r + s)) = (2 * p * q) * ((t - (r + s)) / 2) ∧
    p * q * (t + (r - s)) = (2 * p * q) * ((t + (r - s)) / 2) ∧
    p * q * (t - (r - s)) = (2 * p * q) * ((t - (r - s)) / 2) := by
  obtain ⟨h0a, h0b, h1a, h1b⟩ := two_dvd_t_add_sub_of_pythagoreanTriple hpy
  have ha : 2 * ((t + r + s) / 2) = t + r + s := by omega
  have hb : 2 * ((t - (r + s)) / 2) = t - (r + s) := by omega
  have hc : 2 * ((t + (r - s)) / 2) = t + (r - s) := by omega
  have hd : 2 * ((t - (r - s)) / 2) = t - (r - s) := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc p * q * (t + r + s) = p * q * (2 * ((t + r + s) / 2)) := by rw [ha]
      _ = (2 * p * q) * ((t + r + s) / 2) := by ring
  · calc p * q * (t - (r + s)) = p * q * (2 * ((t - (r + s)) / 2)) := by rw [hb]
      _ = (2 * p * q) * ((t - (r + s)) / 2) := by ring
  · calc p * q * (t + (r - s)) = p * q * (2 * ((t + (r - s)) / 2)) := by rw [hc]
      _ = (2 * p * q) * ((t + (r - s)) / 2) := by ring
  · calc p * q * (t - (r - s)) = p * q * (2 * ((t - (r - s)) / 2)) := by rw [hd]
      _ = (2 * p * q) * ((t - (r - s)) / 2) := by ring

/-- Exact characteristic polynomial factorizations of the six representatives for
`ratScaledQuad r s t p q`. -/
theorem charpoly_ratScaledQuad_permRep {r s t : ℤ} (hpy : PythagoreanTriple r s t) (p q : ℤ) :
    ((permMat (ratScaledQuad r s t p q) (permRep 0)).charpoly =
      (Polynomial.X - Polynomial.C (p * q * (t + r + s))) *
        (Polynomial.X - Polynomial.C (p * q * (t - (r + s))))) ∧
    ((permMat (ratScaledQuad r s t p q) (permRep 1)).charpoly =
      (Polynomial.X - Polynomial.C (p * q * (t + (r - s)))) *
        (Polynomial.X - Polynomial.C (p * q * (t - (r - s))))) ∧
    ((permMat (ratScaledQuad r s t p q) (permRep 2)).charpoly =
      (Polynomial.X - Polynomial.C (2 * p * q * t)) *
        (Polynomial.X - Polynomial.C (2 * p ^ 2))) ∧
    ((permMat (ratScaledQuad r s t p q) (permRep 3)).charpoly =
      (Polynomial.X - Polynomial.C (2 * p * q * t)) *
        (Polynomial.X - Polynomial.C (-(2 * p ^ 2)))) ∧
    ((permMat (ratScaledQuad r s t p q) (permRep 4)).charpoly =
      (Polynomial.X - Polynomial.C (2 * p * q * t)) *
        (Polynomial.X - Polynomial.C (q ^ 2 * r * s))) ∧
    ((permMat (ratScaledQuad r s t p q) (permRep 5)).charpoly =
      (Polynomial.X - Polynomial.C (2 * p * q * t)) *
        (Polynomial.X - Polynomial.C (-(q ^ 2 * r * s)))) := by
  obtain ⟨heq, hpy', hdiv, hkl⟩ := ratScaledQuad_eq_solQuad hpy p q
  rw [heq]
  have e0a : (2 * p * q * t + 2 * p * q * r + 2 * p * q * s) / 2 = p * q * (t + r + s) := by
    rw [show 2 * p * q * t + 2 * p * q * r + 2 * p * q * s = 2 * (p * q * (t + r + s)) by ring]
    exact Int.mul_ediv_cancel_left _ (by norm_num)
  have e0b : (2 * p * q * t - (2 * p * q * r + 2 * p * q * s)) / 2 =
      p * q * (t - (r + s)) := by
    rw [show 2 * p * q * t - (2 * p * q * r + 2 * p * q * s) =
      2 * (p * q * (t - (r + s))) by ring]
    exact Int.mul_ediv_cancel_left _ (by norm_num)
  have e1a : (2 * p * q * t + (2 * p * q * r - 2 * p * q * s)) / 2 =
      p * q * (t + (r - s)) := by
    rw [show 2 * p * q * t + (2 * p * q * r - 2 * p * q * s) =
      2 * (p * q * (t + (r - s))) by ring]
    exact Int.mul_ediv_cancel_left _ (by norm_num)
  have e1b : (2 * p * q * t - (2 * p * q * r - 2 * p * q * s)) / 2 =
      p * q * (t - (r - s)) := by
    rw [show 2 * p * q * t - (2 * p * q * r - 2 * p * q * s) =
      2 * (p * q * (t - (r - s))) by ring]
    exact Int.mul_ediv_cancel_left _ (by norm_num)
  refine ⟨?_, ?_, charpoly_solQuad_permRep_2 hdiv, charpoly_solQuad_permRep_3 hdiv,
    charpoly_solQuad_permRep_4 hdiv, charpoly_solQuad_permRep_5 hdiv⟩
  · simpa only [e0a, e0b] using charpoly_solQuad_permRep_0 hpy' hkl hdiv
  · simpa only [e1a, e1b] using charpoly_solQuad_permRep_1 hpy' hkl hdiv

/-- Exact complex eigenvalues of the six representatives for `ratScaledQuad r s t p q`. -/
theorem hasEigenvalue_ratScaledQuad_permRep {r s t : ℤ}
    (hpy : PythagoreanTriple r s t) (p q : ℤ) :
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin'
          ((permMat (ratScaledQuad r s t p q) (permRep 0)).map (Int.castRingHom ℂ))) μ ↔
      μ = ((p * q * (t + r + s) : ℤ) : ℂ) ∨ μ = ((p * q * (t - (r + s)) : ℤ) : ℂ)) ∧
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin'
          ((permMat (ratScaledQuad r s t p q) (permRep 1)).map (Int.castRingHom ℂ))) μ ↔
      μ = ((p * q * (t + (r - s)) : ℤ) : ℂ) ∨ μ = ((p * q * (t - (r - s)) : ℤ) : ℂ)) ∧
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin'
          ((permMat (ratScaledQuad r s t p q) (permRep 2)).map (Int.castRingHom ℂ))) μ ↔
      μ = ((2 * p * q * t : ℤ) : ℂ) ∨ μ = ((2 * p ^ 2 : ℤ) : ℂ)) ∧
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin'
          ((permMat (ratScaledQuad r s t p q) (permRep 3)).map (Int.castRingHom ℂ))) μ ↔
      μ = ((2 * p * q * t : ℤ) : ℂ) ∨ μ = ((-(2 * p ^ 2) : ℤ) : ℂ)) ∧
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin'
          ((permMat (ratScaledQuad r s t p q) (permRep 4)).map (Int.castRingHom ℂ))) μ ↔
      μ = ((2 * p * q * t : ℤ) : ℂ) ∨ μ = ((q ^ 2 * r * s : ℤ) : ℂ)) ∧
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin'
          ((permMat (ratScaledQuad r s t p q) (permRep 5)).map (Int.castRingHom ℂ))) μ ↔
      μ = ((2 * p * q * t : ℤ) : ℂ) ∨ μ = ((-(q ^ 2 * r * s) : ℤ) : ℂ)) := by
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := charpoly_ratScaledQuad_permRep hpy p q
  rw [permMat_permRep_0] at c0; rw [permMat_permRep_1] at c1; rw [permMat_permRep_2] at c2
  rw [permMat_permRep_3] at c3; rw [permMat_permRep_4] at c4; rw [permMat_permRep_5] at c5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro μ; rw [permMat_permRep_0]; exact hasEigenvalue_complex_mat2_of_charpoly_eq' c0 μ
  · intro μ; rw [permMat_permRep_1]; exact hasEigenvalue_complex_mat2_of_charpoly_eq' c1 μ
  · intro μ; rw [permMat_permRep_2]; exact hasEigenvalue_complex_mat2_of_charpoly_eq' c2 μ
  · intro μ; rw [permMat_permRep_3]; exact hasEigenvalue_complex_mat2_of_charpoly_eq' c3 μ
  · intro μ; rw [permMat_permRep_4]; exact hasEigenvalue_complex_mat2_of_charpoly_eq' c4 μ
  · intro μ; rw [permMat_permRep_5]; exact hasEigenvalue_complex_mat2_of_charpoly_eq' c5 μ

/-- Exact complex eigenvalue classification across all `24` permutations of
`ratScaledQuad r s t p q`. -/
theorem hasEigenvalue_ratScaledQuad_all_perms {r s t : ℤ}
    (hpy : PythagoreanTriple r s t) (p q : ℤ) (σ : Equiv.Perm (Fin 4)) :
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (ratScaledQuad r s t p q) σ).map (Int.castRingHom ℂ))) μ ↔
      μ = ((p * q * (t + r + s) : ℤ) : ℂ) ∨ μ = ((p * q * (t - (r + s)) : ℤ) : ℂ)) ∨
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (ratScaledQuad r s t p q) σ).map (Int.castRingHom ℂ))) μ ↔
      μ = ((p * q * (t + (r - s)) : ℤ) : ℂ) ∨ μ = ((p * q * (t - (r - s)) : ℤ) : ℂ)) ∨
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (ratScaledQuad r s t p q) σ).map (Int.castRingHom ℂ))) μ ↔
      μ = ((2 * p * q * t : ℤ) : ℂ) ∨ μ = ((2 * p ^ 2 : ℤ) : ℂ)) ∨
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (ratScaledQuad r s t p q) σ).map (Int.castRingHom ℂ))) μ ↔
      μ = ((2 * p * q * t : ℤ) : ℂ) ∨ μ = ((-(2 * p ^ 2) : ℤ) : ℂ)) ∨
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (ratScaledQuad r s t p q) σ).map (Int.castRingHom ℂ))) μ ↔
      μ = ((2 * p * q * t : ℤ) : ℂ) ∨ μ = ((q ^ 2 * r * s : ℤ) : ℂ)) ∨
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (ratScaledQuad r s t p q) σ).map (Int.castRingHom ℂ))) μ ↔
      μ = ((2 * p * q * t : ℤ) : ℂ) ∨ μ = ((-(q ^ 2 * r * s) : ℤ) : ℂ)) := by
  obtain ⟨i, hi⟩ := klein4_hasEigenvalue_partition σ
  have heq := hi (ratScaledQuad r s t p q)
  have hrep := hasEigenvalue_ratScaledQuad_permRep hpy p q
  fin_cases i
  · left; intro μ; rw [heq]; exact hrep.1 μ
  · right; left; intro μ; rw [heq]; exact hrep.2.1 μ
  · right; right; left; intro μ; rw [heq]; exact hrep.2.2.1 μ
  · right; right; right; left; intro μ; rw [heq]; exact hrep.2.2.2.1 μ
  · right; right; right; right; left; intro μ; rw [heq]; exact hrep.2.2.2.2.1 μ
  · right; right; right; right; right; intro μ; rw [heq]; exact hrep.2.2.2.2.2 μ

/-- Over `ℚ` (for `p ≠ 0` and `q ≠ 0`), all six eigenvalue pairs of `ratScaledQuad r s t p q`
equal `2 * p * q` times the rational `(t, k, l)` eigenvalue expressions at
`k = p / q, l = q * r * s / (2 * p)`. -/
theorem ratScaledQuad_cast_rat_eigenvalues {r s t p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0) :
    (((p * q * (t + r + s) : ℤ) : ℚ) = (2 * p * q : ℚ) * (((t : ℚ) + (r + s)) / 2) ∧
      ((p * q * (t - (r + s)) : ℤ) : ℚ) = (2 * p * q : ℚ) * (((t : ℚ) - (r + s)) / 2)) ∧
    (((p * q * (t + (r - s)) : ℤ) : ℚ) = (2 * p * q : ℚ) * (((t : ℚ) + (r - s)) / 2) ∧
      ((p * q * (t - (r - s)) : ℤ) : ℚ) = (2 * p * q : ℚ) * (((t : ℚ) - (r - s)) / 2)) ∧
    (((2 * p * q * t : ℤ) : ℚ) = (2 * p * q : ℚ) * (t : ℚ) ∧
      ((2 * p ^ 2 : ℤ) : ℚ) = (2 * p * q : ℚ) * ((p : ℚ) / q)) ∧
    (((2 * p * q * t : ℤ) : ℚ) = (2 * p * q : ℚ) * (t : ℚ) ∧
      ((-(2 * p ^ 2) : ℤ) : ℚ) = (2 * p * q : ℚ) * (-((p : ℚ) / q))) ∧
    (((2 * p * q * t : ℤ) : ℚ) = (2 * p * q : ℚ) * (t : ℚ) ∧
      ((q ^ 2 * r * s : ℤ) : ℚ) = (2 * p * q : ℚ) * ((q : ℚ) * r * s / (2 * p))) ∧
    (((2 * p * q * t : ℤ) : ℚ) = (2 * p * q : ℚ) * (t : ℚ) ∧
      ((-(q ^ 2 * r * s) : ℤ) : ℚ) = (2 * p * q : ℚ) * (-((q : ℚ) * r * s / (2 * p)))) := by
  have hpq : (p : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hp
  have hqq : (q : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hq
  push_cast
  exact ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩, ⟨by ring, by field_simp⟩,
    ⟨by ring, by field_simp⟩, ⟨by ring, by field_simp⟩, ⟨by ring, by field_simp⟩⟩

/-! ### Rational scaling factor counterexamples and adjusted formulation -/

/-- Counterexample at `(r, s, t) = (3, 4, 5)` and `(p, q) = (1, 1)` for `p * q` vs `2 * p * q`
eigenvalue scaling: `ratScaledQuad 3 4 5 1 1 = quad 12 0 10 (-2)`, `mat2 12 0 10 (-2)` has
eigenvalues `12` and `-2`, and neither `1 * 1 * ((5 + (3 + 4)) / 2) = 6` nor
`1 * 1 * ((5 - (3 + 4)) / 2) = -1` is an eigenvalue. -/
theorem erratum1_counterexample_3_4_5_1_1 :
    ratScaledQuad 3 4 5 1 1 = quad 12 0 10 (-2) ∧
    permMat (ratScaledQuad 3 4 5 1 1) (permRep 0) = mat2 12 0 10 (-2) ∧
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((mat2 12 0 10 (-2)).map (Int.castRingHom ℂ))) μ ↔
      μ = (12 : ℂ) ∨ μ = (-2 : ℂ)) ∧
    ((1 * 1 : ℤ) : ℂ) * (((5 + (3 + 4)) / 2 : ℤ) : ℂ) = 6 ∧
    ((1 * 1 : ℤ) : ℂ) * (((5 - (3 + 4)) / 2 : ℤ) : ℂ) = -1 ∧
    ¬ Module.End.HasEigenvalue (Matrix.toLin' ((mat2 12 0 10 (-2)).map (Int.castRingHom ℂ)))
        (((1 * 1 : ℤ) : ℂ) * (((5 + (3 + 4)) / 2 : ℤ) : ℂ)) ∧
    ¬ Module.End.HasEigenvalue (Matrix.toLin' ((mat2 12 0 10 (-2)).map (Int.castRingHom ℂ)))
        (((1 * 1 : ℤ) : ℂ) * (((5 - (3 + 4)) / 2 : ℤ) : ℂ)) := by
  have hq : ratScaledQuad 3 4 5 1 1 = quad 12 0 10 (-2) := by
    refine fin4_fun_eq' ?_ ?_ ?_ ?_ <;> simp
  have hm : permMat (ratScaledQuad 3 4 5 1 1) (permRep 0) = mat2 12 0 10 (-2) := by
    rw [hq, permMat_permRep_0, quad_zero, quad_one, quad_two, quad_three]
  have heig : ∀ μ : ℂ, Module.End.HasEigenvalue
      (Matrix.toLin' ((mat2 12 0 10 (-2)).map (Int.castRingHom ℂ))) μ ↔
      μ = (12 : ℂ) ∨ μ = (-2 : ℂ) := by
    intro μ
    have h0 := (hasEigenvalue_ratScaledQuad_permRep pythagoreanTriple_3_4_5 1 1).1 μ
    rw [hm] at h0
    have e1 : ((1 * 1 * (5 + 3 + 4) : ℤ) : ℂ) = 12 := by norm_num
    have e2 : ((1 * 1 * (5 - (3 + 4)) : ℤ) : ℂ) = -2 := by norm_num
    simpa only [e1, e2] using h0
  have c1 : ((1 * 1 : ℤ) : ℂ) * (((5 + (3 + 4)) / 2 : ℤ) : ℂ) = 6 := by norm_num
  have c2 : ((1 * 1 : ℤ) : ℂ) * (((5 - (3 + 4)) / 2 : ℤ) : ℂ) = -1 := by norm_num
  refine ⟨hq, hm, heig, c1, c2, ?_, ?_⟩
  · rw [heig, c1]; norm_num
  · rw [heig, c2]; norm_num

/-- Fractional counterexample at `(r, s, t) = (3, 4, 5)` and `(p, q) = (1, 2)`: scaling the
rational `(t ± p/q ± q*r*s/(2*p)) / 2` quadruple by `p * q = 2` yields the non-integer entry
`35 / 2`, whereas scaling by `2 * p * q = 4` produces
`ratScaledQuad 3 4 5 1 2 = quad 35 (-13) 33 (-15)` with integer eigenvalues across all `24`
permutations. -/
theorem erratum1_noninteger_pq_3_4_5_1_2 :
    (1 * 2 : ℚ) * (((5 : ℚ) + 1 / 2 + 2 * 3 * 4 / (2 * 1)) / 2) = 35 / 2 ∧
    ¬ (∃ z : ℤ, (z : ℚ) = (1 * 2 : ℚ) * (((5 : ℚ) + 1 / 2 + 2 * 3 * 4 / (2 * 1)) / 2)) ∧
    ratScaledQuad 3 4 5 1 2 = quad 35 (-13) 33 (-15) ∧
    ∀ σ : Equiv.Perm (Fin 4), HasIntegerEigenvalues (permMat (quad 35 (-13) 33 (-15)) σ) := by
  have hval : (1 * 2 : ℚ) * (((5 : ℚ) + 1 / 2 + 2 * 3 * 4 / (2 * 1)) / 2) = 35 / 2 := by
    norm_num
  have hnotint : ¬ (∃ z : ℤ, (z : ℚ) = 35 / 2) := by
    rintro ⟨z, hz⟩
    have h2 : (2 * z : ℤ) = 35 := by
      exact_mod_cast (show ((2 * z : ℤ) : ℚ) = (35 : ℚ) by push_cast; linarith)
    omega
  have hq : ratScaledQuad 3 4 5 1 2 = quad 35 (-13) 33 (-15) := by
    refine fin4_fun_eq' ?_ ?_ ?_ ?_ <;> simp
  refine ⟨hval, ?_, hq, ?_⟩
  · rw [hval]; exact hnotint
  · rw [← hq]; exact ratScaledQuad_all_perms_hasIntegerEigenvalues pythagoreanTriple_3_4_5 1 2

/-! ### Leg-swapped canonical branch counterexample and sharp classification -/

/-- Second canonical quadruple family generated by swapping the legs `r` and `s` when `4 ∣ h`
in Euclid's parametrization of Pythagorean triples. -/
def legSwappedCanQuad (f g : ℤ) : Fin 4 → ℤ :=
  quad (3 * f ^ 2 + g ^ 2 + 4 * f * g) (f ^ 2 + 3 * g ^ 2 + 4 * f * g)
    (3 * f ^ 2 + g ^ 2 - 4 * f * g) (f ^ 2 + 3 * g ^ 2 - 4 * f * g)

/-- Definitional unfolding of `legSwappedCanQuad`. -/
theorem legSwappedCanQuad_def (f g : ℤ) :
    legSwappedCanQuad f g =
      quad (3 * f ^ 2 + g ^ 2 + 4 * f * g) (f ^ 2 + 3 * g ^ 2 + 4 * f * g)
        (3 * f ^ 2 + g ^ 2 - 4 * f * g) (f ^ 2 + 3 * g ^ 2 - 4 * f * g) := by
  unfold legSwappedCanQuad
  rfl

@[simp]
theorem legSwappedCanQuad_zero (f g : ℤ) :
    legSwappedCanQuad f g 0 = 3 * f ^ 2 + g ^ 2 + 4 * f * g := by
  simp [legSwappedCanQuad_def]

@[simp]
theorem legSwappedCanQuad_one (f g : ℤ) :
    legSwappedCanQuad f g 1 = f ^ 2 + 3 * g ^ 2 + 4 * f * g := by
  simp [legSwappedCanQuad_def]

@[simp]
theorem legSwappedCanQuad_two (f g : ℤ) :
    legSwappedCanQuad f g 2 = 3 * f ^ 2 + g ^ 2 - 4 * f * g := by
  simp [legSwappedCanQuad_def]

@[simp]
theorem legSwappedCanQuad_three (f g : ℤ) :
    legSwappedCanQuad f g 3 = f ^ 2 + 3 * g ^ 2 - 4 * f * g := by
  simp [legSwappedCanQuad_def]

/-- `h₀ • legSwappedCanQuad f g` equals
`canQuad (2 * f * g * (4 * h₀)) ((f ^ 2 - g ^ 2) * (4 * h₀)) ((f ^ 2 + g ^ 2) * (4 * h₀))`. -/
theorem smul_legSwappedCanQuad_eq_canQuad (f g h₀ : ℤ) :
    h₀ • legSwappedCanQuad f g =
      canQuad (2 * f * g * (4 * h₀)) ((f ^ 2 - g ^ 2) * (4 * h₀))
        ((f ^ 2 + g ^ 2) * (4 * h₀)) := by
  have hs2 : (f ^ 2 - g ^ 2) * (4 * h₀) / 2 = 2 * (f ^ 2 - g ^ 2) * h₀ := by
    rw [show (f ^ 2 - g ^ 2) * (4 * h₀) = 2 * (2 * (f ^ 2 - g ^ 2) * h₀) by ring]
    exact Int.mul_ediv_cancel_left _ (by norm_num)
  rw [legSwappedCanQuad_def, smul_quad]
  refine fin4_fun_eq' ?_ ?_ ?_ ?_ <;>
    simp only [quad_zero, quad_one, quad_two, quad_three,
      canQuad_zero, canQuad_one, canQuad_two, canQuad_three, hs2]
  · rw [show (f ^ 2 + g ^ 2) * (4 * h₀) + 2 * f * g * (4 * h₀) + 2 * (f ^ 2 - g ^ 2) * h₀ =
      2 * (h₀ * (3 * f ^ 2 + g ^ 2 + 4 * f * g)) by ring]
    exact (Int.mul_ediv_cancel_left _ (by norm_num)).symm
  · rw [show (f ^ 2 + g ^ 2) * (4 * h₀) + 2 * f * g * (4 * h₀) - 2 * (f ^ 2 - g ^ 2) * h₀ =
      2 * (h₀ * (f ^ 2 + 3 * g ^ 2 + 4 * f * g)) by ring]
    exact (Int.mul_ediv_cancel_left _ (by norm_num)).symm
  · rw [show (f ^ 2 + g ^ 2) * (4 * h₀) - 2 * f * g * (4 * h₀) + 2 * (f ^ 2 - g ^ 2) * h₀ =
      2 * (h₀ * (3 * f ^ 2 + g ^ 2 - 4 * f * g)) by ring]
    exact (Int.mul_ediv_cancel_left _ (by norm_num)).symm
  · rw [show (f ^ 2 + g ^ 2) * (4 * h₀) - 2 * f * g * (4 * h₀) - 2 * (f ^ 2 - g ^ 2) * h₀ =
      2 * (h₀ * (f ^ 2 + 3 * g ^ 2 - 4 * f * g)) by ring]
    exact (Int.mul_ediv_cancel_left _ (by norm_num)).symm

/-- Every permutation of `h₀ • legSwappedCanQuad f g` has integer eigenvalues. -/
theorem legSwappedCanQuad_all_perms_hasIntegerEigenvalues (f g h₀ : ℤ) :
    ∀ σ : Equiv.Perm (Fin 4), HasIntegerEigenvalues (permMat (h₀ • legSwappedCanQuad f g) σ) := by
  rw [smul_legSwappedCanQuad_eq_canQuad]
  refine canQuad_all_perms_hasIntegerEigenvalues (by rw [PythagoreanTriple]; ring) ?_
    ⟨(f ^ 2 - g ^ 2) * h₀, by ring⟩
  have heven1 : 2 * f * g * (4 * h₀) = 2 * (f * g * (4 * h₀)) := by ring
  have heven2 : (f ^ 2 + g ^ 2) * (4 * h₀) = 2 * ((f ^ 2 + g ^ 2) * (2 * h₀)) := by ring
  omega

/-- Concrete leg-swapped canonical quadruple at `(f, g) = (2, 1)`: `(21, 15, 5, -1)`. -/
theorem legSwappedCanQuad_2_1 : legSwappedCanQuad 2 1 = quad 21 15 5 (-1) := by
  refine fin4_fun_eq' ?_ ?_ ?_ ?_ <;> simp

/-- Counterexample `(r, s, t) = (16, 12, 20)`: `canQuad 16 12 20 = quad 21 15 5 (-1)` cannot be
realized as any permutation of any scalar multiple `h • altCanQuad m n`. -/
theorem erratum2_counterexample_16_12_20 :
    (PythagoreanTriple 16 12 20 ∧ 0 < (16 : ℤ) ∧ 0 < (12 : ℤ) ∧ 0 < (20 : ℤ) ∧
      (16 : ℤ) % 2 = 20 % 2 ∧ (4 : ℤ) ∣ 12) ∧
    canQuad 16 12 20 = quad 21 15 5 (-1) ∧
    (∀ h m n : ℤ, ∀ σ : Equiv.Perm (Fin 4),
      ¬ (∀ i : Fin 4, quad 21 15 5 (-1) (σ i) = (h • altCanQuad m n) i)) ∧
    (∀ h m n : ℤ, ∀ σ : Equiv.Perm (Fin 4),
      permMat (quad 21 15 5 (-1)) σ ≠ permMat (h • altCanQuad m n) 1) := by
  have hpy : PythagoreanTriple 16 12 20 := by rw [PythagoreanTriple]; norm_num
  have hcan : canQuad 16 12 20 = quad 21 15 5 (-1) := by
    refine fin4_fun_eq' ?_ ?_ ?_ ?_ <;> simp
  have hno : ∀ h m n : ℤ, ∀ σ : Equiv.Perm (Fin 4),
      ¬ (∀ i : Fin 4, quad 21 15 5 (-1) (σ i) = (h • altCanQuad m n) i) := by
    intro h m n σ hfor
    have hj := hfor (σ.symm 3)
    simp only [Equiv.apply_symm_apply, quad_three, Pi.smul_apply, smul_eq_mul] at hj
    have hh_unit : h = 1 ∨ h = -1 := by
      by_contra hne
      have hbad : h = 0 ∨ h ≤ -2 ∨ 2 ≤ h := by omega
      have hu : altCanQuad m n (σ.symm 3) = 0 ∨
          1 ≤ altCanQuad m n (σ.symm 3) ∨ altCanQuad m n (σ.symm 3) ≤ -1 := by omega
      rcases hbad with rfl | hle | hge <;> rcases hu with hu0 | hu1 | hu2 <;> nlinarith
    have hsum : (40 : ℤ) = 2 * h * (4 * m ^ 2 + n ^ 2) := by
      have hs := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hfor i
      rw [Equiv.sum_comp σ (quad 21 15 5 (-1)), Fin.sum_univ_four, Fin.sum_univ_four] at hs
      simp only [quad_zero, quad_one, quad_two, quad_three, Pi.smul_apply, smul_eq_mul,
        altCanQuad_zero, altCanQuad_one, altCanQuad_two, altCanQuad_three] at hs
      linarith
    have h20 : h * (4 * m ^ 2 + n ^ 2) = 20 := by linarith
    have hh1 : h = 1 := by
      rcases hh_unit with rfl | rfl
      · rfl
      · have hnn : 0 ≤ 4 * m ^ 2 + n ^ 2 := by positivity
        linarith
    rw [hh1, one_mul] at h20
    have hn_even : 2 ∣ n := by
      have hn_sq : n ^ 2 = 4 * (5 - m ^ 2) := by linarith
      rcases Int.emod_two_eq_zero_or_one n with hn0 | hn1
      · exact Int.dvd_of_emod_eq_zero hn0
      · obtain ⟨k, rfl⟩ : ∃ k : ℤ, n = 2 * k + 1 := ⟨(n - 1) / 2, by omega⟩
        have hmod : (2 * k + 1) ^ 2 % 4 = 1 := by
          have : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
          omega
        omega
    obtain ⟨k, rfl⟩ := hn_even
    have he0 : 2 ∣ (1 • altCanQuad m (2 * k)) 0 := by
      simp only [one_smul, altCanQuad_zero]
      exact ⟨2 * m ^ 2 + m * k, by ring⟩
    have he1 : 2 ∣ (1 • altCanQuad m (2 * k)) 1 := by
      simp only [one_smul, altCanQuad_one]
      exact ⟨2 * m ^ 2 - m * k, by ring⟩
    have he2 : 2 ∣ (1 • altCanQuad m (2 * k)) 2 := by
      simp only [one_smul, altCanQuad_two]
      exact ⟨2 * k ^ 2 + m * k, by ring⟩
    have he3 : 2 ∣ (1 • altCanQuad m (2 * k)) 3 := by
      simp only [one_smul, altCanQuad_three]
      exact ⟨2 * k ^ 2 - m * k, by ring⟩
    have hall_even : ∀ i : Fin 4, 2 ∣ (1 • altCanQuad m (2 * k)) i := by
      intro i
      fin_cases i
      · exact he0
      · exact he1
      · exact he2
      · exact he3
    have h21 := hfor (σ.symm 0)
    rw [hh1] at h21
    simp only [Equiv.apply_symm_apply, quad_zero] at h21
    obtain ⟨t, ht⟩ := hall_even (σ.symm 0)
    omega
  refine ⟨⟨hpy, by norm_num, by norm_num, by norm_num, by norm_num, ⟨3, by norm_num⟩⟩,
    hcan, hno, ?_⟩
  intro h m n σ hmat
  apply hno h m n σ
  have h0 : quad 21 15 5 (-1) (σ 0) = (h • altCanQuad m n) 0 := by
    have hm := congrFun (congrFun hmat 0) 0
    simpa only [permMat_zero_zero, Equiv.Perm.one_apply] using hm
  have h1 : quad 21 15 5 (-1) (σ 1) = (h • altCanQuad m n) 1 := by
    have hm := congrFun (congrFun hmat 0) 1
    simpa only [permMat_zero_one, Equiv.Perm.one_apply] using hm
  have h2 : quad 21 15 5 (-1) (σ 2) = (h • altCanQuad m n) 2 := by
    have hm := congrFun (congrFun hmat 1) 0
    simpa only [permMat_one_zero, Equiv.Perm.one_apply] using hm
  have h3 : quad 21 15 5 (-1) (σ 3) = (h • altCanQuad m n) 3 := by
    have hm := congrFun (congrFun hmat 1) 1
    simpa only [permMat_one_one, Equiv.Perm.one_apply] using hm
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- Sharp classification of `canQuad r s t`: every `canQuad r s t` with `4 ∣ s` (which
automatically forces `r % 2 = t % 2`) is either a permutation of `h • altCanQuad m n`
(`Int.gcd m n = 1`, `n % 2 = 1`) or equals `h₀ • legSwappedCanQuad f g`
(`Int.gcd f g = 1`, `(f + g) % 2 = 1`). -/
theorem canQuad_classification {r s t : ℤ} (hpy : PythagoreanTriple r s t) (hdvd : 4 ∣ s) :
    (∃ h m n : ℤ, ∃ τ : Equiv.Perm (Fin 4),
      Int.gcd m n = 1 ∧ n % 2 = 1 ∧
      ∀ i : Fin 4, canQuad r s t i = (h • altCanQuad m n) (τ i)) ∨
    (∃ h₀ f g : ℤ,
      Int.gcd f g = 1 ∧ (f + g) % 2 = 1 ∧
      canQuad r s t = h₀ • legSwappedCanQuad f g) := by
  obtain ⟨f, g, h, hcop, hfg_par, ht, hlegs⟩ := euclidTriple_classification hpy
  rcases hlegs with ⟨hr, hs⟩ | ⟨hr, hs⟩
  · left
    obtain ⟨m, n, _, _, hmn_cop, hn_par, hcan⟩ := canQuad_euclid_to_altCanQuad hcop hfg_par h
    rcases hcan with hcan0 | hcan1
    · refine ⟨h, m, n, 1, hmn_cop, hn_par, fun i ↦ ?_⟩
      rw [hr, hs, ht, hcan0]
      rfl
    · refine ⟨h, m, n, Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3,
        hmn_cop, hn_par, fun i ↦ ?_⟩
      rw [hr, hs, ht, hcan1]
  · right
    have hodd : (f ^ 2 - g ^ 2) % 2 = 1 := by
      rcases Int.emod_two_eq_zero_or_one f with hf0 | hf1
      · have hg1 : g % 2 = 1 := by omega
        obtain ⟨a, rfl⟩ : ∃ a : ℤ, f = 2 * a := ⟨f / 2, by omega⟩
        obtain ⟨b, rfl⟩ : ∃ b : ℤ, g = 2 * b + 1 := ⟨(g - 1) / 2, by omega⟩
        have : (2 * a) ^ 2 - (2 * b + 1) ^ 2 = 2 * (2 * a ^ 2 - 2 * b ^ 2 - 2 * b - 1) + 1 := by
          ring
        omega
      · have hg0 : g % 2 = 0 := by omega
        obtain ⟨a, rfl⟩ : ∃ a : ℤ, f = 2 * a + 1 := ⟨(f - 1) / 2, by omega⟩
        obtain ⟨b, rfl⟩ : ∃ b : ℤ, g = 2 * b := ⟨g / 2, by omega⟩
        have : (2 * a + 1) ^ 2 - (2 * b) ^ 2 = 2 * (2 * a ^ 2 + 2 * a - 2 * b ^ 2) + 1 := by
          ring
        omega
    have h4 : 4 ∣ h := by
      rw [hs] at hdvd
      rcases hdvd with ⟨k, hk⟩
      obtain ⟨q, hq⟩ : ∃ q : ℤ, f ^ 2 - g ^ 2 = 2 * q + 1 := ⟨(f ^ 2 - g ^ 2 - 1) / 2, by omega⟩
      rw [hq] at hk
      have hh2 : 2 ∣ h := ⟨2 * k - q * h, by linarith⟩
      rcases hh2 with ⟨h₁, rfl⟩
      have hh1 : 2 ∣ h₁ := ⟨k - q * h₁, by linarith⟩
      rcases hh1 with ⟨h₀, rfl⟩
      exact ⟨h₀, by ring⟩
    rcases h4 with ⟨h₀, rfl⟩
    refine ⟨h₀, f, g, hcop, hfg_par, ?_⟩
    rw [hr, hs, ht, smul_legSwappedCanQuad_eq_canQuad]

end Papers.arxiv_2601_01083
