module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuntal Banerjee, Anubrato Bhattacharyya,
   Krishnendu Gongopadhyay, Subhamoy Mondal, "Reversibility and symmetry of affine toral
   automorphisms", arXiv:2601.15827 (v2), https://arxiv.org/abs/2601.15827. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15827.PickFixedPoints
public import Papers.arxiv_2601_15827.Preliminaries

import Mathlib.Data.Int.GCD
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Pick Criterion Sign Witness for `arXiv:2601.15827v2`

This module provides the `sorry`-free sign-omission witness for Section 4.2 of `main.tex`
(`arXiv:2601.15827v2`),
proved with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- For `A = [[5, 2], [2, 1]]` (`det = 1`, `tr = 6`, `IsDetOneHyperbolic A`),
  `det(A - I) = -4 < 4 = g₁ + g₂` while `|det(A - I)| = 4 ≥ 4`, and
  `fundamentalParallelogram A` contains an interior lattice point (`pick_neg_det_sign_witness`).

## Main declarations

* `Papers.arxiv_2601_15827.pick_neg_det_sign_witness`
-/

public section

noncomputable section

namespace Papers.arxiv_2601_15827

/-! ### Sign witness for the Pick fixed-point criterion -/

/-- Sign-omission witness for the Pick fixed-point criterion: for `A = [[5, 2], [2, 1]]`
(`det = 1`, `tr = 6`, `IsDetOneHyperbolic A`), `det(A - I) = -4 < 4 = g₁ + g₂`, yet
`|det(A - I)| = 4 ≥ 4`, and `fundamentalParallelogram A` contains an interior lattice point. -/
theorem pick_neg_det_sign_witness :
    let A : GL (Fin 2) ℤ :=
      { val := Matrix.of ![![5, 2], ![2, 1]]
        inv := Matrix.of ![![1, -2], ![-2, 5]]
        val_inv := by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two]
        inv_val := by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two] }
    IsDetOneHyperbolic A ∧
      (A.val - 1).det = -4 ∧
      Int.gcd (A.val 0 0 - 1) (A.val 1 0) + Int.gcd (A.val 0 1) (A.val 1 1 - 1) = 4 ∧
      (A.val - 1).det <
        (Int.gcd (A.val 0 0 - 1) (A.val 1 0) + Int.gcd (A.val 0 1) (A.val 1 1 - 1) : ℤ) ∧
      Int.gcd (A.val 0 0 - 1) (A.val 1 0) + Int.gcd (A.val 0 1) (A.val 1 1 - 1) ≤
        (A.val - 1).det.natAbs ∧
      ∃ p : Fin 2 → ℤ,
        AlgebraicGeometry.intToEuclidean 2 p ∈ interior ((fundamentalParallelogram A).hull ℝ) := by
  intro A
  have hdetA : A.val.det = 1 := by
    rw [Matrix.det_fin_two]
    simp [A]
  have hhyp : IsDetOneHyperbolic A := by
    rw [isDetOneHyperbolic_def]
    refine ⟨hdetA, ?_⟩
    have htr : A.val.trace = 6 := by
      simp [A, Matrix.trace_fin_two]
    rw [htr]
    decide
  have hdet : (A.val - 1).det = -4 := by
    rw [det_sub_one_eq, hdetA, Matrix.trace_fin_two]
    simp [A]
  have hgcd : Int.gcd (A.val 0 0 - 1) (A.val 1 0) +
      Int.gcd (A.val 0 1) (A.val 1 1 - 1) = 4 := by
    have hg1 : Int.gcd (A.val 0 0 - 1) (A.val 1 0) = 2 := by
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, Int.reduceSub, Matrix.cons_val_one, A]
      decide
    have hg2 : Int.gcd (A.val 0 1) (A.val 1 1 - 1) = 2 := by
      simp [A]
    omega
  have hle : Int.gcd (A.val 0 0 - 1) (A.val 1 0) + Int.gcd (A.val 0 1) (A.val 1 1 - 1) ≤
      (A.val - 1).det.natAbs := by rw [hdet, hgcd]; decide
  exact ⟨hhyp, hdet, hgcd, by omega, hle,
    exists_interior_latticePoint_of_pick_criterion (by omega) hle⟩

end Papers.arxiv_2601_15827
