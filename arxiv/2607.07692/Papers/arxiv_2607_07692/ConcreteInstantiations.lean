module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Arnal, F. Casas, J. L. Ruiz-Benito,
   "Error bounds for the truncated Baker--Campbell--Hausdorff and Zassenhaus formulas in unitary
   problems", arXiv:2607.07692 (v1), https://arxiv.org/abs/2607.07692. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Papers.arxiv_2607_07692.BCHDynkin
public import Papers.arxiv_2607_07692.BCHExplicitBounds
public import Papers.arxiv_2607_07692.BCHTwoOperators
public import Papers.arxiv_2607_07692.LieExpressions
public import Papers.arxiv_2607_07692.MultiOperatorBCH
public import Papers.arxiv_2607_07692.SymmetricBCH
public import Papers.arxiv_2607_07692.SymmetricBCHBounds
public import Papers.arxiv_2607_07692.SymmetricBCHSeries
public import Papers.arxiv_2607_07692.TwoOperatorBridge
public import Papers.arxiv_2607_07692.UnitaryEstimates
public import Papers.arxiv_2607_07692.Zassenhaus

import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Concrete Matrix and Hilbert-Space Instantiations and Source Discrepancy Counterexamples

This module establishes two concrete validation results for `arXiv:2607.07692v1`:

1. **Joint non-vacuity on genuine concrete C⋆-algebras**: explicit nonzero, non-commuting
   skew-adjoint elements of `Matrix (Fin 2) (Fin 2) ℂ` (equipped with the `L^2` operator norm) and
   of `EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)` jointly satisfy all standing and
   theorem hypotheses (`skewAdjoint`, non-vanishing iterated commutators, `0 < t`, odd `p ≥ 3`,
   `q ≥ 2`) and instantiate Dynkin's explicit formula as well as the main
   Baker--Campbell--Hausdorff, multi-operator, symmetric BCH, and Zassenhaus error bounds.
2. **Genuine-carrier counterexamples for source discrepancies**: explicit skew-adjoint `2 × 2`
and `3 × 3`
   complex matrices satisfying all standing assumptions of `BBCHZ.tex` disprove the misprinted
   equations, derivations, and sign/cutoff expressions documented under `## Formalization Notes` in
   `Papers/arxiv_2607_07692/README.md`.

## Main declarations

* `Papers.arxiv_2607_07692.matA`, `Papers.arxiv_2607_07692.matB`,
  `Papers.arxiv_2607_07692.matB2`, `Papers.arxiv_2607_07692.matA3`,
  `Papers.arxiv_2607_07692.matB3`: explicit skew-adjoint concrete matrices.
* `Papers.arxiv_2607_07692.matrix_joint_nonvacuity`,
  `Papers.arxiv_2607_07692.hilbert_clm_joint_nonvacuity`,
  `Papers.arxiv_2607_07692.hilbert_space_clm_bounds`: joint non-vacuity and arbitrary
  Hilbert-space operator instantiations on `Matrix (Fin 2) (Fin 2) ℂ` and `H →L[ℂ] H`.
* `Papers.arxiv_2607_07692.dynkinPrintedHomogTwo`,
  `Papers.arxiv_2607_07692.erratum_dynkin_eq_1_2`,
  `Papers.arxiv_2607_07692.erratum_cons_terms_four`,
  `Papers.arxiv_2607_07692.erratum_exp_R_sign`,
  `Papers.arxiv_2607_07692.erratum_ref_b_integral_norm_step`,
  `Papers.arxiv_2607_07692.erratum_def_W_index`,
  `Papers.arxiv_2607_07692.erratum_thm3_residual_at_zero`,
  `Papers.arxiv_2607_07692.erratum_alg_zass_step3_range`,
  `Papers.arxiv_2607_07692.erratum_zassenhaus_negative_t_two`,
  `Papers.arxiv_2607_07692.erratum_zassenhaus_negative_t_three`,
  `Papers.arxiv_2607_07692.erratum_expre_M1_sign`,
  `Papers.arxiv_2607_07692.erratum_expre_Z1_cutoff`,
  `Papers.arxiv_2607_07692.erratum_appendix_C6_negative`,
  `Papers.arxiv_2607_07692.erratum_appendix_C7_first_term_negative`: compiling
  counterexamples for every source issue logged in `## Formalization Notes`.

## Source correspondence

* `BBCHZ.tex` Sections 1--6 and Appendix A (`arXiv:2607.07692v1`).

## Formalization Notes

* Counterexamples for `BBCHZ.tex:105-112, 322, 478, 498-504, 721, 756, 804, 825/868/936-937, 880,
  898-902, 1015-1017`.
-/

public section

namespace Papers.arxiv_2607_07692

open NormedSpace Matrix
open scoped Matrix.Norms.L2Operator Nat Interval

/-- Local `NormedAlgebra ℝ` instance on `Matrix n n ℂ` under the `L^2` operator norm. -/
noncomputable local instance instMatrixNormedAlgebraReal {n : Type*} [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℂ) :=
  { (inferInstance : Algebra ℝ (Matrix n n ℂ)) with
    norm_smul_le := fun r M => by
      simpa [algebraMap_smul] using norm_smul_le (r : ℂ) M }

/-- Local `CompleteSpace` instance on finite complex matrices. -/
noncomputable local instance instMatrixCompleteSpace {n : Type*} [Finite n] :
    CompleteSpace (Matrix n n ℂ) :=
  let _ := Fintype.ofFinite n
  FiniteDimensional.completeSpace ℂ (Matrix n n ℂ)

section ConcreteWitnesses

/-- Concrete `2 × 2` skew-adjoint matrix `!![0, 1; -1, 0]`. -/
def matA : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

/-- Concrete `2 × 2` skew-adjoint diagonal matrix `!![I, 0; 0, -I]`. -/
def matB : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]

/-- Scaled concrete `2 × 2` skew-adjoint matrix `(2 : ℝ) • matB`. -/
noncomputable def matB2 : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℝ) • matB

/-- Concrete `3 × 3` skew-adjoint diagonal matrix `diagonal ![I, 0, 0]`. -/
def matA3 : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![Complex.I, 0, 0]

/-- Concrete `3 × 3` real skew-adjoint tridiagonal matrix. -/
def matB3 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; -1, 0, 1; 0, -1, 0]

theorem matA_def : matA = !![0, 1; -1, 0] := by rw [matA]
theorem matB_def : matB = !![Complex.I, 0; 0, -Complex.I] := by rw [matB]
theorem matB2_def : matB2 = (2 : ℝ) • matB := by rw [matB2]
theorem matA3_def : matA3 = diagonal ![Complex.I, 0, 0] := by rw [matA3]
theorem matB3_def : matB3 = !![0, 1, 0; -1, 0, 1; 0, -1, 0] := by rw [matB3]

theorem matA_mem_skewAdjoint : matA ∈ skewAdjoint (Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [skewAdjoint.mem_iff]; ext i j; fin_cases i <;> fin_cases j <;> simp [matA_def]

theorem matB_mem_skewAdjoint : matB ∈ skewAdjoint (Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [skewAdjoint.mem_iff]; ext i j; fin_cases i <;> fin_cases j <;> simp [matB_def]

theorem matB2_mem_skewAdjoint : matB2 ∈ skewAdjoint (Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [matB2_def]; exact smul_mem_skewAdjoint matB_mem_skewAdjoint

theorem matA3_mem_skewAdjoint : matA3 ∈ skewAdjoint (Matrix (Fin 3) (Fin 3) ℂ) := by
  rw [skewAdjoint.mem_iff]; ext i j; fin_cases i <;> fin_cases j <;> simp [matA3_def]

theorem matB3_mem_skewAdjoint : matB3 ∈ skewAdjoint (Matrix (Fin 3) (Fin 3) ℂ) := by
  rw [skewAdjoint.mem_iff]; ext i j; fin_cases i <;> fin_cases j <;> simp [matB3_def]

end ConcreteWitnesses

section NonVacuity

private theorem mat_comm_val :
    matA * matB - matB * matA = !![0, -2 * Complex.I; -2 * Complex.I, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [matA_def, matB_def] <;> ring

private theorem mat_adPow_A2_B :
    adPow matA 2 matB = !![-4 * Complex.I, 0; 0, 4 * Complex.I] := by
  rw [adPow_succ, adPow_succ, adPow_zero, mat_comm_val]
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [matA_def] <;> ring

private theorem mat_adPow_B1_AB :
    adPow matB 1 (matA * matB - matB * matA) = !![0, 4; -4, 0] := by
  rw [adPow_succ, adPow_zero, mat_comm_val]
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [matB_def] <;> ring

private theorem matB2_comm_val :
    matA * matB2 - matB2 * matA = !![0, -4 * Complex.I; -4 * Complex.I, 0] := by
  rw [matB2_def, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub, mat_comm_val]
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [Complex.real_smul] <;> ring

private theorem matB2_adPow_A2_B :
    adPow matA 2 matB2 = !![-8 * Complex.I, 0; 0, 8 * Complex.I] := by
  rw [matB2_def, adPow_smul_right, mat_adPow_A2_B]
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [Complex.real_smul] <;> ring

private theorem matB2_adPow_B1_AB :
    adPow matB2 1 (matA * matB2 - matB2 * matA) = !![0, 16; -16, 0] := by
  rw [adPow_succ, adPow_zero, matB2_comm_val, matB2_def]
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [matB_def, Complex.real_smul] <;> ring

/-- **Joint non-vacuity on `Matrix (Fin 2) (Fin 2) ℂ`**: nonzero, non-commuting skew-adjoint
matrices `matA, matB2` with non-vanishing iterated commutators jointly satisfy all main BCH,
multi-operator BCH, symmetric BCH (`p = 3`), and Zassenhaus (`q = 4`, positive and negative `t`)
theorem hypotheses. -/
theorem matrix_joint_nonvacuity :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ,
      A ∈ skewAdjoint (Matrix (Fin 2) (Fin 2) ℂ) ∧
      B ∈ skewAdjoint (Matrix (Fin 2) (Fin 2) ℂ) ∧
      A ≠ 0 ∧ B ≠ 0 ∧ A * B ≠ B * A ∧
      adPow A 2 B ≠ 0 ∧ adPow B 1 (A * B - B * A) ≠ 0 ∧
      ‖exp ((1 : ℝ) • A) * exp ((1 : ℝ) • B) - exp (bchTrunc 3 1 A B)‖ ≤
        ∑ j ∈ Finset.Icc (3 + 1) (3 ^ 2 - 1), (1 : ℝ) ^ j * bchBoundCoeff 3 j A B ∧
      bchThreeErr 1 A B ≤ bchThreeB1 1 A B ∧
      bchThreeB1 1 A B ≤ bchThreeB2 1 A B ∧
      ‖exp ((1 / 2 : ℝ) • A) * exp ((1 : ℝ) • B) * exp ((1 / 2 : ℝ) • A) -
          exp (symBchTrunc 3 1 A B)‖ ≤
        ∑ j ∈ Finset.Icc (3 + 2) (3 ^ 2 + 3 - 2), (1 : ℝ) ^ j * symBchBoundCoeff 3 j A B ∧
      ‖exp ((1 : ℝ) • (A + B)) - zassApprox 4 1 A B‖ ≤
        ∑ p ∈ Finset.Icc (4 + 1) (2 * 4 - 1), |(1 : ℝ)| ^ p * zassBoundCoeff 4 p A B ∧
      ‖exp ((1 : ℝ) • A) * exp ((1 : ℝ) • B) - exp (bchTrunc 3 1 A B)‖ ≤
        (∫ s in (0 : ℝ)..1, ‖bchResidual 3 s A B‖) +
          ((1 : ℝ) ^ (3 + 1) / ((3 + 1)! : ℝ)) * ‖adPow A 3 B‖ +
          (1 / (3 ! : ℝ)) *
            ∫ s in (0 : ℝ)..1, ‖adPow (bchTrunc 3 s A B) (3 - 1) (bchTruncDeriv 3 s A B)‖ ∧
      ‖expProd ![A, matB, B] 1 - exp (multiBchTrunc 2 1 ![A, matB, B])‖ ≤
        (∫ s in (0 : ℝ)..1, ‖multiBchResidual 2 s ![A, matB, B]‖) +
          (1 / (2 ! : ℝ)) *
            (∫ s in (0 : ℝ)..1,
              ‖adPow (multiBchTrunc 2 s ![A, matB, B]) (2 - 1)
                (multiBchTruncDeriv 2 s ![A, matB, B])‖) +
          ((1 : ℝ) ^ (2 + 1) / ((2 + 1 : ℕ) : ℝ)) *
            ∑ k ∈ (Finset.Icc 2 3).attach, ∫ σ in (0 : ℝ)..1,
              ‖∑ n ∈ Finset.Icc 1 2, (σ ^ (n - 1) / ((n - 1)! : ℝ)) •
                adPow (![A, matB, B] ⟨k.1 - 1, by have := Finset.mem_Icc.mp k.2; omega⟩) n
                  (multiCPrefix ![A, matB, B] (k.1 - 1)
                    (by have := Finset.mem_Icc.mp k.2; omega) (2 - n))‖ ∧
      ‖exp ((1 / 2 : ℝ) • A) * exp ((1 : ℝ) • B) * exp ((1 / 2 : ℝ) • A) -
          exp (symBchTrunc 3 1 A B)‖ ≤
        (∫ s in (0 : ℝ)..1, ‖multiBchResidual (3 + 1) s (symGen A B)‖) +
          (1 / ((3 + 1)! : ℝ)) * (∫ s in (0 : ℝ)..1,
            ‖adPow (symBchTrunc (3 + 1) s A B) 3 (symBchTruncDeriv (3 + 1) s A B)‖) +
          ((1 : ℝ) ^ (3 + 2) / ((3 + 2 : ℕ) : ℝ)) *
            ((1 / (2 * ((3 + 1)! : ℝ))) * ‖adPow B (3 + 1) A‖ +
              ∫ σ in (0 : ℝ)..1, ‖∑ n ∈ Finset.Icc 1 (3 + 1),
                (σ ^ (n - 1) / ((n - 1)! : ℝ)) •
                  adPow ((1 / 2 : ℝ) • A) n
                    (multiCPrefix (symGen A B) 2 (by decide) (3 + 1 - n))‖) ∧
      ‖exp ((-1 : ℝ) • (A + B)) - zassApprox 4 (-1) A B‖ ≤
        (|(-1 : ℝ)| ^ (4 + 1) / ((4 + 1 : ℕ) : ℝ)) * (∑ n ∈ Finset.Icc 1 (4 - 1),
            (1 / ((n ! : ℝ) * ((4 - n)! : ℝ))) * ‖adPow B (4 - n) (adPow A n B)‖) +
          (|(-1 : ℝ)| ^ (4 + 1) / ((4 + 1)! : ℝ)) * ‖adPow A 4 B‖ +
          ∑ j ∈ Finset.Icc 2 (4 - 1), ∑ d ∈ Finset.Icc j (4 - 1),
            (|(-1 : ℝ)| ^ (j * zassOrder 4 j d + d + 1) /
              (((j * zassOrder 4 j d + d + 1 : ℕ) : ℝ) * ((zassOrder 4 j d)! : ℝ))) *
              ‖adPow (zassC j A B) (zassOrder 4 j d) (zassZ0Coeff 4 (j + 1) d A B)‖ ∧
      bchPhi 3 A B = dynkinBchPhi 3 A B ∧
      ‖exp ((1 : ℝ) • A) * exp ((1 : ℝ) • B) - exp (bchTrunc 3 1 A B)‖ ≤
        (1 : ℝ) ^ (3 + 1) * bchLeadingCoeff 3 A B +
          ∑ j ∈ Finset.Icc (3 + 2) (3 ^ 2 - 1), (1 : ℝ) ^ j * bchBoundCoeff 3 j A B := by
  refine ⟨matA, matB2, matA_mem_skewAdjoint, matB2_mem_skewAdjoint, ?_, ?_, ?_, ?_, ?_,
    bch_polynomial_bound (by decide) matA_mem_skewAdjoint matB2_mem_skewAdjoint zero_le_one,
    bch_three_err_le_B1 matA_mem_skewAdjoint matB2_mem_skewAdjoint zero_le_one,
    bchThreeB1_le_bchThreeB2 matA matB2 zero_le_one,
    sym_bch_polynomial_bound (by decide) rfl matA_mem_skewAdjoint matB2_mem_skewAdjoint zero_le_one,
    zassenhaus_polynomial_bound (by decide) 1 matA_mem_skewAdjoint matB2_mem_skewAdjoint,
    bch_general_bound (m := 3) (by decide) matA_mem_skewAdjoint matB2_mem_skewAdjoint zero_le_one,
    multi_bch_general_bound (N := 3) (A := ![matA, matB, matB2]) (fun i => by
      fin_cases i <;>
        [exact matA_mem_skewAdjoint; exact matB_mem_skewAdjoint; exact matB2_mem_skewAdjoint])
      (m := 2) le_rfl zero_le_one,
    sym_bch_general_bound (p := 3) (by decide) rfl matA_mem_skewAdjoint matB2_mem_skewAdjoint
      zero_le_one,
    zassenhaus_bound (q := 4) (by decide) (-1) matA_mem_skewAdjoint matB2_mem_skewAdjoint,
    bchPhi_eq_dynkinBchPhi (by decide) matA matB2,
    bch_polynomial_bound_with_leading (m := 3) (by decide) matA_mem_skewAdjoint
      matB2_mem_skewAdjoint zero_le_one⟩
  · intro h; have := congrFun (congrFun h 0) 1; simp [matA_def] at this
  · intro h; have := congrFun (congrFun h 0) 0; simp [matB2_def, matB_def] at this
  · intro h; have h0 := sub_eq_zero.mpr h; rw [matB2_comm_val] at h0
    have := congrFun (congrFun h0 0) 1; simp at this
  · intro h; rw [matB2_adPow_A2_B] at h; have := congrFun (congrFun h 0) 0; simp at this
  · intro h; rw [matB2_adPow_B1_AB] at h; have := congrFun (congrFun h 0) 1; norm_num at this

private theorem toEuclideanCLM_mem_skewAdjoint {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M ∈ skewAdjoint (Matrix n n ℂ)) :
    (toEuclideanCLM (n := n) (𝕜 := ℂ) M :
      EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) ∈
      skewAdjoint (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) := by
  rw [skewAdjoint.mem_iff, ContinuousLinearMap.star_eq_adjoint]
  have heq : (toEuclideanCLM (n := n) (𝕜 := ℂ) M).adjoint =
      toEuclideanCLM (n := n) (𝕜 := ℂ) Mᴴ := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star]; rfl
  rw [heq, ← star_eq_conjTranspose, skewAdjoint.mem_iff.mp hM, map_neg]

private theorem hilbert_clm_joint_aux
    (A B C : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
    (hA : A ∈ skewAdjoint (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
    (hB : B ∈ skewAdjoint (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
    (hC : C ∈ skewAdjoint (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) :
    (‖exp ((1 : ℝ) • A) * exp ((1 : ℝ) • B) - exp (bchTrunc 2 1 A B)‖ ≤
      (1 ^ 3 / 6) * ‖adPow A 2 B‖ +
        (1 ^ 3 / 12) * ‖adPow A 2 B + (B * (A * B - B * A) - (A * B - B * A) * B)‖) ∧
    (‖exp ((1 / 2 : ℝ) • A) * exp ((1 : ℝ) • B) * exp ((1 / 2 : ℝ) • A) -
        exp ((1 : ℝ) • (A + B))‖ ≤
      (1 ^ 3 / 24) * ‖adPow A 2 B‖ + (1 ^ 3 / 12) * ‖adPow B 1 (A * B - B * A)‖) ∧
    (‖exp ((1 : ℝ) • (A + B)) - zassApprox 3 1 A B‖ ≤
      ∑ p ∈ Finset.Icc (3 + 1) (2 * 3 - 1), |(1 : ℝ)| ^ p * zassBoundCoeff 3 p A B) ∧
    (‖exp ((1 : ℝ) • A) * exp ((1 : ℝ) • B) - exp (bchTrunc 2 1 A B)‖ ≤
      (∫ s in (0 : ℝ)..1, ‖bchResidual 2 s A B‖) +
        ((1 : ℝ) ^ (2 + 1) / ((2 + 1)! : ℝ)) * ‖adPow A 2 B‖ +
        (1 / (2 ! : ℝ)) *
          ∫ s in (0 : ℝ)..1, ‖adPow (bchTrunc 2 s A B) (2 - 1) (bchTruncDeriv 2 s A B)‖) ∧
    (‖expProd ![A, B, C] 1 - exp (multiBchTrunc 2 1 ![A, B, C])‖ ≤
      (∫ s in (0 : ℝ)..1, ‖multiBchResidual 2 s ![A, B, C]‖) +
        (1 / (2 ! : ℝ)) *
          (∫ s in (0 : ℝ)..1,
            ‖adPow (multiBchTrunc 2 s ![A, B, C]) (2 - 1)
              (multiBchTruncDeriv 2 s ![A, B, C])‖) +
        ((1 : ℝ) ^ (2 + 1) / ((2 + 1 : ℕ) : ℝ)) *
          ∑ k ∈ (Finset.Icc 2 3).attach, ∫ σ in (0 : ℝ)..1,
            ‖∑ n ∈ Finset.Icc 1 2, (σ ^ (n - 1) / ((n - 1)! : ℝ)) •
              adPow (![A, B, C] ⟨k.1 - 1, by have := Finset.mem_Icc.mp k.2; omega⟩) n
                (multiCPrefix ![A, B, C] (k.1 - 1)
                  (by have := Finset.mem_Icc.mp k.2; omega) (2 - n))‖) ∧
    (‖exp ((1 / 2 : ℝ) • A) * exp ((1 : ℝ) • B) * exp ((1 / 2 : ℝ) • A) -
        exp (symBchTrunc 1 1 A B)‖ ≤
      (∫ s in (0 : ℝ)..1, ‖multiBchResidual (1 + 1) s (symGen A B)‖) +
        (1 / ((1 + 1)! : ℝ)) * (∫ s in (0 : ℝ)..1,
          ‖adPow (symBchTrunc (1 + 1) s A B) 1 (symBchTruncDeriv (1 + 1) s A B)‖) +
        ((1 : ℝ) ^ (1 + 2) / ((1 + 2 : ℕ) : ℝ)) *
          ((1 / (2 * ((1 + 1)! : ℝ))) * ‖adPow B (1 + 1) A‖ +
            ∫ σ in (0 : ℝ)..1, ‖∑ n ∈ Finset.Icc 1 (1 + 1),
              (σ ^ (n - 1) / ((n - 1)! : ℝ)) •
                adPow ((1 / 2 : ℝ) • A) n
                  (multiCPrefix (symGen A B) 2 (by decide) (1 + 1 - n))‖)) ∧
    (‖exp ((-1 : ℝ) • (A + B)) - zassApprox 3 (-1) A B‖ ≤
      (|(-1 : ℝ)| ^ (3 + 1) / ((3 + 1 : ℕ) : ℝ)) * (∑ n ∈ Finset.Icc 1 (3 - 1),
          (1 / ((n ! : ℝ) * ((3 - n)! : ℝ))) * ‖adPow B (3 - n) (adPow A n B)‖) +
        (|(-1 : ℝ)| ^ (3 + 1) / ((3 + 1)! : ℝ)) * ‖adPow A 3 B‖ +
        ∑ j ∈ Finset.Icc 2 (3 - 1), ∑ d ∈ Finset.Icc j (3 - 1),
          (|(-1 : ℝ)| ^ (j * zassOrder 3 j d + d + 1) /
            (((j * zassOrder 3 j d + d + 1 : ℕ) : ℝ) * ((zassOrder 3 j d)! : ℝ))) *
            ‖adPow (zassC j A B) (zassOrder 3 j d) (zassZ0Coeff 3 (j + 1) d A B)‖) :=
  ⟨bch_bound_two_sharp hA hB zero_le_one,
   sym_bch_strang_bound hA hB zero_le_one,
   zassenhaus_polynomial_bound (by decide) 1 hA hB,
   bch_general_bound (m := 2) le_rfl hA hB zero_le_one,
   multi_bch_general_bound (N := 3) (A := ![A, B, C])
     (fun i => by fin_cases i <;> [exact hA; exact hB; exact hC]) (m := 2) le_rfl zero_le_one,
   sym_bch_general_bound (p := 1) le_rfl rfl hA hB zero_le_one,
   zassenhaus_bound (q := 3) (by decide) (-1) hA hB⟩

/-- **Joint non-vacuity on bounded Hilbert-space operators
`EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)`**: explicit nonzero, non-commuting
skew-adjoint operators jointly instantiate the main BCH, multi-operator BCH, symmetric BCH, and
Zassenhaus bounds. -/
theorem hilbert_clm_joint_nonvacuity :
    ∃ A B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      A ∈ skewAdjoint (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∧
      B ∈ skewAdjoint (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∧
      A ≠ 0 ∧ B ≠ 0 ∧ A * B ≠ B * A ∧
      ‖exp ((1 : ℝ) • A) * exp ((1 : ℝ) • B) - exp (bchTrunc 2 1 A B)‖ ≤
        (1 ^ 3 / 6) * ‖adPow A 2 B‖ +
          (1 ^ 3 / 12) * ‖adPow A 2 B + (B * (A * B - B * A) - (A * B - B * A) * B)‖ ∧
      ‖exp ((1 / 2 : ℝ) • A) * exp ((1 : ℝ) • B) * exp ((1 / 2 : ℝ) • A) -
          exp ((1 : ℝ) • (A + B))‖ ≤
        (1 ^ 3 / 24) * ‖adPow A 2 B‖ + (1 ^ 3 / 12) * ‖adPow B 1 (A * B - B * A)‖ ∧
      ‖exp ((1 : ℝ) • (A + B)) - zassApprox 3 1 A B‖ ≤
        ∑ p ∈ Finset.Icc (3 + 1) (2 * 3 - 1), |(1 : ℝ)| ^ p * zassBoundCoeff 3 p A B ∧
      ‖exp ((1 : ℝ) • A) * exp ((1 : ℝ) • B) - exp (bchTrunc 2 1 A B)‖ ≤
        (∫ s in (0 : ℝ)..1, ‖bchResidual 2 s A B‖) +
          ((1 : ℝ) ^ (2 + 1) / ((2 + 1)! : ℝ)) * ‖adPow A 2 B‖ +
          (1 / (2 ! : ℝ)) *
            ∫ s in (0 : ℝ)..1, ‖adPow (bchTrunc 2 s A B) (2 - 1) (bchTruncDeriv 2 s A B)‖ ∧
      ‖expProd ![A, B, toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) matB2] 1 -
          exp (multiBchTrunc 2 1 ![A, B, toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) matB2])‖ ≤
        (∫ s in (0 : ℝ)..1,
          ‖multiBchResidual 2 s ![A, B, toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) matB2]‖) +
          (1 / (2 ! : ℝ)) *
            (∫ s in (0 : ℝ)..1,
              ‖adPow (multiBchTrunc 2 s ![A, B, toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) matB2])
                (2 - 1)
                (multiBchTruncDeriv 2 s
                  ![A, B, toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) matB2])‖) +
          ((1 : ℝ) ^ (2 + 1) / ((2 + 1 : ℕ) : ℝ)) *
            ∑ k ∈ (Finset.Icc 2 3).attach, ∫ σ in (0 : ℝ)..1,
              ‖∑ n ∈ Finset.Icc 1 2, (σ ^ (n - 1) / ((n - 1)! : ℝ)) •
                adPow (![A, B, toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) matB2]
                  ⟨k.1 - 1, by have := Finset.mem_Icc.mp k.2; omega⟩) n
                  (multiCPrefix ![A, B, toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) matB2] (k.1 - 1)
                    (by have := Finset.mem_Icc.mp k.2; omega) (2 - n))‖ ∧
      ‖exp ((1 / 2 : ℝ) • A) * exp ((1 : ℝ) • B) * exp ((1 / 2 : ℝ) • A) -
          exp (symBchTrunc 1 1 A B)‖ ≤
        (∫ s in (0 : ℝ)..1, ‖multiBchResidual (1 + 1) s (symGen A B)‖) +
          (1 / ((1 + 1)! : ℝ)) * (∫ s in (0 : ℝ)..1,
            ‖adPow (symBchTrunc (1 + 1) s A B) 1 (symBchTruncDeriv (1 + 1) s A B)‖) +
          ((1 : ℝ) ^ (1 + 2) / ((1 + 2 : ℕ) : ℝ)) *
            ((1 / (2 * ((1 + 1)! : ℝ))) * ‖adPow B (1 + 1) A‖ +
              ∫ σ in (0 : ℝ)..1, ‖∑ n ∈ Finset.Icc 1 (1 + 1),
                (σ ^ (n - 1) / ((n - 1)! : ℝ)) •
                  adPow ((1 / 2 : ℝ) • A) n
                    (multiCPrefix (symGen A B) 2 (by decide) (1 + 1 - n))‖) ∧
      ‖exp ((-1 : ℝ) • (A + B)) - zassApprox 3 (-1) A B‖ ≤
        (|(-1 : ℝ)| ^ (3 + 1) / ((3 + 1 : ℕ) : ℝ)) * (∑ n ∈ Finset.Icc 1 (3 - 1),
            (1 / ((n ! : ℝ) * ((3 - n)! : ℝ))) * ‖adPow B (3 - n) (adPow A n B)‖) +
          (|(-1 : ℝ)| ^ (3 + 1) / ((3 + 1)! : ℝ)) * ‖adPow A 3 B‖ +
          ∑ j ∈ Finset.Icc 2 (3 - 1), ∑ d ∈ Finset.Icc j (3 - 1),
            (|(-1 : ℝ)| ^ (j * zassOrder 3 j d + d + 1) /
              (((j * zassOrder 3 j d + d + 1 : ℕ) : ℝ) * ((zassOrder 3 j d)! : ℝ))) *
              ‖adPow (zassC j A B) (zassOrder 3 j d) (zassZ0Coeff 3 (j + 1) d A B)‖ := by
  let toCLM := toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := hilbert_clm_joint_aux (toCLM matA)
    (toCLM matB) (toCLM matB2) (toEuclideanCLM_mem_skewAdjoint matA_mem_skewAdjoint)
    (toEuclideanCLM_mem_skewAdjoint matB_mem_skewAdjoint)
    (toEuclideanCLM_mem_skewAdjoint matB2_mem_skewAdjoint)
  refine ⟨toCLM matA, toCLM matB, toEuclideanCLM_mem_skewAdjoint matA_mem_skewAdjoint,
    toEuclideanCLM_mem_skewAdjoint matB_mem_skewAdjoint, ?_, ?_, ?_,
    hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩
  · intro h; apply (show matA ≠ 0 from fun h0 => by
      have := congrFun (congrFun h0 0) 1; simp [matA_def] at this)
    exact toCLM.injective (h.trans (map_zero toCLM).symm)
  · intro h; apply (show matB ≠ 0 from fun h0 => by
      have := congrFun (congrFun h0 0) 0; simp [matB_def] at this)
    exact toCLM.injective (h.trans (map_zero toCLM).symm)
  · intro h; rw [← map_mul, ← map_mul] at h
    have heq := sub_eq_zero.mpr (toCLM.injective h); rw [mat_comm_val] at heq
    have := congrFun (congrFun heq 0) 1; simp at this

/-- **Arbitrary complex Hilbert-space operator instantiation**: for any complex Hilbert space `H`,
any skew-adjoint bounded linear operators `A, B : H →L[ℂ] H`, and any `0 ≤ t`, Mathlib's global
C⋆-algebra instances directly instantiate the general BCH (`m = 2`), polynomial BCH (`m = 3`),
three-operator BCH (`N = 3, m = 2`), symmetric BCH (`p = 3`), and signed-time Zassenhaus
(`q = 3`, at `-t`) error bounds. -/
theorem hilbert_space_clm_bounds {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A B : H →L[ℂ] H}
    (hA : A ∈ skewAdjoint (H →L[ℂ] H)) (hB : B ∈ skewAdjoint (H →L[ℂ] H))
    {t : ℝ} (ht : 0 ≤ t) :
    ‖exp (t • A) * exp (t • B) - exp (bchTrunc 2 t A B)‖ ≤
      (∫ s in (0 : ℝ)..t, ‖bchResidual 2 s A B‖) +
        (t ^ (2 + 1) / ((2 + 1)! : ℝ)) * ‖adPow A 2 B‖ +
        (1 / (2 ! : ℝ)) *
          ∫ s in (0 : ℝ)..t, ‖adPow (bchTrunc 2 s A B) (2 - 1) (bchTruncDeriv 2 s A B)‖ ∧
    ‖exp (t • A) * exp (t • B) - exp (bchTrunc 3 t A B)‖ ≤
      ∑ j ∈ Finset.Icc (3 + 1) (3 ^ 2 - 1), t ^ j * bchBoundCoeff 3 j A B ∧
    ‖expProd ![A, B, A + B] t - exp (multiBchTrunc 2 t ![A, B, A + B])‖ ≤
      (∫ s in (0 : ℝ)..t, ‖multiBchResidual 2 s ![A, B, A + B]‖) +
        (1 / (2 ! : ℝ)) *
          (∫ s in (0 : ℝ)..t,
            ‖adPow (multiBchTrunc 2 s ![A, B, A + B]) (2 - 1)
              (multiBchTruncDeriv 2 s ![A, B, A + B])‖) +
        (t ^ (2 + 1) / ((2 + 1 : ℕ) : ℝ)) * ∑ k ∈ (Finset.Icc 2 3).attach, ∫ σ in (0 : ℝ)..1,
          ‖∑ n ∈ Finset.Icc 1 2, (σ ^ (n - 1) / ((n - 1)! : ℝ)) •
            adPow (![A, B, A + B] ⟨k.1 - 1, by have := Finset.mem_Icc.mp k.2; omega⟩) n
              (multiCPrefix ![A, B, A + B] (k.1 - 1)
                (by have := Finset.mem_Icc.mp k.2; omega) (2 - n))‖ ∧
    ‖exp ((t / 2) • A) * exp (t • B) * exp ((t / 2) • A) - exp (symBchTrunc 3 t A B)‖ ≤
      (∫ s in (0 : ℝ)..t, ‖multiBchResidual (3 + 1) s (symGen A B)‖) +
        (1 / ((3 + 1)! : ℝ)) * (∫ s in (0 : ℝ)..t,
          ‖adPow (symBchTrunc (3 + 1) s A B) 3 (symBchTruncDeriv (3 + 1) s A B)‖) +
        (t ^ (3 + 2) / ((3 + 2 : ℕ) : ℝ)) *
          ((1 / (2 * ((3 + 1)! : ℝ))) * ‖adPow B (3 + 1) A‖ +
            ∫ σ in (0 : ℝ)..1, ‖∑ n ∈ Finset.Icc 1 (3 + 1),
              (σ ^ (n - 1) / ((n - 1)! : ℝ)) •
                adPow ((1 / 2 : ℝ) • A) n
                  (multiCPrefix (symGen A B) 2 (by decide) (3 + 1 - n))‖) ∧
    ‖exp ((-t) • (A + B)) - zassApprox 3 (-t) A B‖ ≤
      (|-t| ^ (3 + 1) / ((3 + 1 : ℕ) : ℝ)) * (∑ n ∈ Finset.Icc 1 (3 - 1),
          (1 / ((n ! : ℝ) * ((3 - n)! : ℝ))) * ‖adPow B (3 - n) (adPow A n B)‖) +
        (|-t| ^ (3 + 1) / ((3 + 1)! : ℝ)) * ‖adPow A 3 B‖ +
        ∑ j ∈ Finset.Icc 2 (3 - 1), ∑ d ∈ Finset.Icc j (3 - 1),
          (|-t| ^ (j * zassOrder 3 j d + d + 1) /
            (((j * zassOrder 3 j d + d + 1 : ℕ) : ℝ) * ((zassOrder 3 j d)! : ℝ))) *
            ‖adPow (zassC j A B) (zassOrder 3 j d) (zassZ0Coeff 3 (j + 1) d A B)‖ ∧
    bchPhi 3 A B = dynkinBchPhi 3 A B ∧
    ‖exp (t • A) * exp (t • B) - exp (bchTrunc 3 t A B)‖ ≤
      t ^ (3 + 1) * bchLeadingCoeff 3 A B +
        ∑ j ∈ Finset.Icc (3 + 2) (3 ^ 2 - 1), t ^ j * bchBoundCoeff 3 j A B :=
  ⟨bch_general_bound (m := 2) le_rfl hA hB ht,
   bch_polynomial_bound (m := 3) (by decide) hA hB ht,
   multi_bch_general_bound (N := 3) (A := ![A, B, A + B])
     (fun i => by fin_cases i <;> [exact hA; exact hB; exact add_mem hA hB]) (m := 2) le_rfl ht,
   sym_bch_general_bound (p := 3) (by decide) rfl hA hB ht,
   zassenhaus_bound (q := 3) (by decide) (-t) hA hB,
   bchPhi_eq_dynkinBchPhi (by decide) A B,
   bch_polynomial_bound_with_leading (m := 3) (by decide) hA hB ht⟩

end NonVacuity

section ErrataCounterexamples

private theorem matrix_norm_sq_of_star_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {M : Matrix n n ℂ} {c : ℝ} (hc : 0 ≤ c) (hM : Mᴴ * M = c • (1 : Matrix n n ℂ)) :
    ‖M‖ = Real.sqrt c := by
  have hsq : ‖M‖ * ‖M‖ = c := by
    calc ‖M‖ * ‖M‖ = ‖Mᴴ * M‖ := (l2_opNorm_conjTranspose_mul_self M).symm
      _ = ‖c • (1 : Matrix n n ℂ)‖ := by rw [hM]
      _ = ‖c‖ * ‖(1 : Matrix n n ℂ)‖ := norm_smul c 1
      _ = c := by rw [Real.norm_of_nonneg hc, norm_one, mul_one]
  exact ((Real.sqrt_eq_iff_mul_self_eq hc (norm_nonneg M)).mpr hsq.symm).symm

/-- **Erratum 1 (`BBCHZ.tex:322`)**: replacing `1 / (n - 1)!` by
`1 / (n - 1)` fails at `n = 4` for `matA, matB` since `adPow matA 3 matB ≠ 0`, making
`(1 / 3) ad_A^3 B` disagree with `(1 / 6) ad_A^3 B = 4 Φ_4 + [Φ_1, Φ_3] + (1/6)[Φ_1,[Φ_1,Φ_2]]`. -/
theorem erratum_cons_terms_four :
    (1 / 3 : ℝ) • adPow matA 3 matB ≠
      (4 : ℝ) • bchPhi 4 matA matB +
        (bchPhi 1 matA matB * bchPhi 3 matA matB - bchPhi 3 matA matB * bchPhi 1 matA matB) +
        (1 / 6 : ℝ) • adPow (bchPhi 1 matA matB) 2 (bchPhi 2 matA matB) := by
  have hid : (1 / 6 : ℝ) • adPow matA 3 matB =
      (4 : ℝ) • bchPhi 4 matA matB +
        (bchPhi 1 matA matB * bchPhi 3 matA matB - bchPhi 3 matA matB * bchPhi 1 matA matB) +
        (1 / 6 : ℝ) • adPow (bchPhi 1 matA matB) 2 (bchPhi 2 matA matB) := by
    rw [bchPhi_one, bchPhi_two, bchPhi_three, bchPhi_four]
    simp only [adPow_succ, adPow_zero, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_add,
      add_mul, mul_sub, sub_mul, mul_assoc]; module
  rw [← hid]; intro h
  have hdiff := congrArg (fun X => X - (1 / 6 : ℝ) • adPow matA 3 matB) h
  rw [← sub_smul, sub_self, (show (1 / 3 : ℝ) - 1 / 6 = 1 / 6 by norm_num)] at hdiff
  have had3 : adPow matA 3 matB = !![0, 8 * Complex.I; 8 * Complex.I, 0] := by
    rw [adPow_succ, mat_adPow_A2_B]
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [matA_def] <;> ring
  have hval := congrFun (congrFun hdiff 0) 1
  rw [had3] at hval; simp at hval

/-- **Erratum 2 (`BBCHZ.tex:478`)**: omitting the leading `-` sign in
`\mathcal{R}^{[m]}(s) = ∑ r_j s^j` fails at `m = 3, s = 1` on `(matA, matB)` since
`bchResidual 3 1 matA matB = -(r_3 + r_4)` and `r_3 + r_4 ≠ 0`. -/
theorem erratum_exp_R_sign :
    bchResidual 3 1 matA matB ≠
      ∑ j ∈ Finset.Icc 3 ((3 - 1) * 3 - 2), (1 : ℝ) ^ j • bchCoeffR 3 j matA matB := by
  rw [bchResidual_eq_neg_sum_bchCoeffR (m := 3) (by decide) 1 matA matB]; intro h
  have h2 : (2 : ℝ) •
      (∑ j ∈ Finset.Icc 3 ((3 - 1) * 3 - 2), (1 : ℝ) ^ j • bchCoeffR 3 j matA matB) = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr h.symm
  have hsum :
      (∑ j ∈ Finset.Icc 3 ((3 - 1) * 3 - 2), (1 : ℝ) ^ j • bchCoeffR 3 j matA matB) = 0 :=
    (smul_eq_zero.mp h2).resolve_left (by norm_num)
  rw [show Finset.Icc 3 ((3 - 1) * 3 - 2) = {3, 4} by decide, Finset.sum_pair (by decide)] at hsum
  simp only [one_pow, one_smul] at hsum
  rw [bchCoeffR_three_three, bchCoeffR_three_four] at hsum
  have hr : (1 / 12 : ℝ) • (adPow matA 3 matB - adPow matB 2 (matA * matB - matB * matA)) +
      (1 / 48 : ℝ) • (adPow (matA * matB - matB * matA) 1 (adPow matA 2 matB) -
        adPow (matA * matB - matB * matA) 1 (adPow matB 1 (matA * matB - matB * matA))) =
      !![-(1 / 3 : ℝ) * Complex.I, (1 / 3 : ℝ); -(1 / 3 : ℝ), (1 / 3 : ℝ) * Complex.I] := by
    rw [adPow_succ, mat_adPow_A2_B, adPow_succ, mat_adPow_B1_AB, mat_comm_val]
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [matA_def, matB_def, Complex.real_smul] <;> ring
  rw [hr] at hsum; have h00 := congrFun (congrFun hsum 0) 0; simp at h00

private theorem matB2_r3_val :
    bchCoeffR 3 3 matA matB2 = !![0, -4 * Complex.I; -4 * Complex.I, 0] := by
  rw [bchCoeffR_three_three, adPow_succ, matB2_adPow_A2_B, adPow_succ, matB2_adPow_B1_AB]
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [matA_def, matB2_def, matB_def, Complex.real_smul] <;> ring

private theorem matB2_r4_val :
    bchCoeffR 3 4 matA matB2 =
      !![-(8 / 3 : ℝ) * Complex.I, (4 / 3 : ℝ); -(4 / 3 : ℝ), (8 / 3 : ℝ) * Complex.I] := by
  rw [bchCoeffR_three_four, matB2_adPow_A2_B, matB2_adPow_B1_AB, matB2_comm_val]
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [Complex.real_smul] <;> ring

private theorem matB2_residual_norm (s : ℝ) (hs : 0 ≤ s) :
    ‖bchResidual 3 s matA matB2‖ = s ^ 3 * Real.sqrt (16 + (80 / 9 : ℝ) * s ^ 2) := by
  rw [bchResidual_eq_neg_sum_bchCoeffR (m := 3) (by decide) s matA matB2, norm_neg,
    show Finset.Icc 3 ((3 - 1) * 3 - 2) = {3, 4} by decide, Finset.sum_pair (by decide)]
  set M := s ^ 3 • bchCoeffR 3 3 matA matB2 + s ^ 4 • bchCoeffR 3 4 matA matB2
  have hM : Mᴴ * M = (16 * s ^ 6 + (80 / 9 : ℝ) * s ^ 8) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    dsimp [M]; rw [matB2_r3_val, matB2_r4_val]
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Complex.real_smul,
        map_ofNat] <;>
      simp only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im] <;> ring
  have hnorm := matrix_norm_sq_of_star_mul_self (by positivity) hM
  rw [show 16 * s ^ 6 + (80 / 9 : ℝ) * s ^ 8 = (s ^ 3) ^ 2 * (16 + (80 / 9 : ℝ) * s ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg hs 3)] at hnorm
  exact hnorm

/-- **Erratum 3 (`BBCHZ.tex:498-504`, `\label{ref_b}` derivation step)**: replacing
`∫_0^t ‖\mathcal{R}^{[m]}(s)‖ ds` from Theorem 1 by `‖∫_0^t \mathcal{R}^{[m]}(s) ds‖` goes in the
reverse direction of the triangle inequality and strictly decreases the bound on `(matA, matB2)`. -/
theorem erratum_ref_b_integral_norm_step :
    ‖(1 / 4 : ℝ) • bchCoeffR 3 3 matA matB2 + (1 / 5 : ℝ) • bchCoeffR 3 4 matA matB2‖ <
      ∫ s in (0 : ℝ)..1, ‖bchResidual 3 s matA matB2‖ := by
  let lhsM := (1 / 4 : ℝ) • bchCoeffR 3 3 matA matB2 + (1 / 5 : ℝ) • bchCoeffR 3 4 matA matB2
  have hL : lhsMᴴ * lhsM = (61 / 45 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    dsimp [lhsM]; rw [matB2_r3_val, matB2_r4_val]
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Complex.real_smul,
        map_ofNat] <;> ring
  have hnormL : ‖lhsM‖ = Real.sqrt (61 / 45 : ℝ) := matrix_norm_sq_of_star_mul_self (by norm_num) hL
  let g : ℝ → ℝ := fun s =>
    (4 * s ^ 3 + (16 / 9 : ℝ) * s ^ 4) / Real.sqrt (61 / 45 : ℝ)
  let h : ℝ → ℝ := fun s => s ^ 3 * Real.sqrt (16 + (80 / 9 : ℝ) * s ^ 2)
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hh_cont : Continuous h := by dsimp [h]; fun_prop
  have hle : ∀ s ∈ Set.Ioc (0 : ℝ) 1, g s ≤ h s := fun s hs => by
    dsimp [g, h]; rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have hcs : (4 * s ^ 3 + (16 / 9 : ℝ) * s ^ 4) ^ 2 ≤
        (s ^ 3 * Real.sqrt (16 + (80 / 9 : ℝ) * s ^ 2) * Real.sqrt (61 / 45 : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]
      have hsq : (s ^ 3) ^ 2 * (16 + (80 / 9 : ℝ) * s ^ 2) * (61 / 45 : ℝ) -
          (4 * s ^ 3 + (16 / 9 : ℝ) * s ^ 4) ^ 2 =
          (16 / 45 : ℝ) * (s ^ 3 * (5 * s - 4)) ^ 2 := by ring
      linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 16 / 45) (sq_nonneg (s ^ 3 * (5 * s - 4)))]
    exact le_of_sq_le_sq hcs (mul_nonneg (mul_nonneg (pow_nonneg hs.1.le 3)
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  have hlt_pt : g (1 / 2) < h (1 / 2) := by
    dsimp [g, h]; rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have hsq : (4 * (1 / 2 : ℝ) ^ 3 + (16 / 9 : ℝ) * (1 / 2 : ℝ) ^ 4) ^ 2 <
        ((1 / 2 : ℝ) ^ 3 * Real.sqrt (16 + (80 / 9 : ℝ) * (1 / 2) ^ 2) *
          Real.sqrt (61 / 45 : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
    have hlt := sq_lt_sq.mp hsq
    rwa [abs_of_pos (by positivity), abs_of_pos (by positivity)] at hlt
  have hint_strict : (∫ s in (0 : ℝ)..1, g s) < ∫ s in (0 : ℝ)..1, h s :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
      hg_cont.continuousOn hh_cont.continuousOn hle ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hlt_pt⟩
  have hint_g : (∫ s in (0 : ℝ)..1, g s) = Real.sqrt (61 / 45 : ℝ) := by
    let G : ℝ → ℝ := fun s => (s ^ 4 + (16 / 45 : ℝ) * s ^ 5) / Real.sqrt (61 / 45 : ℝ)
    have hG : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G (g s) s := fun s _ => by
      have hd := (((hasDerivAt_pow 4 s).add
        ((hasDerivAt_pow 5 s).const_mul (16 / 45 : ℝ))).div_const (Real.sqrt (61 / 45 : ℝ)))
      exact hd.congr_deriv (by dsimp [g]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hg_cont.intervalIntegrable 0 1)]
    dsimp [G]
    simp only [one_pow, mul_one, zero_pow (by decide : 4 ≠ 0), zero_pow (by decide : 5 ≠ 0),
      mul_zero, add_zero, zero_div, sub_zero]
    rw [div_eq_iff (ne_of_gt (Real.sqrt_pos.mpr (by norm_num))), Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hint_eq : (∫ s in (0 : ℝ)..1, h s) = ∫ s in (0 : ℝ)..1, ‖bchResidual 3 s matA matB2‖ :=
    intervalIntegral.integral_congr fun s hs => by
      rw [Set.uIcc_of_le zero_le_one] at hs; exact (matB2_residual_norm s hs.1).symm
  rw [hnormL, ← hint_g, ← hint_eq]; exact hint_strict

/-- **Erratum 4 (`BBCHZ.tex:721`)**: the printed expression
`∑_{j=1}^{p+1} t^j W_p(A, B)` disagrees with `W^{[p]}(tA, tB)` at `p = 3, t = 1` on
`(matA, matB)`. -/
theorem erratum_def_W_index :
    (∑ j ∈ Finset.Icc 1 (3 + 1), (1 : ℝ) ^ j • symBchW 3 matA matB) ≠
      symBchTrunc 3 1 matA matB := by
  rw [symBchTrunc_apply, show Finset.Icc 1 (3 + 1) = {1, 2, 3, 4} by decide,
    show Finset.Icc 1 3 = {1, 2, 3} by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide), symBchW_one, symBchW_two, symBchW_three, mat_adPow_A2_B,
    mat_adPow_B1_AB]
  simp only [one_pow, one_smul, smul_zero, zero_add]
  intro h
  have hval := congrFun (congrFun h 0) 1
  simp [matA_def, matB_def, Complex.real_smul] at hval; norm_num at hval

/-- **Erratum 5 (`BBCHZ.tex:756`, Theorem 3 `\label{th:sym}`)**: using `A_1 = A_3 = A` instead of
`A_1 = A_3 = (1 / 2) • A` in Theorem 3 yields a nonzero constant term `A ≠ 0` in the residual
`\mathcal{R}^{[p+1]}(0)`, contradicting `\mathcal{R}^{[2]}(s) = 0` (`BBCHZ.tex:728`). -/
theorem erratum_thm3_residual_at_zero :
    multiC ![matA, matB, matA] 0 - symBchTruncDeriv 2 0 matA matB = matA ∧ matA ≠ 0 ∧
      multiBchResidual 2 0 (symGen matA matB) = 0 := by
  refine ⟨?_, ?_, by rw [multiBchResidual_two]⟩
  · rw [multiC_zero_deg, Fin.sum_univ_three, symBchTruncDeriv_two]
    change matA + matB + matA - (matA + matB) = matA
    abel
  · intro h; have := congrFun (congrFun h 0) 1; simp [matA_def] at this

/-- **Erratum 6 (`BBCHZ.tex:804`, Algorithm 1 Step 3)**: restricting the recursive stage range
to `n ≥ 5` leaves `f_{2, 4}` undefined, whereas Step 4 (`BBCHZ.tex:811`) requires `f_{2, 4}` to
compute `C_5 = (1 / 5) f_{2, 4}` and `f_{2, 4}(matA, matB) ≠ 0`. -/
theorem erratum_alg_zass_step3_range :
    zassC 5 matA matB = (1 / 5 : ℝ) • zassF 2 4 matA matB ∧
      zassF 2 4 matA matB ≠ 0 ∧ (0 : Matrix (Fin 2) (Fin 2) ℂ) ≠ zassC 5 matA matB := by
  have hc5 : zassC 5 matA matB = (1 / 5 : ℝ) • zassF 2 4 matA matB := by
    simpa using zassC_of_five_le (n := 5) (by decide) matA matB
  have hf24 : zassF 2 4 matA matB =
      !![((26 / 3 : ℝ) : ℂ) * Complex.I, -((4 / 3 : ℝ) : ℂ);
        ((4 / 3 : ℝ) : ℂ), -((26 / 3 : ℝ) : ℂ) * Complex.I] := by
    rw [zassF_rec (m := 2) (k := 4) (by decide), show 4 / 2 = 2 by decide,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.reduceSub, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Nat.mul_zero,
      Nat.sub_zero, one_smul, adPow_zero, pow_one, Nat.factorial_one, mul_one,
      one_div, zassC_two, zassF_one, mat_comm_val]
    rw [show Finset.Icc 1 4 = {1, 2, 3, 4} by decide, show Finset.Icc 1 2 = {1, 2} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have had1 : adPow matA 1 matB = !![0, -2 * Complex.I; -2 * Complex.I, 0] := by
      rw [adPow_succ, adPow_zero, mat_comm_val]
    have had2 : adPow matA 2 matB = !![-4 * Complex.I, 0; 0, 4 * Complex.I] := mat_adPow_A2_B
    have had3 : adPow matA 3 matB = !![0, 8 * Complex.I; 8 * Complex.I, 0] := by
      rw [adPow_succ, mat_adPow_A2_B]
      ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [matA_def] <;> ring
    have had4 : adPow matA 4 matB = !![16 * Complex.I, 0; 0, -16 * Complex.I] := by
      rw [adPow_succ, had3]
      ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [matA_def] <;> ring
    rw [had1, had2, had3, had4]
    simp only [Nat.reduceSub, Nat.factorial, Nat.cast_one,
      adPow_succ, adPow_zero, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [matB_def, Complex.real_smul] <;> norm_num
  have hne : zassF 2 4 matA matB ≠ 0 := by
    intro h; rw [hf24] at h
    have h01 := congrFun (congrFun h 0) 1
    simp at h01
  refine ⟨hc5, hne, fun h0 => hne ?_⟩
  rw [hc5] at h0; simpa [smul_smul] using congrArg ((5 : ℝ) • ·) h0.symm

/-- **Erratum 7a (`BBCHZ.tex:825, 868`, Problem 2 signed `t` at `q = 2`)**: Problem 2 specifies
`t ∈ ℝ`, but omitting `|t|` on `t^3` at `t = -1` makes the printed `q = 2` upper bound negative
while the norm error on `(matA, matB)` is nonnegative. -/
theorem erratum_zassenhaus_negative_t_two :
    ((-1 : ℝ) ^ 3 / 3) * ‖adPow matB 1 (matA * matB - matB * matA)‖ +
        ((-1 : ℝ) ^ 3 / 6) * ‖adPow matA 2 matB‖ < 0 ∧
      0 ≤ ‖exp ((-1 : ℝ) • (matA + matB)) - zassApprox 2 (-1) matA matB‖ := by
  refine ⟨?_, norm_nonneg _⟩
  have h1 : 0 < ‖adPow matB 1 (matA * matB - matB * matA)‖ := norm_pos_iff.mpr fun h => by
    rw [mat_adPow_B1_AB] at h
    have h01 := congrFun (congrFun h 0) 1; norm_num at h01
  have h2 : 0 ≤ ‖adPow matA 2 matB‖ := norm_nonneg _
  nlinarith

/-- **Erratum 7b (`BBCHZ.tex:825, 936-937`, Problem 2 signed `t` at `q = 3`)**: omitting `|t|` on
`t^5` at `t = -10` makes the printed `q = 3` Zassenhaus upper bound negative while the norm error
on `(matA, matB)` is nonnegative. -/
theorem erratum_zassenhaus_negative_t_three :
    ((-10 : ℝ) ^ 4 / 8) * ‖adPow matB 2 (matA * matB - matB * matA)‖ +
        ((-10 : ℝ) ^ 4 / 8) * ‖matB * adPow matA 2 matB - adPow matA 2 matB * matB‖ +
        ((-10 : ℝ) ^ 4 / 24) * ‖adPow matA 3 matB‖ +
        (3 / 5 : ℝ) * (-10 : ℝ) ^ 5 *
          ‖zassC 2 matA matB * zassC 3 matA matB - zassC 3 matA matB * zassC 2 matA matB‖ < 0 ∧
      0 ≤ ‖exp ((-10 : ℝ) • (matA + matB)) - zassApprox 3 (-10) matA matB‖ := by
  refine ⟨?_, norm_nonneg _⟩
  have hb2 : adPow matB 2 (matA * matB - matB * matA) = !![0, 8 * Complex.I; 8 * Complex.I, 0] := by
    rw [adPow_succ, mat_adPow_B1_AB]
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [matB_def] <;> ring
  have hnb2 : ‖adPow matB 2 (matA * matB - matB * matA)‖ = 8 := by
    refine (matrix_norm_sq_of_star_mul_self (c := (8 : ℝ) ^ 2) (by norm_num) ?_).trans
      (Real.sqrt_sq (by norm_num))
    rw [hb2]; ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;> norm_num
  have hbaab : matB * adPow matA 2 matB - adPow matA 2 matB * matB = 0 := by
    rw [mat_adPow_A2_B]; ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [matB_def]
  have ha3b : adPow matA 3 matB = !![0, 8 * Complex.I; 8 * Complex.I, 0] := by
    rw [adPow_succ, mat_adPow_A2_B]
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [matA_def] <;> ring
  have hna3b : ‖adPow matA 3 matB‖ = 8 := by
    refine (matrix_norm_sq_of_star_mul_self (c := (8 : ℝ) ^ 2) (by norm_num) ?_).trans
      (Real.sqrt_sq (by norm_num))
    rw [ha3b]; ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;> norm_num
  have hc23 : zassC 2 matA matB * zassC 3 matA matB - zassC 3 matA matB * zassC 2 matA matB =
      !![-(8 / 3 : ℝ) * Complex.I, -((4 / 3 : ℝ) : ℂ);
        ((4 / 3 : ℝ) : ℂ), (8 / 3 : ℝ) * Complex.I] := by
    rw [zassC_two, zassC_three, mat_comm_val]
    have haab : matA * !![0, -2 * Complex.I; -2 * Complex.I, 0] -
        !![0, -2 * Complex.I; -2 * Complex.I, 0] * matA =
        !![-4 * Complex.I, 0; 0, 4 * Complex.I] := by
      simpa [adPow_succ, adPow_zero, mat_comm_val] using mat_adPow_A2_B
    have hbab : matB * !![0, -2 * Complex.I; -2 * Complex.I, 0] -
        !![0, -2 * Complex.I; -2 * Complex.I, 0] * matB = !![0, 4; -4, 0] := by
      simpa [adPow_succ, adPow_zero, mat_comm_val] using mat_adPow_B1_AB
    rw [haab, hbab]; ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [Complex.real_smul] <;> norm_num
  have hnc23 : ‖zassC 2 matA matB * zassC 3 matA matB - zassC 3 matA matB * zassC 2 matA matB‖ =
      Real.sqrt (80 / 9 : ℝ) := by
    refine matrix_norm_sq_of_star_mul_self (c := (80 / 9 : ℝ)) (by norm_num) ?_
    rw [hc23]; ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, map_ofNat] <;>
      norm_num
  rw [hnb2, hbaab, norm_zero, hna3b, hnc23]
  have hsq : (1 : ℝ) < Real.sqrt (80 / 9 : ℝ) := Real.lt_sqrt_of_sq_lt (by norm_num)
  nlinarith

/-- Printed `M_{1,0}(t)` expression from `\label{expre_M1}` (`BBCHZ.tex:880`) using `\ad_B^j`
instead of `\ad_{-B}^j`. -/
noncomputable def zassM10PrintedSign {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (q : ℕ) (t : ℝ) (A B : 𝒜) : 𝒜 :=
  ∑ n ∈ Finset.Icc 1 (q - 1), t ^ n • ∑ j ∈ Finset.range (n + 1),
    (1 / ((j ! : ℝ) * ((n - j)! : ℝ))) • adPow B j (adPow (-A) (n - j) B)

/-- **Erratum 8 (`BBCHZ.tex:880`)**: replacing `\ad_{-B}^j` by `\ad_B^j`
violates `M_{1,0}(t) = Z_{2,0}(t)` at `q = 3, t = 1` on `(matA, matB)`. -/
theorem erratum_expre_M1_sign :
    zassM10PrintedSign 3 1 matA matB ≠ zassM10 3 1 matA matB ∧
      zassM10PrintedSign 3 1 matA matB ≠ zassZ0 3 2 1 matA matB := by
  have hdiff : zassM10PrintedSign 3 1 matA matB - zassM10 3 1 matA matB =
      -(2 : ℝ) • adPow matB 1 (matA * matB - matB * matA) := by
    rw [zassM10PrintedSign, zassM10_def, show Finset.Icc 1 (3 - 1) = {1, 2} by decide,
      Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
    simp only [one_pow, one_smul, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.sub_self, Nat.sub_zero, Nat.reduceSub, Nat.factorial_zero, Nat.factorial_one,
      show (2 ! : ℝ) = 2 by norm_num [Nat.factorial], Nat.cast_one, mul_one, one_mul, div_one,
      adPow_zero]
    simp only [adPow_succ, adPow_zero, neg_mul, mul_neg, sub_neg_eq_add, mul_sub, sub_mul,
      mul_add, add_mul, mul_assoc, smul_add, smul_sub, smul_neg, neg_smul]
    norm_num; module
  have hne : zassM10PrintedSign 3 1 matA matB ≠ zassM10 3 1 matA matB := by
    intro h; rw [sub_eq_zero.mpr h] at hdiff
    have hval := congrFun (congrFun hdiff.symm 0) 1
    rw [mat_adPow_B1_AB] at hval; simp [Complex.real_smul] at hval
  exact ⟨hne, fun hz => hne (hz.trans (zassM10_eq_zassZ0 (by decide) 1 matA matB).symm)⟩

/-- Backward recursion `Z_{2,0}^{\text{paper}}(t)` at `q = 4` using the uniform cutoff
`\ell_j = ⌊q / j⌋` (`\ell_3 = 1, \ell_2 = 2`) at `\label{expre_Z1}` (`BBCHZ.tex:898-900`). -/
noncomputable def zassZ0Paper4 {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (t : ℝ) (A B : 𝒜) : 𝒜 :=
  let Z40 : 𝒜 := (4 * t ^ 3) • zassC 4 A B
  let Z30 : 𝒜 := (3 * t ^ 2) • zassC 3 A B + Z40
  (2 * t) • zassC 2 A B + Z30 + t ^ 2 • (zassC 2 A B * Z30 - Z30 * zassC 2 A B)

/-- **Erratum 9 (`BBCHZ.tex:898-902, 925, 943`, `\label{expre_Z1}` and `\label{gen_expl}`)**:
at `q = 4, t = 1`, uniform cutoff `\ell_2 = ⌊4 / 2⌋ = 2` includes `t^4` and `t^5` commutator terms
absent from `M_{1,0}(1)` on `(matA, matB)` and generates degree `2 * 2 + 3 + 1 = 8 > 2 * 4 - 1`. -/
theorem erratum_expre_Z1_cutoff :
    zassZ0Paper4 1 matA matB - zassM10 4 1 matA matB =
        (3 : ℝ) • (zassC 2 matA matB * zassC 3 matA matB -
            zassC 3 matA matB * zassC 2 matA matB) +
          (4 : ℝ) • (zassC 2 matA matB * zassC 4 matA matB -
            zassC 4 matA matB * zassC 2 matA matB) ∧
      zassZ0Paper4 1 matA matB ≠ zassM10 4 1 matA matB ∧
      2 * (4 / 2) + 3 + 1 > 2 * 4 - 1 ∧
      2 * zassOrder 4 2 3 + 3 + 1 ≤ 2 * 4 - 1 := by
  have hm10 : zassM10 4 1 matA matB =
      (2 : ℝ) • zassC 2 matA matB + (3 : ℝ) • zassC 3 matA matB + (4 : ℝ) • zassC 4 matA matB := by
    rw [zassM10_eq_sum_zassF_one, show Finset.Icc 1 (4 - 1) = {1, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp only [one_pow, one_smul]
    have hc2 := congrArg ((2 : ℝ) • ·) (zassC_of_le_four (n := 2) (by decide) (by decide) matA matB)
    have hc3 := congrArg ((3 : ℝ) • ·) (zassC_of_le_four (n := 3) (by decide) (by decide) matA matB)
    have hc4 := congrArg ((4 : ℝ) • ·) (zassC_of_le_four (n := 4) (by decide) (by decide) matA matB)
    simp only [Nat.cast_ofNat, smul_smul, Nat.reduceSub] at hc2 hc3 hc4
    norm_num at hc2 hc3 hc4
    rw [hc2, hc3, hc4, add_assoc]
  have hdiff : zassZ0Paper4 1 matA matB - zassM10 4 1 matA matB =
      (3 : ℝ) • (zassC 2 matA matB * zassC 3 matA matB -
          zassC 3 matA matB * zassC 2 matA matB) +
        (4 : ℝ) • (zassC 2 matA matB * zassC 4 matA matB -
          zassC 4 matA matB * zassC 2 matA matB) := by
    rw [zassZ0Paper4, hm10]
    simp only [one_pow, mul_one, one_smul, mul_add, add_mul, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm]
    module
  have hne : zassZ0Paper4 1 matA matB ≠ zassM10 4 1 matA matB := by
    intro h; rw [sub_eq_zero.mpr h] at hdiff
    have hc2 : zassC 2 matA matB = !![0, Complex.I; Complex.I, 0] := by
      rw [zassC_two, mat_comm_val]; ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        simp [Complex.real_smul]
    have hc3 : zassC 3 matA matB =
        !![-(2 / 3 : ℝ) * Complex.I, ((4 / 3 : ℝ) : ℂ);
          -((4 / 3 : ℝ) : ℂ), (2 / 3 : ℝ) * Complex.I] := by
      rw [zassC_three, mat_comm_val]
      ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        simp [matA_def, matB_def, Complex.real_smul] <;> norm_num
    have hc4 : zassC 4 matA matB =
        !![0, -(4 / 3 : ℝ) * Complex.I; -(4 / 3 : ℝ) * Complex.I, 0] := by
      rw [zassC_four, adPow_succ matA 2, mat_adPow_A2_B, adPow_succ matB 1, mat_adPow_B1_AB]
      ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        simp [matA_def, matB_def, Complex.real_smul] <;> norm_num
    rw [hc2, hc3, hc4] at hdiff
    have h00 := congrFun (congrFun hdiff.symm 0) 0
    simp [Complex.ext_iff] at h00
    norm_num at h00
  exact ⟨hdiff, hne, by decide, by rw [zassOrder_def]; decide⟩

/-- **Erratum 10a (`BBCHZ.tex:1015`, Appendix A `C_6^{[3]}`)**: the stray difference of norms
printed for `C_6^{[3]}` is strictly negative on the `3 × 3` skew-adjoint matrices `(matA3, matB3)`,
whereas the true single-norm coefficient `bchThreeC6 matA3 matB3` is strictly positive. -/
theorem erratum_appendix_C6_negative :
    (1 / 288 : ℝ) *
        (‖adPow (matA3 * matB3 - matB3 * matA3) 1 (adPow matA3 3 matB3)‖ -
          ‖adPow (matA3 * matB3 - matB3 * matA3) 1
            (adPow matB3 2 (matA3 * matB3 - matB3 * matA3))‖) < 0 ∧
      0 < bchThreeC6 matA3 matB3 := by
  have h1 : adPow (matA3 * matB3 - matB3 * matA3) 1 (adPow matA3 3 matB3) = 0 := by
    simp only [adPow_succ, adPow_zero]
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three,
        matA3_def, matB3_def]
  have h2_ne : adPow (matA3 * matB3 - matB3 * matA3) 1
      (adPow matB3 2 (matA3 * matB3 - matB3 * matA3)) ≠ 0 := by
    intro h
    have h02 := congrFun (congrFun h 0) 2
    simp only [adPow_succ, adPow_zero, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three,
      matA3_def, matB3_def] at h02
    simp [Complex.ext_iff] at h02
    norm_num at h02
  have h2_pos : 0 < ‖adPow (matA3 * matB3 - matB3 * matA3) 1
      (adPow matB3 2 (matA3 * matB3 - matB3 * matA3))‖ := norm_pos_iff.mpr h2_ne
  refine ⟨by rw [h1, norm_zero]; linarith, ?_⟩
  rw [bchThreeC6_def, h1, zero_sub, norm_neg]; positivity

/-- **Erratum 10b (`BBCHZ.tex:1016`, Appendix A `C_7^{[3]}`)**: the stray difference of norms in
the first summand of `C_7^{[3]}` equals `-16 / 63 < 0` on `(matA, matB2)`. -/
theorem erratum_appendix_C7_first_term_negative :
    (1 / 2016 : ℝ) *
      (‖adPow (matA * matB2 - matB2 * matA) 1
          (adPow (matA * matB2 - matB2 * matA) 1 (adPow matA 2 matB2))‖ -
        ‖adPow (matA * matB2 - matB2 * matA) 1
          (adPow (matA * matB2 - matB2 * matA) 1
            (adPow matB2 1 (matA * matB2 - matB2 * matA)))‖) = -(16 / 63 : ℝ) := by
  have ht1 : adPow (matA * matB2 - matB2 * matA) 1
      (adPow (matA * matB2 - matB2 * matA) 1 (adPow matA 2 matB2)) =
      !![512 * Complex.I, 0; 0, -512 * Complex.I] := by
    rw [adPow_succ, adPow_zero, adPow_succ, adPow_zero, matB2_comm_val, matB2_adPow_A2_B]
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp <;> ring
  have ht2 : adPow (matA * matB2 - matB2 * matA) 1
      (adPow (matA * matB2 - matB2 * matA) 1
        (adPow matB2 1 (matA * matB2 - matB2 * matA))) =
      !![0, -1024; 1024, 0] := by
    rw [adPow_succ, adPow_zero, adPow_succ, adPow_zero, matB2_adPow_B1_AB, matB2_comm_val]
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp <;> ring
  have hn1 : ‖adPow (matA * matB2 - matB2 * matA) 1
      (adPow (matA * matB2 - matB2 * matA) 1 (adPow matA 2 matB2))‖ = 512 := by
    refine (matrix_norm_sq_of_star_mul_self (c := (512 : ℝ) ^ 2) (by norm_num) ?_).trans
      (Real.sqrt_sq (by norm_num))
    rw [ht1]; ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;> norm_num
  have hn2 : ‖adPow (matA * matB2 - matB2 * matA) 1
      (adPow (matA * matB2 - matB2 * matA) 1
        (adPow matB2 1 (matA * matB2 - matB2 * matA)))‖ = 1024 := by
    refine (matrix_norm_sq_of_star_mul_self (c := (1024 : ℝ) ^ 2) (by norm_num) ?_).trans
      (Real.sqrt_sq (by norm_num))
    rw [ht2]; ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;> norm_num
  rw [hn1, hn2]; norm_num

/-- Literal degree-`2` homogeneous sum from the printed `k = n` Dynkin formula
(`BBCHZ.tex:105-112`) at `n = 2`, summing over `(p₁, q₁, p₂, q₂) ∈ {(1, 0, 0, 1), (0, 1, 1,
0)}`. -/
noncomputable def dynkinPrintedHomogTwo {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜] (A B : 𝒜) : 𝒜 :=
  ((-1 : ℝ) ^ (2 - 1) / 2) •
    ((1 / ((2 : ℝ) * (1 ! : ℝ) * (0 ! : ℝ) * (0 ! : ℝ) * (1 ! : ℝ))) • (A * B - B * A) +
      (1 / ((2 : ℝ) * (0 ! : ℝ) * (1 ! : ℝ) * (1 ! : ℝ) * (0 ! : ℝ))) • (B * A - A * B))

/-- Definitional equation for `dynkinPrintedHomogTwo`. -/
theorem dynkinPrintedHomogTwo_def {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜] :
    (dynkinPrintedHomogTwo : 𝒜 → 𝒜 → 𝒜) = fun A B =>
      ((-1 : ℝ) ^ (2 - 1) / 2) •
        ((1 / ((2 : ℝ) * (1 ! : ℝ) * (0 ! : ℝ) * (0 ! : ℝ) * (1 ! : ℝ))) • (A * B - B * A) +
          (1 / ((2 : ℝ) * (0 ! : ℝ) * (1 ! : ℝ) * (1 ! : ℝ) * (0 ! : ℝ))) • (B * A - A * B)) := by
  funext A B; rw [dynkinPrintedHomogTwo]

/-- Evaluation formula for `dynkinPrintedHomogTwo A B`. -/
@[simp]
theorem dynkinPrintedHomogTwo_apply {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜] (A B : 𝒜) :
    dynkinPrintedHomogTwo A B =
      ((-1 : ℝ) ^ (2 - 1) / 2) •
        ((1 / ((2 : ℝ) * (1 ! : ℝ) * (0 ! : ℝ) * (0 ! : ℝ) * (1 ! : ℝ))) • (A * B - B * A) +
          (1 / ((2 : ℝ) * (0 ! : ℝ) * (1 ! : ℝ) * (1 ! : ℝ) * (0 ! : ℝ))) • (B * A - A * B)) := by
  rw [dynkinPrintedHomogTwo]

private theorem dynkinPrintedHomogTwo_eq_zero {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜] (A B : 𝒜) :
    dynkinPrintedHomogTwo A B = 0 := by
  rw [dynkinPrintedHomogTwo_apply]
  simp only [Nat.reduceSub, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, mul_one]
  module

/-- **Erratum 11 (`BBCHZ.tex:105-112`, `\label{eq.1.2}` — Dynkin's explicit formula)**:
the printed `k = n` Dynkin formula omits the outer sum over `k = 1, …, n`; at `n = 2`, the
`k = 2` sum over `(p₁, q₁, p₂, q₂) ∈ {(1, 0, 0, 1), (0, 1, 1, 0)}` cancels identically to `0`
and disagrees with `bchPhi 2 matA matB = (1 / 2) • [matA, matB]`. -/
theorem erratum_dynkin_eq_1_2 :
    dynkinPrintedHomogTwo matA matB = 0 ∧
      dynkinPrintedHomogTwo matA matB ≠ bchPhi 2 matA matB := by
  refine ⟨dynkinPrintedHomogTwo_eq_zero matA matB, fun h => ?_⟩
  rw [dynkinPrintedHomogTwo_eq_zero matA matB, bchPhi_two, mat_comm_val] at h
  have h01 := congrFun (congrFun h.symm 0) 1
  simp [Complex.real_smul] at h01

end ErrataCounterexamples

end Papers.arxiv_2607_07692
