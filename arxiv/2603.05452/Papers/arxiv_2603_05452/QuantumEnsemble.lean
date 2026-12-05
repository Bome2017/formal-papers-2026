module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tathagata Gupta, Ankith Mohan, Shayeef
   Murshid, Vincent Russo, Jamie Sikora, Alice Zheng, "Local strategies are pretty good at
   computing Boolean properties of quantum sequences", arXiv:2603.05452,
   https://arxiv.org/abs/2603.05452. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
public import CslibFrontier.Foundations.Quantum.POVM
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropy
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Quantum Ensembles, Helstrom Bound, and the Barnum-Knill Inequality

This module sets up finite ensembles of finite-dimensional quantum states (`QuantumEnsemble`),
minimum-error quantum state discrimination via POVMs (`successProb`, `optSuccessProb`),
Moore-Penrose inverse square roots of positive semidefinite matrices (`posSemidefInvSqrt`),
the pretty good measurement (`pgmOperator`, `pgmPOVM`, `pgmSuccessProb`), the two-state
Holevo-Helstrom bound for arbitrary priors (`eq:tracenorm`), and a self-contained proof of the
Barnum-Knill inequality (`thm:barnum-knill` in `arXiv:2603.05452`).

## Main definitions

* `Papers.arxiv_2603_05452.QuantumEnsemble`: a finite ensemble `{(p_a, ρ_a)}` of density
  matrices with prior probabilities summing to `1`.
* `Papers.arxiv_2603_05452.posSemidefInvSqrt`: Moore-Penrose pseudoinverse of the positive
  square root of a Hermitian matrix via continuous functional calculus.
* `Papers.arxiv_2603_05452.supportProj`: orthogonal projection onto the support of a positive
  semidefinite matrix.
* `Papers.arxiv_2603_05452.pgmOperator`, `Papers.arxiv_2603_05452.pgmPOVM`,
  `Papers.arxiv_2603_05452.pgmSuccessProb`: the pretty good measurement operators, completed
  POVM, and success probability (`eq:pgm-operators`).

## Main results

* `Papers.arxiv_2603_05452.helstrom_two_state_optSuccessProb`: exact two-state minimum-error
  optimal success probability `1/2 + ‖p₀ σ₀ - p₁ σ₁‖₁ / 2` (`eq:tracenorm`).
* `Papers.arxiv_2603_05452.barnum_knill_inequality`: the Barnum-Knill inequality
  `P_opt ^ 2 ≤ P_PGM ≤ P_opt` (`thm:barnum-knill`).
-/

public section

namespace Papers.arxiv_2603_05452

open Matrix Finset Cslib.Quantum
open scoped MatrixOrder ComplexOrder

section FunctionalCalculusHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Moore-Penrose pseudoinverse of the square root of a matrix, defined via continuous
functional calculus as `t ↦ if t ≤ 0 then 0 else (√t)⁻¹`. -/
noncomputable def posSemidefInvSqrt (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc (fun t : ℝ ↦ if t ≤ 0 then (0 : ℝ) else (Real.sqrt t)⁻¹) A

/-- Functional-calculus formula for `posSemidefInvSqrt`. -/
theorem posSemidefInvSqrt_eq_cfc (A : Matrix ι ι ℂ) :
    posSemidefInvSqrt A =
      cfc (fun t : ℝ ↦ if t ≤ 0 then (0 : ℝ) else (Real.sqrt t)⁻¹) A := by rfl

/-- The orthogonal projection onto the positive spectral support of a matrix, defined via
continuous functional calculus as `t ↦ if t ≤ 0 then 0 else 1`. -/
noncomputable def supportProj (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc (fun t : ℝ ↦ if t ≤ 0 then (0 : ℝ) else 1) A

/-- The positive fourth root of a matrix, defined via continuous functional calculus as
`t ↦ √(√t)`. -/
noncomputable def posSemidefFourthRoot (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc (fun t : ℝ ↦ Real.sqrt (Real.sqrt t)) A

/-- The Moore-Penrose pseudoinverse of the fourth root of a matrix, defined via continuous
functional calculus as `t ↦ if t ≤ 0 then 0 else (√(√t))⁻¹`. -/
noncomputable def posSemidefInvFourthRoot (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc (fun t : ℝ ↦ if t ≤ 0 then (0 : ℝ) else (Real.sqrt (Real.sqrt t))⁻¹) A

private theorem spectrum_nonneg_of_posSemidef {A : Matrix ι ι ℂ} (hA : A.PosSemidef)
    {t : ℝ} (ht : t ∈ spectrum ℝ A) : 0 ≤ t :=
  spectrum_nonneg_of_nonneg hA.nonneg ht

private theorem cfc_posSemidef_of_nonneg {A : Matrix ι ι ℂ}
    (f : ℝ → ℝ) (hf : ∀ t ∈ spectrum ℝ A, 0 ≤ f t) : (cfc f A).PosSemidef := by
  rw [← Matrix.nonneg_iff_posSemidef]
  exact cfc_nonneg hf

private theorem cfc_mul_posSemidef {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (f g : ℝ → ℝ) :
    cfc f A * cfc g A = cfc (fun t ↦ f t * g t) A := by
  have _ : IsSelfAdjoint A := hA.isHermitian.isSelfAdjoint
  exact (cfc_mul f g A (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _)).symm

/-- `posSemidefInvSqrt A` is positive semidefinite whenever `A` is positive semidefinite. -/
theorem posSemidef_posSemidefInvSqrt {A : Matrix ι ι ℂ} :
    (posSemidefInvSqrt A).PosSemidef := by
  refine cfc_posSemidef_of_nonneg _ fun t _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact inv_nonneg.mpr (Real.sqrt_nonneg t)

/-- `supportProj A` is positive semidefinite. -/
theorem posSemidef_supportProj {A : Matrix ι ι ℂ} :
    (supportProj A).PosSemidef := by
  refine cfc_posSemidef_of_nonneg _ fun t _ ↦ ?_
  split_ifs <;> norm_num

/-- `1 - supportProj A` is positive semidefinite whenever `A` is positive semidefinite. -/
theorem posSemidef_one_sub_supportProj {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    (1 - supportProj A).PosSemidef := by
  have hSA : IsSelfAdjoint A := hA.isHermitian.isSelfAdjoint
  have h1 : (1 : Matrix ι ι ℂ) = cfc (fun _ : ℝ ↦ (1 : ℝ)) A := by
    rw [cfc_const (1 : ℝ) A, map_one]
  rw [supportProj, h1, ← cfc_sub _ _ A (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _)]
  refine cfc_posSemidef_of_nonneg _ fun t _ ↦ ?_
  split_ifs <;> norm_num

/-- `posSemidefFourthRoot A` is positive semidefinite. -/
theorem posSemidef_posSemidefFourthRoot {A : Matrix ι ι ℂ} :
    (posSemidefFourthRoot A).PosSemidef :=
  cfc_posSemidef_of_nonneg _ fun _ _ ↦ Real.sqrt_nonneg _

/-- `posSemidefInvFourthRoot A` is positive semidefinite. -/
theorem posSemidef_posSemidefInvFourthRoot {A : Matrix ι ι ℂ} :
    (posSemidefInvFourthRoot A).PosSemidef := by
  refine cfc_posSemidef_of_nonneg _ fun t _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact inv_nonneg.mpr (Real.sqrt_nonneg _)

/-- `CFC.sqrt A` equals `cfc Real.sqrt A` for a positive semidefinite matrix `A`. -/
theorem cfc_sqrt_eq_cfc_real_sqrt {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    CFC.sqrt A = cfc Real.sqrt A := by
  have _ : IsSelfAdjoint A := hA.isHermitian.isSelfAdjoint
  refine CFC.sqrt_unique ?_ (cfc_posSemidef_of_nonneg _ fun t _ ↦ Real.sqrt_nonneg t).nonneg
  rw [cfc_mul_posSemidef hA]
  have hcongr : cfc (fun t : ℝ ↦ Real.sqrt t * Real.sqrt t) A = cfc (fun t : ℝ ↦ t) A := by
    refine cfc_congr fun t ht ↦ ?_
    exact Real.mul_self_sqrt (spectrum_nonneg_of_posSemidef hA ht)
  rw [hcongr, cfc_id' ℝ A]

/-- `(posSemidefFourthRoot A) * (posSemidefFourthRoot A) = CFC.sqrt A`. -/
theorem posSemidefFourthRoot_mul_self {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    posSemidefFourthRoot A * posSemidefFourthRoot A = CFC.sqrt A := by
  rw [posSemidefFourthRoot, cfc_mul_posSemidef hA, cfc_sqrt_eq_cfc_real_sqrt hA]
  refine cfc_congr fun t _ ↦ Real.mul_self_sqrt (Real.sqrt_nonneg t)

/-- `(posSemidefInvFourthRoot A) * (posSemidefInvFourthRoot A) = posSemidefInvSqrt A`. -/
theorem posSemidefInvFourthRoot_mul_self {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    posSemidefInvFourthRoot A * posSemidefInvFourthRoot A = posSemidefInvSqrt A := by
  rw [posSemidefInvFourthRoot, posSemidefInvSqrt, cfc_mul_posSemidef hA]
  refine cfc_congr fun t _ ↦ ?_
  split_ifs with ht
  · simp
  · rw [← mul_inv, Real.mul_self_sqrt (Real.sqrt_nonneg t)]

/-- `posSemidefFourthRoot A * posSemidefInvFourthRoot A = supportProj A`. -/
theorem posSemidefFourthRoot_mul_invFourthRoot {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    posSemidefFourthRoot A * posSemidefInvFourthRoot A = supportProj A := by
  rw [posSemidefFourthRoot, posSemidefInvFourthRoot, supportProj, cfc_mul_posSemidef hA]
  refine cfc_congr fun t _ ↦ ?_
  split_ifs with ht
  · simp
  · have hpos : 0 < Real.sqrt (Real.sqrt t) :=
      Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (lt_of_not_ge ht))
    exact mul_inv_cancel₀ hpos.ne'

/-- `posSemidefInvFourthRoot A * posSemidefFourthRoot A = supportProj A`. -/
theorem posSemidefInvFourthRoot_mul_fourthRoot {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    posSemidefInvFourthRoot A * posSemidefFourthRoot A = supportProj A := by
  rw [posSemidefInvFourthRoot, posSemidefFourthRoot, supportProj, cfc_mul_posSemidef hA]
  refine cfc_congr fun t _ ↦ ?_
  split_ifs with ht
  · simp
  · have hpos : 0 < Real.sqrt (Real.sqrt t) :=
      Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (lt_of_not_ge ht))
    exact inv_mul_cancel₀ hpos.ne'

/-- `CFC.sqrt A * posSemidefInvSqrt A = supportProj A`. -/
theorem sqrt_mul_posSemidefInvSqrt {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    CFC.sqrt A * posSemidefInvSqrt A = supportProj A := by
  rw [cfc_sqrt_eq_cfc_real_sqrt hA, posSemidefInvSqrt, supportProj, cfc_mul_posSemidef hA]
  refine cfc_congr fun t _ ↦ ?_
  split_ifs with ht
  · simp
  · exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (lt_of_not_ge ht)).ne'

/-- `posSemidefInvSqrt A * CFC.sqrt A = supportProj A`. -/
theorem posSemidefInvSqrt_mul_sqrt {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    posSemidefInvSqrt A * CFC.sqrt A = supportProj A := by
  rw [posSemidefInvSqrt, cfc_sqrt_eq_cfc_real_sqrt hA, supportProj, cfc_mul_posSemidef hA]
  refine cfc_congr fun t _ ↦ ?_
  split_ifs with ht
  · simp
  · exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (lt_of_not_ge ht)).ne'

/-- `supportProj A` is idempotent. -/
theorem supportProj_mul_supportProj {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    supportProj A * supportProj A = supportProj A := by
  rw [supportProj, cfc_mul_posSemidef hA]
  refine cfc_congr fun t _ ↦ ?_
  split_ifs <;> norm_num

/-- `posSemidefInvSqrt A * A * posSemidefInvSqrt A = supportProj A`. -/
theorem posSemidefInvSqrt_mul_self_mul_invSqrt {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    posSemidefInvSqrt A * A * posSemidefInvSqrt A = supportProj A := by
  have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  calc
    posSemidefInvSqrt A * A * posSemidefInvSqrt A
        = posSemidefInvSqrt A * (CFC.sqrt A * CFC.sqrt A) * posSemidefInvSqrt A := by
          rw [hsq]
    _ = (posSemidefInvSqrt A * CFC.sqrt A) * (CFC.sqrt A * posSemidefInvSqrt A) := by
          simp only [Matrix.mul_assoc]
    _ = supportProj A * supportProj A := by
          rw [posSemidefInvSqrt_mul_sqrt hA, sqrt_mul_posSemidefInvSqrt hA]
    _ = supportProj A := supportProj_mul_supportProj hA

/-- `supportProj A * A = A` for positive semidefinite `A`. -/
theorem supportProj_mul_self {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    supportProj A * A = A := by
  have _ : IsSelfAdjoint A := hA.isHermitian.isSelfAdjoint
  calc
    supportProj A * A
        = cfc (fun t : ℝ ↦ if t ≤ 0 then (0 : ℝ) else 1) A * cfc (fun t : ℝ ↦ t) A := by
          rw [supportProj, cfc_id' ℝ A]
    _ = cfc (fun t : ℝ ↦ (if t ≤ 0 then (0 : ℝ) else 1) * t) A := cfc_mul_posSemidef hA _ _
    _ = cfc (fun t : ℝ ↦ t) A := by
      refine cfc_congr fun t ht ↦ ?_
      have hnn : 0 ≤ t := spectrum_nonneg_of_posSemidef hA ht
      split_ifs with hle
      · have ht0 : t = 0 := le_antisymm hle hnn
        simp [ht0]
      · simp
    _ = A := cfc_id' ℝ A

/-- `A * supportProj A = A` for positive semidefinite `A`. -/
theorem self_mul_supportProj {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    A * supportProj A = A := by
  have h := congrArg Matrix.conjTranspose (supportProj_mul_self hA)
  rw [conjTranspose_mul, hA.isHermitian.eq, posSemidef_supportProj.isHermitian.eq] at h
  exact h

/-- `supportProj A * posSemidefInvSqrt A = posSemidefInvSqrt A`. -/
theorem supportProj_mul_posSemidefInvSqrt {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    supportProj A * posSemidefInvSqrt A = posSemidefInvSqrt A := by
  rw [supportProj, posSemidefInvSqrt, cfc_mul_posSemidef hA]
  refine cfc_congr fun t _ ↦ ?_
  split_ifs <;> simp

/-- `posSemidefInvSqrt A * supportProj A = posSemidefInvSqrt A`. -/
theorem posSemidefInvSqrt_mul_supportProj {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    posSemidefInvSqrt A * supportProj A = posSemidefInvSqrt A := by
  rw [posSemidefInvSqrt, supportProj, cfc_mul_posSemidef hA]
  refine cfc_congr fun t _ ↦ ?_
  split_ifs <;> simp

/-- If `0 ≤ B ≤ A` in the Loewner order, then `supportProj A` acts as the identity on `B`. -/
theorem mul_supportProj_eq_self_of_le {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hBA : B ≤ A) :
    B * supportProj A = B := by
  have hsupp : SupportLE B A := SupportLE.of_le hB hBA
  have hker : A * (1 - supportProj A) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, self_mul_supportProj hA, sub_self]
  have hBker : B * (1 - supportProj A) = 0 := by
    ext i j
    have hv : (A *ᵥ (1 - supportProj A).col j) = 0 := by
      ext k
      have hk := congrFun (congrFun hker k) j
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col_apply] using hk
    have hBv := hsupp ((1 - supportProj A).col j) hv
    have hi := congrFun hBv i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col_apply] using hi
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hBker
  exact hBker.symm

/-- Left version of `mul_supportProj_eq_self_of_le`. -/
theorem supportProj_mul_eq_self_of_le {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hBA : B ≤ A) :
    supportProj A * B = B := by
  have h := congrArg Matrix.conjTranspose (mul_supportProj_eq_self_of_le hA hB hBA)
  rw [conjTranspose_mul, hB.isHermitian.eq, posSemidef_supportProj.isHermitian.eq] at h
  exact h

/-- For a positive definite matrix `A`, `supportProj A = 1`. -/
theorem supportProj_eq_one_of_posDef {A : Matrix ι ι ℂ} (hA : A.PosDef) :
    supportProj A = 1 := by
  have _ : IsSelfAdjoint A := hA.posSemidef.isHermitian.isSelfAdjoint
  have h1 : (1 : Matrix ι ι ℂ) = cfc (fun _ : ℝ ↦ (1 : ℝ)) A := by
    rw [cfc_const (1 : ℝ) A, map_one]
  rw [supportProj, h1]
  refine cfc_congr fun t ht ↦ ?_
  have hpos : 0 < t := by
    have hnn : 0 ≤ t := spectrum_nonneg_of_posSemidef hA.posSemidef ht
    rcases eq_or_lt_of_le hnn with rfl | hlt
    · exfalso
      have hunit : IsUnit A := hA.isUnit
      have h0 : ¬ IsUnit (algebraMap ℝ (Matrix ι ι ℂ) 0 - A) := ht
      simp only [map_zero, zero_sub] at h0
      exact h0 hunit.neg
    · exact hlt
  simp [not_le.mpr hpos]

/-- For a positive definite matrix `A`, `posSemidefInvSqrt A` is the inverse of `CFC.sqrt A`. -/
theorem posSemidefInvSqrt_eq_inv_sqrt_of_posDef {A : Matrix ι ι ℂ} (hA : A.PosDef) :
    posSemidefInvSqrt A = (CFC.sqrt A)⁻¹ := by
  have h1 : CFC.sqrt A * posSemidefInvSqrt A = 1 := by
    rw [sqrt_mul_posSemidefInvSqrt hA.posSemidef, supportProj_eq_one_of_posDef hA]
  exact (Matrix.inv_eq_right_inv h1).symm

/-- Uniqueness of the positive semidefinite inverse square root on positive definite matrices. -/
theorem posSemidefInvSqrt_unique_of_posDef {A B : Matrix ι ι ℂ} (hA : A.PosDef)
    (hB : B.PosSemidef) (hsq : B * A * B = 1) :
    posSemidefInvSqrt A = B := by
  have hBdet : IsUnit B.det := by
    have hdet : B.det * A.det * B.det = 1 := by
      simpa [Matrix.det_mul, Matrix.det_one] using congrArg Matrix.det hsq
    refine isUnit_iff_ne_zero.mpr fun h0 ↦ ?_
    simp [h0] at hdet
  have hBsq : B * B = A⁻¹ := by
    have h3 : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul _ hBdet
    have h4 : A * B = B⁻¹ := by
      calc
        A * B = (B⁻¹ * B) * (A * B) := by rw [h3, Matrix.one_mul]
        _ = B⁻¹ * (B * A * B) := by simp only [Matrix.mul_assoc]
        _ = B⁻¹ := by rw [hsq, Matrix.mul_one]
    have hmul : A * (B * B) = 1 := by
      calc
        A * (B * B) = (A * B) * B := by rw [Matrix.mul_assoc]
        _ = B⁻¹ * B := by rw [h4]
        _ = 1 := h3
    exact (Matrix.inv_eq_right_inv hmul).symm
  have hsqrt_inv : CFC.sqrt (A⁻¹) = B := CFC.sqrt_unique hBsq hB.nonneg
  have hsq_inv : posSemidefInvSqrt A * posSemidefInvSqrt A = A⁻¹ := by
    rw [posSemidefInvSqrt_eq_inv_sqrt_of_posDef hA]
    have h1 : CFC.sqrt A * posSemidefInvSqrt A = 1 := by
      rw [sqrt_mul_posSemidefInvSqrt hA.posSemidef, supportProj_eq_one_of_posDef hA]
    have hSdet : IsUnit (CFC.sqrt A).det := by
      have hdet : (CFC.sqrt A).det * (posSemidefInvSqrt A).det = 1 := by
        simpa [Matrix.det_mul, Matrix.det_one] using congrArg Matrix.det h1
      refine isUnit_iff_ne_zero.mpr fun h0 ↦ ?_
      simp [h0] at hdet
    have hmul : A * ((CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹) = 1 := by
      have hS := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
      have hSinv : CFC.sqrt A * (CFC.sqrt A)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hSdet
      calc
        A * ((CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹)
            = (CFC.sqrt A * CFC.sqrt A) * ((CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹) := by rw [hS]
        _ = CFC.sqrt A * (CFC.sqrt A * (CFC.sqrt A)⁻¹) * (CFC.sqrt A)⁻¹ := by
              simp only [Matrix.mul_assoc]
        _ = CFC.sqrt A * 1 * (CFC.sqrt A)⁻¹ := by rw [hSinv]
        _ = 1 := by rw [Matrix.mul_one, hSinv]
    exact (Matrix.inv_eq_right_inv hmul).symm
  rw [← hsqrt_inv]
  exact (CFC.sqrt_unique hsq_inv posSemidef_posSemidefInvSqrt.nonneg).symm

end FunctionalCalculusHelpers

section QuantumEnsembleBasic

/-- A finite ensemble `{(p_a, ρ_a)}_{a ∈ α}` of quantum density matrices with prior probabilities
summing to `1`. -/
@[ext]
structure QuantumEnsemble (α ι : Type*) [Fintype α] [Fintype ι] where
  /-- Prior probability assigned to each index `a`. -/
  prob : α → ℝ
  /-- Density matrix associated to each index `a`. -/
  state : α → Matrix ι ι ℂ
  /-- Every prior probability is nonnegative. -/
  prob_nonneg : ∀ a, 0 ≤ prob a
  /-- The prior probabilities sum to `1`. -/
  sum_prob : ∑ a, prob a = 1
  /-- Every state in the ensemble is a valid density matrix. -/
  isDensityMatrix : ∀ a, IsDensityMatrix (state a)

variable {α ι : Type*} [Fintype α] [Fintype ι]

/-- The subnormalized weighted state `p_a ρ_a` for index `a`. -/
noncomputable def QuantumEnsemble.weightedState (E : QuantumEnsemble α ι) (a : α) :
    Matrix ι ι ℂ :=
  (E.prob a : ℂ) • E.state a

/-- Equation relating `weightedState` to the ensemble's probabilities and states. -/
theorem QuantumEnsemble.weightedState_eq (E : QuantumEnsemble α ι) (a : α) :
    E.weightedState a = (E.prob a : ℂ) • E.state a := by rfl

/-- The average state `ρ_avg = ∑_a p_a ρ_a` of the ensemble `E`. -/
noncomputable def QuantumEnsemble.avgState (E : QuantumEnsemble α ι) : Matrix ι ι ℂ :=
  ∑ a, E.weightedState a

/-- Equation expressing `avgState` as the sum of weighted states. -/
theorem QuantumEnsemble.avgState_eq_sum (E : QuantumEnsemble α ι) :
    E.avgState = ∑ a, E.weightedState a := by rfl

/-- Each weighted state `p_a ρ_a` is positive semidefinite. -/
theorem QuantumEnsemble.posSemidef_weightedState (E : QuantumEnsemble α ι) (a : α) :
    (E.weightedState a).PosSemidef := by
  have h : (E.prob a : ℂ) • E.state a = E.prob a • E.state a := by
    ext i j; simp [Complex.real_smul]
  rw [weightedState, h]
  exact (E.isDensityMatrix a).posSemidef.smul (E.prob_nonneg a)

/-- The trace of `p_a ρ_a` equals `p_a`. -/
theorem QuantumEnsemble.trace_weightedState (E : QuantumEnsemble α ι) (a : α) :
    (E.weightedState a).trace = (E.prob a : ℂ) := by
  rw [weightedState, Matrix.trace_smul, (E.isDensityMatrix a).trace_eq_one, smul_eq_mul, mul_one]

/-- The average state `ρ_avg` is a valid density matrix. -/
theorem QuantumEnsemble.isDensityMatrix_avgState (E : QuantumEnsemble α ι) :
    IsDensityMatrix E.avgState := by
  refine ⟨Matrix.posSemidef_sum _ fun a _ ↦ E.posSemidef_weightedState a, ?_⟩
  rw [avgState, Matrix.trace_sum]
  simp only [trace_weightedState, ← Complex.ofReal_sum, E.sum_prob, Complex.ofReal_one]

/-- Each weighted state `p_a ρ_a` is bounded above by the average state `ρ_avg`. -/
theorem QuantumEnsemble.weightedState_le_avgState (E : QuantumEnsemble α ι) (a : α) :
    E.weightedState a ≤ E.avgState := by
  classical
  rw [Matrix.le_iff]
  have hdiff : E.avgState - E.weightedState a =
      ∑ b ∈ Finset.univ.erase a, E.weightedState b := by
    rw [avgState, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), add_sub_cancel_left]
  rw [hdiff]
  exact Matrix.posSemidef_sum _ fun b _ ↦ E.posSemidef_weightedState b

/-- The index set of any quantum ensemble is nonempty because prior probabilities sum to `1`. -/
theorem QuantumEnsemble.nonempty_index (E : QuantumEnsemble α ι) : Nonempty α := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h0 : ∑ a : α, E.prob a = 0 := Finset.sum_eq_zero fun a _ ↦ (IsEmpty.false a).elim
  linarith [E.sum_prob]

end QuantumEnsembleBasic

section QuantumEnsemblePOVM

variable {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]

/-- The average success probability `∑_a p_a Re Tr(M_a ρ_a)` of a POVM `M` for discriminating
the ensemble `E`. -/
noncomputable def QuantumEnsemble.successProb (E : QuantumEnsemble α ι) (M : POVM α ι) : ℝ :=
  ∑ a, E.prob a * M.densityProb (E.state a) a

/-- Formula for `successProb` as a weighted sum of POVM outcome probabilities. -/
theorem QuantumEnsemble.successProb_eq_sum (E : QuantumEnsemble α ι) (M : POVM α ι) :
    E.successProb M = ∑ a, E.prob a * M.densityProb (E.state a) a := by rfl

/-- Equivalent trace formulation `∑_a Re Tr(M_a (p_a ρ_a))` of `successProb`. -/
theorem QuantumEnsemble.successProb_eq_sum_re_trace (E : QuantumEnsemble α ι) (M : POVM α ι) :
    E.successProb M = ∑ a, (M.effect a * E.weightedState a).trace.re := by
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [POVM.densityProb, weightedState, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- `successProb` is nonnegative. -/
theorem QuantumEnsemble.successProb_nonneg (E : QuantumEnsemble α ι) (M : POVM α ι) :
    0 ≤ E.successProb M := by
  refine Finset.sum_nonneg fun a _ ↦ mul_nonneg (E.prob_nonneg a) ?_
  exact M.densityProb_nonneg (E.isDensityMatrix a).posSemidef a

/-- `successProb` is at most `1`. -/
theorem QuantumEnsemble.successProb_le_one (E : QuantumEnsemble α ι) (M : POVM α ι) :
    E.successProb M ≤ 1 := by
  calc
    E.successProb M ≤ ∑ a, E.prob a * 1 := by
      refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ (E.prob_nonneg a)
      have hsum := M.sum_densityProb (E.state a)
      rw [(E.isDensityMatrix a).trace_eq_one, Complex.one_re] at hsum
      calc
        M.densityProb (E.state a) a ≤ ∑ b, M.densityProb (E.state a) b :=
          Finset.single_le_sum (fun b _ ↦ M.densityProb_nonneg (E.isDensityMatrix a).posSemidef b)
            (Finset.mem_univ a)
        _ = 1 := hsum
    _ = 1 := by simp [E.sum_prob]

/-- The optimal minimum-error discrimination success probability for the ensemble `E`, defined as
the supremum over all POVMs (`eq:SDP:qsd`). -/
noncomputable def QuantumEnsemble.optSuccessProb (E : QuantumEnsemble α ι) : ℝ :=
  sSup { r : ℝ | ∃ M : POVM α ι, r = E.successProb M }

private theorem QuantumEnsemble.bddAbove_successProb_set (E : QuantumEnsemble α ι) :
    BddAbove { r : ℝ | ∃ M : POVM α ι, r = E.successProb M } :=
  ⟨1, fun _ ⟨M, hM⟩ ↦ hM ▸ E.successProb_le_one M⟩

private theorem QuantumEnsemble.nonempty_successProb_set (E : QuantumEnsemble α ι) :
    { r : ℝ | ∃ M : POVM α ι, r = E.successProb M }.Nonempty := by
  classical
  obtain ⟨a₀⟩ := E.nonempty_index
  exact ⟨E.successProb (POVM.const a₀), POVM.const a₀, rfl⟩

/-- Every POVM achieves success probability at most `optSuccessProb E`. -/
theorem QuantumEnsemble.successProb_le_optSuccessProb (E : QuantumEnsemble α ι) (M : POVM α ι) :
    E.successProb M ≤ E.optSuccessProb :=
  le_csSup E.bddAbove_successProb_set ⟨M, rfl⟩

/-- An upper bound holding for all POVMs bounds `optSuccessProb E`. -/
theorem QuantumEnsemble.optSuccessProb_le_of_forall (E : QuantumEnsemble α ι) {c : ℝ}
    (hc : ∀ M : POVM α ι, E.successProb M ≤ c) : E.optSuccessProb ≤ c :=
  csSup_le E.nonempty_successProb_set fun _ ⟨M, hM⟩ ↦ hM ▸ hc M

/-- `optSuccessProb E` is nonnegative. -/
theorem QuantumEnsemble.optSuccessProb_nonneg (E : QuantumEnsemble α ι) :
    0 ≤ E.optSuccessProb := by
  classical
  obtain ⟨a₀⟩ := E.nonempty_index
  exact (E.successProb_nonneg (POVM.const a₀)).trans (E.successProb_le_optSuccessProb _)

/-- `optSuccessProb E` is at most `1`. -/
theorem QuantumEnsemble.optSuccessProb_le_one (E : QuantumEnsemble α ι) :
    E.optSuccessProb ≤ 1 :=
  E.optSuccessProb_le_of_forall fun M ↦ E.successProb_le_one M

/-- Unitary conjugation of an ensemble `ρ_a ↦ U ρ_a Uᴴ`. -/
noncomputable def QuantumEnsemble.conjUnitary (E : QuantumEnsemble α ι)
    (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ) : QuantumEnsemble α ι where
  prob := E.prob
  state a := U * E.state a * Uᴴ
  prob_nonneg := E.prob_nonneg
  sum_prob := E.sum_prob
  isDensityMatrix a := (E.isDensityMatrix a).conj_unitary hU

/-- Unitary conjugation preserves prior probabilities. -/
@[simp]
theorem QuantumEnsemble.conjUnitary_prob (E : QuantumEnsemble α ι)
    (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ) (a : α) :
    (E.conjUnitary U hU).prob a = E.prob a := by rfl

/-- Unitary conjugation acts on states by `U * E.state a * Uᴴ`. -/
@[simp]
theorem QuantumEnsemble.conjUnitary_state (E : QuantumEnsemble α ι)
    (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ) (a : α) :
    (E.conjUnitary U hU).state a = U * E.state a * Uᴴ := by rfl

/-- Unitary conjugation of an ensemble leaves `optSuccessProb` invariant. -/
theorem QuantumEnsemble.optSuccessProb_conjUnitary (E : QuantumEnsemble α ι)
    (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ) :
    (E.conjUnitary U hU).optSuccessProb = E.optSuccessProb := by
  have hUstar : Uᴴ ∈ unitaryGroup ι ℂ := by
    simpa [star_eq_conjTranspose] using Unitary.star_mem hU
  apply le_antisymm
  · refine (E.conjUnitary U hU).optSuccessProb_le_of_forall fun M ↦ ?_
    have heq : (E.conjUnitary U hU).successProb M = E.successProb (M.comap U hU) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [POVM.densityProb_comap hU M (E.state a) a]
      simp [QuantumEnsemble.conjUnitary, densityConj_apply]
    rw [heq]
    exact E.successProb_le_optSuccessProb (M.comap U hU)
  · refine E.optSuccessProb_le_of_forall fun M ↦ ?_
    have heq : E.successProb M = (E.conjUnitary U hU).successProb (M.comap Uᴴ hUstar) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [POVM.densityProb_comap hUstar M]
      have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
      have hconj : densityConj Uᴴ ((E.conjUnitary U hU).state a) = E.state a := by
        rw [densityConj_apply, conjUnitary, conjTranspose_conjTranspose]
        simp only [← Matrix.mul_assoc, hUU, Matrix.one_mul]
        rw [Matrix.mul_assoc, hUU, Matrix.mul_one]
      rw [hconj]
      rfl
    rw [heq]
    exact (E.conjUnitary U hU).successProb_le_optSuccessProb _

/-! ### Pretty Good Measurement (PGM) -/

/-- The raw PGM operator `M_a^{PGM} = ρ_avg^{-1/2} (p_a ρ_a) ρ_avg^{-1/2}` (`eq:pgm-operators`). -/
noncomputable def QuantumEnsemble.pgmOperator (E : QuantumEnsemble α ι) (a : α) : Matrix ι ι ℂ :=
  posSemidefInvSqrt E.avgState * E.weightedState a * posSemidefInvSqrt E.avgState

/-- Formula for `pgmOperator` in terms of `posSemidefInvSqrt E.avgState` and `weightedState`. -/
theorem QuantumEnsemble.pgmOperator_eq (E : QuantumEnsemble α ι) (a : α) :
    E.pgmOperator a =
      posSemidefInvSqrt E.avgState * E.weightedState a * posSemidefInvSqrt E.avgState := by rfl

/-- Each raw PGM operator is positive semidefinite. -/
theorem QuantumEnsemble.posSemidef_pgmOperator (E : QuantumEnsemble α ι) (a : α) :
    (E.pgmOperator a).PosSemidef := by
  have hH : (posSemidefInvSqrt E.avgState)ᴴ = posSemidefInvSqrt E.avgState :=
    posSemidef_posSemidefInvSqrt.isHermitian.eq
  have heq : E.pgmOperator a =
      posSemidefInvSqrt E.avgState * E.weightedState a * (posSemidefInvSqrt E.avgState)ᴴ := by
    rw [pgmOperator, hH]
  rw [heq]
  exact (E.posSemidef_weightedState a).mul_mul_conjTranspose_same _

/-- The raw PGM operators sum to the support projection of `ρ_avg`. -/
theorem QuantumEnsemble.sum_pgmOperator (E : QuantumEnsemble α ι) :
    ∑ a, E.pgmOperator a = supportProj E.avgState := by
  simp only [pgmOperator, ← Finset.mul_sum, ← Finset.sum_mul]
  exact posSemidefInvSqrt_mul_self_mul_invSqrt E.isDensityMatrix_avgState.posSemidef

/-- The pretty good measurement as a genuine POVM on `ℂ^ι`, completed on `ker(ρ_avg)` by
`|α|⁻¹ (1 - Π_{ρ_avg})`. On `supp(ρ_avg)` (and identically whenever `ρ_avg` is positive definite),
its effects coincide with `pgmOperator`. -/
noncomputable def QuantumEnsemble.pgmPOVM (E : QuantumEnsemble α ι) : POVM α ι where
  effect a :=
    E.pgmOperator a + ((Fintype.card α : ℝ)⁻¹ : ℂ) • (1 - supportProj E.avgState)
  posSemidef a := by
    have hcard : 0 ≤ (Fintype.card α : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    have hker : (((Fintype.card α : ℝ)⁻¹ : ℂ) • (1 - supportProj E.avgState)).PosSemidef := by
      have h : ((Fintype.card α : ℝ)⁻¹ : ℂ) • (1 - supportProj E.avgState) =
          (Fintype.card α : ℝ)⁻¹ • (1 - supportProj E.avgState) := by
        ext i j; simp [Complex.real_smul]
      rw [h]
      exact (posSemidef_one_sub_supportProj E.isDensityMatrix_avgState.posSemidef).smul hcard
    exact (E.posSemidef_pgmOperator a).add hker
  sum_effect := by
    have : Nonempty α := E.nonempty_index
    have hcard_ne : (Fintype.card α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [Finset.sum_add_distrib, E.sum_pgmOperator, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Complex.ofReal_natCast,
      mul_inv_cancel₀ hcard_ne, one_smul, add_sub_cancel]

/-- When `ρ_avg` is positive definite, `pgmPOVM` has effects literally equal to `pgmOperator`. -/
theorem QuantumEnsemble.pgmPOVM_effect_of_posDef (E : QuantumEnsemble α ι)
    (hpos : E.avgState.PosDef) (a : α) :
    E.pgmPOVM.effect a = E.pgmOperator a := by
  simp [pgmPOVM, supportProj_eq_one_of_posDef hpos]

/-- Multiplying `E.weightedState a` on the right by `E.pgmPOVM.effect a` kills the kernel completion
term and leaves `E.weightedState a * E.pgmOperator a`. -/
theorem QuantumEnsemble.weightedState_mul_pgmPOVM_effect (E : QuantumEnsemble α ι) (a : α) :
    E.weightedState a * E.pgmPOVM.effect a = E.weightedState a * E.pgmOperator a := by
  have hker : E.weightedState a * (1 - supportProj E.avgState) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one,
      mul_supportProj_eq_self_of_le E.isDensityMatrix_avgState.posSemidef
        (E.posSemidef_weightedState a) (E.weightedState_le_avgState a), sub_self]
  simp only [pgmPOVM, Matrix.mul_add, Matrix.mul_smul, hker, smul_zero, add_zero]

/-- The success probability achieved by the pretty good measurement. -/
noncomputable def QuantumEnsemble.pgmSuccessProb (E : QuantumEnsemble α ι) : ℝ :=
  E.successProb E.pgmPOVM

/-- Equation expressing `pgmSuccessProb` as the success probability of `pgmPOVM`. -/
theorem QuantumEnsemble.pgmSuccessProb_eq (E : QuantumEnsemble α ι) :
    E.pgmSuccessProb = E.successProb E.pgmPOVM := by rfl

/-- The kernel completion term contributes zero to the PGM success probability, so
`pgmSuccessProb E = ∑ a, Re Tr(pgmOperator E a * weightedState E a)`. -/
theorem QuantumEnsemble.pgmSuccessProb_eq_sum_pgmOperator (E : QuantumEnsemble α ι) :
    E.pgmSuccessProb = ∑ a, (E.pgmOperator a * E.weightedState a).trace.re := by
  rw [pgmSuccessProb, successProb_eq_sum_re_trace]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hker : (1 - supportProj E.avgState) * E.weightedState a = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul,
      supportProj_mul_eq_self_of_le E.isDensityMatrix_avgState.posSemidef
        (E.posSemidef_weightedState a) (E.weightedState_le_avgState a), sub_self]
  simp only [pgmPOVM, Matrix.add_mul, Matrix.smul_mul, hker, smul_zero, add_zero]

/-! ### Two-State Holevo-Helstrom Bound for Arbitrary Priors (`eq:tracenorm`) -/

/-- For any two-state quantum ensemble `{(p₀, σ₀), (p₁, σ₁)}`, the optimal minimum-error
discrimination probability is `1/2 + ‖p₀ σ₀ - p₁ σ₁‖₁ / 2` (`eq:tracenorm`). -/
theorem helstrom_two_state_optSuccessProb (E : QuantumEnsemble Bool ι) :
    E.optSuccessProb =
      1 / 2 + (E.weightedState false - E.weightedState true).traceNorm / 2 := by
  let A₀ := E.weightedState false
  let A₁ := E.weightedState true
  have hA₀ : A₀.PosSemidef := E.posSemidef_weightedState false
  have hA₁ : A₁.PosSemidef := E.posSemidef_weightedState true
  have hΔ : (A₀ - A₁).IsHermitian := hA₀.isHermitian.sub hA₁.isHermitian
  have hsum_tr : (A₀ + A₁).trace.re = 1 := by
    have htr := E.isDensityMatrix_avgState.trace_eq_one
    rw [QuantumEnsemble.avgState, Fintype.sum_bool, add_comm] at htr
    simpa [A₀, A₁] using congrArg Complex.re htr
  apply le_antisymm
  · refine E.optSuccessProb_le_of_forall fun M ↦ ?_
    rw [E.successProb_eq_sum_re_trace, Fintype.sum_bool]
    have hMsum : M.effect false + M.effect true = 1 := by
      have h := M.sum_effect
      rw [Fintype.sum_bool, add_comm] at h
      exact h
    let O : Matrix ι ι ℂ := M.effect false - M.effect true
    have hO_eq : M.effect false * A₀ + M.effect true * A₁ =
        (2⁻¹ : ℂ) • ((A₀ + A₁) + O * (A₀ - A₁)) := by
      have hMf : M.effect false = (2⁻¹ : ℂ) • (1 + O) := by
        have : (1 : Matrix ι ι ℂ) + O = (2 : ℂ) • M.effect false := by
          rw [← hMsum]; dsimp only [O]; rw [two_smul]; abel
        rw [this, smul_smul]; norm_num
      have hMt : M.effect true = (2⁻¹ : ℂ) • (1 - O) := by
        have : (1 : Matrix ι ι ℂ) - O = (2 : ℂ) • M.effect true := by
          rw [← hMsum]; dsimp only [O]; rw [two_smul]; abel
        rw [this, smul_smul]; norm_num
      rw [hMf, hMt]
      simp only [Matrix.smul_mul, ← smul_add]
      congr 1
      noncomm_ring
    have hre_eq : (M.effect true * A₁).trace.re + (M.effect false * A₀).trace.re =
        ((A₀ + A₁).trace.re + (O * (A₀ - A₁)).trace.re) / 2 := by
      rw [add_comm, ← Complex.add_re, ← Matrix.trace_add, hO_eq, Matrix.trace_smul,
        Matrix.trace_add, smul_eq_mul]
      simp [Complex.mul_re]
      ring
    rw [hre_eq, hsum_tr]
    have hO_le : (O * (A₀ - A₁)).trace.re ≤ (A₀ - A₁).traceNorm := by
      let U := hΔ.eigenvectorUnitary
      let e := hΔ.eigenvalues
      let O' : Matrix ι ι ℂ := Unitary.conjStarAlgAut ℂ _ (star U) O
      have hconj : (O * (A₀ - A₁)).trace = (O' * diagonal fun i ↦ (e i : ℂ)).trace := by
        rw [← trace_conjStarAlgAut (star U) (O * (A₀ - A₁)), map_mul]
        exact congrArg (fun X ↦ (O' * X).trace) hΔ.conjStarAlgAut_star_eigenvectorUnitary
      rw [hconj, hΔ.traceNorm_eq_sum_abs_eigenvalues]
      have htr_diag : (O' * diagonal fun i ↦ (e i : ℂ)).trace.re =
          ∑ i : ι, (O' i i).re * e i := by
        rw [Matrix.trace, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Matrix.diag_apply, Matrix.mul_diagonal, Complex.mul_re]
      rw [htr_diag]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hO'_bound : |(O' i i).re| ≤ 1 := by
        have hpos1 : (1 - O').PosSemidef := by
          have h1 : (1 : Matrix ι ι ℂ) - O = (2 : ℂ) • M.effect true := by
            rw [← hMsum]; dsimp only [O]; rw [two_smul]; abel
          have hpsd : (1 - O).PosSemidef := by
            rw [h1]
            have : (2 : ℂ) • M.effect true = (2 : ℝ) • M.effect true := by
              ext p q; simp [Complex.real_smul]
            rw [this]
            exact (M.posSemidef true).smul (by norm_num)
          have hmap : 1 - O' = Unitary.conjStarAlgAut ℂ _ (star U) (1 - O) := by
            simp [O', map_sub, map_one]
          rw [hmap, Unitary.conjStarAlgAut_apply]
          exact hpsd.mul_mul_conjTranspose_same _
        have hpos2 : (1 + O').PosSemidef := by
          have h1 : (1 : Matrix ι ι ℂ) + O = (2 : ℂ) • M.effect false := by
            rw [← hMsum]; dsimp only [O]; rw [two_smul]; abel
          have hpsd : (1 + O).PosSemidef := by
            rw [h1]
            have : (2 : ℂ) • M.effect false = (2 : ℝ) • M.effect false := by
              ext p q; simp [Complex.real_smul]
            rw [this]
            exact (M.posSemidef false).smul (by norm_num)
          have hmap : 1 + O' = Unitary.conjStarAlgAut ℂ _ (star U) (1 + O) := by
            simp [O', map_add, map_one]
          rw [hmap, Unitary.conjStarAlgAut_apply]
          exact hpsd.mul_mul_conjTranspose_same _
        have hle1 : (O' i i).re ≤ 1 := by
          have h := (Complex.nonneg_iff.mp (hpos1.diag_nonneg (i := i))).1
          simp only [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re,
            sub_nonneg] at h
          exact h
        have hge1 : -1 ≤ (O' i i).re := by
          have h := (Complex.nonneg_iff.mp (hpos2.diag_nonneg (i := i))).1
          simp only [Matrix.add_apply, Matrix.one_apply_eq, Complex.add_re, Complex.one_re] at h
          linarith
        exact abs_le.mpr ⟨hge1, hle1⟩
      calc
        (O' i i).re * e i ≤ |(O' i i).re * e i| := le_abs_self _
        _ = |(O' i i).re| * |e i| := abs_mul _ _
        _ ≤ 1 * |e i| := mul_le_mul_of_nonneg_right hO'_bound (abs_nonneg _)
        _ = |e i| := one_mul _
    linarith
  · have hval : E.successProb (helstromPOVM hΔ) = 1 / 2 + (A₀ - A₁).traceNorm / 2 := by
      rw [E.successProb_eq_sum_re_trace, Fintype.sum_bool]
      simp only [helstromPOVM_effect, Bool.cond_true, Bool.cond_false]
      have hcomb : ((2⁻¹ : ℂ) • (1 + helstromObservable hΔ)) * A₀ +
          ((2⁻¹ : ℂ) • (1 - helstromObservable hΔ)) * A₁ =
          (2⁻¹ : ℂ) • ((A₀ + A₁) + helstromObservable hΔ * (A₀ - A₁)) := by
        simp only [Matrix.smul_mul, ← smul_add]
        congr 1
        noncomm_ring
      rw [add_comm, ← Complex.add_re, ← Matrix.trace_add]
      change (((2⁻¹ : ℂ) • (1 + helstromObservable hΔ)) * A₀ +
        ((2⁻¹ : ℂ) • (1 - helstromObservable hΔ)) * A₁).trace.re = _
      rw [hcomb, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul]
      have hre : ((2⁻¹ : ℂ) * ((A₀ + A₁).trace + (helstromObservable hΔ * (A₀ - A₁)).trace)).re =
          ((A₀ + A₁).trace.re + (helstromObservable hΔ * (A₀ - A₁)).trace.re) / 2 := by
        simp [Complex.mul_re]; ring
      rw [hre, hsum_tr, re_trace_helstromObservable_mul_sub hΔ]
      ring
    rw [← hval]
    exact E.successProb_le_optSuccessProb (helstromPOVM hΔ)

/-! ### Barnum-Knill Inequality (`thm:barnum-knill`) -/

omit [DecidableEq ι] in
private theorem hilbert_schmidt_cauchy_schwarz {κ : Type*} [Fintype κ]
    (A B : κ → Matrix ι ι ℂ) (hA : ∀ k, (A k).IsHermitian) (hB : ∀ k, (B k).IsHermitian) :
    (∑ k, (A k * B k).trace.re) ^ 2 ≤
      (∑ k, (A k * A k).trace.re) * (∑ k, (B k * B k).trace.re) := by
  let u : EuclideanSpace ℂ (κ × ι × ι) := WithLp.toLp 2 fun p ↦ A p.1 p.2.1 p.2.2
  let v : EuclideanSpace ℂ (κ × ι × ι) := WithLp.toLp 2 fun p ↦ B p.1 p.2.1 p.2.2
  have hinner : (inner ℂ u v).re = ∑ k, (A k * B k).trace.re := by
    rw [PiLp.inner_apply, Complex.re_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hAij : star (A k i j) = A k j i := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (hA k).eq j) i
    change ((B k i j) * star (A k i j)).re = (A k j i * B k i j).re
    rw [hAij, mul_comm]
  have hnorm_u : ‖u‖ ^ 2 = ∑ k, (A k * A k).trace.re := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fintype.sum_prod_type, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hAji : A k j i = star (A k i j) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun (hA k).eq j) i).symm
    rw [hAji, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hnorm_v : ‖v‖ ^ 2 = ∑ k, (B k * B k).trace.re := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fintype.sum_prod_type, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hBji : B k j i = star (B k i j) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun (hB k).eq j) i).symm
    rw [hBji, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hcs : |(inner ℂ u v).re| ≤ ‖u‖ * ‖v‖ :=
    (Complex.abs_re_le_norm _).trans (norm_inner_le_norm u v)
  have hsq : ((inner ℂ u v).re) ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
  rw [hinner, mul_pow, hnorm_u, hnorm_v] at hsq
  exact hsq

/-- **Barnum-Knill inequality** (`thm:barnum-knill`, Barnum & Knill 2002): for any finite ensemble
`E` of quantum states, the pretty good measurement satisfies `P_opt ^ 2 ≤ P_PGM ≤ P_opt`. -/
theorem barnum_knill_inequality (E : QuantumEnsemble α ι) :
    E.optSuccessProb ^ 2 ≤ E.pgmSuccessProb ∧ E.pgmSuccessProb ≤ E.optSuccessProb := by
  classical
  refine ⟨?_, E.successProb_le_optSuccessProb E.pgmPOVM⟩
  have hρ : E.avgState.PosSemidef := E.isDensityMatrix_avgState.posSemidef
  let Q := posSemidefFourthRoot E.avgState
  let Qinv := posSemidefInvFourthRoot E.avgState
  let R := CFC.sqrt E.avgState
  let Rinv := posSemidefInvSqrt E.avgState
  have hQ_psd : Q.PosSemidef := posSemidef_posSemidefFourthRoot
  have hQinv_psd : Qinv.PosSemidef := posSemidef_posSemidefInvFourthRoot
  have hR_psd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hbound : ∀ M : POVM α ι, E.successProb M ≤ Real.sqrt E.pgmSuccessProb := by
    intro M
    let A : α → Matrix ι ι ℂ := fun a ↦ Q * M.effect a * Q
    let B : α → Matrix ι ι ℂ := fun a ↦ Qinv * E.weightedState a * Qinv
    have hA_herm : ∀ a, (A a).IsHermitian := fun a ↦ by
      have h := (M.posSemidef a).mul_mul_conjTranspose_same Q
      rw [hQ_psd.isHermitian.eq] at h
      exact h.isHermitian
    have hB_herm : ∀ a, (B a).IsHermitian := fun a ↦ by
      have h := (E.posSemidef_weightedState a).mul_mul_conjTranspose_same Qinv
      rw [hQinv_psd.isHermitian.eq] at h
      exact h.isHermitian
    have hAB : ∑ a, (A a * B a).trace.re = E.successProb M := by
      rw [E.successProb_eq_sum_re_trace]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have htr : (A a * B a).trace = (M.effect a * E.weightedState a).trace := by
        dsimp only [A, B]
        calc
          (Q * M.effect a * Q * (Qinv * E.weightedState a * Qinv)).trace
              = ((Q * M.effect a * Q * (Qinv * E.weightedState a)) * Qinv).trace := by
                simp only [Matrix.mul_assoc]
          _ = (Qinv * (Q * M.effect a * Q * (Qinv * E.weightedState a))).trace :=
                Matrix.trace_mul_comm _ _
          _ = ((Qinv * Q) * M.effect a * (Q * Qinv) * E.weightedState a).trace := by
                simp only [Matrix.mul_assoc]
          _ = (supportProj E.avgState * M.effect a * supportProj E.avgState *
                E.weightedState a).trace := by
                rw [posSemidefInvFourthRoot_mul_fourthRoot hρ,
                  posSemidefFourthRoot_mul_invFourthRoot hρ]
          _ = (supportProj E.avgState * (M.effect a * supportProj E.avgState *
                E.weightedState a)).trace := by
                simp only [Matrix.mul_assoc]
          _ = ((M.effect a * supportProj E.avgState * E.weightedState a) *
                supportProj E.avgState).trace := Matrix.trace_mul_comm _ _
          _ = (M.effect a * (supportProj E.avgState * E.weightedState a *
                supportProj E.avgState)).trace := by
                simp only [Matrix.mul_assoc]
          _ = (M.effect a * E.weightedState a).trace := by
                rw [supportProj_mul_eq_self_of_le hρ (E.posSemidef_weightedState a)
                  (E.weightedState_le_avgState a),
                  mul_supportProj_eq_self_of_le hρ (E.posSemidef_weightedState a)
                    (E.weightedState_le_avgState a)]
      rw [htr]
    have hBB : ∑ a, (B a * B a).trace.re = E.pgmSuccessProb := by
      rw [E.pgmSuccessProb_eq_sum_pgmOperator]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have htr : (B a * B a).trace = (E.pgmOperator a * E.weightedState a).trace := by
        dsimp only [B, QuantumEnsemble.pgmOperator]
        calc
          (Qinv * E.weightedState a * Qinv * (Qinv * E.weightedState a * Qinv)).trace
              = ((Qinv * E.weightedState a * Qinv * (Qinv * E.weightedState a)) * Qinv).trace := by
                simp only [Matrix.mul_assoc]
          _ = (Qinv * (Qinv * E.weightedState a * Qinv * (Qinv * E.weightedState a))).trace :=
                Matrix.trace_mul_comm _ _
          _ = ((Qinv * Qinv) * E.weightedState a * (Qinv * Qinv) * E.weightedState a).trace := by
                simp only [Matrix.mul_assoc]
          _ = (Rinv * E.weightedState a * Rinv * E.weightedState a).trace := by
                rw [posSemidefInvFourthRoot_mul_self hρ]
      rw [htr]
    have hAA : ∑ a, (A a * A a).trace.re ≤ 1 := by
      have hle : ∀ a, (A a * A a).trace.re ≤ (M.effect a * E.avgState).trace.re := by
        intro a
        have htr : (A a * A a).trace = (M.effect a * (R * M.effect a * R)).trace := by
          dsimp only [A]
          calc
            (Q * M.effect a * Q * (Q * M.effect a * Q)).trace
                = ((Q * M.effect a * Q * (Q * M.effect a)) * Q).trace := by
                  simp only [Matrix.mul_assoc]
            _ = (Q * (Q * M.effect a * Q * (Q * M.effect a))).trace :=
                  Matrix.trace_mul_comm _ _
            _ = ((Q * Q) * (M.effect a * (Q * Q) * M.effect a)).trace := by
                  simp only [Matrix.mul_assoc]
            _ = ((M.effect a * (Q * Q) * M.effect a) * (Q * Q)).trace :=
                  Matrix.trace_mul_comm _ _
            _ = (M.effect a * ((Q * Q) * M.effect a * (Q * Q))).trace := by
                  simp only [Matrix.mul_assoc]
            _ = (M.effect a * (R * M.effect a * R)).trace := by
                  rw [posSemidefFourthRoot_mul_self hρ]
        rw [htr]
        have hdiff_M : (1 - M.effect a).PosSemidef := by
          have hsum := M.sum_effect
          have h1 : 1 - M.effect a = ∑ b ∈ Finset.univ.erase a, M.effect b := by
            rw [← hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), add_sub_cancel_left]
          rw [h1]
          exact Matrix.posSemidef_sum _ fun b _ ↦ M.posSemidef b
        have hdiff_R : (E.avgState - R * M.effect a * R).PosSemidef := by
          have hR2 : R * R = E.avgState := CFC.sqrt_mul_sqrt_self _ hρ.nonneg
          have h : E.avgState - R * M.effect a * R = R * (1 - M.effect a) * Rᴴ := by
            rw [hR_psd.isHermitian.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hR2]
          rw [h]
          exact hdiff_M.mul_mul_conjTranspose_same R
        have hnn : 0 ≤ (M.effect a * (E.avgState - R * M.effect a * R)).trace.re :=
          (Complex.nonneg_iff.mp ((M.posSemidef a).trace_mul_nonneg hdiff_R)).1
        rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at hnn
        linarith
      calc
        ∑ a, (A a * A a).trace.re ≤ ∑ a, (M.effect a * E.avgState).trace.re :=
          Finset.sum_le_sum fun a _ ↦ hle a
        _ = ((∑ a, M.effect a) * E.avgState).trace.re := by
          rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul]
        _ = 1 := by
          rw [M.sum_effect, Matrix.one_mul, E.isDensityMatrix_avgState.trace_eq_one, Complex.one_re]
    have hcs := hilbert_schmidt_cauchy_schwarz A B hA_herm hB_herm
    rw [hAB, hBB] at hcs
    have hpgm_nn : 0 ≤ E.pgmSuccessProb := E.successProb_nonneg E.pgmPOVM
    have hsq : E.successProb M ^ 2 ≤ E.pgmSuccessProb :=
      hcs.trans (by nlinarith)
    exact Real.le_sqrt_of_sq_le hsq
  have hopt_le : E.optSuccessProb ≤ Real.sqrt E.pgmSuccessProb :=
    E.optSuccessProb_le_of_forall hbound
  have hpgm_nn : 0 ≤ E.pgmSuccessProb := E.successProb_nonneg E.pgmPOVM
  calc
    E.optSuccessProb ^ 2 ≤ (Real.sqrt E.pgmSuccessProb) ^ 2 :=
      pow_le_pow_left₀ E.optSuccessProb_nonneg hopt_le 2
    _ = E.pgmSuccessProb := Real.sq_sqrt hpgm_nn

end QuantumEnsemblePOVM

end Papers.arxiv_2603_05452
