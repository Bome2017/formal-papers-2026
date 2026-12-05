module

/- Source paper attribution (adapted work):
Authors/Creators: Joaquín Menacho, Marta Pellicer, J. Solà-Morales
Title: On the rate of convergence to steady state in a linear chromatography model
Source: arXiv:2605.15973, https://arxiv.org/abs/2605.15973
Copyright (c) 2026 Joaquín Menacho, Marta Pellicer, J. Solà-Morales
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
  legalcode: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of Warranties: Provided without warranties (CC BY 4.0 Section 5).
Modifications: Adapted into a Lean 4 formalization from the source preprint;
  no endorsement by the original authors is implied. -/

public import Papers.arxiv_2605_15973.Energy
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Return Map, Characteristic Function, and Zone Modal Expansion for the TMB Operator

Spatial ODE system matrices `F_i(λ)`, zone fundamental matrices `M_i(λ, x)` and `M_i(λ)`, port
jump matrices, the `2 × 2` return map `C(λ)`, characteristic function `Δ(λ)`, equivalence between
eigenvalues of `tmbOperatorComplex v R P` (and `tmbOperatorReal v R P`) and roots of `Δ(λ) = 0`,
Liouville determinant identities, zone eigenvalues `ν_{i,1}(λ), ν_{i,2}(λ)`, eigenvectors, and the
two-mode general zone solution (`arXiv:2605.15973`, Section 3).

## Main declarations

* **Zone ODE and return map**: `zoneMatrix`, `zoneAlpha`, `zoneBeta`, `trace_zoneMatrix`,
  `det_zoneMatrix`, `fundamentalMatrixAt`, `fundamentalMatrix`, `portJumpMatrix`, `returnMatrix`,
  `returnMatrix_eq_at_endpoints`, `charDelta`, `charDelta_eq_neg_det_sub_one`,
  `charDelta_eq_neg_det_one_sub`.
* **Determinant formulas and port ratio**: `det_fundamentalMatrix`, `det_returnMatrix_alpha`,
  `det_returnMatrix`, `portVelocityRatio_le_one`, `portVelocityRatio_lt_one`.
* **Eigenvalue equivalence**: `eigenfunction_zone_eq_fundamentalMatrixAt`,
  `hasEigenvalue_iff_charDelta_eq_zero`, `hasRealEigenvalue_iff_charDelta_eq_zero`.
* **Zone characteristic roots and modal expansion**: `zoneDiscriminant`, `zoneEigenvalue1`,
  `zoneEigenvalue2`, `zonePhi1`, `zonePhi2`, `zoneEigenvector1`, `zoneEigenvector2`,
  `zoneMatrix_mulVec_zoneEigenvector1`, `zoneMatrix_mulVec_zoneEigenvector2`, `zoneModalSolution`,
  `existsUnique_zoneModalSolution_of_ne`.

## Source correspondence

* Section 3, `\eqref{eq:C}`, `\eqref{eq:f}`, `\eqref{simpleC}`: `fundamentalMatrixAt`,
  `fundamentalMatrix`, `portJumpMatrix`, `returnMatrix`, `returnMatrix_eq_at_endpoints`,
  `charDelta`, `charDelta_eq_neg_det_sub_one`, `hasEigenvalue_iff_charDelta_eq_zero`.
* Section 3, `\eqref{detC}`, `\eqref{alpha}`, `\eqref{eq:detC2}`: `zoneAlpha`,
  `det_returnMatrix_alpha`, `det_returnMatrix`, `portVelocityRatio_lt_one`.
* Section 3, `\eqref{eq:nu}`, `\eqref{eq:beta}`, `\eqref{eq:fupA}`: `zoneBeta`,
  `zoneDiscriminant`, `zoneEigenvalue1`, `zoneEigenvalue2`, `zoneEigenvector1`, `zoneEigenvector2`,
  `zoneModalSolution`, `existsUnique_zoneModalSolution_of_ne`.
-/

@[expose] public section

namespace Papers.arxiv_2605_15973

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace Interval Matrix Matrix.Norms.Operator Topology

/-! ### 1. Matrix Exponential Entrywise Calculus and Liouville's Formula for `2 × 2` Matrices -/

private noncomputable def matrixEntryCLM (r c : Fin 2) :
    Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun B ↦ B r c
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun B ↦ by change ‖B r c‖ ≤ 1 * ‖B‖; simpa using Matrix.norm_apply_le_linfty_opNorm B r c

private lemma hasDerivAt_exp_smul_entry_right (A : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ)
    (r c : Fin 2) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) r c)
      ((NormedSpace.exp (t • A) * A) r c) t :=
  (matrixEntryCLM r c).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const A t)

private lemma hasDerivAt_exp_smul_entry_left (A : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ)
    (r c : Fin 2) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) r c)
      ((A * NormedSpace.exp (t • A)) r c) t :=
  (matrixEntryCLM r c).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' A t)

private lemma exp_add_smul_matrix (A : Matrix (Fin 2) (Fin 2) ℂ) (s t : ℝ) :
    NormedSpace.exp ((s + t) • A) = NormedSpace.exp (s • A) * NormedSpace.exp (t • A) := by
  rw [add_smul]
  exact Matrix.exp_add_of_commute (s • A) (t • A) (((Commute.refl A).smul_left s).smul_right t)

private lemma exp_smul_mul_exp_neg_smul (A : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ) :
    NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A) = 1 := by
  rw [← exp_add_smul_matrix, add_neg_cancel, zero_smul, NormedSpace.exp_zero]

private lemma exp_neg_smul_mul_exp_smul (A : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ) :
    NormedSpace.exp ((-t) • A) * NormedSpace.exp (t • A) = 1 := by
  rw [← exp_add_smul_matrix, neg_add_cancel, zero_smul, NormedSpace.exp_zero]

private lemma det_exp_fin_two (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.det (NormedSpace.exp A) = Complex.exp (Matrix.trace A) := by
  let g : ℝ → ℂ := fun t ↦
    Matrix.det (NormedSpace.exp (t • A)) * Complex.exp (-(t : ℂ) * Matrix.trace A)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g 0 t := fun t ↦ by
    have h00 := hasDerivAt_exp_smul_entry_right A t 0 0
    have h01 := hasDerivAt_exp_smul_entry_right A t 0 1
    have h10 := hasDerivAt_exp_smul_entry_right A t 1 0
    have h11 := hasDerivAt_exp_smul_entry_right A t 1 1
    have hdet : HasDerivAt (fun s : ℝ ↦ Matrix.det (NormedSpace.exp (s • A)))
        (Matrix.det (NormedSpace.exp (t • A)) * Matrix.trace A) t := by
      have hd := (h00.mul h11).sub (h01.mul h10)
      refine (hd.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ Matrix.det_fin_two (NormedSpace.exp (s • A)))
        ).congr_deriv ?_
      simp only [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (-(s : ℂ) * Matrix.trace A))
        (Complex.exp (-(t : ℂ) * Matrix.trace A) * (-Matrix.trace A)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -(s : ℂ) * Matrix.trace A) (-Matrix.trace A) t := by
        simpa using ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
          (hasDerivAt_id t)).neg.mul_const (Matrix.trace A))
      exact hlin.cexp
    exact (hdet.mul hexp).congr_deriv (by ring)
  have hconst : g 1 = g 0 :=
    is_const_of_deriv_eq_zero (fun t ↦ (hg_deriv t).differentiableAt)
      (fun t ↦ (hg_deriv t).deriv) 1 0
  have hg0 : g 0 = 1 := by simp [g]
  have hg1 : g 1 = Matrix.det (NormedSpace.exp A) * Complex.exp (-Matrix.trace A) := by
    simp [g]
  rw [hg1, hg0] at hconst
  calc Matrix.det (NormedSpace.exp A)
      = Matrix.det (NormedSpace.exp A) * Complex.exp (-Matrix.trace A) *
          Complex.exp (Matrix.trace A) := by
        rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    _ = Complex.exp (Matrix.trace A) := by rw [hconst, one_mul]

private lemma det_sub_one_fin_two (B : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.det (B - 1) = 1 - Matrix.trace B + Matrix.det B := by
  simp only [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.sub_apply, Matrix.one_apply,
    Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one]
  ring

private lemma det_one_sub_fin_two (B : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.det (1 - B) = 1 - Matrix.trace B + Matrix.det B := by
  simp only [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.sub_apply, Matrix.one_apply,
    Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one]
  ring

/-! ### 2. Zone Spatial ODE Matrices, Fundamental Matrices, Return Map, and `Δ(λ)` -/

/-- The `2 × 2` first-order spatial ODE coefficient matrix `F_i(λ)` on zone `i` for spectral
parameter `λ`. -/
noncomputable def zoneMatrix (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) (lam : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![-(lam + ((R * P ^ 2 : ℝ) : ℂ)) / (v i : ℂ), ((R * P : ℝ) : ℂ) / (v i : ℂ)],
    ![-((R * P : ℝ) : ℂ), lam + (R : ℂ)] ]

theorem zoneMatrix_def (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) (lam : ℂ) :
    zoneMatrix v R P i lam =
      Matrix.of ![![-(lam + ((R * P ^ 2 : ℝ) : ℂ)) / (v i : ℂ), ((R * P : ℝ) : ℂ) / (v i : ℂ)],
        ![-((R * P : ℝ) : ℂ), lam + (R : ℂ)] ] := rfl

@[simp] theorem zoneMatrix_zero_zero (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) (lam : ℂ) :
    zoneMatrix v R P i lam 0 0 = -(lam + ((R * P ^ 2 : ℝ) : ℂ)) / (v i : ℂ) := rfl

@[simp] theorem zoneMatrix_zero_one (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) (lam : ℂ) :
    zoneMatrix v R P i lam 0 1 = ((R * P : ℝ) : ℂ) / (v i : ℂ) := rfl

@[simp] theorem zoneMatrix_one_zero (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) (lam : ℂ) :
    zoneMatrix v R P i lam 1 0 = -((R * P : ℝ) : ℂ) := rfl

@[simp] theorem zoneMatrix_one_one (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) (lam : ℂ) :
    zoneMatrix v R P i lam 1 1 = lam + (R : ℂ) := rfl

/-- Auxiliary linear polynomial `α_i(λ) = ((v_i - 1) λ + (v_i - P²) R) / 2` determining half the
scaled trace of `F_i(λ)`. -/
noncomputable def zoneAlpha (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) (lam : ℂ) : ℂ :=
  (((v i - 1 : ℝ) : ℂ) * lam + ((v i - P ^ 2 : ℝ) : ℂ) * (R : ℂ)) / 2

theorem zoneAlpha_def (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) (lam : ℂ) :
    zoneAlpha v R P i lam =
      (((v i - 1 : ℝ) : ℂ) * lam + ((v i - P ^ 2 : ℝ) : ℂ) * (R : ℂ)) / 2 := rfl

/-- Auxiliary quadratic polynomial `β(λ) = λ² + λ R (1 + P²)` determining `-v_i det(F_i(λ))`. -/
noncomputable def zoneBeta (R P : ℝ) (lam : ℂ) : ℂ :=
  lam ^ 2 + lam * ((R * (1 + P ^ 2) : ℝ) : ℂ)

theorem zoneBeta_def (R P : ℝ) (lam : ℂ) :
    zoneBeta R P lam = lam ^ 2 + lam * ((R * (1 + P ^ 2) : ℝ) : ℂ) := rfl

/-- Trace of the zone ODE matrix `F_i(λ)` in terms of `α_i(λ) / v_i`. -/
theorem trace_zoneMatrix {v : Fin 4 → ℝ} {i : Fin 4} (hvi : v i ≠ 0) (R P : ℝ) (lam : ℂ) :
    Matrix.trace (zoneMatrix v R P i lam) = 2 * (zoneAlpha v R P i lam / (v i : ℂ)) := by
  have hvc : (v i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hvi
  rw [Matrix.trace_fin_two, zoneMatrix_zero_zero, zoneMatrix_one_one, zoneAlpha_def]
  push_cast
  field_simp [hvc]
  ring

/-- Determinant of the zone ODE matrix `F_i(λ)` in terms of `-β(λ) / v_i`. -/
theorem det_zoneMatrix (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) (lam : ℂ) :
    Matrix.det (zoneMatrix v R P i lam) = -(zoneBeta R P lam / (v i : ℂ)) := by
  rw [Matrix.det_fin_two, zoneMatrix_zero_zero, zoneMatrix_zero_one, zoneMatrix_one_zero,
    zoneMatrix_one_one, zoneBeta_def]
  push_cast
  rcases eq_or_ne (v i : ℂ) 0 with hv0 | hv0
  · simp [hv0]
  · field_simp [hv0]; ring

/-- Fundamental solution matrix `M_i(λ, x) = exp((x - zoneLeft i) F_i(λ))` on zone `i`. -/
noncomputable def fundamentalMatrixAt (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) (lam : ℂ) (x : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  NormedSpace.exp ((x - zoneLeft i) • zoneMatrix v R P i lam)

theorem fundamentalMatrixAt_def (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) (lam : ℂ) (x : ℝ) :
    fundamentalMatrixAt v R P i lam x =
      NormedSpace.exp ((x - zoneLeft i) • zoneMatrix v R P i lam) := rfl

/-- Endpoint transition matrix `M_i(λ) = exp(F_i(λ))` across zone `i` of unit length. -/
noncomputable def fundamentalMatrix (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) (lam : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  NormedSpace.exp (zoneMatrix v R P i lam)

theorem fundamentalMatrix_def (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) (lam : ℂ) :
    fundamentalMatrix v R P i lam = NormedSpace.exp (zoneMatrix v R P i lam) := rfl

@[simp]
theorem fundamentalMatrixAt_zoneLeft (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) (lam : ℂ) :
    fundamentalMatrixAt v R P i lam (zoneLeft i) = 1 := by
  simp [fundamentalMatrixAt_def]

@[simp]
theorem fundamentalMatrixAt_zoneRight (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) (lam : ℂ) :
    fundamentalMatrixAt v R P i lam (zoneRight i) = fundamentalMatrix v R P i lam := by
  rw [fundamentalMatrixAt_def, zoneRight_sub_zoneLeft, one_smul, fundamentalMatrix_def]

/-- Diagonal port transition matrix `diag(v_i / v_j, 1)` relating concentrations across a velocity
discontinuity from zone `i` into zone `j`. -/
noncomputable def portJumpMatrix (v : Fin 4 → ℝ) (i j : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(v i : ℂ) / (v j : ℂ), 1]

theorem portJumpMatrix_def (v : Fin 4 → ℝ) (i j : Fin 4) :
    portJumpMatrix v i j = Matrix.diagonal ![(v i : ℂ) / (v j : ℂ), 1] := rfl

@[simp] theorem portJumpMatrix_zero_zero (v : Fin 4 → ℝ) (i j : Fin 4) :
    portJumpMatrix v i j 0 0 = (v i : ℂ) / (v j : ℂ) := rfl

@[simp] theorem portJumpMatrix_zero_one (v : Fin 4 → ℝ) (i j : Fin 4) :
    portJumpMatrix v i j 0 1 = 0 := rfl

@[simp] theorem portJumpMatrix_one_zero (v : Fin 4 → ℝ) (i j : Fin 4) :
    portJumpMatrix v i j 1 0 = 0 := rfl

@[simp] theorem portJumpMatrix_one_one (v : Fin 4 → ℝ) (i j : Fin 4) :
    portJumpMatrix v i j 1 1 = 1 := rfl

theorem det_portJumpMatrix (v : Fin 4 → ℝ) (i j : Fin 4) :
    Matrix.det (portJumpMatrix v i j) = (v i : ℂ) / (v j : ℂ) := by
  simp [portJumpMatrix_def]

/-- The `2 × 2` Poincaré return map `C(λ)` around the four chromatographic zones starting at
`x = -1⁺` (the left endpoint of zone `1 : Fin 4`). -/
noncomputable def returnMatrix (v : Fin 4 → ℝ) (R P : ℝ) (lam : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  fundamentalMatrix v R P 0 lam * portJumpMatrix v 3 0 *
    fundamentalMatrix v R P 3 lam * fundamentalMatrix v R P 2 lam *
    portJumpMatrix v 1 2 * fundamentalMatrix v R P 1 lam

theorem returnMatrix_def (v : Fin 4 → ℝ) (R P : ℝ) (lam : ℂ) :
    returnMatrix v R P lam =
      fundamentalMatrix v R P 0 lam * portJumpMatrix v 3 0 *
        fundamentalMatrix v R P 3 lam * fundamentalMatrix v R P 2 lam *
        portJumpMatrix v 1 2 * fundamentalMatrix v R P 1 lam := rfl

/-- Expression of the return map `C(λ)` in terms of the zone right-endpoint fundamental matrices
`M_i(λ, zoneRight i)`. -/
theorem returnMatrix_eq_at_endpoints (v : Fin 4 → ℝ) (R P : ℝ) (lam : ℂ) :
    returnMatrix v R P lam =
      fundamentalMatrixAt v R P 0 lam (zoneRight 0) * portJumpMatrix v 3 0 *
        fundamentalMatrixAt v R P 3 lam (zoneRight 3) *
        fundamentalMatrixAt v R P 2 lam (zoneRight 2) *
        portJumpMatrix v 1 2 * fundamentalMatrixAt v R P 1 lam (zoneRight 1) := by
  simp only [fundamentalMatrixAt_zoneRight, returnMatrix_def]

/-- Characteristic function `Δ(λ) = tr(C(λ)) - det(C(λ)) - 1` whose zeros characterize eigenvalues
of the TMB operator. -/
noncomputable def charDelta (v : Fin 4 → ℝ) (R P : ℝ) (lam : ℂ) : ℂ :=
  Matrix.trace (returnMatrix v R P lam) - Matrix.det (returnMatrix v R P lam) - 1

theorem charDelta_def (v : Fin 4 → ℝ) (R P : ℝ) (lam : ℂ) :
    charDelta v R P lam =
      Matrix.trace (returnMatrix v R P lam) - Matrix.det (returnMatrix v R P lam) - 1 := rfl

/-- Equivalent determinant representation `Δ(λ) = -det(C(λ) - I)`. -/
theorem charDelta_eq_neg_det_sub_one (v : Fin 4 → ℝ) (R P : ℝ) (lam : ℂ) :
    charDelta v R P lam = -Matrix.det (returnMatrix v R P lam - 1) := by
  rw [charDelta_def, det_sub_one_fin_two]; ring

/-- Equivalent determinant representation `Δ(λ) = -det(I - C(λ))`. -/
theorem charDelta_eq_neg_det_one_sub (v : Fin 4 → ℝ) (R P : ℝ) (lam : ℂ) :
    charDelta v R P lam = -Matrix.det (1 - returnMatrix v R P lam) := by
  rw [charDelta_def, det_one_sub_fin_two]; ring

/-! ### 3. Liouville Determinant Formulas for `M_i(λ)` and `C(λ)` and Port Velocity Ratio -/

/-- Liouville's formula for the determinant of each zone transition matrix `M_i(λ)`. -/
theorem det_fundamentalMatrix {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i) (R P : ℝ) (i : Fin 4)
    (lam : ℂ) :
    Matrix.det (fundamentalMatrix v R P i lam) =
      Complex.exp (2 * (zoneAlpha v R P i lam / (v i : ℂ))) := by
  rw [fundamentalMatrix_def, det_exp_fin_two, trace_zoneMatrix (hv i).ne']

/-- Closed-form determinant of the return map `C(λ)` in terms of `α_1(λ), ..., α_4(λ)`. -/
theorem det_returnMatrix_alpha {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i) (R P : ℝ) (lam : ℂ) :
    Matrix.det (returnMatrix v R P lam) =
      ((v 1 * v 3 : ℝ) : ℂ) / ((v 0 * v 2 : ℝ) : ℂ) *
        Complex.exp (2 * ∑ i : Fin 4, zoneAlpha v R P i lam / (v i : ℂ)) := by
  have hv0 : (v 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hv 0).ne'
  have hv2 : (v 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hv 2).ne'
  rw [returnMatrix_def]
  simp only [Matrix.det_mul, det_fundamentalMatrix hv, det_portJumpMatrix, Fin.sum_univ_four]
  rw [mul_add, mul_add, mul_add, Complex.exp_add, Complex.exp_add, Complex.exp_add]
  push_cast
  field_simp [hv0, hv2]

/-- Explicit `λ`-linear exponential formula for `det(C(λ))`. -/
theorem det_returnMatrix {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i) (R P : ℝ) (lam : ℂ) :
    Matrix.det (returnMatrix v R P lam) =
      ((v 1 * v 3 : ℝ) : ℂ) / ((v 0 * v 2 : ℝ) : ℂ) *
        Complex.exp (lam * (4 - ∑ i : Fin 4, (1 : ℂ) / (v i : ℂ)) +
          (R : ℂ) * (4 - (P : ℂ) ^ 2 * ∑ i : Fin 4, (1 : ℂ) / (v i : ℂ))) := by
  rw [det_returnMatrix_alpha hv]
  congr 2
  have hterm : ∀ i : Fin 4,
      2 * (zoneAlpha v R P i lam / (v i : ℂ)) =
        lam * (1 - 1 / (v i : ℂ)) + (R : ℂ) * (1 - (P : ℂ) ^ 2 * (1 / (v i : ℂ))) := fun i ↦ by
    have hvi : (v i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hv i).ne'
    rw [zoneAlpha_def]; push_cast; field_simp [hvi]
  rw [Finset.mul_sum]
  simp_rw [hterm, Fin.sum_univ_four]
  ring

/-- Under non-strict dissipative port inequalities, the velocity prefactor `(v₂ v₄) / (v₁ v₃)` in
`det(C(λ))` satisfies `(v₂ v₄) / (v₁ v₃) ≤ 1`. -/
theorem portVelocityRatio_le_one {v : Fin 4 → ℝ} (hv_pos : ∀ i, 0 < v i)
    (hv : IsNonStrictDissipative v) :
    (v 1 * v 3) / (v 0 * v 2) ≤ 1 := by
  rw [div_le_one (mul_pos (hv_pos 0) (hv_pos 2))]
  exact mul_le_mul hv.1 hv.2.2.1 (hv_pos 3).le (hv_pos 0).le

/-- When non-strict dissipative inequalities hold with at least one strict port inequality, the
velocity prefactor satisfies `(v₂ v₄) / (v₁ v₃) < 1`. -/
theorem portVelocityRatio_lt_one {v : Fin 4 → ℝ} (hv_pos : ∀ i, 0 < v i)
    (hv : IsAnyStrictDissipative v) :
    (v 1 * v 3) / (v 0 * v 2) < 1 := by
  rw [div_lt_one (mul_pos (hv_pos 0) (hv_pos 2))]
  rcases hv.2 with hlt | hlt | hlt | hlt
  · calc v 1 * v 3 ≤ v 1 * v 2 := mul_le_mul_of_nonneg_left hv.1.2.2.1 (hv_pos 1).le
      _ < v 0 * v 2 := mul_lt_mul_of_pos_right hlt (hv_pos 2)
  · calc v 1 * v 3 < v 2 * v 3 := mul_lt_mul_of_pos_right hlt (hv_pos 3)
      _ ≤ v 2 * v 0 := mul_le_mul_of_nonneg_left hv.1.2.2.2 (hv_pos 2).le
      _ = v 0 * v 2 := mul_comm _ _
  · calc v 1 * v 3 < v 1 * v 2 := mul_lt_mul_of_pos_left hlt (hv_pos 1)
      _ ≤ v 0 * v 2 := mul_le_mul_of_nonneg_right hv.1.1 (hv_pos 2).le
  · calc v 1 * v 3 < v 1 * v 0 := mul_lt_mul_of_pos_left hlt (hv_pos 1)
      _ ≤ v 2 * v 0 := mul_le_mul_of_nonneg_right hv.1.2.1 (hv_pos 0).le
      _ = v 0 * v 2 := mul_comm _ _

/-! ### 4. Zone `H¹` ODE Uniqueness and Eigenvalue Equivalence `Δ(λ) = 0` -/

private lemma isInH1Interval_of_hasDerivAt_cont {a b : ℝ} {f f' : ℝ → ℂ}
    (hf' : Continuous f') (hd : ∀ x : ℝ, HasDerivAt f (f' x) x) :
    TauCeti.IsInH1Interval a b f := by
  have hfc : Continuous f := Differentiable.continuous fun x : ℝ ↦ (hd x).differentiableAt
  have hlp : MemLp f' 2 (volume.restrict (Set.Ioo a b)) := by
    rw [memLp_two_iff_integrable_sq_norm
      (hf'.continuousOn.mono Set.Ioo_subset_Icc_self
        |>.aestronglyMeasurable measurableSet_Ioo)]
    exact ((hf'.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Set.Ioo_subset_Icc_self
  exact TauCeti.isInH1Interval_of_hasDerivAt_off_countable (s := ∅)
    hfc.continuousOn Set.countable_empty (fun x _ ↦ hd x) hlp

private lemma continuous_exp_smul_entry (A : Matrix (Fin 2) (Fin 2) ℂ) (x₀ : ℝ) (sgn : ℝ)
    (r s : Fin 2) :
    Continuous (fun x : ℝ ↦ NormedSpace.exp ((sgn * (x - x₀)) • A) r s) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ NormedSpace.exp ((sgn * (t - x₀)) • A) r s)
      (sgn • ((NormedSpace.exp ((sgn * (x - x₀)) • A) * A) r s)) x := fun x ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ sgn * (t - x₀)) sgn x := by
      simpa using ((hasDerivAt_id x).sub_const x₀).const_mul sgn
    exact (hasDerivAt_exp_smul_entry_right A (sgn * (x - x₀)) r s).scomp x hlin
  exact Differentiable.continuous fun x : ℝ ↦ (hd x).differentiableAt

private lemma isInH1_system_ode_unique {a b : ℝ} (hab : a < b)
    {c q : ℝ → ℂ} (hc : TauCeti.IsInH1Interval a b c) (hq : TauCeti.IsInH1Interval a b q)
    (F : Matrix (Fin 2) (Fin 2) ℂ)
    (hc_ode : deriv c =ᵐ[volume.restrict (Set.Ioo a b)] fun x ↦ F 0 0 * c x + F 0 1 * q x)
    (hq_ode : deriv q =ᵐ[volume.restrict (Set.Ioo a b)] fun x ↦ F 1 0 * c x + F 1 1 * q x) :
    ∀ x ∈ Set.Icc a b,
      ![c x, q x] = NormedSpace.exp ((x - a) • F) *ᵥ ![c a, q a] := by
  let E : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t ↦ NormedSpace.exp (-(t - a) • F)
  have hE_deriv : ∀ (r s : Fin 2) (t : ℝ),
      HasDerivAt (fun τ ↦ E τ r s) (-(E t * F) r s) t := fun r s t ↦ by
    have hlin : HasDerivAt (fun τ : ℝ ↦ -(τ - a)) (-1) t :=
      (((hasDerivAt_id t).sub_const a).neg).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    have h := (hasDerivAt_exp_smul_entry_right F (-(t - a)) r s).scomp t hlin
    exact (h.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ by simp [E])).congr_deriv (by simp [E])
  have hE_cont' : ∀ r s : Fin 2, Continuous (fun t : ℝ ↦ -(E t * F) r s) := fun r s ↦ by
    have hc0 : Continuous (fun t : ℝ ↦ E t r 0) := by
      simpa [E] using continuous_exp_smul_entry F a (-1) r 0
    have hc1 : Continuous (fun t : ℝ ↦ E t r 1) := by
      simpa [E] using continuous_exp_smul_entry F a (-1) r 1
    have heq : (fun t : ℝ ↦ -(E t * F) r s) =
        fun t ↦ -(E t r 0 * F 0 s + E t r 1 * F 1 s) :=
      funext fun t ↦ by simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [heq]
    exact ((hc0.mul continuous_const).add (hc1.mul continuous_const)).neg
  have hE_ac : ∀ r s : Fin 2, AbsolutelyContinuousOnInterval (fun τ ↦ E τ r s) a b := fun r s ↦
    (isInH1Interval_of_hasDerivAt_cont (hE_cont' r s) (hE_deriv r s)).absolutelyContinuousOnInterval
      hab.le
  have hconst_row : ∀ (r : Fin 2), ∀ x ∈ Set.Icc a b,
      E x r 0 * c x + E x r 1 * q x = E a r 0 * c a + E a r 1 * q a := fun r x hx ↦ by
    have hsub : Set.uIcc a x ⊆ Set.uIcc a b := by
      rw [Set.uIcc_of_le hx.1, Set.uIcc_of_le hab.le]; exact Set.Icc_subset_Icc_right hx.2
    have hderiv_c : ∀ᵐ t, t ∈ Set.uIoc a x → HasDerivAt c (deriv c t) t := by
      filter_upwards [hc.ae_hasDerivAt hab.le] with t ht hmem
      rw [Set.uIoc_of_le hx.1] at hmem
      exact ht (by rw [Set.uIoc_of_le hab.le]; exact Set.Ioc_subset_Ioc_right hx.2 hmem)
    have hderiv_q : ∀ᵐ t, t ∈ Set.uIoc a x → HasDerivAt q (deriv q t) t := by
      filter_upwards [hq.ae_hasDerivAt hab.le] with t ht hmem
      rw [Set.uIoc_of_le hx.1] at hmem
      exact ht (by rw [Set.uIoc_of_le hab.le]; exact Set.Ioc_subset_Ioc_right hx.2 hmem)
    have hibp0 := ((hE_ac r 0).mono hsub).integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
      ((hc.absolutelyContinuousOnInterval hab.le).mono hsub)
      (Filter.Eventually.of_forall fun t _ ↦ hE_deriv r 0 t) hderiv_c
    have hibp1 := ((hE_ac r 1).mono hsub).integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
      ((hq.absolutelyContinuousOnInterval hab.le).mono hsub)
      (Filter.Eventually.of_forall fun t _ ↦ hE_deriv r 1 t) hderiv_q
    have hE0c : ContinuousOn (fun t ↦ E t r 0) (Set.uIcc a x) :=
      ((hE_ac r 0).continuousOn).mono hsub
    have hE1c : ContinuousOn (fun t ↦ E t r 1) (Set.uIcc a x) :=
      ((hE_ac r 1).continuousOn).mono hsub
    have hcc : ContinuousOn c (Set.uIcc a x) :=
      hc.continuousOn.mono (Set.uIcc_of_le hx.1 ▸ Set.Icc_subset_Icc_right hx.2)
    have hqc : ContinuousOn q (Set.uIcc a x) :=
      hq.continuousOn.mono (Set.uIcc_of_le hx.1 ▸ Set.Icc_subset_Icc_right hx.2)
    have hF0c : ContinuousOn (fun t ↦ -(E t * F) r 0) (Set.uIcc a x) := (hE_cont' r 0).continuousOn
    have hF1c : ContinuousOn (fun t ↦ -(E t * F) r 1) (Set.uIcc a x) := (hE_cont' r 1).continuousOn
    have hi1 : IntervalIntegrable (fun t ↦ E t r 0 * deriv c t) volume a x :=
      ((hc.intervalIntegrable_deriv hab.le).mono_set hsub).continuousOn_mul hE0c
    have hi2 : IntervalIntegrable (fun t ↦ -(E t * F) r 0 * c t) volume a x :=
      ContinuousOn.intervalIntegrable (hF0c.mul hcc)
    have hi3 : IntervalIntegrable (fun t ↦ E t r 1 * deriv q t) volume a x :=
      ((hq.intervalIntegrable_deriv hab.le).mono_set hsub).continuousOn_mul hE1c
    have hi4 : IntervalIntegrable (fun t ↦ -(E t * F) r 1 * q t) volume a x :=
      ContinuousOn.intervalIntegrable (hF1c.mul hqc)
    have hsum0 : (∫ t in a..x, E t r 0 * deriv c t) + (∫ t in a..x, -(E t * F) r 0 * c t) +
        ((∫ t in a..x, E t r 1 * deriv q t) + (∫ t in a..x, -(E t * F) r 1 * q t)) = 0 := by
      rw [← intervalIntegral.integral_add hi1 hi2, ← intervalIntegral.integral_add hi3 hi4,
        ← intervalIntegral.integral_add (hi1.add hi2) (hi3.add hi4)]
      have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc a x →
          (E t r 0 * deriv c t + -(E t * F) r 0 * c t) +
            (E t r 1 * deriv q t + -(E t * F) r 1 * q t) = 0 := by
        filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hc_ode,
          (ae_restrict_iff' measurableSet_Ioo).1 hq_ode, volume.ae_ne x] with t htc htq hne hmem
        rw [Set.uIoc_of_le hx.1] at hmem
        have hmem' : t ∈ Set.Ioo a b := ⟨hmem.1, (lt_of_le_of_ne hmem.2 hne).trans_le hx.2⟩
        rw [htc hmem', htq hmem']
        simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
      rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
    linear_combination -hibp0 - hibp1 + hsum0
  intro x hx
  have hvec : E x *ᵥ ![c x, q x] = ![c a, q a] := by
    ext r
    fin_cases r
    · simpa [E, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hconst_row 0 x hx
    · simpa [E, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hconst_row 1 x hx
  calc ![c x, q x]
      = (1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![c x, q x] := (Matrix.one_mulVec _).symm
    _ = (NormedSpace.exp ((x - a) • F) * E x) *ᵥ ![c x, q x] := by
        have hinv : NormedSpace.exp ((x - a) • F) * E x = 1 := by
          simpa [E, neg_smul] using exp_smul_mul_exp_neg_smul F (x - a)
        rw [hinv]
    _ = NormedSpace.exp ((x - a) • F) *ᵥ ![c a, q a] := by
        rw [← Matrix.mulVec_mulVec, hvec]

/-- Every eigenfunction `u` of `tmbOperatorComplex v R P` with eigenvalue `λ` satisfies
`(c_i(x), q_i(x)) = M_i(λ, x) (c_i(zoneLeft i), q_i(zoneLeft i))` on each zone `i`. -/
theorem eigenfunction_zone_eq_fundamentalMatrixAt {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i)
    (R P : ℝ) {lam : ℂ} {u : (tmbOperatorComplex v R P).domain}
    (heig : tmbOperatorComplex v R P u = lam • (u : TMBComplexSpace)) (i : Fin 4) :
    ∀ x ∈ Set.Icc (zoneLeft i) (zoneRight i),
      ![zonePieceComplex (cPieceComplex u) i x, zonePieceComplex (qPieceComplex u) i x] =
        fundamentalMatrixAt v R P i lam x *ᵥ
          ![cTraceLeftComplex v u i, qTraceLeftComplex v u i] := by
  let c := zonePieceComplex (cPieceComplex u) i
  let q := zonePieceComplex (qPieceComplex u) i
  have hvi : (v i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hv i).ne'
  have heig_fst : ((tmbOperatorComplex v R P u).fst : ℝ → ℂ) =ᵐ[
      volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))] fun x ↦ lam * c x := by
    have h := congrArg (fun z : TMBComplexSpace ↦ z.fst) heig
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i)
      (Lp.coeFn_smul lam (u : TMBComplexSpace).fst), zonePieceComplex_ae (cPieceComplex u) i]
      with x hx hpc
    rw [h, WithLp.smul_fst, hx, Pi.smul_apply, smul_eq_mul]
    exact congrArg (lam * ·) hpc
  have heig_snd : ((tmbOperatorComplex v R P u).snd : ℝ → ℂ) =ᵐ[
      volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))] fun x ↦ lam * q x := by
    have h := congrArg (fun z : TMBComplexSpace ↦ z.snd) heig
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i)
      (Lp.coeFn_smul lam (u : TMBComplexSpace).snd), zonePieceComplex_ae (qPieceComplex u) i]
      with x hx hpq
    rw [h, WithLp.smul_snd, hx, Pi.smul_apply, smul_eq_mul]
    exact congrArg (lam * ·) hpq
  have hc_ode : deriv c =ᵐ[volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))]
      fun x ↦ zoneMatrix v R P i lam 0 0 * c x + zoneMatrix v R P i lam 0 1 * q x := by
    filter_upwards [tmbOperatorComplex_apply_fst_ae_zone v R P u i, heig_fst] with x p1 p2
    have h1 : -(v i : ℂ) * deriv c x - ((R * P ^ 2 : ℝ) : ℂ) * c x +
        ((R * P : ℝ) : ℂ) * q x = lam * c x := p1.symm.trans p2
    simp only [zoneMatrix_zero_zero, zoneMatrix_zero_one]
    field_simp [hvi]
    linear_combination -h1
  have hq_ode : deriv q =ᵐ[volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))]
      fun x ↦ zoneMatrix v R P i lam 1 0 * c x + zoneMatrix v R P i lam 1 1 * q x := by
    filter_upwards [tmbOperatorComplex_apply_snd_ae_zone v R P u i, heig_snd] with x p1 p2
    have h1 : deriv q x + ((R * P : ℝ) : ℂ) * c x - (R : ℂ) * q x = lam * q x := p1.symm.trans p2
    simp only [zoneMatrix_one_zero, zoneMatrix_one_one]
    linear_combination h1
  exact isInH1_system_ode_unique (zoneLeft_lt_zoneRight i)
    (zonePieceComplex_isInH1 (cPieceComplex u) i)
    (zonePieceComplex_isInH1 (qPieceComplex u) i)
    (zoneMatrix v R P i lam) hc_ode hq_ode

private lemma fundamentalMatrixAt_isInH1 (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) (lam : ℂ)
    (init : Fin 2 → ℂ) (r : Fin 2) :
    TauCeti.IsInH1Interval (zoneLeft i) (zoneRight i)
      (fun x ↦ (fundamentalMatrixAt v R P i lam x *ᵥ init) r) ∧
    ∀ x : ℝ, HasDerivAt (fun t ↦ (fundamentalMatrixAt v R P i lam t *ᵥ init) r)
      ((zoneMatrix v R P i lam *ᵥ (fundamentalMatrixAt v R P i lam x *ᵥ init)) r) x := by
  let F := zoneMatrix v R P i lam
  have hd : ∀ x : ℝ, HasDerivAt (fun t ↦ (fundamentalMatrixAt v R P i lam t *ᵥ init) r)
      ((F *ᵥ (fundamentalMatrixAt v R P i lam x *ᵥ init)) r) x := fun x ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ t - zoneLeft i) 1 x := by
      simpa using (hasDerivAt_id x).sub_const (zoneLeft i)
    have h0 := ((hasDerivAt_exp_smul_entry_left F (x - zoneLeft i) r 0).scomp x hlin).mul_const
      (init 0)
    have h1 := ((hasDerivAt_exp_smul_entry_left F (x - zoneLeft i) r 1).scomp x hlin).mul_const
      (init 1)
    have hsum := h0.add h1
    refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
    · simp [fundamentalMatrixAt_def, F, Matrix.mulVec, dotProduct]
    · simp only [one_smul, fundamentalMatrixAt_def, Matrix.mulVec_mulVec]
      simp [F, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
  have hcont : Continuous (fun x : ℝ ↦
      (F *ᵥ (fundamentalMatrixAt v R P i lam x *ᵥ init)) r) := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, fundamentalMatrixAt_def]
    have h00 := continuous_exp_smul_entry F (zoneLeft i) 1 0 0
    have h01 := continuous_exp_smul_entry F (zoneLeft i) 1 0 1
    have h10 := continuous_exp_smul_entry F (zoneLeft i) 1 1 0
    have h11 := continuous_exp_smul_entry F (zoneLeft i) 1 1 1
    simp only [one_mul] at h00 h01 h10 h11
    fin_cases r <;> dsimp <;> fun_prop
  exact ⟨isInH1Interval_of_hasDerivAt_cont hcont hd, hd⟩

/-- A complex number `λ` is an eigenvalue of `tmbOperatorComplex v R P` if and only if it is a
zero of the characteristic function `Δ(λ)`. -/
theorem hasEigenvalue_iff_charDelta_eq_zero {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i) (R P : ℝ)
    (lam : ℂ) :
    (∃ u : (tmbOperatorComplex v R P).domain,
      (u : TMBComplexSpace) ≠ 0 ∧ tmbOperatorComplex v R P u = lam • (u : TMBComplexSpace)) ↔
    charDelta v R P lam = 0 := by
  have hv0 : (v 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hv 0).ne'
  have hv2 : (v 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hv 2).ne'
  constructor
  · rintro ⟨u, hu, heig⟩
    have hprop := fun i ↦ eigenfunction_zone_eq_fundamentalMatrixAt hv R P heig i
    have hright : ∀ i : Fin 4,
        ![cTraceRightComplex v u i, qTraceRightComplex v u i] =
          fundamentalMatrix v R P i lam *ᵥ ![cTraceLeftComplex v u i, qTraceLeftComplex v u i] :=
      fun i ↦ by
        change ![zonePieceComplex (cPieceComplex u) i (zoneRight i),
            zonePieceComplex (qPieceComplex u) i (zoneRight i)] =
          fundamentalMatrix v R P i lam *ᵥ ![cTraceLeftComplex v u i, qTraceLeftComplex v u i]
        rw [← fundamentalMatrixAt_zoneRight]
        exact hprop i (zoneRight i) (Set.right_mem_Icc.mpr (zoneLeft_lt_zoneRight i).le)
    let w1 : Fin 2 → ℂ := ![cTraceLeftComplex v u 1, qTraceLeftComplex v u 1]
    have hw2 : ![cTraceLeftComplex v u 2, qTraceLeftComplex v u 2] =
        portJumpMatrix v 1 2 *ᵥ (fundamentalMatrix v R P 1 lam *ᵥ w1) := by
      rw [← hright 1]
      ext r; fin_cases r
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, portJumpMatrix_zero_zero, portJumpMatrix_zero_one, zero_mul, add_zero]
        have hbc := v_two_mul_cTraceLeftComplex_two v u
        field_simp [hv2]; linear_combination hbc
      · have hq1 : qTraceRightComplex v u 1 = qTraceLeftComplex v u 2 :=
          qTraceRightComplex_eq_succ v u 1
        simp [Matrix.mulVec, dotProduct, hq1]
    have hw3 : ![cTraceLeftComplex v u 3, qTraceLeftComplex v u 3] =
        fundamentalMatrix v R P 2 lam *ᵥ ![cTraceLeftComplex v u 2, qTraceLeftComplex v u 2] := by
      rw [← hright 2, cTraceRightComplex_two_eq v u]
      have hq2 : qTraceRightComplex v u 2 = qTraceLeftComplex v u 3 :=
        qTraceRightComplex_eq_succ v u 2
      rw [hq2]
    have hw0 : ![cTraceLeftComplex v u 0, qTraceLeftComplex v u 0] =
        portJumpMatrix v 3 0 *ᵥ (fundamentalMatrix v R P 3 lam *ᵥ
          ![cTraceLeftComplex v u 3, qTraceLeftComplex v u 3]) := by
      rw [← hright 3]
      ext r; fin_cases r
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, portJumpMatrix_zero_zero, portJumpMatrix_zero_one, zero_mul, add_zero]
        have hbc := v_zero_mul_cTraceLeftComplex_zero v u
        field_simp [hv0]; linear_combination hbc
      · have hq3 : qTraceRightComplex v u 3 = qTraceLeftComplex v u 0 :=
          qTraceRightComplex_eq_succ v u 3
        simp [Matrix.mulVec, dotProduct, hq3]
    have hw1_ret : returnMatrix v R P lam *ᵥ w1 = w1 := by
      have h01 : ![cTraceRightComplex v u 0, qTraceRightComplex v u 0] = w1 := by
        have hq0 : qTraceRightComplex v u 0 = qTraceLeftComplex v u 1 :=
          qTraceRightComplex_eq_succ v u 0
        simp [w1, cTraceRightComplex_zero_eq v u, hq0]
      calc returnMatrix v R P lam *ᵥ w1
          = fundamentalMatrix v R P 0 lam *ᵥ ![cTraceLeftComplex v u 0, qTraceLeftComplex v u 0] :=
            by rw [hw0, hw3, hw2]; simp only [returnMatrix_def, Matrix.mulVec_mulVec,
              Matrix.mul_assoc]
        _ = ![cTraceRightComplex v u 0, qTraceRightComplex v u 0] := (hright 0).symm
        _ = w1 := h01
    have hw1_ne : w1 ≠ 0 := by
      intro hw10
      have hw20 : ![cTraceLeftComplex v u 2, qTraceLeftComplex v u 2] = 0 := by simp [hw2, hw10]
      have hw30 : ![cTraceLeftComplex v u 3, qTraceLeftComplex v u 3] = 0 := by simp [hw3, hw20]
      have hw00 : ![cTraceLeftComplex v u 0, qTraceLeftComplex v u 0] = 0 := by simp [hw0, hw30]
      have hall0 : ∀ i : Fin 4, ![cTraceLeftComplex v u i, qTraceLeftComplex v u i] = 0 := by
        intro i; fin_cases i <;> assumption
      have hzero_zone : ∀ i : Fin 4,
          ((u : TMBComplexSpace).fst : ℝ → ℂ) =ᵐ[
            volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))] 0 ∧
          ((u : TMBComplexSpace).snd : ℝ → ℂ) =ᵐ[
            volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))] 0 := fun i ↦ by
        have hpi : ∀ x ∈ Set.Icc (zoneLeft i) (zoneRight i),
            zonePieceComplex (cPieceComplex u) i x = 0 ∧
            zonePieceComplex (qPieceComplex u) i x = 0 := fun x hx ↦ by
          have hvx := hprop i x hx
          rw [hall0 i, Matrix.mulVec_zero] at hvx
          exact ⟨congrFun hvx 0, congrFun hvx 1⟩
        refine ⟨?_, ?_⟩
        · filter_upwards [zonePieceComplex_ae (cPieceComplex u) i,
            ae_restrict_mem measurableSet_Ioo] with x hx hxi
          exact hx.trans (hpi x (Set.Ioo_subset_Icc_self hxi)).1
        · filter_upwards [zonePieceComplex_ae (qPieceComplex u) i,
            ae_restrict_mem measurableSet_Ioo] with x hx hxi
          exact hx.trans (hpi x (Set.Ioo_subset_Icc_self hxi)).2
      have hlp0 : ∀ (g : Lp ℂ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2))),
          (∀ i : Fin 4, (g : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))] 0) →
          g = 0 := fun g hg ↦ by
        apply Lp.ext
        have hzones : ∀ i : Fin 4, ∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2),
            x ∈ Set.Ioo (zoneLeft i) (zoneRight i) → (g : ℝ → ℂ) x = (0 : Lp ℂ 2 _) x := fun i ↦ by
          have hi := (hg i).trans (Filter.EventuallyEq.symm
            (ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i) (Lp.coeFn_zero ℂ 2 _)))
          rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hi
          exact ae_restrict_of_ae hi
        filter_upwards [ae_mem_iUnion_zone_Ioo, ae_all_iff.mpr hzones] with x ⟨i, hi⟩ hx
        exact hx i hi
      exact hu (WithLp.ofLp_injective 2 (Prod.ext (hlp0 _ fun i ↦ (hzero_zone i).1)
        (hlp0 _ fun i ↦ (hzero_zone i).2)))
    have hker : (returnMatrix v R P lam - 1) *ᵥ w1 = 0 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hw1_ret, sub_self]
    have hdet0 : Matrix.det (returnMatrix v R P lam - 1) = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mp ⟨w1, hw1_ne, hker⟩
    rw [charDelta_eq_neg_det_sub_one, hdet0, neg_zero]
  · intro hdelta
    have hdet0 : Matrix.det (returnMatrix v R P lam - 1) = 0 := by
      rw [charDelta_eq_neg_det_sub_one, neg_eq_zero] at hdelta; exact hdelta
    obtain ⟨w1, hw1_ne, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hw1_ret : returnMatrix v R P lam *ᵥ w1 = w1 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hker; exact hker
    let init2 : Fin 2 → ℂ := portJumpMatrix v 1 2 *ᵥ (fundamentalMatrix v R P 1 lam *ᵥ w1)
    let init3 : Fin 2 → ℂ := fundamentalMatrix v R P 2 lam *ᵥ init2
    let init0 : Fin 2 → ℂ := portJumpMatrix v 3 0 *ᵥ (fundamentalMatrix v R P 3 lam *ᵥ init3)
    let init : Fin 4 → Fin 2 → ℂ := fun
      | 0 => init0
      | 1 => w1
      | 2 => init2
      | 3 => init3
    have hinit0_ret : fundamentalMatrix v R P 0 lam *ᵥ init 0 = init 1 := by
      change fundamentalMatrix v R P 0 lam *ᵥ init0 = w1
      simp only [init0, init3, init2, returnMatrix_def, Matrix.mulVec_mulVec,
        Matrix.mul_assoc] at hw1_ret ⊢
      exact hw1_ret
    let wc : Fin 4 → ℝ → ℂ := fun i x ↦ (fundamentalMatrixAt v R P i lam x *ᵥ init i) 0
    let wq : Fin 4 → ℝ → ℂ := fun i x ↦ (fundamentalMatrixAt v R P i lam x *ᵥ init i) 1
    have hwc : ∀ i, TauCeti.IsInH1Interval (zoneLeft i) (zoneRight i) (wc i) :=
      fun i ↦ (fundamentalMatrixAt_isInH1 v R P i lam (init i) 0).1
    have hwq : ∀ i, TauCeti.IsInH1Interval (zoneLeft i) (zoneRight i) (wq i) :=
      fun i ↦ (fundamentalMatrixAt_isInH1 v R P i lam (init i) 1).1
    let cLp := glueZoneLp ℂ
      (fun i ↦ (TauCeti.isInL2Interval_iff.mp (hwc i).isInL2Interval).toLp (wc i))
    let qLp := glueZoneLp ℂ
      (fun i ↦ (TauCeti.isInL2Interval_iff.mp (hwq i).isInL2Interval).toLp (wq i))
    have hc_ae : ∀ i, (cLp : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))]
        wc i := fun i ↦
      (glueZoneLp_ae_zone ℂ _ i).trans (MemLp.coeFn_toLp _)
    have hq_ae : ∀ i, (qLp : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))]
        wq i := fun i ↦
      (glueZoneLp_ae_zone ℂ _ i).trans (MemLp.coeFn_toLp _)
    have hc_mem : cLp ∈ piecewiseH1SubmoduleComplex := fun i ↦ ⟨wc i, hwc i, hc_ae i⟩
    have hq_mem : qLp ∈ piecewiseH1SubmoduleComplex := fun i ↦ ⟨wq i, hwq i, hq_ae i⟩
    have htrcL : ∀ i, traceLeftComplex ⟨cLp, hc_mem⟩ i = init i 0 := fun i ↦ by
      rw [traceLeftComplex_eq_of_isInH1 ⟨cLp, hc_mem⟩ i (hwc i) (hc_ae i)]
      simp [wc]
    have htrcR : ∀ i, traceRightComplex ⟨cLp, hc_mem⟩ i =
        (fundamentalMatrix v R P i lam *ᵥ init i) 0 := fun i ↦ by
      rw [traceRightComplex_eq_of_isInH1 ⟨cLp, hc_mem⟩ i (hwc i) (hc_ae i)]
      simp [wc]
    have htrqL : ∀ i, traceLeftComplex ⟨qLp, hq_mem⟩ i = init i 1 := fun i ↦ by
      rw [traceLeftComplex_eq_of_isInH1 ⟨qLp, hq_mem⟩ i (hwq i) (hq_ae i)]
      simp [wq]
    have htrqR : ∀ i, traceRightComplex ⟨qLp, hq_mem⟩ i =
        (fundamentalMatrix v R P i lam *ᵥ init i) 1 := fun i ↦ by
      rw [traceRightComplex_eq_of_isInH1 ⟨qLp, hq_mem⟩ i (hwq i) (hq_ae i)]
      simp [wq]
    have hudom : WithLp.toLp 2 (cLp, qLp) ∈ tmbDomainComplex v := by
      refine ⟨hc_mem, hq_mem, ?_, ?_, ?_, ?_, ?_⟩
      · change traceRightComplex ⟨cLp, hc_mem⟩ 0 = traceLeftComplex ⟨cLp, hc_mem⟩ 1
        rw [htrcR 0, htrcL 1, hinit0_ret]
      · change traceRightComplex ⟨cLp, hc_mem⟩ 2 = traceLeftComplex ⟨cLp, hc_mem⟩ 3
        rw [htrcR 2, htrcL 3]
      · change (v 0 : ℂ) * traceLeftComplex ⟨cLp, hc_mem⟩ 0 =
          (v 3 : ℂ) * traceRightComplex ⟨cLp, hc_mem⟩ 3
        rw [htrcL 0, htrcR 3]
        change (v 0 : ℂ) * (portJumpMatrix v 3 0 *ᵥ (fundamentalMatrix v R P 3 lam *ᵥ init3)) 0 =
          (v 3 : ℂ) * (fundamentalMatrix v R P 3 lam *ᵥ init3) 0
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, portJumpMatrix_zero_zero,
          portJumpMatrix_zero_one, zero_mul, add_zero]
        field_simp [hv0]
      · change (v 2 : ℂ) * traceLeftComplex ⟨cLp, hc_mem⟩ 2 =
          (v 1 : ℂ) * traceRightComplex ⟨cLp, hc_mem⟩ 1
        rw [htrcL 2, htrcR 1]
        change (v 2 : ℂ) * (portJumpMatrix v 1 2 *ᵥ (fundamentalMatrix v R P 1 lam *ᵥ w1)) 0 =
          (v 1 : ℂ) * (fundamentalMatrix v R P 1 lam *ᵥ w1) 0
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, portJumpMatrix_zero_zero,
          portJumpMatrix_zero_one, zero_mul, add_zero]
        field_simp [hv2]
      · intro i
        fin_cases i
        · change traceRightComplex ⟨qLp, hq_mem⟩ 0 = traceLeftComplex ⟨qLp, hq_mem⟩ 1
          rw [htrqR 0, htrqL 1, hinit0_ret]
        · change traceRightComplex ⟨qLp, hq_mem⟩ 1 = traceLeftComplex ⟨qLp, hq_mem⟩ 2
          rw [htrqR 1, htrqL 2]
          dsimp only [init, init2]
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, portJumpMatrix_one_zero,
            portJumpMatrix_one_one, zero_mul, one_mul, zero_add]
        · change traceRightComplex ⟨qLp, hq_mem⟩ 2 = traceLeftComplex ⟨qLp, hq_mem⟩ 3
          rw [htrqR 2, htrqL 3]
        · change traceRightComplex ⟨qLp, hq_mem⟩ 3 = traceLeftComplex ⟨qLp, hq_mem⟩ 0
          rw [htrqR 3, htrqL 0]
          dsimp only [init, init0]
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, portJumpMatrix_one_zero,
            portJumpMatrix_one_one, zero_mul, one_mul, zero_add]
    let u : (tmbOperatorComplex v R P).domain := ⟨WithLp.toLp 2 (cLp, qLp), hudom⟩
    have hu_ne : (u : TMBComplexSpace) ≠ 0 := by
      intro hu0
      have hc0 : cLp = 0 := congrArg (fun z : TMBComplexSpace ↦ z.fst) hu0
      have hq0 : qLp = 0 := congrArg (fun z : TMBComplexSpace ↦ z.snd) hu0
      have hw1_0 : w1 0 = 0 := by
        have h := htrcL 1
        have hz : traceLeftComplex ⟨cLp, hc_mem⟩ 1 = traceLeftComplex 0 1 := by
          congr 1; exact Subtype.ext hc0
        rw [hz, traceLeftComplex_zero] at h; exact h.symm
      have hw1_1 : w1 1 = 0 := by
        have h := htrqL 1
        have hz : traceLeftComplex ⟨qLp, hq_mem⟩ 1 = traceLeftComplex 0 1 := by
          congr 1; exact Subtype.ext hq0
        rw [hz, traceLeftComplex_zero] at h; exact h.symm
      apply hw1_ne
      ext r; fin_cases r <;> assumption
    have heig : tmbOperatorComplex v R P u = lam • (u : TMBComplexSpace) := by
      have hlp_eq : ∀ (g₁ g₂ : Lp ℂ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2))),
          (∀ i : Fin 4, (g₁ : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))]
            (g₂ : ℝ → ℂ)) → g₁ = g₂ := fun g₁ g₂ hg ↦ by
        apply Lp.ext
        have hzones : ∀ i : Fin 4, ∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2),
            x ∈ Set.Ioo (zoneLeft i) (zoneRight i) → (g₁ : ℝ → ℂ) x = (g₂ : ℝ → ℂ) x := fun i ↦ by
          have hi := hg i
          rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hi
          exact ae_restrict_of_ae hi
        filter_upwards [ae_mem_iUnion_zone_Ioo, ae_all_iff.mpr hzones] with x ⟨i, hi⟩ hx
        exact hx i hi
      apply WithLp.ofLp_injective 2; apply Prod.ext
      · change (tmbOperatorComplex v R P u).fst = (lam • (u : TMBComplexSpace)).fst
        refine hlp_eq _ _ fun i ↦ ?_
        have hce := zonePieceComplex_eqOn (cPieceComplex u) i (hwc i) (hc_ae i)
        have hqe := zonePieceComplex_eqOn (qPieceComplex u) i (hwq i) (hq_ae i)
        have hdc : ∀ x ∈ Set.Ioo (zoneLeft i) (zoneRight i),
            deriv (zonePieceComplex (cPieceComplex u) i) x =
              zoneMatrix v R P i lam 0 0 * wc i x + zoneMatrix v R P i lam 0 1 * wq i x :=
          fun x hx ↦ by
            have hd0 := Filter.EventuallyEq.deriv_eq
              (Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2)
                fun y hy ↦ hce (Set.Ioo_subset_Icc_self hy))
            rw [hd0, ((fundamentalMatrixAt_isInH1 v R P i lam (init i) 0).2 x).deriv]
            simp [wc, wq, Matrix.mulVec, dotProduct]
        filter_upwards [tmbOperatorComplex_apply_fst_ae_zone v R P u i,
          ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i) (Lp.coeFn_smul lam cLp),
          hc_ae i, ae_restrict_mem measurableSet_Ioo] with x p1 p2 pc hxi
        have hvi : (v i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hv i).ne'
        have hufst : (u : TMBComplexSpace).fst = cLp := rfl
        rw [p1, hdc x hxi, hce (Set.Ioo_subset_Icc_self hxi), hqe (Set.Ioo_subset_Icc_self hxi),
          WithLp.smul_fst, hufst, p2, Pi.smul_apply, smul_eq_mul, pc]
        simp only [zoneMatrix_zero_zero, zoneMatrix_zero_one]
        field_simp [hvi]; ring
      · change (tmbOperatorComplex v R P u).snd = (lam • (u : TMBComplexSpace)).snd
        refine hlp_eq _ _ fun i ↦ ?_
        have hce := zonePieceComplex_eqOn (cPieceComplex u) i (hwc i) (hc_ae i)
        have hqe := zonePieceComplex_eqOn (qPieceComplex u) i (hwq i) (hq_ae i)
        have hdq : ∀ x ∈ Set.Ioo (zoneLeft i) (zoneRight i),
            deriv (zonePieceComplex (qPieceComplex u) i) x =
              zoneMatrix v R P i lam 1 0 * wc i x + zoneMatrix v R P i lam 1 1 * wq i x :=
          fun x hx ↦ by
            have hd0 := Filter.EventuallyEq.deriv_eq
              (Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2)
                fun y hy ↦ hqe (Set.Ioo_subset_Icc_self hy))
            rw [hd0, ((fundamentalMatrixAt_isInH1 v R P i lam (init i) 1).2 x).deriv]
            simp [wc, wq, Matrix.mulVec, dotProduct]
        filter_upwards [tmbOperatorComplex_apply_snd_ae_zone v R P u i,
          ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i) (Lp.coeFn_smul lam qLp),
          hq_ae i, ae_restrict_mem measurableSet_Ioo] with x p1 p2 pq hxi
        have husnd : (u : TMBComplexSpace).snd = qLp := rfl
        rw [p1, hdq x hxi, hce (Set.Ioo_subset_Icc_self hxi), hqe (Set.Ioo_subset_Icc_self hxi),
          WithLp.smul_snd, husnd, p2, Pi.smul_apply, smul_eq_mul, pq]
        simp only [zoneMatrix_one_zero, zoneMatrix_one_one]; ring
    exact ⟨u, hu_ne, heig⟩

/-- A real number `λ` is an eigenvalue of the real operator `tmbOperatorReal v R P` if and only if
`charDelta v R P (λ : ℂ) = 0`. -/
theorem hasRealEigenvalue_iff_charDelta_eq_zero {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i) (R P : ℝ)
    (lam : ℝ) :
    (∃ u : (tmbOperatorReal v R P).domain,
      (u : TMBRealSpace) ≠ 0 ∧ tmbOperatorReal v R P u = lam • (u : TMBRealSpace)) ↔
    charDelta v R P (lam : ℂ) = 0 := by
  rw [← hasEigenvalue_iff_charDelta_eq_zero hv R P (lam : ℂ)]
  have hofReal_smul : ∀ (r : ℝ) (f : Lp ℝ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2))),
      ofRealLpCLM (r • f) = (r : ℂ) • ofRealLpCLM f := fun r f ↦ by
    apply Lp.ext
    filter_upwards [ofRealLpCLM_ae (r • f), Lp.coeFn_smul r f,
      Lp.coeFn_smul (r : ℂ) (ofRealLpCLM f), ofRealLpCLM_ae f] with x p1 p2 p3 p4
    rw [p1, p2, p3, Pi.smul_apply, Pi.smul_apply, p4]; simp
  constructor
  · rintro ⟨u, hu, heig⟩
    let uR : tmbDomainReal v := u
    let uC : (tmbOperatorComplex v R P).domain := ofRealDomain v uR
    have huC : (uC : TMBComplexSpace) ≠ 0 := by
      intro h0; apply hu
      have hre : (tmbComplexifyEquiv.symm (uC : TMBComplexSpace)).ofLp.re = (u : TMBRealSpace) := by
        apply WithLp.ofLp_injective 2; apply Prod.ext
        · change reLpCLM (ofRealLpCLM (u : TMBRealSpace).fst) = (u : TMBRealSpace).fst
          simpa using reLpCLM_ofReal_add_I_smul (u : TMBRealSpace).fst 0
        · change reLpCLM (ofRealLpCLM (u : TMBRealSpace).snd) = (u : TMBRealSpace).snd
          simpa using reLpCLM_ofReal_add_I_smul (u : TMBRealSpace).snd 0
      rw [h0, map_zero] at hre; exact hre.symm
    refine ⟨uC, huC, ?_⟩
    rw [show uC = ofRealDomain v u from rfl, tmbOperatorComplex_ofRealDomain, heig]
    have hfst : (tmbComplexifyEquiv
        (WithLp.toLp 2 (TauCeti.Complexification.ofReal (lam • (u : TMBRealSpace))))).fst =
        ((lam : ℂ) • (ofRealDomain v uR : TMBComplexSpace)).fst := by
      simp [TauCeti.Complexification.ofReal_re, TauCeti.Complexification.ofReal_im, hofReal_smul]
      rfl
    have hsnd : (tmbComplexifyEquiv
        (WithLp.toLp 2 (TauCeti.Complexification.ofReal (lam • (u : TMBRealSpace))))).snd =
        ((lam : ℂ) • (ofRealDomain v uR : TMBComplexSpace)).snd := by
      simp [TauCeti.Complexification.ofReal_re, TauCeti.Complexification.ofReal_im, hofReal_smul]
      rfl
    exact WithLp.ofLp_injective 2 (Prod.ext hfst hsnd)
  · rintro ⟨uC, huC, heigC⟩
    have hmem := (mem_tmbDomainComplex_iff_re_im v (uC : TMBComplexSpace)).mp uC.2
    let uRe : tmbDomainReal v :=
      ⟨(tmbComplexifyEquiv.symm (uC : TMBComplexSpace)).ofLp.re, hmem.1⟩
    let uIm : tmbDomainReal v :=
      ⟨(tmbComplexifyEquiv.symm (uC : TMBComplexSpace)).ofLp.im, hmem.2⟩
    let aC : (tmbOperatorComplex v R P).domain := ofRealDomain v uRe
    let bC : (tmbOperatorComplex v R P).domain := ofRealDomain v uIm
    have hdecomp : uC = aC + Complex.I • bC := by
      apply Subtype.ext
      have h := tmbComplexifyEquiv.apply_symm_apply (uC : TMBComplexSpace)
      apply WithLp.ofLp_injective 2; apply Prod.ext
      · exact (congrArg (fun z : TMBComplexSpace ↦ z.fst) h).symm
      · exact (congrArg (fun z : TMBComplexSpace ↦ z.snd) h).symm
    have hA_split : tmbOperatorComplex v R P uC =
        WithLp.toLp 2
          (ofRealLpCLM (tmbOperatorReal v R P uRe).fst +
            Complex.I • ofRealLpCLM (tmbOperatorReal v R P uIm).fst,
           ofRealLpCLM (tmbOperatorReal v R P uRe).snd +
            Complex.I • ofRealLpCLM (tmbOperatorReal v R P uIm).snd) := by
      rw [hdecomp, LinearPMap.map_add, LinearPMap.map_smul,
        show aC = ofRealDomain v uRe from rfl, show bC = ofRealDomain v uIm from rfl,
        tmbOperatorComplex_ofRealDomain v R P uRe, tmbOperatorComplex_ofRealDomain v R P uIm]
      apply WithLp.ofLp_injective 2; apply Prod.ext <;>
        simp [TauCeti.Complexification.ofReal_re, TauCeti.Complexification.ofReal_im]
    have hlam_split : (lam : ℂ) • (uC : TMBComplexSpace) =
        WithLp.toLp 2
          (ofRealLpCLM (lam • (uRe : TMBRealSpace)).fst +
            Complex.I • ofRealLpCLM (lam • (uIm : TMBRealSpace)).fst,
           ofRealLpCLM (lam • (uRe : TMBRealSpace)).snd +
            Complex.I • ofRealLpCLM (lam • (uIm : TMBRealSpace)).snd) := by
      have h := (tmbComplexifyEquiv.apply_symm_apply (uC : TMBComplexSpace)).symm
      have hf := congrArg (fun z : TMBComplexSpace ↦ z.fst) h
      have hs := congrArg (fun z : TMBComplexSpace ↦ z.snd) h
      dsimp at hf hs
      apply WithLp.ofLp_injective 2; apply Prod.ext
      · change (lam : ℂ) • (uC : TMBComplexSpace).fst =
          ofRealLpCLM (lam • (uRe : TMBRealSpace).fst) +
            Complex.I • ofRealLpCLM (lam • (uIm : TMBRealSpace).fst)
        rw [hf, hofReal_smul, hofReal_smul, smul_add, smul_comm Complex.I (lam : ℂ)]
        rfl
      · change (lam : ℂ) • (uC : TMBComplexSpace).snd =
          ofRealLpCLM (lam • (uRe : TMBRealSpace).snd) +
            Complex.I • ofRealLpCLM (lam • (uIm : TMBRealSpace).snd)
        rw [hs, hofReal_smul, hofReal_smul, smul_add, smul_comm Complex.I (lam : ℂ)]
        rfl
    have heq_both := hA_split.symm.trans (heigC.trans hlam_split)
    have heigRe : tmbOperatorReal v R P uRe = lam • (uRe : TMBRealSpace) := by
      apply WithLp.ofLp_injective 2; apply Prod.ext
      · have h1 := congrArg (fun z : TMBComplexSpace ↦ reLpCLM z.fst) heq_both
        dsimp at h1
        rwa [reLpCLM_ofReal_add_I_smul, reLpCLM_ofReal_add_I_smul] at h1
      · have h2 := congrArg (fun z : TMBComplexSpace ↦ reLpCLM z.snd) heq_both
        dsimp at h2
        rwa [reLpCLM_ofReal_add_I_smul, reLpCLM_ofReal_add_I_smul] at h2
    have heigIm : tmbOperatorReal v R P uIm = lam • (uIm : TMBRealSpace) := by
      apply WithLp.ofLp_injective 2; apply Prod.ext
      · have h1 := congrArg (fun z : TMBComplexSpace ↦ imLpCLM z.fst) heq_both
        dsimp at h1
        rwa [imLpCLM_ofReal_add_I_smul, imLpCLM_ofReal_add_I_smul] at h1
      · have h2 := congrArg (fun z : TMBComplexSpace ↦ imLpCLM z.snd) heq_both
        dsimp at h2
        rwa [imLpCLM_ofReal_add_I_smul, imLpCLM_ofReal_add_I_smul] at h2
    by_cases hRe0 : (uRe : TMBRealSpace) = 0
    · refine ⟨uIm, ?_, heigIm⟩
      intro hIm0; apply huC
      have huRe0 : uRe = 0 := Subtype.ext hRe0
      have huIm0 : uIm = 0 := Subtype.ext hIm0
      have ha0 : aC = 0 := by change ofRealDomain v uRe = 0; rw [huRe0, map_zero]
      have hb0 : bC = 0 := by change ofRealDomain v uIm = 0; rw [huIm0, map_zero]
      have hc0 : uC = 0 := by rw [hdecomp, ha0, hb0, smul_zero, add_zero]
      exact congrArg Subtype.val hc0
    · exact ⟨uRe, hRe0, heigRe⟩

/-! ### 5. Zone Characteristic Roots `ν_{i,1}(λ), ν_{i,2}(λ)`, Eigenvectors, and Modal Solution -/

/-- Complex discriminant `(α_i(λ) / v_i)² + β(λ) / v_i` of the zone ODE matrix `F_i(λ)`. -/
noncomputable def zoneDiscriminant (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) (lam : ℂ) : ℂ :=
  (zoneAlpha v R P i lam / (v i : ℂ)) ^ 2 + zoneBeta R P lam / (v i : ℂ)

theorem zoneDiscriminant_def (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) (lam : ℂ) :
    zoneDiscriminant v R P i lam =
      (zoneAlpha v R P i lam / (v i : ℂ)) ^ 2 + zoneBeta R P lam / (v i : ℂ) := rfl

/-- First characteristic root `ν_{i,1}(λ) = α_i(λ) / v_i + √((α_i(λ) / v_i)² + β(λ) / v_i)` of
`F_i(λ)` using the principal complex square root. -/
noncomputable def zoneEigenvalue1 (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) (lam : ℂ) : ℂ :=
  zoneAlpha v R P i lam / (v i : ℂ) + zoneDiscriminant v R P i lam ^ (2⁻¹ : ℂ)

theorem zoneEigenvalue1_def (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) (lam : ℂ) :
    zoneEigenvalue1 v R P i lam =
      zoneAlpha v R P i lam / (v i : ℂ) + zoneDiscriminant v R P i lam ^ (2⁻¹ : ℂ) := rfl

/-- Second characteristic root `ν_{i,2}(λ) = α_i(λ) / v_i - √((α_i(λ) / v_i)² + β(λ) / v_i)` of
`F_i(λ)` using the principal complex square root. -/
noncomputable def zoneEigenvalue2 (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) (lam : ℂ) : ℂ :=
  zoneAlpha v R P i lam / (v i : ℂ) - zoneDiscriminant v R P i lam ^ (2⁻¹ : ℂ)

theorem zoneEigenvalue2_def (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) (lam : ℂ) :
    zoneEigenvalue2 v R P i lam =
      zoneAlpha v R P i lam / (v i : ℂ) - zoneDiscriminant v R P i lam ^ (2⁻¹ : ℂ) := rfl

/-- Auxiliary modal factor `φ_{i,1}(λ) = λ + R - ν_{i,1}(λ)`. -/
noncomputable def zonePhi1 (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) (lam : ℂ) : ℂ :=
  lam + (R : ℂ) - zoneEigenvalue1 v R P i lam

theorem zonePhi1_def (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) (lam : ℂ) :
    zonePhi1 v R P i lam = lam + (R : ℂ) - zoneEigenvalue1 v R P i lam := rfl

/-- Auxiliary modal factor `φ_{i,2}(λ) = λ + R - ν_{i,2}(λ)`. -/
noncomputable def zonePhi2 (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) (lam : ℂ) : ℂ :=
  lam + (R : ℂ) - zoneEigenvalue2 v R P i lam

theorem zonePhi2_def (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) (lam : ℂ) :
    zonePhi2 v R P i lam = lam + (R : ℂ) - zoneEigenvalue2 v R P i lam := rfl

/-- Sum of the two zone characteristic roots equals `tr(F_i(λ))`. -/
theorem zoneEigenvalue1_add_zoneEigenvalue2 {v : Fin 4 → ℝ} {i : Fin 4} (hvi : v i ≠ 0)
    (R P : ℝ) (lam : ℂ) :
    zoneEigenvalue1 v R P i lam + zoneEigenvalue2 v R P i lam =
      Matrix.trace (zoneMatrix v R P i lam) := by
  rw [zoneEigenvalue1_def, zoneEigenvalue2_def, trace_zoneMatrix hvi]; ring

/-- Product of the two zone characteristic roots equals `det(F_i(λ))`. -/
theorem zoneEigenvalue1_mul_zoneEigenvalue2 (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) (lam : ℂ) :
    zoneEigenvalue1 v R P i lam * zoneEigenvalue2 v R P i lam =
      Matrix.det (zoneMatrix v R P i lam) := by
  have hsq : (zoneDiscriminant v R P i lam ^ (2⁻¹ : ℂ)) ^ 2 = zoneDiscriminant v R P i lam :=
    Complex.cpow_ofNat_inv_pow _ 2
  rw [zoneEigenvalue1_def, zoneEigenvalue2_def, det_zoneMatrix]
  calc (zoneAlpha v R P i lam / (v i : ℂ) + zoneDiscriminant v R P i lam ^ (2⁻¹ : ℂ)) *
        (zoneAlpha v R P i lam / (v i : ℂ) - zoneDiscriminant v R P i lam ^ (2⁻¹ : ℂ))
      = (zoneAlpha v R P i lam / (v i : ℂ)) ^ 2 -
          (zoneDiscriminant v R P i lam ^ (2⁻¹ : ℂ)) ^ 2 := by ring
    _ = -(zoneBeta R P lam / (v i : ℂ)) := by rw [hsq, zoneDiscriminant_def]; ring

/-- Product identity `φ_{i,1}(λ) φ_{i,2}(λ) = (R P)² / v_i`. -/
theorem zonePhi1_mul_zonePhi2 {v : Fin 4 → ℝ} {i : Fin 4} (hvi : v i ≠ 0) (R P : ℝ) (lam : ℂ) :
    zonePhi1 v R P i lam * zonePhi2 v R P i lam = ((R * P : ℝ) : ℂ) ^ 2 / (v i : ℂ) := by
  have hvc : (v i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hvi
  have hsum := zoneEigenvalue1_add_zoneEigenvalue2 hvi R P lam
  have hprod := zoneEigenvalue1_mul_zoneEigenvalue2 v R P i lam
  rw [zonePhi1_def, zonePhi2_def]
  calc (lam + (R : ℂ) - zoneEigenvalue1 v R P i lam) *
        (lam + (R : ℂ) - zoneEigenvalue2 v R P i lam)
      = (lam + (R : ℂ)) ^ 2 -
          (zoneEigenvalue1 v R P i lam + zoneEigenvalue2 v R P i lam) * (lam + (R : ℂ)) +
          zoneEigenvalue1 v R P i lam * zoneEigenvalue2 v R P i lam := by ring
    _ = ((R * P : ℝ) : ℂ) ^ 2 / (v i : ℂ) := by
        rw [hsum, hprod, Matrix.trace_fin_two, Matrix.det_fin_two, zoneMatrix_zero_zero,
          zoneMatrix_zero_one, zoneMatrix_one_zero, zoneMatrix_one_one]
        push_cast; field_simp [hvc]; ring

/-- First eigenvector `(λ + R - ν_{i,1}(λ), R P)` of `F_i(λ)`. -/
noncomputable def zoneEigenvector1 (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) (lam : ℂ) :
    Fin 2 → ℂ :=
  ![zonePhi1 v R P i lam, ((R * P : ℝ) : ℂ)]

/-- Second eigenvector `(λ + R - ν_{i,2}(λ), R P)` of `F_i(λ)`. -/
noncomputable def zoneEigenvector2 (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) (lam : ℂ) :
    Fin 2 → ℂ :=
  ![zonePhi2 v R P i lam, ((R * P : ℝ) : ℂ)]

/-- `zoneEigenvector1` is an eigenvector of `zoneMatrix` for `zoneEigenvalue1`. -/
theorem zoneMatrix_mulVec_zoneEigenvector1 {v : Fin 4 → ℝ} {i : Fin 4} (hvi : v i ≠ 0)
    (R P : ℝ) (lam : ℂ) :
    zoneMatrix v R P i lam *ᵥ zoneEigenvector1 v R P i lam =
      zoneEigenvalue1 v R P i lam • zoneEigenvector1 v R P i lam := by
  have hvc : (v i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hvi
  have hphi := zonePhi1_mul_zonePhi2 hvi R P lam
  have htr := zoneEigenvalue1_add_zoneEigenvalue2 hvi R P lam
  rw [Matrix.trace_fin_two, zoneMatrix_zero_zero, zoneMatrix_one_one] at htr
  ext r; fin_cases r
  · simp only [Fin.zero_eta, Fin.isValue, zoneEigenvector1, Matrix.cons_val_zero, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.cons_val_one, zoneMatrix_zero_zero, zoneMatrix_zero_one,
      Pi.smul_apply, smul_eq_mul]
    have h00 : -(lam + ((R * P ^ 2 : ℝ) : ℂ)) / (v i : ℂ) =
        zoneEigenvalue1 v R P i lam - zonePhi2 v R P i lam := by
      rw [zonePhi2_def]; linear_combination -htr
    rw [h00]
    calc (zoneEigenvalue1 v R P i lam - zonePhi2 v R P i lam) * zonePhi1 v R P i lam +
          ((R * P : ℝ) : ℂ) / (v i : ℂ) * ((R * P : ℝ) : ℂ)
        = zoneEigenvalue1 v R P i lam * zonePhi1 v R P i lam -
            zonePhi1 v R P i lam * zonePhi2 v R P i lam +
            ((R * P : ℝ) : ℂ) ^ 2 / (v i : ℂ) := by field_simp [hvc]
      _ = zoneEigenvalue1 v R P i lam * zonePhi1 v R P i lam := by rw [hphi]; ring
  · simp only [Fin.mk_one, Fin.isValue, zoneEigenvector1, zonePhi1_def, Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two, zoneMatrix_one_zero,
      zoneMatrix_one_one, Pi.smul_apply, smul_eq_mul]
    ring

/-- `zoneEigenvector2` is an eigenvector of `zoneMatrix` for `zoneEigenvalue2`. -/
theorem zoneMatrix_mulVec_zoneEigenvector2 {v : Fin 4 → ℝ} {i : Fin 4} (hvi : v i ≠ 0)
    (R P : ℝ) (lam : ℂ) :
    zoneMatrix v R P i lam *ᵥ zoneEigenvector2 v R P i lam =
      zoneEigenvalue2 v R P i lam • zoneEigenvector2 v R P i lam := by
  have hvc : (v i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hvi
  have hphi := zonePhi1_mul_zonePhi2 hvi R P lam
  have htr := zoneEigenvalue1_add_zoneEigenvalue2 hvi R P lam
  rw [Matrix.trace_fin_two, zoneMatrix_zero_zero, zoneMatrix_one_one] at htr
  ext r; fin_cases r
  · simp only [Fin.zero_eta, Fin.isValue, zoneEigenvector2, Matrix.cons_val_zero, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.cons_val_one, zoneMatrix_zero_zero, zoneMatrix_zero_one,
      Pi.smul_apply, smul_eq_mul]
    have h00 : -(lam + ((R * P ^ 2 : ℝ) : ℂ)) / (v i : ℂ) =
        zoneEigenvalue2 v R P i lam - zonePhi1 v R P i lam := by
      rw [zonePhi1_def]; linear_combination -htr
    rw [h00]
    calc (zoneEigenvalue2 v R P i lam - zonePhi1 v R P i lam) * zonePhi2 v R P i lam +
          ((R * P : ℝ) : ℂ) / (v i : ℂ) * ((R * P : ℝ) : ℂ)
        = zoneEigenvalue2 v R P i lam * zonePhi2 v R P i lam -
            zonePhi1 v R P i lam * zonePhi2 v R P i lam +
            ((R * P : ℝ) : ℂ) ^ 2 / (v i : ℂ) := by field_simp [hvc]
      _ = zoneEigenvalue2 v R P i lam * zonePhi2 v R P i lam := by rw [hphi]; ring
  · simp only [Fin.mk_one, Fin.isValue, zoneEigenvector2, zonePhi2_def, Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two, zoneMatrix_one_zero,
      zoneMatrix_one_one, Pi.smul_apply, smul_eq_mul]
    ring

/-- Two-mode exponential ansatz `C_{i,1} (φ_{i,1}(λ), R P) e^{ν_{i,1}(λ) x} +
C_{i,2} (φ_{i,2}(λ), R P) e^{ν_{i,2}(λ) x}` for the zone spatial ODE. -/
noncomputable def zoneModalSolution (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) (lam c1 c2 : ℂ)
    (x : ℝ) : Fin 2 → ℂ :=
  (c1 * Complex.exp (zoneEigenvalue1 v R P i lam * (x : ℂ))) • zoneEigenvector1 v R P i lam +
    (c2 * Complex.exp (zoneEigenvalue2 v R P i lam * (x : ℂ))) • zoneEigenvector2 v R P i lam

theorem zoneModalSolution_def (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) (lam c1 c2 : ℂ) (x : ℝ) :
    zoneModalSolution v R P i lam c1 c2 x =
      (c1 * Complex.exp (zoneEigenvalue1 v R P i lam * (x : ℂ))) • zoneEigenvector1 v R P i lam +
        (c2 * Complex.exp (zoneEigenvalue2 v R P i lam * (x : ℂ))) •
          zoneEigenvector2 v R P i lam := rfl

/-- `zoneModalSolution` solves the first-order spatial ODE `(c', q') = F_i(λ) (c, q)` everywhere
on `ℝ`. -/
theorem hasDerivAt_zoneModalSolution {v : Fin 4 → ℝ} {i : Fin 4} (hvi : v i ≠ 0)
    (R P : ℝ) (lam c1 c2 : ℂ) (x : ℝ) (r : Fin 2) :
    HasDerivAt (fun t ↦ zoneModalSolution v R P i lam c1 c2 t r)
      ((zoneMatrix v R P i lam *ᵥ zoneModalSolution v R P i lam c1 c2 x) r) x := by
  let ν1 := zoneEigenvalue1 v R P i lam
  let ν2 := zoneEigenvalue2 v R P i lam
  have hd1 : HasDerivAt
      (fun t : ℝ ↦ c1 * Complex.exp (ν1 * (t : ℂ)) * zoneEigenvector1 v R P i lam r)
      (c1 * (Complex.exp (ν1 * (x : ℂ)) * ν1) * zoneEigenvector1 v R P i lam r) x := by
    have hlin : HasDerivAt (fun t : ℝ ↦ ν1 * (t : ℂ)) ν1 x := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)).const_mul ν1
    exact ((hlin.cexp.const_mul c1).mul_const _)
  have hd2 : HasDerivAt
      (fun t : ℝ ↦ c2 * Complex.exp (ν2 * (t : ℂ)) * zoneEigenvector2 v R P i lam r)
      (c2 * (Complex.exp (ν2 * (x : ℂ)) * ν2) * zoneEigenvector2 v R P i lam r) x := by
    have hlin : HasDerivAt (fun t : ℝ ↦ ν2 * (t : ℂ)) ν2 x := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)).const_mul ν2
    exact ((hlin.cexp.const_mul c2).mul_const _)
  have hsum := hd1.add hd2
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · simp [zoneModalSolution_def, ν1, ν2]
  · rw [zoneModalSolution_def, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      zoneMatrix_mulVec_zoneEigenvector1 hvi, zoneMatrix_mulVec_zoneEigenvector2 hvi]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ν1, ν2]; ring

private lemma continuous_zoneModalSolution_entry (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4)
    (lam c1 c2 : ℂ) (r : Fin 2) :
    Continuous (fun x : ℝ ↦ zoneModalSolution v R P i lam c1 c2 x r) := by
  let ν1 := zoneEigenvalue1 v R P i lam
  let ν2 := zoneEigenvalue2 v R P i lam
  let e1 := zoneEigenvector1 v R P i lam r
  let e2 := zoneEigenvector2 v R P i lam r
  have hc1 : Continuous (fun x : ℝ ↦ c1 * Complex.exp (ν1 * (x : ℂ)) * e1) :=
    ((continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).mul continuous_const)
  have hc2 : Continuous (fun x : ℝ ↦ c2 * Complex.exp (ν2 * (x : ℂ)) * e2) :=
    ((continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).mul continuous_const)
  exact hc1.add hc2

/-- Every component of `zoneModalSolution` belongs to `TauCeti.IsInH1Interval (zoneLeft i)
(zoneRight i)`. -/
theorem zoneModalSolution_isInH1 {v : Fin 4 → ℝ} {i : Fin 4} (hvi : v i ≠ 0)
    (R P : ℝ) (lam c1 c2 : ℂ) (r : Fin 2) :
    TauCeti.IsInH1Interval (zoneLeft i) (zoneRight i)
      (fun x ↦ zoneModalSolution v R P i lam c1 c2 x r) := by
  let F := zoneMatrix v R P i lam
  have hc0 := continuous_zoneModalSolution_entry v R P i lam c1 c2 0
  have hc1 := continuous_zoneModalSolution_entry v R P i lam c1 c2 1
  have hcont : Continuous (fun x : ℝ ↦ (F *ᵥ zoneModalSolution v R P i lam c1 c2 x) r) := by
    have heq : (fun x : ℝ ↦ (F *ᵥ zoneModalSolution v R P i lam c1 c2 x) r) =
        fun x ↦ F r 0 * zoneModalSolution v R P i lam c1 c2 x 0 +
          F r 1 * zoneModalSolution v R P i lam c1 c2 x 1 :=
      funext fun x ↦ by simp [Matrix.mulVec, dotProduct]
    rw [heq]
    exact (continuous_const.mul hc0).add (continuous_const.mul hc1)
  exact isInH1Interval_of_hasDerivAt_cont hcont
    (fun x ↦ hasDerivAt_zoneModalSolution hvi R P lam c1 c2 x r)

/-- When `ν_{i,1}(λ) ≠ ν_{i,2}(λ)`, every `H¹` solution of the zone ODE on
`[zoneLeft i, zoneRight i]` has a unique representation in the two-mode exponential form. -/
theorem existsUnique_zoneModalSolution_of_ne {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i)
    {R P : ℝ} (hR : 0 < R) (hP : 0 < P) (i : Fin 4) {lam : ℂ}
    (hne : zoneEigenvalue1 v R P i lam ≠ zoneEigenvalue2 v R P i lam)
    {c q : ℝ → ℂ}
    (hc : TauCeti.IsInH1Interval (zoneLeft i) (zoneRight i) c)
    (hq : TauCeti.IsInH1Interval (zoneLeft i) (zoneRight i) q)
    (hc_ode : deriv c =ᵐ[volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))]
      fun x ↦ zoneMatrix v R P i lam 0 0 * c x + zoneMatrix v R P i lam 0 1 * q x)
    (hq_ode : deriv q =ᵐ[volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))]
      fun x ↦ zoneMatrix v R P i lam 1 0 * c x + zoneMatrix v R P i lam 1 1 * q x) :
    ∃! coeff : ℂ × ℂ, ∀ x ∈ Set.Icc (zoneLeft i) (zoneRight i),
      ![c x, q x] = zoneModalSolution v R P i lam coeff.1 coeff.2 x := by
  let x0 := zoneLeft i
  let ν1 := zoneEigenvalue1 v R P i lam
  let ν2 := zoneEigenvalue2 v R P i lam
  let φ1 := zonePhi1 v R P i lam
  let φ2 := zonePhi2 v R P i lam
  let rp : ℂ := ((R * P : ℝ) : ℂ)
  have hrp : rp ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos hR hP).ne'
  have hsub_ne : ν1 - ν2 ≠ 0 := sub_ne_zero.mpr hne
  have hprop := isInH1_system_ode_unique (zoneLeft_lt_zoneRight i) hc hq
    (zoneMatrix v R P i lam) hc_ode hq_ode
  have hmodal_prop : ∀ (c1 c2 : ℂ), ∀ x ∈ Set.Icc (zoneLeft i) (zoneRight i),
      zoneModalSolution v R P i lam c1 c2 x =
        NormedSpace.exp ((x - x0) • zoneMatrix v R P i lam) *ᵥ
          zoneModalSolution v R P i lam c1 c2 x0 := fun c1 c2 ↦ by
    have hm0 := zoneModalSolution_isInH1 (hv i).ne' R P lam c1 c2 0
    have hm1 := zoneModalSolution_isInH1 (hv i).ne' R P lam c1 c2 1
    have hode0 : deriv (fun x ↦ zoneModalSolution v R P i lam c1 c2 x 0) =ᵐ[
        volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))]
        fun x ↦ zoneMatrix v R P i lam 0 0 * zoneModalSolution v R P i lam c1 c2 x 0 +
          zoneMatrix v R P i lam 0 1 * zoneModalSolution v R P i lam c1 c2 x 1 :=
      Filter.Eventually.of_forall fun x ↦ by
        rw [(hasDerivAt_zoneModalSolution (hv i).ne' R P lam c1 c2 x 0).deriv]
        simp [Matrix.mulVec, dotProduct]
    have hode1 : deriv (fun x ↦ zoneModalSolution v R P i lam c1 c2 x 1) =ᵐ[
        volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))]
        fun x ↦ zoneMatrix v R P i lam 1 0 * zoneModalSolution v R P i lam c1 c2 x 0 +
          zoneMatrix v R P i lam 1 1 * zoneModalSolution v R P i lam c1 c2 x 1 :=
      Filter.Eventually.of_forall fun x ↦ by
        rw [(hasDerivAt_zoneModalSolution (hv i).ne' R P lam c1 c2 x 1).deriv]
        simp [Matrix.mulVec, dotProduct]
    intro x hx
    have h := isInH1_system_ode_unique (zoneLeft_lt_zoneRight i) hm0 hm1
      (zoneMatrix v R P i lam) hode0 hode1 x hx
    have hlhs : ![zoneModalSolution v R P i lam c1 c2 x 0,
        zoneModalSolution v R P i lam c1 c2 x 1] = zoneModalSolution v R P i lam c1 c2 x := by
      ext r; fin_cases r <;> rfl
    have hrhs : ![zoneModalSolution v R P i lam c1 c2 x0 0,
        zoneModalSolution v R P i lam c1 c2 x0 1] = zoneModalSolution v R P i lam c1 c2 x0 := by
      ext r; fin_cases r <;> rfl
    rwa [hlhs, hrhs] at h
  let c1_sol : ℂ := ((φ2 * (q x0 / rp) - c x0) / (ν1 - ν2)) * Complex.exp (-ν1 * (x0 : ℂ))
  let c2_sol : ℂ := ((c x0 - φ1 * (q x0 / rp)) / (ν1 - ν2)) * Complex.exp (-ν2 * (x0 : ℂ))
  have hphi_sub : φ2 - φ1 = ν1 - ν2 := by
    dsimp [φ1, φ2, ν1, ν2]; rw [zonePhi1_def, zonePhi2_def]; ring
  have hphi_ne : φ2 - φ1 ≠ 0 := hphi_sub.symm ▸ hsub_ne
  have hinit_eq : zoneModalSolution v R P i lam c1_sol c2_sol x0 = ![c x0, q x0] := by
    have he1 : c1_sol * Complex.exp (ν1 * (x0 : ℂ)) = (φ2 * (q x0 / rp) - c x0) / (ν1 - ν2) := by
      dsimp [c1_sol]
      rw [mul_assoc, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero, mul_one]
    have he2 : c2_sol * Complex.exp (ν2 * (x0 : ℂ)) = (c x0 - φ1 * (q x0 / rp)) / (ν1 - ν2) := by
      dsimp [c2_sol]
      rw [mul_assoc, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero, mul_one]
    ext r; fin_cases r
    · simp only [Fin.zero_eta, Fin.isValue, zoneModalSolution_def, zoneEigenvector1,
        zoneEigenvector2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
      change (c1_sol * Complex.exp (ν1 * (x0 : ℂ))) * φ1 +
        (c2_sol * Complex.exp (ν2 * (x0 : ℂ))) * φ2 = c x0
      rw [he1, he2, ← hphi_sub]
      field_simp [hphi_ne]; ring
    · simp only [Fin.mk_one, Fin.isValue, zoneModalSolution_def, zoneEigenvector1,
        zoneEigenvector2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one]
      change (c1_sol * Complex.exp (ν1 * (x0 : ℂ))) * rp +
        (c2_sol * Complex.exp (ν2 * (x0 : ℂ))) * rp = q x0
      rw [he1, he2, ← hphi_sub]
      field_simp [hphi_ne, hrp]; ring
  refine ⟨(c1_sol, c2_sol), fun x hx ↦ ?_, ?_⟩
  · rw [hprop x hx, hmodal_prop c1_sol c2_sol x hx, hinit_eq]
  · rintro ⟨d1, d2⟩ hd
    have hdx0 := hd x0 (Set.left_mem_Icc.mpr (zoneLeft_lt_zoneRight i).le)
    have h0 := (congrFun hdx0 0).symm
    have h1 := (congrFun hdx0 1).symm
    simp only [Fin.isValue, zoneModalSolution_def, zoneEigenvector1,
      zoneEigenvector2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1
    change d1 * Complex.exp (ν1 * (x0 : ℂ)) * φ1 + d2 * Complex.exp (ν2 * (x0 : ℂ)) * φ2 =
      c x0 at h0
    change d1 * Complex.exp (ν1 * (x0 : ℂ)) * rp + d2 * Complex.exp (ν2 * (x0 : ℂ)) * rp =
      q x0 at h1
    have hd1_exp : d1 * Complex.exp (ν1 * (x0 : ℂ)) =
        (φ2 * (q x0 / rp) - c x0) / (ν1 - ν2) := by
      rw [eq_div_iff hsub_ne, ← hphi_sub]
      have h1' : d1 * Complex.exp (ν1 * (x0 : ℂ)) + d2 * Complex.exp (ν2 * (x0 : ℂ)) =
          q x0 / rp := by rw [eq_div_iff hrp]; linear_combination h1
      linear_combination φ2 * h1' - h0
    have hd2_exp : d2 * Complex.exp (ν2 * (x0 : ℂ)) =
        (c x0 - φ1 * (q x0 / rp)) / (ν1 - ν2) := by
      rw [eq_div_iff hsub_ne, ← hphi_sub]
      have h1' : d1 * Complex.exp (ν1 * (x0 : ℂ)) + d2 * Complex.exp (ν2 * (x0 : ℂ)) =
          q x0 / rp := by rw [eq_div_iff hrp]; linear_combination h1
      linear_combination h0 - φ1 * h1'
    apply Prod.ext
    · calc d1 = d1 * Complex.exp (ν1 * (x0 : ℂ)) * Complex.exp (-ν1 * (x0 : ℂ)) := by
            rw [mul_assoc, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero, mul_one]
        _ = c1_sol := by rw [hd1_exp]
    · calc d2 = d2 * Complex.exp (ν2 * (x0 : ℂ)) * Complex.exp (-ν2 * (x0 : ℂ)) := by
            rw [mul_assoc, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero, mul_one]
        _ = c2_sol := by rw [hd2_exp]

end Papers.arxiv_2605_15973
