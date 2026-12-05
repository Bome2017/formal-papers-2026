module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Druskin, Shari Moskow, Mikhail
   Zaslavsky, "Data generated internal solutions for the plasma wave equation: error bounds and
   numerical experiments in two dimensions", arXiv:2608.04989, https://arxiv.org/abs/2608.04989.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04989.MatchingAndProjections
public import Papers.arxiv_2608_04989.Regularization

import PaperLib.Analysis.Matrix.CholeskyPerturbation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# General Error Bound and Two-Dimensional MIMO Plasma Wave Non-Vacuity

General stacked-$L^2$ error bounds relating data-generated internal solutions to sequential causal
projections and arbitrary admissible approximations through their quadrature-weighted mass matrices,
regularized Cholesky factor norm identities, aggregate relative error corollaries, and a concrete
two-dimensional multi-source plasma wave intended-domain joint non-vacuity witness, formalized under
standard Lean axioms.

## Main declarations

- **Mass-matrix mismatch ratio**: `massMismatchRatio`, `massMismatchRatio_def`,
  `massMismatchRatio_nonneg`, `massMismatchRatio_self`, `massMismatchRatio_eq_norm_inv_mul`.
- **Admissible error bounds and regularized norm identities**:
  `stackedNorm_dataGeneratedSolutions_sub_le_exact`,
  `stackedNorm_dataGeneratedSolutions_sub_le_quadratic`, `prop_general_bound_admissible`,
  `stackedNorm_diagShiftSolutions_sub_eq_frobenius`,
  `stackedNorm_eigenvalueFloorSolutions_sub_eq_frobenius`.
- **Causal-projection headline error bounds**: `prop_general_bound`,
  `prop_general_bound_of_linearIndependent`, `exists_threshold_prop_general_bound`,
  `aggRelError_dataGeneratedSolutions_le`, `best_admissible_and_error_bound`.
- **Two-dimensional MIMO plasma wave non-vacuity**: `exists_twoDim_mimo_plasma_wave_witness`.

## Source correspondence

`plasma_internal_solutions_2d_updated.tex` (`arXiv:2608.04989`):
- Section 4, Proposition 2 (`\label{prop:general-bound}`,
  eq. `\label{eq:general-bound}`, lines 204–251) and Remark 2 (lines 253–255).
- Subsection 6.1 (`\label{subsec:bestapprox}`, lines 386–405): aggregate relative error and
  data-generated to background ratio comparisons on two-dimensional multi-source plasma media.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_04989

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Mass-Matrix Mismatch Ratio -/

section MismatchRatio

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Dimensionless mass-matrix mismatch ratio
$\epsilon' = \kappa_2(M) \frac{\|M - \widehat{M}\|_F}{\|M\|_2}$ measuring the Frobenius discrepancy
between `M` and `M_hat` scaled by the Euclidean condition number of `M`. -/
noncomputable def massMismatchRatio (M M_hat : Matrix ι ι ℝ) : ℝ :=
  M.l2CondNumber * (‖M - M_hat‖ / ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) M‖)

theorem massMismatchRatio_def (M M_hat : Matrix ι ι ℝ) :
    massMismatchRatio M M_hat =
      M.l2CondNumber * (‖M - M_hat‖ / ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) M‖) := by rfl

theorem massMismatchRatio_nonneg (M M_hat : Matrix ι ι ℝ) : 0 ≤ massMismatchRatio M M_hat := by
  rw [massMismatchRatio_def]
  exact mul_nonneg M.l2CondNumber_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))

@[simp, grind =] theorem massMismatchRatio_self (M : Matrix ι ι ℝ) :
    massMismatchRatio M M = 0 := by
  simp [massMismatchRatio_def]

/-- For a positive definite matrix `M` on a nonempty index type, the condition-number mismatch
ratio simplifies to `‖M⁻¹‖_2 * ‖M - M_hat‖_F`. -/
theorem massMismatchRatio_eq_norm_inv_mul [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (M_hat : Matrix ι ι ℝ) :
    massMismatchRatio M M_hat =
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) M⁻¹‖ * ‖M - M_hat‖ := by
  have hM_unit : IsUnit M :=
    (M.isUnit_iff_isUnit_det).mpr (isUnit_iff_ne_zero.mpr hM.det_pos.ne')
  have hcond : 1 ≤ M.l2CondNumber := Matrix.one_le_l2CondNumber hM_unit
  rw [Matrix.l2CondNumber_eq_norm_toEuclideanCLM_mul] at hcond
  have hM_ne : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) M‖ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hcond; norm_num at hcond
  rw [massMismatchRatio_def, Matrix.l2CondNumber_eq_norm_toEuclideanCLM_mul]
  field_simp

end MismatchRatio

/-! ### Error Bounds for Arbitrary Admissible Approximations and Regularized Factors -/

section AdmissibleErrorBound

variable {ι P : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [Fintype P] [DecidableEq P]

/-- Non-asymptotic stacked-$L^2$ error bound between `dataGeneratedSolutions U₀ hM hM₀` and any
admissible approximation `B` throughout the regime `massMismatchRatio M (massMatrix W B) < 1`:
$\|\mathbf{U} - B\|_2 \le
  \frac{\sqrt{1 + \epsilon'}}{\sqrt{2}(1 - \epsilon')} \|L\|_2 \epsilon'$. -/
theorem stackedNorm_dataGeneratedSolutions_sub_le_exact {W : P → ℝ} {U₀ B : Matrix ι P ℝ}
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (hM₀ : (massMatrix W U₀).PosDef)
    (hB : IsAdmissible U₀ B) (hε : massMismatchRatio M (massMatrix W B) < 1) :
    stackedNorm W (dataGeneratedSolutions U₀ hM hM₀ - B) ≤
      ((1 / Real.sqrt 2) * Real.sqrt (1 + massMismatchRatio M (massMatrix W B)) /
          (1 - massMismatchRatio M (massMatrix W B))) *
        ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (choleskyFactor hM)‖ *
        massMismatchRatio M (massMatrix W B) := by
  rw [stackedNorm_dataGeneratedSolutions_sub_eq_frobenius hM hM₀ hB, choleskyFactor_def,
    choleskyFactor_def]
  rw [massMismatchRatio_def] at hε ⊢
  exact hM.frobenius_norm_minimalCholesky_sub_le_of_posDef_of_l2CondNumber
    (posDef_massMatrix_of_isAdmissible hM₀ hB) hε

/-- First-order plus explicit quadratic-remainder stacked-$L^2$ error bound between
`dataGeneratedSolutions U₀ hM hM₀` and any admissible approximation `B` when `ε' < 1`:
$\|\mathbf{U} - B\|_2 \le \frac{1}{\sqrt{2}} \|L\|_2 \epsilon' +
\frac{3}{2\sqrt{2}(1 - \epsilon')} \|L\|_2 (\epsilon')^2$. -/
theorem stackedNorm_dataGeneratedSolutions_sub_le_quadratic {W : P → ℝ} {U₀ B : Matrix ι P ℝ}
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (hM₀ : (massMatrix W U₀).PosDef)
    (hB : IsAdmissible U₀ B) (hε : massMismatchRatio M (massMatrix W B) < 1) :
    let ε' := massMismatchRatio M (massMatrix W B)
    stackedNorm W (dataGeneratedSolutions U₀ hM hM₀ - B) ≤
      (1 / Real.sqrt 2) * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (choleskyFactor hM)‖ * ε' +
        (3 / (2 * Real.sqrt 2 * (1 - ε'))) *
          ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (choleskyFactor hM)‖ * ε' ^ 2 := by
  intro ε'
  have hε' : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) M⁻¹‖ * ‖M - massMatrix W B‖ < 1 := by
    rwa [← massMismatchRatio_eq_norm_inv_mul hM]
  rw [stackedNorm_dataGeneratedSolutions_sub_eq_frobenius hM hM₀ hB, choleskyFactor_def,
    choleskyFactor_def]
  simpa only [ε', massMismatchRatio_eq_norm_inv_mul hM] using
    hM.frobenius_norm_minimalCholesky_sub_le_quadratic_of_posDef
      (posDef_massMatrix_of_isAdmissible hM₀ hB) hε'

/-- **General admissible error bound**: for any admissible approximation `B` relative to `U₀` with
`massMismatchRatio (massMatrix W U) (massMatrix W B) ≤ 1 / 5`, the data-generated internal
solutions satisfy $\|\mathbf{U} - B\|_2 \le \epsilon' \|U\|_2$. -/
theorem prop_general_bound_admissible {W : P → ℝ} {U U₀ B : Matrix ι P ℝ}
    (hM : (massMatrix W U).PosDef) (hM₀ : (massMatrix W U₀).PosDef) (hB : IsAdmissible U₀ B)
    (hε : massMismatchRatio (massMatrix W U) (massMatrix W B) ≤ 1 / 5) :
    stackedNorm W (dataGeneratedSolutions U₀ hM hM₀ - B) ≤
      massMismatchRatio (massMatrix W U) (massMatrix W B) * stackedNorm W U := by
  have hpert : (massMatrix W U).l2CondNumber *
      (‖massMatrix W U - massMatrix W B‖ /
        ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (massMatrix W U)‖) ≤ 1 / 5 := by
    rwa [← massMismatchRatio_def]
  have hchol : ‖choleskyFactor hM - choleskyFactor (posDef_massMatrix_of_isAdmissible hM₀ hB)‖ ≤
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (choleskyFactor hM)‖ *
        massMismatchRatio (massMatrix W U) (massMatrix W B) := by
    rw [choleskyFactor_def, choleskyFactor_def, massMismatchRatio_def]
    exact hM.frobenius_norm_minimalCholesky_sub_le_linear_of_posDef_of_l2CondNumber
      (posDef_massMatrix_of_isAdmissible hM₀ hB) hpert
  calc stackedNorm W (dataGeneratedSolutions U₀ hM hM₀ - B)
      = ‖choleskyFactor hM - choleskyFactor (posDef_massMatrix_of_isAdmissible hM₀ hB)‖ :=
        stackedNorm_dataGeneratedSolutions_sub_eq_frobenius hM hM₀ hB
    _ ≤ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (choleskyFactor hM)‖ *
          massMismatchRatio (massMatrix W U) (massMatrix W B) := hchol
    _ ≤ ‖choleskyFactor hM‖ * massMismatchRatio (massMatrix W U) (massMatrix W B) :=
        mul_le_mul_of_nonneg_right (Matrix.norm_toEuclideanCLM_le_frobenius_norm _)
          (massMismatchRatio_nonneg _ _)
    _ = massMismatchRatio (massMatrix W U) (massMatrix W B) * stackedNorm W U := by
        rw [← stackedNorm_eq_frobenius_choleskyFactor W U hM rfl, mul_comm]

/-- Stacked-to-Frobenius norm identity $\|\mathbf{U}_\alpha - B\|_2 = \|L_\alpha - \widehat{L}\|_F$
for diagonal-shift regularized reconstructions against any admissible approximation `B`. -/
theorem stackedNorm_diagShiftSolutions_sub_eq_frobenius {W : P → ℝ} {U₀ B : Matrix ι P ℝ}
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {α ε : ℝ} (hε : 0 < ε)
    (hα : minDiagonalShift hM ε ≤ α) (hM₀ : (massMatrix W U₀).PosDef) (hB : IsAdmissible U₀ B) :
    stackedNorm W (diagShiftSolutions U₀ hM hε hα hM₀ - B) =
      ‖choleskyFactor (posDef_diagonalShiftReg hM hε hα) -
        choleskyFactor (posDef_massMatrix_of_isAdmissible hM₀ hB)‖ := by
  rw [diagShiftSolutions_def]
  exact stackedNorm_dataGeneratedSolutions_sub_eq_frobenius
    (posDef_diagonalShiftReg hM hε hα) hM₀ hB

/-- Stacked-to-Frobenius norm identity
$\|\mathbf{U}_{\rho,\epsilon} - B\|_2 = \|L_{\rho,\epsilon} - \widehat{L}\|_F$ for eigenvalue-floor
regularized reconstructions against any admissible approximation `B`. -/
theorem stackedNorm_eigenvalueFloorSolutions_sub_eq_frobenius {W : P → ℝ} {U₀ B : Matrix ι P ℝ}
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (ρ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hM₀ : (massMatrix W U₀).PosDef) (hB : IsAdmissible U₀ B) :
    stackedNorm W (eigenvalueFloorSolutions U₀ hM ρ hε hM₀ - B) =
      ‖choleskyFactor (posDef_eigenvalueFloorReg hM ρ hε) -
        choleskyFactor (posDef_massMatrix_of_isAdmissible hM₀ hB)‖ := by
  rw [eigenvalueFloorSolutions_def]
  exact stackedNorm_dataGeneratedSolutions_sub_eq_frobenius
    (posDef_eigenvalueFloorReg hM ρ hε) hM₀ hB

end AdmissibleErrorBound

/-! ### General Error Bound Relative to the Best Admissible Causal Projection -/

section GeneralErrorBound

section FixedProblem

variable {ι P : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [Fintype P] [DecidableEq P]

/-- **General error bound**: when the sequential causal projection $\widehat{U}$ is admissible and
the mass-matrix mismatch ratio $\epsilon' = \kappa_2(M) \|M - \widehat{M}\|_F / \|M\|_2$ satisfies
$\epsilon' \le 1 / 5$, the data-generated internal solutions satisfy
$\|\mathbf{U} - \widehat{U}\|_2 \le \epsilon' \|U\|_2$. -/
theorem prop_general_bound {W : P → ℝ} (hW : ∀ p, 0 < W p) {U U₀ : Matrix ι P ℝ}
    (hM : (massMatrix W U).PosDef) (hM₀ : (massMatrix W U₀).PosDef)
    (h_adm : IsAdmissible U₀ (causalProjection hW U₀ U))
    (hε : massMismatchRatio (massMatrix W U) (massMatrix W (causalProjection hW U₀ U)) ≤ 1 / 5) :
    stackedNorm W (dataGeneratedSolutions U₀ hM hM₀ - causalProjection hW U₀ U) ≤
      massMismatchRatio (massMatrix W U) (massMatrix W (causalProjection hW U₀ U)) *
        stackedNorm W U :=
  prop_general_bound_admissible hM hM₀ h_adm hε

/-- Specialization of `prop_general_bound` parameterized directly by positive quadrature weights
`W > 0` and row linear independence of `U` and `U₀`. -/
theorem prop_general_bound_of_linearIndependent {W : P → ℝ} (hW : ∀ p, 0 < W p)
    {U U₀ : Matrix ι P ℝ} (hU : LinearIndependent ℝ (fun i : ι ↦ U i))
    (hU₀ : LinearIndependent ℝ (fun i : ι ↦ U₀ i))
    (h_adm : IsAdmissible U₀ (causalProjection hW U₀ U))
    (hε : massMismatchRatio (massMatrix W U) (massMatrix W (causalProjection hW U₀ U)) ≤ 1 / 5) :
    stackedNorm W
        (dataGeneratedSolutions U₀ ((posDef_massMatrix_iff hW U).mpr hU)
          ((posDef_massMatrix_iff hW U₀).mpr hU₀) - causalProjection hW U₀ U) ≤
      massMismatchRatio (massMatrix W U) (massMatrix W (causalProjection hW U₀ U)) *
        stackedNorm W U :=
  prop_general_bound hW ((posDef_massMatrix_iff hW U).mpr hU)
    ((posDef_massMatrix_iff hW U₀).mpr hU₀) h_adm hε

/-- Aggregate relative error decomposition: under the hypotheses of `prop_general_bound`,
$E_{\mathrm{agg}}(\mathbf{U}) \le E_{\mathrm{agg}}(\widehat{U}) + \epsilon'$. -/
theorem aggRelError_dataGeneratedSolutions_le {W : P → ℝ} (hW : ∀ p, 0 < W p)
    {U U₀ : Matrix ι P ℝ} (hM : (massMatrix W U).PosDef) (hM₀ : (massMatrix W U₀).PosDef)
    (h_adm : IsAdmissible U₀ (causalProjection hW U₀ U))
    (hε : massMismatchRatio (massMatrix W U) (massMatrix W (causalProjection hW U₀ U)) ≤ 1 / 5) :
    aggRelError W U (dataGeneratedSolutions U₀ hM hM₀) ≤
      aggRelError W U (causalProjection hW U₀ U) +
        massMismatchRatio (massMatrix W U) (massMatrix W (causalProjection hW U₀ U)) := by
  have hU_li : LinearIndependent ℝ (fun i : ι ↦ U i) := (posDef_massMatrix_iff hW U).mp hM
  let ⟨i₀⟩ := ‹Nonempty ι›
  have hU_ne : U ≠ 0 := fun h0 ↦ hU_li.ne_zero i₀ (by rw [h0]; rfl)
  have hnorm_pos : 0 < stackedNorm W U :=
    lt_of_le_of_ne (stackedNorm_nonneg W U)
      (Ne.symm (mt (stackedNorm_eq_zero_iff hW U).mp hU_ne))
  have htri : stackedNorm W (U - dataGeneratedSolutions U₀ hM hM₀) ≤
      stackedNorm W (U - causalProjection hW U₀ U) +
        massMismatchRatio (massMatrix W U) (massMatrix W (causalProjection hW U₀ U)) *
          stackedNorm W U := by
    have h1 := stackedNorm_sub_le_add (fun p ↦ (hW p).le) U (causalProjection hW U₀ U)
      (dataGeneratedSolutions U₀ hM hM₀)
    have h2 : stackedNorm W (causalProjection hW U₀ U - dataGeneratedSolutions U₀ hM hM₀) =
        stackedNorm W (dataGeneratedSolutions U₀ hM hM₀ - causalProjection hW U₀ U) := by
      rw [← stackedNorm_neg, neg_sub]
    linarith [prop_general_bound hW hM hM₀ h_adm hε]
  rw [aggRelError_def, aggRelError_def]
  calc stackedNorm W (U - dataGeneratedSolutions U₀ hM hM₀) / stackedNorm W U
      ≤ (stackedNorm W (U - causalProjection hW U₀ U) +
          massMismatchRatio (massMatrix W U) (massMatrix W (causalProjection hW U₀ U)) *
            stackedNorm W U) / stackedNorm W U :=
        div_le_div_of_nonneg_right htri hnorm_pos.le
    _ = stackedNorm W (U - causalProjection hW U₀ U) / stackedNorm W U +
          massMismatchRatio (massMatrix W U) (massMatrix W (causalProjection hW U₀ U)) := by
        rw [add_div, mul_div_cancel_right₀ _ hnorm_pos.ne']

/-- **Combined admissibility, optimality, and error bound**: when `W > 0`, `U` and `U₀` have
linearly independent rows, `scatteredToPivotRatio hW hU₀ U < 1`, and
`massMismatchRatio (massMatrix W U) (massMatrix W (causalProjection hW U₀ U)) ≤ 1 / 5`, the
sequential causal projection is admissible, minimizes `stackedNorm W (U - B)` over all admissible
approximations `B`, approximates `dataGeneratedSolutions` within `ε' * stackedNorm W U`, and bounds
`aggRelError W U (dataGeneratedSolutions ...)`. -/
theorem best_admissible_and_error_bound {W : P → ℝ} (hW : ∀ p, 0 < W p) {U U₀ : Matrix ι P ℝ}
    (hU : LinearIndependent ℝ (fun i : ι ↦ U i)) (hU₀ : LinearIndependent ℝ (fun i : ι ↦ U₀ i))
    (hr : scatteredToPivotRatio hW hU₀ U < 1)
    (hε : massMismatchRatio (massMatrix W U) (massMatrix W (causalProjection hW U₀ U)) ≤ 1 / 5) :
    let hM := (posDef_massMatrix_iff hW U).mpr hU
    let hM₀ := (posDef_massMatrix_iff hW U₀).mpr hU₀
    IsAdmissible U₀ (causalProjection hW U₀ U) ∧
      (∀ B : Matrix ι P ℝ, IsAdmissible U₀ B →
        stackedNorm W (U - causalProjection hW U₀ U) ≤ stackedNorm W (U - B)) ∧
      stackedNorm W (dataGeneratedSolutions U₀ hM hM₀ - causalProjection hW U₀ U) ≤
        massMismatchRatio (massMatrix W U) (massMatrix W (causalProjection hW U₀ U)) *
          stackedNorm W U ∧
      aggRelError W U (dataGeneratedSolutions U₀ hM hM₀) ≤
        aggRelError W U (causalProjection hW U₀ U) +
          massMismatchRatio (massMatrix W U) (massMatrix W (causalProjection hW U₀ U)) := by
  intro hM hM₀
  have h_adm : IsAdmissible U₀ (causalProjection hW U₀ U) :=
    (isAdmissible_causalProjection_of_scatteredToPivotRatio_lt_one hW hU₀ U hr).2
  exact ⟨h_adm, fun _ hB ↦ stackedNorm_sub_causalProjection_le_of_isAdmissible hW U₀ U hB,
    prop_general_bound hW hM hM₀ h_adm hε,
    aggRelError_dataGeneratedSolutions_le hW hM hM₀ h_adm hε⟩

end FixedProblem

/-- Dimension-uniform existential threshold form of `prop_general_bound`: there exists an explicit
universal constant `δ₀ > 0` (witnessed by `δ₀ = 1 / 5`) such that whenever `ε' ≤ δ₀` and
`causalProjection hW U₀ U` is admissible, `‖U_dg - U_hat‖_2 ≤ ε' * ‖U‖_2`. -/
theorem exists_threshold_prop_general_bound.{u, v} :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ {ι : Type u} {P : Type v} [Fintype ι] [LinearOrder ι] [Nonempty ι]
        [Fintype P] [DecidableEq P] {W : P → ℝ} (hW : ∀ p, 0 < W p) {U U₀ : Matrix ι P ℝ}
        (hM : (massMatrix W U).PosDef) (hM₀ : (massMatrix W U₀).PosDef),
        IsAdmissible U₀ (causalProjection hW U₀ U) →
        massMismatchRatio (massMatrix W U) (massMatrix W (causalProjection hW U₀ U)) ≤ δ₀ →
        stackedNorm W (dataGeneratedSolutions U₀ hM hM₀ - causalProjection hW U₀ U) ≤
          massMismatchRatio (massMatrix W U) (massMatrix W (causalProjection hW U₀ U)) *
            stackedNorm W U := by
  refine ⟨1 / 5, by norm_num, ?_⟩
  intro ι P _ _ _ _ _ W hW U U₀ hM hM₀ h_adm hε
  exact prop_general_bound hW hM hM₀ h_adm hε

end GeneralErrorBound

/-! ### Two-Dimensional Multi-Source Plasma Wave Intended-Domain Non-Vacuity -/

section TwoDimPlasmaWaveWitness

noncomputable section

private lemma sum_grid2D (f : Fin 2 × Fin 2 → ℝ) :
    (∑ p : Fin 2 × Fin 2, f p) = f (0, 0) + f (0, 1) + f (1, 0) + f (1, 1) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; ring

private lemma sum_fin22 (f : Fin (2 * 2) → ℝ) :
    (∑ i : Fin (2 * 2), f i) = f 0 + f 1 + f 2 + f 3 :=
  Fin.sum_univ_four f

private def w2D : Fin 2 × Fin 2 → ℝ := fun _ ↦ 1 / 4
private lemma w2D_pos (p : Fin 2 × Fin 2) : 0 < w2D p := by norm_num [w2D]
private def mode1D (k x : Fin 2) : ℝ := if k = 1 ∧ x = 1 then -1 else 1
private def mode2D (k p : Fin 2 × Fin 2) : ℝ := mode1D k.1 p.1 * mode1D k.2 p.2

private lemma weightedRowInner_mode2D (k l : Fin 2 × Fin 2) :
    weightedRowInner w2D (mode2D k) (mode2D l) = if k = l then 1 else 0 := by
  rw [weightedRowInner_def, sum_grid2D]
  rcases k with ⟨k₁, k₂⟩; rcases l with ⟨l₁, l₂⟩
  fin_cases k₁ <;> fin_cases k₂ <;> fin_cases l₁ <;> fin_cases l₂ <;>
    norm_num [w2D, mode2D, mode1D]

private lemma sum_mode2D_repr (u : Fin 2 × Fin 2 → ℝ) :
    (∑ k : Fin 2 × Fin 2, weightedRowInner w2D (mode2D k) u • mode2D k) = u := by
  ext ⟨p₁, p₂⟩; rw [Finset.sum_apply, sum_grid2D]
  simp only [Pi.smul_apply, smul_eq_mul, weightedRowInner_def, sum_grid2D]
  fin_cases p₁ <;> fin_cases p₂ <;> norm_num [w2D, mode2D, mode1D] <;> ring

private def basis2D :
    HilbertBasis (Fin 2 × Fin 2) ℝ (EuclideanSpace ℝ (Fin 2 × Fin 2)) :=
  let v : Fin 2 × Fin 2 → EuclideanSpace ℝ (Fin 2 × Fin 2) :=
    fun k ↦ weightedEuclideanEquiv w2D_pos (mode2D k)
  have hon : Orthonormal ℝ v := orthonormal_iff_ite.mpr fun k l ↦ by
    rw [inner_weightedEuclideanEquiv, weightedRowInner_mode2D]
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) := fun x _ ↦ by
    let u := (weightedEuclideanEquiv w2D_pos).symm x
    have hx : x = ∑ k : Fin 2 × Fin 2, weightedRowInner w2D (mode2D k) u • v k := by
      calc x = weightedEuclideanEquiv w2D_pos u :=
            (LinearEquiv.apply_symm_apply (weightedEuclideanEquiv w2D_pos) x).symm
        _ = weightedEuclideanEquiv w2D_pos
              (∑ k : Fin 2 × Fin 2, weightedRowInner w2D (mode2D k) u • mode2D k) := by
            rw [sum_mode2D_repr]
        _ = ∑ k : Fin 2 × Fin 2, weightedRowInner w2D (mode2D k) u • v k := by
            rw [map_sum]; exact Finset.sum_congr rfl fun k _ ↦ map_smul _ _ _
    rw [hx]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  (OrthonormalBasis.mk hon hsp).toHilbertBasis

private lemma coe_basis2D (k : Fin 2 × Fin 2) :
    basis2D k = weightedEuclideanEquiv w2D_pos (mode2D k) := by
  dsimp only [basis2D]; rw [OrthonormalBasis.coe_toHilbertBasis, OrthonormalBasis.coe_mk]

private lemma repr_basis2D (u : Fin 2 × Fin 2 → ℝ) (k : Fin 2 × Fin 2) :
    basis2D.repr (weightedEuclideanEquiv w2D_pos u) k = weightedRowInner w2D (mode2D k) u := by
  rw [basis2D.repr_apply_apply, coe_basis2D, inner_weightedEuclideanEquiv]

private lemma symm_waveField_basis2D (ev : Fin 2 × Fin 2 → ℝ) (u : Fin 2 × Fin 2 → ℝ) (t : ℝ) :
    (weightedEuclideanEquiv w2D_pos).symm
        (waveField basis2D ev (weightedEuclideanEquiv w2D_pos u) t) =
      ∑ k : Fin 2 × Fin 2,
        (Real.cos (t * Real.sqrt (ev k)) * weightedRowInner w2D (mode2D k) u) • mode2D k := by
  let w := waveField basis2D ev (weightedEuclideanEquiv w2D_pos u) t
  have hw : w = ∑ k : Fin 2 × Fin 2, basis2D.repr w k • basis2D k :=
    (basis2D.hasSum_repr w).unique (hasSum_fintype _)
  calc (weightedEuclideanEquiv w2D_pos).symm w
      = (weightedEuclideanEquiv w2D_pos).symm
          (∑ k : Fin 2 × Fin 2, basis2D.repr w k • basis2D k) := by rw [← hw]
    _ = ∑ k : Fin 2 × Fin 2,
          basis2D.repr w k • (weightedEuclideanEquiv w2D_pos).symm (basis2D k) := by
        rw [map_sum]; exact Finset.sum_congr rfl fun k _ ↦ map_smul _ _ _
    _ = ∑ k : Fin 2 × Fin 2,
          (Real.cos (t * Real.sqrt (ev k)) * weightedRowInner w2D (mode2D k) u) • mode2D k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [coe_basis2D, LinearEquiv.symm_apply_apply, repr_waveField, repr_basis2D]

private lemma posDef_and_norm_inv_le_of_rayleigh {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM_symm : M.IsSymm) {c : ℝ} (hc : 0 < c)
    (hquad : ∀ x : ι → ℝ, c * (∑ i : ι, (x i) ^ 2) ≤ x ⬝ᵥ (M *ᵥ x)) :
    M.PosDef ∧ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) M⁻¹‖ ≤ c⁻¹ := by
  have hM_pd : M.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hM_symm)
      fun x hx ↦ ?_
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have hsum_pos : 0 < ∑ j : ι, (x j) ^ 2 := lt_of_lt_of_le (sq_pos_of_ne_zero hi)
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i))
    rw [star_trivial]; exact (mul_pos hc hsum_pos).trans_le (hquad x)
  refine ⟨hM_pd, ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc.le) fun y ↦ ?_⟩
  let v := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) M⁻¹ y
  have hdet : IsUnit M.det := isUnit_iff_ne_zero.mpr hM_pd.det_pos.ne'
  have hMv : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) M v = y := by
    change (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) M *
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) M⁻¹) y = y
    rw [← map_mul, Matrix.mul_nonsing_inv M hdet, map_one, one_apply_eq_self]
  have hv_sq : ‖v‖ ^ 2 = ∑ i : ι, (v.ofLp i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  have hcs : c * ‖v‖ ^ 2 ≤ ‖v‖ * ‖y‖ := by
    calc c * ‖v‖ ^ 2
        ≤ v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by rw [hv_sq]; exact hquad v.ofLp
      _ = ⟪v, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) M v⟫_ℝ :=
          (Matrix.inner_toEuclideanCLM M v v).symm
      _ = ⟪v, y⟫_ℝ := by rw [hMv]
      _ ≤ ‖v‖ * ‖y‖ := real_inner_le_norm v y
  rcases eq_or_lt_of_le (norm_nonneg v) with hv0 | hv_pos
  · rw [← hv0]; exact mul_nonneg (inv_nonneg.mpr hc.le) (norm_nonneg y)
  · have hle : c * ‖v‖ ≤ ‖y‖ := by nlinarith
    calc ‖v‖ = c⁻¹ * (c * ‖v‖) := by rw [inv_mul_cancel_left₀ hc.ne']
      _ ≤ c⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hc.le)

private def evBg2D : Fin 2 × Fin 2 → ℝ
  | (0, 0) => 0 | (0, 1) => (Real.pi / 2) ^ 2
  | (1, 0) => (Real.pi / 2) ^ 2 | (1, 1) => Real.pi ^ 2

private def evPlasma2D : Fin 2 × Fin 2 → ℝ
  | (0, 0) => (Real.arccos (3 / 4)) ^ 2 | (0, 1) => (Real.arccos (-1 / 64)) ^ 2
  | (1, 0) => (Real.arccos (-3 / 64)) ^ 2 | (1, 1) => (2 * Real.pi - Real.arccos (-3 / 4)) ^ 2

private def boundarySource2D (m : Fin 2) (p : Fin 2 × Fin 2) : ℝ := if p = (0, m) then 4 else 0

private lemma cos_sqrt_evBg2D :
    Real.cos (1 * Real.sqrt (evBg2D (0, 0))) = 1 ∧
    Real.cos (1 * Real.sqrt (evBg2D (0, 1))) = 0 ∧
    Real.cos (1 * Real.sqrt (evBg2D (1, 0))) = 0 ∧
    Real.cos (1 * Real.sqrt (evBg2D (1, 1))) = -1 := by
  have hpi2 : 0 ≤ Real.pi / 2 := by positivity
  exact ⟨by simp [evBg2D], by simp [evBg2D, Real.sqrt_sq hpi2, Real.cos_pi_div_two],
    by simp [evBg2D, Real.sqrt_sq hpi2, Real.cos_pi_div_two],
    by simp [evBg2D, Real.sqrt_sq Real.pi_pos.le, Real.cos_pi]⟩

private lemma cos_sqrt_evPlasma2D :
    Real.cos (1 * Real.sqrt (evPlasma2D (0, 0))) = 3 / 4 ∧
    Real.cos (1 * Real.sqrt (evPlasma2D (0, 1))) = -1 / 64 ∧
    Real.cos (1 * Real.sqrt (evPlasma2D (1, 0))) = -3 / 64 ∧
    Real.cos (1 * Real.sqrt (evPlasma2D (1, 1))) = -3 / 4 := by
  have hlt : Real.arccos (-3 / 4) < Real.pi := Real.arccos_lt_pi.mpr (by norm_num)
  have hnn : 0 ≤ 2 * Real.pi - Real.arccos (-3 / 4) := by linarith [Real.pi_pos]
  exact ⟨by rw [one_mul, evPlasma2D, Real.sqrt_sq (Real.arccos_nonneg _),
      Real.cos_arccos (by norm_num) (by norm_num)],
    by rw [one_mul, evPlasma2D, Real.sqrt_sq (Real.arccos_nonneg _),
      Real.cos_arccos (by norm_num) (by norm_num)],
    by rw [one_mul, evPlasma2D, Real.sqrt_sq (Real.arccos_nonneg _),
      Real.cos_arccos (by norm_num) (by norm_num)],
    by rw [one_mul, evPlasma2D, Real.sqrt_sq hnn, Real.cos_two_pi_sub,
      Real.cos_arccos (by norm_num) (by norm_num)]⟩

private lemma evBg2D_lt_evPlasma2D (k : Fin 2 × Fin 2) :
    0 ≤ evBg2D k ∧ evBg2D k < evPlasma2D k := by
  rcases k with ⟨k₁, k₂⟩; fin_cases k₁ <;> fin_cases k₂
  · exact ⟨by norm_num [evBg2D],
      by simpa [evBg2D, evPlasma2D] using sq_pos_of_pos (Real.arccos_pos.mpr (by norm_num))⟩
  · exact ⟨by simp [evBg2D, sq_nonneg], pow_lt_pow_left₀
      (Real.pi_div_two_lt_arccos.mpr (by norm_num)) (by positivity) two_ne_zero⟩
  · exact ⟨by simp [evBg2D, sq_nonneg], pow_lt_pow_left₀
      (Real.pi_div_two_lt_arccos.mpr (by norm_num)) (by positivity) two_ne_zero⟩
  · have hlt : Real.arccos (-3 / 4) < Real.pi := Real.arccos_lt_pi.mpr (by norm_num)
    exact ⟨by simp [evBg2D, sq_nonneg], pow_lt_pow_left₀ (by linarith) Real.pi_pos.le two_ne_zero⟩

private def explicitSnap (c₀₀ c₀₁ c₁₀ c₁₁ : ℝ) : Matrix (Fin (2 * 2)) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun i p ↦
    if i = 0 then (if p = (0, 0) then 4 else 0)
    else if i = 1 then (if p = (0, 1) then 4 else 0)
    else if i = 2 then
      (if p = (0, 0) then c₀₀ + c₀₁ + c₁₀ + c₁₁ else if p = (0, 1) then c₀₀ - c₀₁ + c₁₀ - c₁₁
       else if p = (1, 0) then c₀₀ + c₀₁ - c₁₀ - c₁₁ else c₀₀ - c₀₁ - c₁₀ + c₁₁)
    else
      (if p = (0, 0) then c₀₀ - c₀₁ + c₁₀ - c₁₁ else if p = (0, 1) then c₀₀ + c₀₁ + c₁₀ + c₁₁
       else if p = (1, 0) then c₀₀ - c₀₁ - c₁₀ + c₁₁ else c₀₀ + c₀₁ - c₁₀ - c₁₁)

private lemma snap_eq_explicitSnap (ev : Fin 2 × Fin 2 → ℝ) {c₀₀ c₀₁ c₁₀ c₁₁ : ℝ}
    (hc : Real.cos (1 * Real.sqrt (ev (0, 0))) = c₀₀ ∧
      Real.cos (1 * Real.sqrt (ev (0, 1))) = c₀₁ ∧
      Real.cos (1 * Real.sqrt (ev (1, 0))) = c₁₀ ∧
      Real.cos (1 * Real.sqrt (ev (1, 1))) = c₁₁) :
    (Matrix.of fun a p ↦ (weightedEuclideanEquiv w2D_pos).symm
      (snapshot basis2D ev (fun m ↦ weightedEuclideanEquiv w2D_pos (boundarySource2D m)) 1
        ((timeMajorEquiv 2 2).symm a).1 ((timeMajorEquiv 2 2).symm a).2) p) =
      explicitSnap c₀₀ c₀₁ c₁₀ c₁₁ := by
  obtain ⟨h00, h01, h10, h11⟩ := hc
  let src := fun m ↦ weightedEuclideanEquiv w2D_pos (boundarySource2D m)
  ext a ⟨p₁, p₂⟩; rw [Matrix.of_apply, explicitSnap, Matrix.of_apply, timeMajorEquiv_symm_apply]
  fin_cases a <;> dsimp only
  · change (weightedEuclideanEquiv w2D_pos).symm (snapshot basis2D ev src 1 0 0) (p₁, p₂) = _
    rw [snapshot_zero, LinearEquiv.symm_apply_apply]
    fin_cases p₁ <;> fin_cases p₂ <;> norm_num [boundarySource2D]
  · change (weightedEuclideanEquiv w2D_pos).symm (snapshot basis2D ev src 1 0 1) (p₁, p₂) = _
    rw [snapshot_zero, LinearEquiv.symm_apply_apply]
    fin_cases p₁ <;> fin_cases p₂ <;> norm_num [boundarySource2D]
  · change (weightedEuclideanEquiv w2D_pos).symm (snapshot basis2D ev src 1 1 0) (p₁, p₂) = _
    rw [snapshot_def, Nat.cast_one, one_mul, symm_waveField_basis2D, Finset.sum_apply, sum_grid2D]
    simp only [Pi.smul_apply, smul_eq_mul, h00, h01, h10, h11, weightedRowInner_def, sum_grid2D]
    fin_cases p₁ <;> fin_cases p₂ <;> norm_num [w2D, mode2D, mode1D, boundarySource2D] <;> ring
  · change (weightedEuclideanEquiv w2D_pos).symm (snapshot basis2D ev src 1 1 1) (p₁, p₂) = _
    rw [snapshot_def, Nat.cast_one, one_mul, symm_waveField_basis2D, Finset.sum_apply, sum_grid2D]
    simp only [Pi.smul_apply, smul_eq_mul, h00, h01, h10, h11, weightedRowInner_def, sum_grid2D]
    fin_cases p₁ <;> fin_cases p₂ <;> norm_num [w2D, mode2D, mode1D, boundarySource2D] <;> ring

private def explicitBgSnap : Matrix (Fin (2 * 2)) (Fin 2 × Fin 2) ℝ := explicitSnap 1 0 0 (-1)
private def explicitPlasmaSnap : Matrix (Fin (2 * 2)) (Fin 2 × Fin 2) ℝ :=
  explicitSnap (3 / 4) (-1 / 64) (-3 / 64) (-3 / 4)

private def explicitCausalCoeff : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else 0) else if i = 1 then (if j = 1 then 1 else 0)
    else if i = 2 then
      (if j = 0 then -1 / 64 else if j = 1 then -1 / 64 else if j = 2 then 49 / 64 else 0)
    else (if j = 0 then -1 / 64 else if j = 1 then -1 / 32 else if j = 2 then 1 / 32 else 49 / 64)

private def explicitBgCholesky : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 2 else 0) else if i = 1 then (if j = 1 then 2 else 0)
    else if i = 2 then (if j = 1 ∨ j = 2 then 1 else 0) else (if j = 0 ∨ j = 3 then 1 else 0)

private lemma eq_causalProjection_of_isPosDiagLowerTriangular
    {S : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ} (hS : S.IsPosDiagLowerTriangular)
    (horth : ∀ i k : Fin (2 * 2), k ≤ i →
      weightedRowInner w2D (explicitPlasmaSnap i - (S * explicitBgSnap) i)
        (explicitBgSnap k) = 0) :
    causalProjection w2D_pos explicitBgSnap explicitPlasmaSnap = S * explicitBgSnap ∧
      IsAdmissible explicitBgSnap (causalProjection w2D_pos explicitBgSnap explicitPlasmaSnap) := by
  let U_hat := causalProjection w2D_pos explicitBgSnap explicitPlasmaSnap
  have heq : U_hat = S * explicitBgSnap := by
    ext i p
    let d := U_hat i - (S * explicitBgSnap) i
    have hd_mem : d ∈ causalSubspace explicitBgSnap i := Submodule.sub_mem _
      (causalProjection_row_mem_causalSubspace w2D_pos explicitBgSnap explicitPlasmaSnap i)
      (mul_row_mem_causalSubspace_of_isLowerTriangular hS.isLowerTriangular explicitBgSnap i)
    have hS_orth : ∀ z ∈ causalSubspace explicitBgSnap i,
        weightedRowInner w2D (explicitPlasmaSnap i - (S * explicitBgSnap) i) z = 0 := by
      rw [causalSubspace_def]
      exact fun z hz ↦ Submodule.span_induction
        (fun _ ⟨k, hk, hkg⟩ ↦ hkg ▸ horth i k hk) (by simp)
        (fun _ _ _ _ hx hy ↦ by rw [weightedRowInner_add_right, hx, hy, add_zero])
        (fun _ _ _ hx ↦ by rw [weightedRowInner_smul_right, hx, mul_zero]) hz
    have hd_zero : weightedRowInner w2D d d = 0 := by
      have h1 := weightedRowInner_sub_causalProjection_eq_zero w2D_pos
        explicitBgSnap explicitPlasmaSnap i hd_mem
      have hdiff : d = (explicitPlasmaSnap i - (S * explicitBgSnap) i) -
          (explicitPlasmaSnap i - U_hat i) := (sub_sub_sub_cancel_left _ _ _).symm
      nth_rw 1 [hdiff]; rw [weightedRowInner_sub_left, hS_orth d hd_mem, h1, sub_zero]
    exact congr_fun (sub_eq_zero.mp ((weightedRowInner_self_eq_zero_iff w2D_pos d).mp hd_zero)) p
  exact ⟨heq, isAdmissible_iff.mpr ⟨S, hS, heq⟩⟩

private lemma explicitPlasmaSnap_witness_props :
    ∃ (hU : LinearIndependent ℝ (fun i ↦ explicitPlasmaSnap i))
      (hU₀ : LinearIndependent ℝ (fun i ↦ explicitBgSnap i)),
      explicitPlasmaSnap ≠ explicitBgSnap ∧
      0 < scatteredToPivotRatio w2D_pos hU₀ explicitPlasmaSnap ∧
      scatteredToPivotRatio w2D_pos hU₀ explicitPlasmaSnap < 1 ∧
      IsAdmissible explicitBgSnap (causalProjection w2D_pos explicitBgSnap explicitPlasmaSnap) ∧
      causalProjection w2D_pos explicitBgSnap explicitPlasmaSnap ≠ explicitPlasmaSnap ∧
      0 < massMismatchRatio (massMatrix w2D explicitPlasmaSnap)
        (massMatrix w2D (causalProjection w2D_pos explicitBgSnap explicitPlasmaSnap)) ∧
      massMismatchRatio (massMatrix w2D explicitPlasmaSnap)
        (massMatrix w2D (causalProjection w2D_pos explicitBgSnap explicitPlasmaSnap)) ≤ 1 / 5 ∧
      dgBgRatio w2D explicitPlasmaSnap
        (dataGeneratedSolutions explicitBgSnap
          ((posDef_massMatrix_iff w2D_pos explicitPlasmaSnap).mpr hU)
          ((posDef_massMatrix_iff w2D_pos explicitBgSnap).mpr hU₀)) explicitBgSnap < 1 := by
  have hL₀_pos : explicitBgCholesky.IsPosDiagLowerTriangular :=
    ⟨fun i j hij ↦ by have hij' : i < j := hij; fin_cases i <;> fin_cases j <;>
        simp_all [explicitBgCholesky],
      fun i ↦ by fin_cases i <;> norm_num [explicitBgCholesky]⟩
  have hL₀_gram : explicitBgCholesky * explicitBgCholeskyᵀ = massMatrix w2D explicitBgSnap := by
    ext i j; rw [Matrix.mul_apply, sum_fin22, massMatrix_apply, weightedRowInner_def, sum_grid2D]
    fin_cases i <;> fin_cases j <;>
      norm_num [explicitBgCholesky, explicitBgSnap, explicitSnap, w2D, Matrix.transpose_apply]
  have hM₀_pd : (massMatrix w2D explicitBgSnap).PosDef := by
    rw [← hL₀_gram]; exact Matrix.posDef_mul_transpose_self_of_isUnit hL₀_pos.isUnit
  have hU₀_li : LinearIndependent ℝ (fun i ↦ explicitBgSnap i) :=
    (posDef_massMatrix_iff w2D_pos explicitBgSnap).mp hM₀_pd
  have hchol₀ : choleskyFactor ((posDef_massMatrix_iff w2D_pos explicitBgSnap).mpr hU₀_li) =
      explicitBgCholesky :=
    (eq_choleskyFactor_of_isPosDiagLowerTriangular _ hL₀_pos hL₀_gram).symm
  have hpiv₀ : minBackgroundPivot ((posDef_massMatrix_iff w2D_pos explicitBgSnap).mpr hU₀_li) =
      1 := by
    rw [minBackgroundPivot_def, hchol₀]
    refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_)
    · exact (Finset.inf'_le (fun j ↦ explicitBgCholesky j j)
        (Finset.mem_univ (2 : Fin (2 * 2)))).trans_eq (by norm_num [explicitBgCholesky])
    · fin_cases i <;> norm_num [explicitBgCholesky]
  have hM_rayleigh : (massMatrix w2D explicitPlasmaSnap).PosDef ∧
      ‖Matrix.toEuclideanCLM (n := Fin (2 * 2)) (𝕜 := ℝ)
        (massMatrix w2D explicitPlasmaSnap)⁻¹‖ ≤ (2 / 5 : ℝ)⁻¹ := by
    refine posDef_and_norm_inv_le_of_rayleigh (isSymm_massMatrix w2D explicitPlasmaSnap)
      (by norm_num) fun x ↦ ?_
    simp only [dotProduct, Matrix.mulVec, sum_fin22, massMatrix_apply, weightedRowInner_def,
      sum_grid2D]
    norm_num [w2D, explicitPlasmaSnap, explicitSnap]
    nlinarith [sq_nonneg ((3 / 2 : ℝ) * x 0 + (2 / 3 : ℝ) * x 3),
      sq_nonneg ((3 / 2 : ℝ) * x 1 + (2 / 3 : ℝ) * x 2),
      sq_nonneg (x 0 - x 2), sq_nonneg (x 1 - x 3), sq_nonneg (x 2 + x 3)]
  have hU_li : LinearIndependent ℝ (fun i ↦ explicitPlasmaSnap i) :=
    (posDef_massMatrix_iff w2D_pos explicitPlasmaSnap).mp hM_rayleigh.1
  have hUU₀_ne : explicitPlasmaSnap ≠ explicitBgSnap := fun h_eq ↦ by
    have hval := congr_fun (congr_fun h_eq 2) (1, 1)
    norm_num [explicitPlasmaSnap, explicitBgSnap, explicitSnap] at hval
  refine ⟨hU_li, hU₀_li, hUU₀_ne, ?_, ?_, ?_⟩
  · rw [scatteredToPivotRatio_def, hpiv₀, div_one, maxScatteredRowNorm_def]
    have h2_pos : 0 < weightedRowNorm w2D (explicitPlasmaSnap 2 - explicitBgSnap 2) := by
      rw [weightedRowNorm_def]; apply Real.sqrt_pos.mpr
      rw [weightedRowInner_def, sum_grid2D]
      norm_num [w2D, explicitPlasmaSnap, explicitBgSnap, explicitSnap]
    exact h2_pos.trans_le (Finset.le_sup'
      (fun j ↦ weightedRowNorm w2D (explicitPlasmaSnap j - explicitBgSnap j))
      (Finset.mem_univ (2 : Fin (2 * 2))))
  · rw [scatteredToPivotRatio_def, hpiv₀, div_one, maxScatteredRowNorm_def]
    refine (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ ?_
    rw [weightedRowNorm_def]; refine (Real.sqrt_lt' zero_lt_one).mpr ?_
    rw [weightedRowInner_def, sum_grid2D]
    fin_cases i <;> norm_num [w2D, explicitPlasmaSnap, explicitBgSnap, explicitSnap]
  · have hS_pos : explicitCausalCoeff.IsPosDiagLowerTriangular :=
      ⟨fun i j hij ↦ by have hij' : i < j := hij; fin_cases i <;> fin_cases j <;>
          first | exact absurd hij' (by decide) | norm_num [explicitCausalCoeff],
        fun i ↦ by fin_cases i <;> norm_num [explicitCausalCoeff]⟩
    have horth : ∀ i k : Fin (2 * 2), k ≤ i →
        weightedRowInner w2D (explicitPlasmaSnap i - (explicitCausalCoeff * explicitBgSnap) i)
          (explicitBgSnap k) = 0 := fun i k hki ↦ by
      fin_cases i <;> fin_cases k <;> first
        | exact absurd hki (by decide)
        | (rw [weightedRowInner_def, sum_grid2D];
            simp only [Pi.sub_apply, Matrix.mul_apply, sum_fin22];
            norm_num [w2D, explicitPlasmaSnap, explicitCausalCoeff, explicitBgSnap, explicitSnap])
    obtain ⟨hproj_eq, h_adm⟩ := eq_causalProjection_of_isPosDiagLowerTriangular hS_pos horth
    have hproj_val : explicitCausalCoeff * explicitBgSnap =
        Matrix.of fun i p ↦ if i = 2 ∧ p = (1, 1) then 0 else explicitPlasmaSnap i p := by
      ext i ⟨p₁, p₂⟩; rw [Matrix.mul_apply, sum_fin22]
      fin_cases i <;> fin_cases p₁ <;> fin_cases p₂ <;>
        norm_num [explicitCausalCoeff, explicitBgSnap, explicitPlasmaSnap, explicitSnap]
    have hproj_ne :
        causalProjection w2D_pos explicitBgSnap explicitPlasmaSnap ≠ explicitPlasmaSnap :=
      fun h_eq ↦ by
        have hval := congr_fun (congr_fun (hproj_eq.symm.trans h_eq) 2) (1, 1)
        rw [hproj_val] at hval; norm_num [explicitPlasmaSnap, explicitSnap] at hval
    let M := massMatrix w2D explicitPlasmaSnap
    let U_hat := causalProjection w2D_pos explicitBgSnap explicitPlasmaSnap
    let M_hat := massMatrix w2D U_hat
    have hfrob_sq : ‖M - M_hat‖ ^ 2 = 2403 / 2097152 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      simp only [sum_fin22, Matrix.sub_apply, M, M_hat, U_hat, hproj_eq, hproj_val,
        massMatrix_apply, weightedRowInner_def, sum_grid2D]
      norm_num [w2D, explicitPlasmaSnap, explicitSnap]
    have hfrob_pos : 0 < ‖M - M_hat‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm fun h0 ↦ by
      rw [h0] at hfrob_sq; norm_num at hfrob_sq)
    have hfrob_le : ‖M - M_hat‖ ≤ 1 / 25 :=
      (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (by rw [hfrob_sq]; norm_num)
    have hinv_pos : 0 < ‖Matrix.toEuclideanCLM (n := Fin (2 * 2)) (𝕜 := ℝ) M⁻¹‖ := by
      have hdet : IsUnit M.det := isUnit_iff_ne_zero.mpr hM_rayleigh.1.det_pos.ne'
      have h1 : (1 : ℝ) ≤ ‖Matrix.toEuclideanCLM (n := Fin (2 * 2)) (𝕜 := ℝ) M‖ *
          ‖Matrix.toEuclideanCLM (n := Fin (2 * 2)) (𝕜 := ℝ) M⁻¹‖ := by
        rw [← Matrix.l2CondNumber_eq_norm_toEuclideanCLM_mul]
        exact Matrix.one_le_l2CondNumber ((M.isUnit_iff_isUnit_det).mpr hdet)
      exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm fun h0 ↦ by
        rw [h0, mul_zero] at h1; norm_num at h1)
    have hε_pos : 0 < massMismatchRatio M M_hat := by
      rw [massMismatchRatio_eq_norm_inv_mul hM_rayleigh.1]; exact mul_pos hinv_pos hfrob_pos
    have hε_tenth : massMismatchRatio M M_hat ≤ 1 / 10 := by
      rw [massMismatchRatio_eq_norm_inv_mul hM_rayleigh.1]
      exact (mul_le_mul hM_rayleigh.2 hfrob_le (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
    have hε_fifth : massMismatchRatio M M_hat ≤ 1 / 5 := hε_tenth.trans (by norm_num)
    refine ⟨h_adm, hproj_ne, hε_pos, hε_fifth, ?_⟩
    rw [dgBgRatio_lt_one_iff w2D_pos hUU₀_ne]
    let hM := (posDef_massMatrix_iff w2D_pos explicitPlasmaSnap).mpr hU_li
    let hM₀ := (posDef_massMatrix_iff w2D_pos explicitBgSnap).mpr hU₀_li
    have hnorm_U_hat : stackedNorm w2D (explicitPlasmaSnap - U_hat) ≤ 1 / 32 := by
      refine (sq_le_sq₀ (stackedNorm_nonneg _ _) (by norm_num)).mp ?_
      rw [stackedNorm_sq_eq_trace (fun p ↦ (w2D_pos p).le),
        trace_massMatrix_eq_sum_weightedRowInner, sum_fin22]
      simp only [U_hat, hproj_eq, hproj_val, Matrix.sub_apply, weightedRowInner_def, sum_grid2D]
      norm_num [w2D, explicitPlasmaSnap, explicitSnap]
    have hnorm_U : stackedNorm w2D explicitPlasmaSnap ≤ 7 / 2 := by
      refine (sq_le_sq₀ (stackedNorm_nonneg _ _) (by norm_num)).mp ?_
      rw [stackedNorm_sq_eq_trace (fun p ↦ (w2D_pos p).le),
        trace_massMatrix_eq_sum_weightedRowInner, sum_fin22]
      simp only [weightedRowInner_def, sum_grid2D]; norm_num [w2D, explicitPlasmaSnap, explicitSnap]
    have hnorm_UU₀ : 1 / 2 < stackedNorm w2D (explicitPlasmaSnap - explicitBgSnap) := by
      refine (sq_lt_sq₀ (by norm_num) (stackedNorm_nonneg _ _)).mp ?_
      rw [stackedNorm_sq_eq_trace (fun p ↦ (w2D_pos p).le),
        trace_massMatrix_eq_sum_weightedRowInner, sum_fin22]
      simp only [Matrix.sub_apply, weightedRowInner_def, sum_grid2D]
      norm_num [w2D, explicitPlasmaSnap, explicitBgSnap, explicitSnap]
    have hprop2 := prop_general_bound w2D_pos hM hM₀ h_adm hε_fifth
    have htri := stackedNorm_sub_le_add (fun p ↦ (w2D_pos p).le) explicitPlasmaSnap U_hat
      (dataGeneratedSolutions explicitBgSnap hM hM₀)
    have hsym : stackedNorm w2D (U_hat - dataGeneratedSolutions explicitBgSnap hM hM₀) =
        stackedNorm w2D (dataGeneratedSolutions explicitBgSnap hM hM₀ - U_hat) := by
      rw [← stackedNorm_neg, neg_sub]
    have hprod : massMismatchRatio M M_hat * stackedNorm w2D explicitPlasmaSnap ≤
        (1 / 10 : ℝ) * (7 / 2) :=
      mul_le_mul hε_tenth hnorm_U (stackedNorm_nonneg _ _) (by norm_num)
    linarith

/-- **Intended-domain joint non-vacuity on a two-dimensional multi-source plasma wave system**:
on the two-dimensional spatial grid `Fin 2 × Fin 2` with uniform quadrature weights `W = 1 / 4`,
two boundary-localized unit-`L¹` sources on the `x = 0` boundary (`n_b = 2`), and two time steps
(`n_t = 2`, `N = 4` time-major snapshots) generated by `snapshot` under a strictly positive plasma
potential shift `ev₀ < ev_q` over the two-dimensional discrete Neumann eigenbasis:
1. Both `U` and `U₀` satisfy the exact MIMO block Gramian identity
   `massMatrix W = timeMajorBlockGramian (responseMatrix ...) τ 2`,
2. Both `U` and `U₀` have linearly independent rows (`M.PosDef` and `M₀.PosDef`) with `U ≠ U₀`,
3. `0 < scatteredToPivotRatio hW hU₀ U < 1` and `IsAdmissible U₀ (causalProjection hW U₀ U)`,
4. `causalProjection hW U₀ U ≠ U` and `0 < massMismatchRatio M M_hat ≤ 1 / 5`,
5. The data-generated internal solutions strictly improve over the background wavefield
   (`dgBgRatio W U U_dg U₀ < 1`). -/
theorem exists_twoDim_mimo_plasma_wave_witness :
    ∃ (W : Fin 2 × Fin 2 → ℝ) (hW : ∀ p, 0 < W p)
      (b : HilbertBasis (Fin 2 × Fin 2) ℝ (EuclideanSpace ℝ (Fin 2 × Fin 2)))
      (ev₀ ev_q : Fin 2 × Fin 2 → ℝ)
      (g_grid : Fin 2 → Fin 2 × Fin 2 → ℝ) (τ : ℝ),
      let g : Fin 2 → EuclideanSpace ℝ (Fin 2 × Fin 2) :=
        fun m ↦ weightedEuclideanEquiv hW (g_grid m)
      let U₀ : Matrix (Fin (2 * 2)) (Fin 2 × Fin 2) ℝ :=
        Matrix.of fun a p ↦ (weightedEuclideanEquiv hW).symm
          (snapshot b ev₀ g τ ((timeMajorEquiv 2 2).symm a).1
            ((timeMajorEquiv 2 2).symm a).2) p
      let U : Matrix (Fin (2 * 2)) (Fin 2 × Fin 2) ℝ :=
        Matrix.of fun a p ↦ (weightedEuclideanEquiv hW).symm
          (snapshot b ev_q g τ ((timeMajorEquiv 2 2).symm a).1
            ((timeMajorEquiv 2 2).symm a).2) p
      (∑ p, W p = 1) ∧
      (∀ k, 0 ≤ ev₀ k ∧ ev₀ k < ev_q k) ∧
      (∀ m, (∀ p, 0 ≤ g_grid m p) ∧ (∀ p, p.1 ≠ 0 → g_grid m p = 0) ∧
        ∑ p, W p * g_grid m p = 1) ∧
      0 < τ ∧
      massMatrix W U = timeMajorBlockGramian (responseMatrix b ev_q g g) τ 2 ∧
      massMatrix W U₀ = timeMajorBlockGramian (responseMatrix b ev₀ g g) τ 2 ∧
      ∃ (hU : LinearIndependent ℝ (fun i ↦ U i)) (hU₀ : LinearIndependent ℝ (fun i ↦ U₀ i)),
        U ≠ U₀ ∧
        0 < scatteredToPivotRatio hW hU₀ U ∧ scatteredToPivotRatio hW hU₀ U < 1 ∧
        IsAdmissible U₀ (causalProjection hW U₀ U) ∧
        causalProjection hW U₀ U ≠ U ∧
        0 < massMismatchRatio (massMatrix W U) (massMatrix W (causalProjection hW U₀ U)) ∧
        massMismatchRatio (massMatrix W U) (massMatrix W (causalProjection hW U₀ U)) ≤ 1 / 5 ∧
        dgBgRatio W U
          (dataGeneratedSolutions U₀ ((posDef_massMatrix_iff hW U).mpr hU)
            ((posDef_massMatrix_iff hW U₀).mpr hU₀)) U₀ < 1 := by
  refine ⟨w2D, w2D_pos, basis2D, evBg2D, evPlasma2D, boundarySource2D, 1, ?_⟩
  intro g U₀ U
  have hw_sum : ∑ p, w2D p = 1 := by rw [sum_grid2D]; norm_num [w2D]
  have hg_props : ∀ m : Fin 2, (∀ p, 0 ≤ boundarySource2D m p) ∧
      (∀ p : Fin 2 × Fin 2, p.1 ≠ 0 → boundarySource2D m p = 0) ∧
      ∑ p, w2D p * boundarySource2D m p = 1 := fun m ↦
    ⟨fun p ↦ by simp only [boundarySource2D]; split_ifs <;> norm_num,
      fun p hp ↦ ite_eq_right_iff.mpr fun h ↦ absurd (congr_arg Prod.fst h) hp,
      by rw [sum_grid2D]; fin_cases m <;> norm_num [w2D, boundarySource2D]⟩
  have hgram : ∀ ev : Fin 2 × Fin 2 → ℝ,
      massMatrix w2D
        (Matrix.of fun a p ↦ (weightedEuclideanEquiv w2D_pos).symm
          (snapshot basis2D ev g 1 ((timeMajorEquiv 2 2).symm a).1
            ((timeMajorEquiv 2 2).symm a).2) p) =
      timeMajorBlockGramian (responseMatrix basis2D ev g g) 1 2 := fun ev ↦ by
    ext a c; rw [massMatrix_apply, ← inner_weightedEuclideanEquiv w2D_pos]
    change ⟪weightedEuclideanEquiv w2D_pos ((weightedEuclideanEquiv w2D_pos).symm _),
        weightedEuclideanEquiv w2D_pos ((weightedEuclideanEquiv w2D_pos).symm _)⟫_ℝ = _
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      inner_snapshot_eq_timeMajorBlockGramian]
  refine ⟨hw_sum, evBg2D_lt_evPlasma2D, hg_props, zero_lt_one, hgram evPlasma2D, hgram evBg2D, ?_⟩
  have hU_eq : U = explicitPlasmaSnap := snap_eq_explicitSnap evPlasma2D cos_sqrt_evPlasma2D
  have hU₀_eq : U₀ = explicitBgSnap := snap_eq_explicitSnap evBg2D cos_sqrt_evBg2D
  exact hU_eq.symm ▸ hU₀_eq.symm ▸ explicitPlasmaSnap_witness_props

end
end TwoDimPlasmaWaveWitness
end Papers.arxiv_2608_04989
