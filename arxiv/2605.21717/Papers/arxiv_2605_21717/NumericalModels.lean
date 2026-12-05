module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arne Bouillon, Oliver R. A. Dunbar,
   "Likelihood-informed dimension reduction across tempered Bayesian posteriors",
   arXiv:2605.21717 (v1), https://arxiv.org/abs/2605.21717. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Papers.arxiv_2605_21717.Defs
public import Papers.arxiv_2605_21717.InformationBounds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Numerical Test Models, Darcy Flow, Lorenz '96, and Empirical Standard Deviation

Formalizes the Section 3.1 test models and Section 4.1 Lorenz '96 system of Arne Bouillon and
Oliver R. A. Dunbar, *Likelihood-informed dimension reduction across tempered Bayesian posteriors*
(`arXiv:2605.21717v1`), under standard Lean axioms:

1. **Linear & linear-exponential test models (`sec:results`)**: `linearTestPriorCov`,
   `linearTestSingularMatrix`, `linearTestForwardMatrix`, `linearTestOODInput`,
   `posDef_linearTestPriorCov`, `linExpForwardMap`, `hasFDerivAt_linExpForwardMap`, and
   `jacobianMatrix_linExpForwardMap`.
2. **Hellinger discrepancy and SNIS identity (`sec:results`)**: `paperHellingerSq`,
   `paperHellingerSq_eq_half_hellingerSq`, `paperHellingerSq_nonneg`, `paperHellingerSq_le_one`,
   `paperHellingerSq_eq_zero_iff`, `snis_hellingerAffinity_eq`, and
   `hellingerAffinity_withDensity_eq_snis`.
3. **Darcy flow PDE & Karhunen–Loève expansion (`sec:results`, `eq:res:darcy:pde`,
   `eq:res:darcy:a`)**: `darcyKLEigenval`, `pos_darcyKLEigenval`, `darcyKLNormCoeff`,
   `darcyKLBasis`, `integral_cos_pi_mul_cos_pi`, `darcyKLBasis_orthonormal`,
   `darcyPermeability`, `darcyFDOperator`, `darcyFDOperator_mulVec`,
   `darcyFDOperator_energy_eq`, `isHermitian_darcyFDOperator`, `posDef_darcyFDOperator`,
   `darcyFD_unique_solution`, and `darcyFD_unique_solution_of_klPermeability`.
4. **Lorenz '96 with spatially-dependent forcing & `std` erratum (`sec:ces:lorenz`)**:
   `lorenz96SpatialVec`, `hasDerivAt_lorenz96SpatialEnergy`, `lorenz96SpatialEnergyRate_le`,
   `lorenz96TrueForcing`, `lorenz96InformativeCov`, `posDef_exp_abs_sub`,
   `posDef_lorenz96InformativeCov`, `lorenz96EmpiricalMean`, `lorenz96EmpiricalStdLiteral`,
   `lorenz96EmpiricalStd`, `lorenz96EmpiricalVar_eq_sub_sq`, `lorenz96EmpiricalStdLiteral_eq_zero`,
   and `lorenz96EmpiricalStd_erratum_witness`.

## Source correspondence

- Linear & linear-exponential test models: `sec:results` (`main.tex:392-458, 596`).
- Darcy flow PDE & Karhunen–Loève expansion: `eq:res:darcy:pde`, `eq:res:darcy:a`
  (`main.tex:460-476`).
- Lorenz '96 with spatially-dependent forcing & Toeplitz prior: `sec:ces:lorenz`, `eq:res:lorenz`
  (`main.tex:985-1036`).

## Formalization notes

- In `sec:ces:lorenz` (`main.tex:1003`, `arXiv:2605.21717v1`), `std(u; F, u^{(0)}, T)` writes
  `(mean(u)^2 - T⁻¹ ∫₀ᵀ u(t)^2 dt)^{1/2}`, reversing the subtraction order. Its real radicand
  is nonpositive for every integrable trajectory (`lorenz96EmpiricalStdLiteral_eq_zero`), whereas
  the repaired variance yields `0 < std` on non-constant trajectories
  (`lorenz96EmpiricalStd_erratum_witness`).
-/

public section

noncomputable section

open InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2605_21717

/-! ### 1. Linear and linear-exponential test models (`sec:results`) -/

section LinearAndLinExpModels

/-- Power-law prior covariance $\Gamma_0 = \gamma_0 \cdot \mathrm{diag}(1^{-2}, \dots, d^{-2})$
(`sec:results`, `main.tex:397`). -/
def linearTestPriorCov {d : ℕ} (γ₀ : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun i : Fin d ↦ γ₀ * (((i : ℕ) : ℝ) + 1) ^ (-2 : ℝ)

theorem linearTestPriorCov_def {d : ℕ} (γ₀ : ℝ) : linearTestPriorCov (d := d) γ₀ =
    Matrix.diagonal fun i : Fin d ↦ γ₀ * (((i : ℕ) : ℝ) + 1) ^ (-2 : ℝ) := by rfl

@[simp]
theorem linearTestPriorCov_apply {d : ℕ} (γ₀ : ℝ) (i j : Fin d) :
    linearTestPriorCov (d := d) γ₀ i j =
      if i = j then γ₀ * (((i : ℕ) : ℝ) + 1) ^ (-2 : ℝ) else 0 := by
  rw [linearTestPriorCov_def, Matrix.diagonal_apply]

theorem isSymm_linearTestPriorCov {d : ℕ} (γ₀ : ℝ) : (linearTestPriorCov (d := d) γ₀).IsSymm := by
  rw [linearTestPriorCov_def, Matrix.IsSymm, Matrix.diagonal_transpose]

/-- For every $\gamma_0 > 0$, `linearTestPriorCov γ₀` is symmetric positive definite. -/
theorem posDef_linearTestPriorCov {d : ℕ} {γ₀ : ℝ} (hγ₀ : 0 < γ₀) :
    (linearTestPriorCov (d := d) γ₀).PosDef := by
  rw [linearTestPriorCov_def]
  exact Matrix.PosDef.diagonal fun i ↦ mul_pos hγ₀ (Real.rpow_pos_of_pos (by positivity) _)

/-- Singular-value diagonal $\Lambda = 100 \cdot \mathrm{diag}(1^{-1}, \dots, d_y^{-1})$
(`sec:results`, `main.tex:397`). -/
def linearTestSingularMatrix (dy : ℕ) : Matrix (Fin dy) (Fin dy) ℝ :=
  Matrix.diagonal fun i : Fin dy ↦ 100 * (((i : ℕ) : ℝ) + 1)⁻¹

theorem linearTestSingularMatrix_def (dy : ℕ) : linearTestSingularMatrix dy =
    Matrix.diagonal fun i : Fin dy ↦ 100 * (((i : ℕ) : ℝ) + 1)⁻¹ := by rfl

@[simp]
theorem linearTestSingularMatrix_apply (dy : ℕ) (i j : Fin dy) :
    linearTestSingularMatrix dy i j = if i = j then 100 * (((i : ℕ) : ℝ) + 1)⁻¹ else 0 := by
  rw [linearTestSingularMatrix_def, Matrix.diagonal_apply]

/-- Positive definiteness of `linearTestSingularMatrix dy`. -/
theorem posDef_linearTestSingularMatrix (dy : ℕ) : (linearTestSingularMatrix dy).PosDef := by
  rw [linearTestSingularMatrix_def]; exact Matrix.PosDef.diagonal fun i ↦ by positivity

/-- Forward operator $A = U \Lambda V^\top \in \mathbb{R}^{d_y \times d_x}$ (`main.tex:395-397`).
-/
def linearTestForwardMatrix {dx dy : ℕ} (U : Matrix (Fin dy) (Fin dy) ℝ)
    (V : Matrix (Fin dx) (Fin dy) ℝ) : Matrix (Fin dy) (Fin dx) ℝ :=
  U * linearTestSingularMatrix dy * Vᵀ

theorem linearTestForwardMatrix_def {dx dy : ℕ} (U : Matrix (Fin dy) (Fin dy) ℝ)
    (V : Matrix (Fin dx) (Fin dy) ℝ) :
    linearTestForwardMatrix U V = U * linearTestSingularMatrix dy * Vᵀ := by rfl

/-- When $V^\top V = I$, $A A^\top = U \Lambda^2 U^\top$. -/
theorem linearTestForwardMatrix_mul_transpose {dx dy : ℕ} (U : Matrix (Fin dy) (Fin dy) ℝ)
    {V : Matrix (Fin dx) (Fin dy) ℝ} (hV : IsHalfOrthogonal V) :
    linearTestForwardMatrix U V * (linearTestForwardMatrix U V)ᵀ =
      U * (linearTestSingularMatrix dy) ^ 2 * Uᵀ := by
  have hLsymm : (linearTestSingularMatrix dy)ᵀ = linearTestSingularMatrix dy := by
    rw [linearTestSingularMatrix_def, Matrix.diagonal_transpose]
  rw [linearTestForwardMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hLsymm,
    show U * linearTestSingularMatrix dy * Vᵀ * (V * (linearTestSingularMatrix dy * Uᵀ)) =
      U * linearTestSingularMatrix dy * (Vᵀ * V) * linearTestSingularMatrix dy * Uᵀ by
      simp only [Matrix.mul_assoc], (isHalfOrthogonal_iff V).mp hV, Matrix.mul_one, sq]
  simp only [Matrix.mul_assoc]

/-- Out-of-distribution input vector $(10, \dots, 10)^\top$ (`main.tex:596-600`). -/
def linearTestOODInput {d : ℕ} : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ ↦ (10 : ℝ)

theorem linearTestOODInput_def {d : ℕ} :
    linearTestOODInput (d := d) = WithLp.toLp 2 fun _ ↦ (10 : ℝ) := by rfl

@[simp]
theorem linearTestOODInput_apply {d : ℕ} (i : Fin d) : linearTestOODInput (d := d) i = 10 := by rfl

/-- Squared Euclidean norm of `linearTestOODInput`. -/
theorem norm_sq_linearTestOODInput (d : ℕ) : ‖linearTestOODInput (d := d)‖ ^ 2 = 100 * (d : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [linearTestOODInput_apply, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 10),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Linear-exponential forward map $G(x) = A \exp(x)$ (`sec:results`, `main.tex:444`). -/
def linExpForwardMap {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ κ :=
  A.toEuclideanLin (WithLp.toLp 2 fun i ↦ Real.exp (x i))

theorem linExpForwardMap_def {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix κ ι ℝ) :
    linExpForwardMap A =
      fun x ↦ A.toEuclideanLin (WithLp.toLp 2 fun i ↦ Real.exp (x i)) := by rfl

@[simp]
theorem linExpForwardMap_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) (k : κ) :
    linExpForwardMap A x k = ∑ i : ι, A k i * Real.exp (x i) := by
  rw [linExpForwardMap_def]
  change (A *ᵥ fun i ↦ Real.exp (x i)) k = ∑ i : ι, A k i * Real.exp (x i)
  simp [Matrix.mulVec, dotProduct]

/-- Continuity of `linExpForwardMap A`. -/
theorem continuous_linExpForwardMap {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Finite κ]
    (A : Matrix κ ι ℝ) : Continuous (linExpForwardMap A) := by
  have : Fintype κ := Fintype.ofFinite κ
  let e : EuclideanSpace ℝ ι ≃L[ℝ] (ι → ℝ) := EuclideanSpace.equiv ι ℝ
  have hcomp : linExpForwardMap A = fun x ↦
      A.toEuclideanLin (e.symm (fun i ↦ Real.exp ((e x) i))) := by rfl
  rw [hcomp]
  exact A.toEuclideanLin.toContinuousLinearMap.continuous.comp
    (e.symm.continuous.comp (continuous_pi fun i ↦ Real.continuous_exp.comp
      ((continuous_apply i).comp e.continuous)))

/-- Measurability of `linExpForwardMap A`. -/
theorem measurable_linExpForwardMap {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Finite κ]
    (A : Matrix κ ι ℝ) : Measurable (linExpForwardMap A) :=
  (continuous_linExpForwardMap A).measurable

/-- Exact Fréchet derivative of `linExpForwardMap A` at `x`: $D G(x) = A\,\mathrm{diag}(\exp x)$.
-/
theorem hasFDerivAt_linExpForwardMap {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Finite κ]
    (A : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) :
    let _ : Fintype κ := Fintype.ofFinite κ
    HasFDerivAt (linExpForwardMap A)
      (A * Matrix.diagonal fun i ↦ Real.exp (x i)).toEuclideanLin.toContinuousLinearMap x := by
  intro _
  let e : EuclideanSpace ℝ ι ≃L[ℝ] (ι → ℝ) := EuclideanSpace.equiv ι ℝ
  let expPi : EuclideanSpace ℝ ι → (ι → ℝ) := fun z i ↦ Real.exp (z i)
  let expLin : EuclideanSpace ℝ ι →L[ℝ] (ι → ℝ) := ContinuousLinearMap.pi fun i ↦
    Real.exp (x i) • (ContinuousLinearMap.proj i ∘L e.toContinuousLinearMap)
  have hexpPi : HasFDerivAt expPi expLin x := by
    rw [hasFDerivAt_pi']; intro i
    have hcoord : HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ z i)
        (ContinuousLinearMap.proj i ∘L e.toContinuousLinearMap) x :=
      (ContinuousLinearMap.proj i ∘L e.toContinuousLinearMap).hasFDerivAt
    refine ((Real.hasDerivAt_exp (x i)).hasFDerivAt.comp x hcoord).congr_fderiv ?_
    ext v; simp [expLin, smul_eq_mul, mul_comm]
  have hcomp : linExpForwardMap A = fun z ↦
      (A.toEuclideanLin.toContinuousLinearMap ∘L e.symm.toContinuousLinearMap) (expPi z) := by
    ext z k; rfl
  rw [hcomp]
  refine ((A.toEuclideanLin.toContinuousLinearMap ∘L
      e.symm.toContinuousLinearMap).hasFDerivAt.comp x hexpPi).congr_fderiv ?_
  ext v k
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearMap.coe_toContinuousLinearMap']
  change (A *ᵥ fun i ↦ Real.exp (x i) * v i) k =
    ((A * Matrix.diagonal fun i ↦ Real.exp (x i)) *ᵥ v.ofLp) k
  simp [Matrix.mulVec, dotProduct, Matrix.mul_diagonal, mul_assoc]

/-- Exact Fréchet Jacobian $\nabla G(x) = A\,\mathrm{diag}(\exp x)$ (`main.tex:444`). -/
theorem jacobianMatrix_linExpForwardMap {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Finite κ]
    (A : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) :
    jacobianMatrix (linExpForwardMap A) x = A * Matrix.diagonal fun i ↦ Real.exp (x i) := by
  have : Fintype κ := Fintype.ofFinite κ
  exact jacobianMatrix_eq_of_hasFDerivAt (hasFDerivAt_linExpForwardMap A x) rfl

end LinearAndLinExpModels

/-! ### 2. Squared Hellinger discrepancy and SNIS identity (`sec:results`) -/

section HellingerAndSNIS

/-- Paper squared Hellinger discrepancy $\mathrm{hell}^2(\mu, \nu) = 1 - \int\sqrt{d\mu\,d\nu}$
(`main.tex:450`). -/
def paperHellingerSq {α : Type*} [MeasurableSpace α] (μ ν : Measure α) : ℝ :=
  1 - InformationTheory.hellingerAffinity μ ν

theorem paperHellingerSq_def {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    paperHellingerSq μ ν = 1 - InformationTheory.hellingerAffinity μ ν := by rfl

/-- Symmetry of `paperHellingerSq`. -/
theorem paperHellingerSq_comm {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    paperHellingerSq μ ν = paperHellingerSq ν μ := by
  rw [paperHellingerSq_def, paperHellingerSq_def, hellingerAffinity_comm]

/-- For any probability measure `μ`, `paperHellingerSq μ μ = 0`. -/
@[simp]
theorem paperHellingerSq_self {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] : paperHellingerSq μ μ = 0 := by
  rw [paperHellingerSq_def, hellingerAffinity_self, probReal_univ, sub_self]

/-- Scaling relation `paperHellingerSq μ ν = 2⁻¹ * hellingerSq μ ν` for probability measures. -/
theorem paperHellingerSq_eq_half_hellingerSq {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    paperHellingerSq μ ν = 2⁻¹ * InformationTheory.hellingerSq μ ν := by
  rw [paperHellingerSq_def, hellingerSq_eq_two_mul_one_sub_hellingerAffinity]; ring

/-- Nonnegativity of `paperHellingerSq` for probability measures. -/
theorem paperHellingerSq_nonneg {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    0 ≤ paperHellingerSq μ ν := by
  rw [paperHellingerSq_def]; linarith [hellingerAffinity_le_one μ ν]

/-- Upper bound `paperHellingerSq μ ν ≤ 1` for arbitrary measures. -/
theorem paperHellingerSq_le_one {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    paperHellingerSq μ ν ≤ 1 := by
  rw [paperHellingerSq_def]; linarith [hellingerAffinity_nonneg μ ν]

/-- Definiteness `paperHellingerSq μ ν = 0 ↔ μ = ν` for probability measures. -/
theorem paperHellingerSq_eq_zero_iff {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    paperHellingerSq μ ν = 0 ↔ μ = ν := by
  rw [paperHellingerSq_eq_half_hellingerSq, mul_eq_zero,
    or_iff_right (by norm_num : (2⁻¹ : ℝ) ≠ 0), hellingerSq_eq_zero_iff]

/-- Exact self-normalized importance sampling (`SNIS`) identity (`main.tex:455-456`). -/
theorem snis_hellingerAffinity_eq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {w wStar : α → ℝ} (hw_nn : ∀ x, 0 ≤ w x) (hwStar_pos : ∀ x, 0 < wStar x)
    (hwStar_meas : Measurable wStar) (hZ : 0 < ∫ x, w x ∂μ) (hZStar : 0 < ∫ x, wStar x ∂μ) :
    let Z := ∫ x, w x ∂μ
    let ZStar := ∫ x, wStar x ∂μ
    let πStar := μ.withDensity (fun x ↦ ENNReal.ofReal (wStar x / ZStar))
    ∫ x, √((w x / Z) * (wStar x / ZStar)) ∂μ =
      (∫ x, √(w x / wStar x) ∂πStar) / √(∫ x, (w x / wStar x) ∂πStar) := by
  intro Z ZStar πStar
  have hZ0 : Z ≠ 0 := hZ.ne'
  have hZS0 : ZStar ≠ 0 := hZStar.ne'
  have hd_meas : Measurable (fun x ↦ ENNReal.ofReal (wStar x / ZStar)) :=
    (hwStar_meas.div_const ZStar).ennreal_ofReal
  have hd_lt_top : ∀ᵐ x ∂μ, ENNReal.ofReal (wStar x / ZStar) < ⊤ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hden : ∫ x, (w x / wStar x) ∂πStar = Z / ZStar := by
    rw [integral_withDensity_eq_integral_toReal_smul hd_meas hd_lt_top]
    have hpt : (fun x ↦ (ENNReal.ofReal (wStar x / ZStar)).toReal • (w x / wStar x)) =
        fun x ↦ ZStar⁻¹ * w x := funext fun x ↦ by
      rw [smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg (hwStar_pos x).le hZStar.le),
        div_mul_div_comm, mul_comm ZStar (wStar x),
        mul_div_mul_left _ _ (hwStar_pos x).ne', div_eq_inv_mul, mul_comm]
    rw [hpt, integral_const_mul]; ring
  have hnum : ∫ x, √(w x / wStar x) ∂πStar =
      √(Z / ZStar) * ∫ x, √((w x / Z) * (wStar x / ZStar)) ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul hd_meas hd_lt_top]
    have hpt : (fun x ↦ (ENNReal.ofReal (wStar x / ZStar)).toReal • √(w x / wStar x)) =
        fun x ↦ √(Z / ZStar) * √((w x / Z) * (wStar x / ZStar)) := funext fun x ↦ by
      have hnn : 0 ≤ wStar x / ZStar := div_nonneg (hwStar_pos x).le hZStar.le
      have hw0 : wStar x ≠ 0 := (hwStar_pos x).ne'
      have hprod_nn : 0 ≤ (w x / Z) * (wStar x / ZStar) :=
        mul_nonneg (div_nonneg (hw_nn x) hZ.le) hnn
      rw [smul_eq_mul, ENNReal.toReal_ofReal hnn]
      calc (wStar x / ZStar) * √(w x / wStar x)
          = √((wStar x / ZStar) ^ 2) * √(w x / wStar x) := by rw [Real.sqrt_sq hnn]
        _ = √((wStar x / ZStar) ^ 2 * (w x / wStar x)) := (Real.sqrt_mul (sq_nonneg _) _).symm
        _ = √(((w x / Z) * (wStar x / ZStar)) * (Z / ZStar)) := by
              congr 1; field_simp [hw0, hZ0, hZS0]
        _ = √((w x / Z) * (wStar x / ZStar)) * √(Z / ZStar) := Real.sqrt_mul hprod_nn _
        _ = √(Z / ZStar) * √((w x / Z) * (wStar x / ZStar)) := mul_comm _ _
    rw [hpt, integral_const_mul]
  have hratio_pos : 0 < √(Z / ZStar) := Real.sqrt_pos.mpr (div_pos hZ hZStar)
  rw [hnum, hden]; field_simp [hratio_pos.ne']

/-- Measure-theoretic bridge identifying `InformationTheory.hellingerAffinity` of normalized
`withDensity` probability measures with the SNIS estimator of `snis_hellingerAffinity_eq`. -/
theorem hellingerAffinity_withDensity_eq_snis {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] {w wStar : α → ℝ}
    (hw_nn : ∀ x, 0 ≤ w x) (hwStar_pos : ∀ x, 0 < wStar x)
    (hw_meas : Measurable w) (hwStar_meas : Measurable wStar)
    (hw_int : Integrable w μ) (hwStar_int : Integrable wStar μ)
    (hZ : 0 < ∫ x, w x ∂μ) (hZStar : 0 < ∫ x, wStar x ∂μ) :
    let Z := ∫ x, w x ∂μ
    let ZStar := ∫ x, wStar x ∂μ
    let p1 := μ.withDensity (fun x ↦ ENNReal.ofReal (w x / Z))
    let pStar := μ.withDensity (fun x ↦ ENNReal.ofReal (wStar x / ZStar))
    InformationTheory.hellingerAffinity p1 pStar =
      (∫ x, √(w x / wStar x) ∂pStar) / √(∫ x, (w x / wStar x) ∂pStar) := by
  intro Z ZStar p1 pStar
  let _ : IsProbabilityMeasure p1 := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hw_int.div_const Z)
        (ae_of_all _ fun x ↦ div_nonneg (hw_nn x) hZ.le),
      integral_div, div_self hZ.ne', ENNReal.ofReal_one]⟩
  let _ : IsProbabilityMeasure pStar := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hwStar_int.div_const ZStar)
        (ae_of_all _ fun x ↦ div_nonneg (hwStar_pos x).le hZStar.le),
      integral_div, div_self hZStar.ne', ENNReal.ofReal_one]⟩
  have h1_meas : Measurable (fun x ↦ ENNReal.ofReal (w x / Z)) :=
    (hw_meas.div_const Z).ennreal_ofReal
  have h2_meas : Measurable (fun x ↦ ENNReal.ofReal (wStar x / ZStar)) :=
    (hwStar_meas.div_const ZStar).ennreal_ofReal
  rw [hellingerAffinity_eq_integral_of_ac (withDensity_absolutelyContinuous μ _)
    (withDensity_absolutelyContinuous μ _)]
  have hcongr : (fun x ↦ √((p1.rnDeriv μ x).toReal * (pStar.rnDeriv μ x).toReal)) =ᵐ[μ]
      fun x ↦ √((w x / Z) * (wStar x / ZStar)) := by
    filter_upwards [Measure.rnDeriv_withDensity μ h1_meas,
      Measure.rnDeriv_withDensity μ h2_meas] with x hx1 hx2
    rw [hx1, hx2, ENNReal.toReal_ofReal (div_nonneg (hw_nn x) hZ.le),
      ENNReal.toReal_ofReal (div_nonneg (hwStar_pos x).le hZStar.le)]
  rw [integral_congr_ae hcongr]
  exact snis_hellingerAffinity_eq μ hw_nn hwStar_pos hwStar_meas hZ hZStar

end HellingerAndSNIS

/-! ### 3. Darcy flow PDE & Karhunen–Loève expansion (`sec:results`, `eq:res:darcy:pde`,
`eq:res:darcy:a`) -/

section DarcyFlow

/-- Karhunen–Loève eigenvalue $\lambda_k = (\pi^2 (k_1^2 + k_2^2) + \tau^2)^{-s}$
(`eq:res:darcy:a`, `main.tex:474`). -/
def darcyKLEigenval (τ s : ℝ) (k : ℕ × ℕ) : ℝ :=
  (Real.pi ^ 2 * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) + τ ^ 2) ^ (-s)

theorem darcyKLEigenval_def (τ s : ℝ) (k : ℕ × ℕ) : darcyKLEigenval τ s k =
    (Real.pi ^ 2 * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) + τ ^ 2) ^ (-s) := by rfl

/-- Positivity of `darcyKLEigenval` whenever $k \ne (0, 0)$ or $\tau \ne 0$. -/
theorem pos_darcyKLEigenval {τ s : ℝ} {k : ℕ × ℕ} (hk : k ≠ (0, 0) ∨ τ ≠ 0) :
    0 < darcyKLEigenval τ s k := by
  rw [darcyKLEigenval_def]
  refine Real.rpow_pos_of_pos ?_ (-s)
  rcases hk with hkne | hτ
  · have h12 : k.1 ≠ 0 ∨ k.2 ≠ 0 := by
      by_contra h; push Not at h; exact hkne (Prod.ext h.1 h.2)
    have hpos : (0 : ℝ) < (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 := by
      rcases h12 with h1 | h2
      · have : (0 : ℝ) < k.1 := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h1); positivity
      · have : (0 : ℝ) < k.2 := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h2); positivity
    have hpi : 0 < Real.pi := Real.pi_pos; positivity
  · have : 0 < τ ^ 2 := sq_pos_of_ne_zero hτ; positivity

/-- Normalization coefficient $c_k = \sqrt{2}$ if $k_1 = 0 \lor k_2 = 0$, else $2$
(`main.tex:474`). -/
def darcyKLNormCoeff (k : ℕ × ℕ) : ℝ := if k.1 = 0 ∨ k.2 = 0 then √2 else 2

theorem darcyKLNormCoeff_def (k : ℕ × ℕ) :
    darcyKLNormCoeff k = if k.1 = 0 ∨ k.2 = 0 then √2 else 2 := by rfl

theorem darcyKLNormCoeff_pos (k : ℕ × ℕ) : 0 < darcyKLNormCoeff k := by
  rw [darcyKLNormCoeff_def]; split_ifs <;> positivity

/-- 2D Neumann cosine Karhunen–Loève basis function
$\phi_k(\xi) = c_k \cos(\pi k_1 \xi_1) \cos(\pi k_2 \xi_2)$ on $[0, 1]^2$ (`main.tex:474`). -/
def darcyKLBasis (k : ℕ × ℕ) (ξ : ℝ × ℝ) : ℝ :=
  darcyKLNormCoeff k * Real.cos (Real.pi * (k.1 : ℝ) * ξ.1) *
    Real.cos (Real.pi * (k.2 : ℝ) * ξ.2)

theorem darcyKLBasis_def (k : ℕ × ℕ) (ξ : ℝ × ℝ) : darcyKLBasis k ξ =
    darcyKLNormCoeff k * Real.cos (Real.pi * (k.1 : ℝ) * ξ.1) *
      Real.cos (Real.pi * (k.2 : ℝ) * ξ.2) := by rfl

@[simp]
theorem darcyKLBasis_apply (k : ℕ × ℕ) (ξ : ℝ × ℝ) : darcyKLBasis k ξ =
    darcyKLNormCoeff k * Real.cos (Real.pi * (k.1 : ℝ) * ξ.1) *
      Real.cos (Real.pi * (k.2 : ℝ) * ξ.2) := by rfl

private lemma integral_cos_pi_int_mul (n : ℤ) :
    ∫ x in (0 : ℝ)..1, Real.cos (Real.pi * (n : ℝ) * x) = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn]
    have hc : Real.pi * (n : ℝ) ≠ 0 := mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.mpr hn)
    let F : ℝ → ℝ := fun x ↦ Real.sin (Real.pi * (n : ℝ) * x) / (Real.pi * (n : ℝ))
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
        HasDerivAt F (Real.cos (Real.pi * (n : ℝ) * x)) x := fun x _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ Real.pi * (n : ℝ) * t) (Real.pi * (n : ℝ)) x := by
        simpa using (hasDerivAt_id x).const_mul (Real.pi * (n : ℝ))
      refine (((Real.hasDerivAt_sin _).comp x hlin).div_const (Real.pi * (n : ℝ))).congr_deriv ?_
      field_simp [hc]
    have hint : IntervalIntegrable (fun x ↦ Real.cos (Real.pi * (n : ℝ) * x)) volume 0 1 :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp [F, mul_one, mul_comm Real.pi (n : ℝ), Real.sin_int_mul_pi]

/-- 1D $L^2([0, 1])$ cosine orthogonality identity. -/
theorem integral_cos_pi_mul_cos_pi (p q : ℕ) :
    ∫ x in (0 : ℝ)..1, Real.cos (Real.pi * (p : ℝ) * x) * Real.cos (Real.pi * (q : ℝ) * x) =
      if p = q then (if p = 0 then 1 else 2⁻¹) else 0 := by
  have hprod : (fun x : ℝ ↦ Real.cos (Real.pi * (p : ℝ) * x) *
      Real.cos (Real.pi * (q : ℝ) * x)) = fun x ↦
      2⁻¹ * (Real.cos (Real.pi * ((p + q : ℤ) : ℝ) * x) +
        Real.cos (Real.pi * ((p - q : ℤ) : ℝ) * x)) := funext fun x ↦ by
    have h1 : Real.pi * ((p + q : ℤ) : ℝ) * x =
        Real.pi * (p : ℝ) * x + Real.pi * (q : ℝ) * x := by push_cast; ring
    have h2 : Real.pi * ((p - q : ℤ) : ℝ) * x =
        Real.pi * (p : ℝ) * x - Real.pi * (q : ℝ) * x := by push_cast; ring
    rw [h1, h2, Real.cos_add, Real.cos_sub]; ring
  have hint1 : IntervalIntegrable (fun x ↦ Real.cos (Real.pi * ((p + q : ℤ) : ℝ) * x))
      volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun x ↦ Real.cos (Real.pi * ((p - q : ℤ) : ℝ) * x))
      volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  rw [hprod, intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint1 hint2,
    integral_cos_pi_int_mul (p + q : ℤ), integral_cos_pi_int_mul (p - q : ℤ)]
  by_cases hpq : p = q
  · subst hpq
    by_cases hp0 : p = 0
    · subst hp0; simp; norm_num
    · have hpq0 : ((p : ℤ) + (p : ℤ)) ≠ 0 := by omega
      simp [hp0, hpq0]
  · have hadd0 : ((p : ℤ) + (q : ℤ)) ≠ 0 := by omega
    have hsub0 : ((p : ℤ) - (q : ℤ)) ≠ 0 := by omega
    simp [hpq, hadd0, hsub0]

/-- $L^2([0, 1]^2)$ orthonormality of `darcyKLBasis` whenever $k \ne (0, 0)$ (in particular
for all $k, m \in \mathbb{N}^2 \setminus \{(0, 0)\}$). -/
theorem darcyKLBasis_orthonormal {k m : ℕ × ℕ} (hk : k ≠ (0, 0)) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        darcyKLBasis k (x, y) * darcyKLBasis m (x, y) =
      if k = m then 1 else 0 := by
  have hinner : ∀ x : ℝ, (∫ y in (0 : ℝ)..1, darcyKLBasis k (x, y) * darcyKLBasis m (x, y)) =
      (darcyKLNormCoeff k * darcyKLNormCoeff m *
        (Real.cos (Real.pi * (k.1 : ℝ) * x) * Real.cos (Real.pi * (m.1 : ℝ) * x))) *
        (∫ y in (0 : ℝ)..1, Real.cos (Real.pi * (k.2 : ℝ) * y) *
          Real.cos (Real.pi * (m.2 : ℝ) * y)) := fun x ↦ by
    have heq : (fun y ↦ darcyKLBasis k (x, y) * darcyKLBasis m (x, y)) = fun y ↦
        (darcyKLNormCoeff k * darcyKLNormCoeff m *
          (Real.cos (Real.pi * (k.1 : ℝ) * x) * Real.cos (Real.pi * (m.1 : ℝ) * x))) *
          (Real.cos (Real.pi * (k.2 : ℝ) * y) * Real.cos (Real.pi * (m.2 : ℝ) * y)) :=
      funext fun y ↦ by simp only [darcyKLBasis_apply]; ring
    rw [heq, intervalIntegral.integral_const_mul]
  simp_rw [hinner, intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
    integral_cos_pi_mul_cos_pi]
  by_cases hkm : k = m
  · subst hkm
    have h12 : k.1 ≠ 0 ∨ k.2 ≠ 0 := by
      by_contra h; push Not at h; exact hk (Prod.ext h.1 h.2)
    rcases h12 with hk1 | hk2
    · by_cases hk2' : k.2 = 0 <;> simp [darcyKLNormCoeff_def, hk1, hk2']
    · by_cases hk1' : k.1 = 0 <;> simp [darcyKLNormCoeff_def, hk1', hk2]
  · have hneq : k.1 ≠ m.1 ∨ k.2 ≠ m.2 := by
      by_contra h; push Not at h; exact hkm (Prod.ext h.1 h.2)
    rcases hneq with h1 | h2
    · simp [hkm, h1]
    · simp [hkm, h2]

/-- Truncated Karhunen–Loève log-normal Darcy permeability field (`eq:res:darcy:a`,
`main.tex:472`). -/
def darcyPermeability (K : Finset (ℕ × ℕ)) (τ s : ℝ) (u : ℕ × ℕ → ℝ) (ξ : ℝ × ℝ) : ℝ :=
  Real.exp (∑ k ∈ K, u k * √(darcyKLEigenval τ s k) * darcyKLBasis k ξ)

theorem darcyPermeability_def (K : Finset (ℕ × ℕ)) (τ s : ℝ) (u : ℕ × ℕ → ℝ) (ξ : ℝ × ℝ) :
    darcyPermeability K τ s u ξ =
      Real.exp (∑ k ∈ K, u k * √(darcyKLEigenval τ s k) * darcyKLBasis k ξ) := by rfl

theorem darcyPermeability_pos (K : Finset (ℕ × ℕ)) (τ s : ℝ) (u : ℕ × ℕ → ℝ) (ξ : ℝ × ℝ) :
    0 < darcyPermeability K τ s u ξ := Real.exp_pos _

/-- Discrete x-face forward-difference matrix $D_x$ with homogeneous Dirichlet boundary
conditions. -/
def darcyGradX (M : ℕ) : Matrix (Fin (M + 1) × Fin M) (Fin M × Fin M) ℝ :=
  Matrix.of fun ⟨e, j⟩ ⟨i, j'⟩ ↦
    if j = j' then (if (e : ℕ) = (i : ℕ) then 1 else if (e : ℕ) = (i : ℕ) + 1 then -1 else 0)
    else 0

theorem darcyGradX_def (M : ℕ) : darcyGradX M = Matrix.of fun ⟨e, j⟩ ⟨i, j'⟩ ↦
    if j = j' then (if (e : ℕ) = (i : ℕ) then 1 else if (e : ℕ) = (i : ℕ) + 1 then -1 else 0)
    else 0 := by rfl

/-- Discrete y-face forward-difference matrix $D_y$ with homogeneous Dirichlet boundary
conditions. -/
def darcyGradY (M : ℕ) : Matrix (Fin M × Fin (M + 1)) (Fin M × Fin M) ℝ :=
  Matrix.of fun ⟨i, e⟩ ⟨i', j⟩ ↦
    if i = i' then (if (e : ℕ) = (j : ℕ) then 1 else if (e : ℕ) = (j : ℕ) + 1 then -1 else 0)
    else 0

theorem darcyGradY_def (M : ℕ) : darcyGradY M = Matrix.of fun ⟨i, e⟩ ⟨i', j⟩ ↦
    if i = i' then (if (e : ℕ) = (j : ℕ) then 1 else if (e : ℕ) = (j : ℕ) + 1 then -1 else 0)
    else 0 := by rfl

/-- Discrete x-face pressure jump $\Delta_x p$ with Dirichlet zero boundary extension. -/
def darcyDiffX {M : ℕ} (p : Fin M × Fin M → ℝ) (f : Fin (M + 1) × Fin M) : ℝ :=
  (if h1 : (f.1 : ℕ) < M then p (⟨f.1, h1⟩, f.2) else 0) -
    (if h0 : 0 < (f.1 : ℕ) then p (⟨(f.1 : ℕ) - 1, by omega⟩, f.2) else 0)

theorem darcyDiffX_def {M : ℕ} (p : Fin M × Fin M → ℝ) (f : Fin (M + 1) × Fin M) :
    darcyDiffX p f = (if h1 : (f.1 : ℕ) < M then p (⟨f.1, h1⟩, f.2) else 0) -
      (if h0 : 0 < (f.1 : ℕ) then p (⟨(f.1 : ℕ) - 1, by omega⟩, f.2) else 0) := by rfl

/-- Discrete y-face pressure jump $\Delta_y p$ with Dirichlet zero boundary extension. -/
def darcyDiffY {M : ℕ} (p : Fin M × Fin M → ℝ) (f : Fin M × Fin (M + 1)) : ℝ :=
  (if h1 : (f.2 : ℕ) < M then p (f.1, ⟨f.2, h1⟩) else 0) -
    (if h0 : 0 < (f.2 : ℕ) then p (f.1, ⟨(f.2 : ℕ) - 1, by omega⟩) else 0)

theorem darcyDiffY_def {M : ℕ} (p : Fin M × Fin M → ℝ) (f : Fin M × Fin (M + 1)) :
    darcyDiffY p f = (if h1 : (f.2 : ℕ) < M then p (f.1, ⟨f.2, h1⟩) else 0) -
      (if h0 : 0 < (f.2 : ℕ) then p (f.1, ⟨(f.2 : ℕ) - 1, by omega⟩) else 0) := by rfl

private lemma stencil_1d_diff_sum {M : ℕ} (e : Fin (M + 1)) (g : Fin M → ℝ) :
    (∑ i : Fin M,
        (if (e : ℕ) = (i : ℕ) then 1 else if (e : ℕ) = (i : ℕ) + 1 then -1 else 0) * g i) =
      (if h1 : (e : ℕ) < M then g ⟨e.1, h1⟩ else 0) -
        (if h0 : 0 < (e : ℕ) then g ⟨e.1 - 1, by omega⟩ else 0) := by
  have hpt : ∀ i : Fin M,
      (if (e : ℕ) = (i : ℕ) then 1 else if (e : ℕ) = (i : ℕ) + 1 then -1 else 0) * g i =
        (if (e : ℕ) = (i : ℕ) then g i else 0) -
          (if (e : ℕ) = (i : ℕ) + 1 then g i else 0) := fun i ↦ by
    by_cases h1 : (e : ℕ) = (i : ℕ)
    · simp [h1]
    · by_cases h2 : (e : ℕ) = (i : ℕ) + 1 <;> simp [h1, h2]
  simp_rw [hpt, Finset.sum_sub_distrib]
  congr 1
  · by_cases h1 : (e : ℕ) < M
    · have heq : ∀ i : Fin M, ((e : ℕ) = (i : ℕ)) ↔ i = ⟨e.1, h1⟩ := fun i ↦ by
        simp [Fin.ext_iff, eq_comm]
      simp [heq, h1]
    · have hne : ∀ i : Fin M, (e : ℕ) ≠ (i : ℕ) := fun i h ↦ h1 (h ▸ i.isLt)
      simp [h1, hne]
  · by_cases h0 : 0 < (e : ℕ)
    · have heq : ∀ i : Fin M, ((e : ℕ) = (i : ℕ) + 1) ↔ i = ⟨e.1 - 1, by omega⟩ := fun i ↦ by
        rw [Fin.ext_iff]; dsimp; omega
      simp [heq, h0]
    · have hne : ∀ i : Fin M, (e : ℕ) ≠ (i : ℕ) + 1 := fun i _ ↦ by omega
      simp [h0, hne]

theorem darcyGradX_mulVec {M : ℕ} (p : Fin M × Fin M → ℝ) :
    darcyGradX M *ᵥ p = darcyDiffX p := by
  ext ⟨e, j⟩; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hj : ∀ i : Fin M, ∑ j' : Fin M, darcyGradX M (e, j) (i, j') * p (i, j') =
      (if (e : ℕ) = (i : ℕ) then 1 else if (e : ℕ) = (i : ℕ) + 1 then -1 else 0) * p (i, j) :=
    fun i ↦ by simp [darcyGradX_def]
  simp_rw [hj]; exact stencil_1d_diff_sum e (fun i ↦ p (i, j))

theorem darcyGradY_mulVec {M : ℕ} (p : Fin M × Fin M → ℝ) :
    darcyGradY M *ᵥ p = darcyDiffY p := by
  ext ⟨i, e⟩; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
  have hi : ∀ j : Fin M, ∑ i' : Fin M, darcyGradY M (i, e) (i', j) * p (i', j) =
      (if (e : ℕ) = (j : ℕ) then 1 else if (e : ℕ) = (j : ℕ) + 1 then -1 else 0) * p (i, j) :=
    fun j ↦ by simp [darcyGradY_def]
  simp_rw [hi]; exact stencil_1d_diff_sum e (fun j ↦ p (i, j))

/-- Central 5-point finite-difference Darcy operator $-\nabla_h \cdot (a \nabla_h p)$ on an
interior $M \times M$ grid with step $h > 0$ and Dirichlet zero boundary conditions
(`eq:res:darcy:pde`, `main.tex:464-474`). -/
def darcyFDOperator {M : ℕ} (aX : Fin (M + 1) × Fin M → ℝ) (aY : Fin M × Fin (M + 1) → ℝ)
    (h : ℝ) : Matrix (Fin M × Fin M) (Fin M × Fin M) ℝ :=
  (h ^ 2)⁻¹ • ((darcyGradX M)ᵀ * Matrix.diagonal aX * darcyGradX M +
    (darcyGradY M)ᵀ * Matrix.diagonal aY * darcyGradY M)

theorem darcyFDOperator_def {M : ℕ} (aX : Fin (M + 1) × Fin M → ℝ)
    (aY : Fin M × Fin (M + 1) → ℝ) (h : ℝ) :
    darcyFDOperator aX aY h = (h ^ 2)⁻¹ •
      ((darcyGradX M)ᵀ * Matrix.diagonal aX * darcyGradX M +
        (darcyGradY M)ᵀ * Matrix.diagonal aY * darcyGradY M) := by rfl

private lemma stencil_transpose_sum {M : ℕ} (i : Fin M) (q : Fin (M + 1) → ℝ) :
    (∑ e : Fin (M + 1),
        (if (e : ℕ) = (i : ℕ) then 1 else if (e : ℕ) = (i : ℕ) + 1 then -1 else 0) * q e) =
      q i.castSucc - q i.succ := by
  have hpt : ∀ e : Fin (M + 1),
      (if (e : ℕ) = (i : ℕ) then 1 else if (e : ℕ) = (i : ℕ) + 1 then -1 else 0) * q e =
        (if e = i.castSucc then q e else 0) - (if e = i.succ then q e else 0) := fun e ↦ by
    by_cases h1 : e = i.castSucc
    · subst h1; simp [Fin.ext_iff]
    · by_cases h2 : e = i.succ
      · subst h2; simp [Fin.ext_iff]
      · have hn1 : (e : ℕ) ≠ (i : ℕ) := fun h ↦ h1 (Fin.ext h)
        have hn2 : (e : ℕ) ≠ (i : ℕ) + 1 := fun h ↦ h2 (Fin.ext h)
        simp [h1, h2, hn1, hn2]
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Explicit 5-point stencil action of `darcyFDOperator` on a discrete pressure field `p`. -/
theorem darcyFDOperator_mulVec {M : ℕ} (aX : Fin (M + 1) × Fin M → ℝ)
    (aY : Fin M × Fin (M + 1) → ℝ) (h : ℝ) (p : Fin M × Fin M → ℝ) (i j : Fin M) :
    (darcyFDOperator aX aY h *ᵥ p) (i, j) = (h ^ 2)⁻¹ *
      (aX (i.succ, j) * (p (i, j) - if hi : i.1 + 1 < M then p (⟨i.1 + 1, hi⟩, j) else 0) +
        aX (i.castSucc, j) * (p (i, j) - if hi : 0 < i.1 then p (⟨i.1 - 1, by omega⟩, j) else 0) +
        aY (i, j.succ) * (p (i, j) - if hj : j.1 + 1 < M then p (i, ⟨j.1 + 1, hj⟩) else 0) +
        aY (i, j.castSucc) *
          (p (i, j) - if hj : 0 < j.1 then p (i, ⟨j.1 - 1, by omega⟩) else 0)) := by
  have hx : (((darcyGradX M)ᵀ * Matrix.diagonal aX * darcyGradX M) *ᵥ p) (i, j) =
      aX (i.succ, j) * (p (i, j) - if hi : i.1 + 1 < M then p (⟨i.1 + 1, hi⟩, j) else 0) +
        aX (i.castSucc, j) *
          (p (i, j) - if hi : 0 < i.1 then p (⟨i.1 - 1, by omega⟩, j) else 0) := by
    have hd : Matrix.diagonal aX *ᵥ darcyDiffX p = fun f ↦ aX f * darcyDiffX p f :=
      funext fun f ↦ Matrix.mulVec_diagonal aX (darcyDiffX p) f
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, darcyGradX_mulVec, hd,
      Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    have hj : ∀ e : Fin (M + 1),
        ∑ j' : Fin M, (darcyGradX M)ᵀ (i, j) (e, j') * (aX (e, j') * darcyDiffX p (e, j')) =
          (if (e : ℕ) = (i : ℕ) then 1 else if (e : ℕ) = (i : ℕ) + 1 then -1 else 0) *
            (aX (e, j) * darcyDiffX p (e, j)) := fun e ↦ by
      simp only [Matrix.transpose_apply, darcyGradX_def, Matrix.of_apply]
      rw [Finset.sum_eq_single j (fun j' _ hj' ↦ by simp [hj']) (by simp)]; simp
    simp_rw [hj]; rw [stencil_transpose_sum i (fun e ↦ aX (e, j) * darcyDiffX p (e, j))]
    rw [show darcyDiffX p (i.castSucc, j) =
          p (i, j) - if hi : 0 < i.1 then p (⟨i.1 - 1, by omega⟩, j) else 0 by
        simp [darcyDiffX_def, Fin.val_castSucc, i.isLt],
      show darcyDiffX p (i.succ, j) =
          (if hi : i.1 + 1 < M then p (⟨i.1 + 1, hi⟩, j) else 0) - p (i, j) by
        simp [darcyDiffX_def]]
    ring
  have hy : (((darcyGradY M)ᵀ * Matrix.diagonal aY * darcyGradY M) *ᵥ p) (i, j) =
      aY (i, j.succ) * (p (i, j) - if hj : j.1 + 1 < M then p (i, ⟨j.1 + 1, hj⟩) else 0) +
        aY (i, j.castSucc) *
          (p (i, j) - if hj : 0 < j.1 then p (i, ⟨j.1 - 1, by omega⟩) else 0) := by
    have hd : Matrix.diagonal aY *ᵥ darcyDiffY p = fun f ↦ aY f * darcyDiffY p f :=
      funext fun f ↦ Matrix.mulVec_diagonal aY (darcyDiffY p) f
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, darcyGradY_mulVec, hd,
      Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
    have hi : ∀ e : Fin (M + 1),
        ∑ i' : Fin M, (darcyGradY M)ᵀ (i, j) (i', e) * (aY (i', e) * darcyDiffY p (i', e)) =
          (if (e : ℕ) = (j : ℕ) then 1 else if (e : ℕ) = (j : ℕ) + 1 then -1 else 0) *
            (aY (i, e) * darcyDiffY p (i, e)) := fun e ↦ by
      simp only [Matrix.transpose_apply, darcyGradY_def, Matrix.of_apply]
      rw [Finset.sum_eq_single i (fun i' _ hi' ↦ by simp [hi']) (by simp)]; simp
    simp_rw [hi]; rw [stencil_transpose_sum j (fun e ↦ aY (i, e) * darcyDiffY p (i, e))]
    rw [show darcyDiffY p (i, j.castSucc) =
          p (i, j) - if hj : 0 < j.1 then p (i, ⟨j.1 - 1, by omega⟩) else 0 by
        simp [darcyDiffY_def, Fin.val_castSucc, j.isLt],
      show darcyDiffY p (i, j.succ) =
          (if hj : j.1 + 1 < M then p (i, ⟨j.1 + 1, hj⟩) else 0) - p (i, j) by
        simp [darcyDiffY_def]]
    ring
  rw [darcyFDOperator_def, Matrix.smul_mulVec, Matrix.add_mulVec, Pi.smul_apply, Pi.add_apply,
    hx, hy, smul_eq_mul]; ring

/-- Discrete integration-by-parts energy identity for `darcyFDOperator`. -/
theorem darcyFDOperator_energy_eq {M : ℕ} (aX : Fin (M + 1) × Fin M → ℝ)
    (aY : Fin M × Fin (M + 1) → ℝ) (h : ℝ) (p : Fin M × Fin M → ℝ) :
    star p ⬝ᵥ (darcyFDOperator aX aY h *ᵥ p) = (h ^ 2)⁻¹ *
      (∑ f : Fin (M + 1) × Fin M, aX f * (darcyDiffX p f) ^ 2 +
        ∑ f : Fin M × Fin (M + 1), aY f * (darcyDiffY p f) ^ 2) := by
  have hx : p ⬝ᵥ (((darcyGradX M)ᵀ * Matrix.diagonal aX * darcyGradX M) *ᵥ p) =
      ∑ f : Fin (M + 1) × Fin M, aX f * (darcyDiffX p f) ^ 2 := by
    have hd : Matrix.diagonal aX *ᵥ darcyDiffX p = fun f ↦ aX f * darcyDiffX p f :=
      funext fun f ↦ Matrix.mulVec_diagonal aX (darcyDiffX p) f
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec, darcyGradX_mulVec, hd, dotProduct]
    exact Finset.sum_congr rfl fun f _ ↦ by ring
  have hy : p ⬝ᵥ (((darcyGradY M)ᵀ * Matrix.diagonal aY * darcyGradY M) *ᵥ p) =
      ∑ f : Fin M × Fin (M + 1), aY f * (darcyDiffY p f) ^ 2 := by
    have hd : Matrix.diagonal aY *ᵥ darcyDiffY p = fun f ↦ aY f * darcyDiffY p f :=
      funext fun f ↦ Matrix.mulVec_diagonal aY (darcyDiffY p) f
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec, darcyGradY_mulVec, hd, dotProduct]
    exact Finset.sum_congr rfl fun f _ ↦ by ring
  rw [star_trivial, darcyFDOperator_def, Matrix.smul_mulVec, Matrix.add_mulVec,
    dotProduct_smul, dotProduct_add, hx, hy, smul_eq_mul]

/-- Symmetry (`IsHermitian`) of `darcyFDOperator`. -/
theorem isHermitian_darcyFDOperator {M : ℕ} (aX : Fin (M + 1) × Fin M → ℝ)
    (aY : Fin M × Fin (M + 1) → ℝ) (h : ℝ) : (darcyFDOperator aX aY h).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, darcyFDOperator_def,
    Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose]
  simp only [Matrix.mul_assoc]

/-- Positive definiteness of `darcyFDOperator` for positive conductivities and step `h > 0`. -/
theorem posDef_darcyFDOperator {M : ℕ} {aX : Fin (M + 1) × Fin M → ℝ}
    {aY : Fin M × Fin (M + 1) → ℝ} {h : ℝ}
    (haX : ∀ f, 0 < aX f) (haY : ∀ f, 0 < aY f) (hh : 0 < h) :
    (darcyFDOperator aX aY h).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_darcyFDOperator aX aY h)
    fun p hp ↦ ?_
  rw [darcyFDOperator_energy_eq]
  have hx_nn : 0 ≤ ∑ f : Fin (M + 1) × Fin M, aX f * (darcyDiffX p f) ^ 2 :=
    Finset.sum_nonneg fun f _ ↦ mul_nonneg (haX f).le (sq_nonneg _)
  have hy_nn : 0 ≤ ∑ f : Fin M × Fin (M + 1), aY f * (darcyDiffY p f) ^ 2 :=
    Finset.sum_nonneg fun f _ ↦ mul_nonneg (haY f).le (sq_nonneg _)
  refine mul_pos (by positivity) (lt_of_le_of_ne (add_nonneg hx_nn hy_nn) fun hsum0 ↦ ?_)
  have hx0 : ∑ f : Fin (M + 1) × Fin M, aX f * (darcyDiffX p f) ^ 2 = 0 :=
    le_antisymm (by linarith) hx_nn
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun f _ ↦ mul_nonneg (haX f).le (sq_nonneg _))] at hx0
  have hdiff0 : ∀ e : Fin (M + 1), ∀ j : Fin M, darcyDiffX p (e, j) = 0 := fun e j ↦ by
    rcases mul_eq_zero.mp (hx0 (e, j) (Finset.mem_univ _)) with ha0 | hsq0
    · exact False.elim ((haX (e, j)).ne' ha0)
    · exact sq_eq_zero_iff.mp hsq0
  have hp0 : ∀ k : ℕ, ∀ hk : k < M, ∀ j : Fin M, p (⟨k, hk⟩, j) = 0 := by
    intro k; induction k with
    | zero => intro hk j; simpa [darcyDiffX_def, hk] using hdiff0 ⟨0, Nat.zero_lt_succ M⟩ j
    | succ k ih =>
      intro hk j
      simpa [darcyDiffX_def, hk, ih (Nat.lt_of_succ_lt hk) j] using
        hdiff0 ⟨k + 1, Nat.lt_succ_of_lt hk⟩ j
  exact hp (funext fun ⟨i, j⟩ ↦ hp0 i.1 i.2 j)

/-- Unique solvability of the discrete 5-point Darcy PDE for any right-hand side `rhs`. -/
theorem darcyFD_unique_solution {M : ℕ} {aX : Fin (M + 1) × Fin M → ℝ}
    {aY : Fin M × Fin (M + 1) → ℝ} {h : ℝ}
    (haX : ∀ f, 0 < aX f) (haY : ∀ f, 0 < aY f) (hh : 0 < h)
    (rhs : Fin M × Fin M → ℝ) :
    ∃! p : Fin M × Fin M → ℝ, darcyFDOperator aX aY h *ᵥ p = rhs := by
  let L := darcyFDOperator aX aY h
  have hunit : IsUnit L.det :=
    isUnit_iff_ne_zero.mpr (posDef_darcyFDOperator haX haY hh).det_pos.ne'
  refine ⟨L⁻¹ *ᵥ rhs, ?_, ?_⟩
  · change L *ᵥ (L⁻¹ *ᵥ rhs) = rhs
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv L hunit, Matrix.one_mulVec]
  · intro p hp; change L *ᵥ p = rhs at hp
    rw [← hp, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul L hunit, Matrix.one_mulVec]

/-- Unique solvability of the discrete Darcy PDE with Karhunen–Loève conductivities. -/
theorem darcyFD_unique_solution_of_klPermeability {M : ℕ} (K : Finset (ℕ × ℕ)) (τ s : ℝ)
    (u : ℕ × ℕ → ℝ) (ξX : Fin (M + 1) × Fin M → ℝ × ℝ)
    (ξY : Fin M × Fin (M + 1) → ℝ × ℝ) {h : ℝ} (hh : 0 < h)
    (rhs : Fin M × Fin M → ℝ) :
    ∃! p : Fin M × Fin M → ℝ,
      darcyFDOperator (fun f ↦ darcyPermeability K τ s u (ξX f))
          (fun f ↦ darcyPermeability K τ s u (ξY f)) h *ᵥ p = rhs :=
  darcyFD_unique_solution (fun f ↦ darcyPermeability_pos K τ s u (ξX f))
    (fun f ↦ darcyPermeability_pos K τ s u (ξY f)) hh rhs

end DarcyFlow

/-! ### 4. Lorenz '96 with spatially-dependent forcing & `std` erratum (`sec:ces:lorenz`) -/

section Lorenz96Spatial

namespace Dynamics

/-- Lorenz '96 quadratic advection term $x_{i-1}(x_{i+1} - x_{i-2})$ on $\mathbb{Z}/N\mathbb{Z}$. -/
def lorenz96Advection {N : ℕ} (x : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  (x (i + 1) - x (i - 2)) * x (i - 1)

theorem lorenz96Advection_def {N : ℕ} (x : ZMod N → ℝ) (i : ZMod N) :
    lorenz96Advection x i = (x (i + 1) - x (i - 2)) * x (i - 1) := by rfl

/-- Standard Lorenz '96 vector field with spatially constant forcing `c`. -/
def lorenz96Vec {N : ℕ} (c : ℝ) (x : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  lorenz96Advection x i - x i + c

@[simp]
theorem lorenz96Vec_apply {N : ℕ} (c : ℝ) (x : ZMod N → ℝ) (i : ZMod N) :
    lorenz96Vec c x i = lorenz96Advection x i - x i + c := by rfl

/-- Lorenz '96 kinetic energy $E(x) = \frac{1}{2}\sum_i x_i^2$. -/
def lorenz96Energy {N : ℕ} [NeZero N] (x : ZMod N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : ZMod N, (x i) ^ 2

theorem lorenz96Energy_def {N : ℕ} [NeZero N] (x : ZMod N → ℝ) :
    lorenz96Energy x = (1 / 2 : ℝ) * ∑ i : ZMod N, (x i) ^ 2 := by rfl

/-- Energy conservation of the Lorenz '96 advection term: $\sum_i x_i \cdot \mathrm{adv}(x)_i =
0$. -/
theorem sum_mul_lorenz96Advection {N : ℕ} [NeZero N] (x : ZMod N → ℝ) :
    ∑ i : ZMod N, x i * lorenz96Advection x i = 0 := by
  have hpt : ∀ i : ZMod N, x i * lorenz96Advection x i =
      x i * x (i + 1) * x (i - 1) - x (i - 2) * x (i - 1) * x i := fun i ↦ by
    rw [lorenz96Advection_def]; ring
  simp_rw [hpt, Finset.sum_sub_distrib]
  have hshift : ∑ i : ZMod N, x (i - 2) * x (i - 1) * x i =
      ∑ i : ZMod N, x i * x (i + 1) * x (i - 1) := by
    refine Fintype.sum_equiv (Equiv.subRight (1 : ZMod N)) _ _ fun i ↦ ?_
    simp only [Equiv.subRight_apply]
    have h1 : i - 1 + 1 = i := sub_add_cancel i 1
    have h2 : i - 1 - 1 = i - 2 := by ring
    rw [h1, h2]; ring
  rw [hshift, sub_self]

end Dynamics

/-- Lorenz '96 vector field with spatially-dependent forcing $F : \mathbb{Z}/N\mathbb{Z} \to
\mathbb{R}$ (`eq:res:lorenz`, `main.tex:993-996`). -/
def lorenz96SpatialVec {N : ℕ} (F x : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  Dynamics.lorenz96Advection x i - x i + F i

theorem lorenz96SpatialVec_def {N : ℕ} (F x : ZMod N → ℝ) :
    lorenz96SpatialVec F x = fun i ↦ Dynamics.lorenz96Advection x i - x i + F i := by rfl

@[simp]
theorem lorenz96SpatialVec_apply {N : ℕ} (F x : ZMod N → ℝ) (i : ZMod N) :
    lorenz96SpatialVec F x i = Dynamics.lorenz96Advection x i - x i + F i := by rfl

/-- Specialization of `lorenz96SpatialVec` to spatially constant forcing `fun _ ↦ c`. -/
theorem lorenz96SpatialVec_const {N : ℕ} (c : ℝ) (x : ZMod N → ℝ) :
    lorenz96SpatialVec (fun _ ↦ c) x = Dynamics.lorenz96Vec c x := by
  ext i; simp [Dynamics.lorenz96Vec_apply]

/-- Instantaneous kinetic-energy rate along `lorenz96SpatialVec F`. -/
def lorenz96SpatialEnergyRate {N : ℕ} [NeZero N] (F x : ZMod N → ℝ) : ℝ :=
  ∑ i : ZMod N, x i * lorenz96SpatialVec F x i

theorem lorenz96SpatialEnergyRate_def {N : ℕ} [NeZero N] (F x : ZMod N → ℝ) :
    lorenz96SpatialEnergyRate F x = ∑ i : ZMod N, x i * lorenz96SpatialVec F x i := by rfl

/-- Exact energy-balance identity for `lorenz96SpatialVec`. -/
theorem sum_mul_lorenz96SpatialVec {N : ℕ} [NeZero N] (F x : ZMod N → ℝ) :
    ∑ i : ZMod N, x i * lorenz96SpatialVec F x i =
      -2 * Dynamics.lorenz96Energy x + ∑ i : ZMod N, F i * x i := by
  have hterm : ∀ i : ZMod N, x i * lorenz96SpatialVec F x i =
      x i * Dynamics.lorenz96Advection x i - (x i) ^ 2 + F i * x i := fun i ↦ by
    rw [lorenz96SpatialVec_apply]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Dynamics.sum_mul_lorenz96Advection, Dynamics.lorenz96Energy_def]; ring

/-- Kinetic-energy time derivative along a differentiable trajectory of `lorenz96SpatialVec F`. -/
theorem hasDerivAt_lorenz96SpatialEnergy {N : ℕ} [NeZero N] {F : ZMod N → ℝ} {t : ℝ}
    {γ : ℝ → ZMod N → ℝ} (hγ : HasDerivAt γ (lorenz96SpatialVec F (γ t)) t) :
    HasDerivAt (fun s ↦ Dynamics.lorenz96Energy (γ s))
      (-2 * Dynamics.lorenz96Energy (γ t) + ∑ i : ZMod N, F i * γ t i) t := by
  have hcoord : ∀ i : ZMod N, HasDerivAt (fun s ↦ (γ s i) ^ 2)
      (lorenz96SpatialVec F (γ t) i * γ t i + γ t i * lorenz96SpatialVec F (γ t) i) t :=
    fun i ↦ by
      have hi : HasDerivAt (fun s ↦ γ s i) (lorenz96SpatialVec F (γ t) i) t :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ZMod N ↦ ℝ) i
          ).hasFDerivAt.comp_hasDerivAt t hγ
      simpa only [sq] using hi.fun_mul hi
  have hE : (fun s ↦ Dynamics.lorenz96Energy (γ s)) =
      fun s ↦ (1 / 2 : ℝ) * ∑ i : ZMod N, (γ s i) ^ 2 := funext fun s ↦
    Dynamics.lorenz96Energy_def (γ s)
  rw [hE]
  refine ((HasDerivAt.fun_sum fun i _ ↦ hcoord i).const_mul (1 / 2 : ℝ)).congr_deriv ?_
  rw [← sum_mul_lorenz96SpatialVec F (γ t), Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Quadratic absorbing-ball upper bound $\dot{E}_F(x) \le -E(x) + \frac{1}{2}\sum_i F_i^2$. -/
theorem lorenz96SpatialEnergyRate_le {N : ℕ} [NeZero N] (F x : ZMod N → ℝ) :
    lorenz96SpatialEnergyRate F x ≤
      -Dynamics.lorenz96Energy x + (2⁻¹ : ℝ) * ∑ i : ZMod N, (F i) ^ 2 := by
  rw [lorenz96SpatialEnergyRate_def, sum_mul_lorenz96SpatialVec, Dynamics.lorenz96Energy_def]
  have hsq : 0 ≤ (2⁻¹ : ℝ) * ∑ i : ZMod N, (x i - F i) ^ 2 := by positivity
  have hpt : ∀ i : ZMod N, (2⁻¹ : ℝ) * (x i - F i) ^ 2 =
      (x i) ^ 2 - F i * x i - (1 / 2 : ℝ) * (x i) ^ 2 + (2⁻¹ : ℝ) * (F i) ^ 2 := fun i ↦ by ring
  have hid : (2⁻¹ : ℝ) * ∑ i : ZMod N, (x i - F i) ^ 2 =
      -(-2 * ((1 / 2 : ℝ) * ∑ i : ZMod N, (x i) ^ 2) + ∑ i : ZMod N, F i * x i) +
        (-(1 / 2 : ℝ) * ∑ i : ZMod N, (x i) ^ 2 + (2⁻¹ : ℝ) * ∑ i : ZMod N, (F i) ^ 2) := by
    simp_rw [Finset.mul_sum, hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  linarith

/-- Spatially-dependent true forcing $F^\dagger_i = 8 + 6 \sin(4\pi i / (N - 1))$
(`sec:ces:lorenz`, `main.tex:1025`). -/
def lorenz96TrueForcing (N : ℕ) (i : ℕ) : ℝ :=
  8 + 6 * Real.sin (4 * Real.pi * (i : ℝ) / ((N : ℝ) - 1))

theorem lorenz96TrueForcing_def (N i : ℕ) : lorenz96TrueForcing N i =
    8 + 6 * Real.sin (4 * Real.pi * (i : ℝ) / ((N : ℝ) - 1)) := by rfl

theorem lorenz96TrueForcing_mem_Icc (N i : ℕ) : lorenz96TrueForcing N i ∈ Set.Icc 2 14 := by
  rw [lorenz96TrueForcing_def, Set.mem_Icc]
  constructor <;> linarith [Real.neg_one_le_sin (4 * Real.pi * (i : ℝ) / ((N : ℝ) - 1)),
    Real.sin_le_one (4 * Real.pi * (i : ℝ) / ((N : ℝ) - 1))]

/-- Informative Toeplitz prior covariance $(\Gamma_0)_{ij} = 25 \exp(-|i - j|)$
(`sec:ces:lorenz`, `main.tex:1028`). -/
def lorenz96InformativeCov (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j : Fin N ↦ 25 * Real.exp (-|((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)|)

theorem lorenz96InformativeCov_def (N : ℕ) : lorenz96InformativeCov N =
    Matrix.of fun i j : Fin N ↦ 25 * Real.exp (-|((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)|) := by rfl

@[simp]
theorem lorenz96InformativeCov_apply (N : ℕ) (i j : Fin N) :
    lorenz96InformativeCov N i j = 25 * Real.exp (-|((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)|) := by rfl

/-- Explicit lower-triangular Cholesky proof that $K_{ij} = r^{|i - j|}$ is positive definite
for all $|r| < 1$ and all dimensions $N$. -/
theorem posDef_exp_abs_sub (N : ℕ) {r : ℝ} (hr : |r| < 1) :
    (Matrix.of fun i j : Fin N ↦ r ^ Int.natAbs ((i : ℤ) - (j : ℤ))).PosDef := by
  have hr2 : 0 < 1 - r ^ 2 := by nlinarith [abs_lt.mp hr]
  let Lnat : ℕ → ℕ → ℝ := fun i k ↦
    if k = 0 then r ^ i else if k ≤ i then √(1 - r ^ 2) * r ^ (i - k) else 0
  let L : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i k ↦ Lnat i.1 k.1
  have hL_entry : ∀ i k : Fin N, L i k = Lnat i.1 k.1 := fun _ _ ↦ rfl
  have hLLt : L * Lᵀ = Matrix.of fun i j : Fin N ↦ r ^ Int.natAbs ((i : ℤ) - (j : ℤ)) := by
    ext i j
    rw [Matrix.mul_apply]; simp_rw [Matrix.transpose_apply]
    suffices hle : ∀ a b : Fin N, (a : ℕ) ≤ (b : ℕ) →
        ∑ k : Fin N, L a k * L b k = r ^ Int.natAbs ((a : ℤ) - (b : ℤ)) by
      rcases le_total (i : ℕ) (j : ℕ) with hij | hji
      · exact hle i j hij
      · have hs : Int.natAbs ((i : ℤ) - (j : ℤ)) = Int.natAbs ((j : ℤ) - (i : ℤ)) := by
          rw [← Int.natAbs_neg, neg_sub]
        simpa only [mul_comm (L i _), Matrix.of_apply, hs] using hle j i hji
    intro a b hab
    have hnat : Int.natAbs ((a : ℤ) - (b : ℤ)) = (b : ℕ) - (a : ℕ) := by omega
    simp_rw [hL_entry]; rw [hnat, Fin.sum_univ_eq_sum_range (fun k ↦ Lnat a.1 k * Lnat b.1 k)]
    have hzero : ∀ k ∈ Finset.range N, k ∉ Finset.range (a.1 + 1) →
        Lnat a.1 k * Lnat b.1 k = 0 := fun k _ hk ↦ by
      rw [Finset.mem_range, not_lt] at hk
      simp [Lnat, show k ≠ 0 by omega, show ¬k ≤ a.1 by omega]
    rw [← Finset.sum_subset (Finset.range_mono a.isLt) hzero, Finset.sum_range_succ']
    have h0 : Lnat a.1 0 * Lnat b.1 0 = r ^ (a.1 + b.1) := by simp [Lnat, pow_add]
    have htail : ∑ m ∈ Finset.range a.1, Lnat a.1 (m + 1) * Lnat b.1 (m + 1) =
        ∑ m ∈ Finset.range a.1,
          (r ^ (a.1 + b.1 - 2 * (m + 1)) - r ^ (a.1 + b.1 - 2 * m)) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hma : m + 1 ≤ a.1 := Finset.mem_range.mp hm
      have hmb : m + 1 ≤ b.1 := le_trans hma hab
      rw [show Lnat a.1 (m + 1) = √(1 - r ^ 2) * r ^ (a.1 - (m + 1)) by simp [Lnat, hma],
        show Lnat b.1 (m + 1) = √(1 - r ^ 2) * r ^ (b.1 - (m + 1)) by simp [Lnat, hmb]]
      have hsq : √(1 - r ^ 2) * √(1 - r ^ 2) = 1 - r ^ 2 := Real.mul_self_sqrt hr2.le
      have he1 : a.1 - (m + 1) + (b.1 - (m + 1)) = a.1 + b.1 - 2 * (m + 1) := by omega
      have he2 : 2 + (a.1 + b.1 - 2 * (m + 1)) = a.1 + b.1 - 2 * m := by omega
      calc √(1 - r ^ 2) * r ^ (a.1 - (m + 1)) * (√(1 - r ^ 2) * r ^ (b.1 - (m + 1)))
          = (√(1 - r ^ 2) * √(1 - r ^ 2)) * (r ^ (a.1 - (m + 1)) * r ^ (b.1 - (m + 1))) := by ring
        _ = (1 - r ^ 2) * r ^ (a.1 + b.1 - 2 * (m + 1)) := by rw [hsq, ← pow_add, he1]
        _ = r ^ (a.1 + b.1 - 2 * (m + 1)) - r ^ (a.1 + b.1 - 2 * m) := by
            rw [sub_mul, one_mul, ← pow_add, he2]
    have ha2 : a.1 + b.1 - 2 * a.1 = b.1 - a.1 := by omega
    have htele : ∑ m ∈ Finset.range a.1,
        (r ^ (a.1 + b.1 - 2 * (m + 1)) - r ^ (a.1 + b.1 - 2 * m)) =
        r ^ (b.1 - a.1) - r ^ (a.1 + b.1) := by
      simpa only [Nat.mul_zero, Nat.sub_zero, ha2] using
        Finset.sum_range_sub (fun m ↦ r ^ (a.1 + b.1 - 2 * m)) a.1
    rw [htail, htele, h0]; ring
  have hinj : Function.Injective L.vecMul := by
    intro x y hxy
    have hz : L.vecMul (x - y) = 0 := by
      ext k; have hlin := congr_fun hxy k
      simp only [Matrix.vecMul, dotProduct, Pi.sub_apply, Pi.zero_apply, sub_mul,
        Finset.sum_sub_distrib] at hlin ⊢
      linarith
    suffices hdown : ∀ d : ℕ, ∀ k : Fin N, N - k.1 ≤ d → (x - y) k = 0 from
      sub_eq_zero.mp (funext fun k ↦ hdown N k (Nat.sub_le N k.1))
    intro d; induction d with
    | zero => intro k hk; omega
    | succ d ih =>
      intro k hk
      have hzk := congr_fun hz k; rw [Matrix.vecMul, dotProduct] at hzk
      have hsum : ∑ i : Fin N, (x - y) i * L i k = (x - y) k * L k k := by
        refine Finset.sum_eq_single k (fun i _ hik ↦ ?_) (by simp)
        rcases lt_or_gt_of_ne hik with hil | hig
        · have hL0 : L i k = 0 := by
            dsimp only [L, Matrix.of_apply, Lnat]
            rw [ite_eq_right_iff.mpr (fun h ↦ by omega),
              ite_eq_right_iff.mpr (fun h ↦ by omega)]
          rw [hL0, mul_zero]
        · have hni : N - i.1 ≤ d := by have : k.1 < i.1 := hig; omega
          simp [ih i hni]
      rw [hsum] at hzk
      have hLkk : L k k ≠ 0 := by
        by_cases hk0 : k.1 = 0
        · have hdiag : L k k = 1 := by rw [hL_entry]; simp [Lnat, hk0]
          rw [hdiag]; exact one_ne_zero
        · have hdiag : L k k = √(1 - r ^ 2) := by rw [hL_entry]; simp [Lnat, hk0]
          rw [hdiag]; exact (Real.sqrt_pos.mpr hr2).ne'
      exact (mul_eq_zero.mp hzk).resolve_right hLkk
  simpa only [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial, hLLt] using
    Matrix.PosDef.one.mul_mul_conjTranspose_same hinj

/-- Positive definiteness of `lorenz96InformativeCov N` for every $N \in \mathbb{N}$
(`sec:ces:lorenz`, `main.tex:1028`). -/
theorem posDef_lorenz96InformativeCov (N : ℕ) : (lorenz96InformativeCov N).PosDef := by
  have hr_abs : |Real.exp (-1)| < 1 := by
    rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_lt_one_iff.mpr (by norm_num)
  have heq : lorenz96InformativeCov N =
      (25 : ℝ) • Matrix.of fun i j : Fin N ↦
        (Real.exp (-1)) ^ Int.natAbs ((i : ℤ) - (j : ℤ)) := by
    ext i j
    simp only [lorenz96InformativeCov_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    congr 1
    have habs : |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| = (Int.natAbs ((i : ℤ) - (j : ℤ)) : ℝ) := by
      have hcast : (((i : ℤ) - (j : ℤ) : ℤ) : ℝ) = ((i : ℕ) : ℝ) - ((j : ℕ) : ℝ) := by
        push_cast; rfl
      rw [← hcast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [habs, neg_eq_neg_one_mul, mul_comm (-1 : ℝ), Real.exp_nat_mul]
  rw [heq]; exact (posDef_exp_abs_sub N hr_abs).smul (by norm_num : (0 : ℝ) < 25)

/-- Positive definiteness of the uninformative prior covariance $25 I_N$ (`main.tex:1029`). -/
theorem posDef_lorenz96UninformativeCov (N : ℕ) :
    ((25 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ)).PosDef :=
  Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 25)

/-- Empirical time-window mean $\mathrm{mean}(u; T) = \frac{1}{T}\int_0^T u(t)\,\mathrm{d}t$
(`main.tex:1002`). -/
def lorenz96EmpiricalMean (u : ℝ → ℝ) (T : ℝ) : ℝ := T⁻¹ * ∫ t in (0 : ℝ)..T, u t

theorem lorenz96EmpiricalMean_def (u : ℝ → ℝ) (T : ℝ) :
    lorenz96EmpiricalMean u T = T⁻¹ * ∫ t in (0 : ℝ)..T, u t := by rfl

/-- Literal empirical standard deviation from `main.tex:1003` with reversed radicand. -/
def lorenz96EmpiricalStdLiteral (u : ℝ → ℝ) (T : ℝ) : ℝ :=
  Real.sqrt (lorenz96EmpiricalMean u T ^ 2 - (T⁻¹ * ∫ t in (0 : ℝ)..T, (u t) ^ 2))

theorem lorenz96EmpiricalStdLiteral_def (u : ℝ → ℝ) (T : ℝ) : lorenz96EmpiricalStdLiteral u T =
    Real.sqrt (lorenz96EmpiricalMean u T ^ 2 - (T⁻¹ * ∫ t in (0 : ℝ)..T, (u t) ^ 2)) := by rfl

/-- Repaired empirical standard deviation
$\mathrm{std}(u; T) = \sqrt{\frac{1}{T}\int_0^T u(t)^2\,\mathrm{d}t - \mathrm{mean}(u; T)^2}$. -/
def lorenz96EmpiricalStd (u : ℝ → ℝ) (T : ℝ) : ℝ :=
  Real.sqrt ((T⁻¹ * ∫ t in (0 : ℝ)..T, (u t) ^ 2) - lorenz96EmpiricalMean u T ^ 2)

theorem lorenz96EmpiricalStd_def (u : ℝ → ℝ) (T : ℝ) : lorenz96EmpiricalStd u T =
    Real.sqrt ((T⁻¹ * ∫ t in (0 : ℝ)..T, (u t) ^ 2) - lorenz96EmpiricalMean u T ^ 2) := by rfl

/-- Exact empirical variance identity on $[0, T]$ ($T > 0$):
$\frac{1}{T}\int_0^T (u(t) - \bar u)^2\,\mathrm{d}t = \frac{1}{T}\int_0^T u(t)^2\,\mathrm{d}t -
\bar u^2 \ge 0$. -/
theorem lorenz96EmpiricalVar_eq_sub_sq {u : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hu : IntervalIntegrable u volume 0 T)
    (hu2 : IntervalIntegrable (fun t ↦ (u t) ^ 2) volume 0 T) :
    T⁻¹ * ∫ t in (0 : ℝ)..T, (u t - lorenz96EmpiricalMean u T) ^ 2 =
        (T⁻¹ * ∫ t in (0 : ℝ)..T, (u t) ^ 2) - lorenz96EmpiricalMean u T ^ 2 ∧
      0 ≤ (T⁻¹ * ∫ t in (0 : ℝ)..T, (u t) ^ 2) - lorenz96EmpiricalMean u T ^ 2 := by
  set m := lorenz96EmpiricalMean u T
  have hexp : (fun t ↦ (u t - m) ^ 2) = fun t ↦ (u t) ^ 2 - 2 * m * u t + m ^ 2 :=
    funext fun t ↦ by ring
  have hm_int : IntervalIntegrable (fun t ↦ 2 * m * u t) volume 0 T := hu.const_mul (2 * m)
  have heq : T⁻¹ * ∫ t in (0 : ℝ)..T, (u t - m) ^ 2 =
      (T⁻¹ * ∫ t in (0 : ℝ)..T, (u t) ^ 2) - m ^ 2 := by
    rw [hexp, intervalIntegral.integral_add (hu2.sub hm_int) intervalIntegrable_const,
      intervalIntegral.integral_sub hu2 hm_int, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hmean : ∫ t in (0 : ℝ)..T, u t = T * m := by
      dsimp [m]; rw [lorenz96EmpiricalMean_def]; field_simp [hT.ne']
    rw [hmean]; field_simp [hT.ne']; ring
  refine ⟨heq, ?_⟩; rw [← heq]
  exact mul_nonneg (inv_nonneg.mpr hT.le)
    (intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _)

/-- For every integrable `u` and $T > 0$, `lorenz96EmpiricalStdLiteral u T = 0` identically. -/
theorem lorenz96EmpiricalStdLiteral_eq_zero {u : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hu : IntervalIntegrable u volume 0 T)
    (hu2 : IntervalIntegrable (fun t ↦ (u t) ^ 2) volume 0 T) :
    lorenz96EmpiricalStdLiteral u T = 0 := by
  have hvar := (lorenz96EmpiricalVar_eq_sub_sq hT hu hu2).2
  rw [lorenz96EmpiricalStdLiteral_def]; exact Real.sqrt_eq_zero_of_nonpos (by linarith)

/-- Concrete unforced Lorenz '96 solution witness (`N = 4`, `F = 0`, $u(t)_i = e^{-t}$, $T = 1$)
refuting the reversed-subtraction `std` formula (`main.tex:1003`). -/
theorem lorenz96EmpiricalStd_erratum_witness :
    let u : ℝ → ZMod 4 → ℝ := fun t _ ↦ Real.exp (-t)
    (∀ t : ℝ, HasDerivAt u (lorenz96SpatialVec (0 : ZMod 4 → ℝ) (u t)) t) ∧
      lorenz96EmpiricalStdLiteral (fun t ↦ u t 0) 1 = 0 ∧
      0 < lorenz96EmpiricalStd (fun t ↦ u t 0) 1 := by
  intro u
  have hode : ∀ t : ℝ, HasDerivAt u (lorenz96SpatialVec (0 : ZMod 4 → ℝ) (u t)) t := fun t ↦ by
    have hc : ∀ i : ZMod 4, HasDerivAt (fun s ↦ u s i) (-Real.exp (-t)) t := fun i ↦
      ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
    refine (hasFDerivAt_pi.mpr fun i ↦ (hc i).hasFDerivAt).hasDerivAt.congr_deriv
      (funext fun i ↦ by simp [u, lorenz96SpatialVec_apply, Dynamics.lorenz96Advection_def])
  have hu_int : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-t)) volume 0 1 :=
    (Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 1
  have hu2_int : IntervalIntegrable (fun t : ℝ ↦ (Real.exp (-t)) ^ 2) volume 0 1 :=
    ((Real.continuous_exp.comp continuous_neg).pow 2).intervalIntegrable 0 1
  have hint1 : ∫ t in (0 : ℝ)..1, Real.exp (-t) = 1 - Real.exp (-1) := by
    have hder : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ -Real.exp (-s)) (Real.exp (-t)) t := fun t _ ↦
      ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).neg.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hu_int]; simp; ring
  have hint2 : ∫ t in (0 : ℝ)..1, (Real.exp (-t)) ^ 2 = 2⁻¹ * (1 - (Real.exp (-1)) ^ 2) := by
    have hder : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ -2⁻¹ * Real.exp (-2 * s)) ((Real.exp (-t)) ^ 2) t := fun t _ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ (-2 : ℝ) * s) (-2) t := by
        simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
      refine (((Real.hasDerivAt_exp _).comp t hlin).const_mul (-2⁻¹ : ℝ)).congr_deriv ?_
      rw [show (Real.exp (-t)) ^ 2 = Real.exp (-2 * t) by rw [← Real.exp_nat_mul]; congr 1; ring]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hu2_int,
      show -2 * (1 : ℝ) = -(2 : ℝ) by ring, show -2 * (0 : ℝ) = 0 by ring, Real.exp_zero,
      show Real.exp (-(2 : ℝ)) = (Real.exp (-1)) ^ 2 by rw [← Real.exp_nat_mul]; congr 1; ring]
    ring
  have hmean : lorenz96EmpiricalMean (fun t ↦ u t 0) 1 = 1 - Real.exp (-1) := by
    simp only [u, lorenz96EmpiricalMean_def, inv_one, one_mul, hint1]
  have hvar_eq : ((1 : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, (u t 0) ^ 2) -
      lorenz96EmpiricalMean (fun t ↦ u t 0) 1 ^ 2 =
      2⁻¹ * (1 - Real.exp (-1)) * (3 * Real.exp (-1) - 1) := by
    rw [inv_one, one_mul]
    change (∫ t in (0 : ℝ)..1, (Real.exp (-t)) ^ 2) -
      lorenz96EmpiricalMean (fun t ↦ u t 0) 1 ^ 2 = _
    rw [hint2, hmean]; ring
  have ha_lt : Real.exp (-1) < 1 := by
    rw [Real.exp_neg]; exact inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.mpr one_pos)
  have ha_gt : (3 : ℝ)⁻¹ < Real.exp (-1) := by
    rw [Real.exp_neg]
    exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos 1)).mpr
      (lt_trans Real.exp_one_lt_d9 (by norm_num))
  have hvar_pos : 0 < ((1 : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, (u t 0) ^ 2) -
      lorenz96EmpiricalMean (fun t ↦ u t 0) 1 ^ 2 := by
    rw [hvar_eq]
    have h1 : 0 < 1 - Real.exp (-1) := sub_pos.mpr ha_lt
    have h2 : 0 < 3 * Real.exp (-1) - 1 := by linarith
    positivity
  refine ⟨hode, lorenz96EmpiricalStdLiteral_eq_zero one_pos hu_int hu2_int, ?_⟩
  rw [lorenz96EmpiricalStd_def]; exact Real.sqrt_pos.mpr hvar_pos

end Lorenz96Spatial

end Papers.arxiv_2605_21717
