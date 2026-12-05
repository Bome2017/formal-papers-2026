module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenning Cai, Quanhui Zhu, "A General
   First- and Second-Order Numerical Solver for Non-Markovian Quantum State Diffusion",
   arXiv:2607.25427 (v1), https://arxiv.org/abs/2607.25427. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Physical Benchmark Models and Analytical Reference Solutions for NMQSD

Formalization of Section 5 of Zhenning Cai and Quanhui Zhu, *"A General
First- and Second-Order Numerical Solver for Non-Markovian Quantum State Diffusion"*
(`arXiv:2607.25427v1`), covering observable expectation values, the $L^2([0, T])$ error metric,
the spin--boson model with exponential bath and pure-dephasing analytical
master-equation solution, the Ohmic bath spectral density and $L$-mode discretization, and the
$d$-level tight-binding system.

## Main declarations

* `Papers.arxiv_2607_25427.observableExpectation`,
  `Papers.arxiv_2607_25427.observableExpectation_toEuclideanCLM`,
  `Papers.arxiv_2607_25427.densityMatrixExpectation`,
  `Papers.arxiv_2607_25427.l2IntervalError`,
  `Papers.arxiv_2607_25427.l2IntervalError_triangle`.
* `Papers.arxiv_2607_25427.pauliX`, `Papers.arxiv_2607_25427.pauliY`,
  `Papers.arxiv_2607_25427.pauliZ`, `Papers.arxiv_2607_25427.spinBosonHamiltonian`,
  `Papers.arxiv_2607_25427.spinBosonCoupling`.
* `Papers.arxiv_2607_25427.expBathKernel`, `Papers.arxiv_2607_25427.pureDephasingExponent`,
  `Papers.arxiv_2607_25427.pureDephasingDensityMatrix`,
  `Papers.arxiv_2607_25427.pureDephasingDensityMatrix_isDensityMatrix`,
  `Papers.arxiv_2607_25427.hasDerivAt_pureDephasingDensityMatrix`,
  `Papers.arxiv_2607_25427.pureDephasing_pauli_expectations`,
  `Papers.arxiv_2607_25427.expBathExampleDensityMatrix_isDensityMatrix`,
  `Papers.arxiv_2607_25427.expBathExample_pauli_expectations`.
* `Papers.arxiv_2607_25427.ohmicSpectralDensity`,
  `Papers.arxiv_2607_25427.ohmicContinuousKernel`,
  `Papers.arxiv_2607_25427.integrableOn_ohmicContinuousKernel`,
  `Papers.arxiv_2607_25427.ohmicContinuousKernel_diag_im`,
  `Papers.arxiv_2607_25427.ohmicModeFreq`, `Papers.arxiv_2607_25427.ohmicModeCoupling`,
  `Papers.arxiv_2607_25427.ohmicDiscreteKernel`,
  `Papers.arxiv_2607_25427.ohmicDiscreteKernel_conj_symm`.
* `Papers.arxiv_2607_25427.tightBindingHamiltonian`,
  `Papers.arxiv_2607_25427.linearDiagonalCoupling`,
  `Papers.arxiv_2607_25427.localizedInitialState`,
  `Papers.arxiv_2607_25427.localizedInitialState_isDensityMatrix`,
  `Papers.arxiv_2607_25427.symmetricMixedInitialState`,
  `Papers.arxiv_2607_25427.symmetricMixedInitialState_isDensityMatrix`,
  `Papers.arxiv_2607_25427.levelPopulation`,
  `Papers.arxiv_2607_25427.multilevelExample_properties`.

## Source correspondence

* Section 5:
  `observableExpectation` through `spinBosonCoupling_isHermitian`.
* Section 5.1.1 & Example `\ref{eg:exp_bath}`:
  `expBathKernel` through `expBathExample_pauli_expectations`.
* Section 5.1.2 & Examples `\ref{ex:ohmic}`--`\ref{ex:xi_sensitivity}`:
  `ohmicSpectralDensity` through `ohmicExample_kernel_conj_symm`.
* Section 5.2 & Example `\ref{ex:multilevel}`:
  `tightBindingHamiltonian` through `multilevelExample_properties`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ComplexOrder Matrix.Norms.Elementwise

namespace Papers.arxiv_2607_25427

/-! ### Section 5: Observables, $L^2([0, T])$ Error Metric, and Pauli Algebra -/

/-- Quantum expectation value $\langle \psi | O | \psi \rangle$ of a bounded linear observable
`O : H →L[ℂ] H` in state `ψ : H`. -/
def observableExpectation {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (O : H →L[ℂ] H) (ψ : H) : ℂ := @inner ℂ H _ ψ (O ψ)

@[simp] theorem observableExpectation_def {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (O : H →L[ℂ] H) (ψ : H) :
    observableExpectation O ψ = @inner ℂ H _ ψ (O ψ) := rfl

/-- Additivity of quantum expectation in the observable argument. -/
theorem observableExpectation_add_op {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (O₁ O₂ : H →L[ℂ] H) (ψ : H) : observableExpectation (O₁ + O₂) ψ =
    observableExpectation O₁ ψ + observableExpectation O₂ ψ := by
  simp [observableExpectation, inner_add_right]

/-- Complex linearity of quantum expectation in the observable argument. -/
theorem observableExpectation_smul_op {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (c : ℂ) (O : H →L[ℂ] H) (ψ : H) : observableExpectation (c • O) ψ =
    c * observableExpectation O ψ := by simp [observableExpectation, inner_smul_right]

/-- Quadratic scaling of quantum expectation under scalar state rescaling. -/
theorem observableExpectation_smul_state {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (O : H →L[ℂ] H) (c : ℂ) (ψ : H) : observableExpectation O (c • ψ) =
    (starRingEnd ℂ c * c) * observableExpectation O ψ := by
  simp only [observableExpectation, map_smul, inner_smul_left, inner_smul_right]; ring

/-- Reality of quantum expectation values for self-adjoint bounded observables. -/
theorem observableExpectation_conj_of_isSelfAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {O : H →L[ℂ] H} (hO : IsSelfAdjoint O) (ψ : H) :
    starRingEnd ℂ (observableExpectation O ψ) = observableExpectation O ψ := by
  rw [observableExpectation_def, inner_conj_symm]; exact hO.isSymmetric ψ ψ

/-- Density-matrix expectation value $\mathrm{Tr}(\rho O)$ for finite-dimensional systems. -/
def densityMatrixExpectation {d : ℕ} (ρ O : Matrix (Fin d) (Fin d) ℂ) : ℂ := Matrix.trace (ρ * O)

@[simp] theorem densityMatrixExpectation_def {d : ℕ} (ρ O : Matrix (Fin d) (Fin d) ℂ) :
    densityMatrixExpectation ρ O = Matrix.trace (ρ * O) := rfl

/-- Equivalence between $\mathrm{Tr}(|\psi\rangle\langle\psi| O)$ and
$\langle \psi | O | \psi \rangle$ for pure states $|\psi\rangle\langle\psi|$. -/
theorem densityMatrixExpectation_pureState {d : ℕ} (ψ : Fin d → ℂ)
    (O : Matrix (Fin d) (Fin d) ℂ) :
    densityMatrixExpectation (Matrix.vecMulVec ψ (star ψ)) O =
      dotProduct (star ψ) (Matrix.mulVec O ψ) := by
  simp only [densityMatrixExpectation, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec, Pi.star_apply]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring

/-- Bridge between the Hilbert-space expectation $\langle \psi | O | \psi \rangle$ on
`EuclideanSpace ℂ (Fin d)` and the density-matrix trace $\mathrm{Tr}(|\psi\rangle\langle\psi| O)$
(`doc_arxiv.tex:1752`). -/
theorem observableExpectation_toEuclideanCLM {d : ℕ} (O : Matrix (Fin d) (Fin d) ℂ)
    (ψ : EuclideanSpace ℂ (Fin d)) :
    observableExpectation (Matrix.toEuclideanCLM (𝕜 := ℂ) O) ψ =
      densityMatrixExpectation (Matrix.vecMulVec (WithLp.ofLp ψ) (star (WithLp.ofLp ψ))) O := by
  rw [observableExpectation_def, EuclideanSpace.inner_eq_star_dotProduct,
    Matrix.ofLp_toEuclideanCLM, densityMatrixExpectation_pureState, dotProduct_comm]

/-- $L^2([0, T])$ error norm
$\left(\int_0^T |f(t) - f_{\mathrm{ref}}(t)|^2 \,\mathrm{d}t\right)^{1/2}$. -/
noncomputable def l2IntervalError (f ref : ℝ → ℂ) (T : ℝ) : ℝ :=
  Real.sqrt (∫ t in (0 : ℝ)..T, ‖f t - ref t‖ ^ 2)

@[simp] theorem l2IntervalError_def (f ref : ℝ → ℂ) (T : ℝ) :
    l2IntervalError f ref T = Real.sqrt (∫ t in (0 : ℝ)..T, ‖f t - ref t‖ ^ 2) := rfl

/-- Nonnegativity of the $L^2([0, T])$ interval error. -/
theorem l2IntervalError_nonneg (f ref : ℝ → ℂ) (T : ℝ) :
    0 ≤ l2IntervalError f ref T := Real.sqrt_nonneg _

/-- Vanishing of the $L^2([0, T])$ interval error when comparing a function to itself. -/
theorem l2IntervalError_self (f : ℝ → ℂ) (T : ℝ) :
    l2IntervalError f f T = 0 := by simp [l2IntervalError]

/-- Symmetry of the $L^2([0, T])$ interval error in its two arguments. -/
theorem l2IntervalError_symm (f ref : ℝ → ℂ) (T : ℝ) :
    l2IntervalError f ref T = l2IntervalError ref f T := by
  simp only [l2IntervalError, norm_sub_rev]

/-- Vanishing of the $L^2([0, T])$ error when `f` and `ref` agree pointwise on `[0, T]`. -/
theorem l2IntervalError_eq_zero_of_eqOn {f ref : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T)
    (h : Set.EqOn f ref (Set.Icc 0 T)) : l2IntervalError f ref T = 0 := by
  rw [l2IntervalError_def, show ∫ t in (0 : ℝ)..T, ‖f t - ref t‖ ^ 2 = 0 by
    rw [intervalIntegral.integral_of_le hT]
    exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t ht => by
      rw [h (Set.Ioc_subset_Icc_self ht), sub_self, norm_zero, sq, mul_zero], Real.sqrt_zero]

/-- Triangle inequality for the $L^2([0, T])$ interval error metric. -/
theorem l2IntervalError_triangle {f g h : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hfg : IntervalIntegrable (fun t => ‖f t - g t‖ ^ 2) MeasureTheory.volume 0 T)
    (hgh : IntervalIntegrable (fun t => ‖g t - h t‖ ^ 2) MeasureTheory.volume 0 T) :
    l2IntervalError f h T ≤ l2IntervalError f g T + l2IntervalError g h T := by
  let μ := MeasureTheory.volume.restrict (Set.Ioc 0 T)
  let u : ℝ → ℝ := fun t => ‖f t - g t‖
  let v : ℝ → ℝ := fun t => ‖g t - h t‖
  rw [l2IntervalError_def, l2IntervalError_def, l2IntervalError_def,
    intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_of_le hT]
  change Real.sqrt (∫ t, ‖f t - h t‖ ^ 2 ∂μ) ≤
    Real.sqrt (∫ t, u t ^ 2 ∂μ) + Real.sqrt (∫ t, v t ^ 2 ∂μ)
  by_cases hfh : MeasureTheory.Integrable (fun t => ‖f t - h t‖ ^ 2) μ
  · have hu2 : MeasureTheory.Integrable (fun t => u t ^ 2) μ :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hfg
    have hv2 : MeasureTheory.Integrable (fun t => v t ^ 2) μ :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hgh
    have hu_m : MeasureTheory.AEStronglyMeasurable u μ :=
      (Real.continuous_sqrt.comp_aestronglyMeasurable hu2.aestronglyMeasurable).congr
        (Filter.Eventually.of_forall fun t => Real.sqrt_sq (norm_nonneg _))
    have hv_m : MeasureTheory.AEStronglyMeasurable v μ :=
      (Real.continuous_sqrt.comp_aestronglyMeasurable hv2.aestronglyMeasurable).congr
        (Filter.Eventually.of_forall fun t => Real.sqrt_sq (norm_nonneg _))
    have huv : MeasureTheory.Integrable (fun t => u t * v t) μ := by
      refine MeasureTheory.Integrable.mono' ((hu2.add hv2).const_mul (1 / 2 : ℝ))
        (hu_m.mul hv_m) (Filter.Eventually.of_forall fun t => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      change u t * v t ≤ (1 / 2 : ℝ) * (u t ^ 2 + v t ^ 2)
      linarith [two_mul_le_add_sq (u t) (v t)]
    let A : ℝ := ∫ t, u t ^ 2 ∂μ
    let B : ℝ := ∫ t, v t ^ 2 ∂μ
    let C : ℝ := ∫ t, u t * v t ∂μ
    have hA : 0 ≤ A := MeasureTheory.integral_nonneg fun _ => sq_nonneg _
    have hB : 0 ≤ B := MeasureTheory.integral_nonneg fun _ => sq_nonneg _
    have hC : 0 ≤ C :=
      MeasureTheory.integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hquad : ∀ x y : ℝ, 0 ≤ x ^ 2 * A - 2 * x * y * C + y ^ 2 * B := fun x y => by
      have h0 : 0 ≤ ∫ t, (x ^ 2 * u t ^ 2 - 2 * x * y * (u t * v t) + y ^ 2 * v t ^ 2) ∂μ :=
        MeasureTheory.integral_nonneg fun t => by
          have : x ^ 2 * u t ^ 2 - 2 * x * y * (u t * v t) + y ^ 2 * v t ^ 2 =
              (x * u t - y * v t) ^ 2 := by ring
          rw [this]; exact sq_nonneg _
      have heq : ∫ t, (x ^ 2 * u t ^ 2 - 2 * x * y * (u t * v t) + y ^ 2 * v t ^ 2) ∂μ =
          x ^ 2 * A - 2 * x * y * C + y ^ 2 * B := by
        rw [MeasureTheory.integral_add
            (f := fun t => x ^ 2 * u t ^ 2 - 2 * x * y * (u t * v t))
            (g := fun t => y ^ 2 * v t ^ 2)
            ((hu2.const_mul (x ^ 2)).sub (huv.const_mul (2 * x * y))) (hv2.const_mul (y ^ 2)),
          MeasureTheory.integral_sub (f := fun t => x ^ 2 * u t ^ 2)
            (g := fun t => 2 * x * y * (u t * v t))
            (hu2.const_mul (x ^ 2)) (huv.const_mul (2 * x * y)),
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
          MeasureTheory.integral_const_mul]
      linarith
    have hcs : C ^ 2 ≤ A * B := by
      rcases eq_or_lt_of_le hB with hB0 | hB_pos
      · have hC0 : C = 0 := by
          by_contra hne
          have hC_pos : 0 < C := lt_of_le_of_ne hC (Ne.symm hne)
          have h := hquad 1 ((A + 1) / (2 * C))
          rw [← hB0] at h
          have h2 : 1 ^ 2 * A - 2 * 1 * ((A + 1) / (2 * C)) * C +
              ((A + 1) / (2 * C)) ^ 2 * 0 = -1 := by
            field_simp [hC_pos.ne']; ring
          linarith
        rw [hC0, ← hB0]; norm_num
      · have h := hquad B C
        have hfac : B ^ 2 * A - 2 * B * C * C + C ^ 2 * B = B * (A * B - C ^ 2) := by ring
        rw [hfac] at h
        have hdiff : 0 ≤ A * B - C ^ 2 := nonneg_of_mul_nonneg_right h hB_pos
        linarith
    have hC_le : C ≤ Real.sqrt A * Real.sqrt B := by
      rw [← Real.sqrt_mul hA]; exact Real.le_sqrt_of_sq_le hcs
    have hsum_int : MeasureTheory.Integrable
        (fun t => u t ^ 2 + 2 * (u t * v t) + v t ^ 2) μ :=
      (hu2.add (huv.const_mul 2)).add hv2
    have hmono : ∫ t, ‖f t - h t‖ ^ 2 ∂μ ≤
        ∫ t, (u t ^ 2 + 2 * (u t * v t) + v t ^ 2) ∂μ := by
      refine MeasureTheory.integral_mono hfh hsum_int fun t => ?_
      have htri : ‖f t - h t‖ ≤ u t + v t := norm_sub_le_norm_sub_add_norm_sub (f t) (g t) (h t)
      have hsq : ‖f t - h t‖ ^ 2 ≤ (u t + v t) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      linarith [show (u t + v t) ^ 2 = u t ^ 2 + 2 * (u t * v t) + v t ^ 2 by ring]
    have hsum_eq : ∫ t, (u t ^ 2 + 2 * (u t * v t) + v t ^ 2) ∂μ = A + 2 * C + B := by
      rw [MeasureTheory.integral_add (f := fun t => u t ^ 2 + 2 * (u t * v t))
          (g := fun t => v t ^ 2) (hu2.add (huv.const_mul 2)) hv2,
        MeasureTheory.integral_add (f := fun t => u t ^ 2) (g := fun t => 2 * (u t * v t))
          hu2 (huv.const_mul 2), MeasureTheory.integral_const_mul]
    have hbound : ∫ t, ‖f t - h t‖ ^ 2 ∂μ ≤ (Real.sqrt A + Real.sqrt B) ^ 2 := by
      calc ∫ t, ‖f t - h t‖ ^ 2 ∂μ
          ≤ A + 2 * C + B := by linarith [hmono, hsum_eq]
        _ ≤ A + 2 * (Real.sqrt A * Real.sqrt B) + B := by linarith
        _ = (Real.sqrt A + Real.sqrt B) ^ 2 := by
            have hsqA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA
            have hsqB : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB
            nlinarith
    calc Real.sqrt (∫ t, ‖f t - h t‖ ^ 2 ∂μ)
        ≤ Real.sqrt ((Real.sqrt A + Real.sqrt B) ^ 2) := Real.sqrt_le_sqrt hbound
      _ = Real.sqrt A + Real.sqrt B :=
          Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  · rw [MeasureTheory.integral_undef hfh, Real.sqrt_zero]
    exact add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Pauli $X$ matrix $\sigma_x = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ via
`TauCeti.pauli`. -/
abbrev pauliX : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![1, 0, 0]

/-- Pauli $Y$ matrix $\sigma_y = \begin{pmatrix} 0 & -i \\ i & 0 \end{pmatrix}$ via
`TauCeti.pauli`. -/
abbrev pauliY : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 1, 0]

/-- Pauli $Z$ matrix $\sigma_z = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$ via
`TauCeti.pauli`. -/
abbrev pauliZ : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 0, 1]

/-- Spin--boson Hamiltonian $H = \epsilon \sigma_z + \Delta \sigma_x$. -/
def spinBosonHamiltonian (ε Δ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![Δ, 0, ε]

/-- Definitional unfolding of `spinBosonHamiltonian` via `TauCeti.pauli`. -/
theorem spinBosonHamiltonian_def (ε Δ : ℝ) :
    spinBosonHamiltonian ε Δ = TauCeti.pauli ![Δ, 0, ε] := rfl

/-- Pauli-basis decomposition $H = \epsilon \sigma_z + \Delta \sigma_x$. -/
theorem spinBosonHamiltonian_eq_pauli (ε Δ : ℝ) :
    spinBosonHamiltonian ε Δ = (ε : ℂ) • pauliZ + (Δ : ℂ) • pauliX := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spinBosonHamiltonian, TauCeti.pauli_apply]

/-- Spin--boson coupling operator $L = \lambda \sigma_z$. -/
def spinBosonCoupling (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![0, 0, lam]

/-- Definitional unfolding of `spinBosonCoupling` via `TauCeti.pauli`. -/
theorem spinBosonCoupling_def (lam : ℝ) :
    spinBosonCoupling lam = TauCeti.pauli ![0, 0, lam] := rfl

/-- Pauli-basis decomposition $L = \lambda \sigma_z$. -/
theorem spinBosonCoupling_eq_pauli (lam : ℝ) :
    spinBosonCoupling lam = (lam : ℂ) • pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spinBosonCoupling, TauCeti.pauli_apply]

/-- Hermiticity of the spin--boson Hamiltonian $H = \epsilon \sigma_z + \Delta \sigma_x$. -/
theorem spinBosonHamiltonian_isHermitian (ε Δ : ℝ) : (spinBosonHamiltonian ε Δ).IsHermitian :=
  TauCeti.isHermitian_pauli ![Δ, 0, ε]

/-- Hermiticity of the spin--boson coupling operator $L = \lambda \sigma_z$. -/
theorem spinBosonCoupling_isHermitian (lam : ℝ) : (spinBosonCoupling lam).IsHermitian :=
  TauCeti.isHermitian_pauli ![0, 0, lam]

/-! ### Section 5.1.1: Exponential Bath and Pure-Dephasing Analytical Solution -/

/-- Exponential bath correlation kernel $\alpha(t, s) = \frac{\gamma}{2} e^{-\gamma |t - s|}$. -/
noncomputable def expBathKernel (γ t s : ℝ) : ℂ :=
  ((γ / 2 : ℝ) * Real.exp (-γ * |t - s|) : ℝ)

@[simp] theorem expBathKernel_def (γ t s : ℝ) :
    expBathKernel γ t s = ((γ / 2 : ℝ) * Real.exp (-γ * |t - s|) : ℝ) := rfl

/-- Analytical pure-dephasing exponent
$F(t) = 2\mathrm{i}\epsilon t + \frac{2\lambda^2}{\gamma}(e^{-\gamma t} + \gamma t - 1)$. -/
noncomputable def pureDephasingExponent (ε lam γ t : ℝ) : ℂ :=
  2 * Complex.I * ε * t + ((2 * lam ^ 2 / γ * (Real.exp (-γ * t) + γ * t - 1) : ℝ) : ℂ)

@[simp] theorem pureDephasingExponent_def (ε lam γ t : ℝ) :
    pureDephasingExponent ε lam γ t =
      2 * Complex.I * ε * t +
        ((2 * lam ^ 2 / γ * (Real.exp (-γ * t) + γ * t - 1) : ℝ) : ℂ) := rfl

/-- Vanishing of the pure-dephasing exponent $F(0) = 0$. -/
theorem pureDephasingExponent_zero (ε lam γ : ℝ) :
    pureDephasingExponent ε lam γ 0 = 0 := by simp [pureDephasingExponent]

/-- Exact reduced density matrix $\rho(t)$ in the pure-dephasing limit ($\Delta = 0$) for an
exponential bath. -/
noncomputable def pureDephasingDensityMatrix (ρ₀ : Matrix (Fin 2) (Fin 2) ℂ)
    (ε lam γ t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    if i = j then ρ₀ i j
    else if i = 0 then ρ₀ 0 1 * Complex.exp (-pureDephasingExponent ε lam γ t)
    else ρ₀ 1 0 * Complex.exp (-starRingEnd ℂ (pureDephasingExponent ε lam γ t))

@[simp] theorem pureDephasingDensityMatrix_apply (ρ₀ : Matrix (Fin 2) (Fin 2) ℂ)
    (ε lam γ t : ℝ) (i j : Fin 2) :
    pureDephasingDensityMatrix ρ₀ ε lam γ t i j =
      if i = j then ρ₀ i j
      else if i = 0 then ρ₀ 0 1 * Complex.exp (-pureDephasingExponent ε lam γ t)
      else ρ₀ 1 0 * Complex.exp (-starRingEnd ℂ (pureDephasingExponent ε lam γ t)) := rfl

@[simp] theorem pureDephasingDensityMatrix_zero (ρ₀ : Matrix (Fin 2) (Fin 2) ℂ) (ε lam γ : ℝ) :
    pureDephasingDensityMatrix ρ₀ ε lam γ 0 = ρ₀ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Hermiticity preservation along the pure-dephasing trajectory $\rho(t)$. -/
theorem pureDephasingDensityMatrix_isHermitian {ρ₀ : Matrix (Fin 2) (Fin 2) ℂ}
    (hρ₀ : ρ₀.IsHermitian) (ε lam γ t : ℝ) :
    (pureDephasingDensityMatrix ρ₀ ε lam γ t).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · exact congrArg (fun x => x 0 0) hρ₀
  · simp only [Matrix.conjTranspose_apply, pureDephasingDensityMatrix_apply, Fin.isValue,
      one_ne_zero, ↓reduceIte, RCLike.star_def, map_mul, ← Complex.exp_conj, map_neg,
      Complex.conj_conj, zero_ne_one]
    exact congrArg (· * _) (congrArg (fun x => x 0 1) hρ₀)
  · simp only [Matrix.conjTranspose_apply, pureDephasingDensityMatrix_apply, Fin.isValue,
      zero_ne_one, ↓reduceIte, RCLike.star_def, map_mul, ← Complex.exp_conj, map_neg]
    exact congrArg (· * _) (congrArg (fun x => x 1 0) hρ₀)
  · exact congrArg (fun x => x 1 1) hρ₀

@[simp] theorem trace_pureDephasingDensityMatrix (ρ₀ : Matrix (Fin 2) (Fin 2) ℂ)
    (ε lam γ t : ℝ) : Matrix.trace (pureDephasingDensityMatrix ρ₀ ε lam γ t) = Matrix.trace ρ₀ := by
  simp [Matrix.trace]

/-- Derivative of the pure-dephasing exponent $F(t)$ for $\gamma \ne 0$:
$\dot{F}(t) = 2\mathrm{i}\epsilon + 2\lambda^2(1 - e^{-\gamma t})$. -/
theorem hasDerivAt_pureDephasingExponent (ε lam : ℝ) {γ : ℝ} (hγ : γ ≠ 0) (t : ℝ) :
    HasDerivAt (pureDephasingExponent ε lam γ)
      (2 * Complex.I * ε + ((2 * lam ^ 2 * (1 - Real.exp (-γ * t)) : ℝ) : ℂ)) t := by
  have hlin : HasDerivAt (fun s : ℝ => 2 * Complex.I * ε * (s : ℂ)) (2 * Complex.I * ε) t := by
    simpa using Complex.ofRealCLM.hasFDerivAt.hasDerivAt.const_mul (2 * Complex.I * ε)
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-γ * s)) (-γ * Real.exp (-γ * t)) t := by
    have h := HasDerivAt.exp (by simpa using (hasDerivAt_id t).const_mul (-γ) :
      HasDerivAt (fun s : ℝ => -γ * s) (-γ) t)
    rwa [mul_comm] at h
  have hreal : HasDerivAt (fun s : ℝ => 2 * lam ^ 2 / γ * (Real.exp (-γ * s) + γ * s - 1))
      (2 * lam ^ 2 * (1 - Real.exp (-γ * t))) t :=
    (show 2 * lam ^ 2 / γ * (-γ * Real.exp (-γ * t) + γ) =
      2 * lam ^ 2 * (1 - Real.exp (-γ * t)) by field_simp [hγ]; ring) ▸
      ((hexp.add (by simpa using (hasDerivAt_id t).const_mul γ)).sub_const 1).const_mul
        (2 * lam ^ 2 / γ)
  convert hlin.add (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hreal) using 1
  · ext s; simp [pureDephasingExponent]
  · rfl

/-- Exact memory kernel integral $\int_0^t \alpha(t, s)\,\mathrm{d}s = \frac{1 - e^{-\gamma t}}{2}$
for $0 \le t$. -/
theorem integral_expBathKernel {γ t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, expBathKernel γ t s = (((1 - Real.exp (-γ * t)) / 2 : ℝ) : ℂ) := by
  rw [show ∫ s in (0 : ℝ)..t, expBathKernel γ t s =
      ∫ s in (0 : ℝ)..t, (((γ / 2 : ℝ) * Real.exp (-γ * (t - s)) : ℝ) : ℂ) from
    intervalIntegral.integral_congr fun s hs => by
      rw [Set.uIcc_of_le ht] at hs; simp only [expBathKernel, abs_of_nonneg (sub_nonneg.mpr hs.2)],
    intervalIntegral.integral_ofReal]
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun u : ℝ => (1 / 2 : ℝ) * Real.exp (-γ * (t - u)))
        ((γ / 2 : ℝ) * Real.exp (-γ * (t - s))) s := fun s _ =>
    (show (1 / 2 : ℝ) * (Real.exp (-γ * (t - s)) * γ) =
      (γ / 2 : ℝ) * Real.exp (-γ * (t - s)) by ring) ▸
      (HasDerivAt.exp (by simpa using ((hasDerivAt_id s).const_sub t).const_mul (-γ))).const_mul
        (1 / 2 : ℝ)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 t)]
  congr 1; simp only [sub_self, mul_zero, Real.exp_zero, mul_one, sub_zero]; ring

private lemma pureDephasing_diag_rhs (ρ₀ : Matrix (Fin 2) (Fin 2) ℂ) (ε lam γ t : ℝ) (i : Fin 2) :
    (-Complex.I • ((ε : ℂ) • pauliZ * pureDephasingDensityMatrix ρ₀ ε lam γ t -
      pureDephasingDensityMatrix ρ₀ ε lam γ t * ((ε : ℂ) • pauliZ)) +
    (2 * (lam : ℂ) ^ 2 * ∫ s in (0 : ℝ)..t, expBathKernel γ t s) •
      (pauliZ * pureDephasingDensityMatrix ρ₀ ε lam γ t * pauliZ -
        pureDephasingDensityMatrix ρ₀ ε lam γ t)) i i = 0 := by
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, TauCeti.pauli_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    pureDephasingDensityMatrix_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero,
    smul_eq_mul, Complex.ofReal_zero, Complex.ofReal_one, zero_mul, sub_zero, add_zero] <;> ring

/-- Verification that the pure-dephasing density matrix $\rho(t)$ satisfies the exact
time-local master equation
$\dot{\rho}(t) = -\mathrm{i}[\epsilon \sigma_z, \rho(t)] +
2\lambda^2 \left(\int_0^t \alpha(t, s)\,\mathrm{d}s\right) (\sigma_z \rho(t) \sigma_z - \rho(t))$
for $0 \le t$ and $\gamma \ne 0$. -/
theorem hasDerivAt_pureDephasingDensityMatrix (ρ₀ : Matrix (Fin 2) (Fin 2) ℂ) (ε lam : ℝ)
    {γ : ℝ} (hγ : γ ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (pureDephasingDensityMatrix ρ₀ ε lam γ)
      (-Complex.I • ((ε : ℂ) • pauliZ * pureDephasingDensityMatrix ρ₀ ε lam γ t -
        pureDephasingDensityMatrix ρ₀ ε lam γ t * ((ε : ℂ) • pauliZ)) +
      (2 * (lam : ℂ) ^ 2 * ∫ s in (0 : ℝ)..t, expBathKernel γ t s) •
        (pauliZ * pureDephasingDensityMatrix ρ₀ ε lam γ t * pauliZ -
          pureDephasingDensityMatrix ρ₀ ε lam γ t)) t := by
  have hF := hasDerivAt_pureDephasingExponent ε lam hγ t
  have hInt := integral_expBathKernel (γ := γ) ht
  refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · convert hasDerivAt_const t (ρ₀ 0 0) using 1
    · ext s; simp
    · exact pureDephasing_diag_rhs ρ₀ ε lam γ t 0
  · convert (HasDerivAt.cexp hF.neg).const_mul (ρ₀ 0 1) using 1
    · ext s; simp
    · rw [hInt]; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
        Fin.sum_univ_two, TauCeti.pauli_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, pureDephasingDensityMatrix_apply, Fin.isValue,
        ↓reduceIte, zero_ne_one, one_ne_zero, smul_eq_mul, Pi.neg_apply, Complex.ofReal_zero,
        Complex.ofReal_one, zero_mul, sub_zero, add_zero]; push_cast; ring
  · have hconj : HasDerivAt (fun s : ℝ => starRingEnd ℂ (pureDephasingExponent ε lam γ s))
        (starRingEnd ℂ (2 * Complex.I * ε + ((2 * lam ^ 2 * (1 - Real.exp (-γ * t)) : ℝ) : ℂ)))
        t := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hF
    convert (HasDerivAt.cexp hconj.neg).const_mul (ρ₀ 1 0) using 1
    · ext s; simp
    · rw [hInt]; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
        Fin.sum_univ_two, TauCeti.pauli_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, pureDephasingDensityMatrix_apply, Fin.isValue,
        ↓reduceIte, one_ne_zero, smul_eq_mul, map_add, map_mul, map_ofNat,
        Complex.conj_ofReal, Complex.conj_I, Pi.neg_apply, Complex.ofReal_zero, Complex.ofReal_one,
        zero_mul, sub_zero, add_zero]; push_cast; ring
  · convert hasDerivAt_const t (ρ₀ 1 1) using 1
    · ext s; simp
    · exact pureDephasing_diag_rhs ρ₀ ε lam γ t 1

private lemma norm_exp_neg_pureDephasingExponent_le_one {ε lam γ : ℝ} (hγ : 0 < γ)
    (t : ℝ) : ‖Complex.exp (-pureDephasingExponent ε lam γ t)‖ ≤ 1 := by
  rw [Complex.norm_exp, Complex.neg_re, pureDephasingExponent_def]
  have hre : (2 * Complex.I * ε * t +
      ((2 * lam ^ 2 / γ * (Real.exp (-γ * t) + γ * t - 1) : ℝ) : ℂ)).re =
      2 * lam ^ 2 / γ * (Real.exp (-γ * t) + γ * t - 1) := by
    rw [Complex.add_re, Complex.ofReal_re]
    simp [mul_assoc]
  rw [hre, Real.exp_le_one_iff, neg_nonpos]
  have hexp : 0 ≤ Real.exp (-γ * t) + γ * t - 1 := by
    linarith [Real.add_one_le_exp (-γ * t)]
  exact mul_nonneg (div_nonneg (by positivity) hγ.le) hexp

/-- Preservation of the density-matrix property (`Matrix.IsDensityMatrix`) along the
pure-dephasing evolution $\rho(t)$ for $\gamma > 0$. -/
theorem pureDephasingDensityMatrix_isDensityMatrix {ρ₀ : Matrix (Fin 2) (Fin 2) ℂ}
    (hρ₀ : ρ₀.IsDensityMatrix) {ε lam γ : ℝ} (hγ : 0 < γ) (t : ℝ) :
    (pureDephasingDensityMatrix ρ₀ ε lam γ t).IsDensityMatrix := by
  refine Matrix.isDensityMatrix_iff.mpr
    ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (pureDephasingDensityMatrix_isHermitian hρ₀.isHermitian _ _ _ _) fun x => ?_, ?_⟩
  · let c : ℂ := Complex.exp (-pureDephasingExponent ε lam γ t)
    let w : Fin 2 → ℂ := fun i => if i = 0 then x 0 else c * x 1
    have h11 : 0 ≤ ρ₀ 1 1 := by
      have h := hρ₀.posSemidef.dotProduct_mulVec_nonneg (fun i : Fin 2 => if i = 1 then 1 else 0)
      simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using h
    have h11_eq : ρ₀ 1 1 = (((ρ₀ 1 1).re : ℝ) : ℂ) := by
      have him := (Complex.le_def.mp h11).2
      exact Complex.ext rfl (by simpa using him.symm)
    have h11_re : 0 ≤ (ρ₀ 1 1).re := (Complex.le_def.mp h11).1
    have hc_norm : ‖c‖ ≤ 1 := norm_exp_neg_pureDephasingExponent_le_one hγ t
    have hcc : star c * c = ((Complex.normSq c : ℝ) : ℂ) := by
      rw [mul_comm, RCLike.star_def, Complex.mul_conj]
    have hxx : star (x 1) * x 1 = ((Complex.normSq (x 1) : ℝ) : ℂ) := by
      rw [mul_comm, RCLike.star_def, Complex.mul_conj]
    have hdecomp : star x ⬝ᵥ (pureDephasingDensityMatrix ρ₀ ε lam γ t).mulVec x =
        star w ⬝ᵥ ρ₀.mulVec w +
          ((1 - Complex.normSq c : ℝ) : ℂ) * (ρ₀ 1 1 * (star (x 1) * x 1)) := by
      have hcc_sub : ((1 - Complex.normSq c : ℝ) : ℂ) = 1 - star c * c := by
        rw [hcc]; push_cast; ring
      rw [hcc_sub]
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, w,
        pureDephasingDensityMatrix_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero,
        star_mul]
      dsimp only [c]
      rw [RCLike.star_def, ← Complex.exp_conj, map_neg]
      ring
    rw [hdecomp]
    refine add_nonneg (hρ₀.posSemidef.dotProduct_mulVec_nonneg w) ?_
    rw [h11_eq, hxx]
    have hc_sq : Complex.normSq c ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [hc_norm, norm_nonneg c]
    have hreal : 0 ≤ (1 - Complex.normSq c) * ((ρ₀ 1 1).re * Complex.normSq (x 1)) :=
      mul_nonneg (sub_nonneg.mpr hc_sq) (mul_nonneg h11_re (Complex.normSq_nonneg _))
    simpa [Complex.ofReal_mul, mul_assoc] using Complex.zero_le_real.mpr hreal
  · rw [trace_pureDephasingDensityMatrix, hρ₀.trace]

/-- Exact analytical Pauli expectation values $\langle \sigma_x \rangle_t$,
$\langle \sigma_y \rangle_t$, and $\langle \sigma_z \rangle_t$ for a Hermitian initial density
matrix $\rho_0$ in the pure-dephasing spin--boson model. -/
theorem pureDephasing_pauli_expectations {ρ₀ : Matrix (Fin 2) (Fin 2) ℂ}
    (hρ₀ : ρ₀.IsHermitian) (ε lam γ t : ℝ) :
    let ρ := pureDephasingDensityMatrix ρ₀ ε lam γ t
    let F := pureDephasingExponent ε lam γ t
    Matrix.trace (ρ * pauliX) = ((2 * (ρ₀ 0 1 * Complex.exp (-F)).re : ℝ) : ℂ) ∧
    Matrix.trace (ρ * pauliY) = ((-2 * (ρ₀ 0 1 * Complex.exp (-F)).im : ℝ) : ℂ) ∧
    Matrix.trace (ρ * pauliZ) = ρ₀ 0 0 - ρ₀ 1 1 := by
  have h10 : ρ₀ 1 0 = starRingEnd ℂ (ρ₀ 0 1) := by
    simpa using (congrArg (fun x => x 1 0) hρ₀).symm
  let z : ℂ := ρ₀ 0 1 * Complex.exp (-pureDephasingExponent ε lam γ t)
  have hconj : ρ₀ 1 0 * Complex.exp (-starRingEnd ℂ (pureDephasingExponent ε lam γ t)) =
      starRingEnd ℂ z := by simp only [z, map_mul, ← Complex.exp_conj, map_neg, h10]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
      pureDephasingDensityMatrix_apply, TauCeti.pauli_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero,
      Complex.ofReal_zero, Complex.ofReal_one, zero_mul, sub_zero, add_zero, zero_add, neg_zero,
      mul_zero, mul_one]
    rw [hconj, Complex.add_conj]
  · simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
      pureDephasingDensityMatrix_apply, TauCeti.pauli_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero,
      Complex.ofReal_zero, Complex.ofReal_one, one_mul, zero_sub, zero_add, neg_zero, mul_zero,
      add_zero]
    rw [hconj, show z * Complex.I + starRingEnd ℂ z * -Complex.I =
      (z - starRingEnd ℂ z) * Complex.I by ring, Complex.sub_conj, mul_assoc, Complex.I_mul_I]
    dsimp [z]; push_cast; ring
  · simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
      pureDephasingDensityMatrix_apply, TauCeti.pauli_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero,
      Complex.ofReal_zero, Complex.ofReal_one, zero_mul, sub_zero, add_zero, mul_one, mul_zero,
      zero_add]; ring

/-- Normalized initial pure state
$|\psi_0\rangle = \frac{1 + 2\mathrm{i}}{\sqrt{7}}|\uparrow\rangle +
\frac{1 + \mathrm{i}}{\sqrt{7}}|\downarrow\rangle$ for Example `\ref{eg:exp_bath}`. -/
noncomputable def expBathExampleState : Fin 2 → ℂ :=
  fun i => if i = 0 then (1 + 2 * Complex.I) / Real.sqrt 7 else (1 + Complex.I) / Real.sqrt 7

/-- Initial pure-state density matrix $|\psi_0\rangle\langle\psi_0|$ for
Example `\ref{eg:exp_bath}`. -/
noncomputable def expBathExampleDensityMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.vecMulVec expBathExampleState (star expBathExampleState)

/-- Unit normalization $\sum_{i=0}^1 |\psi_{0, i}|^2 = 1$ of `expBathExampleState`. -/
theorem expBathExampleState_normSq : ∑ i : Fin 2, ‖expBathExampleState i‖ ^ 2 = 1 := by
  rw [Fin.sum_univ_two]
  simp only [expBathExampleState, ↓reduceIte, Fin.isValue, one_ne_zero, norm_div,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 7)]
  rw [div_pow, div_pow, show ‖1 + 2 * Complex.I‖ ^ 2 = 5 by
      rw [← Complex.normSq_eq_norm_sq]; simp [Complex.normSq]; norm_num,
    show ‖1 + Complex.I‖ ^ 2 = 2 by
      rw [← Complex.normSq_eq_norm_sq]; simp [Complex.normSq]; norm_num,
    Real.sq_sqrt (by norm_num)]
  norm_num

private lemma posSemidef_vecMulVec_star {d : ℕ} (ψ : Fin d → ℂ) :
    (Matrix.vecMulVec ψ (star ψ)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by ext i j; simp [Matrix.vecMulVec_apply, star_mul', mul_comm]) fun x => ?_
  have h : star x ⬝ᵥ (Matrix.vecMulVec ψ (star ψ)).mulVec x =
      star (dotProduct (star ψ) x) * dotProduct (star ψ) x := by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
      star_sum, star_mul, star_star]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h]
  exact star_mul_self_nonneg _

/-- Hermiticity of the initial density matrix $|\psi_0\rangle\langle\psi_0|$ in
Example `\ref{eg:exp_bath}`. -/
theorem expBathExampleDensityMatrix_isHermitian : expBathExampleDensityMatrix.IsHermitian :=
  (posSemidef_vecMulVec_star expBathExampleState).isHermitian

private lemma expBathExample_diag_comb (s : ℂ) :
    expBathExampleDensityMatrix 0 0 + s * expBathExampleDensityMatrix 1 1 = (5 + 2 * s) / 7 := by
  simp only [expBathExampleDensityMatrix, Matrix.vecMulVec_apply, expBathExampleState,
    Pi.star_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  have hc1 : star ((1 + 2 * Complex.I) / (Real.sqrt 7 : ℂ)) =
      (1 - 2 * Complex.I) / (Real.sqrt 7 : ℂ) := by simp [RCLike.star_def, sub_eq_add_neg]
  have hc2 : star ((1 + Complex.I) / (Real.sqrt 7 : ℂ)) =
      (1 - Complex.I) / (Real.sqrt 7 : ℂ) := by simp [RCLike.star_def, sub_eq_add_neg]
  have hsq : ((Real.sqrt 7 : ℝ) : ℂ) * ((Real.sqrt 7 : ℝ) : ℂ) = 7 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num)
  rw [hc1, hc2, show (1 + 2 * Complex.I) / ↑(Real.sqrt 7) * ((1 - 2 * Complex.I) / ↑(Real.sqrt 7)) +
      s * ((1 + Complex.I) / ↑(Real.sqrt 7) * ((1 - Complex.I) / ↑(Real.sqrt 7))) =
      (1 - 4 * Complex.I ^ 2 + s * (1 - Complex.I ^ 2)) / (↑(Real.sqrt 7) * ↑(Real.sqrt 7))
    by ring, Complex.I_sq, hsq]; ring

theorem trace_expBathExampleDensityMatrix : Matrix.trace expBathExampleDensityMatrix = 1 := by
  simpa [Matrix.trace] using (expBathExample_diag_comb 1).trans (by norm_num)

/-- Density-matrix validity (`Matrix.IsDensityMatrix`) of `expBathExampleDensityMatrix`. -/
theorem expBathExampleDensityMatrix_isDensityMatrix :
    expBathExampleDensityMatrix.IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr
    ⟨posSemidef_vecMulVec_star expBathExampleState, trace_expBathExampleDensityMatrix⟩

/-- Exact exponent $F(t) = \mathrm{i}t + 4(e^{-t} + t - 1)$ for Example `\ref{eg:exp_bath}`
($\epsilon = 1/2$, $\lambda = \sqrt{2}$, $\gamma = 1$). -/
theorem expBathExample_exponent (t : ℝ) :
    pureDephasingExponent (1 / 2) (Real.sqrt 2) 1 t =
      Complex.I * t + ((4 * (Real.exp (-t) + t - 1) : ℝ) : ℂ) := by
  have h2 : (2 * (Real.sqrt 2) ^ 2 / 1 * (Real.exp (-1 * t) + 1 * t - 1) : ℝ) =
      4 * (Real.exp (-t) + t - 1) := by rw [Real.sq_sqrt (by norm_num), neg_one_mul]; ring
  rw [pureDephasingExponent, h2]; congr 1; push_cast; ring

/-- Analytical Pauli expectations for Example `\ref{eg:exp_bath}`, including constant population
difference $\langle \sigma_z \rangle_t = 3/7$. -/
theorem expBathExample_pauli_expectations (t : ℝ) :
    let ρ := pureDephasingDensityMatrix expBathExampleDensityMatrix (1 / 2) (Real.sqrt 2) 1 t
    let F := Complex.I * t + ((4 * (Real.exp (-t) + t - 1) : ℝ) : ℂ)
    Matrix.trace (ρ * pauliX) =
      ((2 * (expBathExampleDensityMatrix 0 1 * Complex.exp (-F)).re : ℝ) : ℂ) ∧
    Matrix.trace (ρ * pauliY) =
      ((-2 * (expBathExampleDensityMatrix 0 1 * Complex.exp (-F)).im : ℝ) : ℂ) ∧
    Matrix.trace (ρ * pauliZ) = (3 / 7 : ℂ) := by
  have h := pureDephasing_pauli_expectations expBathExampleDensityMatrix_isHermitian
    (1 / 2) (Real.sqrt 2) 1 t
  rw [expBathExample_exponent] at h
  refine ⟨h.1, h.2.1, h.2.2.trans ?_⟩
  simpa [sub_eq_add_neg, mul_neg] using (expBathExample_diag_comb (-1)).trans (by norm_num)

/-! ### Section 5.1.2: Ohmic Spectral Density and $L$-Mode Discretization -/

/-- Ohmic spectral density $J(\omega) = \frac{\pi}{2}\xi\omega e^{-\omega/\omega_c}$. -/
noncomputable def ohmicSpectralDensity (ξ ωc ω : ℝ) : ℝ :=
  (Real.pi / 2) * ξ * ω * Real.exp (-ω / ωc)

@[simp] theorem ohmicSpectralDensity_def (ξ ωc ω : ℝ) :
    ohmicSpectralDensity ξ ωc ω = (Real.pi / 2) * ξ * ω * Real.exp (-ω / ωc) := rfl

theorem ohmicSpectralDensity_nonneg {ξ ωc ω : ℝ} (hξ : 0 ≤ ξ) (hω : 0 ≤ ω) :
    0 ≤ ohmicSpectralDensity ξ ωc ω := by unfold ohmicSpectralDensity; positivity

/-- Continuous Ohmic bath correlation kernel
$\alpha(t, s) = \int_0^\infty \frac{J(\omega)}{\pi}
\left[\coth\left(\frac{\beta\omega}{2}\right)\cos(\omega(t - s)) -
\mathrm{i}\sin(\omega(t - s))\right]\mathrm{d}\omega$. -/
noncomputable def ohmicContinuousKernel (ξ ωc β t s : ℝ) : ℂ :=
  ∫ ω in Set.Ioi (0 : ℝ),
    (((ohmicSpectralDensity ξ ωc ω / Real.pi) *
      (Real.cosh (β * ω / 2) / Real.sinh (β * ω / 2)) *
      Real.cos (ω * (t - s)) : ℝ) : ℂ) -
    Complex.I * (((ohmicSpectralDensity ξ ωc ω / Real.pi) *
      Real.sin (ω * (t - s)) : ℝ) : ℂ)

private lemma trig_conj_symm_aux (ω t s : ℝ) :
    Real.cos (ω * (t - s)) = Real.cos (ω * (s - t)) ∧
    Real.sin (ω * (t - s)) = -Real.sin (ω * (s - t)) :=
  ⟨by rw [← Real.cos_neg]; ring_nf, by rw [← Real.sin_neg]; ring_nf⟩

/-- Hermitian conjugate symmetry $\alpha(t, s)^* = \alpha(s, t)$ of the continuous Ohmic bath
correlation kernel. -/
theorem ohmicContinuousKernel_conj_symm (ξ ωc β t s : ℝ) :
    starRingEnd ℂ (ohmicContinuousKernel ξ ωc β t s) = ohmicContinuousKernel ξ ωc β s t := by
  unfold ohmicContinuousKernel; rw [← integral_conj]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  obtain ⟨hcos, hsin⟩ := trig_conj_symm_aux ω t s
  simp only [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
  rw [hcos, hsin]; push_cast; ring

/-- Bochner integrability of the continuous Ohmic bath correlation kernel integrand on
$(0, \infty)$ (`doc_arxiv.tex:1898-1899`) for all $\omega_c > 0$ and $\beta > 0$. -/
theorem integrableOn_ohmicContinuousKernel {ξ ωc β t s : ℝ} (hωc : 0 < ωc) (hβ : 0 < β) :
    MeasureTheory.IntegrableOn
      (fun ω : ℝ =>
        (((ohmicSpectralDensity ξ ωc ω / Real.pi) *
          (Real.cosh (β * ω / 2) / Real.sinh (β * ω / 2)) * Real.cos (ω * (t - s)) : ℝ) : ℂ) -
        Complex.I * (((ohmicSpectralDensity ξ ωc ω / Real.pi) *
          Real.sin (ω * (t - s)) : ℝ) : ℂ))
      (Set.Ioi (0 : ℝ)) MeasureTheory.volume := by
  let f : ℝ → ℂ := fun ω =>
    (((ohmicSpectralDensity ξ ωc ω / Real.pi) *
      (Real.cosh (β * ω / 2) / Real.sinh (β * ω / 2)) * Real.cos (ω * (t - s)) : ℝ) : ℂ) -
    Complex.I * (((ohmicSpectralDensity ξ ωc ω / Real.pi) * Real.sin (ω * (t - s)) : ℝ) : ℂ)
  let g : ℝ → ℝ := fun ω => |ξ| * (ω * Real.exp (-ω / ωc)) + (|ξ| / β) * Real.exp (-ω / ωc)
  have h1 : MeasureTheory.IntegrableOn (fun ω : ℝ => ω * Real.exp (-ω / ωc))
      (Set.Ioi (0 : ℝ)) MeasureTheory.volume := by
    refine (integrableOn_rpow_mul_exp_neg_mul_rpow (s := (1 : ℝ)) (p := (1 : ℝ)) (b := 1 / ωc)
      (by norm_num) (by norm_num) (one_div_pos.mpr hωc)).congr_fun
      (fun ω _ => by simp only [Real.rpow_one]; ring_nf) measurableSet_Ioi
  have h2 : MeasureTheory.IntegrableOn (fun ω : ℝ => Real.exp (-ω / ωc))
      (Set.Ioi (0 : ℝ)) MeasureTheory.volume :=
    (integrableOn_exp_mul_Ioi (a := -(1 / ωc)) (neg_lt_zero.mpr (one_div_pos.mpr hωc)) 0).congr_fun
      (fun ω _ => by simp only; rw [show -(1 / ωc) * ω = -ω / ωc by ring]) measurableSet_Ioi
  have hg : MeasureTheory.IntegrableOn g (Set.Ioi (0 : ℝ)) MeasureTheory.volume :=
    (h1.const_mul |ξ|).add (h2.const_mul (|ξ| / β))
  have hf_meas : MeasureTheory.AEStronglyMeasurable f
      (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
    have hm_spec : Measurable (fun ω : ℝ => ohmicSpectralDensity ξ ωc ω / Real.pi) := by
      simp_rw [ohmicSpectralDensity_def]; fun_prop
    have hm_real : Measurable (fun ω : ℝ =>
        (ohmicSpectralDensity ξ ωc ω / Real.pi) *
          (Real.cosh (β * ω / 2) / Real.sinh (β * ω / 2)) * Real.cos (ω * (t - s))) :=
      (hm_spec.mul ((Real.continuous_cosh.measurable.comp
          ((measurable_id.const_mul β).div_const 2)).div
        (Real.continuous_sinh.measurable.comp
          ((measurable_id.const_mul β).div_const 2)))).mul
        (Real.continuous_cos.measurable.comp (measurable_id.mul_const (t - s)))
    have hm_imag : Measurable (fun ω : ℝ =>
        (ohmicSpectralDensity ξ ωc ω / Real.pi) * Real.sin (ω * (t - s))) :=
      hm_spec.mul (Real.continuous_sin.measurable.comp (measurable_id.mul_const (t - s)))
    exact ((Complex.continuous_ofReal.measurable.comp hm_real).sub
      ((Complex.continuous_ofReal.measurable.comp hm_imag).const_mul
        Complex.I)).aestronglyMeasurable
  refine MeasureTheory.Integrable.mono' hg hf_meas
    ((MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr
      (Filter.Eventually.of_forall fun ω hω => ?_))
  have hω_pos : 0 < ω := hω
  let u : ℝ := β * ω / 2
  have hu : 0 < u := by positivity
  have hsinh_pos : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu
  have hu_le_sinh : u ≤ Real.sinh u := Real.self_le_sinh_iff.mpr hu.le
  have hcosh_eq : Real.cosh u = Real.sinh u + Real.exp (-u) := by
    linarith [Real.cosh_sub_sinh u]
  have hcoth_nonneg : 0 ≤ Real.cosh u / Real.sinh u :=
    div_nonneg (by linarith [Real.exp_pos (-u)]) hsinh_pos.le
  have hcoth_le : Real.cosh u / Real.sinh u ≤ 1 + 1 / u := by
    rw [hcosh_eq, add_div, div_self hsinh_pos.ne']
    refine add_le_add le_rfl ?_
    calc Real.exp (-u) / Real.sinh u
        ≤ 1 / Real.sinh u :=
          div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu.le))
            hsinh_pos.le
      _ ≤ 1 / u := one_div_le_one_div_of_le hu hu_le_sinh
  have hω_coth : ω * (Real.cosh u / Real.sinh u) ≤ ω + 2 / β := by
    calc ω * (Real.cosh u / Real.sinh u)
        ≤ ω * (1 + 1 / u) := mul_le_mul_of_nonneg_left hcoth_le hω_pos.le
      _ = ω + 2 / β := by dsimp [u]; field_simp [hω_pos.ne', hβ.ne']
  have hspec : ohmicSpectralDensity ξ ωc ω / Real.pi = (ξ / 2) * (ω * Real.exp (-ω / ωc)) := by
    rw [ohmicSpectralDensity_def]; field_simp [Real.pi_ne_zero]
  have hR_le : |(ohmicSpectralDensity ξ ωc ω / Real.pi) * (Real.cosh u / Real.sinh u) *
      Real.cos (ω * (t - s))| ≤ |ξ / 2| * (ω + 2 / β) * Real.exp (-ω / ωc) := by
    rw [hspec, abs_mul, abs_mul]
    calc |ξ / 2 * (ω * Real.exp (-ω / ωc))| * |Real.cosh u / Real.sinh u| *
          |Real.cos (ω * (t - s))|
        ≤ |ξ / 2 * (ω * Real.exp (-ω / ωc))| * |Real.cosh u / Real.sinh u| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
      _ = |ξ / 2| * (ω * (Real.cosh u / Real.sinh u)) * Real.exp (-ω / ωc) := by
          rw [mul_one, abs_mul, abs_mul, abs_of_pos hω_pos, abs_of_pos (Real.exp_pos _),
            abs_of_nonneg hcoth_nonneg]
          ring
      _ ≤ |ξ / 2| * (ω + 2 / β) * Real.exp (-ω / ωc) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hω_coth (abs_nonneg _))
            (Real.exp_pos _).le
  have hI_le : |(ohmicSpectralDensity ξ ωc ω / Real.pi) * Real.sin (ω * (t - s))| ≤
      |ξ / 2| * ω * Real.exp (-ω / ωc) := by
    rw [hspec, abs_mul]
    calc |ξ / 2 * (ω * Real.exp (-ω / ωc))| * |Real.sin (ω * (t - s))|
        ≤ |ξ / 2 * (ω * Real.exp (-ω / ωc))| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
      _ = |ξ / 2| * ω * Real.exp (-ω / ωc) := by
          rw [mul_one, abs_mul, abs_mul, abs_of_pos hω_pos, abs_of_pos (Real.exp_pos _)]; ring
  calc ‖f ω‖
      ≤ ‖(((ohmicSpectralDensity ξ ωc ω / Real.pi) * (Real.cosh u / Real.sinh u) *
          Real.cos (ω * (t - s)) : ℝ) : ℂ)‖ +
        ‖Complex.I * (((ohmicSpectralDensity ξ ωc ω / Real.pi) *
          Real.sin (ω * (t - s)) : ℝ) : ℂ)‖ := norm_sub_le _ _
    _ = |(ohmicSpectralDensity ξ ωc ω / Real.pi) * (Real.cosh u / Real.sinh u) *
          Real.cos (ω * (t - s))| +
        |(ohmicSpectralDensity ξ ωc ω / Real.pi) * Real.sin (ω * (t - s))| := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ |ξ / 2| * (ω + 2 / β) * Real.exp (-ω / ωc) + |ξ / 2| * ω * Real.exp (-ω / ωc) :=
        add_le_add hR_le hI_le
    _ = g ω := by
        have hhalf : |ξ / 2| = |ξ| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        dsimp [g]; rw [hhalf]; ring

/-- Vanishing imaginary part of the diagonal continuous Ohmic kernel
$\mathrm{Im}\,\alpha(t, t) = 0$. -/
theorem ohmicContinuousKernel_diag_im (ξ ωc β t : ℝ) :
    (ohmicContinuousKernel ξ ωc β t t).im = 0 :=
  Complex.conj_eq_iff_im.mp (ohmicContinuousKernel_conj_symm ξ ωc β t t)

/-- Discretized Ohmic bath frequency
$\omega_l = -\omega_c \ln\left[1 - \frac{l + 1}{L}(1 - e^{-\omega_{\max}/\omega_c})\right]$
for $l \in \mathrm{Fin}\,L$. -/
noncomputable def ohmicModeFreq (ωc ωmax : ℝ) (L : ℕ) (l : Fin L) : ℝ :=
  -ωc * Real.log (1 - ((l.val + 1 : ℝ) / (L : ℝ)) * (1 - Real.exp (-ωmax / ωc)))

@[simp] theorem ohmicModeFreq_def (ωc ωmax : ℝ) (L : ℕ) (l : Fin L) :
    ohmicModeFreq ωc ωmax L l =
      -ωc * Real.log (1 - ((l.val + 1 : ℝ) / (L : ℝ)) * (1 - Real.exp (-ωmax / ωc))) := rfl

/-- Discretized Ohmic bath coupling strength
$c_l = \omega_l \sqrt{\frac{\xi \omega_c}{L}(1 - e^{-\omega_{\max}/\omega_c})}$. -/
noncomputable def ohmicModeCoupling (ξ ωc ωmax : ℝ) (L : ℕ) (l : Fin L) : ℝ :=
  ohmicModeFreq ωc ωmax L l *
    Real.sqrt ((ξ * ωc / (L : ℝ)) * (1 - Real.exp (-ωmax / ωc)))

@[simp] theorem ohmicModeCoupling_def (ξ ωc ωmax : ℝ) (L : ℕ) (l : Fin L) :
    ohmicModeCoupling ξ ωc ωmax L l =
      ohmicModeFreq ωc ωmax L l *
        Real.sqrt ((ξ * ωc / (L : ℝ)) * (1 - Real.exp (-ωmax / ωc))) := rfl

/-- $L$-mode discretized Ohmic bath correlation kernel
$\alpha_L(t, s) = \sum_{l=1}^L \frac{c_l^2}{2\omega_l}
\left(\coth\left(\frac{\beta\omega_l}{2}\right)\cos(\omega_l(t - s)) -
\mathrm{i}\sin(\omega_l(t - s))\right)$. -/
noncomputable def ohmicDiscreteKernel (ξ ωc β ωmax : ℝ) (L : ℕ) (t s : ℝ) : ℂ :=
  ∑ l : Fin L,
    let ω := ohmicModeFreq ωc ωmax L l
    let c := ohmicModeCoupling ξ ωc ωmax L l
    (((c ^ 2 / (2 * ω)) *
      (Real.cosh (β * ω / 2) / Real.sinh (β * ω / 2)) *
      Real.cos (ω * (t - s)) : ℝ) : ℂ) -
    Complex.I * (((c ^ 2 / (2 * ω)) * Real.sin (ω * (t - s)) : ℝ) : ℂ)

@[simp] theorem ohmicDiscreteKernel_def (ξ ωc β ωmax : ℝ) (L : ℕ) (t s : ℝ) :
    ohmicDiscreteKernel ξ ωc β ωmax L t s =
      ∑ l : Fin L,
        let ω := ohmicModeFreq ωc ωmax L l
        let c := ohmicModeCoupling ξ ωc ωmax L l
        (((c ^ 2 / (2 * ω)) *
          (Real.cosh (β * ω / 2) / Real.sinh (β * ω / 2)) *
          Real.cos (ω * (t - s)) : ℝ) : ℂ) -
        Complex.I * (((c ^ 2 / (2 * ω)) * Real.sin (ω * (t - s)) : ℝ) : ℂ) := rfl

private lemma one_sub_exp_neg_div_pos_and_lt_one {ωc ωmax : ℝ} (hωc : 0 < ωc) (hωmax : 0 < ωmax) :
    0 < 1 - Real.exp (-ωmax / ωc) ∧ 1 - Real.exp (-ωmax / ωc) < 1 :=
  ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hωmax) hωc)),
    sub_lt_self 1 (Real.exp_pos _)⟩

/-- Positivity of every discretized Ohmic mode frequency $\omega_l > 0$ for
$\omega_c, \omega_{\max} > 0$ and $L \ge 1$. -/
theorem ohmicModeFreq_pos {ωc ωmax : ℝ} (hωc : 0 < ωc) (hωmax : 0 < ωmax)
    {L : ℕ} (l : Fin L) : 0 < ohmicModeFreq ωc ωmax L l := by
  rw [ohmicModeFreq_def]
  obtain ⟨ha_pos, ha_lt⟩ := one_sub_exp_neg_div_pos_and_lt_one hωc hωmax
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt l.isLt)
  have hr_pos : 0 < ((l.val + 1 : ℝ) / (L : ℝ)) := by positivity
  have hr_le : ((l.val + 1 : ℝ) / (L : ℝ)) ≤ 1 := by
    rw [div_le_one hL_pos]; exact_mod_cast Nat.succ_le_of_lt l.isLt
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos hωc) (Real.log_neg
    (sub_pos.mpr ((mul_le_of_le_one_left ha_pos.le hr_le).trans_lt ha_lt))
    (sub_lt_self 1 (mul_pos hr_pos ha_pos)))

/-- Positivity of every discretized Ohmic coupling constant $c_l > 0$ for
$\xi, \omega_c, \omega_{\max} > 0$ and $L \ge 1$. -/
theorem ohmicModeCoupling_pos {ξ ωc ωmax : ℝ} (hξ : 0 < ξ) (hωc : 0 < ωc) (hωmax : 0 < ωmax)
    {L : ℕ} (l : Fin L) : 0 < ohmicModeCoupling ξ ωc ωmax L l := by
  rw [ohmicModeCoupling_def]
  have hω := ohmicModeFreq_pos hωc hωmax l
  obtain ⟨ha_pos, _⟩ := one_sub_exp_neg_div_pos_and_lt_one hωc hωmax
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt l.isLt)
  exact mul_pos hω (Real.sqrt_pos.mpr (by positivity))

/-- Algebraic simplification $\frac{c_l^2}{2\omega_l} =
\frac{\xi \omega_c \omega_l}{2 L}(1 - e^{-\omega_{\max}/\omega_c})$ for $\xi \ge 0$,
$\omega_c, \omega_{\max} > 0$. -/
theorem ohmicModeCoupling_sq_div_two_freq {ξ ωc ωmax : ℝ} (hξ : 0 ≤ ξ) (hωc : 0 < ωc)
    (hωmax : 0 < ωmax) {L : ℕ} (l : Fin L) :
    ohmicModeCoupling ξ ωc ωmax L l ^ 2 / (2 * ohmicModeFreq ωc ωmax L l) =
      (ξ * ωc * ohmicModeFreq ωc ωmax L l / (2 * (L : ℝ))) * (1 - Real.exp (-ωmax / ωc)) := by
  have hω_ne : ohmicModeFreq ωc ωmax L l ≠ 0 := (ohmicModeFreq_pos hωc hωmax l).ne'
  obtain ⟨ha_pos, _⟩ := one_sub_exp_neg_div_pos_and_lt_one hωc hωmax
  rw [ohmicModeCoupling_def, mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hω_ne]

/-- Quadrature normalization identity $\sum_{l=1}^L (c_l / \omega_l)^2 =
\xi \omega_c (1 - e^{-\omega_{\max}/\omega_c})$. -/
theorem sum_ohmicModeCoupling_div_freq_sq {ξ ωc ωmax : ℝ} (hξ : 0 ≤ ξ) (hωc : 0 < ωc)
    (hωmax : 0 < ωmax) {L : ℕ} (hL : 1 ≤ L) :
    ∑ l : Fin L, (ohmicModeCoupling ξ ωc ωmax L l / ohmicModeFreq ωc ωmax L l) ^ 2 =
      ξ * ωc * (1 - Real.exp (-ωmax / ωc)) := by
  obtain ⟨ha_pos, _⟩ := one_sub_exp_neg_div_pos_and_lt_one hωc hωmax
  have hterm : ∀ l : Fin L, (ohmicModeCoupling ξ ωc ωmax L l / ohmicModeFreq ωc ωmax L l) ^ 2 =
      (ξ * ωc / (L : ℝ)) * (1 - Real.exp (-ωmax / ωc)) := fun l => by
    rw [ohmicModeCoupling_def, mul_div_cancel_left₀ _ (ohmicModeFreq_pos hωc hωmax l).ne',
      Real.sq_sqrt (by positivity)]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hL_ne]

/-- Hermitian conjugate symmetry $\alpha_L(t, s)^* = \alpha_L(s, t)$ of the $L$-mode discretized
Ohmic bath correlation kernel. -/
theorem ohmicDiscreteKernel_conj_symm (ξ ωc β ωmax : ℝ) (L : ℕ) (t s : ℝ) :
    starRingEnd ℂ (ohmicDiscreteKernel ξ ωc β ωmax L t s) =
      ohmicDiscreteKernel ξ ωc β ωmax L s t := by
  simp only [ohmicDiscreteKernel_def, map_sum, map_sub, map_mul, Complex.conj_ofReal,
    Complex.conj_I]
  refine Finset.sum_congr rfl fun l _ => ?_
  obtain ⟨hcos, hsin⟩ := trig_conj_symm_aux (ohmicModeFreq ωc ωmax L l) t s
  rw [hcos, hsin]; push_cast; ring

/-- Vanishing imaginary part of the diagonal discrete Ohmic kernel
$\mathrm{Im}\,\alpha_{\mathrm{disc}}(t, t) = 0$. -/
theorem ohmicDiscreteKernel_diag_im (ξ ωc β ωmax : ℝ) (L : ℕ) (t : ℝ) :
    (ohmicDiscreteKernel ξ ωc β ωmax L t t).im = 0 := by
  simp only [ohmicDiscreteKernel_def, sub_self, mul_zero, Real.sin_zero, Complex.ofReal_zero,
    sub_zero, Complex.im_sum, Complex.ofReal_im, Finset.sum_const_zero]

/-- Initial spin-up state $|\psi_0\rangle = (1, 0)^\top$ for Examples `\ref{ex:ohmic}` and
`\ref{ex:xi_sensitivity}`. -/
def ohmicExampleInitialState : Fin 2 → ℂ := fun i => if i = 0 then 1 else 0

/-- Unit normalization of the initial state $|\psi_0\rangle = (1, 0)^\top$ for the Ohmic
examples. -/
theorem ohmicExampleInitialState_normSq : ∑ i : Fin 2, ‖ohmicExampleInitialState i‖ ^ 2 = 1 := by
  simp [ohmicExampleInitialState, Fin.sum_univ_two]

/-- Parameter instantiation for Example `\ref{ex:ohmic}` and Example `\ref{ex:xi_sensitivity}`
($L = 400$ modes, $\omega_c = 2.5\Delta$, $\omega_{\max} = 4\omega_c$, $\xi > 0$). -/
theorem ohmicExample_modes_pos {Δ ξ : ℝ} (hΔ : 0 < Δ) (hξ : 0 < ξ) (l : Fin 400) :
    0 < ohmicModeFreq (2.5 * Δ) (4 * (2.5 * Δ)) 400 l ∧
    0 < ohmicModeCoupling ξ (2.5 * Δ) (4 * (2.5 * Δ)) 400 l :=
  ⟨ohmicModeFreq_pos (by positivity) (by positivity) l,
    ohmicModeCoupling_pos hξ (by positivity) (by positivity) l⟩

/-- Hermitian conjugate symmetry of the 400-mode discretized Ohmic bath kernel in Example
`\ref{ex:ohmic}`. -/
theorem ohmicExample_kernel_conj_symm (Δ ξ β t s : ℝ) :
    starRingEnd ℂ (ohmicDiscreteKernel ξ (2.5 * Δ) β (4 * (2.5 * Δ)) 400 t s) =
      ohmicDiscreteKernel ξ (2.5 * Δ) β (4 * (2.5 * Δ)) 400 s t :=
  ohmicDiscreteKernel_conj_symm ξ (2.5 * Δ) β (4 * (2.5 * Δ)) 400 t s

/-! ### Section 5.2: Multi-Level Tight-Binding Model -/

/-- Nearest-neighbor tight-binding system Hamiltonian
$H = \sum_{i=1}^{d-1} (|i\rangle\langle i + 1| + |i + 1\rangle\langle i|)$ on $\mathbb{C}^d$. -/
def tightBindingHamiltonian (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0

@[simp] theorem tightBindingHamiltonian_apply (d : ℕ) (i j : Fin d) :
    tightBindingHamiltonian d i j =
      if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0 := rfl

private lemma single_pair_apply {d : ℕ} (k : Fin (d - 1)) (i j : Fin d) :
    (Matrix.single (⟨k.val, Nat.lt_of_lt_pred k.isLt⟩ : Fin d)
        (⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ : Fin d) (1 : ℂ) +
      Matrix.single (⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ : Fin d)
        (⟨k.val, Nat.lt_of_lt_pred k.isLt⟩ : Fin d) (1 : ℂ)) i j =
      if (k.val = i.val ∧ k.val + 1 = j.val) ∨ (k.val + 1 = i.val ∧ k.val = j.val)
      then 1 else 0 := by
  simp only [Matrix.add_apply, Matrix.single_apply, Fin.ext_iff]
  by_cases h1 : k.val = i.val ∧ k.val + 1 = j.val
  · have h2 : ¬(k.val + 1 = i.val ∧ k.val = j.val) := by omega
    simp [h1]
  · by_cases h2 : k.val + 1 = i.val ∧ k.val = j.val <;> simp [h1, h2]

private lemma single_pair_sum_eq_one {d : ℕ} {a b : Fin d} (hab : a.val + 1 = b.val) :
    (∑ k : Fin (d - 1),
      (if (k.val = a.val ∧ k.val + 1 = b.val) ∨ (k.val + 1 = a.val ∧ k.val = b.val)
       then (1 : ℂ) else 0)) = 1 := by
  rw [Finset.sum_eq_single ⟨a.val, Nat.lt_sub_of_add_lt (hab ▸ b.isLt)⟩]
  · simp [hab]
  · intro k _ hk; have hk_ne : k.val ≠ a.val := fun h => hk (Fin.ext h)
    split_ifs with h <;> [rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega; rfl]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- Equivalence between `tightBindingHamiltonian d` and the sum of nearest-neighbor outer
products $\sum_{k=0}^{d-2} (|k\rangle\langle k + 1| + |k + 1\rangle\langle k|)$. -/
theorem tightBindingHamiltonian_eq_sum (d : ℕ) :
    tightBindingHamiltonian d =
      ∑ k : Fin (d - 1),
        (Matrix.single (⟨k.val, Nat.lt_of_lt_pred k.isLt⟩ : Fin d)
          (⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ : Fin d) 1 +
         Matrix.single (⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ : Fin d)
          (⟨k.val, Nat.lt_of_lt_pred k.isLt⟩ : Fin d) 1) := by
  ext i j; rw [tightBindingHamiltonian_apply, Matrix.sum_apply]; simp_rw [single_pair_apply]
  rcases eq_or_ne (i.val + 1) j.val with hij | hij
  · simp only [hij, true_or, ↓reduceIte]; exact (single_pair_sum_eq_one hij).symm
  · rcases eq_or_ne (j.val + 1) i.val with hji | hji
    · simp only [hji, or_true, ↓reduceIte]
      have h := single_pair_sum_eq_one hji
      simp only [or_comm, and_comm] at h ⊢; exact h.symm
    · simp only [hij, hji, or_self, ↓reduceIte]
      refine (Finset.sum_eq_zero fun k _ => ?_).symm
      split_ifs with h
      · exfalso; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact hij (h1 ▸ h2); exact hji (h2 ▸ h1)]
      · rfl

/-- Hermiticity of the multi-level tight-binding Hamiltonian. -/
theorem tightBindingHamiltonian_isHermitian (d : ℕ) : (tightBindingHamiltonian d).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, tightBindingHamiltonian_apply]
  by_cases h1 : i.val + 1 = j.val <;> by_cases h2 : j.val + 1 = i.val <;> simp [h1, h2]

/-- Linear diagonal system--bath coupling operator
$L = \mathrm{diag}\left(-1, -1 + \frac{2}{d - 1}, \dots, 1\right)$. -/
noncomputable def linearDiagonalCoupling (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal fun i : Fin d => ((-1 + 2 * (i.val : ℝ) / ((d - 1 : ℕ) : ℝ) : ℝ) : ℂ)

@[simp] theorem linearDiagonalCoupling_apply (d : ℕ) (i j : Fin d) :
    linearDiagonalCoupling d i j =
      if i = j then ((-1 + 2 * (i.val : ℝ) / ((d - 1 : ℕ) : ℝ) : ℝ) : ℂ) else 0 := by
  simp [linearDiagonalCoupling, Matrix.diagonal_apply]

/-- Hermiticity of the linear diagonal coupling operator `linearDiagonalCoupling d`. -/
theorem linearDiagonalCoupling_isHermitian (d : ℕ) : (linearDiagonalCoupling d).IsHermitian :=
  Matrix.isHermitian_diagonal_iff.mpr fun _ => Complex.conj_ofReal _

/-- First diagonal entry $L_{0,0} = -1$ of `linearDiagonalCoupling d` for $d \ge 2$. -/
theorem linearDiagonalCoupling_zero {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    linearDiagonalCoupling d 0 0 = -1 := by
  have hd1 : ((d - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [linearDiagonalCoupling_apply, ↓reduceIte]
  rw [show (-1 + 2 * ((0 : Fin d).val : ℝ) / ((d - 1 : ℕ) : ℝ)) = -1 by
    field_simp [hd1]; simp]
  simp

/-- Last diagonal entry $L_{d-1, d-1} = 1$ of `linearDiagonalCoupling d` for $d \ge 2$. -/
theorem linearDiagonalCoupling_last {d : ℕ} (hd : 2 ≤ d) :
    let last : Fin d := ⟨d - 1, Nat.sub_lt (by omega) one_pos⟩
    linearDiagonalCoupling d last last = 1 := by
  intro last; simp only [linearDiagonalCoupling_apply, ↓reduceIte, last]
  have hd1 : ((d - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show (-1 + 2 * ((d - 1 : ℕ) : ℝ) / ((d - 1 : ℕ) : ℝ)) = 1 by field_simp [hd1]; ring]; norm_num

/-- Tracelessness $\mathrm{Tr}(L) = 0$ of `linearDiagonalCoupling d` for $d \ge 2$. -/
theorem trace_linearDiagonalCoupling {d : ℕ} (hd : 2 ≤ d) :
    Matrix.trace (linearDiagonalCoupling d) = 0 := by
  simp only [Matrix.trace, Matrix.diag, linearDiagonalCoupling_apply, ↓reduceIte]
  rw [← Complex.ofReal_sum, Complex.ofReal_eq_zero,
    Fin.sum_univ_eq_sum_range (fun k : ℕ => -1 + 2 * (k : ℝ) / ((d - 1 : ℕ) : ℝ))]
  have hsum : ∑ i ∈ Finset.range d, (-1 + 2 * (i : ℝ) / ((d - 1 : ℕ) : ℝ)) =
      -(d : ℝ) + 2 / ((d - 1 : ℕ) : ℝ) * ∑ i ∈ Finset.range d, (i : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.mul_sum]
    exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun i _ => by ring)
  have hgauss : ∑ i ∈ Finset.range d, (i : ℝ) = (d : ℝ) * ((d - 1 : ℕ) : ℝ) / 2 := by
    have hcast : ((2 * ∑ i ∈ Finset.range d, i : ℕ) : ℝ) = ((d * (d - 1) : ℕ) : ℝ) := by
      exact_mod_cast (by simpa [mul_comm] using Finset.sum_range_id_mul_two d :
        2 * ∑ i ∈ Finset.range d, i = d * (d - 1))
    push_cast at hcast; rw [Nat.cast_sub (by omega), Nat.cast_one] at hcast ⊢; linarith
  have hd1 : ((d - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hsum, hgauss]; field_simp [hd1]; ring

/-- Localized initial density matrix $\rho_s(0) = |1\rangle\langle 1|$ (index `0` in `Fin d`). -/
def localizedInitialState (d : ℕ) [NeZero d] : Matrix (Fin d) (Fin d) ℂ := Matrix.single 0 0 1

/-- Symmetric mixed initial density matrix
$\rho_s(0) = \frac{1}{2}(|1\rangle\langle 1| + |d\rangle\langle d|)$. -/
noncomputable def symmetricMixedInitialState (d : ℕ) [NeZero d] : Matrix (Fin d) (Fin d) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (Matrix.single 0 0 1 +
    Matrix.single ⟨d - 1, Nat.sub_lt (NeZero.pos d) one_pos⟩
      ⟨d - 1, Nat.sub_lt (NeZero.pos d) one_pos⟩ 1)

/-- Level population $P_i(t) = \langle i | \rho_s(t) | i \rangle$ in the computational basis. -/
def levelPopulation {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (i : Fin d) : ℂ := ρ i i

@[simp] theorem levelPopulation_def {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (i : Fin d) :
    levelPopulation ρ i = ρ i i := rfl

/-- Trace expression $P_i(t) = \mathrm{Tr}(\rho_s(t) |i\rangle\langle i|)$ for the $i$-th level
population. -/
theorem levelPopulation_eq_trace {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (i : Fin d) :
    levelPopulation ρ i = Matrix.trace (ρ * Matrix.single i i 1) := by
  simp only [levelPopulation, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single i (fun _ _ hj => by simp [hj.symm])
    (fun hi => absurd (Finset.mem_univ i) hi)]; simp

private lemma isHermitian_diagSingle {d : ℕ} (a : Fin d) :
    (Matrix.single a a (1 : ℂ)).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, Matrix.single_apply]
  by_cases hi : a = i <;> by_cases hj : a = j <;> simp [hi, hj]

private lemma posSemidef_diagSingle {d : ℕ} (a : Fin d) :
    (Matrix.single a a (1 : ℂ)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_diagSingle a) fun x => ?_
  have h : star x ⬝ᵥ (Matrix.single a a (1 : ℂ)).mulVec x = star (x a) * x a := by
    simp only [dotProduct, Matrix.mulVec, Matrix.single_apply, Pi.star_apply]
    rw [Finset.sum_eq_single a]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · exact fun ha => absurd (Finset.mem_univ a) ha
  rw [h]
  exact star_mul_self_nonneg _

/-- Hermiticity of the localized initial state $|1\rangle\langle 1|$. -/
theorem localizedInitialState_isHermitian (d : ℕ) [NeZero d] :
    (localizedInitialState d).IsHermitian := isHermitian_diagSingle 0

@[simp] theorem trace_localizedInitialState (d : ℕ) [NeZero d] :
    Matrix.trace (localizedInitialState d) = 1 := by
  simp [localizedInitialState, Matrix.trace, Matrix.diag, Matrix.single_apply]

/-- Density-matrix validity (`Matrix.IsDensityMatrix`) of `localizedInitialState d`. -/
theorem localizedInitialState_isDensityMatrix (d : ℕ) [NeZero d] :
    (localizedInitialState d).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr ⟨posSemidef_diagSingle 0, trace_localizedInitialState d⟩

/-- Hermiticity of the symmetric mixed initial state
$\frac{1}{2}(|1\rangle\langle 1| + |d\rangle\langle d|)$. -/
theorem symmetricMixedInitialState_isHermitian (d : ℕ) [NeZero d] :
    (symmetricMixedInitialState d).IsHermitian :=
  ((isHermitian_diagSingle 0).add (isHermitian_diagSingle _)).smul
    (by norm_num : star ((1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ))

@[simp] theorem trace_symmetricMixedInitialState (d : ℕ) [NeZero d] :
    Matrix.trace (symmetricMixedInitialState d) = 1 := by
  rw [symmetricMixedInitialState, Matrix.trace_smul, Matrix.trace_add]
  simp only [Matrix.trace, Matrix.diag, Matrix.single_apply, smul_eq_mul]; norm_num

/-- Density-matrix validity (`Matrix.IsDensityMatrix`) of `symmetricMixedInitialState d`. -/
theorem symmetricMixedInitialState_isDensityMatrix (d : ℕ) [NeZero d] :
    (symmetricMixedInitialState d).IsDensityMatrix := by
  refine Matrix.isDensityMatrix_iff.mpr ⟨?_, trace_symmetricMixedInitialState d⟩
  let last : Fin d := ⟨d - 1, Nat.sub_lt (NeZero.pos d) one_pos⟩
  have hsmul : symmetricMixedInitialState d =
      (1 / 2 : ℝ) •
        (Matrix.single (0 : Fin d) 0 (1 : ℂ) + Matrix.single last last (1 : ℂ)) := by
    ext i j
    simp [symmetricMixedInitialState, last, Complex.real_smul, mul_add]
  rw [hsmul]
  exact ((posSemidef_diagSingle 0).add (posSemidef_diagSingle last)).smul (by norm_num)

/-- Initial level populations for the localized initial state $|1\rangle\langle 1|$. -/
theorem levelPopulation_localizedInitialState (d : ℕ) [NeZero d] (i : Fin d) :
    levelPopulation (localizedInitialState d) i = if i = 0 then 1 else 0 := by
  simp [levelPopulation, localizedInitialState, Matrix.single_apply, eq_comm]

/-- Initial level populations for the symmetric mixed initial state
$\frac{1}{2}(|1\rangle\langle 1| + |d\rangle\langle d|)$. -/
theorem levelPopulation_symmetricMixedInitialState {d : ℕ} [NeZero d] (hd : 2 ≤ d) (i : Fin d) :
    levelPopulation (symmetricMixedInitialState d) i =
      if i.val = 0 ∨ i.val = d - 1 then (1 / 2 : ℂ) else 0 := by
  simp only [levelPopulation, symmetricMixedInitialState, Matrix.smul_apply, Matrix.add_apply,
    Matrix.single_apply, smul_eq_mul, Fin.ext_iff, Fin.val_zero]
  by_cases h0 : i.val = 0
  · have hne : ¬(d - 1 = 0) := by omega
    simp [h0, hne]
  · by_cases hd1 : i.val = d - 1
    · have hne : ¬(0 = d - 1) := by omega
      simp [hd1, hne, eq_comm]
    · simp [h0, hd1, eq_comm]

/-- Instantiation of Example `\ref{ex:multilevel}` ($d = 11$, $\omega_c = 2.5$, $\xi = 0.2$,
$\beta = 1$): Hermiticity of $H$ and $L$, unit trace of both initial states, initial level
populations, and positivity of the 400-mode Ohmic bath frequencies and couplings. -/
theorem multilevelExample_properties :
    (tightBindingHamiltonian 11).IsHermitian ∧ (linearDiagonalCoupling 11).IsHermitian ∧
    Matrix.trace (linearDiagonalCoupling 11) = 0 ∧ Matrix.trace (localizedInitialState 11) = 1 ∧
    Matrix.trace (symmetricMixedInitialState 11) = 1 ∧
    levelPopulation (localizedInitialState 11) 0 = 1 ∧
    levelPopulation (symmetricMixedInitialState 11) 0 = (1 / 2 : ℂ) ∧
    levelPopulation (symmetricMixedInitialState 11) 10 = (1 / 2 : ℂ) ∧
    (∀ l : Fin 400, 0 < ohmicModeFreq 2.5 (4 * 2.5) 400 l ∧
      0 < ohmicModeCoupling 0.2 2.5 (4 * 2.5) 400 l) :=
  ⟨tightBindingHamiltonian_isHermitian 11, linearDiagonalCoupling_isHermitian 11,
    trace_linearDiagonalCoupling (by omega), trace_localizedInitialState 11,
    trace_symmetricMixedInitialState 11,
    by simp [levelPopulation, localizedInitialState],
    by rw [levelPopulation_symmetricMixedInitialState (by omega)]; norm_num,
    by rw [levelPopulation_symmetricMixedInitialState (by omega)]; norm_num,
    fun l => ⟨ohmicModeFreq_pos (by norm_num) (by norm_num) l,
      ohmicModeCoupling_pos (by norm_num) (by norm_num) (by norm_num) l⟩⟩

end Papers.arxiv_2607_25427
