module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingcheng Hu, Zhaoxiang Li,
   "CARE-SAV: A Conditioning-Aware Random-Feature Framework for Energy-Stable Simulation of
   Gradient Flows", arXiv:2608.25300 (v1), https://arxiv.org/abs/2608.25300v1. Original paper
   Copyright © 2026 Bingcheng Hu, Zhaoxiang Li, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialIntegrator.AugmentedMatrix
public import Papers.arxiv_2608_25300.CAREProjection
public import Papers.arxiv_2608_25300.CARESAVStability
public import Papers.arxiv_2608_25300.GaussianDensity
public import Papers.arxiv_2608_25300.SpatialConsistency

import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Spectral ETDRK4 Reference Solver, Conditioning Summary, and Periodic Gaussian CARE-SAV Pipeline

This module formalizes the unified conditioning theorem for the CARE-SAV formulation, the
Kassam--Trefethen Fourier pseudospectral fourth-order exponential time-differencing Runge--Kutta
(ETDRK4) reference-solution generator with Orszag two-thirds dealiasing and benchmark linear
Fourier symbols, and a non-degenerate periodic Gaussian random-feature CARE-SAV end-to-end
pipeline witness on a periodic torus.

## Main declarations

- **Unified CARE-SAV conditioning summary**:
  `conditioning_of_careSAV_formulation`, `conditioning_of_careSAV_singularValues`.
- **Scalar $\varphi$-function quotients, origin limits, and mode-by-mode ETDRK4 coefficients**:
  `phiSeries_one_zero`, `phiSeries_two_zero`, `phiSeries_three_zero`,
  `phiSeries_one_eq_div`, `phiSeries_two_eq_div`, `phiSeries_three_eq_div`,
  `phiSeries_one_real_eq_div`, `phiSeries_two_real_eq_div`, `phiSeries_three_real_eq_div`,
  `phiSeries_one_complex_eq_div`, `phiSeries_two_complex_eq_div`,
  `phiSeries_three_complex_eq_div`, `etdrk4ModeE`, `etdrk4ModeE2`, `etdrk4ModeQ`, `etdrk4ModeF1`,
  `etdrk4ModeF2`, `etdrk4ModeF3`.
- **Pseudospectral nonlinearity, Orszag two-thirds dealiasing, and diagonal ETDRK4 equivalence**:
  `pseudospectralNonlin`, `twoThirdsDealiasMask`, `twoThirdsDealias`, `twoThirdsDealias_idem`,
  `norm_twoThirdsDealias_le`, `sum_norm_sq_twoThirdsDealias_le`,
  `spectralETDRK4StageA`, `spectralETDRK4StageB`, `spectralETDRK4StageC`, `spectralETDRK4Step`,
  `spectralETDRK4Rollout`, `spectralETDRK4Step_eq_etdrk4Update`,
  `spectralETDRK4Step_zero_symbol`, `spectralETDRK4Step_const_forcing`,
  `spectralETDRK4Step_quadratic_forcing`, `spectralETDRK4ComplexStep`,
  `spectralETDRK4ComplexStep_ofReal`.
- **Benchmark PDE Fourier linear symbols**:
  `allenCahnSymbol`, `cahnHilliardSymbol`, `pfcSymbol`, `mbeSymbol`, `grainGrowthSymbol`,
  `allenCahnSymbol_nonpos`, `cahnHilliardSymbol_nonpos`, `pfcSymbol_nonpos_of_nonneg`,
  `pfcSymbol_preferred_shell`, `pfcSymbol_neg_half_unstable`, `mbeSymbol_nonpos_of_high_freq`,
  `mbeSymbol_one_one`, `grainGrowthSymbol_nonpos`.
- **Non-degenerate periodic Gaussian CARE-SAV end-to-end pipeline**:
  `periodizedGaussian1D_two_zero_half_gt_one`, `periodizedGaussian1D_two_zero_half_one_lt_half`,
  `exists_periodicGaussian_careSAV_pipeline`.

## Source correspondence

- `CARE-SAV0824.tex` (`arXiv:2608.25300v1`):
  - Section 5.2 (`\label{prop:Conditioning of the CARE-SAV formulation}`, and Appendix B
    `\label{sec:pf:prop:conditioning}`, lines 727--747 and 1331--1346):
    `conditioning_of_careSAV_formulation`, `conditioning_of_careSAV_singularValues`.
  - Section 6.1--6.5 (benchmark linear operators and Section 6.3 preferred-wavenumber linear
    instability for $r < 0$, lines 895--1186 and 1048):
    `allenCahnSymbol`, `cahnHilliardSymbol`, `pfcSymbol`, `pfcSymbol_preferred_shell`,
    `pfcSymbol_neg_half_unstable`, `mbeSymbol`, `mbeSymbol_one_one`, `grainGrowthSymbol`.
  - Appendix J (`\label{sec:data-generator}`, lines 1595--1662):
    `etdrk4ModeE`, `etdrk4ModeE2`, `etdrk4ModeQ`, `etdrk4ModeF1`, `etdrk4ModeF2`, `etdrk4ModeF3`,
    `pseudospectralNonlin`, `twoThirdsDealiasMask`, `twoThirdsDealias`, `twoThirdsDealias_idem`,
    `norm_twoThirdsDealias_le`, `spectralETDRK4Step`, `spectralETDRK4Step_eq_etdrk4Update`,
    `spectralETDRK4Step_zero_symbol`, `spectralETDRK4Step_const_forcing`,
    `spectralETDRK4Step_quadratic_forcing`, `spectralETDRK4ComplexStep`.
  - Sections 3--5 joint non-vacuity on periodic Gaussian random features:
    `exists_periodicGaussian_careSAV_pipeline`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix InnerProductSpace
open MeasureTheory

namespace Papers.arxiv_2608_25300

open NumericalAnalysis

/-! ### 1. Unified Conditioning of the CARE-SAV Formulation -/

section ConditioningSummary

open scoped Matrix.Norms.L2Operator

/-- Unified conditioning theorem for the CARE-SAV formulation: in exact arithmetic the CARE mass
matrix equals the identity and has spectral condition number `1`; any perturbed basis with
orthogonality defect `δ_Q < 1` yields a nonsingular mass matrix with spectral condition number at
most `(1 + δ_Q) / (1 - δ_Q)`; and for admissible reduced operators with positive time step, the
decoupled scalar coupling denominator is bounded below by `1`. -/
theorem conditioning_of_careSAV_formulation {X : Type*} {N M K : ℕ} [NeZero K]
    (Q : QuadratureRule X N) (φ : Fin M → X → ℝ)
    {P_K : Matrix (Fin M) (Fin K) ℝ} {Q_K : Matrix (Fin N) (Fin K) ℝ}
    {R_K : Matrix (Fin K) (Fin K) ℝ}
    (hlead : sqrtWeightMatrix Q * featureMatrix Q φ * P_K = Q_K * R_K)
    (hQ_K : Q_K.IsUnitaryCols) (hR_K : IsUnit R_K)
    (Ψ_tilde : Matrix (Fin N) (Fin K) ℝ)
    (hδ : ‖Ψ_tildeᵀ * weightMatrix Q * Ψ_tilde - 1‖ < 1)
    {L_K G_K : Matrix (Fin K) (Fin K) ℝ} (hAdm : IsAdmissibleCARESAVOperators L_K G_K)
    {dt : ℝ} (hdt : 0 < dt) (b : EuclideanSpace ℝ (Fin K)) :
    let Ψ := careBasisMatrix (featureMatrix Q φ) (careTransform P_K R_K)
    careMassMatrix Q Ψ = 1 ∧
      (careMassMatrix Q Ψ).l2CondNumber = 1 ∧
      IsUnit (Ψ_tildeᵀ * weightMatrix Q * Ψ_tilde) ∧
      (Ψ_tildeᵀ * weightMatrix Q * Ψ_tilde).l2CondNumber ≤
        (1 + ‖Ψ_tildeᵀ * weightMatrix Q * Ψ_tilde - 1‖) /
          (1 - ‖Ψ_tildeᵀ * weightMatrix Q * Ψ_tilde - 1‖) ∧
      1 ≤ careSAVScalarDenom L_K G_K dt b := by
  dsimp only
  have hmass := careMassMatrix_eq_one Q φ hlead hQ_K hR_K
  have hcond := l2CondNumber_careMassMatrix Q φ hlead hQ_K hR_K
  obtain ⟨hunit_tilde, hcond_tilde⟩ :=
    isUnit_and_l2CondNumber_perturbed_careMassMatrix_le Q Ψ_tilde hδ
  exact ⟨hmass, hcond, hunit_tilde, hcond_tilde, one_le_careSAVScalarDenom hAdm hdt b⟩

/-- Singular-value ratio refinement of `conditioning_of_careSAV_formulation`, expressing exact
and perturbed mass-matrix conditioning directly via `σ_max / σ_min` alongside the uniform scalar
denominator bound `1 ≤ D_n`. -/
theorem conditioning_of_careSAV_singularValues {X : Type*} {N M K : ℕ} [NeZero K]
    (Q : QuadratureRule X N) (φ : Fin M → X → ℝ)
    {P_K : Matrix (Fin M) (Fin K) ℝ} {Q_K : Matrix (Fin N) (Fin K) ℝ}
    {R_K : Matrix (Fin K) (Fin K) ℝ}
    (hlead : sqrtWeightMatrix Q * featureMatrix Q φ * P_K = Q_K * R_K)
    (hQ_K : Q_K.IsUnitaryCols) (hR_K : IsUnit R_K)
    (Ψ_tilde : Matrix (Fin N) (Fin K) ℝ)
    (hδ : ‖Ψ_tildeᵀ * weightMatrix Q * Ψ_tilde - 1‖ < 1)
    {L_K G_K : Matrix (Fin K) (Fin K) ℝ} (hAdm : IsAdmissibleCARESAVOperators L_K G_K)
    {dt : ℝ} (hdt : 0 < dt) (b : EuclideanSpace ℝ (Fin K)) :
    let Ψ := careBasisMatrix (featureMatrix Q φ) (careTransform P_K R_K)
    let M_exact := careMassMatrix Q Ψ
    let M_tilde := Ψ_tildeᵀ * weightMatrix Q * Ψ_tilde
    M_exact = 1 ∧
      (Matrix.toEuclideanLin M_exact).singularValues 0 /
        (Matrix.toEuclideanLin M_exact).singularValues (K - 1) = 1 ∧
      IsUnit M_tilde ∧
      (Matrix.toEuclideanLin M_tilde).singularValues 0 /
        (Matrix.toEuclideanLin M_tilde).singularValues (K - 1) ≤
          (1 + ‖M_tilde - 1‖) / (1 - ‖M_tilde - 1‖) ∧
      1 ≤ careSAVScalarDenom L_K G_K dt b := by
  dsimp only
  have hmass := careMassMatrix_eq_one Q φ hlead hQ_K hR_K
  obtain ⟨_, _, hsv_exact⟩ := careMassMatrix_l2CondNumber_and_singularValues Q hmass
  obtain ⟨hunit_tilde, hsv_tilde⟩ := singularValues_div_perturbed_careMassMatrix_le Q Ψ_tilde hδ
  exact ⟨hmass, hsv_exact, hunit_tilde, hsv_tilde, one_le_careSAVScalarDenom hAdm hdt b⟩

end ConditioningSummary

/-! ### 2. Kassam--Trefethen Fourier Pseudospectral ETDRK4 Data Generator -/

section SpectralETDRK4

/-! #### 2.1 Analytic $\varphi_1, \varphi_2, \varphi_3$ Origin Limits and Closed-Form Quotients -/

/-- Analytic origin evaluation `φ₁(0) = 1` in any characteristic-zero topological field. -/
theorem phiSeries_one_zero {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] [TopologicalSpace 𝕜] :
    phiSeries 1 (0 : 𝕜) = 1 := by rw [phiSeries_apply_zero_field]; norm_num

/-- Analytic origin evaluation `φ₂(0) = 1 / 2` in any characteristic-zero topological field. -/
theorem phiSeries_two_zero {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] [TopologicalSpace 𝕜] :
    phiSeries 2 (0 : 𝕜) = 1 / 2 := by rw [phiSeries_apply_zero_field]; norm_num [Nat.factorial]

/-- Analytic origin evaluation `φ₃(0) = 1 / 6` in any characteristic-zero topological field. -/
theorem phiSeries_three_zero {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] [TopologicalSpace 𝕜] :
    phiSeries 3 (0 : 𝕜) = 1 / 6 := by rw [phiSeries_apply_zero_field]; norm_num [Nat.factorial]

/-- Closed-form quotient representation `φ₁(z) = (exp z - 1) / z` for `z ≠ 0` in any complete
normed `ℚ`-field. -/
theorem phiSeries_one_eq_div {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℚ 𝕜] [CompleteSpace 𝕜]
    {z : 𝕜} (hz : z ≠ 0) :
    phiSeries 1 z = (NormedSpace.exp z - 1) / z := by
  rw [phiSeries_succ_eq_div 0 hz, phiSeries_zero]; simp

/-- Closed-form quotient representation `φ₂(z) = (exp z - 1 - z) / z^2` for `z ≠ 0` in any
complete normed `ℚ`-field. -/
theorem phiSeries_two_eq_div {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℚ 𝕜] [CompleteSpace 𝕜]
    {z : 𝕜} (hz : z ≠ 0) :
    phiSeries 2 z = (NormedSpace.exp z - 1 - z) / z ^ 2 := by
  rw [phiSeries_succ_eq_div 1 hz, phiSeries_one_eq_div hz,
    show ((1 : ℕ).factorial : 𝕜)⁻¹ = 1 by norm_num]
  field_simp [hz]

/-- Closed-form quotient representation `φ₃(z) = (exp z - 1 - z - z^2 / 2) / z^3` for `z ≠ 0` in
any complete normed `ℚ`-field. -/
theorem phiSeries_three_eq_div {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℚ 𝕜] [CompleteSpace 𝕜]
    {z : 𝕜} (hz : z ≠ 0) :
    phiSeries 3 z = (NormedSpace.exp z - 1 - z - z ^ 2 / 2) / z ^ 3 := by
  rw [phiSeries_succ_eq_div 2 hz, phiSeries_two_eq_div hz,
    show ((2 : ℕ).factorial : 𝕜)⁻¹ = 1 / 2 by norm_num [Nat.factorial]]
  field_simp [hz]

/-- Real closed-form quotient `φ₁(z) = (Real.exp z - 1) / z` for `z ≠ 0`. -/
theorem phiSeries_one_real_eq_div {z : ℝ} (hz : z ≠ 0) :
    phiSeries 1 z = (Real.exp z - 1) / z := by rw [phiSeries_one_eq_div hz, Real.exp_eq_exp_ℝ]

/-- Real closed-form quotient `φ₂(z) = (Real.exp z - 1 - z) / z^2` for `z ≠ 0`. -/
theorem phiSeries_two_real_eq_div {z : ℝ} (hz : z ≠ 0) :
    phiSeries 2 z = (Real.exp z - 1 - z) / z ^ 2 := by
  rw [phiSeries_two_eq_div hz, Real.exp_eq_exp_ℝ]

/-- Real closed-form quotient `φ₃(z) = (Real.exp z - 1 - z - z^2 / 2) / z^3` for `z ≠ 0`. -/
theorem phiSeries_three_real_eq_div {z : ℝ} (hz : z ≠ 0) :
    phiSeries 3 z = (Real.exp z - 1 - z - z ^ 2 / 2) / z ^ 3 := by
  rw [phiSeries_three_eq_div hz, Real.exp_eq_exp_ℝ]

/-- Complex closed-form quotient `φ₁(z) = (Complex.exp z - 1) / z` for `z ≠ 0`. -/
theorem phiSeries_one_complex_eq_div {z : ℂ} (hz : z ≠ 0) :
    phiSeries 1 z = (Complex.exp z - 1) / z := by
  rw [phiSeries_one_eq_div hz, Complex.exp_eq_exp_ℂ]

/-- Complex closed-form quotient `φ₂(z) = (Complex.exp z - 1 - z) / z^2` for `z ≠ 0`. -/
theorem phiSeries_two_complex_eq_div {z : ℂ} (hz : z ≠ 0) :
    phiSeries 2 z = (Complex.exp z - 1 - z) / z ^ 2 := by
  rw [phiSeries_two_eq_div hz, Complex.exp_eq_exp_ℂ]

/-- Complex closed-form quotient `φ₃(z) = (Complex.exp z - 1 - z - z^2 / 2) / z^3` for `z ≠ 0`. -/
theorem phiSeries_three_complex_eq_div {z : ℂ} (hz : z ≠ 0) :
    phiSeries 3 z = (Complex.exp z - 1 - z - z ^ 2 / 2) / z ^ 3 := by
  rw [phiSeries_three_eq_div hz, Complex.exp_eq_exp_ℂ]

private lemma phiSeries_complex_ofReal (j : ℕ) (x : ℝ) :
    phiSeries j (x : ℂ) = ((phiSeries j x : ℝ) : ℂ) := by
  rw [phiSeries_eq_tsum ℂ, phiSeries_eq_tsum ℝ, Complex.ofReal_tsum]
  refine tsum_congr fun k ↦ ?_
  simp [smul_eq_mul]

/-! #### 2.2 Mode-by-Mode Scalar ETDRK4 Coefficients -/

/-- Full-step exponential amplification factor `E_k = exp(dt * lam k)` for Fourier mode `k`. -/
noncomputable def etdrk4ModeE {ι : Type*} (dt : ℝ) (lam : ι → ℝ) (k : ι) : ℝ :=
  Real.exp (dt * lam k)

/-- Definitional formula for `etdrk4ModeE`. -/
theorem etdrk4ModeE_def {ι : Type*} (dt : ℝ) (lam : ι → ℝ) (k : ι) :
    etdrk4ModeE dt lam k = Real.exp (dt * lam k) := rfl

/-- Half-step exponential amplification factor `E_{2,k} = exp(dt * lam k / 2)` for mode `k`. -/
noncomputable def etdrk4ModeE2 {ι : Type*} (dt : ℝ) (lam : ι → ℝ) (k : ι) : ℝ :=
  Real.exp (dt * lam k / 2)

/-- Definitional formula for `etdrk4ModeE2`. -/
theorem etdrk4ModeE2_def {ι : Type*} (dt : ℝ) (lam : ι → ℝ) (k : ι) :
    etdrk4ModeE2 dt lam k = Real.exp (dt * lam k / 2) := rfl

/-- Midpoint stage weight `Q_k = (dt / 2) * φ₁(dt * lam k / 2)` for Fourier mode `k`. -/
noncomputable def etdrk4ModeQ {ι : Type*} (dt : ℝ) (lam : ι → ℝ) (k : ι) : ℝ :=
  (dt / 2) * phiSeries 1 (dt * lam k / 2)

/-- Definitional formula for `etdrk4ModeQ`. -/
theorem etdrk4ModeQ_def {ι : Type*} (dt : ℝ) (lam : ι → ℝ) (k : ι) :
    etdrk4ModeQ dt lam k = (dt / 2) * phiSeries 1 (dt * lam k / 2) := rfl

/-- First quadrature weight `f_{1,k} = dt * (φ₁(z_k) - 3 φ₂(z_k) + 4 φ₃(z_k))` with
`z_k = dt * lam k`. -/
noncomputable def etdrk4ModeF1 {ι : Type*} (dt : ℝ) (lam : ι → ℝ) (k : ι) : ℝ :=
  dt * (phiSeries 1 (dt * lam k) - 3 * phiSeries 2 (dt * lam k) + 4 * phiSeries 3 (dt * lam k))

/-- Definitional formula for `etdrk4ModeF1`. -/
theorem etdrk4ModeF1_def {ι : Type*} (dt : ℝ) (lam : ι → ℝ) (k : ι) :
    etdrk4ModeF1 dt lam k =
      dt * (phiSeries 1 (dt * lam k) - 3 * phiSeries 2 (dt * lam k) +
        4 * phiSeries 3 (dt * lam k)) := rfl

/-- Midpoint quadrature weight `f_{2,k} = dt * (φ₂(z_k) - 2 φ₃(z_k))` with `z_k = dt * lam k`. -/
noncomputable def etdrk4ModeF2 {ι : Type*} (dt : ℝ) (lam : ι → ℝ) (k : ι) : ℝ :=
  dt * (phiSeries 2 (dt * lam k) - 2 * phiSeries 3 (dt * lam k))

/-- Definitional formula for `etdrk4ModeF2`. -/
theorem etdrk4ModeF2_def {ι : Type*} (dt : ℝ) (lam : ι → ℝ) (k : ι) :
    etdrk4ModeF2 dt lam k = dt * (phiSeries 2 (dt * lam k) - 2 * phiSeries 3 (dt * lam k)) := rfl

/-- Endpoint quadrature weight `f_{3,k} = dt * (4 φ₃(z_k) - φ₂(z_k))` with `z_k = dt * lam k`. -/
noncomputable def etdrk4ModeF3 {ι : Type*} (dt : ℝ) (lam : ι → ℝ) (k : ι) : ℝ :=
  dt * (4 * phiSeries 3 (dt * lam k) - phiSeries 2 (dt * lam k))

/-- Definitional formula for `etdrk4ModeF3`. -/
theorem etdrk4ModeF3_def {ι : Type*} (dt : ℝ) (lam : ι → ℝ) (k : ι) :
    etdrk4ModeF3 dt lam k = dt * (4 * phiSeries 3 (dt * lam k) - phiSeries 2 (dt * lam k)) := rfl

/-- Zero-symbol evaluation `E_k = 1`. -/
@[simp, grind =]
theorem etdrk4ModeE_zero {ι : Type*} (dt : ℝ) (k : ι) :
    etdrk4ModeE dt (0 : ι → ℝ) k = 1 := by simp [etdrk4ModeE_def]

/-- Zero-symbol evaluation `E_{2,k} = 1`. -/
@[simp, grind =]
theorem etdrk4ModeE2_zero {ι : Type*} (dt : ℝ) (k : ι) :
    etdrk4ModeE2 dt (0 : ι → ℝ) k = 1 := by simp [etdrk4ModeE2_def]

/-- Analytic origin limit `Q_k = dt / 2` when the linear symbol vanishes. -/
@[simp, grind =]
theorem etdrk4ModeQ_zero {ι : Type*} (dt : ℝ) (k : ι) :
    etdrk4ModeQ dt (0 : ι → ℝ) k = dt / 2 := by simp [etdrk4ModeQ_def]

/-- Analytic origin limit `f_{1,k} = dt / 6` when the linear symbol vanishes. -/
@[simp, grind =]
theorem etdrk4ModeF1_zero {ι : Type*} (dt : ℝ) (k : ι) :
    etdrk4ModeF1 dt (0 : ι → ℝ) k = dt / 6 := by
  rw [etdrk4ModeF1_def, Pi.zero_apply, mul_zero, phiSeries_one_zero, phiSeries_two_zero,
    phiSeries_three_zero]; ring

/-- Analytic origin limit `f_{2,k} = dt / 6` when the linear symbol vanishes. -/
@[simp, grind =]
theorem etdrk4ModeF2_zero {ι : Type*} (dt : ℝ) (k : ι) :
    etdrk4ModeF2 dt (0 : ι → ℝ) k = dt / 6 := by
  rw [etdrk4ModeF2_def, Pi.zero_apply, mul_zero, phiSeries_two_zero, phiSeries_three_zero]; ring

/-- Analytic origin limit `f_{3,k} = dt / 6` when the linear symbol vanishes. -/
@[simp, grind =]
theorem etdrk4ModeF3_zero {ι : Type*} (dt : ℝ) (k : ι) :
    etdrk4ModeF3 dt (0 : ι → ℝ) k = dt / 6 := by
  rw [etdrk4ModeF3_def, Pi.zero_apply, mul_zero, phiSeries_two_zero, phiSeries_three_zero]; ring

/-- Closed-form exponential quotient formula for `etdrk4ModeQ` whenever `dt * lam k ≠ 0`. -/
theorem etdrk4ModeQ_eq_div {ι : Type*} {dt : ℝ} {lam : ι → ℝ} {k : ι}
    (hz : dt * lam k ≠ 0) :
    etdrk4ModeQ dt lam k = (Real.exp (dt * lam k / 2) - 1) / lam k := by
  rw [etdrk4ModeQ_def, phiSeries_one_real_eq_div (div_ne_zero hz two_ne_zero)]
  field_simp [left_ne_zero_of_mul hz, right_ne_zero_of_mul hz]

/-- Modewise stiff order-one identity `f_{1,k} + 4 f_{2,k} + f_{3,k} = dt * φ₁(dt * lam k)`. -/
theorem etdrk4Mode_sum_weights {ι : Type*} (dt : ℝ) (lam : ι → ℝ) (k : ι) :
    etdrk4ModeF1 dt lam k + 4 * etdrk4ModeF2 dt lam k + etdrk4ModeF3 dt lam k =
      dt * phiSeries 1 (dt * lam k) := by
  rw [etdrk4ModeF1_def, etdrk4ModeF2_def, etdrk4ModeF3_def]; ring

/-! #### 2.3 Pseudospectral Nonlinear Operator and Orszag Two-Thirds Dealiasing -/

/-- Dealiased Fourier pseudospectral nonlinear evaluation
`dealias (F_fwd (N_phys (F_inv u_hat)))`, evaluating the nonlinear term in physical space and
applying dealiasing after transforming back to Fourier space. -/
def pseudospectralNonlin {X ι : Type*} (F_fwd : (X → ℂ) → (ι → ℂ))
    (F_inv : (ι → ℂ) → (X → ℂ)) (dealias : (ι → ℂ) → (ι → ℂ))
    (N_phys : (X → ℂ) → (X → ℂ)) (u_hat : ι → ℂ) : ι → ℂ :=
  dealias (F_fwd (N_phys (F_inv u_hat)))

/-- Mode evaluation of `pseudospectralNonlin`. -/
@[simp, grind =]
theorem pseudospectralNonlin_apply {X ι : Type*} (F_fwd : (X → ℂ) → (ι → ℂ))
    (F_inv : (ι → ℂ) → (X → ℂ)) (dealias : (ι → ℂ) → (ι → ℂ))
    (N_phys : (X → ℂ) → (X → ℂ)) (u_hat : ι → ℂ) (k : ι) :
    pseudospectralNonlin F_fwd F_inv dealias N_phys u_hat k =
      dealias (F_fwd (N_phys (F_inv u_hat))) k := rfl

/-- Multi-dimensional Orszag two-thirds dealiasing mask on integer wave numbers `k : Fin d → ℤ`
for grid sizes `N_grid : Fin d → ℕ`, retaining modes satisfying `3 * |k_ℓ| ≤ N_grid ℓ` in every
coordinate direction. -/
def twoThirdsDealiasMask {d : ℕ} (N_grid : Fin d → ℕ) (k : Fin d → ℤ) : ℝ :=
  if ∀ ℓ : Fin d, 3 * (k ℓ).natAbs ≤ N_grid ℓ then 1 else 0

/-- Definitional formula for `twoThirdsDealiasMask`. -/
theorem twoThirdsDealiasMask_def {d : ℕ} (N_grid : Fin d → ℕ) (k : Fin d → ℤ) :
    twoThirdsDealiasMask N_grid k =
      if ∀ ℓ : Fin d, 3 * (k ℓ).natAbs ≤ N_grid ℓ then 1 else 0 := rfl

/-- Real-valued absolute-value characterization `twoThirdsDealiasMask N_grid k = 1` if and only if
`3 * |(k ℓ : ℝ)| ≤ (N_grid ℓ : ℝ)` for every coordinate `ℓ : Fin d`. -/
theorem twoThirdsDealiasMask_eq_one_iff_abs_le {d : ℕ} (N_grid : Fin d → ℕ) (k : Fin d → ℤ) :
    twoThirdsDealiasMask N_grid k = 1 ↔
      ∀ ℓ : Fin d, 3 * |(k ℓ : ℝ)| ≤ (N_grid ℓ : ℝ) := by
  rw [twoThirdsDealiasMask_def]
  have hnat_abs : ∀ z : ℤ, ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := fun z ↦ by
    cases z with
    | ofNat m => simp
    | negSucc m => simp [Int.negSucc_eq]
  have hcond : (∀ ℓ : Fin d, 3 * (k ℓ).natAbs ≤ N_grid ℓ) ↔
      ∀ ℓ : Fin d, 3 * |(k ℓ : ℝ)| ≤ (N_grid ℓ : ℝ) := by
    refine forall_congr' fun ℓ ↦ ?_
    rw [← hnat_abs (k ℓ)]
    exact_mod_cast Iff.rfl
  split_ifs with h
  · exact ⟨fun _ ↦ hcond.mp h, fun _ ↦ rfl⟩
  · exact ⟨fun h01 ↦ absurd h01 zero_ne_one, fun habs ↦ absurd (hcond.mpr habs) h⟩

/-- The zero wave number `k = 0` is always retained by `twoThirdsDealiasMask`. -/
@[simp, grind =]
theorem twoThirdsDealiasMask_zero {d : ℕ} (N_grid : Fin d → ℕ) :
    twoThirdsDealiasMask N_grid 0 = 1 := by simp [twoThirdsDealiasMask_def]

/-- Idempotence `m^2 = m` of `twoThirdsDealiasMask`. -/
@[simp, grind =]
theorem twoThirdsDealiasMask_mul_self {d : ℕ} (N_grid : Fin d → ℕ) (k : Fin d → ℤ) :
    twoThirdsDealiasMask N_grid k * twoThirdsDealiasMask N_grid k =
      twoThirdsDealiasMask N_grid k := by
  rw [twoThirdsDealiasMask_def]; split_ifs <;> ring

/-- Nonnegativity and unit upper bound `0 ≤ twoThirdsDealiasMask N_grid k ≤ 1`. -/
theorem twoThirdsDealiasMask_bounds {d : ℕ} (N_grid : Fin d → ℕ) (k : Fin d → ℤ) :
    0 ≤ twoThirdsDealiasMask N_grid k ∧ twoThirdsDealiasMask N_grid k ≤ 1 := by
  rw [twoThirdsDealiasMask_def]; split_ifs <;> constructor <;> norm_num

/-- Mode-by-mode Orszag two-thirds dealiasing operator on Fourier coefficient arrays `ι → ℂ`
indexed by wave-number map `freq : ι → Fin d → ℤ`. -/
def twoThirdsDealias {ι : Type*} {d : ℕ} (N_grid : Fin d → ℕ) (freq : ι → Fin d → ℤ)
    (u_hat : ι → ℂ) (k : ι) : ℂ :=
  (twoThirdsDealiasMask N_grid (freq k) : ℂ) * u_hat k

/-- Mode evaluation of `twoThirdsDealias`. -/
@[simp, grind =]
theorem twoThirdsDealias_apply {ι : Type*} {d : ℕ} (N_grid : Fin d → ℕ) (freq : ι → Fin d → ℤ)
    (u_hat : ι → ℂ) (k : ι) :
    twoThirdsDealias N_grid freq u_hat k =
      (twoThirdsDealiasMask N_grid (freq k) : ℂ) * u_hat k := rfl

/-- Projection idempotence of `twoThirdsDealias`. -/
@[simp, grind =]
theorem twoThirdsDealias_idem {ι : Type*} {d : ℕ} (N_grid : Fin d → ℕ) (freq : ι → Fin d → ℤ)
    (u_hat : ι → ℂ) :
    twoThirdsDealias N_grid freq (twoThirdsDealias N_grid freq u_hat) =
      twoThirdsDealias N_grid freq u_hat := by
  ext k
  rw [twoThirdsDealias_apply, twoThirdsDealias_apply, ← mul_assoc, ← Complex.ofReal_mul,
    twoThirdsDealiasMask_mul_self]

/-- Exact preservation of the mean (`freq k = 0`) Fourier coefficient under `twoThirdsDealias`. -/
theorem twoThirdsDealias_zero_mode {ι : Type*} {d : ℕ} (N_grid : Fin d → ℕ)
    (freq : ι → Fin d → ℤ) (u_hat : ι → ℂ) {k : ι} (hk : freq k = 0) :
    twoThirdsDealias N_grid freq u_hat k = u_hat k := by simp [twoThirdsDealias_apply, hk]

/-- Exact dealiasing cutoff of any high-frequency mode violating `3 * |freq k ℓ| ≤ N_grid ℓ`. -/
theorem twoThirdsDealias_eq_zero_of_gt {ι : Type*} {d : ℕ} (N_grid : Fin d → ℕ)
    (freq : ι → Fin d → ℤ) (u_hat : ι → ℂ) {k : ι} {ℓ : Fin d}
    (hgt : N_grid ℓ < 3 * (freq k ℓ).natAbs) :
    twoThirdsDealias N_grid freq u_hat k = 0 := by
  rw [twoThirdsDealias_apply, twoThirdsDealiasMask_def,
    ite_eq_right_iff.mpr fun h ↦ absurd (h ℓ) (not_le_of_gt hgt)]; simp

private lemma norm_twoThirdsDealias_apply_le {ι : Type*} {d : ℕ} (N_grid : Fin d → ℕ)
    (freq : ι → Fin d → ℤ) (u_hat : ι → ℂ) (k : ι) :
    ‖twoThirdsDealias N_grid freq u_hat k‖ ≤ ‖u_hat k‖ := by
  obtain ⟨h0, h1⟩ := twoThirdsDealiasMask_bounds N_grid (freq k)
  rw [twoThirdsDealias_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
  exact mul_le_of_le_one_left (norm_nonneg _) h1

/-- Uniform sup-norm non-expansiveness `‖twoThirdsDealias N_grid freq u_hat‖ ≤ ‖u_hat‖` across any
finite Fourier index set. -/
theorem norm_twoThirdsDealias_le {ι : Type*} [Fintype ι] {d : ℕ} (N_grid : Fin d → ℕ)
    (freq : ι → Fin d → ℤ) (u_hat : ι → ℂ) :
    ‖twoThirdsDealias N_grid freq u_hat‖ ≤ ‖u_hat‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg u_hat)).mpr fun k ↦
    (norm_twoThirdsDealias_apply_le N_grid freq u_hat k).trans (norm_le_pi_norm u_hat k)

/-- Discrete Parseval `ℓ²` energy non-expansiveness of `twoThirdsDealias`. -/
theorem sum_norm_sq_twoThirdsDealias_le {ι : Type*} [Fintype ι] {d : ℕ} (N_grid : Fin d → ℕ)
    (freq : ι → Fin d → ℤ) (u_hat : ι → ℂ) :
    (∑ k : ι, ‖twoThirdsDealias N_grid freq u_hat k‖ ^ 2) ≤ ∑ k : ι, ‖u_hat k‖ ^ 2 :=
  Finset.sum_le_sum fun k _ ↦
    pow_le_pow_left₀ (norm_nonneg _) (norm_twoThirdsDealias_apply_le N_grid freq u_hat k) 2

/-! #### 2.4 Mode-by-Mode ETDRK4 Step and Exact Matrix Diagonal Equivalence -/

private lemma phiSeries_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ℕ) (d : ι → ℝ) :
    phiSeries j (Matrix.diagonal d) = Matrix.diagonal (fun k ↦ phiSeries j (d k)) := by
  ext r c
  have hentry := matrix_phiSeries_entry_hasSum j (Matrix.diagonal d) r c
  by_cases hrc : r = c
  · subst hrc; rw [Matrix.diagonal_apply_eq]
    have hdiag : (fun k : ℕ ↦ (((k + j).factorial : ℚ)⁻¹) • ((Matrix.diagonal d) ^ k) r r) =
        fun k : ℕ ↦ (((k + j).factorial : ℚ)⁻¹) • d r ^ k := by
      ext k; rw [Matrix.diagonal_pow, Matrix.diagonal_apply_eq, Pi.pow_apply]
    rw [hdiag] at hentry; exact hentry.unique (hasSum_phiSeries j (d r))
  · rw [Matrix.diagonal_apply_ne _ hrc]
    have hzero : (fun k : ℕ ↦ (((k + j).factorial : ℚ)⁻¹) • ((Matrix.diagonal d) ^ k) r c) =
        fun _ : ℕ ↦ 0 := by
      ext k; rw [Matrix.diagonal_pow, Matrix.diagonal_apply_ne _ hrc, smul_zero]
    rw [hzero] at hentry; exact hentry.unique hasSum_zero

private lemma smul_diagonal_eq {ι : Type*} [DecidableEq ι] (s : ℝ) (lam : ι → ℝ) :
    s • Matrix.diagonal lam = Matrix.diagonal (fun k ↦ s * lam k) := by
  ext r c; by_cases hrc : r = c <;> simp [hrc]

private lemma exp_smul_diagonal_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ℝ) (lam : ι → ℝ) :
    NormedSpace.exp (s • Matrix.diagonal lam) =
      Matrix.diagonal (fun k ↦ Real.exp (s * lam k)) := by
  rw [← matrix_phiSeries_zero, smul_diagonal_eq, phiSeries_diagonal]
  ext r c; by_cases hrc : r = c
  · subst hrc; simp [phiSeries_zero, Real.exp_eq_exp_ℝ]
  · simp [Matrix.diagonal_apply_ne _ hrc]

/-- First internal midpoint stage `a_k = E_{2,k} u_k + Q_k N_k(t, u)` of the mode-by-mode spectral
ETDRK4 scheme. -/
noncomputable def spectralETDRK4StageA {ι : Type*} (dt : ℝ) (lam : ι → ℝ)
    (N_hat : ℝ → (ι → ℝ) → (ι → ℝ)) (t : ℝ) (u_hat : ι → ℝ) : ι → ℝ :=
  fun k ↦ etdrk4ModeE2 dt lam k * u_hat k + etdrk4ModeQ dt lam k * N_hat t u_hat k

/-- Mode evaluation of `spectralETDRK4StageA`. -/
@[simp, grind =]
theorem spectralETDRK4StageA_apply {ι : Type*} (dt : ℝ) (lam : ι → ℝ)
    (N_hat : ℝ → (ι → ℝ) → (ι → ℝ)) (t : ℝ) (u_hat : ι → ℝ) (k : ι) :
    spectralETDRK4StageA dt lam N_hat t u_hat k =
      etdrk4ModeE2 dt lam k * u_hat k + etdrk4ModeQ dt lam k * N_hat t u_hat k := rfl

/-- Second internal midpoint stage `b_k = E_{2,k} u_k + Q_k N_k(t + dt / 2, a)` of the
mode-by-mode spectral ETDRK4 scheme. -/
noncomputable def spectralETDRK4StageB {ι : Type*} (dt : ℝ) (lam : ι → ℝ)
    (N_hat : ℝ → (ι → ℝ) → (ι → ℝ)) (t : ℝ) (u_hat : ι → ℝ) : ι → ℝ :=
  fun k ↦ etdrk4ModeE2 dt lam k * u_hat k +
    etdrk4ModeQ dt lam k * N_hat (t + dt / 2) (spectralETDRK4StageA dt lam N_hat t u_hat) k

/-- Mode evaluation of `spectralETDRK4StageB`. -/
@[simp, grind =]
theorem spectralETDRK4StageB_apply {ι : Type*} (dt : ℝ) (lam : ι → ℝ)
    (N_hat : ℝ → (ι → ℝ) → (ι → ℝ)) (t : ℝ) (u_hat : ι → ℝ) (k : ι) :
    spectralETDRK4StageB dt lam N_hat t u_hat k =
      etdrk4ModeE2 dt lam k * u_hat k +
        etdrk4ModeQ dt lam k *
          N_hat (t + dt / 2) (spectralETDRK4StageA dt lam N_hat t u_hat) k := rfl

/-- Third internal endpoint stage `c_k = E_{2,k} a_k + Q_k (2 N_k(t + dt / 2, b) - N_k(t, u))` of
the mode-by-mode spectral ETDRK4 scheme. -/
noncomputable def spectralETDRK4StageC {ι : Type*} (dt : ℝ) (lam : ι → ℝ)
    (N_hat : ℝ → (ι → ℝ) → (ι → ℝ)) (t : ℝ) (u_hat : ι → ℝ) : ι → ℝ :=
  fun k ↦ etdrk4ModeE2 dt lam k * spectralETDRK4StageA dt lam N_hat t u_hat k +
    etdrk4ModeQ dt lam k *
      (2 * N_hat (t + dt / 2) (spectralETDRK4StageB dt lam N_hat t u_hat) k - N_hat t u_hat k)

/-- Mode evaluation of `spectralETDRK4StageC`. -/
@[simp, grind =]
theorem spectralETDRK4StageC_apply {ι : Type*} (dt : ℝ) (lam : ι → ℝ)
    (N_hat : ℝ → (ι → ℝ) → (ι → ℝ)) (t : ℝ) (u_hat : ι → ℝ) (k : ι) :
    spectralETDRK4StageC dt lam N_hat t u_hat k =
      etdrk4ModeE2 dt lam k * spectralETDRK4StageA dt lam N_hat t u_hat k +
        etdrk4ModeQ dt lam k *
          (2 * N_hat (t + dt / 2) (spectralETDRK4StageB dt lam N_hat t u_hat) k -
            N_hat t u_hat k) := rfl

/-- Single time step of the Kassam--Trefethen mode-by-mode spectral ETDRK4 scheme
`u^{n+1}_k = E_k u^n_k + f_{1,k} N_{n,k} + 2 f_{2,k} (N_{a,k} + N_{b,k}) + f_{3,k} N_{c,k}`. -/
noncomputable def spectralETDRK4Step {ι : Type*} (dt : ℝ) (lam : ι → ℝ)
    (N_hat : ℝ → (ι → ℝ) → (ι → ℝ)) (t : ℝ) (u_hat : ι → ℝ) : ι → ℝ :=
  let N_n := N_hat t u_hat
  let a := spectralETDRK4StageA dt lam N_hat t u_hat
  let N_a := N_hat (t + dt / 2) a
  let b := spectralETDRK4StageB dt lam N_hat t u_hat
  let N_b := N_hat (t + dt / 2) b
  let c := spectralETDRK4StageC dt lam N_hat t u_hat
  let N_c := N_hat (t + dt) c
  fun k ↦ etdrk4ModeE dt lam k * u_hat k + etdrk4ModeF1 dt lam k * N_n k +
    2 * etdrk4ModeF2 dt lam k * (N_a k + N_b k) + etdrk4ModeF3 dt lam k * N_c k

/-- Definitional formula for `spectralETDRK4Step`. -/
theorem spectralETDRK4Step_def {ι : Type*} (dt : ℝ) (lam : ι → ℝ)
    (N_hat : ℝ → (ι → ℝ) → (ι → ℝ)) (t : ℝ) (u_hat : ι → ℝ) :
    spectralETDRK4Step dt lam N_hat t u_hat =
      let N_n := N_hat t u_hat
      let a := spectralETDRK4StageA dt lam N_hat t u_hat
      let N_a := N_hat (t + dt / 2) a
      let b := spectralETDRK4StageB dt lam N_hat t u_hat
      let N_b := N_hat (t + dt / 2) b
      let c := spectralETDRK4StageC dt lam N_hat t u_hat
      let N_c := N_hat (t + dt) c
      fun k ↦ etdrk4ModeE dt lam k * u_hat k + etdrk4ModeF1 dt lam k * N_n k +
        2 * etdrk4ModeF2 dt lam k * (N_a k + N_b k) + etdrk4ModeF3 dt lam k * N_c k := rfl

/-- Multi-step spectral ETDRK4 reference trajectory starting at `t₀` and `u₀`. -/
noncomputable def spectralETDRK4Rollout {ι : Type*} (dt : ℝ) (lam : ι → ℝ)
    (N_hat : ℝ → (ι → ℝ) → (ι → ℝ)) (t₀ : ℝ) (u₀ : ι → ℝ) : ℕ → (ι → ℝ)
  | 0 => u₀
  | n + 1 => spectralETDRK4Step dt lam N_hat (t₀ + (n : ℝ) * dt)
      (spectralETDRK4Rollout dt lam N_hat t₀ u₀ n)

/-- Initial condition of `spectralETDRK4Rollout`. -/
@[simp, grind =]
theorem spectralETDRK4Rollout_zero {ι : Type*} (dt : ℝ) (lam : ι → ℝ)
    (N_hat : ℝ → (ι → ℝ) → (ι → ℝ)) (t₀ : ℝ) (u₀ : ι → ℝ) :
    spectralETDRK4Rollout dt lam N_hat t₀ u₀ 0 = u₀ := rfl

/-- One-step recurrence of `spectralETDRK4Rollout`. -/
@[simp, grind =]
theorem spectralETDRK4Rollout_succ {ι : Type*} (dt : ℝ) (lam : ι → ℝ)
    (N_hat : ℝ → (ι → ℝ) → (ι → ℝ)) (t₀ : ℝ) (u₀ : ι → ℝ) (n : ℕ) :
    spectralETDRK4Rollout dt lam N_hat t₀ u₀ (n + 1) =
      spectralETDRK4Step dt lam N_hat (t₀ + (n : ℝ) * dt)
        (spectralETDRK4Rollout dt lam N_hat t₀ u₀ n) := rfl

/-- Exact stage-`a` agreement between `spectralETDRK4StageA` and `etdrk4StageA` on
`Matrix.diagonal lam`. -/
theorem spectralETDRK4StageA_eq_etdrk4StageA {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dt : ℝ) (lam : ι → ℝ) (N_hat : ℝ → (ι → ℝ) → (ι → ℝ)) (t : ℝ) (u_hat : ι → ℝ) :
    spectralETDRK4StageA dt lam N_hat t u_hat =
      etdrk4StageA (Matrix.diagonal lam) N_hat t dt u_hat := by
  ext k
  rw [etdrk4StageA_apply, exp_smul_diagonal_real, smul_diagonal_eq, phiSeries_diagonal,
    Pi.add_apply, Pi.smul_apply, Matrix.mulVec_diagonal, Matrix.mulVec_diagonal, smul_eq_mul,
    spectralETDRK4StageA_apply, etdrk4ModeE2_def, etdrk4ModeQ_def]
  rw [show dt / 2 * lam k = dt * lam k / 2 by ring]; ring

/-- Exact stage-`b` agreement between `spectralETDRK4StageB` and `etdrk4StageB` on
`Matrix.diagonal lam`. -/
theorem spectralETDRK4StageB_eq_etdrk4StageB {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dt : ℝ) (lam : ι → ℝ) (N_hat : ℝ → (ι → ℝ) → (ι → ℝ)) (t : ℝ) (u_hat : ι → ℝ) :
    spectralETDRK4StageB dt lam N_hat t u_hat =
      etdrk4StageB (Matrix.diagonal lam) N_hat t dt u_hat := by
  ext k
  rw [etdrk4StageB_apply, ← spectralETDRK4StageA_eq_etdrk4StageA, exp_smul_diagonal_real,
    smul_diagonal_eq, phiSeries_diagonal, Pi.add_apply, Pi.smul_apply, Matrix.mulVec_diagonal,
    Matrix.mulVec_diagonal, smul_eq_mul, spectralETDRK4StageB_apply, etdrk4ModeE2_def,
    etdrk4ModeQ_def, show dt / 2 * lam k = dt * lam k / 2 by ring]; ring

/-- Exact stage-`c` agreement between `spectralETDRK4StageC` and `etdrk4StageC` on
`Matrix.diagonal lam`. -/
theorem spectralETDRK4StageC_eq_etdrk4StageC {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dt : ℝ) (lam : ι → ℝ) (N_hat : ℝ → (ι → ℝ) → (ι → ℝ)) (t : ℝ) (u_hat : ι → ℝ) :
    spectralETDRK4StageC dt lam N_hat t u_hat =
      etdrk4StageC (Matrix.diagonal lam) N_hat t dt u_hat := by
  ext k
  rw [etdrk4StageC_apply, ← spectralETDRK4StageA_eq_etdrk4StageA,
    ← spectralETDRK4StageB_eq_etdrk4StageB, exp_smul_diagonal_real, smul_diagonal_eq,
    phiSeries_diagonal, Pi.add_apply, Pi.smul_apply, Matrix.mulVec_diagonal,
    Matrix.mulVec_diagonal, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    spectralETDRK4StageC_apply, etdrk4ModeE2_def, etdrk4ModeQ_def,
    show dt / 2 * lam k = dt * lam k / 2 by ring]; ring

/-- Exact equivalence between the mode-by-mode spectral ETDRK4 step and the matrix exponential
integrator `etdrk4Update (Matrix.diagonal lam)`. -/
theorem spectralETDRK4Step_eq_etdrk4Update {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dt : ℝ) (lam : ι → ℝ) (N_hat : ℝ → (ι → ℝ) → (ι → ℝ)) (t : ℝ) (u_hat : ι → ℝ) :
    spectralETDRK4Step dt lam N_hat t u_hat =
      etdrk4Update (Matrix.diagonal lam) N_hat t dt u_hat := by
  ext k
  rw [etdrk4Update_apply, ← spectralETDRK4StageA_eq_etdrk4StageA,
    ← spectralETDRK4StageB_eq_etdrk4StageB, ← spectralETDRK4StageC_eq_etdrk4StageC,
    exp_smul_diagonal_real, etdrk4Alpha_apply, etdrk4Beta_apply, etdrk4Gamma_apply,
    smul_diagonal_eq, phiSeries_diagonal, phiSeries_diagonal, phiSeries_diagonal]
  simp only [spectralETDRK4Step_def, etdrk4ModeE_def, etdrk4ModeF1_def, etdrk4ModeF2_def,
    etdrk4ModeF3_def, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec,
    Matrix.mulVec_diagonal, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Zero-step consistency `spectralETDRK4Step 0 lam N_hat t u_hat = u_hat`. -/
@[simp, grind =]
theorem spectralETDRK4Step_zero_step {ι : Type*}
    (lam : ι → ℝ) (N_hat : ℝ → (ι → ℝ) → (ι → ℝ)) (t : ℝ) (u_hat : ι → ℝ) :
    spectralETDRK4Step 0 lam N_hat t u_hat = u_hat := by
  ext k
  simp [spectralETDRK4Step_def, etdrk4ModeE_def, etdrk4ModeF1_def, etdrk4ModeF2_def,
    etdrk4ModeF3_def]

/-- When the linear Fourier symbol vanishes (`lam = 0`), `spectralETDRK4Step` reduces identically
to the classical fourth-order Runge--Kutta step `rk4Step`. -/
theorem spectralETDRK4Step_zero_symbol {ι : Type*}
    (dt : ℝ) (N_hat : ℝ → (ι → ℝ) → (ι → ℝ)) (t : ℝ) (u_hat : ι → ℝ) :
    spectralETDRK4Step dt 0 N_hat t u_hat = rk4Step N_hat dt t u_hat := by
  have ha : spectralETDRK4StageA dt 0 N_hat t u_hat =
      u_hat + (dt / 2) • rk4Stage1 N_hat t u_hat := by
    ext k; simp [spectralETDRK4StageA_apply, rk4Stage1_apply]
  have hb : spectralETDRK4StageB dt 0 N_hat t u_hat =
      u_hat + (dt / 2) • rk4Stage2 N_hat dt t u_hat := by
    ext k; rw [spectralETDRK4StageB_apply, ha]; simp [rk4Stage2_apply]
  have hc : spectralETDRK4StageC dt 0 N_hat t u_hat =
      u_hat + dt • rk4Stage3 N_hat dt t u_hat := by
    ext k; rw [spectralETDRK4StageC_apply, ha, hb]
    simp [rk4Stage3_apply, rk4Stage1_apply]; ring
  ext k
  rw [spectralETDRK4Step_def]
  dsimp only
  rw [ha, hb, hc, etdrk4ModeE_zero, etdrk4ModeF1_zero, etdrk4ModeF2_zero, etdrk4ModeF3_zero]
  simp only [rk4Step_apply, rk4Increment_apply, rk4Stage4_apply, rk4Stage3_apply,
    rk4Stage2_apply, rk4Stage1_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Exactness of `spectralETDRK4Step` on constant forcing `N_hat(s, z) ≡ c`. -/
theorem spectralETDRK4Step_const_forcing {ι : Type*}
    (dt : ℝ) (lam : ι → ℝ) (c : ι → ℝ) (t : ℝ) (u_hat : ι → ℝ) :
    spectralETDRK4Step dt lam (fun _ _ ↦ c) t u_hat =
      fun k ↦ Real.exp (dt * lam k) * u_hat k + dt * phiSeries 1 (dt * lam k) * c k := by
  ext k
  have hw := etdrk4Mode_sum_weights dt lam k
  simp only [spectralETDRK4Step_def, etdrk4ModeE_def]
  rw [← hw]; ring

/-- Exact Duhamel integration of `spectralETDRK4Step` on arbitrary quadratic-in-time
non-autonomous forcing `N_hat(s, z) = c₀ + (s - t) c₁ + ((s - t)^2 / 2) c₂`. -/
theorem spectralETDRK4Step_quadratic_forcing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dt : ℝ) (lam : ι → ℝ) (c₀ c₁ c₂ : ι → ℝ) (t : ℝ) (u_hat : ι → ℝ) :
    spectralETDRK4Step dt lam
        (fun s _ ↦ c₀ + (s - t) • c₁ + ((s - t) ^ 2 / 2) • c₂) t u_hat =
      NormedSpace.exp (dt • Matrix.diagonal lam) *ᵥ u_hat +
        ∫ s in (0 : ℝ)..dt,
          NormedSpace.exp ((dt - s) • Matrix.diagonal lam) *ᵥ
            (c₀ + s • c₁ + (s ^ 2 / 2) • c₂) := by
  rw [spectralETDRK4Step_eq_etdrk4Update, etdrk4Update_quadratic_forcing]

/-- Complex Fourier-space ETDRK4 step for general complex symbol `lam : ι → ℂ` and complex mode
nonlinear operator `N_hat : ℝ → (ι → ℂ) → (ι → ℂ)` (such as `pseudospectralNonlin`). -/
noncomputable def spectralETDRK4ComplexStep {ι : Type*} (dt : ℝ) (lam : ι → ℂ)
    (N_hat : ℝ → (ι → ℂ) → (ι → ℂ)) (t : ℝ) (u_hat : ι → ℂ) : ι → ℂ :=
  let E := fun k ↦ Complex.exp ((dt : ℂ) * lam k)
  let E2 := fun k ↦ Complex.exp ((dt : ℂ) * lam k / 2)
  let Q_w := fun k ↦ ((dt / 2 : ℝ) : ℂ) * phiSeries 1 ((dt : ℂ) * lam k / 2)
  let f1 := fun k ↦ (dt : ℂ) * (phiSeries 1 ((dt : ℂ) * lam k) -
    3 * phiSeries 2 ((dt : ℂ) * lam k) + 4 * phiSeries 3 ((dt : ℂ) * lam k))
  let f2 := fun k ↦ (dt : ℂ) * (phiSeries 2 ((dt : ℂ) * lam k) -
    2 * phiSeries 3 ((dt : ℂ) * lam k))
  let f3 := fun k ↦ (dt : ℂ) * (4 * phiSeries 3 ((dt : ℂ) * lam k) -
    phiSeries 2 ((dt : ℂ) * lam k))
  let N_n := N_hat t u_hat
  let a := fun k ↦ E2 k * u_hat k + Q_w k * N_n k
  let N_a := N_hat (t + dt / 2) a
  let b := fun k ↦ E2 k * u_hat k + Q_w k * N_a k
  let N_b := N_hat (t + dt / 2) b
  let c := fun k ↦ E2 k * a k + Q_w k * (2 * N_b k - N_n k)
  let N_c := N_hat (t + dt) c
  fun k ↦ E k * u_hat k + f1 k * N_n k + 2 * f2 k * (N_a k + N_b k) + f3 k * N_c k

/-- Compatibility between `spectralETDRK4ComplexStep` and `spectralETDRK4Step`: for real symbols
`lam : ι → ℝ` and any complex nonlinearity restricting to `N_real` on real mode vectors, one
complex ETDRK4 step embeds `spectralETDRK4Step` identically into `ι → ℂ`. -/
theorem spectralETDRK4ComplexStep_ofReal {ι : Type*} (dt : ℝ) (lam : ι → ℝ)
    (N_real : ℝ → (ι → ℝ) → (ι → ℝ)) (N_cplx : ℝ → (ι → ℂ) → (ι → ℂ))
    (hN : ∀ s (v : ι → ℝ), N_cplx s (fun k ↦ (v k : ℂ)) = fun k ↦ (N_real s v k : ℂ))
    (t : ℝ) (u_hat : ι → ℝ) :
    spectralETDRK4ComplexStep dt (fun k ↦ (lam k : ℂ)) N_cplx t (fun k ↦ (u_hat k : ℂ)) =
      fun k ↦ (spectralETDRK4Step dt lam N_real t u_hat k : ℂ) := by
  let E2 := fun k : ι ↦ Complex.exp ((dt : ℂ) * (lam k : ℂ) / 2)
  let Q_w := fun k : ι ↦ ((dt / 2 : ℝ) : ℂ) * phiSeries 1 ((dt : ℂ) * (lam k : ℂ) / 2)
  let u_c := fun k : ι ↦ (u_hat k : ℂ)
  let N_n := N_cplx t u_c
  let a := fun k : ι ↦ E2 k * u_c k + Q_w k * N_n k
  let N_a := N_cplx (t + dt / 2) a
  let b := fun k : ι ↦ E2 k * u_c k + Q_w k * N_a k
  let N_b := N_cplx (t + dt / 2) b
  let c := fun k : ι ↦ E2 k * a k + Q_w k * (2 * N_b k - N_n k)
  have hQ : ∀ k : ι, Q_w k = (etdrk4ModeQ dt lam k : ℂ) := fun k ↦ by
    dsimp only [Q_w]
    rw [show (dt : ℂ) * (lam k : ℂ) / 2 = ((dt * lam k / 2 : ℝ) : ℂ) by push_cast; ring,
      phiSeries_complex_ofReal, etdrk4ModeQ_def, Complex.ofReal_mul]
  have hE2 : ∀ k : ι, E2 k = (etdrk4ModeE2 dt lam k : ℂ) := fun k ↦ by
    dsimp only [E2]
    rw [show (dt : ℂ) * (lam k : ℂ) / 2 = ((dt * lam k / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, etdrk4ModeE2_def]
  have hNn : N_n = fun k ↦ (N_real t u_hat k : ℂ) := hN t u_hat
  have ha : a = fun k ↦ (spectralETDRK4StageA dt lam N_real t u_hat k : ℂ) := by
    ext k; dsimp only [a, u_c]; rw [hE2 k, hQ k, hNn]
    push_cast [spectralETDRK4StageA_apply]; ring
  have hNa : N_a = fun k ↦ (N_real (t + dt / 2)
      (spectralETDRK4StageA dt lam N_real t u_hat) k : ℂ) := by
    dsimp only [N_a]; rw [ha, hN]
  have hb : b = fun k ↦ (spectralETDRK4StageB dt lam N_real t u_hat k : ℂ) := by
    ext k; dsimp only [b, u_c]; rw [hE2 k, hQ k, hNa]
    push_cast [spectralETDRK4StageB_apply]; ring
  have hNb : N_b = fun k ↦ (N_real (t + dt / 2)
      (spectralETDRK4StageB dt lam N_real t u_hat) k : ℂ) := by
    dsimp only [N_b]; rw [hb, hN]
  have hc : c = fun k ↦ (spectralETDRK4StageC dt lam N_real t u_hat k : ℂ) := by
    ext k; dsimp only [c]; rw [hE2 k, hQ k, ha, hNb, hNn]
    push_cast [spectralETDRK4StageC_apply]; ring
  have hNc : N_cplx (t + dt) c = fun k ↦ (N_real (t + dt)
      (spectralETDRK4StageC dt lam N_real t u_hat) k : ℂ) := by
    rw [hc, hN]
  ext k
  change Complex.exp ((dt : ℂ) * (lam k : ℂ)) * u_c k +
      ((dt : ℂ) * (phiSeries 1 ((dt : ℂ) * (lam k : ℂ)) -
        3 * phiSeries 2 ((dt : ℂ) * (lam k : ℂ)) + 4 * phiSeries 3 ((dt : ℂ) * (lam k : ℂ)))) *
        N_n k +
      2 * ((dt : ℂ) * (phiSeries 2 ((dt : ℂ) * (lam k : ℂ)) -
        2 * phiSeries 3 ((dt : ℂ) * (lam k : ℂ)))) * (N_a k + N_b k) +
      ((dt : ℂ) * (4 * phiSeries 3 ((dt : ℂ) * (lam k : ℂ)) -
        phiSeries 2 ((dt : ℂ) * (lam k : ℂ)))) * N_cplx (t + dt) c k =
    (spectralETDRK4Step dt lam N_real t u_hat k : ℂ)
  rw [hNn, hNa, hNb, hNc]
  have harg : (dt : ℂ) * (lam k : ℂ) = ((dt * lam k : ℝ) : ℂ) := by push_cast; ring
  rw [harg, ← Complex.ofReal_exp, phiSeries_complex_ofReal, phiSeries_complex_ofReal,
    phiSeries_complex_ofReal]
  simp only [spectralETDRK4Step_def, etdrk4ModeE_def, etdrk4ModeF1_def, etdrk4ModeF2_def,
    etdrk4ModeF3_def, u_c]
  push_cast
  ring

/-! #### 2.5 Benchmark PDE Linear Fourier Symbols and Stability Regimes -/

/-- Linear Fourier symbol `λ_k = -ε^2 k^2` of the one-dimensional Allen--Cahn diffusion operator
`ε^2 ∂_{xx}`. -/
def allenCahnSymbol (ε k : ℝ) : ℝ := -ε ^ 2 * k ^ 2

/-- Uniform nonpositivity `allenCahnSymbol ε k ≤ 0` for all `ε, k : ℝ`. -/
theorem allenCahnSymbol_nonpos (ε k : ℝ) : allenCahnSymbol ε k ≤ 0 := by
  unfold allenCahnSymbol; nlinarith [sq_nonneg (ε * k)]

/-- Contractive exponential damping `0 < E_k ≤ 1` of the Allen--Cahn symbol for `0 ≤ dt`. -/
theorem etdrk4ModeE_allenCahn_le_one {dt : ℝ} (hdt : 0 ≤ dt) (ε k : ℝ) :
    0 < etdrk4ModeE dt (allenCahnSymbol ε) k ∧ etdrk4ModeE dt (allenCahnSymbol ε) k ≤ 1 :=
  ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos hdt (allenCahnSymbol_nonpos ε k))⟩

/-- Linear Fourier symbol `λ_{kx,ky} = -ε^2 (kx^2 + ky^2)^2` of the two-dimensional Cahn--Hilliard
biharmonic operator `-ε^2 Δ^2`. -/
def cahnHilliardSymbol (ε kx ky : ℝ) : ℝ := -ε ^ 2 * (kx ^ 2 + ky ^ 2) ^ 2

/-- Uniform nonpositivity `cahnHilliardSymbol ε kx ky ≤ 0` for all `ε, kx, ky : ℝ`. -/
theorem cahnHilliardSymbol_nonpos (ε kx ky : ℝ) : cahnHilliardSymbol ε kx ky ≤ 0 := by
  unfold cahnHilliardSymbol; nlinarith [sq_nonneg (ε * (kx ^ 2 + ky ^ 2))]

/-- Vanishing of `cahnHilliardSymbol` at the zero Fourier mode `(0, 0)` reflecting mass
conservation. -/
@[simp, grind =]
theorem cahnHilliardSymbol_zero (ε : ℝ) : cahnHilliardSymbol ε 0 0 = 0 := by
  simp [cahnHilliardSymbol]

/-- Linear Fourier symbol `λ_{kx,ky} = -(kx^2 + ky^2) (r + (1 - (kx^2 + ky^2))^2)` of the
sixth-order Phase-Field Crystal conserved Swift--Hohenberg operator `Δ(r + (Δ + 1)^2)`. -/
def pfcSymbol (r kx ky : ℝ) : ℝ :=
  -(kx ^ 2 + ky ^ 2) * (r + (1 - (kx ^ 2 + ky ^ 2)) ^ 2)

/-- For `0 ≤ r`, `pfcSymbol r kx ky ≤ 0` uniformly across all wave numbers `(kx, ky)`. -/
theorem pfcSymbol_nonpos_of_nonneg {r : ℝ} (hr : 0 ≤ r) (kx ky : ℝ) :
    pfcSymbol r kx ky ≤ 0 := by
  unfold pfcSymbol
  have hk2 : 0 ≤ kx ^ 2 + ky ^ 2 := add_nonneg (sq_nonneg kx) (sq_nonneg ky)
  have hfac : 0 ≤ r + (1 - (kx ^ 2 + ky ^ 2)) ^ 2 := add_nonneg hr (sq_nonneg _)
  nlinarith

/-- On the preferred wave-number shell `kx^2 + ky^2 = 1`, `pfcSymbol r kx ky = -r`. -/
theorem pfcSymbol_preferred_shell {r kx ky : ℝ} (hk : kx ^ 2 + ky ^ 2 = 1) :
    pfcSymbol r kx ky = -r := by
  unfold pfcSymbol; rw [hk]; ring

/-- Linear instability `0 < pfcSymbol r kx ky` on the preferred shell `kx^2 + ky^2 = 1` whenever
the undercooling control parameter satisfies `r < 0`. -/
theorem pfcSymbol_pos_of_neg_on_shell {r kx ky : ℝ} (hr : r < 0) (hk : kx ^ 2 + ky ^ 2 = 1) :
    0 < pfcSymbol r kx ky := by
  rw [pfcSymbol_preferred_shell hk]; linarith

/-- Explicit linear instability `0 < pfcSymbol (-1 / 2) 1 0` at the benchmark undercooling
parameter `r = -0.5` and unit wave vector `(1, 0)`. -/
theorem pfcSymbol_neg_half_unstable : 0 < pfcSymbol (-1 / 2) 1 0 := by
  unfold pfcSymbol; norm_num

/-- Linear Fourier symbol `λ_{kx,ky} = -ε^2 (kx^2 + ky^2)^2 + (kx^2 + ky^2)` of the
Molecular Beam Epitaxy operator `-ε^2 Δ^2 - Δ`. -/
def mbeSymbol (ε kx ky : ℝ) : ℝ :=
  -ε ^ 2 * (kx ^ 2 + ky ^ 2) ^ 2 + (kx ^ 2 + ky ^ 2)

/-- High-wavenumber damping `mbeSymbol ε kx ky ≤ 0` whenever `1 ≤ ε^2 * (kx^2 + ky^2)`. -/
theorem mbeSymbol_nonpos_of_high_freq {ε kx ky : ℝ} (h : 1 ≤ ε ^ 2 * (kx ^ 2 + ky ^ 2)) :
    mbeSymbol ε kx ky ≤ 0 := by
  unfold mbeSymbol
  have hk2 : 0 ≤ kx ^ 2 + ky ^ 2 := add_nonneg (sq_nonneg kx) (sq_nonneg ky)
  have hmul : kx ^ 2 + ky ^ 2 ≤ (ε ^ 2 * (kx ^ 2 + ky ^ 2)) * (kx ^ 2 + ky ^ 2) :=
    le_mul_of_one_le_left hk2 h
  linarith [show (ε ^ 2 * (kx ^ 2 + ky ^ 2)) * (kx ^ 2 + ky ^ 2) =
    ε ^ 2 * (kx ^ 2 + ky ^ 2) ^ 2 by ring]

/-- Evaluation `mbeSymbol ε 1 1 = 2 - 4 * ε^2` at the fundamental mode `sin x sin y`
(`kx = ky = 1`) used in the manufactured MBE benchmark. -/
theorem mbeSymbol_one_one (ε : ℝ) : mbeSymbol ε 1 1 = 2 - 4 * ε ^ 2 := by
  unfold mbeSymbol; ring

/-- Linear Fourier symbol `λ_{kx,ky} = -L_mob * κ * (kx^2 + ky^2)` of the multi-order-parameter
Fan--Chen grain-growth diffusion operator `L_mob * κ * Δ`. -/
def grainGrowthSymbol (L_mob κ kx ky : ℝ) : ℝ :=
  -L_mob * κ * (kx ^ 2 + ky ^ 2)

/-- Uniform nonpositivity `grainGrowthSymbol L_mob κ kx ky ≤ 0` for `0 ≤ L_mob` and `0 ≤ κ`. -/
theorem grainGrowthSymbol_nonpos {L_mob κ : ℝ} (hL : 0 ≤ L_mob) (hκ : 0 ≤ κ) (kx ky : ℝ) :
    grainGrowthSymbol L_mob κ kx ky ≤ 0 := by
  unfold grainGrowthSymbol
  have hk2 : 0 ≤ kx ^ 2 + ky ^ 2 := add_nonneg (sq_nonneg kx) (sq_nonneg ky)
  have hprod : 0 ≤ L_mob * κ * (kx ^ 2 + ky ^ 2) := mul_nonneg (mul_nonneg hL hκ) hk2
  linarith

end SpectralETDRK4

/-! ### 3. Non-Degenerate Periodic Gaussian CARE-SAV End-to-End Pipeline Witness -/

section PeriodicGaussianPipeline

/-- Strict lower bound `1 < periodizedGaussian1D 2 0 (1 / 2) 0` at the center of a `2`-periodic
Gaussian feature of width `σ = 1 / 2`. -/
theorem periodizedGaussian1D_two_zero_half_gt_one :
    1 < periodizedGaussian1D 2 0 (1 / 2) 0 := by
  rw [periodizedGaussian1D_def]
  have hsum := summable_periodizedGaussian1D (L := 2) two_pos 0 (σ := 1 / 2) (by norm_num) 0
  let S : Finset ℤ := {0, 1}
  have hle := hsum.sum_le_tsum S (fun k _ ↦ Real.exp_nonneg _)
  rw [Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)] at hle
  have h0 : Real.exp (-(0 - 0 + ((0 : ℤ) : ℝ) * 2) ^ 2 / (2 * (1 / 2 : ℝ) ^ 2)) = 1 := by
    norm_num
  have h1 : 0 < Real.exp (-(0 - 0 + ((1 : ℤ) : ℝ) * 2) ^ 2 / (2 * (1 / 2 : ℝ) ^ 2)) :=
    Real.exp_pos _
  linarith

/-- Strict upper bound `periodizedGaussian1D 2 0 (1 / 2) 1 < 1 / 2` at the half-period antipodal
point `x = 1`, establishing strict diagonal dominance of the `2 × 2` periodic Gaussian collocation
matrix. -/
theorem periodizedGaussian1D_two_zero_half_one_lt_half :
    periodizedGaussian1D 2 0 (1 / 2) 1 < 1 / 2 := by
  have hexp2_ge : (81 / 16 : ℝ) ≤ Real.exp 2 := by
    have hhalf : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
      linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have hpow : (3 / 2 : ℝ) ^ 4 ≤ (Real.exp (1 / 2)) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) hhalf 4
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow
    exact hpow
  have hexp_neg2 : Real.exp (-2) ≤ 16 / 81 := by
    rw [Real.exp_neg]
    exact (inv_anti₀ (by norm_num : (0 : ℝ) < 81 / 16) hexp2_ge).trans_eq (by norm_num)
  have hexp8_ge : (9 : ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
  have hexp_neg8 : Real.exp (-8) ≤ 1 / 9 := by
    rw [Real.exp_neg]
    exact (inv_anti₀ (by norm_num : (0 : ℝ) < 9) hexp8_ge).trans_eq (by norm_num)
  let g : ℤ → ℝ := fun k ↦ Real.exp (-(1 - 0 + (k : ℝ) * 2) ^ 2 / (2 * (1 / 2 : ℝ) ^ 2))
  have hg_sum : Summable g :=
    summable_periodizedGaussian1D (L := 2) two_pos 0 (σ := 1 / 2) (by norm_num) 1
  have hg_nat : Summable (fun n : ℕ ↦ g n) := hg_sum.comp_injective Nat.cast_injective
  have hg_symm : (fun n : ℕ ↦ g (-(n + 1))) = fun n : ℕ ↦ g n := by
    ext n; dsimp [g]; congr 2; push_cast; ring
  have hg_neg : Summable (fun n : ℕ ↦ g (-(n + 1))) := hg_symm.symm ▸ hg_nat
  have hgeom : Summable (fun n : ℕ ↦ Real.exp (-2) * (Real.exp (-8)) ^ n) :=
    (summable_geometric_of_lt_one (Real.exp_nonneg _)
      (by linarith : Real.exp (-8) < 1)).mul_left _
  have hgeom_val : (∑' n : ℕ, Real.exp (-2) * (Real.exp (-8)) ^ n) =
      Real.exp (-2) / (1 - Real.exp (-8)) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_nonneg _) (by linarith), div_eq_mul_inv]
  have hhalf_le : Real.exp (-2) / (1 - Real.exp (-8)) ≤ 2 / 9 := by
    have hden : (8 / 9 : ℝ) ≤ 1 - Real.exp (-8) := by linarith
    calc
      Real.exp (-2) / (1 - Real.exp (-8))
        ≤ (16 / 81 : ℝ) / (1 - Real.exp (-8)) :=
          div_le_div_of_nonneg_right hexp_neg2 (by linarith)
      _ ≤ (16 / 81 : ℝ) / (8 / 9) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
      _ = 2 / 9 := by norm_num
  have hterm : ∀ n : ℕ, g n ≤ Real.exp (-2) * (Real.exp (-8)) ^ n := fun n ↦ by
    dsimp only [g]
    rw [Int.cast_natCast, ← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hrew : -(1 - 0 + (n : ℝ) * 2) ^ 2 / (2 * (1 / 2 : ℝ) ^ 2) =
        -2 - 8 * (n : ℝ) - 8 * (n : ℝ) ^ 2 := by ring
    rw [hrew]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [sq_nonneg (n : ℝ)]
  have hnat_le : (∑' n : ℕ, g n) ≤ 2 / 9 :=
    (hg_nat.tsum_le_tsum hterm hgeom).trans (hgeom_val.le.trans hhalf_le)
  rw [periodizedGaussian1D_def]
  change ∑' k : ℤ, g k < 1 / 2
  rw [tsum_of_nat_of_neg_add_one hg_nat hg_neg, hg_symm]
  linarith

private lemma periodizedGaussian1D_two_one_zero :
    periodizedGaussian1D 2 1 (1 / 2) 0 = periodizedGaussian1D 2 0 (1 / 2) 1 := by
  rw [periodizedGaussian1D_def, periodizedGaussian1D_def, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  congr 2; simp only [Equiv.neg_apply, Int.cast_neg]; ring

private lemma periodizedGaussian1D_two_one_one :
    periodizedGaussian1D 2 1 (1 / 2) 1 = periodizedGaussian1D 2 0 (1 / 2) 0 := by
  rw [periodizedGaussian1D_def, periodizedGaussian1D_def]
  refine tsum_congr fun k ↦ ?_
  congr 2; ring

private noncomputable def torusInterpLinearMap {E : Type*} [AddCommGroup E] [Module ℝ E]
    (u₀ u₁ : ∀ _ : Fin 1, AddCircle (2 : ℝ)) (α β : ℝ) (g₀ g₁ : E) :
    ((∀ _ : Fin 1, AddCircle (2 : ℝ)) → ℝ) →ₗ[ℝ] E where
  toFun u := ((α * u u₀ - β * u u₁) / (α ^ 2 - β ^ 2)) • g₀ +
    ((α * u u₁ - β * u u₀) / (α ^ 2 - β ^ 2)) • g₁
  map_add' u v := by
    simp only [Pi.add_apply]
    rw [show (α * (u u₀ + v u₀) - β * (u u₁ + v u₁)) / (α ^ 2 - β ^ 2) =
        (α * u u₀ - β * u u₁) / (α ^ 2 - β ^ 2) + (α * v u₀ - β * v u₁) / (α ^ 2 - β ^ 2) by ring,
      show (α * (u u₁ + v u₁) - β * (u u₀ + v u₀)) / (α ^ 2 - β ^ 2) =
        (α * u u₁ - β * u u₀) / (α ^ 2 - β ^ 2) + (α * v u₁ - β * v u₀) / (α ^ 2 - β ^ 2) by ring,
      add_smul, add_smul]
    abel
  map_smul' c u := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
    congr 2 <;> ring

private lemma span_careBasisFun_eq_of_isUnit {Y : Type*} {M : ℕ} (φ : Fin M → Y → ℝ)
    {T : Matrix (Fin M) (Fin M) ℝ} (hT : IsUnit T) :
    Submodule.span ℝ (Set.range (careBasisFun φ T)) = Submodule.span ℝ (Set.range φ) := by
  refine le_antisymm (careSpace_le_rfSpan φ T) ?_
  rw [Submodule.span_le]
  rintro _ ⟨m_idx, rfl⟩
  have hmul_inv : T * T⁻¹ = 1 :=
    Matrix.mul_nonsing_inv T (Matrix.isUnit_iff_isUnit_det T |>.mp hT)
  have hφ_rep : φ m_idx = ∑ j : Fin M, (T⁻¹ j m_idx) • careBasisFun φ T j := by
    ext u
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, careBasisFun_apply]
    calc
      φ m_idx u = ∑ k : Fin M, φ k u * (if k = m_idx then 1 else 0) := by simp
      _ = ∑ k : Fin M, φ k u * (T * T⁻¹) k m_idx := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [hmul_inv, Matrix.one_apply]
      _ = ∑ k : Fin M, φ k u * ∑ j : Fin M, T k j * T⁻¹ j m_idx := by
            refine Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.mul_apply]
      _ = ∑ k : Fin M, ∑ j : Fin M, φ k u * (T k j * T⁻¹ j m_idx) :=
            Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
      _ = ∑ j : Fin M, ∑ k : Fin M, T⁻¹ j m_idx * (φ k u * T k j) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ j : Fin M, T⁻¹ j m_idx * ∑ k : Fin M, φ k u * T k j :=
            Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hφ_rep]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

private lemma cpqr_circulant_fin2 {A : Matrix (Fin 2) (Fin 2) ℝ} {α β : ℝ}
    (hα : 1 < α) (hβ0 : 0 < β) (hβ : β < 1 / 2)
    (h00 : A 0 0 = α) (h01 : A 0 1 = β) (h10 : A 1 0 = β) (h11 : A 1 1 = α)
    {P_perm : Equiv.Perm (Fin 2)} {Q_qr R : Matrix (Fin 2) (Fin 2) ℝ}
    (hcpqr : IsThinCPQR A P_perm Q_qr R) :
    0 < A.det ∧ IsUnit R ∧ IsUnit (careTransform (P_perm.permMatrix ℝ) R) ∧
      ∀ {τ : ℝ}, 0 < τ → τ ≤ 1 / 2 → cpqrEffectiveDim R τ = 2 := by
  have hdet_pos : 0 < α ^ 2 - β ^ 2 := by nlinarith
  have hAdet : A.det = α ^ 2 - β ^ 2 := by
    rw [Matrix.det_fin_two, h00, h01, h10, h11]; ring
  obtain ⟨hQ_cols, hR_tri, hR_nonneg, _, hAP⟩ := hcpqr
  have hQTQ : Q_qrᵀ * Q_qr = 1 := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.isUnitaryCols_iff.mp hQ_cols
  have hAPT_AP : (A * P_perm.permMatrix ℝ)ᵀ * (A * P_perm.permMatrix ℝ) = Rᵀ * R := by
    rw [hAP, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q_qrᵀ, hQTQ,
      Matrix.one_mul]
  have hR10 : R 1 0 = 0 := hR_tri (by decide : (0 : Fin 2) < 1)
  have hR00_sq : R 0 0 ^ 2 = α ^ 2 + β ^ 2 := by
    have hentry := congrFun (congrFun hAPT_AP 0) 0
    have hlhs : ((A * P_perm.permMatrix ℝ)ᵀ * (A * P_perm.permMatrix ℝ)) 0 0 = α ^ 2 + β ^ 2 := by
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      have hp : ∀ r : Fin 2, (A * P_perm.permMatrix ℝ) r 0 = A r (P_perm.symm 0) := fun r ↦ by
        have h := congrFun (Matrix.vecMul_permMatrix P_perm (v := fun k ↦ A r k)) 0
        simpa only [Matrix.mul_apply, Matrix.vecMul, dotProduct, Function.comp_apply] using h
      simp only [Matrix.transpose_apply, hp]
      rcases Fin.exists_fin_two.mp ⟨P_perm.symm 0, rfl⟩ with h0 | h1
      · rw [h0, h00, h10]; ring
      · rw [h1, h01, h11]; ring
    have hrhs : (Rᵀ * R) 0 0 = R 0 0 ^ 2 := by
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.transpose_apply,
        hR10]; ring
    linarith
  have hdetP_sq : (P_perm.permMatrix ℝ).det * (P_perm.permMatrix ℝ).det = 1 := by
    have hP_sq : P_perm * P_perm = 1 := by
      ext i; fin_cases P_perm <;> fin_cases i <;> rfl
    have hmat_sq : P_perm.permMatrix ℝ * P_perm.permMatrix ℝ = 1 := by
      rw [← Matrix.permMatrix_mul, hP_sq, Matrix.permMatrix_one]
    have hd := congrArg Matrix.det hmat_sq
    rwa [Matrix.det_mul, Matrix.det_one] at hd
  have hdet_RTR : R 0 0 ^ 2 * R 1 1 ^ 2 = (α ^ 2 - β ^ 2) ^ 2 := by
    have hdet_eq := congrArg Matrix.det hAPT_AP
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_mul A (P_perm.permMatrix ℝ), hAdet,
      Matrix.det_mul Rᵀ R, Matrix.det_transpose] at hdet_eq
    have hdetR : R.det = R 0 0 * R 1 1 := by rw [Matrix.det_fin_two, hR10]; ring
    rw [hdetR] at hdet_eq
    linear_combination -hdet_eq + (α ^ 2 - β ^ 2) ^ 2 * hdetP_sq
  have hR00_pos : 0 < R 0 0 := lt_of_le_of_ne (hR_nonneg 0) (Ne.symm fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at hR00_sq; nlinarith)
  have hR11_pos : 0 < R 1 1 := lt_of_le_of_ne (hR_nonneg 1) (Ne.symm fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero, mul_zero] at hdet_RTR; nlinarith)
  have hratio_gt : (1 / 2 : ℝ) < |R 1 1| / |R 0 0| := by
    rw [abs_of_pos hR11_pos, abs_of_pos hR00_pos]
    have hprod_eq : R 0 0 * R 1 1 = α ^ 2 - β ^ 2 :=
      (sq_eq_sq₀ (mul_pos hR00_pos hR11_pos).le hdet_pos.le).mp (by linear_combination hdet_RTR)
    have hdiv : R 1 1 / R 0 0 = (α ^ 2 - β ^ 2) / (α ^ 2 + β ^ 2) := by
      rw [← hprod_eq, ← hR00_sq]; field_simp [hR00_pos.ne']
    rw [hdiv, lt_div_iff₀ (by positivity)]
    nlinarith
  have hR_unit : IsUnit R := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two, hR10, mul_zero, sub_zero,
      isUnit_iff_ne_zero]
    exact mul_ne_zero hR00_pos.ne' hR11_pos.ne'
  have hT_unit : IsUnit (careTransform (P_perm.permMatrix ℝ) R) := by
    rw [careTransform_def]
    have hPK_unit : IsUnit (P_perm.permMatrix ℝ) := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      intro h0; rw [h0, zero_mul] at hdetP_sq; exact zero_ne_one hdetP_sq
    have hRinv_unit : IsUnit R⁻¹ := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_nonsing_inv]
      exact (Matrix.isUnit_iff_isUnit_det R |>.mp hR_unit).ringInverse
    exact hPK_unit.mul hRinv_unit
  refine ⟨hAdet ▸ hdet_pos, hR_unit, hT_unit, fun {τ} _ hτ_half ↦ ?_⟩
  have hτ1 : τ ≤ 1 := hτ_half.trans (by norm_num)
  have h1_mem : (1 : Fin 2) ∈ cpqrThresholdSet R τ :=
    mem_cpqrThresholdSet_iff.mpr (hτ_half.trans hratio_gt.le)
  rw [cpqrEffectiveDim_eq_max_add_one hR00_pos.ne' hτ1]
  have hmax_eq : (cpqrThresholdSet R τ).max' (cpqrThresholdSet_nonempty hR00_pos.ne' hτ1) = 1 :=
    le_antisymm (Fin.le_last _) (Finset.le_max' _ 1 h1_mem)
  rw [hmax_eq]; rfl

private lemma two_node_sav_dissipative_mass_conserving {Y : Type*}
    {Q : QuadratureRule Y 2} {u₀ u₁ : Y}
    (hQn : ∀ q : Fin 2, Q.nodes q = if q = 0 then u₀ else u₁)
    (hQw : ∀ q : Fin 2, Q.weights q = 1)
    {φ ψ : Fin 2 → Y → ℝ} {α β : ℝ}
    (hα : 1 < α) (hβ0 : 0 < β) (hβ : β < 1 / 2)
    (hφ0_u₀ : φ 0 u₀ = α) (hφ0_u₁ : φ 0 u₁ = β)
    (hφ1_u₀ : φ 1 u₀ = β) (hφ1_u₁ : φ 1 u₁ = α)
    (hψ_orth : IsQuadOrthonormal Q ψ)
    (hspan_eq : Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ))
    (shift : Y → Y) (hsh0 : shift u₀ = u₁) (hsh1 : shift u₁ = u₀) :
    ∃ (BG : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 1))
      (m c_init : EuclideanSpace ℝ (Fin 2)) (r₀ : ℝ)
      (b_K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      let L_K := careSAVWeakGramMatrix Q.weights BG
      let G_K := -careSAVWeakGramMatrix Q.weights BG
      IsAdmissibleCARESAVOperators L_K G_K ∧
      1 ≤ careSAVScalarDenom L_K G_K 1 (b_K c_init) ∧
      m ≠ 0 ∧
      G_Kᵀ *ᵥ m.ofLp = 0 ∧
      1 < r₀ ∧
      careSAVDiscreteEnergy L_K 1 (careSAVRollout L_K G_K 1 b_K c_init r₀ 1).1
        (careSAVRollout L_K G_K 1 b_K c_init r₀ 1).2 <
          careSAVDiscreteEnergy L_K 1 c_init r₀ ∧
      ∀ n : ℕ, careSAVDiscreteMass m (careSAVRollout L_K G_K 1 b_K c_init r₀ n).1 =
        careSAVDiscreteMass m c_init := by
  let BG : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun q j ↦ WithLp.toLp 2 (fun _ ↦ ψ j (shift (Q.nodes q)) - ψ j (Q.nodes q))
  let L_K := careSAVWeakGramMatrix Q.weights BG
  let G_K := -careSAVWeakGramMatrix Q.weights BG
  have hAdm : IsAdmissibleCARESAVOperators L_K G_K :=
    isAdmissibleCARESAVOperators_careSAVWeakGramMatrix Q.weights_nonneg Q.weights_nonneg BG BG
  let m : EuclideanSpace ℝ (Fin 2) := careCoeffVec Q ψ (fun _ ↦ 1)
  let w_const : Y → ℝ := (α + β)⁻¹ • (φ 0 + φ 1)
  have hw_const_mem : w_const ∈ Submodule.span ℝ (Set.range ψ) := by
    rw [hspan_eq]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _
      (Submodule.subset_span ⟨0, rfl⟩) (Submodule.subset_span ⟨1, rfl⟩))
  have hw_u₀ : w_const u₀ = 1 := by
    dsimp [w_const]; rw [hφ0_u₀, hφ1_u₀, inv_mul_cancel₀ (by linarith)]
  have hw_u₁ : w_const u₁ = 1 := by
    dsimp [w_const]; rw [hφ0_u₁, hφ1_u₁, add_comm β α, inv_mul_cancel₀ (by linarith)]
  have hm_eq_w : m = careCoeffVec Q ψ w_const := by
    ext i
    rw [careCoeffVec_apply, careCoeffVec_apply, quadInner_def, quadInner_def, Fin.sum_univ_two,
      Fin.sum_univ_two, hQn 0, hQn 1, hQw 0, hQw 1]
    simp only [↓reduceIte, Fin.isValue, one_ne_zero, hw_u₀, hw_u₁]
  have hm_rec : careReconstruct ψ m = w_const := by
    rw [hm_eq_w]; exact careProj_eq_self_of_mem_span hψ_orth hw_const_mem
  have hm_u₀ : careReconstruct ψ m u₀ = 1 := by rw [hm_rec, hw_u₀]
  have hm_u₁ : careReconstruct ψ m u₁ = 1 := by rw [hm_rec, hw_u₁]
  have hm_ne : m ≠ 0 := fun h0 ↦ by
    have hval := hm_u₀
    rw [h0, careReconstruct_zero, Pi.zero_apply] at hval
    exact zero_ne_one hval
  have hBG_rec : ∀ (v : EuclideanSpace ℝ (Fin 2)) (q : Fin 2),
      (∑ j : Fin 2, v.ofLp j • BG q j).ofLp 0 =
        careReconstruct ψ v (shift (Q.nodes q)) - careReconstruct ψ v (Q.nodes q) := fun v q ↦ by
    simp only [BG, Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      careReconstruct_apply]
    ring
  have hm_BG_zero : ∀ q : Fin 2, ∑ i : Fin 2, m.ofLp i • BG q i = 0 := fun q ↦ by
    ext idx
    rw [Subsingleton.elim idx 0, hBG_rec m q, hQn q]
    rcases Fin.exists_fin_two.mp ⟨q, rfl⟩ with rfl | rfl
    · simp only [↓reduceIte, hsh0, hm_u₁, hm_u₀, sub_self, PiLp.zero_apply]
    · simp only [Fin.isValue, one_ne_zero, ↓reduceIte, hsh1, hm_u₀, hm_u₁, sub_self,
        PiLp.zero_apply]
  have hm_ker : G_Kᵀ *ᵥ m.ofLp = 0 :=
    transpose_neg_careSAVWeakGramMatrix_mulVec_eq_zero Q.weights BG hm_BG_zero
  let E_nl : (Y → ℝ) → ℝ :=
    fun v ↦ ∑ q : Fin 2, Q.weights q * ((1 / 4 : ℝ) * (v (Q.nodes q) ^ 2 - 1) ^ 2)
  let U_sav : (Y → ℝ) → (Y → ℝ) :=
    fun v u ↦ (v u ^ 3 - v u) / Real.sqrt (E_nl v + 1)
  let b_K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    careNonlinearVec Q ψ U_sav
  let c_init : EuclideanSpace ℝ (Fin 2) := careCoeffVec Q ψ (φ 0)
  have hc_init_rec : careReconstruct ψ c_init = φ 0 :=
    careProj_eq_self_of_mem_span hψ_orth (hspan_eq.symm ▸ Submodule.subset_span ⟨0, rfl⟩)
  let r₀ : ℝ := Real.sqrt (E_nl (φ 0) + 1)
  have hr₀_gt : 1 < r₀ := by
    have hE_pos : 0 < E_nl (φ 0) := by
      dsimp only [E_nl]
      rw [Fin.sum_univ_two, hQn 0, hQn 1, hQw 0, hQw 1]
      simp only [↓reduceIte, Fin.isValue, one_ne_zero, hφ0_u₀, hφ0_u₁, one_mul]
      have hsq_pos : 0 < (α ^ 2 - 1) ^ 2 := sq_pos_of_pos (by nlinarith)
      have hsq_nn : 0 ≤ (β ^ 2 - 1) ^ 2 := sq_nonneg _
      linarith
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans hr₀_gt
  have hDenom_ge : 1 ≤ careSAVScalarDenom L_K G_K 1 (b_K c_init) :=
    one_le_careSAVScalarDenom hAdm zero_lt_one (b_K c_init)
  refine ⟨BG, m, c_init, r₀, b_K, hAdm, hDenom_ge, hm_ne, hm_ker, hr₀_gt, ?_,
    careSAVDiscreteMass_rollout hAdm hm_ker zero_lt_one b_K c_init r₀⟩
  set step1 := careSAVStep L_K G_K 1 (b_K c_init) c_init r₀
  have hStep1 := isCARESAVStep_careSAVStep hAdm zero_lt_one (b_K c_init) c_init r₀
  have hEdiff := careSAVDiscreteEnergy_sub_eq hAdm.isSymm 1 one_ne_zero hStep1
  rw [careSAVRollout_one]
  change careSAVDiscreteEnergy L_K 1 step1.1 step1.2.2 < careSAVDiscreteEnergy L_K 1 c_init r₀
  have hDiss_strict : dotProduct step1.2.1.ofLp (G_K *ᵥ step1.2.1.ofLp) < 0 := by
    have hG_quad : dotProduct step1.2.1.ofLp (G_K *ᵥ step1.2.1.ofLp) =
        -dotProduct step1.2.1.ofLp (L_K *ᵥ step1.2.1.ofLp) := by
      dsimp only [G_K, L_K]; rw [Matrix.neg_mulVec, dotProduct_neg]
    rw [hG_quad]
    suffices hpos : 0 < dotProduct step1.2.1.ofLp (L_K *ᵥ step1.2.1.ofLp) by linarith
    refine lt_of_le_of_ne (hAdm.dotProduct_mulVec_nonneg step1.2.1.ofLp) (Ne.symm fun h0 ↦ ?_)
    have hLK_d0 : L_K *ᵥ step1.2.1.ofLp = 0 :=
      mulVec_eq_zero_of_posSemidef_of_dotProduct_eq_zero hAdm.posSemidef h0
    have hGK_d0 : G_K *ᵥ step1.2.1.ofLp = 0 := by
      dsimp only [G_K]; change -L_K *ᵥ step1.2.1.ofLp = 0
      rw [Matrix.neg_mulVec, hLK_d0, neg_zero]
    rcases (isCARESAVStep_iff_of_ne_zero one_ne_zero (b_K c_init) c_init r₀
      step1.1 step1.2.1 step1.2.2).mp hStep1 with ⟨hc, hd, hr⟩
    have hc_eq : step1.1 = c_init := sub_eq_zero.mp (by
      rw [hc, one_smul]; ext i; exact congrFun hGK_d0 i)
    have hr_eq : step1.2.2 = r₀ := by
      rw [hc_eq, sub_self, inner_zero_right, mul_zero] at hr; linarith
    have hd_eq : step1.2.1 = L_K.toEuclideanLin c_init + r₀ • b_K c_init := by
      rw [hd, hc_eq, hr_eq, show (1 / 2 : ℝ) • (c_init + c_init) = c_init by module,
        show (1 / 2 : ℝ) * (r₀ + r₀) = r₀ by ring]
    have hd_const : careReconstruct ψ step1.2.1 u₁ = careReconstruct ψ step1.2.1 u₀ := by
      rw [dotProduct_mulVec_careSAVWeakGramMatrix, Fin.sum_univ_two, hQw 0, hQw 1] at h0
      have hnorm0 : ‖∑ j : Fin 2, step1.2.1.ofLp j • BG 0 j‖ ^ 2 = 0 := by
        linarith [sq_nonneg ‖∑ j : Fin 2, step1.2.1.ofLp j • BG 0 j‖,
          sq_nonneg ‖∑ j : Fin 2, step1.2.1.ofLp j • BG 1 j‖]
      have hvec0 : ∑ j : Fin 2, step1.2.1.ofLp j • BG 0 j = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
      have hcomp0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hvec0
      rw [hBG_rec step1.2.1 0, hQn 0] at hcomp0
      simp only [↓reduceIte, hsh0, PiLp.zero_apply] at hcomp0
      exact sub_eq_zero.mp hcomp0
    let v_anti : EuclideanSpace ℝ (Fin 2) := careCoeffVec Q ψ (φ 0 - φ 1)
    have hv_anti_rec : careReconstruct ψ v_anti = φ 0 - φ 1 :=
      careProj_eq_self_of_mem_span hψ_orth (hspan_eq.symm ▸
        Submodule.sub_mem _ (Submodule.subset_span ⟨0, rfl⟩) (Submodule.subset_span ⟨1, rfl⟩))
    have hlhs0 : ⟪v_anti, step1.2.1⟫_ℝ = 0 := by
      rw [← quadInner_careReconstruct hψ_orth, hv_anti_rec, quadInner_def, Fin.sum_univ_two,
        hQn 0, hQn 1, hQw 0, hQw 1]
      simp only [↓reduceIte, Fin.isValue, one_ne_zero, Pi.sub_apply, hφ0_u₀, hφ1_u₀, hφ0_u₁,
        hφ1_u₁, hd_const]; ring
    have hv_anti_decomp : v_anti = (2 : ℝ) • c_init - (α + β) • m := by
      have hfun_eq : φ 0 - φ 1 = (2 : ℝ) • φ 0 - (α + β) • w_const := by
        ext u; dsimp only [w_const, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [← mul_assoc, mul_inv_cancel₀ (by linarith), one_mul]; ring
      dsimp only [v_anti, c_init]
      rw [hfun_eq, careCoeffVec_sub, careCoeffVec_smul, careCoeffVec_smul, ← hm_eq_w]
    have hLK_m_vec : L_K *ᵥ m.ofLp = 0 := by
      have hk := hm_ker; dsimp only [G_K, L_K] at hk ⊢
      rwa [Matrix.transpose_neg, (isSymm_careSAVWeakGramMatrix Q.weights BG).eq,
        Matrix.neg_mulVec, neg_eq_zero] at hk
    have hm_LK_inner : ⟪m, L_K.toEuclideanLin c_init⟫_ℝ = 0 := by
      have hdot : ⟪m, L_K.toEuclideanLin c_init⟫_ℝ =
          dotProduct (L_K *ᵥ m.ofLp) c_init.ofLp := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply]
        calc ∑ i : Fin 2, (L_K *ᵥ c_init.ofLp) i * m.ofLp i
            = dotProduct m.ofLp (L_K *ᵥ c_init.ofLp) := by
                simp only [dotProduct]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
          _ = dotProduct (Matrix.vecMul m.ofLp L_K) c_init.ofLp :=
                Matrix.dotProduct_mulVec m.ofLp L_K c_init.ofLp
          _ = dotProduct (L_Kᵀ *ᵥ m.ofLp) c_init.ofLp := by rw [← Matrix.mulVec_transpose]
          _ = dotProduct (L_K *ᵥ m.ofLp) c_init.ofLp := by rw [hAdm.isSymm.eq]
      rw [hdot, hLK_m_vec, zero_dotProduct]
    have hc_LK_pos : 0 < ⟪c_init, L_K.toEuclideanLin c_init⟫_ℝ := by
      have hdot : ⟪c_init, L_K.toEuclideanLin c_init⟫_ℝ =
          dotProduct c_init.ofLp (L_K *ᵥ c_init.ofLp) := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
          dotProduct]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [hdot, dotProduct_mulVec_careSAVWeakGramMatrix, Fin.sum_univ_two, hQw 0, hQw 1]
      have hnorm0_pos : 0 < ‖∑ j : Fin 2, c_init.ofLp j • BG 0 j‖ ^ 2 := by
        refine sq_pos_of_pos (norm_pos_iff.mpr fun hzero ↦ ?_)
        have hcomp := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hzero
        rw [hBG_rec c_init 0, hQn 0] at hcomp
        simp only [↓reduceIte, hsh0, hc_init_rec, hφ0_u₁, hφ0_u₀, PiLp.zero_apply] at hcomp
        linarith
      linarith [sq_nonneg ‖∑ j : Fin 2, c_init.ofLp j • BG 1 j‖]
    have hLK_pos : 0 < ⟪v_anti, L_K.toEuclideanLin c_init⟫_ℝ := by
      rw [hv_anti_decomp, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        hm_LK_inner, mul_zero, sub_zero]; linarith
    have hb_rec : careReconstruct ψ (b_K c_init) = careProj Q ψ (U_sav (φ 0)) := by
      dsimp only [b_K]; rw [careNonlinearVec_def, hc_init_rec, ← careProj_def]
    have hb_inner_eq : ⟪v_anti, b_K c_init⟫_ℝ = quadInner Q (φ 0 - φ 1) (U_sav (φ 0)) := by
      rw [← quadInner_careReconstruct hψ_orth, hb_rec]
      have horth := quadInner_sub_careProj_eq_zero hψ_orth (U_sav (φ 0))
        (careReconstruct_mem_span ψ v_anti)
      rw [quadInner_sub_left, sub_eq_zero] at horth
      rw [quadInner_comm, ← horth, quadInner_comm, hv_anti_rec]
    have hb_pos : 0 < r₀ * ⟪v_anti, b_K c_init⟫_ℝ := by
      rw [hb_inner_eq, quadInner_def, Fin.sum_univ_two, hQn 0, hQn 1, hQw 0, hQw 1]
      dsimp only [U_sav, Pi.sub_apply]; simp only [↓reduceIte, Fin.isValue, one_ne_zero]
      change 0 < r₀ * (1 * (φ 0 u₀ - φ 1 u₀) * ((φ 0 u₀ ^ 3 - φ 0 u₀) / r₀) +
        1 * (φ 0 u₁ - φ 1 u₁) * ((φ 0 u₁ ^ 3 - φ 0 u₁) / r₀))
      rw [hφ0_u₀, hφ1_u₀, hφ0_u₁, hφ1_u₁, show r₀ * (1 * (α - β) * ((α ^ 3 - α) / r₀) +
          1 * (β - α) * ((β ^ 3 - β) / r₀)) = (α - β) ^ 2 * (α ^ 2 + α * β + β ^ 2 - 1) by
        field_simp [hr₀_pos.ne']; ring]
      exact mul_pos (sq_pos_of_pos (by linarith))
        (by nlinarith [mul_pos (zero_lt_one.trans hα) hβ0, sq_nonneg β])
    have hrhs_pos : 0 < ⟪v_anti, step1.2.1⟫_ℝ := by
      rw [hd_eq, inner_add_right, real_inner_smul_right]; linarith
    linarith
  linarith

/-- Non-degenerate intended-domain end-to-end witness for the CARE-SAV framework on the periodic
torus `∀ _ : Fin 1, AddCircle 2` with `M = 2` distinct periodized Gaussian random features,
`N = 2` distinct quadrature nodes, canonical `L^2` embedding, injective nodal sampling,
constructive greedy CPQR retaining full effective rank `K = 2` for every tolerance
`τ ∈ (0, 1 / 2]`, `Q`-orthonormal CARE basis with unit mass-matrix condition number,
structure-preserving weak-form Gram operators, and a Cahn--Hilliard-type SAV rollout achieving
strict step-1 energy dissipation and exact discrete mass conservation across all time steps. -/
theorem exists_periodicGaussian_careSAV_pipeline :
    let _ : Fact (0 < (2 : ℝ)) := ⟨two_pos⟩
    let X_tor := ∀ _ : Fin 1, AddCircle (2 : ℝ)
    let L_vec : Fin 1 → ℝ := fun _ ↦ 2
    ∃ (c₀ c₁ : EuclideanSpace ℝ (Fin 1))
      (Q : QuadratureRule X_tor 2)
      (φ : Fin 2 → X_tor → ℝ)
      (ι : (X_tor → ℝ) →ₗ[ℝ] Lp ℝ 2 (volume : Measure X_tor))
      (P_perm : Equiv.Perm (Fin 2))
      (Q_qr R : Matrix (Fin 2) (Fin 2) ℝ)
      (BG : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 1))
      (m c_init : EuclideanSpace ℝ (Fin 2))
      (r₀ : ℝ)
      (b_K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      let T := careTransform (P_perm.permMatrix ℝ) R
      let ψ := careBasisFun φ T
      let Ψ := careBasisMatrix (featureMatrix Q φ) T
      let L_K := careSAVWeakGramMatrix Q.weights BG
      let G_K := -careSAVWeakGramMatrix Q.weights BG
      c₀ ≠ c₁ ∧
      φ = ![fun u ↦ periodizedGaussianTorus L_vec c₀ (1 / 2) u,
            fun u ↦ periodizedGaussianTorus L_vec c₁ (1 / 2) u] ∧
      Function.Injective Q.nodes ∧
      0 < (weightedFeatureMatrix Q φ).det ∧
      (∀ v ∈ Submodule.span ℝ (Set.range φ),
        (ι v : X_tor → ℝ) =ᵐ[volume] v) ∧
      IsNodalSamplingInjective Q φ ι ∧
      samplingLiftENNReal Q φ ι < ⊤ ∧
      IsThinCPQR (weightedFeatureMatrix Q φ) P_perm Q_qr R ∧
      (∀ {τ : ℝ}, 0 < τ → τ ≤ 1 / 2 → cpqrEffectiveDim R τ = 2) ∧
      IsQuadOrthonormal Q ψ ∧
      LinearIndependent ℝ ψ ∧
      careMassMatrix Q Ψ = 1 ∧
      (careMassMatrix Q Ψ).l2CondNumber = 1 ∧
      IsAdmissibleCARESAVOperators L_K G_K ∧
      1 ≤ careSAVScalarDenom L_K G_K 1 (b_K c_init) ∧
      m ≠ 0 ∧
      G_Kᵀ *ᵥ m.ofLp = 0 ∧
      1 < r₀ ∧
      careSAVDiscreteEnergy L_K 1 (careSAVRollout L_K G_K 1 b_K c_init r₀ 1).1
        (careSAVRollout L_K G_K 1 b_K c_init r₀ 1).2 <
          careSAVDiscreteEnergy L_K 1 c_init r₀ ∧
      ∀ n : ℕ, careSAVDiscreteMass m (careSAVRollout L_K G_K 1 b_K c_init r₀ n).1 =
        careSAVDiscreteMass m c_init := by
  let : Fact (0 < (2 : ℝ)) := ⟨two_pos⟩
  let X_tor := ∀ _ : Fin 1, AddCircle (2 : ℝ)
  let L_vec : Fin 1 → ℝ := fun _ ↦ 2
  let c₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (0 : ℝ))
  let c₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let u₀ : X_tor := fun _ ↦ ((0 : ℝ) : AddCircle (2 : ℝ))
  let u₁ : X_tor := fun _ ↦ ((1 : ℝ) : AddCircle (2 : ℝ))
  let Q : QuadratureRule X_tor 2 :=
    ⟨fun q ↦ if q = 0 then u₀ else u₁, fun _ ↦ 1, fun _ ↦ one_pos⟩
  let φ : Fin 2 → X_tor → ℝ :=
    ![fun u ↦ periodizedGaussianTorus L_vec c₀ (1 / 2) u,
      fun u ↦ periodizedGaussianTorus L_vec c₁ (1 / 2) u]
  let α : ℝ := periodizedGaussian1D 2 0 (1 / 2) 0
  let β : ℝ := periodizedGaussian1D 2 0 (1 / 2) 1
  have hα_gt : 1 < α := periodizedGaussian1D_two_zero_half_gt_one
  have hβ_lt : β < 1 / 2 := periodizedGaussian1D_two_zero_half_one_lt_half
  have hβ_pos : 0 < β :=
    periodizedGaussian1D_pos (L := 2) two_pos 0 (σ := 1 / 2) (by norm_num) 1
  have hdet_ne : α ^ 2 - β ^ 2 ≠ 0 := by nlinarith
  let g₀ : Lp ℝ 2 (volume : Measure X_tor) := periodizedGaussianTorusLp L_vec c₀ (1 / 2)
  let g₁ : Lp ℝ 2 (volume : Measure X_tor) := periodizedGaussianTorusLp L_vec c₁ (1 / 2)
  let ι := torusInterpLinearMap u₀ u₁ α β g₀ g₁
  have hφ0_u₀ : φ 0 u₀ = α := by
    change periodizedGaussianTorus L_vec c₀ (1 / 2) u₀ = α; dsimp only [u₀, L_vec]
    rw [periodizedGaussianTorus_coe (fun _ : Fin 1 ↦ (2 : ℝ)) c₀ (1 / 2)
      (fun _ : Fin 1 ↦ (0 : ℝ)),
      periodizedGaussianFeature_eq_prod (fun _ ↦ two_pos) c₀ (by norm_num), Fin.prod_univ_one]
  have hφ0_u₁ : φ 0 u₁ = β := by
    change periodizedGaussianTorus L_vec c₀ (1 / 2) u₁ = β; dsimp only [u₁, L_vec]
    rw [periodizedGaussianTorus_coe (fun _ : Fin 1 ↦ (2 : ℝ)) c₀ (1 / 2)
      (fun _ : Fin 1 ↦ (1 : ℝ)),
      periodizedGaussianFeature_eq_prod (fun _ ↦ two_pos) c₀ (by norm_num), Fin.prod_univ_one]
  have hφ1_u₀ : φ 1 u₀ = β := by
    change periodizedGaussianTorus L_vec c₁ (1 / 2) u₀ = β; dsimp only [u₀, L_vec]
    rw [periodizedGaussianTorus_coe (fun _ : Fin 1 ↦ (2 : ℝ)) c₁ (1 / 2)
      (fun _ : Fin 1 ↦ (0 : ℝ)),
      periodizedGaussianFeature_eq_prod (fun _ ↦ two_pos) c₁ (by norm_num), Fin.prod_univ_one]
    exact periodizedGaussian1D_two_one_zero
  have hφ1_u₁ : φ 1 u₁ = α := by
    change periodizedGaussianTorus L_vec c₁ (1 / 2) u₁ = α; dsimp only [u₁, L_vec]
    rw [periodizedGaussianTorus_coe (fun _ : Fin 1 ↦ (2 : ℝ)) c₁ (1 / 2)
      (fun _ : Fin 1 ↦ (1 : ℝ)),
      periodizedGaussianFeature_eq_prod (fun _ ↦ two_pos) c₁ (by norm_num), Fin.prod_univ_one]
    exact periodizedGaussian1D_two_one_one
  have hc_ne : c₀ ≠ c₁ := fun h ↦ by
    have h0 := congrFun (congrArg WithLp.ofLp h) 0; norm_num [c₀, c₁] at h0
  have hu_ne : u₀ ≠ u₁ := fun h ↦ by
    have hval : φ 0 u₀ = φ 0 u₁ := congrArg (φ 0) h; rw [hφ0_u₀, hφ0_u₁] at hval; linarith
  have hnodes_inj : Function.Injective Q.nodes :=
    Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨fun _ ↦ rfl, fun h ↦ absurd h hu_ne⟩,
      Fin.forall_fin_two.mpr ⟨fun h ↦ absurd h.symm hu_ne, fun _ ↦ rfl⟩⟩
  have hA00 : weightedFeatureMatrix Q φ 0 0 = α := by
    rw [weightedFeatureMatrix_apply]; dsimp [Q]; rw [Real.sqrt_one, one_mul, hφ0_u₀]
  have hA01 : weightedFeatureMatrix Q φ 0 1 = β := by
    rw [weightedFeatureMatrix_apply]; dsimp [Q]; rw [Real.sqrt_one, one_mul, hφ1_u₀]
  have hA10 : weightedFeatureMatrix Q φ 1 0 = β := by
    rw [weightedFeatureMatrix_apply]; dsimp [Q]; rw [Real.sqrt_one, one_mul, hφ0_u₁]
  have hA11 : weightedFeatureMatrix Q φ 1 1 = α := by
    rw [weightedFeatureMatrix_apply]; dsimp [Q]; rw [Real.sqrt_one, one_mul, hφ1_u₁]
  have hι_φ0 : ι (φ 0) = g₀ := by
    change ((α * φ 0 u₀ - β * φ 0 u₁) / (α ^ 2 - β ^ 2)) • g₀ +
      ((α * φ 0 u₁ - β * φ 0 u₀) / (α ^ 2 - β ^ 2)) • g₁ = g₀
    rw [hφ0_u₀, hφ0_u₁, show α * α - β * β = α ^ 2 - β ^ 2 by ring, div_self hdet_ne,
      show α * β - β * α = 0 by ring, zero_div, one_smul, zero_smul, add_zero]
  have hι_φ1 : ι (φ 1) = g₁ := by
    change ((α * φ 1 u₀ - β * φ 1 u₁) / (α ^ 2 - β ^ 2)) • g₀ +
      ((α * φ 1 u₁ - β * φ 1 u₀) / (α ^ 2 - β ^ 2)) • g₁ = g₁
    rw [hφ1_u₀, hφ1_u₁, show α * β - β * α = 0 by ring, zero_div,
      show α * α - β * β = α ^ 2 - β ^ 2 by ring, div_self hdet_ne, zero_smul, one_smul, zero_add]
  have hι_ae : ∀ v ∈ Submodule.span ℝ (Set.range φ), (ι v : X_tor → ℝ) =ᵐ[volume] v := fun v hv ↦
    Submodule.span_induction (p := fun w _ ↦ (ι w : X_tor → ℝ) =ᵐ[volume] w)
      (by rintro _ ⟨j, rfl⟩; rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
          · rw [hι_φ0]; exact coeFn_periodizedGaussianTorusLp L_vec c₀ (1 / 2)
          · rw [hι_φ1]; exact coeFn_periodizedGaussianTorusLp L_vec c₁ (1 / 2))
      (by rw [map_zero]; exact Lp.coeFn_zero ℝ 2 (volume : Measure X_tor))
      (fun u w _ _ hu hw ↦ by rw [map_add]; exact (Lp.coeFn_add (ι u) (ι w)).trans (hu.add hw))
      (fun s u _ hu ↦ by rw [map_smul]; exact (Lp.coeFn_smul s (ι u)).trans (hu.const_smul s)) hv
  have hinj : IsNodalSamplingInjective Q φ ι := fun v _ hv_quad ↦ by
    rw [← norm_weightedEvalVec, norm_eq_zero] at hv_quad
    have hv0 : v u₀ = 0 := by
      simpa [weightedEvalVec_apply, Q] using
        congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) hv_quad
    have hv1 : v u₁ = 0 := by
      simpa [weightedEvalVec_apply, Q] using
        congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 1) hv_quad
    have hι0 : ι v = 0 := by
      change ((α * v u₀ - β * v u₁) / (α ^ 2 - β ^ 2)) • g₀ +
        ((α * v u₁ - β * v u₀) / (α ^ 2 - β ^ 2)) • g₁ = 0
      rw [hv0, hv1]; simp
    rw [hι0, norm_zero]
  have hlift_lt : samplingLiftENNReal Q φ ι < ⊤ :=
    (bddAbove_samplingLift_and_norm_le Q φ ι hinj).2.1
  obtain ⟨P_perm, Q_qr, R, hcpqr, _⟩ := exists_cpqr (le_rfl : 2 ≤ 2) (weightedFeatureMatrix Q φ)
  obtain ⟨hAdet_pos, hR_unit, hT_unit, hK_dim⟩ :=
    cpqr_circulant_fin2 hα_gt hβ_pos hβ_lt hA00 hA01 hA10 hA11 hcpqr
  have hlead : sqrtWeightMatrix Q * featureMatrix Q φ * P_perm.permMatrix ℝ = Q_qr * R := by
    rw [← weightedFeatureMatrix_def]; exact hcpqr.2.2.2.2
  let T_wit := careTransform (P_perm.permMatrix ℝ) R
  have hψ_orth : IsQuadOrthonormal Q (careBasisFun φ T_wit) :=
    isQuadOrthonormal_careBasisFun Q φ hlead hcpqr.1 hR_unit
  have hψ_li : LinearIndependent ℝ (careBasisFun φ T_wit) :=
    linearIndependent_careBasisFun Q φ hlead hcpqr.1 hR_unit
  have hmass : careMassMatrix Q (careBasisMatrix (featureMatrix Q φ) T_wit) = 1 :=
    careMassMatrix_eq_one Q φ hlead hcpqr.1 hR_unit
  have hcond : (careMassMatrix Q (careBasisMatrix (featureMatrix Q φ) T_wit)).l2CondNumber = 1 :=
    l2CondNumber_careMassMatrix Q φ hlead hcpqr.1 hR_unit
  have hu₀_add : u₀ + u₁ = u₁ := by
    ext i
    change ((0 : ℝ) : AddCircle (2 : ℝ)) + ((1 : ℝ) : AddCircle (2 : ℝ)) =
      ((1 : ℝ) : AddCircle (2 : ℝ))
    rw [← AddCircle.coe_add, zero_add]
  have hu₁_add : u₁ + u₁ = u₀ := by
    ext i
    change ((1 : ℝ) : AddCircle (2 : ℝ)) + ((1 : ℝ) : AddCircle (2 : ℝ)) =
      ((0 : ℝ) : AddCircle (2 : ℝ))
    rw [← AddCircle.coe_add, show (1 : ℝ) + 1 = 2 by norm_num, AddCircle.coe_period]; simp
  obtain ⟨BG, m, c_init, r₀, b_K, hAdm, hDenom_ge, hm_ne, hm_ker, hr₀_gt, hDiss, hMassCons⟩ :=
    two_node_sav_dissipative_mass_conserving (fun _ ↦ rfl) (fun _ ↦ rfl)
      hα_gt hβ_pos hβ_lt hφ0_u₀ hφ0_u₁ hφ1_u₀ hφ1_u₁ hψ_orth
      (span_careBasisFun_eq_of_isUnit φ hT_unit) (fun u ↦ u + u₁) hu₀_add hu₁_add
  exact ⟨c₀, c₁, Q, φ, ι, P_perm, Q_qr, R, BG, m, c_init, r₀, b_K,
    hc_ne, rfl, hnodes_inj, hAdet_pos, hι_ae, hinj, hlift_lt, hcpqr, hK_dim,
    hψ_orth, hψ_li, hmass, hcond, hAdm, hDenom_ge, hm_ne, hm_ker, hr₀_gt, hDiss, hMassCons⟩

end PeriodicGaussianPipeline

end Papers.arxiv_2608_25300
