module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guodong Sun, Samir M. Perlaza, Philippe
   Mary, Jean-Marie Gorce, "Optimization of Sparse VLSF Codes for Short-Packet Transmission via
   Saddlepoint Methods", arXiv:2604.16049 (v1), https://arxiv.org/abs/2604.16049v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Channel Saddlepoint Optimization for AWGN, BSC, and BEC Channels

This module formalizes Section III-A, Section III-B, and Appendix A of
Guodong Sun, Samir M. Perlaza, Philippe Mary, and Jean-Marie Gorce,
*"Optimization of Sparse VLSF Codes for Short-Packet Transmission via Saddlepoint Methods"*
(`arXiv:2604.16049v1`).

## Main declarations

1. **Section III-A & Appendix A (AWGN Channel, Eq. (13)–(16), (24)–(27), Lemma 1)**:
   - Single-letter AWGN information density `awgnInfoDensity` (Eq. (13)) and its exact derivation
     as the log-likelihood ratio of canonical Gaussian densities `ProbabilityTheory.gaussianPDFReal`
     (`log_div_gaussianPDFReal_eq_awgnInfoDensity`).
   - Shifted information density `awgnShiftedInfoDensity` (Eq. (24)) and shifted threshold
     `awgnShiftedThreshold` (Eq. (14)), with threshold-crossing event equivalence
     `sum_awgnInfoDensity_lt_iff`.
   - Appendix A normalized variables `awgnNormV`, `awgnNormW`, correlation coefficient
     `awgnCorrCoeff`, second-moment and covariance identities, $2 \times 2$ quadratic-form matrix
     `awgnQuadMatrix` and covariance matrix `awgnCovMatrix`, quadratic-form representation
     `awgnShiftedInfoDensity_eq_quadForm` (Eq. (24)), and determinant MGF identity
     `det_awgn_mgf_matrix` / `rpow_neg_half_det_awgn_eq_awgnSingleMGF` (Eq. (25)).
   - Lemma 1 (Eq. (15)–(16), (26)–(27)): shifted CGF `awgnShiftedCGF`, open region of convergence
     `awgnROC` (`isOpen_awgnROC`), first and second derivatives `awgnShiftedCGFDeriv` and
     `awgnShiftedCGFSecondDeriv`, strict convexity on `awgnROC`, closed-form saddlepoint
     `awgnSaddlepoint` and its smooth rationalized form `awgnSaddlepointSmooth`, membership in
     `awgnROC` (`awgnSaddlepoint_mem_awgnROC`), and existence and uniqueness of the saddlepoint
     equation solution in `awgnROC` (`awgnShiftedCGFDeriv_awgnSaddlepoint`,
     `awgnSaddlepoint_unique_in_awgnROC`).
   - Probabilistic proofs of Appendix A Eq. (25)–(26) and Lemma 1 Eq. (15)–(16) on canonical
     `ProbabilityTheory.mgf`, `ProbabilityTheory.cgf`, and `ProbabilityTheory.gaussianReal`:
     exponential integrability (`mem_integrableExpSet_awgnShiftedInfoDensity`), single-letter MGF
     identities (`mgf_awgnShiftedInfoDensity`, `mgf_awgnShiftedInfoDensity_eq_det_rpow`),
     single-letter and $n$-letter i.i.d. CGF identities (`cgf_awgnShiftedInfoDensity`,
     `cgf_sum_awgnShiftedInfoDensity`), CGF differentiability on `awgnROC`
     (`hasDerivAt_cgf_sum_awgnShiftedInfoDensity`, `deriv_cgf_sum_awgnShiftedInfoDensity`),
     complete probabilistic Lemma 1 (`lemma1_awgn_cgf_and_saddlepoint`), and non-vacuity
     construction of the i.i.d. Gaussian AWGN model (`exists_awgn_iid_model`).

2. **Section III-B (BSC and BEC Channels and Lattice Overshoot, Eq. (17)–(20))**:
   - BSC information density values `bscInfoHigh`, `bscInfoLow` (Eq. (17)), lattice step size
     `bscStepSize`, shifted CGF `bscShiftedCGF` (Eq. (18)) and its derivation from canonical
     `ProbabilityTheory.cgf` on `ProbabilityTheory.bernoulliMeasure`
     (`nsmul_cgf_bscShifted_eq_bscShiftedCGF`), derivative `bscShiftedCGFDeriv`, and closed-form
     saddlepoint `bscSaddlepoint` (Eq. (19)) with exactness and uniqueness proofs
     (`bscShiftedCGFDeriv_bscSaddlepoint`, `bscSaddlepoint_unique`).
   - BEC information density (Eq. (20)), CGF `becCGF`, derivation from `ProbabilityTheory.cgf` on
     `ProbabilityTheory.bernoulliMeasure` (`nsmul_cgf_bec_eq_becCGF`), derivative `becCGFDeriv`,
     and closed-form saddlepoint `becSaddlepoint` with exactness and uniqueness proofs
     (`becCGFDeriv_becSaddlepoint`, `becSaddlepoint_unique`).
   - Lattice overshoot analysis (`smallestLatticePoint`, `latticeOvershoot`), step-size bounds
     $D \in [0, h)$ (`bsc_latticeOvershoot_mem_Ico`), CDF sandwich inequalities, and exactness of
     the lattice threshold replacement for almost-surely lattice-valued cumulative information
     density $S_n$ (`measureReal_lt_eq_measureReal_lt_smallestLatticePoint`).

## Source correspondence

- Section III-A (`3_optimization.tex`, lines 5–49, Lemma 1, Eq. (13)–(16)).
- Section III-B (`3_optimization.tex`, lines 50–92, Eq. (17)–(20)).
- Appendix A (`6_appendix.tex`, lines 1–48, Eq. (24)–(27)).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Matrix
open scoped ENNReal NNReal ProbabilityTheory unitInterval

namespace Papers.arxiv_2604_16049

/-! ## Section III-A & Appendix A: AWGN Channel and Lemma 1 -/

/-- Single-letter AWGN information density (Section III-A, Eq. (13), `eq:awgn`),
$$Z = \frac{1}{2}\log(1 + p_0) + \frac{1}{2}\left(\frac{y^2}{p_0 + 1} - (y - x)^2\right),$$
for normalized SNR `p₀`, transmitted symbol `x`, and received symbol `y`. -/
def awgnInfoDensity (p₀ x y : ℝ) : ℝ :=
  (1 / 2) * Real.log (1 + p₀) + (1 / 2) * (y ^ 2 / (p₀ + 1) - (y - x) ^ 2)

/-- The single-letter AWGN information density Eq. (13) equals the log-likelihood ratio
$\log \frac{f_{Y|X}(y|x)}{f_Y(y)}$ of the conditional Gaussian density $\mathcal{N}(x, 1)$
and marginal output Gaussian density $\mathcal{N}(0, p_0 + 1)$ expressed via canonical
`ProbabilityTheory.gaussianPDFReal`. -/
theorem log_div_gaussianPDFReal_eq_awgnInfoDensity {p₀ : ℝ} (hp₀ : 0 < p₀) (x y : ℝ) :
    Real.log (gaussianPDFReal x 1 y /
      gaussianPDFReal 0 (⟨p₀ + 1, by linarith⟩ : ℝ≥0) y) = awgnInfoDensity p₀ x y := by
  have hp1 : 0 < p₀ + 1 := by linarith
  have h2pi : 0 < 2 * π := by positivity
  have hsqrt_num : 0 < √(2 * π) := Real.sqrt_pos.mpr h2pi
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  change Real.log (((√(2 * π))⁻¹ * rexp (-(y - x) ^ 2 / 2)) /
      ((√(2 * π * (p₀ + 1)))⁻¹ * rexp (-y ^ 2 / (2 * (p₀ + 1))))) =
    awgnInfoDensity p₀ x y
  have h_ratio :
      ((√(2 * π))⁻¹ * rexp (-(y - x) ^ 2 / 2)) /
        ((√(2 * π * (p₀ + 1)))⁻¹ * rexp (-y ^ 2 / (2 * (p₀ + 1)))) =
      √(p₀ + 1) * rexp ((1 / 2) * (y ^ 2 / (p₀ + 1) - (y - x) ^ 2)) := by
    rw [ mul_div_mul_comm, Real.sqrt_mul h2pi.le, ← Real.exp_sub]
    have h_exp_arg : -(y - x) ^ 2 / 2 - -y ^ 2 / (2 * (p₀ + 1)) =
        (1 / 2) * (y ^ 2 / (p₀ + 1) - (y - x) ^ 2) := by
      field_simp [hp1.ne']
      ring
    rw [h_exp_arg]
    have h_nz1 : √(2 * π) ≠ 0 := hsqrt_num.ne'
    have h_nz2 : √(p₀ + 1) ≠ 0 := (Real.sqrt_pos.mpr hp1).ne'
    field_simp [h_nz1, h_nz2]
  rw [h_ratio, Real.log_mul (Real.sqrt_pos.mpr hp1).ne' (Real.exp_pos _).ne',
    Real.log_sqrt hp1.le, Real.log_exp, awgnInfoDensity, add_comm (1 : ℝ) p₀]
  ring

/-- Shifted single-letter AWGN information density $\tilde{Z} = Z - \frac{1}{2}\log(1 + p_0)$
expressed in terms of signal $x$ and additive noise $w = y - x$ (Appendix A, Eq. (24), `Eq:def_U`):
$$\tilde{Z} = \frac{1}{2}\left(\frac{(x + w)^2}{p_0 + 1} - w^2\right).$$ -/
def awgnShiftedInfoDensity (p₀ x n_noise : ℝ) : ℝ :=
  (1 / 2) * ((x + n_noise) ^ 2 / (p₀ + 1) - n_noise ^ 2)

/-- Subtracting $\frac{1}{2}\log(1 + p_0)$ from `awgnInfoDensity p₀ x (x + n_noise)` yields
`awgnShiftedInfoDensity p₀ x n_noise` (Section III-A line 14 and Appendix A Eq. (24)). -/
theorem awgnInfoDensity_sub_half_log (p₀ x n_noise : ℝ) :
    awgnInfoDensity p₀ x (x + n_noise) - (1 / 2) * Real.log (1 + p₀) =
      awgnShiftedInfoDensity p₀ x n_noise := by
  unfold awgnInfoDensity awgnShiftedInfoDensity
  ring

/-- Shifted decoding threshold at blocklength $n$ (Section III-A, Eq. (14), `eq:tilde_gamma_awgn`):
$$\tilde{\gamma}_n = \gamma - \frac{n}{2}\log(1 + p_0).$$ -/
def awgnShiftedThreshold (p₀ : ℝ) (n : ℕ) (γ : ℝ) : ℝ :=
  γ - ((n : ℝ) / 2) * Real.log (1 + p₀)

/-- The cumulative shifted information density $\tilde{S}_n = \sum_{i=1}^n \tilde{Z}_i$ equals
$S_n - \frac{n}{2}\log(1 + p_0)$. -/
theorem sum_awgnShiftedInfoDensity_eq (p₀ : ℝ) {n : ℕ} (x w : Fin n → ℝ) :
    ∑ i : Fin n, awgnShiftedInfoDensity p₀ (x i) (w i) =
      (∑ i : Fin n, awgnInfoDensity p₀ (x i) (x i + w i)) -
        ((n : ℝ) / 2) * Real.log (1 + p₀) := by
  simp_rw [← awgnInfoDensity_sub_half_log, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Threshold crossing equivalence for the AWGN channel:
$\sum_{i=1}^n Z_i < \gamma \iff \sum_{i=1}^n \tilde{Z}_i < \tilde{\gamma}_n$ (Eq. (14)). -/
theorem sum_awgnInfoDensity_lt_iff (p₀ : ℝ) {n : ℕ} (x w : Fin n → ℝ) (γ : ℝ) :
    (∑ i : Fin n, awgnInfoDensity p₀ (x i) (x i + w i)) < γ ↔
      (∑ i : Fin n, awgnShiftedInfoDensity p₀ (x i) (w i)) < awgnShiftedThreshold p₀ n γ := by
  rw [sum_awgnShiftedInfoDensity_eq, awgnShiftedThreshold]
  exact (sub_lt_sub_iff_right (((n : ℝ) / 2) * Real.log (1 + p₀))).symm

/-- Normalized signal-plus-noise variable $V = \frac{X + N}{\sqrt{p_0 + 1}}$
(Appendix A, line 8). -/
def awgnNormV (p₀ x w : ℝ) : ℝ :=
  (x + w) / Real.sqrt (p₀ + 1)

/-- Normalized noise variable $W = N$ (Appendix A, line 8). -/
def awgnNormW (_x w : ℝ) : ℝ := w

/-- Correlation coefficient $\rho = \mathrm{cov}(V, W) = \sqrt{\frac{1}{p_0 + 1}}$ between
$V = \frac{X + N}{\sqrt{p_0 + 1}}$ and $W = N$ (Appendix A, line 9). -/
def awgnCorrCoeff (p₀ : ℝ) : ℝ :=
  Real.sqrt (1 / (p₀ + 1))

/-- For $p_0 > -1$, $(\mathrm{awgnCorrCoeff}\;p_0)^2 = \frac{1}{p_0 + 1}$. -/
theorem sq_awgnCorrCoeff {p₀ : ℝ} (hp₀ : -1 < p₀) :
    (awgnCorrCoeff p₀) ^ 2 = 1 / (p₀ + 1) := by
  unfold awgnCorrCoeff
  have hp1 : 0 < p₀ + 1 := by linarith
  exact Real.sq_sqrt (by positivity)

/-- For $p_0 > -1$, $1 - (\mathrm{awgnCorrCoeff}\;p_0)^2 = \frac{p_0}{p_0 + 1}$. -/
theorem one_sub_sq_awgnCorrCoeff {p₀ : ℝ} (hp₀ : -1 < p₀) :
    1 - (awgnCorrCoeff p₀) ^ 2 = p₀ / (p₀ + 1) := by
  have hp1 : p₀ + 1 ≠ 0 := by linarith
  rw [sq_awgnCorrCoeff hp₀]
  field_simp [hp1]
  ring

/-- On any measure space $(\Omega, \mu)$, if $X$ and $N$ have mean zero, then
$V = \frac{X + N}{\sqrt{p_0 + 1}}$ has mean zero (Appendix A, line 8). -/
theorem integral_awgnNormV_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X N : Ω → ℝ} (p₀ : ℝ) (hX : Integrable X μ) (hN : Integrable N μ)
    (hX0 : ∫ ω, X ω ∂μ = 0) (hN0 : ∫ ω, N ω ∂μ = 0) :
    ∫ ω, awgnNormV p₀ (X ω) (N ω) ∂μ = 0 := by
  unfold awgnNormV
  simp_rw [div_eq_mul_inv]
  rw [integral_mul_const, integral_add hX hN, hX0, hN0, add_zero, zero_mul]

/-- On any measure space $(\Omega, \mu)$, if $\mathbb{E}[X^2] = p_0$, $\mathbb{E}[N^2] = 1$,
and $\mathbb{E}[X N] = 0$, then $\mathbb{E}[V^2] = 1$ for $p_0 > -1$ (Appendix A, line 8). -/
theorem integral_sq_awgnNormV_eq_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X N : Ω → ℝ} {p₀ : ℝ} (hp₀ : -1 < p₀)
    (hX2 : Integrable (fun ω ↦ (X ω) ^ 2) μ)
    (hN2 : Integrable (fun ω ↦ (N ω) ^ 2) μ)
    (hXN : Integrable (fun ω ↦ X ω * N ω) μ)
    (hEX2 : ∫ ω, (X ω) ^ 2 ∂μ = p₀)
    (hEN2 : ∫ ω, (N ω) ^ 2 ∂μ = 1)
    (hEXN : ∫ ω, X ω * N ω ∂μ = 0) :
    ∫ ω, (awgnNormV p₀ (X ω) (N ω)) ^ 2 ∂μ = 1 := by
  have hp1 : 0 < p₀ + 1 := by linarith
  unfold awgnNormV
  have h2XN : Integrable (fun ω ↦ 2 * (X ω * N ω)) μ := hXN.const_mul 2
  have h12 : Integrable (fun ω ↦ (X ω) ^ 2 + 2 * (X ω * N ω)) μ := hX2.add h2XN
  have h_eq : (fun ω ↦ ((X ω + N ω) / √(p₀ + 1)) ^ 2) =
      fun ω ↦ ((X ω) ^ 2 + 2 * (X ω * N ω) + (N ω) ^ 2) * (p₀ + 1)⁻¹ := by
    ext ω
    rw [div_pow, Real.sq_sqrt hp1.le, div_eq_mul_inv]
    ring
  rw [h_eq, integral_mul_const, integral_add h12 hN2,
    integral_add hX2 h2XN, integral_const_mul, hEX2, hEXN, hEN2]
  field_simp [hp1.ne']
  ring

/-- On any measure space $(\Omega, \mu)$, if $\mathbb{E}[N^2] = 1$ and $\mathbb{E}[X N] = 0$,
then the covariance $\mathbb{E}[V W]$ equals $\mathrm{awgnCorrCoeff}\;p_0$
for $p_0 > -1$ (Appendix A, lines 9–13). -/
theorem integral_awgnNormV_mul_noise_eq_awgnCorrCoeff {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X N : Ω → ℝ} {p₀ : ℝ} (hp₀ : -1 < p₀)
    (hN2 : Integrable (fun ω ↦ (N ω) ^ 2) μ)
    (hXN : Integrable (fun ω ↦ X ω * N ω) μ)
    (hEN2 : ∫ ω, (N ω) ^ 2 ∂μ = 1)
    (hEXN : ∫ ω, X ω * N ω ∂μ = 0) :
    ∫ ω, awgnNormV p₀ (X ω) (N ω) * N ω ∂μ = awgnCorrCoeff p₀ := by
  have hp1 : 0 < p₀ + 1 := by linarith
  unfold awgnNormV awgnCorrCoeff
  have h_eq : (fun ω ↦ (X ω + N ω) / √(p₀ + 1) * N ω) =
      fun ω ↦ (X ω * N ω + (N ω) ^ 2) * (√(p₀ + 1))⁻¹ := by
    ext ω
    rw [div_eq_mul_inv]
    ring
  rw [h_eq, integral_mul_const, integral_add hXN hN2, hEXN, hEN2, zero_add, one_mul,
    one_div, Real.sqrt_inv]

/-- Diagonal $2 \times 2$ matrix of the quadratic form in Appendix A Eq. (24):
$$A = \begin{pmatrix} \frac{1}{2} & 0 \\ 0 & -\frac{1}{2} \end{pmatrix}.$$ -/
def awgnQuadMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![1 / 2, 0], ![0, -(1 / 2)]]

/-- Covariance matrix of the correlated standard normal pair $(V, W)$ in Appendix A Eq. (25):
$$\Sigma(\rho) = \begin{pmatrix} 1 & \rho \\ \rho & 1 \end{pmatrix}.$$ -/
def awgnCovMatrix (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![1, ρ], ![ρ, 1]]

/-- Evaluation of the quadratic form $u^\top A u = \frac{1}{2}(v^2 - w^2)$ for $u = (v, w)^\top$
(Appendix A, Eq. (24)). -/
theorem dotProduct_awgnQuadMatrix (v w : ℝ) :
    dotProduct ![v, w] (awgnQuadMatrix.mulVec ![v, w]) = (1 / 2) * (v ^ 2 - w ^ 2) := by
  simp [awgnQuadMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- For $p_0 > -1$, the shifted information density $\tilde{Z}$ equals $\frac{1}{2}(V^2 - W^2)$
(Appendix A, Eq. (24)). -/
theorem awgnShiftedInfoDensity_eq_half_sq_sub_sq {p₀ : ℝ} (hp₀ : -1 < p₀) (x w : ℝ) :
    awgnShiftedInfoDensity p₀ x w = (1 / 2) * ((awgnNormV p₀ x w) ^ 2 - w ^ 2) := by
  have hp1 : 0 < p₀ + 1 := by linarith
  unfold awgnShiftedInfoDensity awgnNormV
  rw [div_pow, Real.sq_sqrt hp1.le]

/-- For $p_0 > -1$, $\tilde{Z}$ equals the $2 \times 2$ matrix quadratic form
$\begin{pmatrix} V & W \end{pmatrix} A \begin{pmatrix} V \\ W \end{pmatrix}$
(Appendix A, Eq. (24)). -/
theorem awgnShiftedInfoDensity_eq_quadForm {p₀ : ℝ} (hp₀ : -1 < p₀) (x w : ℝ) :
    awgnShiftedInfoDensity p₀ x w =
      dotProduct ![awgnNormV p₀ x w, w] (awgnQuadMatrix.mulVec ![awgnNormV p₀ x w, w]) := by
  rw [dotProduct_awgnQuadMatrix, awgnShiftedInfoDensity_eq_half_sq_sub_sq hp₀]

/-- Determinant identity for the quadratic-form MGF matrix in Appendix A Eq. (25)
(`Eq:constraint_AWGN`):
$\det(I - 2s\,\Sigma(\rho) A) = 1 - s^2 (1 - \rho^2)$. -/
theorem det_one_sub_two_smul_awgnCovMatrix_mul_awgnQuadMatrix (ρ s : ℝ) :
    Matrix.det (1 - (2 * s) • (awgnCovMatrix ρ * awgnQuadMatrix)) =
      1 - s ^ 2 * (1 - ρ ^ 2) := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, smul_eq_mul]
  simp [awgnCovMatrix, awgnQuadMatrix]
  ring

/-- Specialization of the Appendix A Eq. (25) determinant to $\rho = \mathrm{awgnCorrCoeff}\;p_0$:
$$\det\left(I - 2s\,\Sigma(\rho) A\right) = 1 - \frac{p_0 s^2}{p_0 + 1}.$$ -/
theorem det_awgn_mgf_matrix {p₀ : ℝ} (hp₀ : -1 < p₀) (s : ℝ) :
    Matrix.det (1 - (2 * s) • (awgnCovMatrix (awgnCorrCoeff p₀) * awgnQuadMatrix)) =
      1 - p₀ * s ^ 2 / (p₀ + 1) := by
  rw [det_one_sub_two_smul_awgnCovMatrix_mul_awgnQuadMatrix, one_sub_sq_awgnCorrCoeff hp₀]
  ring

/-- Single-letter MGF $M_{\tilde{Z}}(s) = \frac{1}{\sqrt{1 - \frac{p_0 s^2}{p_0 + 1}}}$ of the
shifted AWGN information density (Appendix A, Eq. (25), `Eq:constraint_AWGN`). -/
def awgnSingleMGF (p₀ s : ℝ) : ℝ :=
  1 / Real.sqrt (1 - p₀ * s ^ 2 / (p₀ + 1))

/-- Region of convergence $|s| < \sqrt{\frac{p_0 + 1}{p_0}}$ of the AWGN MGF and CGF
(Appendix A, line 36). -/
def awgnROC (p₀ : ℝ) : Set ℝ :=
  {s : ℝ | |s| < Real.sqrt ((p₀ + 1) / p₀)}

/-- Characterization of the AWGN region of convergence: for $p_0 > 0$,
$s \in \mathrm{awgnROC}\;p_0 \iff 1 - \frac{p_0 s^2}{p_0 + 1} > 0$. -/
theorem mem_awgnROC_iff {p₀ s : ℝ} (hp₀ : 0 < p₀) :
    s ∈ awgnROC p₀ ↔ 0 < 1 - p₀ * s ^ 2 / (p₀ + 1) := by
  have hp1 : 0 < p₀ + 1 := by linarith
  change |s| < Real.sqrt ((p₀ + 1) / p₀) ↔ 0 < 1 - p₀ * s ^ 2 / (p₀ + 1)
  rw [← Real.sqrt_sq_eq_abs, Real.sqrt_lt_sqrt_iff (sq_nonneg s), sub_pos,
    div_lt_iff₀ hp1, lt_div_iff₀ hp₀, one_mul, mul_comm (s ^ 2) p₀]

/-- Equivalently, for $p_0 > 0$, $s \in \mathrm{awgnROC}\;p_0 \iff p_0 s^2 < p_0 + 1$. -/
theorem mem_awgnROC_iff_mul_sq_lt {p₀ s : ℝ} (hp₀ : 0 < p₀) :
    s ∈ awgnROC p₀ ↔ p₀ * s ^ 2 < p₀ + 1 := by
  have hp1 : 0 < p₀ + 1 := by linarith
  rw [mem_awgnROC_iff hp₀, sub_pos, div_lt_one hp1]

/-- For $s \in \mathrm{awgnROC}\;p_0$, the $(-1/2)$-power of the determinant in Appendix A Eq. (25)
equals `awgnSingleMGF p₀ s`. -/
theorem rpow_neg_half_det_awgn_eq_awgnSingleMGF {p₀ : ℝ} (hp₀ : 0 < p₀) {s : ℝ}
    (hs : s ∈ awgnROC p₀) :
    (Matrix.det (1 - (2 * s) • (awgnCovMatrix (awgnCorrCoeff p₀) * awgnQuadMatrix))) ^
      (-(1 / 2 : ℝ)) = awgnSingleMGF p₀ s := by
  have h_pos : 0 < 1 - p₀ * s ^ 2 / (p₀ + 1) := (mem_awgnROC_iff hp₀).mp hs
  rw [det_awgn_mgf_matrix (by linarith), Real.rpow_neg h_pos.le, ← Real.sqrt_eq_rpow,
    awgnSingleMGF, one_div]

/-- Shifted AWGN cumulant-generating function at blocklength $n$
(Section III-A Lemma 1 Eq. (15) and Appendix A Eq. (26)):
$$K_{\tilde{S}_n}(s) = -\frac{n}{2}\log\left(1 - \frac{p_0 s^2}{p_0 + 1}\right).$$ -/
def awgnShiftedCGF (p₀ : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  -((n : ℝ) / 2) * Real.log (1 - p₀ * s ^ 2 / (p₀ + 1))

/-- Appendix A Eq. (26): for $s \in \mathrm{awgnROC}\;p_0$,
$\log\left((M_{\tilde{Z}}(s))^n\right) = K_{\tilde{S}_n}(s)$. -/
theorem awgnShiftedCGF_eq_log_mgf_pow {p₀ : ℝ} (hp₀ : 0 < p₀) (n : ℕ) {s : ℝ}
    (hs : s ∈ awgnROC p₀) :
    Real.log ((awgnSingleMGF p₀ s) ^ n) = awgnShiftedCGF p₀ n s := by
  have h_pos : 0 < 1 - p₀ * s ^ 2 / (p₀ + 1) := (mem_awgnROC_iff hp₀).mp hs
  unfold awgnSingleMGF awgnShiftedCGF
  rw [Real.log_pow, one_div, Real.log_inv, Real.log_sqrt h_pos.le]
  ring

/-- First derivative $K_{\tilde{S}_n}'(s) = \frac{n p_0 s}{(p_0 + 1) - p_0 s^2}$ of the shifted
AWGN CGF (Appendix A, line 41). -/
def awgnShiftedCGFDeriv (p₀ : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  (n : ℝ) * p₀ * s / ((p₀ + 1) - p₀ * s ^ 2)

/-- Second derivative
$K_{\tilde{S}_n}''(s) = \frac{n p_0 ((p_0 + 1) + p_0 s^2)}{((p_0 + 1) - p_0 s^2)^2}$
of the shifted AWGN CGF. -/
def awgnShiftedCGFSecondDeriv (p₀ : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  (n : ℝ) * p₀ * ((p₀ + 1) + p₀ * s ^ 2) / ((p₀ + 1) - p₀ * s ^ 2) ^ 2

/-- For $p_0 > 0$ and $s \in \mathrm{awgnROC}\;p_0$, `awgnShiftedCGF p₀ n` has derivative
`awgnShiftedCGFDeriv p₀ n s` at `s` (Appendix A, line 41). -/
theorem hasDerivAt_awgnShiftedCGF {p₀ : ℝ} (hp₀ : 0 < p₀) (n : ℕ) {s : ℝ}
    (hs : s ∈ awgnROC p₀) :
    HasDerivAt (awgnShiftedCGF p₀ n) (awgnShiftedCGFDeriv p₀ n s) s := by
  have hp1 : 0 < p₀ + 1 := by linarith
  have h_pos : 0 < 1 - p₀ * s ^ 2 / (p₀ + 1) := (mem_awgnROC_iff hp₀).mp hs
  have h_den : (p₀ + 1) - p₀ * s ^ 2 ≠ 0 := by
    have hlt := (mem_awgnROC_iff_mul_sq_lt hp₀).mp hs
    linarith
  have h_inner : HasDerivAt (fun t : ℝ ↦ 1 - p₀ * t ^ 2 / (p₀ + 1))
      (-(2 * p₀ * s / (p₀ + 1))) s := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := by
      simpa using (hasDerivAt_pow 2 s)
    have h2 : HasDerivAt (fun t : ℝ ↦ p₀ * t ^ 2 / (p₀ + 1))
        (p₀ * (2 * s) / (p₀ + 1)) s := by
      simpa [mul_div_assoc] using (h1.const_mul p₀).div_const (p₀ + 1)
    convert (hasDerivAt_const s (1 : ℝ)).sub h2 using 1
    ring
  have h_log := h_inner.log h_pos.ne'
  have h_full := h_log.const_mul (-((n : ℝ) / 2))
  unfold awgnShiftedCGF awgnShiftedCGFDeriv
  convert h_full using 1
  have h_sub : 1 - p₀ * s ^ 2 / (p₀ + 1) = ((p₀ + 1) - p₀ * s ^ 2) / (p₀ + 1) := by
    field_simp [hp1.ne']
  rw [h_sub]
  field_simp [hp1.ne', h_den]

/-- Derivative formula `deriv (awgnShiftedCGF p₀ n) s = awgnShiftedCGFDeriv p₀ n s` on
`awgnROC p₀`. -/
theorem deriv_awgnShiftedCGF {p₀ : ℝ} (hp₀ : 0 < p₀) (n : ℕ) {s : ℝ}
    (hs : s ∈ awgnROC p₀) :
    deriv (awgnShiftedCGF p₀ n) s = awgnShiftedCGFDeriv p₀ n s :=
  (hasDerivAt_awgnShiftedCGF hp₀ n hs).deriv

/-- For $p_0 > 0$ and $s \in \mathrm{awgnROC}\;p_0$, `awgnShiftedCGFDeriv p₀ n` has derivative
`awgnShiftedCGFSecondDeriv p₀ n s` at `s`. -/
theorem hasDerivAt_awgnShiftedCGFDeriv {p₀ : ℝ} (hp₀ : 0 < p₀) (n : ℕ) {s : ℝ}
    (hs : s ∈ awgnROC p₀) :
    HasDerivAt (awgnShiftedCGFDeriv p₀ n) (awgnShiftedCGFSecondDeriv p₀ n s) s := by
  have hlt : p₀ * s ^ 2 < p₀ + 1 := (mem_awgnROC_iff_mul_sq_lt hp₀).mp hs
  have h_den : (p₀ + 1) - p₀ * s ^ 2 ≠ 0 := by linarith
  have h_num : HasDerivAt (fun t : ℝ ↦ (n : ℝ) * p₀ * t) ((n : ℝ) * p₀) s := by
    simpa using (hasDerivAt_id s).const_mul ((n : ℝ) * p₀)
  have h_denom : HasDerivAt (fun t : ℝ ↦ (p₀ + 1) - p₀ * t ^ 2) (-(2 * p₀ * s)) s := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := by
      simpa using (hasDerivAt_pow 2 s)
    convert (hasDerivAt_const s (p₀ + 1)).sub (h1.const_mul p₀) using 1
    ring
  unfold awgnShiftedCGFDeriv awgnShiftedCGFSecondDeriv
  convert h_num.div h_denom h_den using 1
  congr 1
  ring

/-- Second derivative formula
`deriv (awgnShiftedCGFDeriv p₀ n) s = awgnShiftedCGFSecondDeriv p₀ n s` on `awgnROC p₀`. -/
theorem deriv_awgnShiftedCGFDeriv {p₀ : ℝ} (hp₀ : 0 < p₀) (n : ℕ) {s : ℝ}
    (hs : s ∈ awgnROC p₀) :
    deriv (awgnShiftedCGFDeriv p₀ n) s = awgnShiftedCGFSecondDeriv p₀ n s :=
  (hasDerivAt_awgnShiftedCGFDeriv hp₀ n hs).deriv

/-- Strict positivity of the second derivative $K_{\tilde{S}_n}''(s) > 0$ on `awgnROC p₀` for
$p_0 > 0$ and $n > 0$ (strict convexity of the CGF). -/
theorem awgnShiftedCGFSecondDeriv_pos {p₀ : ℝ} (hp₀ : 0 < p₀) {n : ℕ} (hn : 0 < n)
    {s : ℝ} (hs : s ∈ awgnROC p₀) :
    0 < awgnShiftedCGFSecondDeriv p₀ n s := by
  have hlt : p₀ * s ^ 2 < p₀ + 1 := (mem_awgnROC_iff_mul_sq_lt hp₀).mp hs
  have h_den : 0 < (p₀ + 1) - p₀ * s ^ 2 := by linarith
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold awgnShiftedCGFSecondDeriv
  positivity

/-- Value of the shifted AWGN CGF at $s = 0$: $K_{\tilde{S}_n}(0) = 0$. -/
@[simp]
theorem awgnShiftedCGF_zero (p₀ : ℝ) (n : ℕ) : awgnShiftedCGF p₀ n 0 = 0 := by
  simp [awgnShiftedCGF]

/-- Value of the first derivative at $s = 0$: $K_{\tilde{S}_n}'(0) = 0$. -/
@[simp]
theorem awgnShiftedCGFDeriv_zero (p₀ : ℝ) (n : ℕ) : awgnShiftedCGFDeriv p₀ n 0 = 0 := by
  simp [awgnShiftedCGFDeriv]

/-- Value of the second derivative at $s = 0$:
$K_{\tilde{S}_n}''(0) = \mathrm{Var}(\tilde{S}_n) = \frac{n p_0}{p_0 + 1}$. -/
theorem awgnShiftedCGFSecondDeriv_zero {p₀ : ℝ} (hp₀ : -1 < p₀) (n : ℕ) :
    awgnShiftedCGFSecondDeriv p₀ n 0 = (n : ℝ) * p₀ / (p₀ + 1) := by
  have hp1 : p₀ + 1 ≠ 0 := by linarith
  unfold awgnShiftedCGFSecondDeriv
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, sub_zero]
  field_simp [hp1]

/-- Closed-form AWGN saddlepoint (Section III-A Lemma 1 Eq. (16), `eq:tilde_s_awgn`, and
Appendix A Eq. (27)):
$$\hat{s}(\tilde{\gamma}) =
\frac{-n + \sqrt{n^2 + 4\tilde{\gamma}^2(p_0 + 1)/p_0}}{2\tilde{\gamma}}.$$ -/
def awgnSaddlepoint (p₀ : ℝ) (n : ℕ) (γ_tilde : ℝ) : ℝ :=
  (-(n : ℝ) + Real.sqrt ((n : ℝ) ^ 2 + 4 * γ_tilde ^ 2 * (p₀ + 1) / p₀)) / (2 * γ_tilde)

/-- Rationalized form of the AWGN saddlepoint (smooth across $\tilde{\gamma} = 0$):
$$\hat{s}_{\mathrm{smooth}}(\tilde{\gamma}) =
\frac{2\tilde{\gamma}(p_0 + 1)/p_0}{n + \sqrt{n^2 + 4\tilde{\gamma}^2(p_0 + 1)/p_0}}.$$ -/
def awgnSaddlepointSmooth (p₀ : ℝ) (n : ℕ) (γ_tilde : ℝ) : ℝ :=
  (2 * γ_tilde * (p₀ + 1) / p₀) /
    ((n : ℝ) + Real.sqrt ((n : ℝ) ^ 2 + 4 * γ_tilde ^ 2 * (p₀ + 1) / p₀))

/-- At $\tilde{\gamma} = 0$, the smooth rationalized saddlepoint evaluates to $0$. -/
@[simp]
theorem awgnSaddlepointSmooth_zero (p₀ : ℝ) (n : ℕ) :
    awgnSaddlepointSmooth p₀ n 0 = 0 := by
  simp [awgnSaddlepointSmooth]

/-- **Lemma 1, Part 1 (Rationalized Form)**: For $p_0 > 0$ and $\tilde{\gamma} \ne 0$,
`awgnSaddlepoint p₀ n γ_tilde = awgnSaddlepointSmooth p₀ n γ_tilde`. -/
theorem awgnSaddlepoint_eq_awgnSaddlepointSmooth {p₀ : ℝ} (hp₀ : 0 < p₀) (n : ℕ)
    {γ_tilde : ℝ} (hγ : γ_tilde ≠ 0) :
    awgnSaddlepoint p₀ n γ_tilde = awgnSaddlepointSmooth p₀ n γ_tilde := by
  have hp1 : 0 < p₀ + 1 := by linarith
  have h_rad_pos : 0 < (n : ℝ) ^ 2 + 4 * γ_tilde ^ 2 * (p₀ + 1) / p₀ := by
    have : 0 < 4 * γ_tilde ^ 2 * (p₀ + 1) / p₀ := by positivity
    positivity
  have h_sqrt_pos : 0 < Real.sqrt ((n : ℝ) ^ 2 + 4 * γ_tilde ^ 2 * (p₀ + 1) / p₀) :=
    Real.sqrt_pos.mpr h_rad_pos
  have h_denom_pos :
      0 < (n : ℝ) + Real.sqrt ((n : ℝ) ^ 2 + 4 * γ_tilde ^ 2 * (p₀ + 1) / p₀) := by
    positivity
  unfold awgnSaddlepoint awgnSaddlepointSmooth
  rw [div_eq_div_iff (mul_ne_zero two_ne_zero hγ) h_denom_pos.ne']
  have h_sq : (Real.sqrt ((n : ℝ) ^ 2 + 4 * γ_tilde ^ 2 * (p₀ + 1) / p₀)) ^ 2 =
      (n : ℝ) ^ 2 + 4 * γ_tilde ^ 2 * (p₀ + 1) / p₀ :=
    Real.sq_sqrt h_rad_pos.le
  linear_combination h_sq

/-- Continuity of `awgnSaddlepointSmooth p₀ n` on all of $\mathbb{R}$ for $p_0 > 0$ and $n > 0$. -/
theorem continuous_awgnSaddlepointSmooth {p₀ : ℝ} (hp₀ : 0 < p₀) {n : ℕ} (hn : 0 < n) :
    Continuous (awgnSaddlepointSmooth p₀ n) := by
  have hp1 : 0 < p₀ + 1 := by linarith
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold awgnSaddlepointSmooth
  refine Continuous.div (by fun_prop) (by fun_prop) (fun γ ↦ ?_)
  have h_sqrt_nonneg : 0 ≤ Real.sqrt ((n : ℝ) ^ 2 + 4 * γ ^ 2 * (p₀ + 1) / p₀) :=
    Real.sqrt_nonneg _
  linarith

/-- Key algebraic identity for the AWGN saddlepoint $\hat{s}$:
$$(p_0 + 1) - p_0 \hat{s}^2 =
\frac{2 n (p_0 + 1)}{n + \sqrt{n^2 + 4\tilde{\gamma}^2(p_0 + 1)/p_0}}.$$ -/
theorem awgn_denom_at_awgnSaddlepoint {p₀ : ℝ} (hp₀ : 0 < p₀) (n : ℕ)
    {γ_tilde : ℝ} (hγ : γ_tilde ≠ 0) :
    (p₀ + 1) - p₀ * (awgnSaddlepoint p₀ n γ_tilde) ^ 2 =
      2 * (n : ℝ) * (p₀ + 1) /
        ((n : ℝ) + Real.sqrt ((n : ℝ) ^ 2 + 4 * γ_tilde ^ 2 * (p₀ + 1) / p₀)) := by
  have hp1 : 0 < p₀ + 1 := by linarith
  set R := Real.sqrt ((n : ℝ) ^ 2 + 4 * γ_tilde ^ 2 * (p₀ + 1) / p₀)
  have h_rad_pos : 0 < (n : ℝ) ^ 2 + 4 * γ_tilde ^ 2 * (p₀ + 1) / p₀ := by
    have : 0 < 4 * γ_tilde ^ 2 * (p₀ + 1) / p₀ := by positivity
    positivity
  have hR_pos : 0 < R := Real.sqrt_pos.mpr h_rad_pos
  have h_denom_pos : 0 < (n : ℝ) + R := by positivity
  have hp0_ne : p₀ ≠ 0 := hp₀.ne'
  have h_d_ne : (n : ℝ) + R ≠ 0 := h_denom_pos.ne'
  have hR_sq : R ^ 2 = (n : ℝ) ^ 2 + 4 * γ_tilde ^ 2 * (p₀ + 1) / p₀ :=
    Real.sq_sqrt h_rad_pos.le
  have hR_sq' : R ^ 2 * p₀ = (n : ℝ) ^ 2 * p₀ + 4 * γ_tilde ^ 2 * (p₀ + 1) := by
    rw [hR_sq]
    field_simp [hp0_ne]
  rw [awgnSaddlepoint_eq_awgnSaddlepointSmooth hp₀ n hγ]
  unfold awgnSaddlepointSmooth
  change (p₀ + 1) - p₀ * ((2 * γ_tilde * (p₀ + 1) / p₀) / ((n : ℝ) + R)) ^ 2 =
    2 * (n : ℝ) * (p₀ + 1) / ((n : ℝ) + R)
  rw [div_pow, sub_eq_iff_eq_add]
  field_simp [hp0_ne, h_d_ne]
  linear_combination hR_sq'

/-- **Lemma 1, Part 2 (Membership in Region of Convergence)**: For $p_0 > 0$, $n > 0$, and
$\tilde{\gamma} \ne 0$, the closed-form saddlepoint lies strictly inside the region of convergence:
`awgnSaddlepoint p₀ n γ_tilde ∈ awgnROC p₀`. -/
theorem awgnSaddlepoint_mem_awgnROC {p₀ : ℝ} (hp₀ : 0 < p₀) {n : ℕ} (hn : 0 < n)
    {γ_tilde : ℝ} (hγ : γ_tilde ≠ 0) :
    awgnSaddlepoint p₀ n γ_tilde ∈ awgnROC p₀ := by
  have hp1 : 0 < p₀ + 1 := by linarith
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [mem_awgnROC_iff_mul_sq_lt hp₀, ← sub_pos, awgn_denom_at_awgnSaddlepoint hp₀ n hγ]
  have h_rad_pos : 0 < (n : ℝ) ^ 2 + 4 * γ_tilde ^ 2 * (p₀ + 1) / p₀ := by
    have : 0 < 4 * γ_tilde ^ 2 * (p₀ + 1) / p₀ := by positivity
    positivity
  have hR_pos : 0 < Real.sqrt ((n : ℝ) ^ 2 + 4 * γ_tilde ^ 2 * (p₀ + 1) / p₀) :=
    Real.sqrt_pos.mpr h_rad_pos
  positivity

/-- **Lemma 1, Part 3a (Exact Saddlepoint Solution)**: For $p_0 > 0$, $n > 0$, and
$\tilde{\gamma} \ne 0$, the closed-form saddlepoint $\hat{s}$ satisfies the saddlepoint equation
$K_{\tilde{S}_n}'(\hat{s}) = \tilde{\gamma}$ (Section III-A Lemma 1 Eq. (16) and Appendix A
lines 41–45). -/
theorem awgnShiftedCGFDeriv_awgnSaddlepoint {p₀ : ℝ} (hp₀ : 0 < p₀) {n : ℕ} (hn : 0 < n)
    {γ_tilde : ℝ} (hγ : γ_tilde ≠ 0) :
    awgnShiftedCGFDeriv p₀ n (awgnSaddlepoint p₀ n γ_tilde) = γ_tilde := by
  have hp1 : 0 < p₀ + 1 := by linarith
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h_rad_pos : 0 < (n : ℝ) ^ 2 + 4 * γ_tilde ^ 2 * (p₀ + 1) / p₀ := by
    have : 0 < 4 * γ_tilde ^ 2 * (p₀ + 1) / p₀ := by positivity
    positivity
  have hR_pos : 0 < Real.sqrt ((n : ℝ) ^ 2 + 4 * γ_tilde ^ 2 * (p₀ + 1) / p₀) :=
    Real.sqrt_pos.mpr h_rad_pos
  have h_d_ne :
      (n : ℝ) + Real.sqrt ((n : ℝ) ^ 2 + 4 * γ_tilde ^ 2 * (p₀ + 1) / p₀) ≠ 0 := by
    linarith
  unfold awgnShiftedCGFDeriv
  rw [awgn_denom_at_awgnSaddlepoint hp₀ n hγ,
    awgnSaddlepoint_eq_awgnSaddlepointSmooth hp₀ n hγ]
  unfold awgnSaddlepointSmooth
  field_simp [hp₀.ne', hp1.ne', hn'.ne', h_d_ne]

/-- **Lemma 1, Part 3b (Uniqueness in the Region of Convergence)**: For $p_0 > 0$, $n > 0$,
$\tilde{\gamma} \ne 0$, and $s \in \mathrm{awgnROC}\;p_0$,
$K_{\tilde{S}_n}'(s) = \tilde{\gamma} \iff s = \mathrm{awgnSaddlepoint}\;p_0\;n\;\tilde{\gamma}$. -/
theorem awgnSaddlepoint_unique_in_awgnROC {p₀ : ℝ} (hp₀ : 0 < p₀) {n : ℕ} (hn : 0 < n)
    {γ_tilde : ℝ} (hγ : γ_tilde ≠ 0) {s : ℝ} (hs : s ∈ awgnROC p₀) :
    awgnShiftedCGFDeriv p₀ n s = γ_tilde ↔ s = awgnSaddlepoint p₀ n γ_tilde := by
  refine ⟨fun h_eq ↦ ?_, fun h_s ↦ h_s ▸ awgnShiftedCGFDeriv_awgnSaddlepoint hp₀ hn hγ⟩
  have hp1 : 0 < p₀ + 1 := by linarith
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlt : p₀ * s ^ 2 < p₀ + 1 := (mem_awgnROC_iff_mul_sq_lt hp₀).mp hs
  have h_den_pos : 0 < (p₀ + 1) - p₀ * s ^ 2 := by linarith
  unfold awgnShiftedCGFDeriv at h_eq
  have h_poly : (n : ℝ) * p₀ * s = γ_tilde * ((p₀ + 1) - p₀ * s ^ 2) :=
    (div_eq_iff h_den_pos.ne').mp h_eq
  have h_gamma_s_pos : 0 < γ_tilde * s := by
    have h1 : (n : ℝ) * p₀ * (γ_tilde * s) = γ_tilde ^ 2 * ((p₀ + 1) - p₀ * s ^ 2) := by
      linear_combination γ_tilde * h_poly
    have h2 : 0 < γ_tilde ^ 2 * ((p₀ + 1) - p₀ * s ^ 2) :=
      mul_pos (sq_pos_of_ne_zero hγ) h_den_pos
    have h3 : 0 < (n : ℝ) * p₀ := mul_pos hn' hp₀
    exact pos_of_mul_pos_right (h1.symm ▸ h2) h3.le
  have h_lhs_pos : 0 < 2 * γ_tilde * s + (n : ℝ) := by linarith
  set R := Real.sqrt ((n : ℝ) ^ 2 + 4 * γ_tilde ^ 2 * (p₀ + 1) / p₀)
  have h_rad_pos : 0 < (n : ℝ) ^ 2 + 4 * γ_tilde ^ 2 * (p₀ + 1) / p₀ := by
    have : 0 < 4 * γ_tilde ^ 2 * (p₀ + 1) / p₀ := by positivity
    positivity
  have hR_pos : 0 < R := Real.sqrt_pos.mpr h_rad_pos
  have h_sq_eq : (2 * γ_tilde * s + (n : ℝ)) ^ 2 = R ^ 2 := by
    rw [Real.sq_sqrt h_rad_pos.le]
    have hp0_ne : p₀ ≠ 0 := hp₀.ne'
    apply mul_right_cancel₀ hp0_ne
    calc
      (2 * γ_tilde * s + (n : ℝ)) ^ 2 * p₀
          = (n : ℝ) ^ 2 * p₀ + 4 * γ_tilde ^ 2 * (p₀ + 1) +
              4 * γ_tilde * ((n : ℝ) * p₀ * s - γ_tilde * ((p₀ + 1) - p₀ * s ^ 2)) := by ring
      _ = (n : ℝ) ^ 2 * p₀ + 4 * γ_tilde ^ 2 * (p₀ + 1) := by
          rw [h_poly, sub_self, mul_zero, add_zero]
      _ = ((n : ℝ) ^ 2 + 4 * γ_tilde ^ 2 * (p₀ + 1) / p₀) * p₀ := by
          field_simp [hp0_ne]
  have h_lin : 2 * γ_tilde * s + (n : ℝ) = R :=
    (sq_eq_sq₀ h_lhs_pos.le hR_pos.le).mp h_sq_eq
  unfold awgnSaddlepoint
  change s = (-(n : ℝ) + R) / (2 * γ_tilde)
  rw [eq_div_iff (mul_ne_zero two_ne_zero hγ)]
  linarith

/-! ### Probabilistic Derivation of AWGN MGF, CGF, and Lemma 1 (Eq. (15)–(16), (25)–(26)) -/

/-- The region of convergence `awgnROC p₀` is an open subset of $\mathbb{R}$. -/
theorem isOpen_awgnROC (p₀ : ℝ) : IsOpen (awgnROC p₀) :=
  isOpen_Iio.preimage continuous_abs

private lemma awgn_roc_linear_pos {p₀ s : ℝ} (hp₀ : 0 < p₀) (hs : s ∈ awgnROC p₀) :
    0 < p₀ + 1 + p₀ * s := by
  have h_mul_lt : p₀ * s ^ 2 < p₀ + 1 := (mem_awgnROC_iff_mul_sq_lt hp₀).mp hs
  have h1 : p₀ * (p₀ * s ^ 2) < p₀ * (p₀ + 1) := mul_lt_mul_of_pos_left h_mul_lt hp₀
  have h2 : (p₀ * s) ^ 2 < (p₀ + 1) ^ 2 := by nlinarith
  nlinarith

private lemma awgn_exponent_complete_square {p₀ s : ℝ} (hp₀ : 0 < p₀) (hs : s ∈ awgnROC p₀)
    (x w : ℝ) :
    -(x ^ 2 / (2 * p₀)) - w ^ 2 / 2 + s * awgnShiftedInfoDensity p₀ x w =
      -((p₀ + 1 + p₀ * s) / (2 * (p₀ + 1))) * (w - s * x / (p₀ + 1 + p₀ * s)) ^ 2 -
        ((p₀ + 1 - p₀ * s ^ 2) / (2 * p₀ * (p₀ + 1 + p₀ * s))) * x ^ 2 := by
  have hp1 : 0 < p₀ + 1 := by linarith
  have hlin : 0 < p₀ + 1 + p₀ * s := awgn_roc_linear_pos hp₀ hs
  unfold awgnShiftedInfoDensity
  field_simp [hp₀.ne', hp1.ne', hlin.ne']
  ring

private lemma lintegral_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-b * x ^ 2)) = ENNReal.ofReal (Real.sqrt (π / b)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq hb)
    (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le), integral_gaussian]

private lemma awgn_gaussian_norm_const_eq {p₀ s : ℝ} (hp₀ : 0 < p₀) (hs : s ∈ awgnROC p₀) :
    (Real.sqrt (2 * π * p₀))⁻¹ * (Real.sqrt (2 * π))⁻¹ *
      Real.sqrt (π / ((p₀ + 1 + p₀ * s) / (2 * (p₀ + 1)))) *
      Real.sqrt (π / ((p₀ + 1 - p₀ * s ^ 2) / (2 * p₀ * (p₀ + 1 + p₀ * s)))) =
      awgnSingleMGF p₀ s := by
  have hp1 : 0 < p₀ + 1 := by linarith
  have hlin : 0 < p₀ + 1 + p₀ * s := awgn_roc_linear_pos hp₀ hs
  have hquad : 0 < p₀ + 1 - p₀ * s ^ 2 := by
    have := (mem_awgnROC_iff_mul_sq_lt hp₀).mp hs
    linarith
  have hroc : 0 < 1 - p₀ * s ^ 2 / (p₀ + 1) := (mem_awgnROC_iff hp₀).mp hs
  set a : ℝ := (p₀ + 1 + p₀ * s) / (2 * (p₀ + 1))
  set b : ℝ := (p₀ + 1 - p₀ * s ^ 2) / (2 * p₀ * (p₀ + 1 + p₀ * s))
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have h_lhs_nonneg :
      0 ≤ (Real.sqrt (2 * π * p₀))⁻¹ * (Real.sqrt (2 * π))⁻¹ *
        Real.sqrt (π / a) * Real.sqrt (π / b) := by positivity
  have h_rhs_nonneg : 0 ≤ awgnSingleMGF p₀ s := by
    unfold awgnSingleMGF
    positivity
  refine (sq_eq_sq₀ h_lhs_nonneg h_rhs_nonneg).mp ?_
  unfold awgnSingleMGF
  rw [mul_pow, mul_pow, mul_pow, inv_pow, inv_pow, div_pow, one_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt hroc.le]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  simp only [a, b]
  field_simp [hp₀.ne', hp1.ne', hlin.ne', hquad.ne', hroc.ne', hpi]

private lemma lintegral_exp_awgnShiftedInfoDensity_prod {p₀ s : ℝ} (hp₀ : 0 < p₀)
    (hs : s ∈ awgnROC p₀) :
    ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (Real.exp (s * awgnShiftedInfoDensity p₀ p.1 p.2))
      ∂((gaussianReal 0 ⟨p₀, hp₀.le⟩).prod (gaussianReal 0 1)) =
      ENNReal.ofReal (awgnSingleMGF p₀ s) := by
  have hp1 : 0 < p₀ + 1 := by linarith
  have hlin : 0 < p₀ + 1 + p₀ * s := awgn_roc_linear_pos hp₀ hs
  have hquad : 0 < p₀ + 1 - p₀ * s ^ 2 := by
    have := (mem_awgnROC_iff_mul_sq_lt hp₀).mp hs
    linarith
  set v : ℝ≥0 := ⟨p₀, hp₀.le⟩
  have hv : v ≠ 0 := by
    intro h
    have : p₀ = 0 := congrArg NNReal.toReal h
    linarith
  set a : ℝ := (p₀ + 1 + p₀ * s) / (2 * (p₀ + 1))
  set b : ℝ := (p₀ + 1 - p₀ * s ^ 2) / (2 * p₀ * (p₀ + 1 + p₀ * s))
  set c : ℝ := (Real.sqrt (2 * π * p₀))⁻¹ * (Real.sqrt (2 * π))⁻¹
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hc : 0 ≤ c := by positivity
  have h_meas_prod :
      Measurable (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (Real.exp (s * awgnShiftedInfoDensity p₀ p.1 p.2))) := by
    unfold awgnShiftedInfoDensity
    fun_prop
  rw [lintegral_prod _ h_meas_prod.aemeasurable,
    gaussianReal_of_var_ne_zero 0 hv, gaussianReal_of_var_ne_zero 0 one_ne_zero]
  have h_inner_meas : ∀ x : ℝ,
      Measurable (fun w : ℝ ↦
        ENNReal.ofReal (Real.exp (s * awgnShiftedInfoDensity p₀ x w))) := fun x ↦ by
    unfold awgnShiftedInfoDensity
    fun_prop
  simp_rw [lintegral_withDensity_eq_lintegral_mul volume (measurable_gaussianPDF 0 1)
    (h_inner_meas _)]
  have h_outer_meas :
      Measurable (fun x : ℝ ↦
        ∫⁻ w : ℝ, (gaussianPDF 0 1 * fun w ↦
          ENNReal.ofReal (Real.exp (s * awgnShiftedInfoDensity p₀ x w))) w) := by
    have h1 : Measurable (fun p : ℝ × ℝ ↦
        gaussianPDF 0 1 p.2 *
          ENNReal.ofReal (Real.exp (s * awgnShiftedInfoDensity p₀ p.1 p.2))) :=
      ((measurable_gaussianPDF 0 1).comp measurable_snd).mul h_meas_prod
    exact h1.lintegral_prod_right'
  rw [lintegral_withDensity_eq_lintegral_mul volume (measurable_gaussianPDF 0 v) h_outer_meas]
  have hv_coe : (v : ℝ) = p₀ := rfl
  have h_step1 : ∀ x : ℝ,
      (gaussianPDF 0 v * fun x ↦
        ∫⁻ w : ℝ, (gaussianPDF 0 1 * fun w ↦
          ENNReal.ofReal (Real.exp (s * awgnShiftedInfoDensity p₀ x w))) w) x =
      ENNReal.ofReal (c * Real.exp (-b * x ^ 2)) * ENNReal.ofReal (Real.sqrt (π / a)) := by
    intro x
    simp only [Pi.mul_apply]
    have h_mul_meas : Measurable (fun w : ℝ ↦
        gaussianPDF 0 1 w * ENNReal.ofReal (Real.exp (s * awgnShiftedInfoDensity p₀ x w))) :=
      (measurable_gaussianPDF 0 1).mul (h_inner_meas x)
    rw [← lintegral_const_mul _ h_mul_meas]
    have h_pt : ∀ w : ℝ,
        gaussianPDF 0 v x * (gaussianPDF 0 1 w *
          ENNReal.ofReal (Real.exp (s * awgnShiftedInfoDensity p₀ x w))) =
        ENNReal.ofReal (c * Real.exp (-b * x ^ 2)) *
          ENNReal.ofReal (Real.exp (-a * (w - s * x / (p₀ + 1 + p₀ * s)) ^ 2)) := by
      intro w
      rw [gaussianPDF_def, gaussianPDF_def]
      simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, hv_coe]
      have hnonneg1 : 0 ≤ (Real.sqrt (2 * π * p₀))⁻¹ * Real.exp (-x ^ 2 / (2 * p₀)) := by
        positivity
      have hnonneg2 : 0 ≤ (Real.sqrt (2 * π))⁻¹ * Real.exp (-w ^ 2 / 2) := by positivity
      rw [← ENNReal.ofReal_mul hnonneg2, ← ENNReal.ofReal_mul hnonneg1,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ c * Real.exp (-b * x ^ 2))]
      congr 1
      have h_exp :
          Real.exp (-x ^ 2 / (2 * p₀)) *
            (Real.exp (-w ^ 2 / 2) * Real.exp (s * awgnShiftedInfoDensity p₀ x w)) =
          Real.exp (-b * x ^ 2) *
            Real.exp (-a * (w - s * x / (p₀ + 1 + p₀ * s)) ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        have hsq := awgn_exponent_complete_square hp₀ hs x w
        simp only [a, b]
        linarith [neg_div (2 * p₀) (x ^ 2)]
      change (Real.sqrt (2 * π * p₀))⁻¹ * Real.exp (-x ^ 2 / (2 * p₀)) *
          ((Real.sqrt (2 * π))⁻¹ * Real.exp (-w ^ 2 / 2) *
            Real.exp (s * awgnShiftedInfoDensity p₀ x w)) =
        c * Real.exp (-b * x ^ 2) *
          Real.exp (-a * (w - s * x / (p₀ + 1 + p₀ * s)) ^ 2)
      calc
        (Real.sqrt (2 * π * p₀))⁻¹ * Real.exp (-x ^ 2 / (2 * p₀)) *
            ((Real.sqrt (2 * π))⁻¹ * Real.exp (-w ^ 2 / 2) *
              Real.exp (s * awgnShiftedInfoDensity p₀ x w))
            = c * (Real.exp (-x ^ 2 / (2 * p₀)) *
                (Real.exp (-w ^ 2 / 2) * Real.exp (s * awgnShiftedInfoDensity p₀ x w))) := by
              simp only [c]; ring
        _ = c * (Real.exp (-b * x ^ 2) *
              Real.exp (-a * (w - s * x / (p₀ + 1 + p₀ * s)) ^ 2)) := by rw [h_exp]
        _ = c * Real.exp (-b * x ^ 2) *
              Real.exp (-a * (w - s * x / (p₀ + 1 + p₀ * s)) ^ 2) := by ring
    simp_rw [h_pt]
    rw [lintegral_const_mul _ (by fun_prop),
      lintegral_sub_right_eq_self (fun w ↦ ENNReal.ofReal (Real.exp (-a * w ^ 2))),
      lintegral_exp_neg_mul_sq ha]
  simp_rw [h_step1]
  have h_step2 : ∀ x : ℝ,
      ENNReal.ofReal (c * Real.exp (-b * x ^ 2)) * ENNReal.ofReal (Real.sqrt (π / a)) =
      ENNReal.ofReal (c * Real.sqrt (π / a)) * ENNReal.ofReal (Real.exp (-b * x ^ 2)) := by
    intro x
    rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_mul hc, mul_right_comm]
  simp_rw [h_step2]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_exp_neg_mul_sq hb,
    ← ENNReal.ofReal_mul (by positivity), awgn_gaussian_norm_const_eq hp₀ hs]

private lemma integrable_exp_awgnShiftedInfoDensity_prod {p₀ s : ℝ} (hp₀ : 0 < p₀)
    (hs : s ∈ awgnROC p₀) :
    Integrable (fun p : ℝ × ℝ ↦ Real.exp (s * awgnShiftedInfoDensity p₀ p.1 p.2))
      ((gaussianReal 0 ⟨p₀, hp₀.le⟩).prod (gaussianReal 0 1)) := by
  have hcont : Continuous (fun p : ℝ × ℝ ↦ Real.exp (s * awgnShiftedInfoDensity p₀ p.1 p.2)) := by
    unfold awgnShiftedInfoDensity
    fun_prop
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
    lintegral_exp_awgnShiftedInfoDensity_prod hp₀ hs]
  exact ENNReal.ofReal_lt_top

private lemma integral_exp_awgnShiftedInfoDensity_prod {p₀ s : ℝ} (hp₀ : 0 < p₀)
    (hs : s ∈ awgnROC p₀) :
    ∫ p : ℝ × ℝ, Real.exp (s * awgnShiftedInfoDensity p₀ p.1 p.2)
      ∂((gaussianReal 0 ⟨p₀, hp₀.le⟩).prod (gaussianReal 0 1)) =
      awgnSingleMGF p₀ s := by
  have h_nonneg_int :
      0 ≤ ∫ p : ℝ × ℝ, Real.exp (s * awgnShiftedInfoDensity p₀ p.1 p.2)
        ∂((gaussianReal 0 ⟨p₀, hp₀.le⟩).prod (gaussianReal 0 1)) :=
    integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have h_nonneg_mgf : 0 ≤ awgnSingleMGF p₀ s := by
    unfold awgnSingleMGF
    positivity
  refine (ENNReal.ofReal_eq_ofReal_iff h_nonneg_int h_nonneg_mgf).mp ?_
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_exp_awgnShiftedInfoDensity_prod hp₀ hs)
    (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
    lintegral_exp_awgnShiftedInfoDensity_prod hp₀ hs]

private lemma map_prod_eq_gaussianReal_prod {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X N : Ω → ℝ} {p₀ : ℝ} (hp₀ : 0 < p₀)
    (hX : HasLaw X (gaussianReal 0 ⟨p₀, hp₀.le⟩) μ) (hN : HasLaw N (gaussianReal 0 1) μ)
    (hXN : IndepFun X N μ) :
    Measure.map (fun ω ↦ (X ω, N ω)) μ =
      (gaussianReal 0 ⟨p₀, hp₀.le⟩).prod (gaussianReal 0 1) := by
  rw [(indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hN.aemeasurable).mp hXN,
    hX.map_eq, hN.map_eq]

/-- Exponential integrability of the shifted AWGN information density inside `awgnROC p₀`:
if $X \sim \mathcal{N}(0, p_0)$ and $N \sim \mathcal{N}(0, 1)$ are independent with $p_0 > 0$,
then every $s \in \mathrm{awgnROC}\;p_0$ lies in `integrableExpSet`. -/
theorem mem_integrableExpSet_awgnShiftedInfoDensity {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X N : Ω → ℝ} {p₀ : ℝ} (hp₀ : 0 < p₀)
    (hX : HasLaw X (gaussianReal 0 ⟨p₀, hp₀.le⟩) μ) (hN : HasLaw N (gaussianReal 0 1) μ)
    (hXN : IndepFun X N μ) {s : ℝ} (hs : s ∈ awgnROC p₀) :
    s ∈ integrableExpSet (fun ω ↦ awgnShiftedInfoDensity p₀ (X ω) (N ω)) μ := by
  have hcont : Continuous (fun p : ℝ × ℝ ↦ Real.exp (s * awgnShiftedInfoDensity p₀ p.1 p.2)) := by
    unfold awgnShiftedInfoDensity
    fun_prop
  have hpair : AEMeasurable (fun ω ↦ (X ω, N ω)) μ := hX.aemeasurable.prodMk hN.aemeasurable
  have hmap := map_prod_eq_gaussianReal_prod hp₀ hX hN hXN
  change Integrable ((fun p : ℝ × ℝ ↦ Real.exp (s * awgnShiftedInfoDensity p₀ p.1 p.2)) ∘
    (fun ω ↦ (X ω, N ω))) μ
  rw [← integrable_map_measure hcont.aestronglyMeasurable hpair, hmap]
  exact integrable_exp_awgnShiftedInfoDensity_prod hp₀ hs

/-- **Appendix A, Eq. (25) (Probabilistic Single-Letter MGF)**: for independent
$X \sim \mathcal{N}(0, p_0)$ and $N \sim \mathcal{N}(0, 1)$ with $p_0 > 0$ and
$s \in \mathrm{awgnROC}\;p_0$, the canonical moment-generating function of $\tilde{Z}$ equals
`awgnSingleMGF p₀ s`. -/
theorem mgf_awgnShiftedInfoDensity {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X N : Ω → ℝ} {p₀ : ℝ} (hp₀ : 0 < p₀)
    (hX : HasLaw X (gaussianReal 0 ⟨p₀, hp₀.le⟩) μ) (hN : HasLaw N (gaussianReal 0 1) μ)
    (hXN : IndepFun X N μ) {s : ℝ} (hs : s ∈ awgnROC p₀) :
    ProbabilityTheory.mgf (fun ω ↦ awgnShiftedInfoDensity p₀ (X ω) (N ω)) μ s =
      awgnSingleMGF p₀ s := by
  have hcont : Continuous (fun p : ℝ × ℝ ↦ Real.exp (s * awgnShiftedInfoDensity p₀ p.1 p.2)) := by
    unfold awgnShiftedInfoDensity
    fun_prop
  have hpair : AEMeasurable (fun ω ↦ (X ω, N ω)) μ := hX.aemeasurable.prodMk hN.aemeasurable
  have hmap := map_prod_eq_gaussianReal_prod hp₀ hX hN hXN
  unfold ProbabilityTheory.mgf
  rw [← integral_map hpair hcont.aestronglyMeasurable, hmap]
  exact integral_exp_awgnShiftedInfoDensity_prod hp₀ hs

/-- **Appendix A, Eq. (25) (Determinant Form)**: for independent $X \sim \mathcal{N}(0, p_0)$
and $N \sim \mathcal{N}(0, 1)$ with $p_0 > 0$ and $s \in \mathrm{awgnROC}\;p_0$,
$$M_{\tilde{Z}}(s) = \left(\det(I - 2s\,\Sigma(\rho) A)\right)^{-1/2}.$$ -/
theorem mgf_awgnShiftedInfoDensity_eq_det_rpow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X N : Ω → ℝ} {p₀ : ℝ} (hp₀ : 0 < p₀)
    (hX : HasLaw X (gaussianReal 0 ⟨p₀, hp₀.le⟩) μ) (hN : HasLaw N (gaussianReal 0 1) μ)
    (hXN : IndepFun X N μ) {s : ℝ} (hs : s ∈ awgnROC p₀) :
    ProbabilityTheory.mgf (fun ω ↦ awgnShiftedInfoDensity p₀ (X ω) (N ω)) μ s =
      (Matrix.det (1 - (2 * s) • (awgnCovMatrix (awgnCorrCoeff p₀) * awgnQuadMatrix))) ^
        (-(1 / 2 : ℝ)) := by
  rw [mgf_awgnShiftedInfoDensity hp₀ hX hN hXN hs,
    rpow_neg_half_det_awgn_eq_awgnSingleMGF hp₀ hs]

/-- Single-letter probabilistic CGF identity: for independent $X \sim \mathcal{N}(0, p_0)$ and
$N \sim \mathcal{N}(0, 1)$ with $p_0 > 0$ and $s \in \mathrm{awgnROC}\;p_0$,
$K_{\tilde{Z}}(s) = \mathrm{awgnShiftedCGF}\;p_0\;1\;s$. -/
theorem cgf_awgnShiftedInfoDensity {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X N : Ω → ℝ} {p₀ : ℝ} (hp₀ : 0 < p₀)
    (hX : HasLaw X (gaussianReal 0 ⟨p₀, hp₀.le⟩) μ) (hN : HasLaw N (gaussianReal 0 1) μ)
    (hXN : IndepFun X N μ) {s : ℝ} (hs : s ∈ awgnROC p₀) :
    ProbabilityTheory.cgf (fun ω ↦ awgnShiftedInfoDensity p₀ (X ω) (N ω)) μ s =
      awgnShiftedCGF p₀ 1 s := by
  rw [ProbabilityTheory.cgf, mgf_awgnShiftedInfoDensity hp₀ hX hN hXN hs,
    ← pow_one (awgnSingleMGF p₀ s), awgnShiftedCGF_eq_log_mgf_pow hp₀ 1 hs]

/-- **Lemma 1 Eq. (15) & Appendix A Eq. (26) ($n$-Letter i.i.d. CGF)**: for independent pairs
$(X_i, N_i)$ with $X_i \sim \mathcal{N}(0, p_0)$, $N_i \sim \mathcal{N}(0, 1)$, and
$X_i \perp N_i$, the canonical CGF of $\tilde{S}_n = \sum_{i=1}^n \tilde{Z}_i$ equals
`awgnShiftedCGF p₀ n s` for all $s \in \mathrm{awgnROC}\;p_0$. -/
theorem cgf_sum_awgnShiftedInfoDensity {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {X N : Fin n → Ω → ℝ} {p₀ : ℝ} (hp₀ : 0 < p₀)
    (hX_meas : ∀ i, Measurable (X i)) (hN_meas : ∀ i, Measurable (N i))
    (hX : ∀ i, HasLaw (X i) (gaussianReal 0 ⟨p₀, hp₀.le⟩) μ)
    (hN : ∀ i, HasLaw (N i) (gaussianReal 0 1) μ)
    (hXN : ∀ i, IndepFun (X i) (N i) μ)
    (h_indep : iIndepFun (fun i ω ↦ (X i ω, N i ω)) μ) {s : ℝ} (hs : s ∈ awgnROC p₀) :
    ProbabilityTheory.cgf (fun ω ↦ ∑ i : Fin n, awgnShiftedInfoDensity p₀ (X i ω) (N i ω)) μ s =
      awgnShiftedCGF p₀ n s := by
  let φ : ℝ × ℝ → ℝ := fun p ↦ awgnShiftedInfoDensity p₀ p.1 p.2
  have hφ_meas : Measurable φ := by
    refine Continuous.measurable ?_
    unfold φ awgnShiftedInfoDensity
    fun_prop
  have hZ_indep : iIndepFun (fun i ω ↦ awgnShiftedInfoDensity p₀ (X i ω) (N i ω)) μ :=
    h_indep.comp (fun _ ↦ φ) (fun _ ↦ hφ_meas)
  have hZ_meas : ∀ i : Fin n, Measurable (fun ω ↦ awgnShiftedInfoDensity p₀ (X i ω) (N i ω)) :=
    fun i ↦ hφ_meas.comp ((hX_meas i).prodMk (hN_meas i))
  have hZ_int : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun ω ↦ Real.exp (s * awgnShiftedInfoDensity p₀ (X i ω) (N i ω))) μ :=
    fun i _ ↦ mem_integrableExpSet_awgnShiftedInfoDensity hp₀ (hX i) (hN i) (hXN i) hs
  have h_fun_eq :
      (fun ω ↦ ∑ i : Fin n, awgnShiftedInfoDensity p₀ (X i ω) (N i ω)) =
      ∑ i ∈ (Finset.univ : Finset (Fin n)),
        (fun ω ↦ awgnShiftedInfoDensity p₀ (X i ω) (N i ω)) := by
    ext ω
    simp only [Finset.sum_apply]
  rw [h_fun_eq, hZ_indep.cgf_sum hZ_meas hZ_int]
  simp_rw [cgf_awgnShiftedInfoDensity hp₀ (hX _) (hN _) (hXN _) hs,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold awgnShiftedCGF
  simp only [Nat.cast_one]
  ring

/-- Differentiability of the probabilistic $n$-letter AWGN CGF on `awgnROC p₀`:
`ProbabilityTheory.cgf` of $\tilde{S}_n$ has derivative `awgnShiftedCGFDeriv p₀ n s` at every
$s \in \mathrm{awgnROC}\;p_0$. -/
theorem hasDerivAt_cgf_sum_awgnShiftedInfoDensity {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {X N : Fin n → Ω → ℝ} {p₀ : ℝ} (hp₀ : 0 < p₀)
    (hX_meas : ∀ i, Measurable (X i)) (hN_meas : ∀ i, Measurable (N i))
    (hX : ∀ i, HasLaw (X i) (gaussianReal 0 ⟨p₀, hp₀.le⟩) μ)
    (hN : ∀ i, HasLaw (N i) (gaussianReal 0 1) μ)
    (hXN : ∀ i, IndepFun (X i) (N i) μ)
    (h_indep : iIndepFun (fun i ω ↦ (X i ω, N i ω)) μ) {s : ℝ} (hs : s ∈ awgnROC p₀) :
    HasDerivAt
      (ProbabilityTheory.cgf
        (fun ω ↦ ∑ i : Fin n, awgnShiftedInfoDensity p₀ (X i ω) (N i ω)) μ)
      (awgnShiftedCGFDeriv p₀ n s) s := by
  refine (hasDerivAt_awgnShiftedCGF hp₀ n hs).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_awgnROC p₀).mem_nhds hs] with t ht
  exact cgf_sum_awgnShiftedInfoDensity hp₀ hX_meas hN_meas hX hN hXN h_indep ht

/-- Derivative of the probabilistic $n$-letter AWGN CGF on `awgnROC p₀`:
`deriv (ProbabilityTheory.cgf ...) s = awgnShiftedCGFDeriv p₀ n s`. -/
theorem deriv_cgf_sum_awgnShiftedInfoDensity {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {X N : Fin n → Ω → ℝ} {p₀ : ℝ} (hp₀ : 0 < p₀)
    (hX_meas : ∀ i, Measurable (X i)) (hN_meas : ∀ i, Measurable (N i))
    (hX : ∀ i, HasLaw (X i) (gaussianReal 0 ⟨p₀, hp₀.le⟩) μ)
    (hN : ∀ i, HasLaw (N i) (gaussianReal 0 1) μ)
    (hXN : ∀ i, IndepFun (X i) (N i) μ)
    (h_indep : iIndepFun (fun i ω ↦ (X i ω, N i ω)) μ) {s : ℝ} (hs : s ∈ awgnROC p₀) :
    deriv (ProbabilityTheory.cgf
      (fun ω ↦ ∑ i : Fin n, awgnShiftedInfoDensity p₀ (X i ω) (N i ω)) μ) s =
      awgnShiftedCGFDeriv p₀ n s :=
  (hasDerivAt_cgf_sum_awgnShiftedInfoDensity hp₀ hX_meas hN_meas hX hN hXN h_indep hs).deriv

/-- **Complete Lemma 1 (Section III-A, Eq. (15)–(16), `3_optimization.tex` lines 22–38)**:
For i.i.d. AWGN inputs $X_i \sim \mathcal{N}(0, p_0)$ and noise $N_i \sim \mathcal{N}(0, 1)$ with
$p_0 > 0$ and blocklength $n > 0$:
1. On `awgnROC p₀`, the canonical CGF of $\tilde{S}_n = \sum_{i=1}^n \tilde{Z}_i$ equals
   $-\frac{n}{2}\log\left(1 - \frac{p_0 s^2}{p_0 + 1}\right)$ (Eq. (15)).
2. For every $\tilde{\gamma} \ne 0$, the closed-form saddlepoint `awgnSaddlepoint p₀ n γ_tilde`
   (Eq. (16)) lies in `awgnROC p₀` and is the unique solution in `awgnROC p₀` to the saddlepoint
   equation $K_{\tilde{S}_n}'(s) = \tilde{\gamma}$. -/
theorem lemma1_awgn_cgf_and_saddlepoint {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) {X N : Fin n → Ω → ℝ} {p₀ : ℝ}
    (hp₀ : 0 < p₀) (hX_meas : ∀ i, Measurable (X i)) (hN_meas : ∀ i, Measurable (N i))
    (hX : ∀ i, HasLaw (X i) (gaussianReal 0 ⟨p₀, hp₀.le⟩) μ)
    (hN : ∀ i, HasLaw (N i) (gaussianReal 0 1) μ)
    (hXN : ∀ i, IndepFun (X i) (N i) μ)
    (h_indep : iIndepFun (fun i ω ↦ (X i ω, N i ω)) μ) :
    (∀ s ∈ awgnROC p₀,
      ProbabilityTheory.cgf
        (fun ω ↦ ∑ i : Fin n, awgnShiftedInfoDensity p₀ (X i ω) (N i ω)) μ s =
        -((n : ℝ) / 2) * Real.log (1 - p₀ * s ^ 2 / (p₀ + 1))) ∧
    (∀ γ_tilde : ℝ, γ_tilde ≠ 0 →
      awgnSaddlepoint p₀ n γ_tilde ∈ awgnROC p₀ ∧
      ∀ s ∈ awgnROC p₀,
        deriv (ProbabilityTheory.cgf
          (fun ω ↦ ∑ i : Fin n, awgnShiftedInfoDensity p₀ (X i ω) (N i ω)) μ) s = γ_tilde ↔
          s = awgnSaddlepoint p₀ n γ_tilde) := by
  refine ⟨fun s hs ↦ ?_, fun γ_tilde hγ ↦ ⟨awgnSaddlepoint_mem_awgnROC hp₀ hn hγ, fun s hs ↦ ?_⟩⟩
  · exact cgf_sum_awgnShiftedInfoDensity hp₀ hX_meas hN_meas hX hN hXN h_indep hs
  · rw [deriv_cgf_sum_awgnShiftedInfoDensity hp₀ hX_meas hN_meas hX hN hXN h_indep hs]
    exact awgnSaddlepoint_unique_in_awgnROC hp₀ hn hγ hs

/-- Non-vacuity witness for the i.i.d. Gaussian AWGN model: for every $p_0 > 0$ and
$n \in \mathbb{N}$, the product measure on $\mathrm{Fin}\;n \to \mathbb{R} \times \mathbb{R}$ with
coordinate projections satisfies all hypotheses of `cgf_sum_awgnShiftedInfoDensity` and
`lemma1_awgn_cgf_and_saddlepoint`. -/
theorem exists_awgn_iid_model {p₀ : ℝ} (hp₀ : 0 < p₀) (n : ℕ) :
    ∃ (μ : Measure (Fin n → ℝ × ℝ)) (X N : Fin n → (Fin n → ℝ × ℝ) → ℝ),
      IsProbabilityMeasure μ ∧
      (∀ i, Measurable (X i)) ∧
      (∀ i, Measurable (N i)) ∧
      (∀ i, HasLaw (X i) (gaussianReal 0 ⟨p₀, hp₀.le⟩) μ) ∧
      (∀ i, HasLaw (N i) (gaussianReal 0 1) μ) ∧
      (∀ i, IndepFun (X i) (N i) μ) ∧
      iIndepFun (fun i ω ↦ (X i ω, N i ω)) μ := by
  let v : ℝ≥0 := ⟨p₀, hp₀.le⟩
  let ν : Measure (ℝ × ℝ) := (gaussianReal 0 v).prod (gaussianReal 0 1)
  let μ : Measure (Fin n → ℝ × ℝ) := Measure.pi (fun _ : Fin n ↦ ν)
  let X : Fin n → (Fin n → ℝ × ℝ) → ℝ := fun i ω ↦ (ω i).1
  let N : Fin n → (Fin n → ℝ × ℝ) → ℝ := fun i ω ↦ (ω i).2
  have hν_prob : IsProbabilityMeasure ν := by
    change IsProbabilityMeasure ((gaussianReal 0 v).prod (gaussianReal 0 1))
    infer_instance
  have hμ_prob : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (Measure.pi (fun _ : Fin n ↦ ν))
    infer_instance
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦ measurable_fst.comp (measurable_pi_apply i)
  have hN_meas : ∀ i, Measurable (N i) := fun i ↦ measurable_snd.comp (measurable_pi_apply i)
  have hX_law : ∀ i, HasLaw (X i) (gaussianReal 0 ⟨p₀, hp₀.le⟩) μ := fun i ↦
    (measurePreserving_fst.comp (measurePreserving_eval (fun _ : Fin n ↦ ν) i)).hasLaw
  have hN_law : ∀ i, HasLaw (N i) (gaussianReal 0 1) μ := fun i ↦
    (measurePreserving_snd.comp (measurePreserving_eval (fun _ : Fin n ↦ ν) i)).hasLaw
  have hXN : ∀ i, IndepFun (X i) (N i) μ := by
    intro i
    rw [indepFun_iff_map_prod_eq_prod_map_map (hX_meas i).aemeasurable (hN_meas i).aemeasurable,
      (hX_law i).map_eq, (hN_law i).map_eq]
    exact (measurePreserving_eval (fun _ : Fin n ↦ ν) i).map_eq
  have h_indep : iIndepFun (fun i ω ↦ (X i ω, N i ω)) μ :=
    iIndepFun_pi (μ := fun _ : Fin n ↦ ν) (X := fun _ ↦ id) (fun _ ↦ measurable_id.aemeasurable)
  exact ⟨μ, X, N, hμ_prob, hX_meas, hN_meas, hX_law, hN_law, hXN, h_indep⟩

/-! ## Section III-B: BSC and BEC Channels and Lattice Overshoot -/

/-- High value $\log(2(1 - \delta))$ of the single-letter BSC information density, attained with
probability $1 - \delta$ (Section III-B, Eq. (17), `eq:info_density_BSC`). -/
def bscInfoHigh (δ : ℝ) : ℝ :=
  Real.log (2 * (1 - δ))

/-- Low value $\log(2\delta)$ of the single-letter BSC information density, attained with
probability $\delta$ (Section III-B, Eq. (17), `eq:info_density_BSC`). -/
def bscInfoLow (δ : ℝ) : ℝ :=
  Real.log (2 * δ)

/-- Lattice step size $\log\left(\frac{1 - \delta}{\delta}\right)$ of the BSC information density
(Section III-B, lines 61–65 and 86). -/
def bscStepSize (δ : ℝ) : ℝ :=
  Real.log ((1 - δ) / δ)

/-- For $\delta \in (0, 1)$, the difference between the high and low BSC information density values
equals `bscStepSize δ`: $\log(2(1 - \delta)) - \log(2\delta) = \log\frac{1 - \delta}{\delta}$. -/
theorem bscInfoHigh_sub_bscInfoLow {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    bscInfoHigh δ - bscInfoLow δ = bscStepSize δ := by
  have h1 : 0 < 1 - δ := by linarith
  unfold bscInfoHigh bscInfoLow bscStepSize
  rw [← Real.log_div (by positivity) (by positivity)]
  congr 1
  field_simp [hδ₀.ne']

/-- For $\delta \in (0, 1/2)$, the BSC lattice step size $\log\frac{1 - \delta}{\delta}$ is strictly
positive. -/
theorem bscStepSize_pos {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2) :
    0 < bscStepSize δ := by
  unfold bscStepSize
  refine Real.log_pos ?_
  rw [one_lt_div hδ₀]
  linarith

/-- Shifted BSC cumulant-generating function at blocklength $n$ (Section III-B, Eq. (18)):
$$K_{\tilde{S}_n}(s) =
n \log\left(\delta + (1 - \delta) e^{\log\frac{1 - \delta}{\delta} s}\right).$$ -/
def bscShiftedCGF (δ : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  (n : ℝ) * Real.log (δ + (1 - δ) * Real.exp (Real.log ((1 - δ) / δ) * s))

/-- The shifted single-letter BSC variable $\tilde{Z}(x) = \log\frac{1 - \delta}{\delta} \cdot x$
under the canonical Bernoulli measure `Ber((1 : ℝ), 0, ⟨1 - δ, _⟩)` has cumulant-generating
function
$K_{\tilde{Z}}(s) = \log\left(\delta + (1 - \delta) e^{\log\frac{1 - \delta}{\delta} s}\right)$,
and $n \cdot K_{\tilde{Z}}(s) = \mathrm{bscShiftedCGF}\;\delta\;n\;s$ (Eq. (18)). -/
theorem nsmul_cgf_bscShifted_eq_bscShiftedCGF {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (n : ℕ) (s : ℝ) :
    (n : ℝ) * ProbabilityTheory.cgf (fun x : ℝ ↦ bscStepSize δ * x)
      (bernoulliMeasure (1 : ℝ) 0 (⟨1 - δ, ⟨by linarith, by linarith⟩⟩ : unitInterval)) s =
      bscShiftedCGF δ n s := by
  unfold bscShiftedCGF bscStepSize
  rw [ProbabilityTheory.cgf, ProbabilityTheory.mgf_const_mul]
  change (n : ℝ) * Real.log (mgf id
      (bernoulliMeasure (1 : ℝ) 0 (⟨1 - δ, ⟨by linarith, by linarith⟩⟩ : unitInterval))
      (Real.log ((1 - δ) / δ) * s)) =
    (n : ℝ) * Real.log (δ + (1 - δ) * Real.exp (Real.log ((1 - δ) / δ) * s))
  rw [TauCeti.Probability.mgf_id_bernoulliMeasure]
  simp only [sub_sub_cancel]

/-- First derivative $K_{\tilde{S}_n}'(s)$ of the shifted BSC CGF (Section III-B, line 67):
$$K_{\tilde{S}_n}'(s) =
\frac{n(1 - \delta)\log\left(\frac{1 - \delta}{\delta}\right) e^{\log\frac{1 - \delta}{\delta} s}}
{\delta + (1 - \delta) e^{\log\frac{1 - \delta}{\delta} s}}.$$ -/
def bscShiftedCGFDeriv (δ : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  (n : ℝ) * (1 - δ) * Real.log ((1 - δ) / δ) * Real.exp (Real.log ((1 - δ) / δ) * s) /
    (δ + (1 - δ) * Real.exp (Real.log ((1 - δ) / δ) * s))

/-- For $\delta \in (0, 1)$, the denominator
$\delta + (1 - \delta) e^{\log\frac{1 - \delta}{\delta} s}$
of the BSC CGF derivative is strictly positive. -/
theorem bsc_cgf_denom_pos {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (s : ℝ) :
    0 < δ + (1 - δ) * Real.exp (Real.log ((1 - δ) / δ) * s) := by
  have h1 : 0 < 1 - δ := by linarith
  positivity

/-- For $\delta \in (0, 1)$, `bscShiftedCGF δ n` has derivative `bscShiftedCGFDeriv δ n s`
at `s`. -/
theorem hasDerivAt_bscShiftedCGF {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (n : ℕ) (s : ℝ) :
    HasDerivAt (bscShiftedCGF δ n) (bscShiftedCGFDeriv δ n s) s := by
  set L := Real.log ((1 - δ) / δ)
  have h_pos : 0 < δ + (1 - δ) * Real.exp (L * s) := bsc_cgf_denom_pos hδ₀ hδ₁ s
  have h_lin : HasDerivAt (fun t : ℝ ↦ L * t) L s := by
    simpa using (hasDerivAt_id s).const_mul L
  have h_exp : HasDerivAt (fun t : ℝ ↦ Real.exp (L * t)) (Real.exp (L * s) * L) s :=
    h_lin.exp
  have h_inner : HasDerivAt (fun t : ℝ ↦ δ + (1 - δ) * Real.exp (L * t))
      ((1 - δ) * (Real.exp (L * s) * L)) s := by
    simpa using (h_exp.const_mul (1 - δ)).const_add δ
  have h_log := (h_inner.log h_pos.ne').const_mul (n : ℝ)
  unfold bscShiftedCGF bscShiftedCGFDeriv
  convert h_log using 1
  change (n : ℝ) * (1 - δ) * L * Real.exp (L * s) / (δ + (1 - δ) * Real.exp (L * s)) =
    (n : ℝ) * ((1 - δ) * (Real.exp (L * s) * L) / (δ + (1 - δ) * Real.exp (L * s)))
  ring

/-- Derivative formula `deriv (bscShiftedCGF δ n) s = bscShiftedCGFDeriv δ n s`. -/
theorem deriv_bscShiftedCGF {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (n : ℕ) (s : ℝ) :
    deriv (bscShiftedCGF δ n) s = bscShiftedCGFDeriv δ n s :=
  (hasDerivAt_bscShiftedCGF hδ₀ hδ₁ n s).deriv

/-- Closed-form BSC saddlepoint (Section III-B, Eq. (19), `eq:tilde_s_BSC`):
$$\hat{s} =
\log\left(\frac{(k/n - \log(2\delta))\delta}{(\log(2(1 - \delta)) - k/n)(1 - \delta)}\right)
\Big/ \log\left(\frac{1 - \delta}{\delta}\right).$$ -/
def bscSaddlepoint (δ : ℝ) (n : ℕ) (k : ℝ) : ℝ :=
  Real.log (((k / (n : ℝ) - Real.log (2 * δ)) * δ) /
    ((Real.log (2 * (1 - δ)) - k / (n : ℝ)) * (1 - δ))) /
    Real.log ((1 - δ) / δ)

private lemma bsc_saddlepoint_fraction_id {n_r δ q a b L : ℝ}
    (hδ : δ ≠ 0) (h1δ : 1 - δ ≠ 0) (hsub : b - q ≠ 0) (hL_ne : L ≠ 0) (hL : L = b - a) :
    n_r * (1 - δ) * L * (((q - a) * δ) / ((b - q) * (1 - δ))) /
      (δ + (1 - δ) * (((q - a) * δ) / ((b - q) * (1 - δ)))) =
      n_r * (q - a) := by
  have h_num : (1 - δ) * (((q - a) * δ) / ((b - q) * (1 - δ))) =
      ((q - a) * δ) / (b - q) := by
    field_simp [h1δ, hsub]
  have h_den : δ + ((q - a) * δ) / (b - q) = L * δ / (b - q) := by
    rw [hL]
    field_simp [hsub]
    ring
  rw [show n_r * (1 - δ) * L * (((q - a) * δ) / ((b - q) * (1 - δ))) =
      n_r * L * ((1 - δ) * (((q - a) * δ) / ((b - q) * (1 - δ)))) by ring,
    h_num, h_den]
  field_simp [hδ, hsub, hL_ne]

/-- **Eq. (19) Verification**: For $\delta \in (0, 1/2)$, $n > 0$, and lattice threshold
$k \in (n \log(2\delta), n \log(2(1 - \delta)))$, the closed-form BSC saddlepoint satisfies
$$K_{\tilde{S}_n}'(\mathrm{bscSaddlepoint}\;\delta\;n\;k) = k - n \log(2\delta).$$ -/
theorem bscShiftedCGFDeriv_bscSaddlepoint {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2)
    {n : ℕ} (hn : 0 < n) {k : ℝ}
    (hk_low : (n : ℝ) * Real.log (2 * δ) < k)
    (hk_high : k < (n : ℝ) * Real.log (2 * (1 - δ))) :
    bscShiftedCGFDeriv δ n (bscSaddlepoint δ n k) = k - (n : ℝ) * Real.log (2 * δ) := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1δ : 0 < 1 - δ := by linarith
  have hL_pos : 0 < Real.log ((1 - δ) / δ) := bscStepSize_pos hδ₀ hδ₁
  have hL_eq : Real.log ((1 - δ) / δ) = Real.log (2 * (1 - δ)) - Real.log (2 * δ) :=
    (bscInfoHigh_sub_bscInfoLow hδ₀ (by linarith)).symm
  have h_low' : Real.log (2 * δ) < k / (n : ℝ) := (lt_div_iff₀ hn').mpr (by linarith)
  have h_high' : k / (n : ℝ) < Real.log (2 * (1 - δ)) := (div_lt_iff₀ hn').mpr (by linarith)
  have h_num_pos : 0 < (k / (n : ℝ) - Real.log (2 * δ)) * δ :=
    mul_pos (sub_pos.mpr h_low') hδ₀
  have h_den_pos : 0 < (Real.log (2 * (1 - δ)) - k / (n : ℝ)) * (1 - δ) :=
    mul_pos (sub_pos.mpr h_high') h1δ
  have h_ratio_pos : 0 < ((k / (n : ℝ) - Real.log (2 * δ)) * δ) /
      ((Real.log (2 * (1 - δ)) - k / (n : ℝ)) * (1 - δ)) :=
    div_pos h_num_pos h_den_pos
  unfold bscShiftedCGFDeriv bscSaddlepoint
  have h_mul_cancel : Real.log ((1 - δ) / δ) *
      (Real.log (((k / (n : ℝ) - Real.log (2 * δ)) * δ) /
        ((Real.log (2 * (1 - δ)) - k / (n : ℝ)) * (1 - δ))) /
        Real.log ((1 - δ) / δ)) =
      Real.log (((k / (n : ℝ) - Real.log (2 * δ)) * δ) /
        ((Real.log (2 * (1 - δ)) - k / (n : ℝ)) * (1 - δ))) :=
    mul_div_cancel₀ _ hL_pos.ne'
  rw [h_mul_cancel, Real.exp_log h_ratio_pos]
  have h_sub_ne : Real.log (2 * (1 - δ)) - k / (n : ℝ) ≠ 0 := (sub_pos.mpr h_high').ne'
  rw [bsc_saddlepoint_fraction_id hδ₀.ne' h1δ.ne' h_sub_ne hL_pos.ne' hL_eq]
  field_simp [hn'.ne']

/-- **Eq. (19) Uniqueness**: For $\delta \in (0, 1/2)$, $n > 0$, and
$k \in (n \log(2\delta), n \log(2(1 - \delta)))$, `bscSaddlepoint δ n k` is the unique real
solution to $K_{\tilde{S}_n}'(s) = k - n \log(2\delta)$. -/
theorem bscSaddlepoint_unique {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2)
    {n : ℕ} (hn : 0 < n) {k : ℝ}
    (hk_low : (n : ℝ) * Real.log (2 * δ) < k)
    (hk_high : k < (n : ℝ) * Real.log (2 * (1 - δ))) (s : ℝ) :
    bscShiftedCGFDeriv δ n s = k - (n : ℝ) * Real.log (2 * δ) ↔
      s = bscSaddlepoint δ n k := by
  refine ⟨fun h_eq ↦ ?_,
    fun hs ↦ hs ▸ bscShiftedCGFDeriv_bscSaddlepoint hδ₀ hδ₁ hn hk_low hk_high⟩
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1δ : 0 < 1 - δ := by linarith
  have hL_pos : 0 < Real.log ((1 - δ) / δ) := bscStepSize_pos hδ₀ hδ₁
  have hL_eq : Real.log ((1 - δ) / δ) = Real.log (2 * (1 - δ)) - Real.log (2 * δ) :=
    (bscInfoHigh_sub_bscInfoLow hδ₀ (by linarith)).symm
  have h_high' : 0 < Real.log (2 * (1 - δ)) - k / (n : ℝ) :=
    sub_pos.mpr ((div_lt_iff₀ hn').mpr (by linarith))
  have h_den_pos : 0 < δ + (1 - δ) * Real.exp (Real.log ((1 - δ) / δ) * s) :=
    bsc_cgf_denom_pos hδ₀ (by linarith) s
  unfold bscShiftedCGFDeriv at h_eq
  have h_cross : (n : ℝ) * (1 - δ) * Real.log ((1 - δ) / δ) *
      Real.exp (Real.log ((1 - δ) / δ) * s) =
      (k - (n : ℝ) * Real.log (2 * δ)) *
        (δ + (1 - δ) * Real.exp (Real.log ((1 - δ) / δ) * s)) :=
    (div_eq_iff h_den_pos.ne').mp h_eq
  have h_exp_eq : Real.exp (Real.log ((1 - δ) / δ) * s) =
      ((k / (n : ℝ) - Real.log (2 * δ)) * δ) /
        ((Real.log (2 * (1 - δ)) - k / (n : ℝ)) * (1 - δ)) := by
    rw [eq_div_iff (mul_pos h_high' h1δ).ne']
    have h_kn : (n : ℝ) * (k / (n : ℝ)) = k := mul_div_cancel₀ k hn'.ne'
    apply mul_left_cancel₀ hn'.ne'
    calc
      (n : ℝ) * (Real.exp (Real.log ((1 - δ) / δ) * s) *
          ((Real.log (2 * (1 - δ)) - k / (n : ℝ)) * (1 - δ)))
          = Real.exp (Real.log ((1 - δ) / δ) * s) * (1 - δ) *
              ((n : ℝ) * Real.log (2 * (1 - δ)) - (n : ℝ) * (k / (n : ℝ))) := by ring
      _ = Real.exp (Real.log ((1 - δ) / δ) * s) * (1 - δ) *
              ((n : ℝ) * (Real.log (2 * (1 - δ)) - Real.log (2 * δ)) -
                (k - (n : ℝ) * Real.log (2 * δ))) := by
              rw [h_kn]
              ring
      _ = (n : ℝ) * (1 - δ) * Real.log ((1 - δ) / δ) *
            Real.exp (Real.log ((1 - δ) / δ) * s) -
          (k - (n : ℝ) * Real.log (2 * δ)) * (1 - δ) *
            Real.exp (Real.log ((1 - δ) / δ) * s) := by
            rw [← hL_eq]
            ring
      _ = (k - (n : ℝ) * Real.log (2 * δ)) * δ := by
            linear_combination h_cross
      _ = ((n : ℝ) * (k / (n : ℝ)) - (n : ℝ) * Real.log (2 * δ)) * δ := by
            rw [h_kn]
      _ = (n : ℝ) * ((k / (n : ℝ) - Real.log (2 * δ)) * δ) := by ring
  have h_log := congrArg Real.log h_exp_eq
  rw [Real.log_exp] at h_log
  unfold bscSaddlepoint
  rw [eq_div_iff hL_pos.ne', mul_comm]
  exact h_log

/-- BEC cumulant-generating function at blocklength $n$ (Section III-B, Eq. (20)):
$$K_{S_n}(s) = n \log\left(\delta + (1 - \delta) e^s\right).$$ -/
def becCGF (δ : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  (n : ℝ) * Real.log (δ + (1 - δ) * Real.exp s)

/-- The single-letter BEC information density $Z \sim \mathrm{Bernoulli}(1 - \delta)$ (Eq. (20))
under the canonical Bernoulli measure `Ber((1 : ℝ), 0, ⟨1 - δ, _⟩)` has cumulant-generating
function satisfying $n \cdot K_Z(s) = \mathrm{becCGF}\;\delta\;n\;s$. -/
theorem nsmul_cgf_bec_eq_becCGF {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (n : ℕ) (s : ℝ) :
    (n : ℝ) * ProbabilityTheory.cgf id
      (bernoulliMeasure (1 : ℝ) 0 (⟨1 - δ, ⟨by linarith, by linarith⟩⟩ : unitInterval)) s =
      becCGF δ n s := by
  unfold becCGF
  rw [TauCeti.Probability.cgf_id_bernoulliMeasure]
  simp only [sub_sub_cancel]

/-- First derivative $K_{S_n}'(s) = \frac{n (1 - \delta) e^s}{\delta + (1 - \delta) e^s}$ of the
BEC CGF. -/
def becCGFDeriv (δ : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  (n : ℝ) * (1 - δ) * Real.exp s / (δ + (1 - δ) * Real.exp s)

/-- For $\delta \in (0, 1)$, `becCGF δ n` has derivative `becCGFDeriv δ n s` at `s`. -/
theorem hasDerivAt_becCGF {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (n : ℕ) (s : ℝ) :
    HasDerivAt (becCGF δ n) (becCGFDeriv δ n s) s := by
  have h1 : 0 < 1 - δ := by linarith
  have h_pos : 0 < δ + (1 - δ) * Real.exp s := by positivity
  have h_inner : HasDerivAt (fun t : ℝ ↦ δ + (1 - δ) * Real.exp t)
      ((1 - δ) * Real.exp s) s := by
    simpa using ((Real.hasDerivAt_exp s).const_mul (1 - δ)).const_add δ
  unfold becCGF becCGFDeriv
  convert (h_inner.log h_pos.ne').const_mul (n : ℝ) using 1
  ring

/-- Derivative formula `deriv (becCGF δ n) s = becCGFDeriv δ n s`. -/
theorem deriv_becCGF {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (n : ℕ) (s : ℝ) :
    deriv (becCGF δ n) s = becCGFDeriv δ n s :=
  (hasDerivAt_becCGF hδ₀ hδ₁ n s).deriv

/-- Closed-form BEC saddlepoint solving $K_{S_n}'(\hat{s}) = k$ for $0 < k < n$
(Section III-B, Eq. (20)):
$$\hat{s} = \log\left(\frac{(k/n)\delta}{(1 - k/n)(1 - \delta)}\right).$$ -/
def becSaddlepoint (δ : ℝ) (n : ℕ) (k : ℝ) : ℝ :=
  Real.log (((k / (n : ℝ)) * δ) / ((1 - k / (n : ℝ)) * (1 - δ)))

/-- Exactness of the closed-form BEC saddlepoint: for $\delta \in (0, 1)$, $n > 0$, and
$0 < k < n$, `becCGFDeriv δ n (becSaddlepoint δ n k) = k`. -/
theorem becCGFDeriv_becSaddlepoint {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {n : ℕ} (hn : 0 < n) {k : ℝ} (hk₀ : 0 < k) (hk₁ : k < (n : ℝ)) :
    becCGFDeriv δ n (becSaddlepoint δ n k) = k := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1δ : 0 < 1 - δ := by linarith
  have hk_div : 0 < k / (n : ℝ) := div_pos hk₀ hn'
  have hk_sub : 0 < 1 - k / (n : ℝ) := sub_pos.mpr ((div_lt_one hn').mpr hk₁)
  have h_ratio_pos : 0 < ((k / (n : ℝ)) * δ) / ((1 - k / (n : ℝ)) * (1 - δ)) :=
    div_pos (mul_pos hk_div hδ₀) (mul_pos hk_sub h1δ)
  unfold becCGFDeriv becSaddlepoint
  rw [Real.exp_log h_ratio_pos]
  field_simp [hδ₀.ne', h1δ.ne', hn'.ne', hk_sub.ne']
  ring

/-- Uniqueness of the BEC saddlepoint: for $\delta \in (0, 1)$, $n > 0$, and $0 < k < n$,
`becCGFDeriv δ n s = k ↔ s = becSaddlepoint δ n k`. -/
theorem becSaddlepoint_unique {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {n : ℕ} (hn : 0 < n) {k : ℝ} (hk₀ : 0 < k) (hk₁ : k < (n : ℝ)) (s : ℝ) :
    becCGFDeriv δ n s = k ↔ s = becSaddlepoint δ n k := by
  refine ⟨fun h_eq ↦ ?_, fun hs ↦ hs ▸ becCGFDeriv_becSaddlepoint hδ₀ hδ₁ hn hk₀ hk₁⟩
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1δ : 0 < 1 - δ := by linarith
  have hk_sub : 0 < 1 - k / (n : ℝ) := sub_pos.mpr ((div_lt_one hn').mpr hk₁)
  have h_den_pos : 0 < δ + (1 - δ) * Real.exp s := by positivity
  unfold becCGFDeriv at h_eq
  have h_cross : (n : ℝ) * (1 - δ) * Real.exp s = k * (δ + (1 - δ) * Real.exp s) :=
    (div_eq_iff h_den_pos.ne').mp h_eq
  have h_exp_eq : Real.exp s = ((k / (n : ℝ)) * δ) / ((1 - k / (n : ℝ)) * (1 - δ)) := by
    rw [eq_div_iff (mul_pos hk_sub h1δ).ne']
    apply mul_left_cancel₀ hn'.ne'
    calc
      (n : ℝ) * (Real.exp s * ((1 - k / (n : ℝ)) * (1 - δ)))
          = (n : ℝ) * (1 - δ) * Real.exp s - k * (1 - δ) * Real.exp s := by
              field_simp [hn'.ne']
      _ = k * δ := by linear_combination h_cross
      _ = (n : ℝ) * ((k / (n : ℝ)) * δ) := by field_simp [hn'.ne']
  have h_log := congrArg Real.log h_exp_eq
  rwa [Real.log_exp] at h_log

/-! ### Lattice Overshoot Analysis (Section III-B, lines 84–91) -/

/-- Smallest lattice point $k = a + \lceil (\gamma - a) / h \rceil \cdot h$ greater than or equal
to threshold $\gamma$ on the lattice $a + \mathbb{Z} \cdot h$
(Section III-B, lines 66 and 84–86). -/
def smallestLatticePoint (a h γ : ℝ) : ℝ :=
  a + (⌈(γ - a) / h⌉ : ℝ) * h

/-- Lattice overshoot $D \triangleq k - \gamma$ at threshold $\gamma$ (Section III-B, line 85). -/
def latticeOvershoot (a h γ : ℝ) : ℝ :=
  smallestLatticePoint a h γ - γ

/-- `smallestLatticePoint a h γ` belongs to the lattice
$\{a + m \cdot h \mid m \in \mathbb{Z}\}$. -/
theorem smallestLatticePoint_mem_lattice (a h γ : ℝ) :
    ∃ m : ℤ, smallestLatticePoint a h γ = a + (m : ℝ) * h :=
  ⟨⌈(γ - a) / h⌉, rfl⟩

/-- For step size $h > 0$, $\gamma \le \mathrm{smallestLatticePoint}\;a\;h\;\gamma$. -/
theorem le_smallestLatticePoint {a h γ : ℝ} (hh : 0 < h) :
    γ ≤ smallestLatticePoint a h γ := by
  unfold smallestLatticePoint
  have h1 : (γ - a) / h ≤ (⌈(γ - a) / h⌉ : ℝ) := Int.le_ceil _
  have h2 : γ - a ≤ (⌈(γ - a) / h⌉ : ℝ) * h := (div_le_iff₀ hh).mp h1
  linarith

/-- For step size $h > 0$, $\mathrm{smallestLatticePoint}\;a\;h\;\gamma < \gamma + h$. -/
theorem smallestLatticePoint_lt_add_step {a h γ : ℝ} (hh : 0 < h) :
    smallestLatticePoint a h γ < γ + h := by
  unfold smallestLatticePoint
  have h1 : (⌈(γ - a) / h⌉ : ℝ) < (γ - a) / h + 1 := Int.ceil_lt_add_one _
  have h2 : (⌈(γ - a) / h⌉ : ℝ) * h < ((γ - a) / h + 1) * h :=
    mul_lt_mul_of_pos_right h1 hh
  have h3 : ((γ - a) / h + 1) * h = γ - a + h := by
    field_simp [hh.ne']
  linarith

/-- Minimality of `smallestLatticePoint`: any lattice point $a + m \cdot h \ge \gamma$ is at least
`smallestLatticePoint a h γ`. -/
theorem smallestLatticePoint_le_of_lattice {a h γ : ℝ} (hh : 0 < h) (m : ℤ)
    (hm : γ ≤ a + (m : ℝ) * h) :
    smallestLatticePoint a h γ ≤ a + (m : ℝ) * h := by
  unfold smallestLatticePoint
  have h1 : (γ - a) / h ≤ (m : ℝ) := (div_le_iff₀ hh).mpr (by linarith)
  have h2 : (⌈(γ - a) / h⌉ : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast Int.ceil_le.mpr h1
  have h3 : (⌈(γ - a) / h⌉ : ℝ) * h ≤ (m : ℝ) * h :=
    mul_le_mul_of_nonneg_right h2 hh.le
  linarith

/-- For step size $h > 0$, the overshoot $D = k - \gamma$ is nonnegative
(Section III-B, line 85). -/
theorem latticeOvershoot_nonneg {a h γ : ℝ} (hh : 0 < h) :
    0 ≤ latticeOvershoot a h γ :=
  sub_nonneg.mpr (le_smallestLatticePoint hh)

/-- For step size $h > 0$, the overshoot $D = k - \gamma$ is strictly less than one step $h$
(Section III-B, line 85). -/
theorem latticeOvershoot_lt_step {a h γ : ℝ} (hh : 0 < h) :
    latticeOvershoot a h γ < h := by
  unfold latticeOvershoot
  linarith [smallestLatticePoint_lt_add_step (a := a) (γ := γ) hh]

/-- For the BSC with $\delta \in (0, 1/2)$, the overshoot $D$ lies in
$\left[0, \log\left(\frac{1 - \delta}{\delta}\right)\right)$ (Section III-B, line 86). -/
theorem bsc_latticeOvershoot_mem_Ico {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2)
    (n : ℕ) (γ : ℝ) :
    latticeOvershoot ((n : ℝ) * Real.log (2 * δ)) (bscStepSize δ) γ ∈
      Set.Ico 0 (bscStepSize δ) :=
  ⟨latticeOvershoot_nonneg (bscStepSize_pos hδ₀ hδ₁),
   latticeOvershoot_lt_step (bscStepSize_pos hδ₀ hδ₁)⟩

/-- Lower CDF sandwich inequality (Section III-B, line 88): for $h > 0$,
$\mathbb{P}[S_n < \gamma] \le \mathbb{P}[S_n < k]$ where
$k = \mathrm{smallestLatticePoint}\;a\;h\;\gamma$. -/
theorem measureReal_lt_le_measureReal_lt_smallestLatticePoint {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (S : Ω → ℝ) {a h γ : ℝ} (hh : 0 < h) :
    μ.real {ω | S ω < γ} ≤ μ.real {ω | S ω < smallestLatticePoint a h γ} := by
  refine measureReal_mono ?_
  intro ω hω
  exact lt_of_lt_of_le hω (le_smallestLatticePoint hh)

/-- Upper CDF sandwich inequality (Section III-B, line 88): for $h > 0$,
$\mathbb{P}[S_n < k] \le \mathbb{P}[S_n < \gamma + h]$. -/
theorem measureReal_lt_smallestLatticePoint_le_measureReal_lt_add_step {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (S : Ω → ℝ) {a h γ : ℝ} (hh : 0 < h) :
    μ.real {ω | S ω < smallestLatticePoint a h γ} ≤ μ.real {ω | S ω < γ + h} := by
  refine measureReal_mono ?_
  intro ω hω
  exact lt_trans hω (smallestLatticePoint_lt_add_step hh)

/-- Pointwise equivalence on the lattice $a + \mathbb{Z} \cdot h$: for $h > 0$ and
$m \in \mathbb{Z}$,
$a + m \cdot h < \gamma \iff a + m \cdot h < \mathrm{smallestLatticePoint}\;a\;h\;\gamma$. -/
theorem lattice_point_lt_iff_lt_smallestLatticePoint {a h γ : ℝ} (hh : 0 < h) (m : ℤ) :
    a + (m : ℝ) * h < γ ↔ a + (m : ℝ) * h < smallestLatticePoint a h γ := by
  unfold smallestLatticePoint
  have h1 : a + (m : ℝ) * h < γ ↔ (m : ℝ) < (γ - a) / h := by
    rw [← lt_sub_iff_add_lt', ← lt_div_iff₀ hh]
  have h2 : (m : ℝ) < (γ - a) / h ↔ m < ⌈(γ - a) / h⌉ := Int.lt_ceil.symm
  have h3 : m < ⌈(γ - a) / h⌉ ↔ (m : ℝ) < (⌈(γ - a) / h⌉ : ℝ) := Int.cast_lt.symm
  have h4 : (m : ℝ) < (⌈(γ - a) / h⌉ : ℝ) ↔
      a + (m : ℝ) * h < a + (⌈(γ - a) / h⌉ : ℝ) * h := by
    rw [add_lt_add_iff_left, mul_lt_mul_iff_left₀ hh]
  exact h1.trans (h2.trans (h3.trans h4))

/-- Exact threshold replacement for almost-surely lattice-valued random variables
(Section II-B line 111 and Section III-B line 66): if $S_n \in a + \mathbb{Z} \cdot h$ almost
surely and $h > 0$, then
$\mathbb{P}[S_n < \gamma] = \mathbb{P}[S_n < \mathrm{smallestLatticePoint}\;a\;h\;\gamma]$. -/
theorem measureReal_lt_eq_measureReal_lt_smallestLatticePoint {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Ω → ℝ) {a h γ : ℝ} (hh : 0 < h)
    (h_lat : ∀ᵐ ω ∂μ, ∃ m : ℤ, S ω = a + (m : ℝ) * h) :
    μ.real {ω | S ω < γ} = μ.real {ω | S ω < smallestLatticePoint a h γ} := by
  refine measureReal_congr ?_
  filter_upwards [h_lat] with ω ⟨m, hm⟩
  rw [hm]
  exact lattice_point_lt_iff_lt_smallestLatticePoint hh m

end Papers.arxiv_2604_16049
