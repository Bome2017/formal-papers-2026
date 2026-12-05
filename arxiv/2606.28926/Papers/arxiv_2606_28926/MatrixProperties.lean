module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenyu Liu, Huaze Tang, Shao-Lun Huang, "A
   Theoretical Interpretation of In-Context Learning via Probabilistic Modeling",
   arXiv:2606.28926 (v1), https://arxiv.org/abs/2606.28926. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.Matrix.PosSemidef.Determinant
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.LinearAlgebra.Matrix.Vec
public import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Matrix Inequalities and Gaussian Exponential-Family Model for In-Context Learning

This module formalizes the matrix trace, Loewner-order, and determinant inequalities governing the
expected excessive risk (EER) coefficient for exponential families, together with the concrete
diagonal-covariance Gaussian conditional distribution example from Section III of Liu, Tang, and
Huang, *A Theoretical Interpretation of In-Context Learning via Probabilistic Modeling*
(`arXiv:2606.28926v1`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

### Part 1: Matrix Trace, Loewner Order, and Determinant Bounds for the EER Coefficient
* `Papers.«arxiv-2606.28926».expFamilyEERCoeff`: the exponential-family EER coefficient matrix
  functional $r(J_{\mathrm{Q}}, \bar{J}) = \frac{1}{2}\,\mathrm{tr}(J_{\mathrm{Q}} \bar{J}^{-1})$.
* `Papers.«arxiv-2606.28926».expFamilyEERCoeff_eq_half_trace_sqrt_inv_sandwich`: the square-root
  sandwich representation
  $r(J_{\mathrm{Q}}, \bar{J}) = \frac{1}{2}\,\mathrm{tr}(\bar{J}^{-1/2} J_{\mathrm{Q}}
  \bar{J}^{-1/2})$.
* `Papers.«arxiv-2606.28926».expFamilyEERCoeff_le_of_posSemidef_sub`: monotonicity of the EER
  coefficient in the query Fisher information matrix with respect to the Loewner order.
* `Papers.«arxiv-2606.28926».half_dim_mul_rpow_det_div_le_expFamilyEERCoeff`: trace-determinant
  lower bound
  $\frac{K}{2} (\det J_{\mathrm{Q}} / \det \bar{J})^{1/K} \le r(J_{\mathrm{Q}}, \bar{J})$.
* `Papers.«arxiv-2606.28926».half_dim_le_expFamilyEERCoeff_of_det_le`: under the determinant
  constraint $\det \bar{J} \le \det J_{\mathrm{Q}}$, one has $K / 2 \le r(J_{\mathrm{Q}}, \bar{J})$.
* `Papers.«arxiv-2606.28926».expFamilyEERCoeff_eq_half_dim_of_eq`: equality $r(J_{\mathrm{Q}},
  \bar{J}) = K / 2$ holds when $\bar{J} = J_{\mathrm{Q}}$ is positive definite.
* `Papers.«arxiv-2606.28926».trace_le_card_mul_of_posSemidef_sub`,
  `Papers.«arxiv-2606.28926».dotProduct_mulVec_le_of_posSemidef_sub`, and
  `Papers.«arxiv-2606.28926».trace_mul_le_card_mul_sq_of_posSemidef_sub`: trace and quadratic-form
  upper bounds for positive-semidefinite matrices bounded above by $c_1 I$.

### Part 2: Section III Gaussian Exponential-Family Example
* `Papers.«arxiv-2606.28926».gaussianDiagInvSq`: the diagonal inverse-variance matrix
  $\mathrm{diag}(x)^{-2}$.
* `Papers.«arxiv-2606.28926».gaussianCondDensity`,
  `Papers.«arxiv-2606.28926».gaussianEmbedding`,
  `Papers.«arxiv-2606.28926».gaussianLogPartition`, and
  `Papers.«arxiv-2606.28926».gaussianBaseDensity`: the conditional density, sufficient-statistic
  embedding $f(x, y) = \mathrm{diag}(x)^{-2} y$, log-partition function
  $b(\underline{\alpha}, x) = \frac{1}{2} \underline{\alpha}^{\mathrm{T}} \mathrm{diag}(x)^{-2}
  \underline{\alpha} + \sum_{k=1}^K \log [x]_k$, and base carrier density.
* `Papers.«arxiv-2606.28926».gaussianCondDensity_eq_expFamily`: exponential-family factorization
  of the Gaussian conditional density.
* `Papers.«arxiv-2606.28926».gaussianCondMeasure` and
  `Papers.«arxiv-2606.28926».gaussianScore`: the product Gaussian conditional probability measure
  $\mathcal{N}(\underline{\alpha}, \mathrm{diag}(x)^2)$ on $\mathbb{R}^K$ and its score vector.
* `Papers.«arxiv-2606.28926».integral_gaussianScore_eq_zero`,
  `Papers.«arxiv-2606.28926».integral_gaussianScore_mul_eq_gaussianDiagInvSq`, and
  `Papers.«arxiv-2606.28926».integral_sum_sq_gaussianScore_sq_le`: exact first, second, and
  fourth score moment evaluations and regularity upper bound $(K^2 + 2K) c_1^2$.
* `Papers.«arxiv-2606.28926».expFamilyEERCoeff_gaussianDiagInvSq_eq`,
  `Papers.«arxiv-2606.28926».expFamilyEERCoeff_gaussianDiagInvSq_of_const`,
  `Papers.«arxiv-2606.28926».expFamilyEERCoeff_gaussianDiagInvSq_le_arithMean`, and
  `Papers.«arxiv-2606.28926».gaussian_expFamilyEERCoeff_ne_arithMean_counterexample`: the exact
  harmonic-mean formula for the Gaussian EER coefficient, its reduction to the arithmetic mean
  when demonstrations share a common scale vector, the general harmonic-arithmetic mean upper
  bound, and a strict-inequality counterexample for heterogeneous demonstration scales.

## Source correspondence
* Section III, Corollary `\label{cor:decay_coeff_exp}` and Eq. `\label{eq:coefficient_exp_family}`:
  `expFamilyEERCoeff`, `expFamilyEERCoeff_def`, `expFamilyEERCoeff_eq_half_trace_inv_mul`.
* Section III, Corollary `\label{cor:coefficient_properties}` (i)–(ii):
  `expFamilyEERCoeff_eq_half_trace_sqrt_inv_sandwich`,
  `expFamilyEERCoeff_le_of_posSemidef_sub`,
  `half_dim_mul_rpow_det_div_le_expFamilyEERCoeff`,
  `half_dim_le_expFamilyEERCoeff_of_det_le`,
  `expFamilyEERCoeff_eq_half_dim_of_eq`.
* Section III, Gaussian example, Eq. `\label{eq:pdf_gauss}` (lines 329–339):
  `gaussianDiagInvSq`, `gaussianCondDensity`, `gaussianEmbedding`, `gaussianLogPartition`,
  `gaussianBaseDensity`, `gaussianCondDensity_eq_expFamily`, `gaussianCondMeasure`,
  `gaussianScore`, `integral_gaussianScore_eq_zero`,
  `integral_gaussianScore_mul_eq_gaussianDiagInvSq`,
  `integral_sum_sq_gaussianScore_sq_le`,
  `expFamilyEERCoeff_gaussianDiagInvSq_eq`,
  `expFamilyEERCoeff_gaussianDiagInvSq_of_const`,
  `expFamilyEERCoeff_gaussianDiagInvSq_le_arithMean`.

## Formalization notes
* In Section III (line 338 of `ICL-ISIT-2026-V2.tex`, `arXiv:2606.28926v1`), the paper writes that
  for the Gaussian example $Y \mid X = x \sim \mathcal{N}(\underline{\alpha}, \mathrm{diag}(x)^2)$
  with $J(\underline{\alpha}; x) = \mathrm{diag}(x)^{-2}$, substituting into
  $r(x_{\mathrm{Q}}; x^n) = \frac{1}{2}\,\mathrm{tr}\{J(\underline{\alpha}; x_{\mathrm{Q}})
  \bar{J}(\underline{\alpha}; x^n)^{-1}\}$ gives
  $\frac{1}{2n} \sum_{k=1}^K \sum_{i=1}^n ([x_i]_k^2 / [x_{\mathrm{Q}}]_k^2)$. Because
  $\bar{J}(\underline{\alpha}; x^n) = \frac{1}{n} \sum_{i=1}^n \mathrm{diag}(x_i)^{-2}$ averages
  the inverse variances $[x_i]_k^{-2}$ before matrix inversion, the exact formula is the harmonic
  mean $\frac{1}{2} \sum_{k=1}^K [x_{\mathrm{Q}}]_k^{-2} \bigl(\frac{1}{n} \sum_{i=1}^n
  [x_i]_k^{-2}\bigr)^{-1}$ (`expFamilyEERCoeff_gaussianDiagInvSq_eq`), which is bounded above by
  the arithmetic mean $\frac{1}{2n} \sum_{k=1}^K \sum_{i=1}^n ([x_i]_k^2 / [x_{\mathrm{Q}}]_k^2)$
  (`expFamilyEERCoeff_gaussianDiagInvSq_le_arithMean`), coincides with it when all demonstrations
  share a common scale vector (`expFamilyEERCoeff_gaussianDiagInvSq_of_const`), and is strictly
  smaller for heterogeneous scales (`gaussian_expFamilyEERCoeff_ne_arithMean_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2606_28926

open Matrix MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal MatrixOrder NNReal

/-!
## Part 1: Matrix Trace, Loewner Order, and Determinant Inequalities for the EER Coefficient
-/

/-- The exponential-family expected excessive risk (EER) coefficient matrix functional
$$r(J_{\mathrm{Q}}, \bar{J}) = \frac{1}{2}\,\mathrm{tr}\bigl(J_{\mathrm{Q}} \bar{J}^{-1}\bigr)$$
associated to a $K \times K$ query Fisher information matrix $J_{\mathrm{Q}}$ and an average
demonstration Fisher information matrix $\bar{J}$. -/
noncomputable def expFamilyEERCoeff {K : ℕ} (JQ Jbar : Matrix (Fin K) (Fin K) ℝ) : ℝ :=
  (1 / 2 : ℝ) * (JQ * Jbar⁻¹).trace

/-- Explicit unfolding equation for `expFamilyEERCoeff`. -/
theorem expFamilyEERCoeff_def {K : ℕ} (JQ Jbar : Matrix (Fin K) (Fin K) ℝ) :
    expFamilyEERCoeff JQ Jbar = (1 / 2 : ℝ) * (JQ * Jbar⁻¹).trace :=
  rfl

/-- The exponential-family EER coefficient vanishes when the query matrix is zero. -/
@[simp, grind =]
theorem expFamilyEERCoeff_zero_left {K : ℕ} (Jbar : Matrix (Fin K) (Fin K) ℝ) :
    expFamilyEERCoeff (0 : Matrix (Fin K) (Fin K) ℝ) Jbar = 0 := by
  simp [expFamilyEERCoeff]

/-- The exponential-family EER coefficient vanishes when the demonstration matrix is zero. -/
@[simp, grind =]
theorem expFamilyEERCoeff_zero_right {K : ℕ} (JQ : Matrix (Fin K) (Fin K) ℝ) :
    expFamilyEERCoeff JQ (0 : Matrix (Fin K) (Fin K) ℝ) = 0 := by
  simp [expFamilyEERCoeff]

/-- By cyclicity of the matrix trace, $\frac{1}{2}\,\mathrm{tr}(J_{\mathrm{Q}} \bar{J}^{-1}) =
\frac{1}{2}\,\mathrm{tr}(\bar{J}^{-1} J_{\mathrm{Q}})$. -/
theorem expFamilyEERCoeff_eq_half_trace_inv_mul {K : ℕ}
    (JQ Jbar : Matrix (Fin K) (Fin K) ℝ) :
    expFamilyEERCoeff JQ Jbar = (1 / 2 : ℝ) * (Jbar⁻¹ * JQ).trace := by
  rw [expFamilyEERCoeff_def, Matrix.trace_mul_comm]

/-- Additivity of `expFamilyEERCoeff` in the first (query) matrix argument. -/
theorem expFamilyEERCoeff_add_left {K : ℕ}
    (JQ₁ JQ₂ Jbar : Matrix (Fin K) (Fin K) ℝ) :
    expFamilyEERCoeff (JQ₁ + JQ₂) Jbar =
      expFamilyEERCoeff JQ₁ Jbar + expFamilyEERCoeff JQ₂ Jbar := by
  simp only [expFamilyEERCoeff_def, Matrix.add_mul, Matrix.trace_add]
  ring

/-- Linearity of `expFamilyEERCoeff` under subtraction in the first (query) matrix argument. -/
theorem expFamilyEERCoeff_sub_left {K : ℕ}
    (JQ₁ JQ₂ Jbar : Matrix (Fin K) (Fin K) ℝ) :
    expFamilyEERCoeff (JQ₁ - JQ₂) Jbar =
      expFamilyEERCoeff JQ₁ Jbar - expFamilyEERCoeff JQ₂ Jbar := by
  simp only [expFamilyEERCoeff_def, Matrix.sub_mul, Matrix.trace_sub]
  ring

/-- Scalar homogeneity of `expFamilyEERCoeff` in the first (query) matrix argument. -/
theorem expFamilyEERCoeff_smul_left {K : ℕ} (c : ℝ)
    (JQ Jbar : Matrix (Fin K) (Fin K) ℝ) :
    expFamilyEERCoeff (c • JQ) Jbar = c * expFamilyEERCoeff JQ Jbar := by
  simp only [expFamilyEERCoeff_def, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  ring

/-- For a positive-semidefinite matrix $\bar{J}$, the exponential-family EER coefficient is half
the trace of the positive-semidefinite square-root sandwich
$\bar{J}^{-1/2} J_{\mathrm{Q}} \bar{J}^{-1/2}$. -/
theorem expFamilyEERCoeff_eq_half_trace_sqrt_inv_sandwich_of_posSemidef {K : ℕ}
    {Jbar : Matrix (Fin K) (Fin K) ℝ} (hJbar : Jbar.PosSemidef)
    (JQ : Matrix (Fin K) (Fin K) ℝ) :
    expFamilyEERCoeff JQ Jbar =
      (1 / 2 : ℝ) * (CFC.sqrt (Jbar⁻¹) * JQ * CFC.sqrt (Jbar⁻¹)).trace := by
  rw [expFamilyEERCoeff_def, hJbar.inv.trace_sqrt_mul_mul_sqrt JQ]

/-- For a positive-definite matrix $\bar{J}$, the exponential-family EER coefficient equals half
the trace of the square-root sandwich $\bar{J}^{-1/2} J_{\mathrm{Q}} \bar{J}^{-1/2}$. -/
theorem expFamilyEERCoeff_eq_half_trace_sqrt_inv_sandwich {K : ℕ}
    {Jbar : Matrix (Fin K) (Fin K) ℝ} (hJbar : Jbar.PosDef)
    (JQ : Matrix (Fin K) (Fin K) ℝ) :
    expFamilyEERCoeff JQ Jbar =
      (1 / 2 : ℝ) * (CFC.sqrt (Jbar⁻¹) * JQ * CFC.sqrt (Jbar⁻¹)).trace :=
  expFamilyEERCoeff_eq_half_trace_sqrt_inv_sandwich_of_posSemidef hJbar.posSemidef JQ

/-- Sandwiching a positive-semidefinite query matrix $J_{\mathrm{Q}}$ by $\bar{J}^{-1/2}$ produces
a positive-semidefinite matrix. -/
theorem posSemidef_sqrt_inv_mul_mul_sqrt_inv {K : ℕ}
    {JQ : Matrix (Fin K) (Fin K) ℝ} (hJQ : JQ.PosSemidef)
    (Jbar : Matrix (Fin K) (Fin K) ℝ) :
    (CFC.sqrt (Jbar⁻¹) * JQ * CFC.sqrt (Jbar⁻¹)).PosSemidef := by
  have hsqrt : (CFC.sqrt (Jbar⁻¹)).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Jbar⁻¹))).isHermitian
  simpa only [hsqrt.eq] using hJQ.mul_mul_conjTranspose_same (CFC.sqrt (Jbar⁻¹))

/-- If $J_{\mathrm{Q}}$ and $\bar{J}$ are positive semidefinite, then
$\mathrm{tr}(J_{\mathrm{Q}} \bar{J}^{-1}) \ge 0$. -/
theorem trace_mul_inv_nonneg {K : ℕ} {JQ Jbar : Matrix (Fin K) (Fin K) ℝ}
    (hJQ : JQ.PosSemidef) (hJbar : Jbar.PosSemidef) :
    0 ≤ (JQ * Jbar⁻¹).trace := by
  rw [← hJbar.inv.trace_sqrt_mul_mul_sqrt JQ]
  exact (posSemidef_sqrt_inv_mul_mul_sqrt_inv hJQ Jbar).trace_nonneg

/-- If $J_{\mathrm{Q}}$ and $\bar{J}$ are positive semidefinite, then the EER coefficient
$r(J_{\mathrm{Q}}, \bar{J})$ is nonnegative. -/
theorem expFamilyEERCoeff_nonneg {K : ℕ} {JQ Jbar : Matrix (Fin K) (Fin K) ℝ}
    (hJQ : JQ.PosSemidef) (hJbar : Jbar.PosSemidef) :
    0 ≤ expFamilyEERCoeff JQ Jbar := by
  rw [expFamilyEERCoeff_def]
  exact mul_nonneg (by norm_num) (trace_mul_inv_nonneg hJQ hJbar)

/-- If $J_{\mathrm{Q}}$ is positive semidefinite and $\bar{J}$ is positive definite, then the EER
coefficient $r(J_{\mathrm{Q}}, \bar{J})$ is nonnegative. -/
theorem expFamilyEERCoeff_nonneg_of_posDef {K : ℕ} {JQ Jbar : Matrix (Fin K) (Fin K) ℝ}
    (hJQ : JQ.PosSemidef) (hJbar : Jbar.PosDef) :
    0 ≤ expFamilyEERCoeff JQ Jbar :=
  expFamilyEERCoeff_nonneg hJQ hJbar.posSemidef

/-- Monotonicity of the exponential-family EER coefficient in the query Fisher information matrix:
if $\bar{J}$ is positive semidefinite and $J_{\mathrm{Q}} - J_{\mathrm{Q}}'$ is positive
semidefinite ($J_{\mathrm{Q}}' \preceq J_{\mathrm{Q}}$ in the Loewner order), then
$r(J_{\mathrm{Q}}', \bar{J}) \le r(J_{\mathrm{Q}}, \bar{J})$. -/
theorem expFamilyEERCoeff_le_of_posSemidef_sub {K : ℕ}
    {JQ JQ' Jbar : Matrix (Fin K) (Fin K) ℝ}
    (hJbar : Jbar.PosSemidef) (h_le : (JQ - JQ').PosSemidef) :
    expFamilyEERCoeff JQ' Jbar ≤ expFamilyEERCoeff JQ Jbar := by
  have hdiff := expFamilyEERCoeff_nonneg h_le hJbar
  rw [expFamilyEERCoeff_sub_left] at hdiff
  linarith

/-- Monotonicity of the exponential-family EER coefficient in the query Fisher information matrix
when $\bar{J}$ is positive definite and $J_{\mathrm{Q}}' \preceq J_{\mathrm{Q}}$. -/
theorem expFamilyEERCoeff_le_of_posDef_of_posSemidef_sub {K : ℕ}
    {JQ JQ' Jbar : Matrix (Fin K) (Fin K) ℝ}
    (hJbar : Jbar.PosDef) (h_le : (JQ - JQ').PosSemidef) :
    expFamilyEERCoeff JQ' Jbar ≤ expFamilyEERCoeff JQ Jbar :=
  expFamilyEERCoeff_le_of_posSemidef_sub hJbar.posSemidef h_le

/-- Loewner-order formulation of query monotonicity: if $\bar{J}$ is positive semidefinite and
$J_{\mathrm{Q}}' \le J_{\mathrm{Q}}$ in `MatrixOrder`, then
$r(J_{\mathrm{Q}}', \bar{J}) \le r(J_{\mathrm{Q}}, \bar{J})$. -/
theorem expFamilyEERCoeff_mono_left {K : ℕ}
    {JQ JQ' Jbar : Matrix (Fin K) (Fin K) ℝ}
    (hJbar : Jbar.PosSemidef) (h_le : JQ' ≤ JQ) :
    expFamilyEERCoeff JQ' Jbar ≤ expFamilyEERCoeff JQ Jbar :=
  expFamilyEERCoeff_le_of_posSemidef_sub hJbar (Matrix.le_iff.mp h_le)

/-- General trace-determinant lower bound for the exponential-family EER coefficient: for $K \ge 1$,
positive-semidefinite $J_{\mathrm{Q}}$, and positive-definite $\bar{J}$,
$$\frac{K}{2} \left(\frac{\det J_{\mathrm{Q}}}{\det \bar{J}}\right)^{1/K} \le
  r(J_{\mathrm{Q}}, \bar{J}).$$ -/
theorem half_dim_mul_rpow_det_div_le_expFamilyEERCoeff {K : ℕ} [NeZero K]
    {JQ Jbar : Matrix (Fin K) (Fin K) ℝ} (hJQ : JQ.PosSemidef) (hJbar : Jbar.PosDef) :
    ((K : ℝ) / 2) * (JQ.det / Jbar.det) ^ ((K : ℝ)⁻¹) ≤ expFamilyEERCoeff JQ Jbar := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
  have hdet_ineq := hJQ.det_mul_det_le_trace_mul_div_card_pow hJbar.posSemidef.inv
  rw [Fintype.card_fin, Matrix.det_nonsing_inv, Ring.inverse_eq_inv,
    ← div_eq_mul_inv] at hdet_ineq
  have hdiv_nonneg : 0 ≤ JQ.det / Jbar.det :=
    div_nonneg hJQ.det_nonneg hJbar.det_pos.le
  have htr_div_nonneg : 0 ≤ (JQ * Jbar⁻¹).trace / (K : ℝ) :=
    div_nonneg (trace_mul_inv_nonneg hJQ hJbar.posSemidef) hK_pos.le
  have hrpow := Real.rpow_le_rpow hdiv_nonneg hdet_ineq (inv_nonneg.mpr hK_pos.le)
  rw [← Real.rpow_natCast ((JQ * Jbar⁻¹).trace / (K : ℝ)) K,
    ← Real.rpow_mul htr_div_nonneg, mul_inv_cancel₀ hK_ne, Real.rpow_one] at hrpow
  calc
    ((K : ℝ) / 2) * (JQ.det / Jbar.det) ^ ((K : ℝ)⁻¹)
      ≤ ((K : ℝ) / 2) * ((JQ * Jbar⁻¹).trace / (K : ℝ)) :=
        mul_le_mul_of_nonneg_left hrpow (by positivity)
    _ = expFamilyEERCoeff JQ Jbar := by
        rw [expFamilyEERCoeff_def]
        field_simp [hK_ne]

/-- Determinant-constrained lower bound on the exponential-family EER coefficient: if
$J_{\mathrm{Q}}$ is positive semidefinite, $\bar{J}$ is positive definite, and
$\det \bar{J} \le \det J_{\mathrm{Q}}$, then $K / 2 \le r(J_{\mathrm{Q}}, \bar{J})$. -/
theorem half_dim_le_expFamilyEERCoeff_of_det_le {K : ℕ}
    {JQ Jbar : Matrix (Fin K) (Fin K) ℝ} (hJQ : JQ.PosSemidef) (hJbar : Jbar.PosDef)
    (hdet : Jbar.det ≤ JQ.det) :
    (K : ℝ) / 2 ≤ expFamilyEERCoeff JQ Jbar := by
  rcases eq_or_ne K 0 with rfl | hK
  · simpa using expFamilyEERCoeff_nonneg hJQ hJbar.posSemidef
  · have : NeZero K := ⟨hK⟩
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
    have h1_le_div : 1 ≤ JQ.det / Jbar.det := (one_le_div hJbar.det_pos).mpr hdet
    have h1_le_rpow : 1 ≤ (JQ.det / Jbar.det) ^ ((K : ℝ)⁻¹) :=
      Real.one_le_rpow h1_le_div (inv_nonneg.mpr hK_pos.le)
    calc
      (K : ℝ) / 2 = ((K : ℝ) / 2) * 1 := (mul_one _).symm
      _ ≤ ((K : ℝ) / 2) * (JQ.det / Jbar.det) ^ ((K : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left h1_le_rpow (by positivity)
      _ ≤ expFamilyEERCoeff JQ Jbar :=
        half_dim_mul_rpow_det_div_le_expFamilyEERCoeff hJQ hJbar

/-- Equality attainment in the determinant-constrained lower bound: when $\bar{J} = J_{\mathrm{Q}}$
is positive definite, $r(J_{\mathrm{Q}}, \bar{J}) = K / 2$. -/
theorem expFamilyEERCoeff_eq_half_dim_of_eq {K : ℕ}
    {JQ Jbar : Matrix (Fin K) (Fin K) ℝ} (hJbar : Jbar.PosDef) (heq : Jbar = JQ) :
    expFamilyEERCoeff JQ Jbar = (K : ℝ) / 2 := by
  subst heq
  have hunit : IsUnit Jbar.det := isUnit_iff_ne_zero.mpr hJbar.det_pos.ne'
  rw [expFamilyEERCoeff_def, Matrix.mul_nonsing_inv Jbar hunit, Matrix.trace_one,
    Fintype.card_fin]
  ring

/-- The exponential-family EER coefficient of a positive-definite matrix with itself is $K / 2$. -/
@[simp]
theorem expFamilyEERCoeff_self {K : ℕ} {J : Matrix (Fin K) (Fin K) ℝ} (hJ : J.PosDef) :
    expFamilyEERCoeff J J = (K : ℝ) / 2 :=
  expFamilyEERCoeff_eq_half_dim_of_eq hJ rfl

/-!
### Trace and Quadratic-Form Bounds under Loewner Upper and Lower Bounds
-/

/-- If $J \preceq c_1 I$ in the Loewner order (that is, $c_1 I - J$ is positive semidefinite),
then $\mathrm{tr}(J) \le K c_1$. -/
theorem trace_le_card_mul_of_posSemidef_sub {K : ℕ}
    {J : Matrix (Fin K) (Fin K) ℝ} {c₁ : ℝ}
    (hJ_ub : (c₁ • (1 : Matrix (Fin K) (Fin K) ℝ) - J).PosSemidef) :
    J.trace ≤ (K : ℝ) * c₁ := by
  have htr := hJ_ub.trace_nonneg
  simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul] at htr
  linarith

/-- If $J \preceq c_1 I$ in the Loewner order, then for every vector $v \in \mathbb{R}^K$,
$v^{\mathrm{T}} J v \le c_1 (v^{\mathrm{T}} v)$. -/
theorem dotProduct_mulVec_le_of_posSemidef_sub {K : ℕ}
    {J : Matrix (Fin K) (Fin K) ℝ} {c₁ : ℝ}
    (hJ_ub : (c₁ • (1 : Matrix (Fin K) (Fin K) ℝ) - J).PosSemidef) (v : Fin K → ℝ) :
    v ⬝ᵥ (J *ᵥ v) ≤ c₁ * (v ⬝ᵥ v) := by
  have hq := hJ_ub.dotProduct_mulVec_nonneg v
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] at hq
  linarith

/-- If $c_2 I \preceq J$ in the Loewner order (that is, $J - c_2 I$ is positive semidefinite),
then for every vector $v \in \mathbb{R}^K$, $c_2 (v^{\mathrm{T}} v) \le v^{\mathrm{T}} J v$. -/
theorem mul_dotProduct_le_dotProduct_mulVec_of_posSemidef_sub {K : ℕ}
    {J : Matrix (Fin K) (Fin K) ℝ} {c₂ : ℝ}
    (hJ_lb : (J - c₂ • (1 : Matrix (Fin K) (Fin K) ℝ)).PosSemidef) (v : Fin K → ℝ) :
    c₂ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (J *ᵥ v) := by
  have hq := hJ_lb.dotProduct_mulVec_nonneg v
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] at hq
  linarith

/-- If $J_1 \preceq c_1 I$ and $J_2$ is positive semidefinite, then
$\mathrm{tr}(J_1 J_2) \le c_1\,\mathrm{tr}(J_2)$. -/
theorem trace_mul_le_mul_trace_of_posSemidef_sub {K : ℕ}
    {J₁ J₂ : Matrix (Fin K) (Fin K) ℝ} {c₁ : ℝ}
    (hJ₁_ub : (c₁ • (1 : Matrix (Fin K) (Fin K) ℝ) - J₁).PosSemidef)
    (hJ₂_psd : J₂.PosSemidef) :
    (J₁ * J₂).trace ≤ c₁ * J₂.trace := by
  have htr : 0 ≤ ((1 : Matrix (Fin K) (Fin K) ℝ)ᵀ *
      (c₁ • (1 : Matrix (Fin K) (Fin K) ℝ) - J₁) * 1 * J₂).trace :=
    hJ₁_ub.trace_transpose_mul_mul_mul_nonneg hJ₂_psd 1
  simp only [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.sub_mul,
    Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] at htr
  linarith

/-- If $0 \preceq J_1 \preceq c_1 I$ and $0 \preceq J_2 \preceq c_1 I$ with $c_1 \ge 0$, then
$0 \le \mathrm{tr}(J_1 J_2) \le K c_1^2$. -/
theorem trace_mul_le_card_mul_sq_of_posSemidef_sub {K : ℕ}
    {J₁ J₂ : Matrix (Fin K) (Fin K) ℝ} {c₁ : ℝ}
    (hJ₁_psd : J₁.PosSemidef)
    (hJ₁_ub : (c₁ • (1 : Matrix (Fin K) (Fin K) ℝ) - J₁).PosSemidef)
    (hJ₂_psd : J₂.PosSemidef)
    (hJ₂_ub : (c₁ • (1 : Matrix (Fin K) (Fin K) ℝ) - J₂).PosSemidef)
    (hc₁ : 0 ≤ c₁) :
    0 ≤ (J₁ * J₂).trace ∧ (J₁ * J₂).trace ≤ (K : ℝ) * c₁ ^ 2 := by
  refine ⟨?_, ?_⟩
  · simpa using hJ₁_psd.trace_transpose_mul_mul_mul_nonneg hJ₂_psd 1
  · have h1 := trace_mul_le_mul_trace_of_posSemidef_sub hJ₁_ub hJ₂_psd
    have h2 := trace_le_card_mul_of_posSemidef_sub hJ₂_ub
    calc
      (J₁ * J₂).trace ≤ c₁ * J₂.trace := h1
      _ ≤ c₁ * ((K : ℝ) * c₁) := mul_le_mul_of_nonneg_left h2 hc₁
      _ = (K : ℝ) * c₁ ^ 2 := by ring

/-!
## Part 2: Section III Gaussian Exponential-Family Example
-/

/-- The diagonal inverse-variance matrix $\mathrm{diag}(x)^{-2}$ with $(k, k)$-entry $[x]_k^{-2}$,
which is the Fisher information matrix $J(\underline{\alpha}; x)$ of the conditional Gaussian model
$\mathcal{N}(\underline{\alpha}, \mathrm{diag}(x)^2)$. -/
noncomputable def gaussianDiagInvSq {K : ℕ} (x : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.diagonal (fun k ↦ (x k)⁻¹ ^ 2)

/-- Explicit unfolding equation for `gaussianDiagInvSq`. -/
theorem gaussianDiagInvSq_def {K : ℕ} (x : Fin K → ℝ) :
    gaussianDiagInvSq x = Matrix.diagonal (fun k ↦ (x k)⁻¹ ^ 2) :=
  rfl

/-- Diagonal entry of `gaussianDiagInvSq`. -/
@[simp, grind =]
theorem gaussianDiagInvSq_apply_same {K : ℕ} (x : Fin K → ℝ) (k : Fin K) :
    gaussianDiagInvSq x k k = (x k)⁻¹ ^ 2 := by
  simp [gaussianDiagInvSq]

/-- Off-diagonal entry of `gaussianDiagInvSq`. -/
theorem gaussianDiagInvSq_apply_of_ne {K : ℕ} (x : Fin K → ℝ) {j k : Fin K} (hjk : j ≠ k) :
    gaussianDiagInvSq x j k = 0 := by
  simp [gaussianDiagInvSq, hjk]

/-- Action of `gaussianDiagInvSq x` on a vector $v \in \mathbb{R}^K$. -/
@[simp, grind =]
theorem gaussianDiagInvSq_mulVec {K : ℕ} (x v : Fin K → ℝ) (k : Fin K) :
    (gaussianDiagInvSq x *ᵥ v) k = (x k)⁻¹ ^ 2 * v k := by
  rw [gaussianDiagInvSq_def, Matrix.mulVec_diagonal]

/-- Quadratic form $u^{\mathrm{T}} \mathrm{diag}(x)^{-2} v$ of `gaussianDiagInvSq x`. -/
theorem dotProduct_gaussianDiagInvSq_mulVec {K : ℕ} (x u v : Fin K → ℝ) :
    u ⬝ᵥ (gaussianDiagInvSq x *ᵥ v) = ∑ k : Fin K, u k * ((x k)⁻¹ ^ 2 * v k) := by
  simp [dotProduct]

/-- The matrix `gaussianDiagInvSq x` is always positive semidefinite. -/
theorem gaussianDiagInvSq_posSemidef {K : ℕ} (x : Fin K → ℝ) :
    (gaussianDiagInvSq x).PosSemidef := by
  rw [gaussianDiagInvSq_def, Matrix.posSemidef_diagonal_iff]
  intro k
  exact sq_nonneg _

/-- The matrix `gaussianDiagInvSq x` is positive definite whenever all coordinates of $x$ are
nonzero. -/
theorem gaussianDiagInvSq_posDef {K : ℕ} {x : Fin K → ℝ} (hx : ∀ k, x k ≠ 0) :
    (gaussianDiagInvSq x).PosDef := by
  rw [gaussianDiagInvSq_def, Matrix.posDef_diagonal_iff]
  intro k
  exact sq_pos_of_ne_zero (inv_ne_zero (hx k))

/-- The conditional Gaussian probability density function
$$P_{Y \mid X}^{\underline{\alpha}}(y \mid x) =
  \frac{1}{\sqrt{2\pi}^K \prod_{k=1}^K [x]_k}
  \exp\Bigl(-\frac{1}{2} (y - \underline{\alpha})^{\mathrm{T}}
    \mathrm{diag}(x)^{-2} (y - \underline{\alpha})\Bigr)$$
for $Y \mid X = x \sim \mathcal{N}(\underline{\alpha}, \mathrm{diag}(x)^2)$. -/
noncomputable def gaussianCondDensity {K : ℕ} (α x y : Fin K → ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi) ^ K * ∏ k : Fin K, x k)⁻¹ *
    Real.exp (-(1 / 2 : ℝ) * ((y - α) ⬝ᵥ (gaussianDiagInvSq x *ᵥ (y - α))))

/-- Explicit unfolding equation for `gaussianCondDensity`. -/
theorem gaussianCondDensity_def {K : ℕ} (α x y : Fin K → ℝ) :
    gaussianCondDensity α x y =
      (Real.sqrt (2 * Real.pi) ^ K * ∏ k : Fin K, x k)⁻¹ *
        Real.exp (-(1 / 2 : ℝ) * ((y - α) ⬝ᵥ (gaussianDiagInvSq x *ᵥ (y - α)))) :=
  rfl

/-- The sufficient-statistic semantic embedding $f(x, y) = \mathrm{diag}(x)^{-2} y$ of the
conditional Gaussian exponential family. -/
noncomputable def gaussianEmbedding {K : ℕ} (x y : Fin K → ℝ) : Fin K → ℝ :=
  gaussianDiagInvSq x *ᵥ y

/-- Explicit unfolding equation for `gaussianEmbedding`. -/
theorem gaussianEmbedding_def {K : ℕ} (x y : Fin K → ℝ) :
    gaussianEmbedding x y = gaussianDiagInvSq x *ᵥ y :=
  rfl

/-- Coordinatewise formula for `gaussianEmbedding`: $[f(x, y)]_k = [x]_k^{-2} [y]_k$. -/
@[simp, grind =]
theorem gaussianEmbedding_apply {K : ℕ} (x y : Fin K → ℝ) (k : Fin K) :
    gaussianEmbedding x y k = (x k)⁻¹ ^ 2 * y k := by
  simp [gaussianEmbedding]

/-- The log-partition function
$$b(\underline{\alpha}, x) =
  \frac{1}{2} \underline{\alpha}^{\mathrm{T}} \mathrm{diag}(x)^{-2} \underline{\alpha} +
  \sum_{k=1}^K \log [x]_k$$
of the conditional Gaussian exponential family. -/
noncomputable def gaussianLogPartition {K : ℕ} (α x : Fin K → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (α ⬝ᵥ (gaussianDiagInvSq x *ᵥ α)) + ∑ k : Fin K, Real.log (x k)

/-- Explicit unfolding equation for `gaussianLogPartition`. -/
theorem gaussianLogPartition_def {K : ℕ} (α x : Fin K → ℝ) :
    gaussianLogPartition α x =
      (1 / 2 : ℝ) * (α ⬝ᵥ (gaussianDiagInvSq x *ᵥ α)) + ∑ k : Fin K, Real.log (x k) :=
  rfl

/-- The base carrier density
$$P_Y(y; x) = \frac{1}{\sqrt{2\pi}^K}
  \exp\Bigl(-\frac{1}{2} y^{\mathrm{T}} \mathrm{diag}(x)^{-2} y\Bigr)$$
of the conditional Gaussian exponential family. -/
noncomputable def gaussianBaseDensity {K : ℕ} (x y : Fin K → ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi) ^ K)⁻¹ *
    Real.exp (-(1 / 2 : ℝ) * (y ⬝ᵥ (gaussianDiagInvSq x *ᵥ y)))

/-- Explicit unfolding equation for `gaussianBaseDensity`. -/
theorem gaussianBaseDensity_def {K : ℕ} (x y : Fin K → ℝ) :
    gaussianBaseDensity x y =
      (Real.sqrt (2 * Real.pi) ^ K)⁻¹ *
        Real.exp (-(1 / 2 : ℝ) * (y ⬝ᵥ (gaussianDiagInvSq x *ᵥ y))) :=
  rfl

/-- The base carrier density `gaussianBaseDensity x y` is strictly positive everywhere. -/
theorem gaussianBaseDensity_pos {K : ℕ} (x y : Fin K → ℝ) :
    0 < gaussianBaseDensity x y := by
  rw [gaussianBaseDensity_def]
  have hpi : 0 < Real.sqrt (2 * Real.pi) ^ K :=
    pow_pos (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)) K
  exact mul_pos (inv_pos.mpr hpi) (Real.exp_pos _)

/-- Exponential-family factorization of the conditional Gaussian density: for $[x]_k > 0$,
$$P_{Y \mid X}^{\underline{\alpha}}(y \mid x) =
  P_Y(y; x)\,\exp\bigl(\underline{\alpha}^{\mathrm{T}} f(x, y) - b(\underline{\alpha}, x)\bigr).$$
-/
theorem gaussianCondDensity_eq_expFamily {K : ℕ} (α : Fin K → ℝ)
    {x : Fin K → ℝ} (hx : ∀ k, 0 < x k) (y : Fin K → ℝ) :
    gaussianCondDensity α x y =
      gaussianBaseDensity x y *
        Real.exp ((α ⬝ᵥ gaussianEmbedding x y) - gaussianLogPartition α x) := by
  have hprod_exp : (∏ k : Fin K, x k) = Real.exp (∑ k : Fin K, Real.log (x k)) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    exact (Real.exp_log (hx k)).symm
  have hquad :
      (y - α) ⬝ᵥ (gaussianDiagInvSq x *ᵥ (y - α)) =
        (y ⬝ᵥ (gaussianDiagInvSq x *ᵥ y)) - 2 * (α ⬝ᵥ gaussianEmbedding x y) +
          (α ⬝ᵥ (gaussianDiagInvSq x *ᵥ α)) := by
    simp only [gaussianEmbedding_def, dotProduct_gaussianDiagInvSq_mulVec, Pi.sub_apply]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [gaussianCondDensity_def, gaussianBaseDensity_def, gaussianLogPartition_def,
    mul_inv, hprod_exp, ← Real.exp_neg, hquad]
  have hexp_combine :
      (Real.sqrt (2 * Real.pi) ^ K)⁻¹ * Real.exp (-(∑ k : Fin K, Real.log (x k))) *
        Real.exp (-(1 / 2 : ℝ) * (y ⬝ᵥ (gaussianDiagInvSq x *ᵥ y) -
          2 * (α ⬝ᵥ gaussianEmbedding x y) + α ⬝ᵥ (gaussianDiagInvSq x *ᵥ α))) =
      (Real.sqrt (2 * Real.pi) ^ K)⁻¹ *
        (Real.exp (-(∑ k : Fin K, Real.log (x k))) *
          Real.exp (-(1 / 2 : ℝ) * (y ⬝ᵥ (gaussianDiagInvSq x *ᵥ y) -
            2 * (α ⬝ᵥ gaussianEmbedding x y) + α ⬝ᵥ (gaussianDiagInvSq x *ᵥ α)))) := by
    ring
  rw [hexp_combine, ← Real.exp_add, mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- The conditional Gaussian density `gaussianCondDensity α x y` is strictly positive when
$[x]_k > 0$ for all $k$. -/
theorem gaussianCondDensity_pos {K : ℕ} (α : Fin K → ℝ)
    {x : Fin K → ℝ} (hx : ∀ k, 0 < x k) (y : Fin K → ℝ) :
    0 < gaussianCondDensity α x y := by
  rw [gaussianCondDensity_eq_expFamily α hx y]
  exact mul_pos (gaussianBaseDensity_pos x y) (Real.exp_pos _)

/-- Log-density decomposition of the conditional Gaussian exponential family: for $[x]_k > 0$,
$$\log P_{Y \mid X}^{\underline{\alpha}}(y \mid x) =
  \log P_Y(y; x) + \underline{\alpha}^{\mathrm{T}} f(x, y) - b(\underline{\alpha}, x).$$ -/
theorem log_gaussianCondDensity_eq {K : ℕ} (α : Fin K → ℝ)
    {x : Fin K → ℝ} (hx : ∀ k, 0 < x k) (y : Fin K → ℝ) :
    Real.log (gaussianCondDensity α x y) =
      Real.log (gaussianBaseDensity x y) +
        (α ⬝ᵥ gaussianEmbedding x y) - gaussianLogPartition α x := by
  rw [gaussianCondDensity_eq_expFamily α hx y,
    Real.log_mul (gaussianBaseDensity_pos x y).ne' (Real.exp_pos _).ne',
    Real.log_exp]
  ring

/-!
### Product Gaussian Conditional Measure and Score Moments
-/

private def gaussianVar {K : ℕ} (x : Fin K → ℝ) (k : Fin K) : ℝ≥0 :=
  ⟨(x k) ^ 2, sq_nonneg (x k)⟩

@[simp]
private lemma coe_gaussianVar {K : ℕ} (x : Fin K → ℝ) (k : Fin K) :
    ((gaussianVar x k : ℝ≥0) : ℝ) = (x k) ^ 2 :=
  rfl

/-- The conditional product Gaussian probability measure
$\mathcal{N}(\underline{\alpha}, \mathrm{diag}(x)^2)$ on $\mathbb{R}^K = \mathrm{Fin}\,K \to
\mathbb{R}$, defined as the product measure of independent coordinate laws
$\mathcal{N}([\underline{\alpha}]_k, [x]_k^2)$. -/
noncomputable def gaussianCondMeasure {K : ℕ} (α x : Fin K → ℝ) :
    MeasureTheory.Measure (Fin K → ℝ) :=
  MeasureTheory.Measure.pi (fun k : Fin K ↦
    ProbabilityTheory.gaussianReal (α k) ⟨(x k) ^ 2, sq_nonneg (x k)⟩)

/-- Explicit unfolding equation for `gaussianCondMeasure`. -/
theorem gaussianCondMeasure_def {K : ℕ} (α x : Fin K → ℝ) :
    gaussianCondMeasure α x =
      MeasureTheory.Measure.pi (fun k : Fin K ↦
        ProbabilityTheory.gaussianReal (α k) ⟨(x k) ^ 2, sq_nonneg (x k)⟩) :=
  rfl

private lemma gaussianCondMeasure_eq_pi {K : ℕ} (α x : Fin K → ℝ) :
    gaussianCondMeasure α x =
      MeasureTheory.Measure.pi (fun k : Fin K ↦
        ProbabilityTheory.gaussianReal (α k) (gaussianVar x k)) :=
  rfl

/-- The conditional Gaussian measure `gaussianCondMeasure α x` is a probability measure on
$\mathbb{R}^K$. -/
instance instIsProbabilityMeasureGaussianCondMeasure {K : ℕ} (α x : Fin K → ℝ) :
    MeasureTheory.IsProbabilityMeasure (gaussianCondMeasure α x) := by
  rw [gaussianCondMeasure_eq_pi]
  infer_instance

/-- The score vector
$$\nabla_{\underline{\alpha}} \log P_{Y \mid X}^{\underline{\alpha}}(y \mid x) =
  f(x, y) - \nabla_{\underline{\alpha}} b(\underline{\alpha}, x) =
  \mathrm{diag}(x)^{-2} (y - \underline{\alpha})$$
of the conditional Gaussian model, with $k$-th coordinate
$[x]_k^{-2} ([y]_k - [\underline{\alpha}]_k)$. -/
noncomputable def gaussianScore {K : ℕ} (α x y : Fin K → ℝ) : Fin K → ℝ :=
  fun k ↦ (x k)⁻¹ ^ 2 * (y k - α k)

/-- Explicit unfolding equation for `gaussianScore`. -/
theorem gaussianScore_def {K : ℕ} (α x y : Fin K → ℝ) :
    gaussianScore α x y = fun k ↦ (x k)⁻¹ ^ 2 * (y k - α k) :=
  rfl

/-- Coordinatewise formula for `gaussianScore`. -/
@[simp, grind =]
theorem gaussianScore_apply {K : ℕ} (α x y : Fin K → ℝ) (k : Fin K) :
    gaussianScore α x y k = (x k)⁻¹ ^ 2 * (y k - α k) :=
  rfl

/-- The Gaussian score vector equals $f(x, y) - \mathrm{diag}(x)^{-2} \underline{\alpha}$. -/
theorem gaussianScore_eq_gaussianEmbedding_sub {K : ℕ} (α x y : Fin K → ℝ) :
    gaussianScore α x y = gaussianEmbedding x y - gaussianDiagInvSq x *ᵥ α := by
  ext k
  simp only [gaussianScore_apply, Pi.sub_apply, gaussianEmbedding_apply,
    gaussianDiagInvSq_mulVec]
  ring

private lemma integrable_sub_gaussianReal (m : ℝ) (v : ℝ≥0) :
    Integrable (fun t : ℝ ↦ t - m) (gaussianReal m v) :=
  ((memLp_id_gaussianReal' (μ := m) (v := v) 1 (by simp)).integrable le_rfl).sub
    (integrable_const m)

private lemma integral_sub_gaussianReal (m : ℝ) (v : ℝ≥0) :
    ∫ t : ℝ, (t - m) ∂(gaussianReal m v) = 0 := by
  have hid : Integrable (fun t : ℝ ↦ t) (gaussianReal m v) :=
    (memLp_id_gaussianReal' (μ := m) (v := v) 1 (by simp)).integrable le_rfl
  rw [integral_sub hid (integrable_const m), integral_id_gaussianReal, integral_const,
    probReal_univ, one_smul, sub_self]

private lemma integrable_sub_sq_gaussianReal (m : ℝ) (v : ℝ≥0) :
    Integrable (fun t : ℝ ↦ (t - m) ^ 2) (gaussianReal m v) :=
  ((memLp_id_gaussianReal' (μ := m) (v := v) 2 (by simp)).sub (memLp_const m)).integrable_sq

private lemma integral_sub_sq_gaussianReal (m : ℝ) (v : ℝ≥0) :
    ∫ t : ℝ, (t - m) ^ 2 ∂(gaussianReal m v) = (v : ℝ) := by
  have h := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal m v 1
  have hdf : (2 * 1 - 1 : ℕ).doubleFactorial = 1 := by norm_num [Nat.doubleFactorial]
  simpa [hdf] using h

private lemma integrable_sub_pow_four_gaussianReal (m : ℝ) (v : ℝ≥0) :
    Integrable (fun t : ℝ ↦ (t - m) ^ 4) (gaussianReal m v) := by
  have h4 : MemLp (fun t : ℝ ↦ t - m) 4 (gaussianReal m v) :=
    (memLp_id_gaussianReal' (μ := m) (v := v) 4 (by simp)).sub (memLp_const m)
  have hr := memLp_one_iff_integrable.mp (h4.norm_rpow (by norm_num) ENNReal.ofNat_ne_top)
  refine hr.congr (Filter.Eventually.of_forall fun t ↦ ?_)
  change ‖t - m‖ ^ (4 : ℝ≥0∞).toReal = (t - m) ^ 4
  have hto : (4 : ℝ≥0∞).toReal = ((4 : ℕ) : ℝ) := by norm_num
  rw [hto, Real.rpow_natCast, Real.norm_eq_abs]
  have habs : |t - m| ^ 4 = (|t - m| ^ 2) ^ 2 := by ring
  rw [habs, sq_abs]
  ring

private lemma prod_eq_mul_of_ne {K : ℕ} {j k : Fin K} (hjk : j ≠ k) (H : Fin K → ℝ)
    (h1 : ∀ i, i ≠ j → i ≠ k → H i = 1) :
    ∏ i : Fin K, H i = H j * H k := by
  rw [← Finset.mul_prod_erase Finset.univ H (Finset.mem_univ j),
    ← Finset.mul_prod_erase (Finset.univ.erase j) H
      (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩)]
  have hrest : ∏ i ∈ (Finset.univ.erase j).erase k, H i = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    rcases Finset.mem_erase.mp hi with ⟨hik, hij⟩
    exact h1 i (Finset.mem_erase.mp hij).1 hik
  rw [hrest, mul_one]

private lemma integrable_coord_mul_of_ne {K : ℕ}
    {μ : Fin K → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    {j k : Fin K} (hjk : j ≠ k) {f g : ℝ → ℝ}
    (hf : Integrable f (μ j)) (hg : Integrable g (μ k)) :
    Integrable (fun y : Fin K → ℝ ↦ f (y j) * g (y k)) (Measure.pi μ) := by
  let F : Fin K → ℝ → ℝ := fun i t ↦ if i = j then f t else if i = k then g t else 1
  have hF : ∀ i, Integrable (F i) (μ i) := by
    intro i
    dsimp [F]
    split_ifs with hij hik
    · subst hij; exact hf
    · subst hik; exact hg
    · exact integrable_const 1
  have hprod := MeasureTheory.Integrable.fintype_prod hF
  refine hprod.congr (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [prod_eq_mul_of_ne hjk (fun i ↦ F i (y i))]
  · simp [F, hjk.symm]
  · intro i hij hik
    simp [F, hij, hik]

private lemma integral_coord_mul_of_ne {K : ℕ}
    {μ : Fin K → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    {j k : Fin K} (hjk : j ≠ k) (f g : ℝ → ℝ) :
    ∫ y : Fin K → ℝ, f (y j) * g (y k) ∂(Measure.pi μ) =
      (∫ t, f t ∂(μ j)) * (∫ t, g t ∂(μ k)) := by
  let F : Fin K → ℝ → ℝ := fun i t ↦ if i = j then f t else if i = k then g t else 1
  have hfun : (fun y : Fin K → ℝ ↦ f (y j) * g (y k)) =
      fun y : Fin K → ℝ ↦ ∏ i : Fin K, F i (y i) := by
    ext y
    symm
    rw [prod_eq_mul_of_ne hjk (fun i ↦ F i (y i))]
    · simp [F, hjk.symm]
    · intro i hij hik
      simp [F, hij, hik]
  rw [hfun, MeasureTheory.integral_fintype_prod_eq_prod]
  rw [prod_eq_mul_of_ne hjk (fun i ↦ ∫ t, F i t ∂(μ i))]
  · simp [F, hjk.symm]
  · intro i hij hik
    simp [F, hij, hik, probReal_univ]

/-- Each coordinate of the score vector `gaussianScore α x y` is integrable under
`gaussianCondMeasure α x`. -/
theorem integrable_gaussianScore {K : ℕ} (α x : Fin K → ℝ) (k : Fin K) :
    Integrable (fun y : Fin K → ℝ ↦ gaussianScore α x y k) (gaussianCondMeasure α x) := by
  rw [gaussianCondMeasure_eq_pi]
  exact MeasureTheory.integrable_comp_eval
    (μ := fun i : Fin K ↦ ProbabilityTheory.gaussianReal (α i) (gaussianVar x i))
    (i := k)
    ((integrable_sub_gaussianReal (α k) (gaussianVar x k)).const_mul ((x k)⁻¹ ^ 2))

/-- First score moment (regularity condition): the score vector has mean zero under
`gaussianCondMeasure α x`,
$$\mathbb{E}_{Y \sim \mathcal{N}(\underline{\alpha}, \mathrm{diag}(x)^2)}
  \bigl[\nabla_{\underline{\alpha}} \log P_{Y \mid X}^{\underline{\alpha}}(Y \mid x)\bigr] = 0.$$
-/
theorem integral_gaussianScore_eq_zero {K : ℕ} (α x : Fin K → ℝ) (k : Fin K) :
    ∫ y, gaussianScore α x y k ∂(gaussianCondMeasure α x) = 0 := by
  rw [gaussianCondMeasure_eq_pi]
  have hcomp := MeasureTheory.integral_comp_eval
    (μ := fun i : Fin K ↦ ProbabilityTheory.gaussianReal (α i) (gaussianVar x i))
    (i := k) (f := fun t : ℝ ↦ (x k)⁻¹ ^ 2 * (t - α k))
    (by fun_prop)
  change ∫ y : Fin K → ℝ, (x k)⁻¹ ^ 2 * (y k - α k)
    ∂(Measure.pi fun i : Fin K ↦ gaussianReal (α i) (gaussianVar x i)) = 0
  rw [hcomp, integral_const_mul, integral_sub_gaussianReal, mul_zero]

/-- Second moment of a single score coordinate under `gaussianCondMeasure α x`: when $[x]_k \ne 0$,
$$\mathbb{E}\bigl[([x]_k^{-2} ([Y]_k - [\underline{\alpha}]_k))^2\bigr] = [x]_k^{-2}.$$ -/
theorem integral_gaussianScore_sq {K : ℕ} (α : Fin K → ℝ) {x : Fin K → ℝ}
    {k : Fin K} (hxk : x k ≠ 0) :
    ∫ y, (gaussianScore α x y k) ^ 2 ∂(gaussianCondMeasure α x) = (x k)⁻¹ ^ 2 := by
  rw [gaussianCondMeasure_eq_pi]
  have hcomp := MeasureTheory.integral_comp_eval
    (μ := fun i : Fin K ↦ ProbabilityTheory.gaussianReal (α i) (gaussianVar x i))
    (i := k) (f := fun t : ℝ ↦ ((x k)⁻¹ ^ 2 * (t - α k)) ^ 2)
    (by fun_prop)
  change ∫ y : Fin K → ℝ, ((x k)⁻¹ ^ 2 * (y k - α k)) ^ 2
    ∂(Measure.pi fun i : Fin K ↦ gaussianReal (α i) (gaussianVar x i)) = (x k)⁻¹ ^ 2
  rw [hcomp]
  have hmul : (fun t : ℝ ↦ ((x k)⁻¹ ^ 2 * (t - α k)) ^ 2) =
      fun t : ℝ ↦ ((x k)⁻¹ ^ 2) ^ 2 * (t - α k) ^ 2 := by
    ext t; ring
  rw [hmul, integral_const_mul, integral_sub_sq_gaussianReal, coe_gaussianVar]
  field_simp [hxk]

/-- Second score moment (Fisher information covariance identity): when $[x]_k \ne 0$ for all $k$,
the score covariance matrix under `gaussianCondMeasure α x` equals $\mathrm{diag}(x)^{-2}$,
$$\mathbb{E}\bigl[s_j(Y) s_k(Y)\bigr] = \bigl[\mathrm{diag}(x)^{-2}\bigr]_{j, k}.$$ -/
theorem integral_gaussianScore_mul_eq_gaussianDiagInvSq {K : ℕ} (α : Fin K → ℝ)
    {x : Fin K → ℝ} (hx : ∀ k, x k ≠ 0) (j k : Fin K) :
    ∫ y, gaussianScore α x y j * gaussianScore α x y k ∂(gaussianCondMeasure α x) =
      gaussianDiagInvSq x j k := by
  by_cases hjk : j = k
  · subst hjk
    simpa only [sq, gaussianDiagInvSq_apply_same] using integral_gaussianScore_sq α (hx j)
  · rw [gaussianDiagInvSq_apply_of_ne x hjk, gaussianCondMeasure_eq_pi]
    have hprod := integral_coord_mul_of_ne
      (μ := fun i : Fin K ↦ ProbabilityTheory.gaussianReal (α i) (gaussianVar x i))
      hjk (fun t : ℝ ↦ (x j)⁻¹ ^ 2 * (t - α j)) (fun t : ℝ ↦ (x k)⁻¹ ^ 2 * (t - α k))
    change ∫ y : Fin K → ℝ, ((x j)⁻¹ ^ 2 * (y j - α j)) * ((x k)⁻¹ ^ 2 * (y k - α k))
      ∂(Measure.pi fun i : Fin K ↦ gaussianReal (α i) (gaussianVar x i)) = 0
    rw [hprod, integral_const_mul, integral_sub_gaussianReal, mul_zero, zero_mul]

/-- Fourth moment of a single score coordinate under `gaussianCondMeasure α x`: when $[x]_k \ne 0$,
$$\mathbb{E}\bigl[([x]_k^{-2} ([Y]_k - [\underline{\alpha}]_k))^4\bigr] = 3 [x]_k^{-4}.$$ -/
theorem integral_gaussianScore_pow_four {K : ℕ} (α : Fin K → ℝ) {x : Fin K → ℝ}
    {k : Fin K} (hxk : x k ≠ 0) :
    ∫ y, (gaussianScore α x y k) ^ 4 ∂(gaussianCondMeasure α x) = 3 * ((x k)⁻¹ ^ 2) ^ 2 := by
  rw [gaussianCondMeasure_eq_pi]
  have hcomp := MeasureTheory.integral_comp_eval
    (μ := fun i : Fin K ↦ ProbabilityTheory.gaussianReal (α i) (gaussianVar x i))
    (i := k) (f := fun t : ℝ ↦ ((x k)⁻¹ ^ 2 * (t - α k)) ^ 4)
    (by fun_prop)
  change ∫ y : Fin K → ℝ, ((x k)⁻¹ ^ 2 * (y k - α k)) ^ 4
    ∂(Measure.pi fun i : Fin K ↦ gaussianReal (α i) (gaussianVar x i)) = 3 * ((x k)⁻¹ ^ 2) ^ 2
  rw [hcomp]
  have hmul : (fun t : ℝ ↦ ((x k)⁻¹ ^ 2 * (t - α k)) ^ 4) =
      fun t : ℝ ↦ ((x k)⁻¹ ^ 2) ^ 4 * (t - α k) ^ 4 := by
    ext t; ring
  rw [hmul, integral_const_mul, TauCeti.Probability.integral_sub_pow_four_gaussianReal,
    coe_gaussianVar]
  field_simp [hxk]

private lemma integrable_gaussianScore_sq_mul_sq {K : ℕ} (α x : Fin K → ℝ) (j k : Fin K) :
    Integrable (fun y : Fin K → ℝ ↦ (gaussianScore α x y j) ^ 2 * (gaussianScore α x y k) ^ 2)
      (gaussianCondMeasure α x) := by
  by_cases hjk : j = k
  · subst hjk
    rw [gaussianCondMeasure_eq_pi]
    have h4 : Integrable (fun t : ℝ ↦ ((x j)⁻¹ ^ 2) ^ 4 * (t - α j) ^ 4)
        (ProbabilityTheory.gaussianReal (α j) (gaussianVar x j)) :=
      (integrable_sub_pow_four_gaussianReal (α j) (gaussianVar x j)).const_mul _
    have hcomp := MeasureTheory.integrable_comp_eval
      (μ := fun i : Fin K ↦ ProbabilityTheory.gaussianReal (α i) (gaussianVar x i))
      (i := j) h4
    refine hcomp.congr (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp [gaussianScore]
    ring
  · rw [gaussianCondMeasure_eq_pi]
    have hj : Integrable (fun t : ℝ ↦ ((x j)⁻¹ ^ 2 * (t - α j)) ^ 2)
        (ProbabilityTheory.gaussianReal (α j) (gaussianVar x j)) := by
      have h := (integrable_sub_sq_gaussianReal (α j) (gaussianVar x j)).const_mul
        (((x j)⁻¹ ^ 2) ^ 2)
      refine h.congr (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp; ring
    have hk : Integrable (fun t : ℝ ↦ ((x k)⁻¹ ^ 2 * (t - α k)) ^ 2)
        (ProbabilityTheory.gaussianReal (α k) (gaussianVar x k)) := by
      have h := (integrable_sub_sq_gaussianReal (α k) (gaussianVar x k)).const_mul
        (((x k)⁻¹ ^ 2) ^ 2)
      refine h.congr (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp; ring
    exact integrable_coord_mul_of_ne
      (μ := fun i : Fin K ↦ ProbabilityTheory.gaussianReal (α i) (gaussianVar x i))
      hjk hj hk

private lemma integral_gaussianScore_sq_mul_sq {K : ℕ} (α : Fin K → ℝ)
    {x : Fin K → ℝ} (hx : ∀ k, x k ≠ 0) (j k : Fin K) :
    ∫ y, (gaussianScore α x y j) ^ 2 * (gaussianScore α x y k) ^ 2 ∂(gaussianCondMeasure α x) =
      (x j)⁻¹ ^ 2 * (x k)⁻¹ ^ 2 + if j = k then 2 * ((x k)⁻¹ ^ 2) ^ 2 else 0 := by
  by_cases hjk : j = k
  · subst hjk
    have hpow4 : (fun y : Fin K → ℝ ↦ (gaussianScore α x y j) ^ 2 * (gaussianScore α x y j) ^ 2) =
        fun y : Fin K → ℝ ↦ (gaussianScore α x y j) ^ 4 := by
      ext y; ring
    rw [hpow4, integral_gaussianScore_pow_four α (hx j)]
    simp only [↓reduceIte]
    ring
  · simp only [hjk, ↓reduceIte, add_zero]
    rw [gaussianCondMeasure_eq_pi]
    have hprod := integral_coord_mul_of_ne
      (μ := fun i : Fin K ↦ ProbabilityTheory.gaussianReal (α i) (gaussianVar x i))
      hjk (fun t : ℝ ↦ ((x j)⁻¹ ^ 2 * (t - α j)) ^ 2)
      (fun t : ℝ ↦ ((x k)⁻¹ ^ 2 * (t - α k)) ^ 2)
    change ∫ y : Fin K → ℝ, ((x j)⁻¹ ^ 2 * (y j - α j)) ^ 2 * ((x k)⁻¹ ^ 2 * (y k - α k)) ^ 2
      ∂(Measure.pi fun i : Fin K ↦ gaussianReal (α i) (gaussianVar x i)) =
        (x j)⁻¹ ^ 2 * (x k)⁻¹ ^ 2
    rw [hprod]
    have hj_eq : ∫ t : ℝ, ((x j)⁻¹ ^ 2 * (t - α j)) ^ 2
        ∂(ProbabilityTheory.gaussianReal (α j) (gaussianVar x j)) = (x j)⁻¹ ^ 2 := by
      have hmul : (fun t : ℝ ↦ ((x j)⁻¹ ^ 2 * (t - α j)) ^ 2) =
          fun t : ℝ ↦ ((x j)⁻¹ ^ 2) ^ 2 * (t - α j) ^ 2 := by
        ext t; ring
      rw [hmul, integral_const_mul, integral_sub_sq_gaussianReal, coe_gaussianVar]
      have hxj := hx j
      field_simp [hxj]
    have hk_eq : ∫ t : ℝ, ((x k)⁻¹ ^ 2 * (t - α k)) ^ 2
        ∂(ProbabilityTheory.gaussianReal (α k) (gaussianVar x k)) = (x k)⁻¹ ^ 2 := by
      have hmul : (fun t : ℝ ↦ ((x k)⁻¹ ^ 2 * (t - α k)) ^ 2) =
          fun t : ℝ ↦ ((x k)⁻¹ ^ 2) ^ 2 * (t - α k) ^ 2 := by
        ext t; ring
      rw [hmul, integral_const_mul, integral_sub_sq_gaussianReal, coe_gaussianVar]
      have hxk := hx k
      field_simp [hxk]
    rw [hj_eq, hk_eq]

/-- Exact fourth moment of the Euclidean norm of the score vector under `gaussianCondMeasure α x`:
when $[x]_k \ne 0$ for all $k$,
$$\mathbb{E}\Bigl[\Bigl(\sum_{k=1}^K s_k(Y)^2\Bigr)^2\Bigr] =
  \Bigl(\sum_{k=1}^K [x]_k^{-2}\Bigr)^2 + 2 \sum_{k=1}^K [x]_k^{-4}.$$ -/
theorem integral_sum_sq_gaussianScore_sq_eq {K : ℕ} (α : Fin K → ℝ)
    {x : Fin K → ℝ} (hx : ∀ k, x k ≠ 0) :
    ∫ y, (∑ k : Fin K, (gaussianScore α x y k) ^ 2) ^ 2 ∂(gaussianCondMeasure α x) =
      (∑ k : Fin K, (x k)⁻¹ ^ 2) ^ 2 + 2 * ∑ k : Fin K, ((x k)⁻¹ ^ 2) ^ 2 := by
  have hexpand : (fun y : Fin K → ℝ ↦ (∑ k : Fin K, (gaussianScore α x y k) ^ 2) ^ 2) =
      fun y : Fin K → ℝ ↦
        ∑ j : Fin K, ∑ k : Fin K, (gaussianScore α x y j) ^ 2 * (gaussianScore α x y k) ^ 2 := by
    ext y
    rw [sq, Finset.sum_mul_sum]
  rw [hexpand, integral_finsetSum]
  · have hinner : ∀ j : Fin K,
        ∫ y, (∑ k : Fin K, (gaussianScore α x y j) ^ 2 * (gaussianScore α x y k) ^ 2)
          ∂(gaussianCondMeasure α x) =
        (∑ k : Fin K, (x j)⁻¹ ^ 2 * (x k)⁻¹ ^ 2) + 2 * ((x j)⁻¹ ^ 2) ^ 2 := by
      intro j
      rw [integral_finsetSum]
      · simp_rw [integral_gaussianScore_sq_mul_sq α hx j]
        rw [Finset.sum_add_distrib]
        simp
      · intro k _
        exact integrable_gaussianScore_sq_mul_sq α x j k
    simp_rw [hinner]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul_sum, ← sq, ← Finset.mul_sum]
  · intro j _
    exact integrable_finsetSum _ fun k _ ↦ integrable_gaussianScore_sq_mul_sq α x j k

/-- If $c_1 > 0$ and $c_1^{-1/2} \le [x]_k$, then $[x]_k > 0$ and $[x]_k^{-2} \le c_1$. -/
theorem inv_sq_le_of_rpow_neg_half_le {c₁ t : ℝ} (hc₁ : 0 < c₁)
    (ht : c₁ ^ (-(1 / 2 : ℝ)) ≤ t) :
    0 < t ∧ t⁻¹ ^ 2 ≤ c₁ := by
  have hrpos : 0 < c₁ ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hc₁ _
  have htpos : 0 < t := hrpos.trans_le ht
  refine ⟨htpos, ?_⟩
  have hsq : (c₁ ^ (-(1 / 2 : ℝ))) ^ 2 ≤ t ^ 2 :=
    pow_le_pow_left₀ hrpos.le ht 2
  have hrpow_sq : (c₁ ^ (-(1 / 2 : ℝ))) ^ 2 = c₁⁻¹ := by
    rw [← Real.rpow_natCast (c₁ ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hc₁.le]
    have hexp : -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one]
  rw [hrpow_sq] at hsq
  have hinv := inv_anti₀ (inv_pos.mpr hc₁) hsq
  rwa [inv_inv, ← inv_pow] at hinv

/-- If $c_2 > 0$, $0 < [x]_k$, and $[x]_k \le c_2^{-1/2}$, then $c_2 \le [x]_k^{-2}$. -/
theorem le_inv_sq_of_le_rpow_neg_half {c₂ t : ℝ} (hc₂ : 0 < c₂) (ht₀ : 0 < t)
    (ht : t ≤ c₂ ^ (-(1 / 2 : ℝ))) :
    c₂ ≤ t⁻¹ ^ 2 := by
  have hsq : t ^ 2 ≤ (c₂ ^ (-(1 / 2 : ℝ))) ^ 2 :=
    pow_le_pow_left₀ ht₀.le ht 2
  have hrpow_sq : (c₂ ^ (-(1 / 2 : ℝ))) ^ 2 = c₂⁻¹ := by
    rw [← Real.rpow_natCast (c₂ ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hc₂.le]
    have hexp : -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one]
  rw [hrpow_sq] at hsq
  have hinv := inv_anti₀ (sq_pos_of_pos ht₀) hsq
  rwa [inv_inv, ← inv_pow] at hinv

/-- When $c_1 > 0$ and $c_1^{-1/2} \le [x]_k$ for all $k$, the Gaussian Fisher information matrix
$\mathrm{diag}(x)^{-2}$ is positive definite and satisfies the Loewner upper bound
$\mathrm{diag}(x)^{-2} \preceq c_1 I$. -/
theorem gaussianDiagInvSq_posDef_and_ub_of_rpow_le {K : ℕ} {x : Fin K → ℝ} {c₁ : ℝ}
    (hc₁ : 0 < c₁) (hx : ∀ k, c₁ ^ (-(1 / 2 : ℝ)) ≤ x k) :
    (gaussianDiagInvSq x).PosDef ∧
      (c₁ • (1 : Matrix (Fin K) (Fin K) ℝ) - gaussianDiagInvSq x).PosSemidef := by
  refine ⟨gaussianDiagInvSq_posDef fun k ↦ (inv_sq_le_of_rpow_neg_half_le hc₁ (hx k)).1.ne', ?_⟩
  have hdiag : c₁ • (1 : Matrix (Fin K) (Fin K) ℝ) - gaussianDiagInvSq x =
      Matrix.diagonal (fun k : Fin K ↦ c₁ - (x k)⁻¹ ^ 2) := by
    ext j k
    by_cases hjk : j = k
    · subst hjk; simp [gaussianDiagInvSq]
    · simp [gaussianDiagInvSq, hjk]
  rw [hdiag, Matrix.posSemidef_diagonal_iff]
  intro k
  linarith [(inv_sq_le_of_rpow_neg_half_le hc₁ (hx k)).2]

/-- When $0 < c_2$, $0 < c_1$, and $c_1^{-1/2} \le [x]_k \le c_2^{-1/2}$ for all $k$, the Gaussian
Fisher information matrix satisfies $c_2 I \preceq \mathrm{diag}(x)^{-2} \preceq c_1 I$. -/
theorem gaussianDiagInvSq_lb_and_ub_of_rpow_bounds {K : ℕ} {x : Fin K → ℝ} {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hx_lo : ∀ k, c₁ ^ (-(1 / 2 : ℝ)) ≤ x k)
    (hx_hi : ∀ k, x k ≤ c₂ ^ (-(1 / 2 : ℝ))) :
    (gaussianDiagInvSq x - c₂ • (1 : Matrix (Fin K) (Fin K) ℝ)).PosSemidef ∧
      (c₁ • (1 : Matrix (Fin K) (Fin K) ℝ) - gaussianDiagInvSq x).PosSemidef := by
  refine ⟨?_, (gaussianDiagInvSq_posDef_and_ub_of_rpow_le hc₁ hx_lo).2⟩
  have hdiag : gaussianDiagInvSq x - c₂ • (1 : Matrix (Fin K) (Fin K) ℝ) =
      Matrix.diagonal (fun k : Fin K ↦ (x k)⁻¹ ^ 2 - c₂) := by
    ext j k
    by_cases hjk : j = k
    · subst hjk; simp [gaussianDiagInvSq]
    · simp [gaussianDiagInvSq, hjk]
  rw [hdiag, Matrix.posSemidef_diagonal_iff]
  intro k
  have hpos := (inv_sq_le_of_rpow_neg_half_le hc₁ (hx_lo k)).1
  linarith [le_inv_sq_of_le_rpow_neg_half hc₂ hpos (hx_hi k)]

/-- Fourth score moment bound under `[x]_k⁻¹ ^ 2 ≤ c₁` with `[x]_k ≠ 0`:
$$\mathbb{E}\Bigl[\Bigl(\sum_{k=1}^K s_k(Y)^2\Bigr)^2\Bigr] \le (K^2 + 2K) c_1^2.$$ -/
theorem integral_sum_sq_gaussianScore_sq_le_of_inv_sq_le {K : ℕ} (α : Fin K → ℝ)
    {x : Fin K → ℝ} {c₁ : ℝ} (hx_ne : ∀ k, x k ≠ 0)
    (hx_ub : ∀ k, (x k)⁻¹ ^ 2 ≤ c₁) :
    ∫ y, (∑ k : Fin K, (gaussianScore α x y k) ^ 2) ^ 2 ∂(gaussianCondMeasure α x) ≤
      ((K : ℝ) ^ 2 + 2 * (K : ℝ)) * c₁ ^ 2 := by
  rw [integral_sum_sq_gaussianScore_sq_eq α hx_ne]
  have hsum1 : ∑ k : Fin K, (x k)⁻¹ ^ 2 ≤ (K : ℝ) * c₁ := by
    calc
      ∑ k : Fin K, (x k)⁻¹ ^ 2 ≤ ∑ _k : Fin K, c₁ :=
        Finset.sum_le_sum fun k _ ↦ hx_ub k
      _ = (K : ℝ) * c₁ := by simp
  have hsum1_nonneg : 0 ≤ ∑ k : Fin K, (x k)⁻¹ ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  have hsq1 : (∑ k : Fin K, (x k)⁻¹ ^ 2) ^ 2 ≤ ((K : ℝ) * c₁) ^ 2 :=
    pow_le_pow_left₀ hsum1_nonneg hsum1 2
  have hsum2 : ∑ k : Fin K, ((x k)⁻¹ ^ 2) ^ 2 ≤ (K : ℝ) * c₁ ^ 2 := by
    calc
      ∑ k : Fin K, ((x k)⁻¹ ^ 2) ^ 2 ≤ ∑ _k : Fin K, c₁ ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (sq_nonneg _) (hx_ub k) 2
      _ = (K : ℝ) * c₁ ^ 2 := by simp
  nlinarith

/-- Fourth score moment bound for the Gaussian example under the scale lower bound
$c_1^{-1/2} \le [x]_k$ with $c_1 > 0$:
$$\mathbb{E}\Bigl[\Bigl(\sum_{k=1}^K s_k(Y)^2\Bigr)^2\Bigr] \le (K^2 + 2K) c_1^2.$$ -/
theorem integral_sum_sq_gaussianScore_sq_le {K : ℕ} (α : Fin K → ℝ)
    {x : Fin K → ℝ} {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hx : ∀ k, c₁ ^ (-(1 / 2 : ℝ)) ≤ x k) :
    ∫ y, (∑ k : Fin K, (gaussianScore α x y k) ^ 2) ^ 2 ∂(gaussianCondMeasure α x) ≤
      ((K : ℝ) ^ 2 + 2 * (K : ℝ)) * c₁ ^ 2 :=
  integral_sum_sq_gaussianScore_sq_le_of_inv_sq_le α
    (fun k ↦ (inv_sq_le_of_rpow_neg_half_le hc₁ (hx k)).1.ne')
    (fun k ↦ (inv_sq_le_of_rpow_neg_half_le hc₁ (hx k)).2)

/-!
### Gaussian EER Coefficient: Harmonic Mean Formula, Specialization, and Counterexample
-/

private lemma inv_diagonal_of_ne_zero {K : ℕ} {d : Fin K → ℝ} (hd : ∀ k, d k ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun k ↦ (d k)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  have h1 : (fun k : Fin K ↦ d k * (d k)⁻¹) = fun _ ↦ 1 := by
    ext k
    exact mul_inv_cancel₀ (hd k)
  rw [h1, Matrix.diagonal_one]

private lemma average_gaussianDiagInvSq_eq_diagonal {K n : ℕ} (x : Fin n → Fin K → ℝ) :
    (n : ℝ)⁻¹ • ∑ i : Fin n, gaussianDiagInvSq (x i) =
      Matrix.diagonal (fun k : Fin K ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (x i k)⁻¹ ^ 2) := by
  ext j k
  by_cases hjk : j = k
  · subst hjk
    simp [gaussianDiagInvSq, Matrix.sum_apply]
  · simp [gaussianDiagInvSq, Matrix.sum_apply, hjk]

/-- **Exact harmonic-mean formula for the Gaussian EER coefficient**: for $n > 0$ demonstrations
with nonzero scale entries $[x_i]_k \ne 0$, the exponential-family EER coefficient is
$$r(x_{\mathrm{Q}}; x^n) =
  \frac{1}{2} \sum_{k=1}^K [x_{\mathrm{Q}}]_k^{-2}
    \Bigl(\frac{1}{n} \sum_{i=1}^n [x_i]_k^{-2}\Bigr)^{-1}.$$ -/
theorem expFamilyEERCoeff_gaussianDiagInvSq_eq {K n : ℕ} [NeZero n]
    (xQ : Fin K → ℝ) {x : Fin n → Fin K → ℝ} (hx : ∀ i k, x i k ≠ 0) :
    expFamilyEERCoeff (gaussianDiagInvSq xQ)
        ((n : ℝ)⁻¹ • ∑ i : Fin n, gaussianDiagInvSq (x i)) =
      (1 / 2 : ℝ) * ∑ k : Fin K,
        (xQ k)⁻¹ ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, (x i k)⁻¹ ^ 2)⁻¹ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (NeZero.pos n))
  have hd_pos : ∀ k : Fin K, 0 < (n : ℝ)⁻¹ * ∑ i : Fin n, (x i k)⁻¹ ^ 2 := by
    intro k
    refine mul_pos (inv_pos.mpr hn_pos) ?_
    exact Finset.sum_pos (fun i _ ↦ sq_pos_of_ne_zero (inv_ne_zero (hx i k))) hne
  rw [expFamilyEERCoeff_def, average_gaussianDiagInvSq_eq_diagonal,
    inv_diagonal_of_ne_zero fun k ↦ (hd_pos k).ne',
    gaussianDiagInvSq_def, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]

/-- **Equal-demonstration specialization of the Gaussian EER coefficient**: when all $n > 0$
demonstrations share a common scale vector ($x_i = x_0$ for all $i$) with $[x_0]_k \ne 0$, the
harmonic mean coincides with the arithmetic mean
$$r(x_{\mathrm{Q}}; x^n) =
  \frac{1}{2n} \sum_{k=1}^K \sum_{i=1}^n \frac{[x_i]_k^2}{[x_{\mathrm{Q}}]_k^2}.$$ -/
theorem expFamilyEERCoeff_gaussianDiagInvSq_of_const {K n : ℕ} [NeZero n]
    (xQ : Fin K → ℝ) {x : Fin n → Fin K → ℝ} {x₀ : Fin K → ℝ}
    (hconst : ∀ i, x i = x₀) (hx₀ : ∀ k, x₀ k ≠ 0) :
    expFamilyEERCoeff (gaussianDiagInvSq xQ)
        ((n : ℝ)⁻¹ • ∑ i : Fin n, gaussianDiagInvSq (x i)) =
      (1 / (2 * (n : ℝ))) * ∑ k : Fin K, ∑ i : Fin n, (x i k) ^ 2 / (xQ k) ^ 2 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hx : ∀ i k, x i k ≠ 0 := fun i k ↦ by rw [hconst i]; exact hx₀ k
  rw [expFamilyEERCoeff_gaussianDiagInvSq_eq xQ hx]
  simp_rw [hconst]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [inv_mul_cancel_left₀ hn_ne]
  simp only [inv_pow, inv_inv]
  field_simp [hn_ne]

/-- **Harmonic-Arithmetic Mean inequality for the Gaussian EER coefficient**: for $n > 0$
demonstrations with arbitrary nonzero scale vectors ($[x_i]_k \ne 0$), the true Gaussian EER
coefficient is bounded above by the arithmetic mean of variance ratios,
$$r(x_{\mathrm{Q}}; x^n) \le
  \frac{1}{2n} \sum_{k=1}^K \sum_{i=1}^n \frac{[x_i]_k^2}{[x_{\mathrm{Q}}]_k^2}.$$ -/
theorem expFamilyEERCoeff_gaussianDiagInvSq_le_arithMean {K n : ℕ} [NeZero n]
    (xQ : Fin K → ℝ) {x : Fin n → Fin K → ℝ} (hx : ∀ i k, x i k ≠ 0) :
    expFamilyEERCoeff (gaussianDiagInvSq xQ)
        ((n : ℝ)⁻¹ • ∑ i : Fin n, gaussianDiagInvSq (x i)) ≤
      (1 / (2 * (n : ℝ))) * ∑ k : Fin K, ∑ i : Fin n, (x i k) ^ 2 / (xQ k) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (NeZero.pos n))
  rw [expFamilyEERCoeff_gaussianDiagInvSq_eq xQ hx]
  have hrhs : (1 / (2 * (n : ℝ))) * ∑ k : Fin K, ∑ i : Fin n, (x i k) ^ 2 / (xQ k) ^ 2 =
      (1 / 2 : ℝ) * ∑ k : Fin K,
        (xQ k)⁻¹ ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, (x i k) ^ 2) := by
    simp_rw [← Finset.sum_div]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inv_pow]
    ring
  rw [hrhs]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by norm_num)
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hsum_inv_pos : 0 < ∑ i : Fin n, (x i k)⁻¹ ^ 2 :=
    Finset.sum_pos (fun i _ ↦ sq_pos_of_ne_zero (inv_ne_zero (hx i k))) hne
  have hd_pos : 0 < (n : ℝ)⁻¹ * ∑ i : Fin n, (x i k)⁻¹ ^ 2 :=
    mul_pos (inv_pos.mpr hn_pos) hsum_inv_pos
  rw [inv_le_iff_one_le_mul₀ hd_pos]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun i : Fin n ↦ (x i k)⁻¹) (fun i : Fin n ↦ x i k)
  have hcs_lhs : (∑ i : Fin n, (x i k)⁻¹ * x i k) ^ 2 = (n : ℝ) ^ 2 := by
    have h1 : ∀ i : Fin n, (x i k)⁻¹ * x i k = 1 :=
      fun i ↦ inv_mul_cancel₀ (hx i k)
    simp [h1]
  rw [hcs_lhs] at hcs
  have hdiv : 1 ≤ ((n : ℝ) ^ 2)⁻¹ *
      ((∑ i : Fin n, (x i k)⁻¹ ^ 2) * (∑ i : Fin n, (x i k) ^ 2)) := by
    rw [le_inv_mul_iff₀ (sq_pos_of_pos hn_pos), mul_one]
    exact hcs
  calc
    1 ≤ ((n : ℝ) ^ 2)⁻¹ *
        ((∑ i : Fin n, (x i k)⁻¹ ^ 2) * (∑ i : Fin n, (x i k) ^ 2)) := hdiv
    _ = ((n : ℝ)⁻¹ * ∑ i : Fin n, (x i k) ^ 2) *
        ((n : ℝ)⁻¹ * ∑ i : Fin n, (x i k)⁻¹ ^ 2) := by ring

/-- **Strict-inequality counterexample for heterogeneous demonstration scales**: for $K = 1$,
$n = 2$, query scale $x_{\mathrm{Q}} = (1)$, and demonstration scales $x_1 = (1)$, $x_2 = (2)$
(which satisfy $c_1^{-1/2} \le [x]_1 \le c_2^{-1/2}$ with $c_1 = 1 > c_2 = 1/4 > 0$), the exact
Gaussian EER coefficient is $4 / 5$, whereas the arithmetic-mean formula
$\frac{1}{2n} \sum_{k=1}^K \sum_{i=1}^n ([x_i]_k^2 / [x_{\mathrm{Q}}]_k^2)$ evaluates to
$5 / 4 \ne 4 / 5$. -/
theorem gaussian_expFamilyEERCoeff_ne_arithMean_counterexample :
    let xQ : Fin 1 → ℝ := fun _ ↦ 1
    let x : Fin 2 → Fin 1 → ℝ := ![fun _ ↦ 1, fun _ ↦ 2]
    (∀ k : Fin 1, (1 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ xQ k ∧ xQ k ≤ (1 / 4 : ℝ) ^ (-(1 / 2 : ℝ))) ∧
    (∀ i : Fin 2, ∀ k : Fin 1,
      (1 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ x i k ∧ x i k ≤ (1 / 4 : ℝ) ^ (-(1 / 2 : ℝ))) ∧
    expFamilyEERCoeff (gaussianDiagInvSq xQ)
      ((2 : ℝ)⁻¹ • ∑ i : Fin 2, gaussianDiagInvSq (x i)) = 4 / 5 ∧
    (1 / (2 * (2 : ℝ))) * ∑ k : Fin 1, ∑ i : Fin 2, (x i k) ^ 2 / (xQ k) ^ 2 = 5 / 4 ∧
    expFamilyEERCoeff (gaussianDiagInvSq xQ)
      ((2 : ℝ)⁻¹ • ∑ i : Fin 2, gaussianDiagInvSq (x i)) ≠
        (1 / (2 * (2 : ℝ))) * ∑ k : Fin 1, ∑ i : Fin 2, (x i k) ^ 2 / (xQ k) ^ 2 := by
  dsimp only
  have hrpow1 : (1 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := Real.one_rpow _
  have hrpow4 : (1 / 4 : ℝ) ^ (-(1 / 2 : ℝ)) = 2 := by
    have h4 : (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) := by norm_num
    rw [h4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hx_ne : ∀ i : Fin 2, ∀ k : Fin 1, (![fun _ : Fin 1 ↦ (1 : ℝ), fun _ ↦ 2] i k) ≠ 0 := by
    intro i _
    fin_cases i <;> norm_num
  have heer : expFamilyEERCoeff (gaussianDiagInvSq (fun _ : Fin 1 ↦ (1 : ℝ)))
      ((2 : ℝ)⁻¹ • ∑ i : Fin 2,
        gaussianDiagInvSq (![fun _ : Fin 1 ↦ (1 : ℝ), fun _ ↦ 2] i)) = 4 / 5 :=
    (expFamilyEERCoeff_gaussianDiagInvSq_eq (n := 2) (fun _ : Fin 1 ↦ (1 : ℝ)) hx_ne).trans
      (by norm_num [Fin.sum_univ_one, Fin.sum_univ_two])
  have harith : (1 / (2 * (2 : ℝ))) * ∑ k : Fin 1, ∑ i : Fin 2,
      (![fun _ : Fin 1 ↦ (1 : ℝ), fun _ ↦ 2] i k) ^ 2 / (1 : ℝ) ^ 2 = 5 / 4 := by
    simp [Fin.sum_univ_two]
    norm_num
  refine ⟨?_, ?_, heer, harith, ?_⟩
  · intro _
    rw [hrpow1, hrpow4]
    norm_num
  · intro i _
    rw [hrpow1, hrpow4]
    fin_cases i <;> norm_num
  · rw [heer, harith]
    norm_num

end Papers.arxiv_2606_28926
