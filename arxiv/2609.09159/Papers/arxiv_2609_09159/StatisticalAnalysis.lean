module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Loftus, "Spectral origin of the
   topological gap exponent d + η: mechanism, kernel, decomposition, and scope",
   arXiv:2609.09159 (v1), https://arxiv.org/abs/2609.09159. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Topology.Defs.Filter

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Ring.Basic

/-!
# Statistical Regression, Partial Variance Explained, and Critical Exponents

This module formalizes the finite-sample ordinary least squares (OLS) log-log regression and
ratio-slope identities, through-origin model $R^2$ and orthogonal-projection partial $R^2$,
probability-space covariance decomposition and affine negative correlation, exact two-dimensional
critical temperatures, and universality-class critical exponent relations.

## Main declarations

* `sampleMean`, `sampleCenteredSqSum`, `sampleCenteredCrossSum`, `olsSlope`: finite-sample mean,
  centered sum of squares, centered cross-sum, and simple OLS slope on `Fin n → ℝ`, with
  exact linear recovery (`olsSlope_linear`), power-law log-log slope recovery
  (`olsSlope_log_powerLaw`), response-difference linearity (`olsSlope_sub`), and log-ratio slope
  vanishing (`olsSlope_log_div`, `olsSlope_log_div_eq_zero_iff`).
* `originFitSlope`, `originFitRSquared`: one-parameter through-origin regression slope and
  coefficient of determination, with normal-equation orthogonality
  (`sum_mul_sub_originFitSlope_eq_zero`), global least-squares optimality
  (`sum_sq_sub_originFitSlope_le`), upper bound (`originFitRSquared_le_one`), and nonzero predictor
  and response scale invariance (`originFitRSquared_const_mul`, `originFitRSquared_const_mul_left`).
* `olsResidual`, `partialRSquared`: orthogonal-projection residual and partial $R^2$ relative to a
  control subspace `W : Submodule ℝ (EuclideanSpace ℝ (Fin n))`, with unit-interval bounds
  (`partialRSquared_nonneg`, `partialRSquared_le_one`), subspace vanishing
  (`partialRSquared_eq_zero_of_mem_left`, `partialRSquared_eq_zero_of_mem_right`), vanishing of
  the Ising Parseval amplitude $I_0 = \frac{N}{4}(1 - m^2)$ after partialing out the quadratic
  magnetization span $\{1, |M|, M^2\}$ (`parseval_ising_amplitude`,
  `partialRSquared_quad_magnetization_eq_zero`), and nonzero curvature residual under linear
  $|M|$-control (`olsResidual_linear_magnetization_ne_zero`).
* `expect_mul_eq_mul_add_cov`, `cov_sub_const_mul_sq_eq_neg_var`,
  `variance_const_mul_one_sub`, `pearsonCorr`, `abs_pearsonCorr_le_one`,
  `pearsonCorr_sub_const_mul_sq_eq_neg_one`, `tendsto_factorized_product_scaling`,
  `tendsto_gap_div_shuffled_scaling`: expectation product-covariance decomposition, exact negative
  covariance and Pearson correlation $r = -1$ for affine complements $c(1 - Z)$, asymptotic
  scaling of factorized products, and topological $\eta$-ratio scaling.
* `pottsCritTemp2D`, `isingCritTemp2D`: exact two-dimensional $q$-state Potts and Ising critical
  temperatures, with `isingCritTemp2D_eq_two_mul_pottsCritTemp2D_two`, `isingCritTemp2D_pos`,
  `sinh_two_div_isingCritTemp2D`, `pottsCritTemp2D_three_eq`, `pottsCritTemp2D_four_eq`, and
  `exp_inv_pottsCritTemp2D_sub_one`.
* `rushbrooke_check`, `fisher_check`, `josephson_check`, `hyperscaling_check`,
  `factorized_exponent_eq_two_of_hyperscaling`, `ising_2d_exponents`, `potts_q3_2d_exponents`,
  `potts_q4_2d_exact_exponents`, `potts_q4_2d_table_exponents`, `percolation_2d_exponents`,
  `three_dim_uv_regime`, `ising_3d_exponents`: exact scaling relations and critical-exponent
  verifications across 2D Ising, 2D Potts ($q = 3, 4$), 2D percolation, and 3D Ising universality
  classes.

## Source correspondence

Formalizes the statistical, thermodynamic, and scaling-exponent results in Sections 2, 4.1–4.3,
5, and 7.1–7.3 of Matthew Loftus, "Spectral origin of the topological gap exponent $d + \eta$:
mechanism, kernel, decomposition, and scope", `arXiv:2609.09159v1`
(`spectral_integral_mechanism.tex`):

* Section 2 (Setup): `pottsCritTemp2D`, `isingCritTemp2D`, and their exact identities
  (`isingCritTemp2D_eq_two_mul_pottsCritTemp2D_two`, `sinh_two_div_isingCritTemp2D`,
  `pottsCritTemp2D_three_eq`, `pottsCritTemp2D_four_eq`, `exp_inv_pottsCritTemp2D_sub_one`).
* Sections 4.1–4.3 and 7.2 (Tables I, II, IV): `sampleMean`, `sampleCenteredSqSum`,
  `sampleCenteredCrossSum`, `olsSlope`, `olsSlope_linear`, `olsSlope_log_powerLaw`, `olsSlope_sub`,
  `olsSlope_log_div`, `olsSlope_log_div_eq_zero_iff`, and `tendsto_gap_div_shuffled_scaling`.
* Section 5 and Section 7.2 (Table III, Footnote 1, quadratic $|M|$ partial regression, and VR
  filtration robustness): `originFitSlope`, `originFitRSquared`,
  `sum_mul_sub_originFitSlope_eq_zero`, `sum_sq_sub_originFitSlope_le`,
  `originFitRSquared_const_mul`, `originFitRSquared_const_mul_left`, `olsResidual`,
  `partialRSquared`, `partialRSquared_nonneg`, `partialRSquared_le_one`,
  `partialRSquared_eq_zero_of_mem_left`, `parseval_ising_amplitude`,
  `partialRSquared_quad_magnetization_eq_zero`, and `olsResidual_linear_magnetization_ne_zero`.
* Section 7.3 (Eq. (10) and Table V): `expect_mul_eq_mul_add_cov`,
  `cov_sub_const_mul_sq_eq_neg_var`, `variance_const_mul_one_sub`, `pearsonCorr`,
  `pearsonCorr_sub_const_mul_sq_eq_neg_one`, and `tendsto_factorized_product_scaling`.
* Sections 2 and 7.1–7.3 (Tables II and V): `rushbrooke_check`, `fisher_check`,
  `josephson_check`, `hyperscaling_check`, `factorized_exponent_eq_two_of_hyperscaling`, and the
  universality-class exponent verifications (`ising_2d_exponents`, `potts_q3_2d_exponents`,
  `potts_q4_2d_exact_exponents`, `potts_q4_2d_table_exponents`, `percolation_2d_exponents`,
  `three_dim_uv_regime`, `ising_3d_exponents`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_09159

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. OLS Log-Log Regression and Ratio Slope -/

section OLSRegression

/-- Arithmetic sample mean $\bar{x} = \frac{1}{n} \sum_{i=1}^n x_i$ of a finite real sample. -/
noncomputable def sampleMean {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, x i) / (n : ℝ)

/-- Definitional unfolding of `sampleMean`. -/
theorem sampleMean_def {n : ℕ} (x : Fin n → ℝ) :
    sampleMean x = (∑ i : Fin n, x i) / (n : ℝ) :=
  rfl

/-- Centered sum of squares $\sum_{i=1}^n (x_i - \bar{x})^2$ of a finite real sample. -/
noncomputable def sampleCenteredSqSum {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (x i - sampleMean x) ^ 2

/-- Definitional unfolding of `sampleCenteredSqSum`. -/
theorem sampleCenteredSqSum_def {n : ℕ} (x : Fin n → ℝ) :
    sampleCenteredSqSum x = ∑ i : Fin n, (x i - sampleMean x) ^ 2 :=
  rfl

/-- Centered cross-product sum $\sum_{i=1}^n (x_i - \bar{x})(y_i - \bar{y})$ of two finite
real samples. -/
noncomputable def sampleCenteredCrossSum {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (x i - sampleMean x) * (y i - sampleMean y)

/-- Definitional unfolding of `sampleCenteredCrossSum`. -/
theorem sampleCenteredCrossSum_def {n : ℕ} (x y : Fin n → ℝ) :
    sampleCenteredCrossSum x y = ∑ i : Fin n, (x i - sampleMean x) * (y i - sampleMean y) :=
  rfl

/-- Ordinary least squares slope $\hat{e} = \frac{\sum_i (x_i - \bar{x})(y_i - \bar{y})}
{\sum_i (x_i - \bar{x})^2}$. -/
noncomputable def olsSlope {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  sampleCenteredCrossSum x y / sampleCenteredSqSum x

/-- Definitional unfolding of `olsSlope`. -/
theorem olsSlope_def {n : ℕ} (x y : Fin n → ℝ) :
    olsSlope x y = sampleCenteredCrossSum x y / sampleCenteredSqSum x :=
  rfl

/-- Nonnegativity of `sampleCenteredSqSum`. -/
theorem sampleCenteredSqSum_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ sampleCenteredSqSum x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Self cross-sum equals the centered sum of squares. -/
@[simp, grind =]
theorem sampleCenteredCrossSum_self {n : ℕ} (x : Fin n → ℝ) :
    sampleCenteredCrossSum x x = sampleCenteredSqSum x := by
  simp only [sampleCenteredCrossSum_def, sampleCenteredSqSum_def, sq]

/-- Symmetry of `sampleCenteredCrossSum` in its two vector arguments. -/
theorem sampleCenteredCrossSum_comm {n : ℕ} (x y : Fin n → ℝ) :
    sampleCenteredCrossSum x y = sampleCenteredCrossSum y x := by
  simp only [sampleCenteredCrossSum_def]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Linearity of `sampleMean` under pointwise subtraction. -/
theorem sampleMean_sub {n : ℕ} (y z : Fin n → ℝ) :
    sampleMean (fun i ↦ y i - z i) = sampleMean y - sampleMean z := by
  simp only [sampleMean_def, Finset.sum_sub_distrib, sub_div]

private lemma sampleMean_const_add_mul {n : ℕ} (hn : n ≠ 0) (c e : ℝ) (x : Fin n → ℝ) :
    sampleMean (fun i ↦ c + e * x i) = c + e * sampleMean x := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp only [sampleMean_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  field_simp [hn_ne]

/-- Exact slope recovery for simple OLS on an exact affine relationship $y_i = c + e x_i$
whenever the predictor has positive centered variance. -/
theorem olsSlope_linear {n : ℕ} {x y : Fin n → ℝ} {c e : ℝ}
    (hx : 0 < sampleCenteredSqSum x) (hy : ∀ i, y i = c + e * x i) :
    olsSlope x y = e := by
  have hn : n ≠ 0 := by
    rintro rfl
    simp [sampleCenteredSqSum_def] at hx
  have hy_fun : y = fun i ↦ c + e * x i := funext hy
  have hmean : sampleMean y = c + e * sampleMean x := by
    rw [hy_fun]
    exact sampleMean_const_add_mul hn c e x
  have hcross : sampleCenteredCrossSum x y = e * sampleCenteredSqSum x := by
    rw [sampleCenteredCrossSum_def, sampleCenteredSqSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hy i, hmean]
    ring
  rw [olsSlope_def, hcross, mul_div_cancel_right₀ e hx.ne']

/-- Exact log-log OLS exponent recovery for a pure power law $Y_i = A L_i^e$ with $A > 0$
and $L_i > 0$. -/
theorem olsSlope_log_powerLaw {n : ℕ} {L Y : Fin n → ℝ} {A e : ℝ}
    (hL_var : 0 < sampleCenteredSqSum (fun i ↦ Real.log (L i)))
    (hA : 0 < A) (hL : ∀ i, 0 < L i) (hY : ∀ i, Y i = A * (L i) ^ e) :
    olsSlope (fun i ↦ Real.log (L i)) (fun i ↦ Real.log (Y i)) = e := by
  refine olsSlope_linear (c := Real.log A) hL_var fun i ↦ ?_
  have hpow_pos : 0 < (L i) ^ e := Real.rpow_pos_of_pos (hL i) e
  rw [hY i, Real.log_mul hA.ne' hpow_pos.ne', Real.log_rpow (hL i) e]

/-- Additivity of `olsSlope` under pointwise subtraction of response vectors. -/
theorem olsSlope_sub {n : ℕ} (x y z : Fin n → ℝ) :
    olsSlope x (fun i ↦ y i - z i) = olsSlope x y - olsSlope x z := by
  have hcross : sampleCenteredCrossSum x (fun i ↦ y i - z i) =
      sampleCenteredCrossSum x y - sampleCenteredCrossSum x z := by
    simp only [sampleCenteredCrossSum_def, sampleMean_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [olsSlope_def, olsSlope_def, olsSlope_def, hcross, sub_div]

/-- Log-ratio OLS slope decomposition $\mathrm{slope}(x, \log(\Delta / I)) =
\mathrm{slope}(x, \log \Delta) - \mathrm{slope}(x, \log I)$ for positive observables. -/
theorem olsSlope_log_div {n : ℕ} (x : Fin n → ℝ) {Δ I : Fin n → ℝ}
    (hΔ : ∀ i, 0 < Δ i) (hI : ∀ i, 0 < I i) :
    olsSlope x (fun i ↦ Real.log (Δ i / I i)) =
      olsSlope x (fun i ↦ Real.log (Δ i)) - olsSlope x (fun i ↦ Real.log (I i)) := by
  have hfun : (fun i ↦ Real.log (Δ i / I i)) = fun i ↦ Real.log (Δ i) - Real.log (I i) := by
    ext i
    exact Real.log_div (hΔ i).ne' (hI i).ne'
  rw [hfun]
  exact olsSlope_sub x (fun i ↦ Real.log (Δ i)) (fun i ↦ Real.log (I i))

/-- Vanishing of the log-ratio OLS slope characterizes equality of the log-log scaling exponents
of $\Delta$ and $I$. -/
theorem olsSlope_log_div_eq_zero_iff {n : ℕ} (x : Fin n → ℝ) {Δ I : Fin n → ℝ}
    (hΔ : ∀ i, 0 < Δ i) (hI : ∀ i, 0 < I i) :
    olsSlope x (fun i ↦ Real.log (Δ i / I i)) = 0 ↔
      olsSlope x (fun i ↦ Real.log (Δ i)) = olsSlope x (fun i ↦ Real.log (I i)) := by
  rw [olsSlope_log_div x hΔ hI, sub_eq_zero]

end OLSRegression

/-! ### 2. Through-Origin Model $R^2$ and Subspace Partial $R^2$ -/

section OriginAndPartialRSquared

/-- One-parameter through-origin least-squares slope $\hat{C} = \frac{\sum_i I_i \Delta_i}
{\sum_i I_i^2}$ for the model $\Delta_i = C \cdot I_i$. -/
noncomputable def originFitSlope {n : ℕ} (I Δ : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, I i * Δ i) / (∑ i : Fin n, I i ^ 2)

/-- Definitional unfolding of `originFitSlope`. -/
theorem originFitSlope_def {n : ℕ} (I Δ : Fin n → ℝ) :
    originFitSlope I Δ = (∑ i : Fin n, I i * Δ i) / (∑ i : Fin n, I i ^ 2) :=
  rfl

/-- Through-origin coefficient of determination
$R^2 = 1 - \frac{\sum_i (\Delta_i - \hat{C} I_i)^2}{\sum_i (\Delta_i - \bar{\Delta})^2}$. -/
noncomputable def originFitRSquared {n : ℕ} (I Δ : Fin n → ℝ) : ℝ :=
  1 - (∑ i : Fin n, (Δ i - originFitSlope I Δ * I i) ^ 2) / sampleCenteredSqSum Δ

/-- Definitional unfolding of `originFitRSquared`. -/
theorem originFitRSquared_def {n : ℕ} (I Δ : Fin n → ℝ) :
    originFitRSquared I Δ =
      1 - (∑ i : Fin n, (Δ i - originFitSlope I Δ * I i) ^ 2) / sampleCenteredSqSum Δ :=
  rfl

/-- Normal-equation orthogonality of the predictor $I$ and the through-origin residual
$\Delta - \hat{C} I$ when $\sum_i I_i^2 > 0$. -/
theorem sum_mul_sub_originFitSlope_eq_zero {n : ℕ} {I : Fin n → ℝ}
    (hI : 0 < ∑ i : Fin n, I i ^ 2) (Δ : Fin n → ℝ) :
    ∑ i : Fin n, I i * (Δ i - originFitSlope I Δ * I i) = 0 := by
  have hsum :
      ∑ i : Fin n, I i * (Δ i - originFitSlope I Δ * I i) =
        (∑ i : Fin n, I i * Δ i) - originFitSlope I Δ * (∑ i : Fin n, I i ^ 2) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    refine congrArg (fun s ↦ (∑ i : Fin n, I i * Δ i) - s) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum, originFitSlope_def, div_mul_cancel₀ _ hI.ne', sub_self]

/-- Global least-squares optimality of `originFitSlope` among all one-parameter through-origin
models $\Delta_i \approx C \cdot I_i$. -/
theorem sum_sq_sub_originFitSlope_le {n : ℕ} {I Δ : Fin n → ℝ}
    (hI : 0 < ∑ i : Fin n, I i ^ 2) (C : ℝ) :
    ∑ i : Fin n, (Δ i - originFitSlope I Δ * I i) ^ 2 ≤ ∑ i : Fin n, (Δ i - C * I i) ^ 2 := by
  have horth := sum_mul_sub_originFitSlope_eq_zero hI Δ
  have hdecomp :
      ∑ i : Fin n, (Δ i - C * I i) ^ 2 =
        (∑ i : Fin n, (Δ i - originFitSlope I Δ * I i) ^ 2) +
          2 * (originFitSlope I Δ - C) *
            (∑ i : Fin n, I i * (Δ i - originFitSlope I Δ * I i)) +
          (originFitSlope I Δ - C) ^ 2 * (∑ i : Fin n, I i ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hdecomp, horth]
  have hnonneg : 0 ≤ (originFitSlope I Δ - C) ^ 2 * (∑ i : Fin n, I i ^ 2) :=
    mul_nonneg (sq_nonneg _) hI.le
  linarith

/-- Upper bound $R^2 \le 1$ for through-origin regression. -/
theorem originFitRSquared_le_one {n : ℕ} (I Δ : Fin n → ℝ) :
    originFitRSquared I Δ ≤ 1 := by
  rw [originFitRSquared_def]
  have hnum : 0 ≤ ∑ i : Fin n, (Δ i - originFitSlope I Δ * I i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hden : 0 ≤ sampleCenteredSqSum Δ := sampleCenteredSqSum_nonneg Δ
  linarith [div_nonneg hnum hden]

/-- Invariance of `originFitRSquared` under any nonzero rescaling $I \mapsto c I$ ($c \neq 0$)
of the predictor vector. -/
theorem originFitRSquared_const_mul {n : ℕ} (I Δ : Fin n → ℝ) {c : ℝ} (hc : c ≠ 0) :
    originFitRSquared (fun i ↦ c * I i) Δ = originFitRSquared I Δ := by
  have hfit :
      ∀ i : Fin n,
        originFitSlope (fun j ↦ c * I j) Δ * (c * I i) = originFitSlope I Δ * I i := by
    intro i
    rcases eq_or_lt_of_le (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg (I j)) with
      hzero | hpos
    · have hI0 : ∀ j : Fin n, I j = 0 := by
        intro j
        have hj := Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg (I k)) |>.mp hzero.symm
          j (Finset.mem_univ j)
        exact sq_eq_zero_iff.mp hj
      simp [originFitSlope_def, hI0]
    · have hnum : ∑ j : Fin n, c * I j * Δ j = c * ∑ j : Fin n, I j * Δ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      have hden : ∑ j : Fin n, (c * I j) ^ 2 = c ^ 2 * ∑ j : Fin n, I j ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [originFitSlope_def, originFitSlope_def, hnum, hden]
      have hpos_ne : ∑ j : Fin n, I j ^ 2 ≠ 0 := hpos.ne'
      field_simp [hc, hpos_ne]
  simp only [originFitRSquared_def, hfit]

/-- Invariance of `originFitRSquared` under any nonzero rescaling $\Delta \mapsto c \Delta$
($c \neq 0$) of the response vector (Section 7.2 filtration robustness). -/
theorem originFitRSquared_const_mul_left {n : ℕ} (I Δ : Fin n → ℝ) {c : ℝ} (hc : c ≠ 0) :
    originFitRSquared I (fun i ↦ c * Δ i) = originFitRSquared I Δ := by
  have hslope : originFitSlope I (fun j ↦ c * Δ j) = c * originFitSlope I Δ := by
    rw [originFitSlope_def, originFitSlope_def, mul_div_assoc', Finset.mul_sum]
    refine congrArg (· / ∑ j : Fin n, I j ^ 2) (Finset.sum_congr rfl fun j _ ↦ ?_)
    ring
  have hnum :
      (∑ i : Fin n, (c * Δ i - originFitSlope I (fun j ↦ c * Δ j) * I i) ^ 2) =
        c ^ 2 * ∑ i : Fin n, (Δ i - originFitSlope I Δ * I i) ^ 2 := by
    rw [hslope, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hmean : sampleMean (fun j ↦ c * Δ j) = c * sampleMean Δ := by
    rw [sampleMean_def, sampleMean_def, mul_div_assoc', Finset.mul_sum]
  have hden : sampleCenteredSqSum (fun j ↦ c * Δ j) = c ^ 2 * sampleCenteredSqSum Δ := by
    rw [sampleCenteredSqSum_def, sampleCenteredSqSum_def, hmean, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [originFitRSquared_def, originFitRSquared_def, hnum, hden]
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  rcases eq_or_lt_of_le (sampleCenteredSqSum_nonneg Δ) with h0 | hpos
  · simp [← h0]
  · have hpos_ne : sampleCenteredSqSum Δ ≠ 0 := hpos.ne'
    field_simp [hc2, hpos_ne]

/-- Orthogonal-projection residual $v - P_W v$ of a vector $v \in \mathbb{R}^n$ after projecting
out a control subspace $W \subseteq \mathbb{R}^n$. -/
noncomputable def olsResidual {n : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  v - W.starProjection v

/-- Definitional unfolding of `olsResidual`. -/
theorem olsResidual_def {n : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) :
    olsResidual W v = v - W.starProjection v :=
  rfl

/-- Orthogonality of `olsResidual W v` to the control subspace `W`. -/
theorem olsResidual_mem_orthogonal {n : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) :
    olsResidual W v ∈ Wᗮ :=
  W.sub_starProjection_mem_orthogonal v

/-- A vector has zero residual after projecting onto `W` if and only if it lies in `W`. -/
@[simp, grind =]
theorem olsResidual_eq_zero_iff {n : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) :
    olsResidual W v = 0 ↔ v ∈ W := by
  rw [olsResidual_def, sub_eq_zero, eq_comm, Submodule.starProjection_eq_self_iff]

/-- Partial coefficient of determination
$R^2_{\mathrm{partial}}(X, Y \mid W) =
\frac{\langle r_W(X), r_W(Y)\rangle^2}{\|r_W(X)\|^2 \|r_W(Y)\|^2}$
between residualized vectors $r_W(X)$ and $r_W(Y)$ after controlling for $W$. -/
noncomputable def partialRSquared {n : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (X Y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (inner ℝ (olsResidual W X) (olsResidual W Y)) ^ 2 /
    (‖olsResidual W X‖ ^ 2 * ‖olsResidual W Y‖ ^ 2)

/-- Definitional unfolding of `partialRSquared`. -/
theorem partialRSquared_def {n : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (X Y : EuclideanSpace ℝ (Fin n)) :
    partialRSquared W X Y =
      (inner ℝ (olsResidual W X) (olsResidual W Y)) ^ 2 /
        (‖olsResidual W X‖ ^ 2 * ‖olsResidual W Y‖ ^ 2) :=
  rfl

/-- Nonnegativity of `partialRSquared`. -/
theorem partialRSquared_nonneg {n : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (X Y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ partialRSquared W X Y := by
  rw [partialRSquared_def]
  positivity

/-- Cauchy–Schwarz upper bound $R^2_{\mathrm{partial}}(X, Y \mid W) \le 1$. -/
theorem partialRSquared_le_one {n : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (X Y : EuclideanSpace ℝ (Fin n)) :
    partialRSquared W X Y ≤ 1 := by
  rw [partialRSquared_def]
  set u := olsResidual W X
  set v := olsResidual W Y
  have hcs : inner ℝ u v ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [pow_two, ← real_inner_self_eq_norm_sq u, ← real_inner_self_eq_norm_sq v]
    exact real_inner_mul_inner_self_le u v
  rcases eq_or_lt_of_le (by positivity : 0 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2) with hzero | hpos
  · rw [← hzero, div_zero]
    exact zero_le_one
  · exact (div_le_one hpos).mpr hcs

/-- Symmetry of `partialRSquared` in its two residualized vectors. -/
theorem partialRSquared_comm {n : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (X Y : EuclideanSpace ℝ (Fin n)) :
    partialRSquared W X Y = partialRSquared W Y X := by
  simp only [partialRSquared_def, real_inner_comm, mul_comm]

/-- Vanishing of `partialRSquared W X Y` whenever `X` lies in the control subspace `W`. -/
theorem partialRSquared_eq_zero_of_mem_left {n : ℕ}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {X : EuclideanSpace ℝ (Fin n)}
    (hX : X ∈ W) (Y : EuclideanSpace ℝ (Fin n)) :
    partialRSquared W X Y = 0 := by
  have hres : olsResidual W X = 0 := (olsResidual_eq_zero_iff W X).mpr hX
  simp [partialRSquared_def, hres]

/-- Vanishing of `partialRSquared W X Y` whenever `Y` lies in the control subspace `W`. -/
theorem partialRSquared_eq_zero_of_mem_right {n : ℕ} (X : EuclideanSpace ℝ (Fin n))
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {Y : EuclideanSpace ℝ (Fin n)}
    (hY : Y ∈ W) :
    partialRSquared W X Y = 0 := by
  rw [partialRSquared_comm]
  exact partialRSquared_eq_zero_of_mem_left hY X

/-- Parseval total-weight identity $N \bar{\rho}(1 - \bar{\rho}) = \frac{N}{4}(1 - m^2)$ for the
majority-spin density $\bar{\rho} = \frac{1 + |m|}{2}$ in the Ising model. -/
theorem parseval_ising_amplitude (N m : ℝ) :
    N * ((1 + |m|) / 2) * (1 - (1 + |m|) / 2) = N * (1 - m ^ 2) / 4 := by
  have habs : |m| ^ 2 = m ^ 2 := sq_abs m
  calc
    N * ((1 + |m|) / 2) * (1 - (1 + |m|) / 2)
      = N * (1 - |m| ^ 2) / 4 := by ring
    _ = N * (1 - m ^ 2) / 4 := by rw [habs]

/-- Exact vanishing of the quadratic-magnetization partial $R^2$ for the Ising Parseval amplitude
$I_0(i) = \frac{N}{4}\bigl(1 - (M_i / N)^2\bigr)$ after controlling for
$W = \mathrm{span}\{1, |M|, M^2\}$. -/
theorem partialRSquared_quad_magnetization_eq_zero {n : ℕ} (M : Fin n → ℝ)
    {N : ℝ} (hN : N ≠ 0) (Y : EuclideanSpace ℝ (Fin n)) :
    let u₁ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let uAbs : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ |M i|)
    let uSq : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ M i ^ 2)
    let I₀ : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 (fun i ↦ N / 4 * (1 - (M i / N) ^ 2))
    partialRSquared (Submodule.span ℝ ({u₁, uAbs, uSq} : Set (EuclideanSpace ℝ (Fin n))))
      I₀ Y = 0 := by
  intro u₁ uAbs uSq I₀
  have hI₀_eq : I₀ = (N / 4) • u₁ - (1 / (4 * N)) • uSq := by
    ext i
    change N / 4 * (1 - (M i / N) ^ 2) = N / 4 * 1 - 1 / (4 * N) * M i ^ 2
    field_simp [hN]
  have hu₁ : u₁ ∈ Submodule.span ℝ ({u₁, uAbs, uSq} : Set (EuclideanSpace ℝ (Fin n))) :=
    Submodule.subset_span (by simp)
  have huSq : uSq ∈ Submodule.span ℝ ({u₁, uAbs, uSq} : Set (EuclideanSpace ℝ (Fin n))) :=
    Submodule.subset_span (by simp)
  have hmem : I₀ ∈ Submodule.span ℝ ({u₁, uAbs, uSq} : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [hI₀_eq]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hu₁) (Submodule.smul_mem _ _ huSq)
  exact partialRSquared_eq_zero_of_mem_left hmem Y

/-- Nonzero curvature residual under linear $|M|$-control (Section 5, Footnote 1): whenever
$|M|$ attains three strictly ordered values $|M_{i_1}| < |M_{i_2}| < |M_{i_3}|$ ($N \neq 0$),
the Ising Parseval amplitude $I_0(i) = \frac{N}{4}\bigl(1 - (M_i / N)^2\bigr)$ has strictly
nonzero residual after projecting out the linear span $\mathrm{span}\{1, |M|\}$. -/
theorem olsResidual_linear_magnetization_ne_zero {n : ℕ} (M : Fin n → ℝ)
    {N : ℝ} (hN : N ≠ 0) {i₁ i₂ i₃ : Fin n}
    (h12 : |M i₁| < |M i₂|) (h23 : |M i₂| < |M i₃|) :
    let u₁ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let uAbs : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ |M i|)
    let I₀ : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 (fun i ↦ N / 4 * (1 - (M i / N) ^ 2))
    olsResidual (Submodule.span ℝ ({u₁, uAbs} : Set (EuclideanSpace ℝ (Fin n)))) I₀ ≠ 0 := by
  intro u₁ uAbs I₀ hres
  have hmem := (olsResidual_eq_zero_iff _ _).mp hres
  rw [Submodule.mem_span_pair] at hmem
  obtain ⟨a, b, hab⟩ := hmem
  have heval : ∀ i : Fin n, a + b * |M i| = N / 4 * (1 - |M i| ^ 2 / N ^ 2) := by
    intro i
    have hi := congrFun (congrArg WithLp.ofLp hab) i
    change a * 1 + b * |M i| = N / 4 * (1 - (M i / N) ^ 2) at hi
    rw [mul_one, div_pow, ← sq_abs] at hi
    exact hi
  have h1 := heval i₁
  have h2 := heval i₂
  have h3 := heval i₃
  have hd12 : |M i₂| - |M i₁| ≠ 0 := sub_ne_zero.mpr h12.ne'
  have hd23 : |M i₃| - |M i₂| ≠ 0 := sub_ne_zero.mpr h23.ne'
  have hb12 : b = -(|M i₁| + |M i₂|) / (4 * N) := by
    have hsub : b * (|M i₂| - |M i₁|) = -(|M i₁| + |M i₂|) / (4 * N) * (|M i₂| - |M i₁|) := by
      have : (a + b * |M i₂|) - (a + b * |M i₁|) =
          N / 4 * (1 - |M i₂| ^ 2 / N ^ 2) - N / 4 * (1 - |M i₁| ^ 2 / N ^ 2) := by
        rw [h1, h2]
      calc
        b * (|M i₂| - |M i₁|) = (a + b * |M i₂|) - (a + b * |M i₁|) := by ring
        _ = N / 4 * (1 - |M i₂| ^ 2 / N ^ 2) - N / 4 * (1 - |M i₁| ^ 2 / N ^ 2) := this
        _ = -(|M i₁| + |M i₂|) / (4 * N) * (|M i₂| - |M i₁|) := by field_simp [hN]; ring
    exact mul_right_cancel₀ hd12 hsub
  have hb23 : b = -(|M i₂| + |M i₃|) / (4 * N) := by
    have hsub : b * (|M i₃| - |M i₂|) = -(|M i₂| + |M i₃|) / (4 * N) * (|M i₃| - |M i₂|) := by
      have : (a + b * |M i₃|) - (a + b * |M i₂|) =
          N / 4 * (1 - |M i₃| ^ 2 / N ^ 2) - N / 4 * (1 - |M i₂| ^ 2 / N ^ 2) := by
        rw [h2, h3]
      calc
        b * (|M i₃| - |M i₂|) = (a + b * |M i₃|) - (a + b * |M i₂|) := by ring
        _ = N / 4 * (1 - |M i₃| ^ 2 / N ^ 2) - N / 4 * (1 - |M i₂| ^ 2 / N ^ 2) := this
        _ = -(|M i₂| + |M i₃|) / (4 * N) * (|M i₃| - |M i₂|) := by field_simp [hN]; ring
    exact mul_right_cancel₀ hd23 hsub
  have heq : (|M i₁| + |M i₂|) / (4 * N) = (|M i₂| + |M i₃|) / (4 * N) := by
    apply neg_inj.mp
    rw [← neg_div, ← neg_div]
    exact hb12.symm.trans hb23
  have h4N : (4 * N) ≠ 0 := mul_ne_zero (by norm_num) hN
  have hsum_eq : |M i₁| + |M i₂| = |M i₂| + |M i₃| :=
    (div_left_inj₀ h4N).mp heq
  linarith

end OriginAndPartialRSquared

/-! ### 3. Covariance Decomposition, Pearson Correlation, and Product Scaling -/

section CovarianceAndCorrelation

/-- Expectation of a product of square-integrable random variables decomposed as
$\mathbb{E}[XY] = \mathbb{E}[X]\mathbb{E}[Y] + \mathrm{Cov}(X, Y)$. -/
theorem expect_mul_eq_mul_add_cov {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    (∫ ω, X ω * Y ω ∂μ) =
      (∫ ω, X ω ∂μ) * (∫ ω, Y ω ∂μ) + ProbabilityTheory.covariance X Y μ := by
  rw [ProbabilityTheory.covariance_eq_sub hX hY]
  change (∫ ω, X ω * Y ω ∂μ) =
    (∫ ω, X ω ∂μ) * (∫ ω, Y ω ∂μ) + ((∫ ω, X ω * Y ω ∂μ) - (∫ ω, X ω ∂μ) * (∫ ω, Y ω ∂μ))
  ring

/-- Covariance of $Z$ with its affine complement $c(1 - Z)$ equals $-c\,\mathrm{Var}(Z)$. -/
theorem cov_sub_const_mul_sq_eq_neg_var {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ : MemLp Z 2 μ) (c : ℝ) :
    ProbabilityTheory.covariance Z (fun ω ↦ c * (1 - Z ω)) μ =
      -c * ProbabilityTheory.variance Z μ := by
  rw [ProbabilityTheory.covariance_const_mul_right c,
    ProbabilityTheory.covariance_const_sub_right (hZ.integrable one_le_two) 1,
    ProbabilityTheory.covariance_self hZ.aemeasurable]
  ring

/-- Variance of the affine complement $c(1 - Z)$ equals $c^2\,\mathrm{Var}(Z)$. -/
theorem variance_const_mul_one_sub {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ : MemLp Z 2 μ) (c : ℝ) :
    ProbabilityTheory.variance (fun ω ↦ c * (1 - Z ω)) μ =
      c ^ 2 * ProbabilityTheory.variance Z μ := by
  rw [ProbabilityTheory.variance_const_mul c (fun ω ↦ 1 - Z ω) μ,
    ProbabilityTheory.variance_const_sub hZ.aestronglyMeasurable 1]

/-- Pearson linear correlation coefficient
$r(X, Y) = \frac{\mathrm{Cov}(X, Y)}{\sqrt{\mathrm{Var}(X)\,\mathrm{Var}(Y)}}$. -/
noncomputable def pearsonCorr {Ω : Type*} {mΩ : MeasurableSpace Ω} (X Y : Ω → ℝ)
    (μ : Measure Ω) : ℝ :=
  ProbabilityTheory.covariance X Y μ /
    Real.sqrt (ProbabilityTheory.variance X μ * ProbabilityTheory.variance Y μ)

/-- Definitional unfolding of `pearsonCorr`. -/
theorem pearsonCorr_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (X Y : Ω → ℝ) (μ : Measure Ω) :
    pearsonCorr X Y μ =
      ProbabilityTheory.covariance X Y μ /
        Real.sqrt (ProbabilityTheory.variance X μ * ProbabilityTheory.variance Y μ) :=
  rfl

/-- Covariance Cauchy–Schwarz inequality $\mathrm{Cov}(X, Y)^2 \le \mathrm{Var}(X)\,\mathrm{Var}(Y)$
for square-integrable random variables under a finite measure. -/
theorem cov_sq_le_var_mul {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    ProbabilityTheory.covariance X Y μ ^ 2 ≤
      ProbabilityTheory.variance X μ * ProbabilityTheory.variance Y μ := by
  by_cases hVX : ProbabilityTheory.variance X μ = 0
  · have hcov : ProbabilityTheory.covariance X Y μ = 0 := by
      rw [ProbabilityTheory.covariance]
      refine MeasureTheory.integral_eq_zero_of_ae ?_
      filter_upwards [ProbabilityTheory.ae_eq_integral_of_variance_eq_zero hX hVX] with ω hω
      simp [hω]
    simp [hcov, hVX]
  · have hVX_pos : 0 < ProbabilityTheory.variance X μ :=
      (ProbabilityTheory.variance_nonneg X μ).lt_of_ne' hVX
    set a := ProbabilityTheory.covariance X Y μ
    set v := ProbabilityTheory.variance X μ
    have hZ : 0 ≤ ProbabilityTheory.variance (a • X - v • Y) μ :=
      ProbabilityTheory.variance_nonneg _ μ
    rw [ProbabilityTheory.variance_sub (hX.const_smul a) (hY.const_smul v),
      ProbabilityTheory.variance_smul, ProbabilityTheory.variance_smul,
      ProbabilityTheory.covariance_smul_left, ProbabilityTheory.covariance_smul_right] at hZ
    nlinarith

/-- Unit-interval bound $|r(X, Y)| \le 1$ for Pearson correlation of square-integrable
random variables under a finite measure. -/
theorem abs_pearsonCorr_le_one {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    |pearsonCorr X Y μ| ≤ 1 := by
  rw [pearsonCorr_def, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hcs := cov_sq_le_var_mul hX hY
  have habs :
      |ProbabilityTheory.covariance X Y μ| ≤
        Real.sqrt (ProbabilityTheory.variance X μ * ProbabilityTheory.variance Y μ) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hcs
  rcases eq_or_lt_of_le (Real.sqrt_nonneg
      (ProbabilityTheory.variance X μ * ProbabilityTheory.variance Y μ)) with hzero | hpos
  · rw [← hzero, div_zero]
    exact zero_le_one
  · exact (div_le_one hpos).mpr habs

/-- Exact extremal negative correlation $r\bigl(Z, c(1 - Z)\bigr) = -1$ whenever $c > 0$ and
$\mathrm{Var}(Z) > 0$. -/
theorem pearsonCorr_sub_const_mul_sq_eq_neg_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ : MemLp Z 2 μ)
    {c : ℝ} (hc : 0 < c) (hvar : 0 < ProbabilityTheory.variance Z μ) :
    pearsonCorr Z (fun ω ↦ c * (1 - Z ω)) μ = -1 := by
  have hcov := cov_sub_const_mul_sq_eq_neg_var hZ c
  have hvar_c := variance_const_mul_one_sub hZ c
  have hprod :
      ProbabilityTheory.variance Z μ * ProbabilityTheory.variance (fun ω ↦ c * (1 - Z ω)) μ =
        (c * ProbabilityTheory.variance Z μ) ^ 2 := by
    rw [hvar_c]
    ring
  have hcv_pos : 0 < c * ProbabilityTheory.variance Z μ := mul_pos hc hvar
  rw [pearsonCorr_def, hcov, hprod, Real.sqrt_sq hcv_pos.le]
  have hcv_ne : c * ProbabilityTheory.variance Z μ ≠ 0 := hcv_pos.ne'
  field_simp [hcv_ne]

/-- Asymptotic scaling of the factorized product $M_2(L)\,I(L) \sim c_m c_I
L^{d + \eta - 2\beta/\nu}$ from the individual power-law limits of $M_2(L)$ and $I(L)$. -/
theorem tendsto_factorized_product_scaling {M2 I : ℕ → ℝ} {d η twoBetaOverNu c_m c_I : ℝ}
    (hM2 : Tendsto (fun L : ℕ ↦ M2 L / (L : ℝ) ^ (-twoBetaOverNu)) atTop (𝓝 c_m))
    (hI : Tendsto (fun L : ℕ ↦ I L / (L : ℝ) ^ (d + η)) atTop (𝓝 c_I)) :
    Tendsto (fun L : ℕ ↦ (M2 L * I L) / (L : ℝ) ^ (d + η - twoBetaOverNu))
      atTop (𝓝 (c_m * c_I)) := by
  have hprod :
      Tendsto
        (fun L : ℕ ↦ (M2 L / (L : ℝ) ^ (-twoBetaOverNu)) * (I L / (L : ℝ) ^ (d + η)))
        atTop (𝓝 (c_m * c_I)) :=
    hM2.mul hI
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with L hL
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hexp :
      (L : ℝ) ^ (-twoBetaOverNu) * (L : ℝ) ^ (d + η) = (L : ℝ) ^ (d + η - twoBetaOverNu) := by
    rw [← Real.rpow_add hL_pos]
    congr 1
    ring
  rw [div_mul_div_comm, hexp]

/-- Topological measurement of $\eta$ (Section 4.3): if $\Delta(L) / L^{d + \eta} \to c_\Delta$
and $\mathrm{TP}_{\mathrm{shuf}}(L) / L^d \to c_{\mathrm{shuf}} \neq 0$, then
$(\Delta(L) / \mathrm{TP}_{\mathrm{shuf}}(L)) / L^\eta \to c_\Delta / c_{\mathrm{shuf}}$. -/
theorem tendsto_gap_div_shuffled_scaling {Δ TP_shuf : ℕ → ℝ} {d η c_Δ c_shuf : ℝ}
    (hc_shuf : c_shuf ≠ 0)
    (hΔ : Tendsto (fun L : ℕ ↦ Δ L / (L : ℝ) ^ (d + η)) atTop (𝓝 c_Δ))
    (hshuf : Tendsto (fun L : ℕ ↦ TP_shuf L / (L : ℝ) ^ d) atTop (𝓝 c_shuf)) :
    Tendsto (fun L : ℕ ↦ (Δ L / TP_shuf L) / (L : ℝ) ^ η) atTop (𝓝 (c_Δ / c_shuf)) := by
  have hdiv :
      Tendsto
        (fun L : ℕ ↦ (Δ L / (L : ℝ) ^ (d + η)) / (TP_shuf L / (L : ℝ) ^ d))
        atTop (𝓝 (c_Δ / c_shuf)) :=
    hΔ.div hshuf hc_shuf
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with L hL
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hLd_ne : (L : ℝ) ^ d ≠ 0 := (Real.rpow_pos_of_pos hL_pos d).ne'
  have hLη_ne : (L : ℝ) ^ η ≠ 0 := (Real.rpow_pos_of_pos hL_pos η).ne'
  have hexp : (L : ℝ) ^ (d + η) = (L : ℝ) ^ d * (L : ℝ) ^ η := Real.rpow_add hL_pos d η
  rw [hexp]
  by_cases hTP : TP_shuf L = 0
  · simp [hTP]
  · field_simp [hLd_ne, hLη_ne, hTP]

end CovarianceAndCorrelation

/-! ### 4. Critical Temperatures and Universality-Class Critical Exponents -/

section CriticalTemperaturesAndExponents

/-- Exact critical temperature $T_c(q) = \frac{1}{\ln(1 + \sqrt{q})}$ of the two-dimensional
$q$-state Potts model on the square lattice. -/
noncomputable def pottsCritTemp2D (q : ℝ) : ℝ :=
  1 / Real.log (1 + Real.sqrt q)

/-- Definitional unfolding of `pottsCritTemp2D`. -/
theorem pottsCritTemp2D_def (q : ℝ) :
    pottsCritTemp2D q = 1 / Real.log (1 + Real.sqrt q) :=
  rfl

/-- Exact Onsager critical temperature $T_c = \frac{2}{\ln(1 + \sqrt{2})}$ of the
two-dimensional Ising model on the square lattice. -/
noncomputable def isingCritTemp2D : ℝ :=
  2 / Real.log (1 + Real.sqrt 2)

/-- Definitional unfolding of `isingCritTemp2D`. -/
theorem isingCritTemp2D_def :
    isingCritTemp2D = 2 / Real.log (1 + Real.sqrt 2) :=
  rfl

/-- Exact factor-of-two relation $T_c^{\mathrm{Ising}} = 2\,T_c^{\mathrm{Potts}}(2)$ between
the 2D Ising and 2-state Potts critical temperatures. -/
theorem isingCritTemp2D_eq_two_mul_pottsCritTemp2D_two :
    isingCritTemp2D = 2 * pottsCritTemp2D 2 := by
  rw [isingCritTemp2D_def, pottsCritTemp2D_def]
  ring

/-- Positivity of the 2D Potts critical temperature for $q > 0$. -/
theorem pottsCritTemp2D_pos {q : ℝ} (hq : 0 < q) : 0 < pottsCritTemp2D q := by
  rw [pottsCritTemp2D_def]
  have hsqrt : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hlog : 0 < Real.log (1 + Real.sqrt q) := Real.log_pos (by linarith)
  positivity

/-- Positivity of the 2D Ising critical temperature. -/
theorem isingCritTemp2D_pos : 0 < isingCritTemp2D := by
  rw [isingCritTemp2D_eq_two_mul_pottsCritTemp2D_two]
  exact mul_pos two_pos (pottsCritTemp2D_pos two_pos)

/-- Onsager self-duality identity $\sinh(2 / T_c) = 1$ at $T_c = \frac{2}{\ln(1 + \sqrt{2})}$. -/
theorem sinh_two_div_isingCritTemp2D :
    Real.sinh (2 / isingCritTemp2D) = 1 := by
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hx_pos : 0 < 1 + Real.sqrt 2 := by linarith
  have hlog_pos : 0 < Real.log (1 + Real.sqrt 2) := Real.log_pos (by linarith)
  have harg : 2 / isingCritTemp2D = Real.log (1 + Real.sqrt 2) := by
    rw [isingCritTemp2D_def]
    field_simp [hlog_pos.ne']
  have hinv : (1 + Real.sqrt 2)⁻¹ = Real.sqrt 2 - 1 := by
    refine inv_eq_of_mul_eq_one_right ?_
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
    calc
      (1 + Real.sqrt 2) * (Real.sqrt 2 - 1) = Real.sqrt 2 ^ 2 - 1 := by ring
      _ = 1 := by linarith
  rw [harg, Real.sinh_eq, Real.exp_neg, Real.exp_log hx_pos, hinv]
  ring

/-- Exact 2D 3-state Potts critical temperature $T_c(3) = \frac{1}{\ln(1 + \sqrt{3})}$. -/
theorem pottsCritTemp2D_three_eq :
    pottsCritTemp2D 3 = 1 / Real.log (1 + Real.sqrt 3) :=
  rfl

/-- Exact 2D 4-state Potts critical temperature $T_c(4) = \frac{1}{\ln 3}$. -/
theorem pottsCritTemp2D_four_eq :
    pottsCritTemp2D 4 = 1 / Real.log 3 := by
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [pottsCritTemp2D_def, hsqrt4]
  norm_num

/-- Inverse-temperature identity $e^{1 / T_c(q)} - 1 = \sqrt{q}$ for the 2D $q$-state Potts
model ($q \ge 0$). -/
theorem exp_inv_pottsCritTemp2D_sub_one {q : ℝ} (hq : 0 ≤ q) :
    Real.exp (1 / pottsCritTemp2D q) - 1 = Real.sqrt q := by
  rcases hq.eq_or_lt with rfl | hq_pos
  · simp [pottsCritTemp2D_def]
  · have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
    have hbase_pos : 0 < 1 + Real.sqrt q := by linarith
    have hlog_pos : 0 < Real.log (1 + Real.sqrt q) := Real.log_pos (by linarith)
    rw [pottsCritTemp2D_def, one_div_one_div, Real.exp_log hbase_pos, add_sub_cancel_left]

/-- Rushbrooke scaling relation $\alpha + 2\beta + \gamma = 2$. -/
def rushbrooke_check (α β γ : ℝ) : Prop :=
  α + 2 * β + γ = 2

/-- Definitional unfolding of `rushbrooke_check`. -/
theorem rushbrooke_check_def (α β γ : ℝ) :
    rushbrooke_check α β γ = (α + 2 * β + γ = 2) :=
  rfl

/-- Simplification characterization of `rushbrooke_check`. -/
@[simp, grind =]
theorem rushbrooke_check_iff (α β γ : ℝ) :
    rushbrooke_check α β γ ↔ α + 2 * β + γ = 2 :=
  Iff.rfl

/-- Fisher scaling relation $\gamma = \nu (2 - \eta)$. -/
def fisher_check (γ ν η : ℝ) : Prop :=
  γ = ν * (2 - η)

/-- Definitional unfolding of `fisher_check`. -/
theorem fisher_check_def (γ ν η : ℝ) :
    fisher_check γ ν η = (γ = ν * (2 - η)) :=
  rfl

/-- Simplification characterization of `fisher_check`. -/
@[simp, grind =]
theorem fisher_check_iff (γ ν η : ℝ) :
    fisher_check γ ν η ↔ γ = ν * (2 - η) :=
  Iff.rfl

/-- Josephson hyperscaling relation $d\nu = 2 - \alpha$. -/
def josephson_check (d α ν : ℝ) : Prop :=
  d * ν = 2 - α

/-- Definitional unfolding of `josephson_check`. -/
theorem josephson_check_def (d α ν : ℝ) :
    josephson_check d α ν = (d * ν = 2 - α) :=
  rfl

/-- Simplification characterization of `josephson_check`. -/
@[simp, grind =]
theorem josephson_check_iff (d α ν : ℝ) :
    josephson_check d α ν ↔ d * ν = 2 - α :=
  Iff.rfl

/-- Magnetic hyperscaling relation $2\beta / \nu = d - 2 + \eta$. -/
def hyperscaling_check (d β ν η : ℝ) : Prop :=
  2 * β / ν = d - 2 + η

/-- Definitional unfolding of `hyperscaling_check`. -/
theorem hyperscaling_check_def (d β ν η : ℝ) :
    hyperscaling_check d β ν η = (2 * β / ν = d - 2 + η) :=
  rfl

/-- Simplification characterization of `hyperscaling_check`. -/
@[simp, grind =]
theorem hyperscaling_check_iff (d β ν η : ℝ) :
    hyperscaling_check d β ν η ↔ 2 * β / ν = d - 2 + η :=
  Iff.rfl

/-- Under magnetic hyperscaling $2\beta/\nu = d - 2 + \eta$, the factorized product exponent
$d + \eta - 2\beta/\nu$ equals $2$ in every spatial dimension $d$. -/
theorem factorized_exponent_eq_two_of_hyperscaling {d β ν η : ℝ}
    (h : hyperscaling_check d β ν η) :
    d + η - 2 * β / ν = 2 := by
  rw [hyperscaling_check_iff] at h
  linarith

/-- Compatibility of Rushbrooke, Fisher, Josephson, and magnetic hyperscaling relations when
$\nu \neq 0$. -/
theorem rushbrooke_of_fisher_josephson_hyperscaling {d α β γ ν η : ℝ} (hν : ν ≠ 0)
    (hfish : fisher_check γ ν η) (hjos : josephson_check d α ν)
    (hhyp : hyperscaling_check d β ν η) :
    rushbrooke_check α β γ := by
  rw [fisher_check_iff] at hfish
  rw [josephson_check_iff] at hjos
  rw [hyperscaling_check_iff] at hhyp
  have h2b : 2 * β = ν * (d - 2 + η) := by
    rw [(div_eq_iff hν).mp hhyp, mul_comm]
  rw [rushbrooke_check_iff]
  linarith

/-- Exact critical exponent identities for the 2D Ising universality class
$(d = 2, \alpha = 0, \beta = 1/8, \gamma = 7/4, \nu = 1, \eta = 1/4)$. -/
theorem ising_2d_exponents :
    rushbrooke_check 0 (1 / 8) (7 / 4) ∧
    fisher_check (7 / 4) 1 (1 / 4) ∧
    josephson_check 2 0 1 ∧
    hyperscaling_check 2 (1 / 8) 1 (1 / 4) ∧
    (-2 * (1 / 4 : ℝ) = -1 / 2) ∧
    ((2 : ℝ) + 1 / 4 = 9 / 4) ∧
    (2 * (1 / 8 : ℝ) / 1 = 1 / 4) ∧
    ((2 : ℝ) + 1 / 4 - 2 * (1 / 8) / 1 = 2) ∧
    ((2 : ℝ) < 2 + 1 / 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [rushbrooke_check, fisher_check, josephson_check, hyperscaling_check]

/-- Exact critical exponent identities for the 2D 3-state Potts universality class
$(d = 2, \alpha = 1/3, \beta = 1/9, \gamma = 13/9, \nu = 5/6, \eta = 4/15)$. -/
theorem potts_q3_2d_exponents :
    rushbrooke_check (1 / 3) (1 / 9) (13 / 9) ∧
    fisher_check (13 / 9) (5 / 6) (4 / 15) ∧
    josephson_check 2 (1 / 3) (5 / 6) ∧
    hyperscaling_check 2 (1 / 9) (5 / 6) (4 / 15) ∧
    (-2 * (4 / 15 : ℝ) = -8 / 15) ∧
    ((2 : ℝ) + 4 / 15 = 34 / 15) ∧
    (2 * (1 / 9 : ℝ) / (5 / 6) = 4 / 15) ∧
    ((2 : ℝ) + 4 / 15 - 2 * (1 / 9) / (5 / 6) = 2) ∧
    ((2 : ℝ) < 2 + 4 / 15) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [rushbrooke_check, fisher_check, josephson_check, hyperscaling_check]

/-- Exact critical exponent identities for the 2D 4-state Potts universality class
$(d = 2, \alpha = 2/3, \beta = 1/12, \gamma = 7/6, \nu = 2/3)$ with magnetic anomalous dimension
$\eta = 2 - \gamma/\nu = 1/4$. -/
theorem potts_q4_2d_exact_exponents :
    (2 - (7 / 6 : ℝ) / (2 / 3) = 1 / 4) ∧
    rushbrooke_check (2 / 3) (1 / 12) (7 / 6) ∧
    fisher_check (7 / 6) (2 / 3) (1 / 4) ∧
    josephson_check 2 (2 / 3) (2 / 3) ∧
    hyperscaling_check 2 (1 / 12) (2 / 3) (1 / 4) ∧
    (-2 * (1 / 4 : ℝ) = -1 / 2) ∧
    ((2 : ℝ) + 1 / 4 = 9 / 4) ∧
    (2 * (1 / 12 : ℝ) / (2 / 3) = 1 / 4) ∧
    ((2 : ℝ) + 1 / 4 - 2 * (1 / 12) / (2 / 3) = 2) ∧
    ((2 : ℝ) < 2 + 1 / 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [rushbrooke_check, fisher_check, josephson_check, hyperscaling_check]

/-- Exact arithmetic identities for the tabulated 2D 4-state Potts parameter tuple
$(d = 2, \eta_{\mathrm{tab}} = 1/2, 2\beta/\nu = 1/4)$. -/
theorem potts_q4_2d_table_exponents :
    (-2 * (1 / 2 : ℝ) = -1) ∧
    ((2 : ℝ) + 1 / 2 = 5 / 2) ∧
    ((2 : ℝ) + 1 / 2 - 1 / 4 = 9 / 4) ∧
    ((2 : ℝ) < 2 + 1 / 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Exact critical exponent identities for 2D percolation
$(d = 2, \alpha = -2/3, \beta = 5/36, \gamma = 43/18, \nu = 4/3, \eta = 5/24)$. -/
theorem percolation_2d_exponents :
    rushbrooke_check (-2 / 3) (5 / 36) (43 / 18) ∧
    fisher_check (43 / 18) (4 / 3) (5 / 24) ∧
    josephson_check 2 (-2 / 3) (4 / 3) ∧
    hyperscaling_check 2 (5 / 36) (4 / 3) (5 / 24) ∧
    (-2 * (5 / 24 : ℝ) = -5 / 12) ∧
    ((2 : ℝ) + 5 / 24 = 53 / 24) ∧
    (2 * (5 / 36 : ℝ) / (4 / 3) = 5 / 24) ∧
    ((2 : ℝ) + 5 / 24 - 2 * (5 / 36) / (4 / 3) = 2) ∧
    ((2 : ℝ) < 2 + 5 / 24) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [rushbrooke_check, fisher_check, josephson_check, hyperscaling_check]

/-- In spatial dimension $d = 3$, any anomalous dimension $0 < \eta < 1$ satisfies $2 + \eta < 3$,
placing the spectral integral outside the infrared-dominance criterion $d < 2 + \eta$. -/
theorem three_dim_uv_regime {η : ℝ} (hη : 0 < η ∧ η < 1) :
    2 + η < 3 ∧ ¬ ((3 : ℝ) < 2 + η) := by
  constructor <;> linarith

/-- Concrete 3D Ising exponent verification at $\eta = 36 / 1000 = 0.036$, confirming
$2 + \eta < 3$ and $d + \eta = 759 / 250 = 3.036$. -/
theorem ising_3d_exponents :
    (0 < (36 / 1000 : ℝ) ∧ (36 / 1000 : ℝ) < 1) ∧
    (-2 * (36 / 1000 : ℝ) = -9 / 125) ∧
    ((3 : ℝ) + 36 / 1000 = 759 / 250) ∧
    (2 + (36 / 1000 : ℝ) < 3) ∧
    ¬ ((3 : ℝ) < 2 + 36 / 1000) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> norm_num

end CriticalTemperaturesAndExponents

end Papers.arxiv_2609_09159
