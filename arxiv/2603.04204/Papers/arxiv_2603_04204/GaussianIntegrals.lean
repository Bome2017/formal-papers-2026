module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphaël Razafindralambo, Rémy Sun, Frédéric
   Precioso, Damien Garreau, Pierre-Alexandre Mattei, "Beyond Mixtures and Products for Ensemble
   Aggregation: A Likelihood Perspective on Generalized Means", arXiv:2603.04204 (v1),
   https://arxiv.org/abs/2603.04204. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Data.Nat.Choose.Multinomial
public import Papers.arxiv_2603_04204.Defs
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Analytical Expressions for Generalized Means of Multivariate Gaussian Densities

This module formalizes Appendix D of
`arXiv:2603.04204v1`, deriving closed-form expressions for the normalizing constant `Z_{k,r}` of
the generalized power mean of `k ≥ 1` multivariate Gaussian densities on `EuclideanSpace ℝ (Fin d)`
when `r = 1 / n` (`n ≥ 1`) or `r = 0`, together with the supporting multinomial expansion, complex
and real binomial series lemmas, and the two-region pointwise series expansion for `k = 2`, `r ≠ 0`.

## Main declarations

- `isPosProbDensity_multivariateGaussianPDFReal`, `integral_exp_neg_half_quadForm`: positive
  probability density property and Gaussian quadratic normalization integral.
- `multinomial_expansion`, `nat_multinomial_mul_prod_factorial`: multinomial expansion over
  `Finset.piAntidiag` and factorial specification (Appendix D.1, Lemma D.1, eqs. (60)–(61)).
- `integral_prod_rpow_multivariateGaussianPDFReal`, `gaussian_densityPowerMeanNorm_inv_nat`,
  `gaussian_densityPowerMeanNorm_zero`: closed-form normalizing constant `Z_{k,r}` for Gaussian
  experts at `r = 1 / n` (`n ≥ 1`) and `r = 0` (Appendix D.1, Proposition D.1, eqs. (62)–(73)).
- `gaussian_densityPowerMeanNorm_nondegenerate_witness`: unconditional non-degenerate two-component
  Gaussian witness (`d = 2`, `k = 2`, `n = 2`) with distinct means and covariances.
- `complex_binomial_tsum`, `real_binomial_tsum`: convergent binomial series for `(a + b) ^ α` over
  `ℂ` when `|a| < |b|` (any `α : ℂ`, no sign restriction on `b`) and over `ℝ` when `0 < b` and
  `|a| < b` (Appendix D.2, Lemma D.2, eqs. (74)–(75)).
- `densityPowerMean_two_eq_tsum_of_rpow_lt`, `densityPowerMean_two_eq_tsum_of_rpow_gt`,
  `densityPowerMean_two_eq_tsum_of_lt`, `densityPowerMean_two_eq_tsum_of_gt`: two-region pointwise
  binomial-series expansion of `densityPowerMean` for `k = 2` and `r ≠ 0` (Appendix D.2).

## Source correspondence

From `uai2026-template.tex` (`arXiv:2603.04204v1`):
- Appendix D:
  `isPosProbDensity_multivariateGaussianPDFReal`, `integral_exp_neg_half_quadForm`.
- Appendix D.1, Lemma D.1 (`\label{lemma: multinomial}`, eqs. (60)–(61)):
  `multinomial_expansion`, `nat_multinomial_mul_prod_factorial`.
- Appendix D.1, Proposition D.1 (`\label{proposition: z for 1 over n}`, eqs. (62)–(73)):
  `integral_prod_rpow_multivariateGaussianPDFReal`, `gaussian_densityPowerMeanNorm_inv_nat`,
  `gaussian_densityPowerMeanNorm_zero`.
- Appendix D.2, Lemma D.2 (`\label{lemma: binomial series}`, eqs. (74)–(75)) and two-region
  expansion: `complex_binomial_tsum`, `real_binomial_tsum`,
  `densityPowerMean_two_eq_tsum_of_rpow_lt`, `densityPowerMean_two_eq_tsum_of_rpow_gt`,
  `densityPowerMean_two_eq_tsum_of_lt`, `densityPowerMean_two_eq_tsum_of_gt`.

## Formalization notes

1. In Proposition D.1 (`\label{proposition: z for 1 over n}`, `uai2026-template.tex:998-1037` and
   `1058-1067`, eqs. (62), (63), (71)–(73)), the quadratic form in the exponent is printed with
   middle factor `Q_k = ∑ w_i Σ_i⁻¹` instead of `Q_k⁻¹ = (∑ w_i Σ_i⁻¹)⁻¹`, whereas line 1061
   explicitly writes `(Q_k⁻¹ b_k)ᵀ Q_k (Q_k⁻¹ b_k)`. We formalize the repaired formulas with
   `Q_k⁻¹` (and verify the counterexamples to the printed formulas in `Errata.lean`).
2. In Lemma D.2 (`\label{lemma: binomial series}`, `uai2026-template.tex:1080-1089`,
   eqs. (74)–(75)), the series prints dummy exponent `k` instead of summation index `i` and
   falling-factorial last factor `α - i - 1` instead of `α - i + 1` (and introduces `a_1, a_2 ∈ ℝ`
   before writing `|a| < |b|`). We formalize Lemma D.2 using `Ring.choose α i` both over `ℂ` for
   all `|a| < |b|` (`complex_binomial_tsum`, matching *"assume α is any real (or complex) number"*
   without sign restriction on `b`) and over `ℝ` for `0 < b` and `|a| < b` (`real_binomial_tsum`,
   where real powers `b ^ (α - i)` are positive).
-/

public section

open Filter Finset MeasureTheory PaperLib
open scoped ENNReal Matrix Nat RealInnerProductSpace

namespace Papers.arxiv_2603_04204

section GaussianNormalization

/-- Every multivariate Gaussian density with positive-definite covariance `S` on
`EuclideanSpace ℝ (Fin d)` is a positive probability density with respect to Lebesgue measure. -/
theorem isPosProbDensity_multivariateGaussianPDFReal {d : ℕ}
    (m : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    IsPosProbDensity volume (TauCeti.Probability.multivariateGaussianPDFReal m S) := by
  have hpos : ∀ x, 0 < TauCeti.Probability.multivariateGaussianPDFReal m S x :=
    fun x ↦ TauCeti.Probability.multivariateGaussianPDFReal_pos hS.det_pos m x
  refine ⟨⟨TauCeti.Probability.measurable_multivariateGaussianPDFReal m S,
    fun x ↦ (hpos x).le, ?_⟩, hpos⟩
  have hlaw : (ProbabilityTheory.multivariateGaussian m S) Set.univ = 1 :=
    MeasureTheory.measure_univ
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS m,
    MeasureTheory.withDensity_apply _ MeasurableSet.univ, MeasureTheory.setLIntegral_univ] at hlaw
  have hae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      TauCeti.Probability.multivariateGaussianPDF m S x < ⊤ :=
    Eventually.of_forall fun x ↦ TauCeti.Probability.multivariateGaussianPDF_lt_top m S x
  have hint : ∫ x, (TauCeti.Probability.multivariateGaussianPDF m S x).toReal =
      (∫⁻ x, TauCeti.Probability.multivariateGaussianPDF m S x).toReal :=
    MeasureTheory.integral_toReal
      (TauCeti.Probability.measurable_multivariateGaussianPDF m S).aemeasurable hae
  simp_rw [TauCeti.Probability.toReal_multivariateGaussianPDF] at hint
  rw [hint, hlaw, ENNReal.toReal_one]

/-- Normalization integral for the unnormalized Gaussian quadratic exponential with
positive-definite precision matrix `Q` on `EuclideanSpace ℝ (Fin d)` (Appendix D). -/
theorem integral_exp_neg_half_quadForm {d : ℕ}
    (m : EuclideanSpace ℝ (Fin d)) {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef) :
    ∫ x : EuclideanSpace ℝ (Fin d), Real.exp (-⟪x - m, Q.toEuclideanLin (x - m)⟫ / 2) =
      (2 * Real.pi) ^ ((d : ℝ) / 2) * Q.det ^ (-(1 : ℝ) / 2) := by
  have hQ_unit : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ.det_pos.ne'
  have hQinv : (Q⁻¹)⁻¹ = Q := Matrix.nonsing_inv_nonsing_inv Q hQ_unit
  have hdet_inv : (Q⁻¹).det = Q.det⁻¹ := by
    rw [Matrix.det_nonsing_inv Q, Ring.inverse_eq_inv']
  have hdet_rpow : (Q⁻¹).det ^ (-(1 : ℝ) / 2) = Q.det ^ ((1 : ℝ) / 2) := by
    rw [hdet_inv, Real.inv_rpow hQ.det_pos.le, ← Real.rpow_neg hQ.det_pos.le]
    ring_nf
  have h_one :=
    (isPosProbDensity_multivariateGaussianPDFReal m hQ.inv).isProbDensity.integral_eq_one
  simp_rw [TauCeti.Probability.multivariateGaussianPDFReal_def, Fintype.card_fin, hQinv,
    hdet_rpow, MeasureTheory.integral_const_mul] at h_one
  set C : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) * Q.det ^ ((1 : ℝ) / 2)
  have hC_pos : 0 < C := by
    have hπ : 0 < 2 * Real.pi := by positivity
    exact mul_pos (Real.rpow_pos_of_pos hπ _) (Real.rpow_pos_of_pos hQ.det_pos _)
  have hC_inv : C⁻¹ = (2 * Real.pi) ^ ((d : ℝ) / 2) * Q.det ^ (-(1 : ℝ) / 2) := by
    dsimp [C]
    rw [mul_inv, ← Real.rpow_neg (by positivity), ← Real.rpow_neg hQ.det_pos.le]
    ring_nf
  calc
    ∫ x : EuclideanSpace ℝ (Fin d), Real.exp (-⟪x - m, Q.toEuclideanLin (x - m)⟫ / 2)
      = C⁻¹ * (C * ∫ x : EuclideanSpace ℝ (Fin d),
          Real.exp (-⟪x - m, Q.toEuclideanLin (x - m)⟫ / 2)) := by
        rw [inv_mul_cancel_left₀ hC_pos.ne']
    _ = (2 * Real.pi) ^ ((d : ℝ) / 2) * Q.det ^ (-(1 : ℝ) / 2) := by
        rw [h_one, mul_one, hC_inv]

end GaussianNormalization

section Multinomial

/-- Multinomial expansion of `(∑ i : Fin k, a i) ^ n` over `Finset.piAntidiag Finset.univ n`
(Appendix D.1, Lemma D.1, eq. (60)). -/
theorem multinomial_expansion {F : Type*} [CommSemiring F] {k : ℕ} (n : ℕ)
    (a : Fin k → F) :
    (∑ i : Fin k, a i) ^ n =
      ∑ α ∈ Finset.piAntidiag Finset.univ n,
        (Nat.multinomial Finset.univ α : F) * ∏ i : Fin k, a i ^ α i :=
  Finset.sum_pow_eq_sum_piAntidiag Finset.univ a n

/-- Factorial characterization `(∏ i, (α i)!) * multinomial α = n!` for multi-indices
`α ∈ Finset.piAntidiag Finset.univ n` (Appendix D.1, Lemma D.1, eq. (61)). -/
theorem nat_multinomial_mul_prod_factorial {k n : ℕ} {α : Fin k → ℕ}
    (hα : α ∈ Finset.piAntidiag Finset.univ n) :
    (∏ i : Fin k, Nat.factorial (α i)) * Nat.multinomial Finset.univ α = Nat.factorial n := by
  rw [Nat.multinomial_spec, (Finset.mem_piAntidiag.mp hα).1]

end Multinomial

section GaussianPowerMean

private lemma posDef_weighted_sum_inv {d k : ℕ}
    {S : Fin k → Matrix (Fin d) (Fin d) ℝ} (hS : ∀ i, (S i).PosDef)
    {w : Fin k → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i : Fin k, w i = 1) :
    (∑ i : Fin k, w i • (S i)⁻¹).PosDef := by
  have hex : ∃ i₀ : Fin k, 0 < w i₀ := by
    by_contra hall
    push Not at hall
    have hle : ∑ i : Fin k, w i ≤ 0 := Finset.sum_nonpos fun i _ ↦ hall i
    linarith
  rcases hex with ⟨i₀, hwi₀⟩
  have hsplit : ∑ i : Fin k, w i • (S i)⁻¹ =
      w i₀ • (S i₀)⁻¹ + ∑ i ∈ Finset.univ.erase i₀, w i • (S i)⁻¹ :=
    (Finset.add_sum_erase Finset.univ (fun i ↦ w i • (S i)⁻¹) (Finset.mem_univ i₀)).symm
  rw [hsplit]
  have hpos0 : (w i₀ • (S i₀)⁻¹).PosDef := (hS i₀).inv.smul hwi₀
  have hsemidef : (∑ i ∈ Finset.univ.erase i₀, w i • (S i)⁻¹).PosSemidef := by
    refine Finset.sum_induction (fun i ↦ w i • (S i)⁻¹) Matrix.PosSemidef
      (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun i _ ↦ ?_
    exact (hS i).inv.posSemidef.smul (hw0 i)
  exact hpos0.add_posSemidef hsemidef

private lemma symm_toEuclideanLin_of_posDef {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P.PosDef) (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, P.toEuclideanLin v⟫ = ⟪v, P.toEuclideanLin u⟫ := by
  have hadj : P.toEuclideanLin.adjoint = P.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hP.isHermitian.eq]
  rw [← LinearMap.adjoint_inner_left, hadj, real_inner_comm]

private lemma quadForm_sub_expand {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosDef)
    (x μ : EuclideanSpace ℝ (Fin d)) :
    ⟪x - μ, P.toEuclideanLin (x - μ)⟫ =
      ⟪x, P.toEuclideanLin x⟫ - 2 * ⟪x, P.toEuclideanLin μ⟫ + ⟪μ, P.toEuclideanLin μ⟫ := by
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
    symm_toEuclideanLin_of_posDef hP μ x]
  ring

private lemma gaussian_weighted_exponent_complete_square {d k : ℕ}
    (μ : Fin k → EuclideanSpace ℝ (Fin d)) {S : Fin k → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i, (S i).PosDef) (w : Fin k → ℝ)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ_def : Q = ∑ i : Fin k, w i • (S i)⁻¹)
    (hQ : Q.PosDef) (x : EuclideanSpace ℝ (Fin d)) :
    let b := ∑ i : Fin k, w i • (S i)⁻¹.toEuclideanLin (μ i)
    let c := ∑ i : Fin k, w i * ⟪μ i, (S i)⁻¹.toEuclideanLin (μ i)⟫
    let m := Q⁻¹.toEuclideanLin b
    ∑ i : Fin k, (-⟪x - μ i, (S i)⁻¹.toEuclideanLin (x - μ i)⟫ / 2) * w i =
      -⟪x - m, Q.toEuclideanLin (x - m)⟫ / 2 +
        ((1 / 2 : ℝ) * ⟪b, Q⁻¹.toEuclideanLin b⟫ - (1 / 2 : ℝ) * c) := by
  intro b c m
  have hsum_quad :
      ∑ i : Fin k, w i * ⟪x - μ i, (S i)⁻¹.toEuclideanLin (x - μ i)⟫ =
        ⟪x, Q.toEuclideanLin x⟫ - 2 * ⟪x, b⟫ + c := by
    have hterm : ∀ i : Fin k,
        w i * ⟪x - μ i, (S i)⁻¹.toEuclideanLin (x - μ i)⟫ =
          w i * ⟪x, (S i)⁻¹.toEuclideanLin x⟫ - 2 * (w i * ⟪x, (S i)⁻¹.toEuclideanLin (μ i)⟫) +
            w i * ⟪μ i, (S i)⁻¹.toEuclideanLin (μ i)⟫ := by
      intro i
      rw [quadForm_sub_expand (hS i).inv x (μ i)]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hQx : ∑ i : Fin k, w i * ⟪x, (S i)⁻¹.toEuclideanLin x⟫ = ⟪x, Q.toEuclideanLin x⟫ := by
      rw [hQ_def, map_sum, LinearMap.sum_apply, inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, LinearMap.smul_apply, inner_smul_right]
    have hbx : ∑ i : Fin k, w i * ⟪x, (S i)⁻¹.toEuclideanLin (μ i)⟫ = ⟪x, b⟫ := by
      dsimp [b]
      rw [inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_right]
    rw [hQx, hbx]
  have hQm : Q.toEuclideanLin m = b := by
    dsimp [m]
    have hQ_unit : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ.det_pos.ne'
    have hmul : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hQ_unit
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, ← LinearMap.comp_apply,
      ← Matrix.toLin_mul, hmul, Matrix.toLin_one, LinearMap.id_apply]
  have h_center :
      ⟪x - m, Q.toEuclideanLin (x - m)⟫ =
        ⟪x, Q.toEuclideanLin x⟫ - 2 * ⟪x, b⟫ + ⟪b, Q⁻¹.toEuclideanLin b⟫ := by
    rw [quadForm_sub_expand hQ x m, hQm, real_inner_comm m b]
  have h_lhs :
      ∑ i : Fin k, (-⟪x - μ i, (S i)⁻¹.toEuclideanLin (x - μ i)⟫ / 2) * w i =
        -(∑ i : Fin k, w i * ⟪x - μ i, (S i)⁻¹.toEuclideanLin (x - μ i)⟫) / 2 := by
    have h1 : ∀ i : Fin k,
        (-⟪x - μ i, (S i)⁻¹.toEuclideanLin (x - μ i)⟫ / 2) * w i =
          -(w i * ⟪x - μ i, (S i)⁻¹.toEuclideanLin (x - μ i)⟫) / 2 := by
      intro i; ring
    simp_rw [h1, ← Finset.sum_div, Finset.sum_neg_distrib]
  rw [h_lhs, hsum_quad, h_center]
  linarith

private lemma gaussian_weighted_prod_pointwise {d k : ℕ}
    (μ : Fin k → EuclideanSpace ℝ (Fin d)) {S : Fin k → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i, (S i).PosDef) (w : Fin k → ℝ)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ_def : Q = ∑ i : Fin k, w i • (S i)⁻¹)
    (hQ : Q.PosDef) (x : EuclideanSpace ℝ (Fin d)) :
    let b := ∑ i : Fin k, w i • (S i)⁻¹.toEuclideanLin (μ i)
    let c := ∑ i : Fin k, w i * ⟪μ i, (S i)⁻¹.toEuclideanLin (μ i)⟫
    ∏ i : Fin k, (TauCeti.Probability.multivariateGaussianPDFReal (μ i) (S i) x) ^ (w i) =
      ((∏ i : Fin k, (2 * Real.pi) ^ (-(d : ℝ) * w i / 2) * (S i).det ^ (-w i / 2)) *
        Real.exp ((1 / 2 : ℝ) * ⟪b, Q⁻¹.toEuclideanLin b⟫ - (1 / 2 : ℝ) * c)) *
      Real.exp (-⟪x - Q⁻¹.toEuclideanLin b, Q.toEuclideanLin (x - Q⁻¹.toEuclideanLin b)⟫ / 2) := by
  intro b c
  have hfactor : ∀ i : Fin k,
      (TauCeti.Probability.multivariateGaussianPDFReal (μ i) (S i) x) ^ (w i) =
        ((2 * Real.pi) ^ (-(d : ℝ) * w i / 2) * (S i).det ^ (-w i / 2)) *
          Real.exp ((-⟪x - μ i, (S i)⁻¹.toEuclideanLin (x - μ i)⟫ / 2) * w i) := by
    intro i
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def, Fintype.card_fin]
    have hπ : 0 ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
    have hdet : 0 ≤ (S i).det ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg (hS i).det_pos.le _
    rw [Real.mul_rpow (mul_nonneg hπ hdet) (Real.exp_nonneg _),
      Real.mul_rpow hπ hdet, ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul (hS i).det_pos.le, ← Real.exp_mul]
    ring_nf
  simp_rw [hfactor, Finset.prod_mul_distrib, ← Real.exp_sum]
  rw [gaussian_weighted_exponent_complete_square μ hS w hQ_def hQ x, Real.exp_add]
  ring

/-- Integral of a weighted geometric product of `k ≥ 1` multivariate Gaussian densities with
weights `w i ≥ 0`, `∑ i, w i = 1` (Appendix D.1, Proposition D.1, eq. (73), with corrected
inverse precision `Q⁻¹` in the quadratic exponent). -/
theorem integral_prod_rpow_multivariateGaussianPDFReal {d k : ℕ}
    (μ : Fin k → EuclideanSpace ℝ (Fin d)) {S : Fin k → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i, (S i).PosDef) {w : Fin k → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i : Fin k, w i = 1) :
    let Q := ∑ i : Fin k, w i • (S i)⁻¹
    let b := ∑ i : Fin k, w i • (S i)⁻¹.toEuclideanLin (μ i)
    let c := ∑ i : Fin k, w i * ⟪μ i, (S i)⁻¹.toEuclideanLin (μ i)⟫
    Q.PosDef ∧
      ∫ x : EuclideanSpace ℝ (Fin d),
          ∏ i : Fin k,
            (TauCeti.Probability.multivariateGaussianPDFReal (μ i) (S i) x) ^ (w i) =
        (2 * Real.pi) ^ ((d : ℝ) / 2) * Q.det ^ (-(1 : ℝ) / 2) *
          (∏ i : Fin k, (2 * Real.pi) ^ (-(d : ℝ) * w i / 2) * (S i).det ^ (-w i / 2)) *
          Real.exp ((1 / 2 : ℝ) * ⟪b, Q⁻¹.toEuclideanLin b⟫ - (1 / 2 : ℝ) * c) := by
  intro Q b c
  have hQ : Q.PosDef := posDef_weighted_sum_inv hS hw0 hw1
  refine ⟨hQ, ?_⟩
  simp_rw [gaussian_weighted_prod_pointwise μ hS w rfl hQ]
  rw [MeasureTheory.integral_const_mul,
    integral_exp_neg_half_quadForm (Q⁻¹.toEuclideanLin b) hQ]
  ring

private lemma integrable_prod_rpow_multivariateGaussianPDFReal {d k : ℕ}
    (μ : Fin k → EuclideanSpace ℝ (Fin d)) {S : Fin k → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i, (S i).PosDef) {w : Fin k → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i : Fin k, w i = 1) :
    Integrable
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        ∏ i : Fin k, (TauCeti.Probability.multivariateGaussianPDFReal (μ i) (S i) x) ^ (w i))
      volume := by
  set Q := ∑ i : Fin k, w i • (S i)⁻¹
  set b := ∑ i : Fin k, w i • (S i)⁻¹.toEuclideanLin (μ i)
  set c := ∑ i : Fin k, w i * ⟪μ i, (S i)⁻¹.toEuclideanLin (μ i)⟫
  have hQ : Q.PosDef := posDef_weighted_sum_inv hS hw0 hw1
  have hint_gauss := (isPosProbDensity_multivariateGaussianPDFReal (Q⁻¹.toEuclideanLin b) hQ.inv)
    |>.isProbDensity.integrable
  have hQinv : (Q⁻¹)⁻¹ = Q :=
    Matrix.nonsing_inv_nonsing_inv Q (isUnit_iff_ne_zero.mpr hQ.det_pos.ne')
  set A : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) * (Q⁻¹).det ^ (-(1 : ℝ) / 2)
  have hA_ne : A ≠ 0 := (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos hQ.inv.det_pos _)).ne'
  have hint_exp :
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        Real.exp (-⟪x - Q⁻¹.toEuclideanLin b, Q.toEuclideanLin (x - Q⁻¹.toEuclideanLin b)⟫ / 2))
        volume := by
    have h_eq :
        (fun x : EuclideanSpace ℝ (Fin d) ↦
          Real.exp (-⟪x - Q⁻¹.toEuclideanLin b, Q.toEuclideanLin (x - Q⁻¹.toEuclideanLin b)⟫ / 2)) =
        fun x ↦
          A⁻¹ * TauCeti.Probability.multivariateGaussianPDFReal (Q⁻¹.toEuclideanLin b) Q⁻¹ x := by
      ext x
      rw [TauCeti.Probability.multivariateGaussianPDFReal_def, Fintype.card_fin, hQinv]
      change _ = A⁻¹ * (A * _)
      rw [inv_mul_cancel_left₀ hA_ne]
    rw [h_eq]; exact hint_gauss.const_mul A⁻¹
  have h_fn :
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        ∏ i : Fin k, (TauCeti.Probability.multivariateGaussianPDFReal (μ i) (S i) x) ^ (w i)) =
      fun x ↦ ((∏ i : Fin k, (2 * Real.pi) ^ (-(d : ℝ) * w i / 2) * (S i).det ^ (-w i / 2)) *
        Real.exp ((1 / 2 : ℝ) * ⟪b, Q⁻¹.toEuclideanLin b⟫ - (1 / 2 : ℝ) * c)) *
        Real.exp (-⟪x - Q⁻¹.toEuclideanLin b, Q.toEuclideanLin (x - Q⁻¹.toEuclideanLin b)⟫ / 2) :=
    funext fun x ↦ gaussian_weighted_prod_pointwise μ hS w rfl hQ x
  rw [h_fn]
  exact hint_exp.const_mul _

private lemma finset_sum_integrable_gaussian {d : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma integral_finset_sum_gaussian {d : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ i ∈ s, Integrable (f i) volume) :
    ∫ x, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add (hf a (mem_insert_self a s))
      (finset_sum_integrable_gaussian s fun i hi ↦ hf i (mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (mem_insert_of_mem hi)]

/-- Closed-form normalizing constant `Z_{k, 1/n}` for the generalized power mean of `k ≥ 1`
multivariate Gaussian densities at order `r = 1 / n` with `n ≥ 1` (Appendix D.1, Proposition D.1,
eq. (62), with corrected inverse precision `Q_k⁻¹` in the quadratic exponent). -/
theorem gaussian_densityPowerMeanNorm_inv_nat {d k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (μ : Fin k → EuclideanSpace ℝ (Fin d)) {S : Fin k → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i, (S i).PosDef) :
    densityPowerMeanNorm volume ((1 / (n : ℝ) : ℝ) : EReal) hk
        (fun i ↦ TauCeti.Probability.multivariateGaussianPDFReal (μ i) (S i)) =
      (1 / (k : ℝ) ^ n) *
        ∑ α ∈ Finset.piAntidiag Finset.univ n,
          let w : Fin k → ℝ := fun i ↦ (α i : ℝ) / (n : ℝ)
          let Q := ∑ i : Fin k, w i • (S i)⁻¹
          let b := ∑ i : Fin k, w i • (S i)⁻¹.toEuclideanLin (μ i)
          let c := ∑ i : Fin k, w i * ⟪μ i, (S i)⁻¹.toEuclideanLin (μ i)⟫
          (Nat.multinomial Finset.univ α : ℝ) *
            ((2 * Real.pi) ^ ((d : ℝ) / 2) * Q.det ^ (-(1 : ℝ) / 2) *
              (∏ i : Fin k, (2 * Real.pi) ^ (-(d : ℝ) * w i / 2) * (S i).det ^ (-w i / 2)) *
              Real.exp ((1 / 2 : ℝ) * ⟪b, Q⁻¹.toEuclideanLin b⟫ - (1 / 2 : ℝ) * c)) := by
  set p : Fin k → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun i ↦ TauCeti.Probability.multivariateGaussianPDFReal (μ i) (S i)
  have hp_pos : ∀ i x, 0 < p i x :=
    fun i x ↦ TauCeti.Probability.multivariateGaussianPDFReal_pos (hS i).det_pos (μ i) x
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hr_pos : (0 : ℝ) < 1 / (n : ℝ) := one_div_pos.mpr hn_pos
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      densityPowerMean ((1 / (n : ℝ) : ℝ) : EReal) hk p x =
        (1 / (k : ℝ) ^ n) *
          ∑ α ∈ Finset.piAntidiag Finset.univ n,
            (Nat.multinomial Finset.univ α : ℝ) *
              ∏ i : Fin k, (p i x) ^ ((α i : ℝ) / (n : ℝ)) := by
    intro x
    rw [densityPowerMean_apply, Real.powerMean_coe_of_pos_order hr_pos hk,
      one_div_one_div, Real.rpow_natCast, mul_pow, one_div_pow,
      multinomial_expansion n (fun i ↦ (p i x) ^ (1 / (n : ℝ)))]
    congr 1
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hp_pos i x).le, one_div_mul_eq_div]
  rw [densityPowerMeanNorm_def]
  simp_rw [hpt]
  rw [MeasureTheory.integral_const_mul]
  congr 1
  have hint : ∀ α ∈ Finset.piAntidiag Finset.univ n,
      Integrable
        (fun x : EuclideanSpace ℝ (Fin d) ↦
          (Nat.multinomial Finset.univ α : ℝ) * ∏ i : Fin k, (p i x) ^ ((α i : ℝ) / (n : ℝ)))
        volume := by
    intro α hα
    have hw0 : ∀ i : Fin k, 0 ≤ (α i : ℝ) / (n : ℝ) := fun i ↦ by positivity
    have hw1 : ∑ i : Fin k, (α i : ℝ) / (n : ℝ) = 1 := by
      rw [← Finset.sum_div, ← Nat.cast_sum, (Finset.mem_piAntidiag.mp hα).1,
        div_self hn_pos.ne']
    exact (integrable_prod_rpow_multivariateGaussianPDFReal μ hS hw0 hw1).const_mul _
  rw [integral_finset_sum_gaussian _ hint]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hw0 : ∀ i : Fin k, 0 ≤ (α i : ℝ) / (n : ℝ) := fun i ↦ by positivity
  have hw1 : ∑ i : Fin k, (α i : ℝ) / (n : ℝ) = 1 := by
    rw [← Finset.sum_div, ← Nat.cast_sum, (Finset.mem_piAntidiag.mp hα).1,
      div_self hn_pos.ne']
  rw [MeasureTheory.integral_const_mul,
    (integral_prod_rpow_multivariateGaussianPDFReal μ hS hw0 hw1).2]

/-- Closed-form normalizing constant `Z_{k, 0}` for the geometric mean (`r = 0`) of `k ≥ 1`
multivariate Gaussian densities (Appendix D.1, Proposition D.1, eq. (63), with corrected inverse
precision `Q_k⁻¹` in the quadratic exponent). -/
theorem gaussian_densityPowerMeanNorm_zero {d k : ℕ} (hk : 0 < k)
    (μ : Fin k → EuclideanSpace ℝ (Fin d)) {S : Fin k → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i, (S i).PosDef) :
    densityPowerMeanNorm volume 0 hk
        (fun i ↦ TauCeti.Probability.multivariateGaussianPDFReal (μ i) (S i)) =
      let w : Fin k → ℝ := fun _ ↦ 1 / (k : ℝ)
      let Q := ∑ i : Fin k, w i • (S i)⁻¹
      let b := ∑ i : Fin k, w i • (S i)⁻¹.toEuclideanLin (μ i)
      let c := ∑ i : Fin k, w i * ⟪μ i, (S i)⁻¹.toEuclideanLin (μ i)⟫
      (2 * Real.pi) ^ ((d : ℝ) / 2) * Q.det ^ (-(1 : ℝ) / 2) *
        (∏ i : Fin k, (2 * Real.pi) ^ (-(d : ℝ) * w i / 2) * (S i).det ^ (-w i / 2)) *
        Real.exp ((1 / 2 : ℝ) * ⟪b, Q⁻¹.toEuclideanLin b⟫ - (1 / 2 : ℝ) * c) := by
  set p : Fin k → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun i ↦ TauCeti.Probability.multivariateGaussianPDFReal (μ i) (S i)
  have hp_pos : ∀ i x, 0 < p i x :=
    fun i x ↦ TauCeti.Probability.multivariateGaussianPDFReal_pos (hS i).det_pos (μ i) x
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hw0 : ∀ _ : Fin k, (0 : ℝ) ≤ 1 / (k : ℝ) := fun _ ↦ by positivity
  have hw1 : ∑ _ : Fin k, (1 / (k : ℝ)) = 1 := by
    simp [hk_pos.ne']
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      densityPowerMean 0 hk p x = ∏ i : Fin k, (p i x) ^ (1 / (k : ℝ)) := by
    intro x
    rw [densityPowerMean_apply, Real.powerMean_zero]
    have hprod_rpow : ∀ s : Finset (Fin k),
        (∏ i ∈ s, p i x) ^ (1 / (k : ℝ)) = ∏ i ∈ s, (p i x) ^ (1 / (k : ℝ)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha,
          Real.mul_rpow (hp_pos a x).le (Finset.prod_nonneg fun i _ ↦ (hp_pos i x).le), ih]
    exact hprod_rpow Finset.univ
  rw [densityPowerMeanNorm_def]
  simp_rw [hpt]
  exact (integral_prod_rpow_multivariateGaussianPDFReal μ hS hw0 hw1).2

private lemma two_gaussian_norm_pos_and_le_one {d : ℕ}
    {p : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : ∀ i, IsPosProbDensity volume (p i)) {r : EReal} (hr : r ≤ 1) :
    0 < densityPowerMeanNorm volume r (by decide) p ∧
      densityPowerMeanNorm volume r (by decide) p ≤ 1 := by
  have h0 := (hp 0).isProbDensity
  have h1 := (hp 1).isProbDensity
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (1 / 2 : ℝ) * (p 0 x + p 1 x)
  have hpt_le : ∀ x, densityPowerMean r (by decide) p x ≤ g x := fun x ↦ by
    rw [densityPowerMean_apply]
    refine (powerMean_le_powerMean hr (by decide) fun i ↦ (hp i).pos x).trans_eq ?_
    simp [Real.powerMean_one, Fin.sum_univ_two, g]
  have hg_int : Integrable g volume := (h0.integrable.add h1.integrable).const_mul _
  have hf_int : Integrable (densityPowerMean r (by decide) p) volume :=
    hg_int.mono' (measurable_densityPowerMean r (by decide) fun i ↦
      (hp i).isProbDensity.measurable).aestronglyMeasurable (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (densityPowerMean_nonneg r (by decide)
          (fun i y ↦ (hp i).isProbDensity.nonneg y) x)]
        exact hpt_le x)
  refine ⟨?_, ?_⟩
  · rw [densityPowerMeanNorm_def, integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall
      fun x ↦ densityPowerMean_nonneg r (by decide) (fun i y ↦ (hp i).isProbDensity.nonneg y) x)
      hf_int]
    have hsupp : Function.support (densityPowerMean r (by decide) p) = Set.univ := by
      ext x; simp only [Function.mem_support, Set.mem_univ, iff_true]
      exact (densityPowerMean_pos r (by decide) (fun i y ↦ (hp i).pos y) x).ne'
    rw [hsupp]
    exact pos_iff_ne_zero.mpr (Measure.measure_univ_ne_zero.mpr h0.measure_ne_zero)
  · rw [densityPowerMeanNorm_def]
    refine (MeasureTheory.integral_mono hf_int hg_int hpt_le).trans_eq ?_
    simp only [g, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_add h0.integrable h1.integrable,
      h0.integral_eq_one, h1.integral_eq_one]
    norm_num

/-- Unconditional non-degenerate multi-component Gaussian witness (`d = 2`, `k = 2`, `n = 2`)
with distinct means `μ₀ = 0`, `μ₁ = e₀` and distinct positive-definite covariances
`S₀ = I₂`, `S₁ = 2 • I₂`, inhabiting the hypotheses and normalization bounds of
`gaussian_densityPowerMeanNorm_inv_nat` and `gaussian_densityPowerMeanNorm_zero`. -/
theorem gaussian_densityPowerMeanNorm_nondegenerate_witness :
    let μ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, EuclideanSpace.single 0 (1 : ℝ)]
    let S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      ![(1 : Matrix (Fin 2) (Fin 2) ℝ), (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)]
    let p : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun i ↦ TauCeti.Probability.multivariateGaussianPDFReal (μ i) (S i)
    μ 0 ≠ μ 1 ∧ S 0 ≠ S 1 ∧ (∀ i, (S i).PosDef) ∧
      (∀ i, IsPosProbDensity volume (p i)) ∧
      (∑ i : Fin 2, (1 / 2 : ℝ) • (S i)⁻¹).PosDef ∧
      (0 < densityPowerMeanNorm volume ((1 / (2 : ℝ) : ℝ) : EReal) (by decide) p ∧
        densityPowerMeanNorm volume ((1 / (2 : ℝ) : ℝ) : EReal) (by decide) p ≤ 1) ∧
      (0 < densityPowerMeanNorm volume 0 (by decide) p ∧
        densityPowerMeanNorm volume 0 (by decide) p ≤ 1) := by
  intro μ S p
  have hS : ∀ i : Fin 2, (S i).PosDef := fun i ↦ by
    fin_cases i
    · simpa [S] using Matrix.PosDef.one (n := Fin 2) (R := ℝ)
    · simpa [S] using (Matrix.PosDef.one (n := Fin 2) (R := ℝ)).smul (by norm_num : (0 : ℝ) < 2)
  have hp : ∀ i : Fin 2, IsPosProbDensity volume (p i) :=
    fun i ↦ isPosProbDensity_multivariateGaussianPDFReal (μ i) (hS i)
  exact ⟨fun h ↦ by have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [μ] at h0,
    fun h ↦ by have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h; simp [S] at h00,
    hS, hp, posDef_weighted_sum_inv hS (fun _ ↦ by norm_num) (by norm_num),
    two_gaussian_norm_pos_and_le_one hp (EReal.coe_le_coe (by norm_num)),
    two_gaussian_norm_pos_and_le_one hp (EReal.coe_le_coe zero_le_one)⟩

end GaussianPowerMean

section BinomialSeries

/-- Convergent complex binomial series expansion `((a + b : ℝ) : ℂ) ^ α =
∑' i, Ring.choose α i * (a : ℂ) ^ i * (b : ℂ) ^ (α - i)` for `|a| < |b|` and arbitrary complex
exponent `α : ℂ`, without sign restriction on `b` (Appendix D.2, Lemma D.2, eqs. (74)–(75)). -/
theorem complex_binomial_tsum {a b : ℝ} (hab : |a| < |b|) (α : ℂ) :
    ((a + b : ℝ) : ℂ) ^ α =
      ∑' i : ℕ, Ring.choose α i * (a : ℂ) ^ i * (b : ℂ) ^ (α - (i : ℂ)) := by
  have hb_abs : 0 < |b| := lt_of_le_of_lt (abs_nonneg a) hab
  have hb_ne : b ≠ 0 := abs_pos.mp hb_abs
  have hb_c : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb_ne
  set t : ℝ := a / b
  have ht_abs : |t| < 1 := by rw [abs_div]; exact (div_lt_one hb_abs).mpr hab
  have ht_ball : (t : ℂ) ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      ENNReal.ofReal_lt_one]
    exact ht_abs
  have hseries := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := α)).hasSum_sub ht_ball
  simp only [sub_zero, binomialSeries_apply, List.prod_ofFn, Finset.prod_const,
    Finset.card_fin, smul_eq_mul] at hseries
  have hmul := hseries.mul_left ((b : ℂ) ^ α)
  have ht1 : 0 < 1 + t := by linarith [(abs_lt.mp ht_abs).1]
  have ht1_c : ((1 + t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht1.ne'
  have hlog : Complex.log ((b : ℂ) * ((1 + t : ℝ) : ℂ)) =
      Complex.log (b : ℂ) + Complex.log ((1 + t : ℝ) : ℂ) :=
    (Complex.log_mul_eq_add_log_iff hb_c ht1_c).mpr
      (by rw [Complex.arg_ofReal_of_nonneg ht1.le, add_zero]; exact Complex.arg_mem_Ioc (b : ℂ))
  have hbase : (b : ℂ) ^ α * (1 + (t : ℂ)) ^ α = ((a + b : ℝ) : ℂ) ^ α := by
    have h1t : (1 + (t : ℂ)) = ((1 + t : ℝ) : ℂ) := by push_cast; rfl
    have hab_eq : ((a + b : ℝ) : ℂ) = (b : ℂ) * ((1 + t : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]; congr 1
      rw [mul_add, mul_one, mul_div_cancel₀ _ hb_ne, add_comm]
    rw [h1t, hab_eq, Complex.cpow_def_of_ne_zero (mul_ne_zero hb_c ht1_c), hlog, add_mul,
      Complex.exp_add, ← Complex.cpow_def_of_ne_zero hb_c, ← Complex.cpow_def_of_ne_zero ht1_c]
  have hterm :
      (fun i : ℕ ↦ (b : ℂ) ^ α * (Ring.choose α i * (t : ℂ) ^ i)) =
        fun i : ℕ ↦ Ring.choose α i * (a : ℂ) ^ i * (b : ℂ) ^ (α - (i : ℂ)) := by
    ext i; dsimp [t]; push_cast
    rw [div_pow, Complex.cpow_sub _ _ hb_c, Complex.cpow_natCast]; ring
  rw [hbase, hterm] at hmul
  exact hmul.tsum_eq.symm

/-- Convergent real binomial series expansion `(a + b) ^ α = ∑' i, Ring.choose α i * a ^ i *
b ^ (α - i)` for `0 < b`, `|a| < b`, and arbitrary real exponent `α : ℝ` (Appendix D.2,
Lemma D.2, eqs. (74)–(75)). -/
theorem real_binomial_tsum {a b : ℝ} (hb : 0 < b) (hab : |a| < b) (α : ℝ) :
    (a + b) ^ α = ∑' i : ℕ, Ring.choose α i * a ^ i * b ^ (α - i) := by
  set t : ℝ := a / b
  have ht_abs : |t| < 1 := by rw [abs_div, abs_of_pos hb]; exact (div_lt_one hb).mpr hab
  have ht_ball : t ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_lt_one.mpr ht_abs
  have hseries := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := α)).hasSum_sub ht_ball
  simp only [sub_zero, binomialSeries_apply, List.prod_ofFn, Finset.prod_const,
    Finset.card_fin, smul_eq_mul] at hseries
  have hmul := hseries.mul_left (b ^ α)
  have hbase : b ^ α * (1 + t) ^ α = (a + b) ^ α := by
    have ht1 : 0 < 1 + t := by linarith [(abs_lt.mp ht_abs).1]
    rw [← Real.mul_rpow hb.le ht1.le]; congr 1
    rw [mul_add, mul_one, mul_div_cancel₀ _ hb.ne', add_comm]
  have hterm :
      (fun i : ℕ ↦ b ^ α * (Ring.choose α i * t ^ i)) =
        fun i : ℕ ↦ Ring.choose α i * a ^ i * b ^ (α - i) := by
    ext i; dsimp [t]
    rw [div_pow, ← Real.rpow_natCast b i, Real.rpow_sub hb]; ring
  rw [hbase, hterm] at hmul
  exact hmul.tsum_eq.symm

private lemma densityPowerMean_two_comm {X : Type*} {r : ℝ} (hr : r ≠ 0)
    {p₁ p₂ : X → ℝ} {x : X} (hp₁ : 0 < p₁ x) (hp₂ : 0 < p₂ x) :
    densityPowerMean (r : EReal) (by decide) ![p₁, p₂] x =
      densityPowerMean (r : EReal) (by decide) ![p₂, p₁] x := by
  rw [densityPowerMean_apply, densityPowerMean_apply,
    Real.powerMean_coe_ne_zero hr (by decide), Real.powerMean_coe_ne_zero hr (by decide)]
  have h1 : ¬ (r < 0 ∧ ∃ i : Fin 2, ![p₁, p₂] i x ≤ 0) := by
    rintro ⟨_, i, hi⟩; fin_cases i <;> [exact hp₁.not_ge hi; exact hp₂.not_ge hi]
  have h2 : ¬ (r < 0 ∧ ∃ i : Fin 2, ![p₂, p₁] i x ≤ 0) := by
    rintro ⟨_, i, hi⟩; fin_cases i <;> [exact hp₂.not_ge hi; exact hp₁.not_ge hi]
  rw [ite_eq_right_iff.mpr fun h ↦ False.elim (h1 h),
    ite_eq_right_iff.mpr fun h ↦ False.elim (h2 h)]
  simp [Fin.sum_univ_two, add_comm]

/-- Pointwise binomial-series expansion of `densityPowerMean` for `k = 2` and `r ≠ 0` on the
region `(p₁ x) ^ r < (p₂ x) ^ r` (Appendix D.2, eqs. (74)–(75), L1091–1096). -/
theorem densityPowerMean_two_eq_tsum_of_rpow_lt {X : Type*} {r : ℝ} (hr : r ≠ 0)
    {p₁ p₂ : X → ℝ} {x : X} (hp₁ : 0 < p₁ x) (hp₂ : 0 < p₂ x)
    (hlt : (p₁ x) ^ r < (p₂ x) ^ r) :
    densityPowerMean (r : EReal) (by decide) ![p₁, p₂] x =
      (1 / 2 : ℝ) ^ (1 / r) *
        ∑' i : ℕ, Ring.choose (1 / r) i * ((p₁ x) ^ r) ^ i * ((p₂ x) ^ r) ^ (1 / r - i) := by
  rw [densityPowerMean_apply, Real.powerMean_coe_ne_zero hr (by decide)]
  have hnot : ¬ (r < 0 ∧ ∃ i : Fin 2, ![p₁, p₂] i x ≤ 0) := by
    rintro ⟨_, i, hi⟩; fin_cases i <;> [exact hp₁.not_ge hi; exact hp₂.not_ge hi]
  rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h), Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hp1_r : 0 < (p₁ x) ^ r := Real.rpow_pos_of_pos hp₁ r
  have hp2_r : 0 < (p₂ x) ^ r := Real.rpow_pos_of_pos hp₂ r
  rw [Real.mul_rpow (by norm_num) (add_pos hp1_r hp2_r).le]
  congr 1
  exact real_binomial_tsum hp2_r (by rwa [abs_of_pos hp1_r]) (1 / r)

/-- Pointwise binomial-series expansion of `densityPowerMean` for `k = 2` and `r ≠ 0` on the
symmetric region `(p₂ x) ^ r < (p₁ x) ^ r` (Appendix D.2, eqs. (74)–(75), L1091–1096). -/
theorem densityPowerMean_two_eq_tsum_of_rpow_gt {X : Type*} {r : ℝ} (hr : r ≠ 0)
    {p₁ p₂ : X → ℝ} {x : X} (hp₁ : 0 < p₁ x) (hp₂ : 0 < p₂ x)
    (hgt : (p₂ x) ^ r < (p₁ x) ^ r) :
    densityPowerMean (r : EReal) (by decide) ![p₁, p₂] x =
      (1 / 2 : ℝ) ^ (1 / r) *
        ∑' i : ℕ, Ring.choose (1 / r) i * ((p₂ x) ^ r) ^ i * ((p₁ x) ^ r) ^ (1 / r - i) := by
  rw [densityPowerMean_two_comm hr hp₁ hp₂]
  exact densityPowerMean_two_eq_tsum_of_rpow_lt hr hp₂ hp₁ hgt

/-- Two-region binomial-series expansion of `densityPowerMean` for `k = 2` and `r ≠ 0` on the
density-ordered region `p₁ x < p₂ x` (Appendix D.2, eqs. (74)–(75), L1091–1096). -/
theorem densityPowerMean_two_eq_tsum_of_lt {X : Type*} {r : ℝ} {p₁ p₂ : X → ℝ} {x : X}
    (hp₁ : 0 < p₁ x) (hp₂ : 0 < p₂ x) (hlt : p₁ x < p₂ x) :
    (0 < r →
      densityPowerMean (r : EReal) (by decide) ![p₁, p₂] x =
        (1 / 2 : ℝ) ^ (1 / r) *
          ∑' i : ℕ, Ring.choose (1 / r) i * ((p₁ x) ^ r) ^ i * ((p₂ x) ^ r) ^ (1 / r - i)) ∧
    (r < 0 →
      densityPowerMean (r : EReal) (by decide) ![p₁, p₂] x =
        (1 / 2 : ℝ) ^ (1 / r) *
          ∑' i : ℕ, Ring.choose (1 / r) i * ((p₂ x) ^ r) ^ i * ((p₁ x) ^ r) ^ (1 / r - i)) :=
  ⟨fun hr ↦
      densityPowerMean_two_eq_tsum_of_rpow_lt hr.ne' hp₁ hp₂ (Real.rpow_lt_rpow hp₁.le hlt hr),
   fun hr ↦
      densityPowerMean_two_eq_tsum_of_rpow_gt hr.ne hp₁ hp₂ (Real.rpow_lt_rpow_of_neg hp₁ hlt hr)⟩

/-- Two-region binomial-series expansion of `densityPowerMean` for `k = 2` and `r ≠ 0` on the
density-ordered region `p₂ x < p₁ x` (Appendix D.2, eqs. (74)–(75), L1091–1096). -/
theorem densityPowerMean_two_eq_tsum_of_gt {X : Type*} {r : ℝ} {p₁ p₂ : X → ℝ} {x : X}
    (hp₁ : 0 < p₁ x) (hp₂ : 0 < p₂ x) (hgt : p₂ x < p₁ x) :
    (0 < r →
      densityPowerMean (r : EReal) (by decide) ![p₁, p₂] x =
        (1 / 2 : ℝ) ^ (1 / r) *
          ∑' i : ℕ, Ring.choose (1 / r) i * ((p₂ x) ^ r) ^ i * ((p₁ x) ^ r) ^ (1 / r - i)) ∧
    (r < 0 →
      densityPowerMean (r : EReal) (by decide) ![p₁, p₂] x =
        (1 / 2 : ℝ) ^ (1 / r) *
          ∑' i : ℕ, Ring.choose (1 / r) i * ((p₁ x) ^ r) ^ i * ((p₂ x) ^ r) ^ (1 / r - i)) :=
  ⟨fun hr ↦
      (densityPowerMean_two_comm hr.ne' hp₁ hp₂).trans
        ((densityPowerMean_two_eq_tsum_of_lt hp₂ hp₁ hgt).1 hr),
   fun hr ↦
      (densityPowerMean_two_comm hr.ne hp₁ hp₂).trans
        ((densityPowerMean_two_eq_tsum_of_lt hp₂ hp₁ hgt).2 hr)⟩

end BinomialSeries

end Papers.arxiv_2603_04204
