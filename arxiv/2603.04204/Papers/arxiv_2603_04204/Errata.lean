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

public import Papers.arxiv_2603_04204.GaussianIntegrals

/-!
# Formalization Notes & Counterexamples for Proposition D.1 (`arXiv:2603.04204v1`)

This module provides concrete, compiling counterexamples verifying the typographical discrepancy in
Appendix D.1, Proposition D.1 (`\label{proposition: z for 1 over n}`,
`uai2026-template.tex:998-1037` and `1058-1067`, eqs. (62)–(63) and (71)–(73)) of
`uai2026-template.tex` (`arXiv:2603.04204v1`), where the quadratic
form in the exponential factor is printed with the middle matrix `Q_k = ∑ w_i Σ_i⁻¹` rather than
its inverse `Q_k⁻¹ = (∑ w_i Σ_i⁻¹)⁻¹`.

## Main declarations

- `printedGaussianNormFormula`: the literal printed expression from Proposition D.1 (eq. (62))
  for `r = 1 / n` (`n ≥ 1`) with un-inverted middle factor `Q` in place of `Q⁻¹`.
- `proposition_c1_uninverted_precision_counterexample`: for `d = 1`, `k = 1`, `n = 1` (`r = 1`),
  mean `μ₀ = (1)`, and positive-definite covariance `Σ₀ = (2)`, the true normalizing constant
  equals `Z_{1,1} = 1`, whereas `printedGaussianNormFormula` evaluates to `exp (-3 / 16) ≠ 1`.
- `printedGaussianNormFormulaZero`: the literal printed expression from Proposition D.1 (eq. (63))
  for `r = 0` with un-inverted middle factor `Q` in place of `Q⁻¹`.
- `proposition_c1_zero_uninverted_precision_counterexample`: for `d = 1`, `k = 1`, `r = 0`,
  mean `μ₀ = (1)`, and positive-definite covariance `Σ₀ = (2)`, the true normalizing constant
  equals `Z_{1,0} = 1`, whereas `printedGaussianNormFormulaZero` evaluates to `exp (-3 / 16) ≠ 1`.

Note: the `proposition_c1_*` declaration names (and `PropositionC1Erratum` section name) are
retained from an earlier appendix numbering of Proposition D.1.

## Source correspondence

From `uai2026-template.tex` (`arXiv:2603.04204v1`):

- Appendix D.1, Proposition D.1 (`\label{proposition: z for 1 over n}`, eqs. (62)–(63), (71)–(73)):
  `printedGaussianNormFormula`, `proposition_c1_uninverted_precision_counterexample`,
  `printedGaussianNormFormulaZero`, `proposition_c1_zero_uninverted_precision_counterexample`.

## Formalization notes

See `Papers/arxiv_2603_04204/README.md` (`## Formalization Notes`) for full details.
-/

public section

open Finset MeasureTheory PaperLib
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2603_04204

section PropositionC1Erratum

private lemma counterexampleS_posDef :
    ∀ i : Fin 1, ((fun _ : Fin 1 ↦ (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) i).PosDef :=
  fun _ ↦ by simpa using (Matrix.PosDef.one (n := Fin 1) (R := ℝ)).smul (by norm_num : (0 : ℝ) < 2)

private lemma counterexampleS0_inv :
    ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_one]; norm_num

private lemma counterexampleS0_det :
    ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det = 2 := by
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one]; norm_num

private lemma counterexampleS0_inv_det :
    ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹.det = 1 / 2 := by
  rw [counterexampleS0_inv, Matrix.det_smul, Fintype.card_fin, Matrix.det_one]; norm_num

private lemma counterexampleS0_inv_toEuclideanLin (a : ℝ) :
    ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹.toEuclideanLin
        (EuclideanSpace.single 0 a) =
      EuclideanSpace.single 0 (a / 2) := by
  rw [counterexampleS0_inv, map_smul, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.toLin_one]
  ext j; fin_cases j; simp; ring

private lemma counterexample_inner_single (a b : ℝ) :
    ⟪EuclideanSpace.single (0 : Fin 1) a, EuclideanSpace.single (0 : Fin 1) b⟫ = a * b := by
  rw [EuclideanSpace.inner_single_left]; simp

private lemma counterexample_printed_core :
    let μ : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 (1 : ℝ)
    let S : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ :=
      fun _ ↦ (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (2 * Real.pi) ^ ((1 : ℝ) / 2) * (∑ i : Fin 1, (1 : ℝ) • (S i)⁻¹).det ^ (-(1 : ℝ) / 2) *
      (∏ i : Fin 1, (2 * Real.pi) ^ (-(1 : ℝ) * 1 / 2) * (S i).det ^ (-(1 : ℝ) / 2)) *
      Real.exp
        ((1 / 2 : ℝ) * ⟪∑ i : Fin 1, (1 : ℝ) • (S i)⁻¹.toEuclideanLin (μ i),
          (∑ i : Fin 1, (1 : ℝ) • (S i)⁻¹).toEuclideanLin
            (∑ i : Fin 1, (1 : ℝ) • (S i)⁻¹.toEuclideanLin (μ i))⟫ -
         (1 / 2 : ℝ) * ∑ i : Fin 1, (1 : ℝ) * ⟪μ i, (S i)⁻¹.toEuclideanLin (μ i)⟫) =
      Real.exp (-(3 / 16 : ℝ)) := by
  intro μ S
  have hQ_det : (∑ i : Fin 1, (1 : ℝ) • (S i)⁻¹).det = 1 / 2 := by
    dsimp [S]; rw [Fin.sum_univ_one, one_smul, counterexampleS0_inv_det]
  have hb : (∑ i : Fin 1, (1 : ℝ) • (S i)⁻¹.toEuclideanLin (μ i)) =
      EuclideanSpace.single 0 (1 / 2 : ℝ) := by
    dsimp [S, μ]; rw [Fin.sum_univ_one, one_smul, counterexampleS0_inv_toEuclideanLin]
  have hQb : (∑ i : Fin 1, (1 : ℝ) • (S i)⁻¹).toEuclideanLin
      (EuclideanSpace.single 0 (1 / 2 : ℝ)) = EuclideanSpace.single 0 (1 / 4 : ℝ) := by
    dsimp [S]; rw [Fin.sum_univ_one, one_smul, counterexampleS0_inv_toEuclideanLin]; norm_num
  have hc : (∑ i : Fin 1, (1 : ℝ) * ⟪μ i, (S i)⁻¹.toEuclideanLin (μ i)⟫) = 1 / 2 := by
    dsimp [S, μ]
    rw [Fin.sum_univ_one, one_mul, counterexampleS0_inv_toEuclideanLin, counterexample_inner_single]
    norm_num
  rw [hQ_det, hb, hQb, hc, Fin.prod_univ_one]
  dsimp only [S]
  rw [counterexampleS0_det, counterexample_inner_single]
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hdet_prod : ((1 / 2 : ℝ)) ^ (-(1 : ℝ) / 2) * (2 : ℝ) ^ (-(1 : ℝ) / 2) = 1 := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  have hpi_prod : (2 * Real.pi) ^ ((1 : ℝ) / 2) * (2 * Real.pi) ^ (-(1 : ℝ) * 1 / 2) = 1 := by
    rw [← Real.rpow_add h2pi_pos]; norm_num
  calc (2 * Real.pi) ^ ((1 : ℝ) / 2) * (1 / 2 : ℝ) ^ (-(1 : ℝ) / 2) *
        ((2 * Real.pi) ^ (-(1 : ℝ) * 1 / 2) * (2 : ℝ) ^ (-(1 : ℝ) / 2)) *
        Real.exp ((1 / 2 : ℝ) * ((1 / 2 : ℝ) * (1 / 4 : ℝ)) - (1 / 2 : ℝ) * (1 / 2 : ℝ))
      = ((2 * Real.pi) ^ ((1 : ℝ) / 2) * (2 * Real.pi) ^ (-(1 : ℝ) * 1 / 2)) *
          ((1 / 2 : ℝ) ^ (-(1 : ℝ) / 2) * (2 : ℝ) ^ (-(1 : ℝ) / 2)) *
          Real.exp (-(3 / 16 : ℝ)) := by ring_nf
    _ = Real.exp (-(3 / 16 : ℝ)) := by rw [hpi_prod, hdet_prod, one_mul, one_mul]

private lemma exp_neg_three_sixteenths_ne_one : Real.exp (-(3 / 16 : ℝ)) ≠ 1 := by
  intro h
  have hlog := congrArg Real.log h
  rw [Real.log_exp, Real.log_one] at hlog; norm_num at hlog

/-- Literal printed expression for the normalizing constant `Z_{k, 1/n}` in Proposition D.1
(eq. (62)) of `arXiv:2603.04204v1`, where the middle factor in the quadratic exponent is printed
as `Q = ∑ w_i S_i⁻¹` instead of `Q⁻¹`. -/
noncomputable def printedGaussianNormFormula {d k : ℕ} (n : ℕ)
    (μ : Fin k → EuclideanSpace ℝ (Fin d)) (S : Fin k → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (1 / (k : ℝ) ^ n) *
    ∑ α ∈ Finset.piAntidiag Finset.univ n,
      let w : Fin k → ℝ := fun i ↦ (α i : ℝ) / (n : ℝ)
      let Q := ∑ i : Fin k, w i • (S i)⁻¹
      let b := ∑ i : Fin k, w i • (S i)⁻¹.toEuclideanLin (μ i)
      let c := ∑ i : Fin k, w i * ⟪μ i, (S i)⁻¹.toEuclideanLin (μ i)⟫
      (Nat.multinomial Finset.univ α : ℝ) *
        ((2 * Real.pi) ^ ((d : ℝ) / 2) * Q.det ^ (-(1 : ℝ) / 2) *
          (∏ i : Fin k, (2 * Real.pi) ^ (-(d : ℝ) * w i / 2) * (S i).det ^ (-w i / 2)) *
          Real.exp ((1 / 2 : ℝ) * ⟪b, Q.toEuclideanLin b⟫ - (1 / 2 : ℝ) * c))

/-- Concrete 1D single-component Gaussian counterexample (`d = 1`, `k = 1`, `n = 1`, `μ₀ = (1)`,
`S₀ = (2)`) demonstrating that `printedGaussianNormFormula` evaluates to `exp (-3 / 16) ≠ 1`,
whereas the true normalizing constant `Z_{1,1}` and the corrected formula
`gaussian_densityPowerMeanNorm_inv_nat` equal `1`. -/
theorem proposition_c1_uninverted_precision_counterexample :
    let μ : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 (1 : ℝ)
    let S : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (∀ i, (S i).PosDef) ∧
      (∀ i, IsPosProbDensity volume
        (TauCeti.Probability.multivariateGaussianPDFReal (μ i) (S i))) ∧
      densityPowerMeanNorm volume ((1 / (1 : ℝ) : ℝ) : EReal) (by decide)
        (fun i ↦ TauCeti.Probability.multivariateGaussianPDFReal (μ i) (S i)) = 1 ∧
      printedGaussianNormFormula 1 μ S = Real.exp (-(3 / 16 : ℝ)) ∧
      printedGaussianNormFormula 1 μ S ≠
        densityPowerMeanNorm volume ((1 / (1 : ℝ) : ℝ) : EReal) (by decide)
          (fun i ↦ TauCeti.Probability.multivariateGaussianPDFReal (μ i) (S i)) := by
  intro μ S
  have hp : ∀ i : Fin 1, IsPosProbDensity volume
      (TauCeti.Probability.multivariateGaussianPDFReal (μ i) (S i)) :=
    fun i ↦ isPosProbDensity_multivariateGaussianPDFReal (μ i) (counterexampleS_posDef i)
  have hZ_true :
      densityPowerMeanNorm volume ((1 / (1 : ℝ) : ℝ) : EReal) (by decide)
        (fun i ↦ TauCeti.Probability.multivariateGaussianPDFReal (μ i) (S i)) = 1 := by
    have h1 : ((1 / (1 : ℝ) : ℝ) : EReal) = (1 : EReal) := by norm_num
    rw [h1, densityPowerMeanNorm_def]
    simp_rw [densityPowerMean_apply, Real.powerMean_one, Fin.sum_univ_one]
    simp only [Nat.cast_one, div_self one_ne_zero, one_mul]
    exact (hp 0).isProbDensity.integral_eq_one
  have hprinted : printedGaussianNormFormula 1 μ S = Real.exp (-(3 / 16 : ℝ)) := by
    unfold printedGaussianNormFormula
    have huniv1 : (Finset.univ : Finset (Fin 1)) = {0} := Finset.univ_unique
    have hanti : Finset.piAntidiag (Finset.univ : Finset (Fin 1)) 1 = {fun _ : Fin 1 ↦ 1} := by
      ext α
      simp only [Finset.mem_piAntidiag, huniv1, Finset.sum_singleton, Finset.mem_singleton]
      refine ⟨fun h ↦ funext fun i ↦ by fin_cases i; exact h.1, fun h ↦ ?_⟩
      subst h
      simp
    have hmult : Nat.multinomial (Finset.univ : Finset (Fin 1)) (fun _ : Fin 1 ↦ 1) = 1 := by
      have h := Nat.multinomial_spec ({0} : Finset (Fin 1)) (fun _ : Fin 1 ↦ 1)
      simp only [Finset.prod_singleton, Finset.sum_singleton, Nat.factorial_one, one_mul] at h
      rwa [huniv1]
    rw [hanti, Finset.sum_singleton, hmult]
    dsimp only
    simp only [Nat.cast_one, pow_one, div_self one_ne_zero]
    rw [one_mul, one_mul]
    exact counterexample_printed_core
  refine ⟨counterexampleS_posDef, hp, hZ_true, hprinted, ?_⟩
  rw [hprinted, hZ_true]
  exact exp_neg_three_sixteenths_ne_one

/-- Literal printed expression for the normalizing constant `Z_{k, 0}` in Proposition D.1
(eq. (63)) of `arXiv:2603.04204v1`, where the middle factor in the quadratic exponent is printed
as `Q = ∑ w_i S_i⁻¹` instead of `Q⁻¹`. -/
noncomputable def printedGaussianNormFormulaZero {d k : ℕ}
    (μ : Fin k → EuclideanSpace ℝ (Fin d)) (S : Fin k → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  let w : Fin k → ℝ := fun _ ↦ 1 / (k : ℝ)
  let Q := ∑ i : Fin k, w i • (S i)⁻¹
  let b := ∑ i : Fin k, w i • (S i)⁻¹.toEuclideanLin (μ i)
  let c := ∑ i : Fin k, w i * ⟪μ i, (S i)⁻¹.toEuclideanLin (μ i)⟫
  (2 * Real.pi) ^ ((d : ℝ) / 2) * Q.det ^ (-(1 : ℝ) / 2) *
    (∏ i : Fin k, (2 * Real.pi) ^ (-(d : ℝ) * w i / 2) * (S i).det ^ (-w i / 2)) *
    Real.exp ((1 / 2 : ℝ) * ⟪b, Q.toEuclideanLin b⟫ - (1 / 2 : ℝ) * c)

/-- Concrete 1D single-component Gaussian counterexample (`d = 1`, `k = 1`, `r = 0`, `μ₀ = (1)`,
`S₀ = (2)`) demonstrating that `printedGaussianNormFormulaZero` evaluates to `exp (-3 / 16) ≠ 1`,
whereas the true normalizing constant `Z_{1,0}` and the corrected formula
`gaussian_densityPowerMeanNorm_zero` equal `1`. -/
theorem proposition_c1_zero_uninverted_precision_counterexample :
    let μ : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 (1 : ℝ)
    let S : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (∀ i, (S i).PosDef) ∧
      (∀ i, IsPosProbDensity volume
        (TauCeti.Probability.multivariateGaussianPDFReal (μ i) (S i))) ∧
      densityPowerMeanNorm volume 0 (by decide)
        (fun i ↦ TauCeti.Probability.multivariateGaussianPDFReal (μ i) (S i)) = 1 ∧
      printedGaussianNormFormulaZero μ S = Real.exp (-(3 / 16 : ℝ)) ∧
      printedGaussianNormFormulaZero μ S ≠
        densityPowerMeanNorm volume 0 (by decide)
          (fun i ↦ TauCeti.Probability.multivariateGaussianPDFReal (μ i) (S i)) := by
  intro μ S
  have hp : ∀ i : Fin 1, IsPosProbDensity volume
      (TauCeti.Probability.multivariateGaussianPDFReal (μ i) (S i)) :=
    fun i ↦ isPosProbDensity_multivariateGaussianPDFReal (μ i) (counterexampleS_posDef i)
  have hZ_true :
      densityPowerMeanNorm volume 0 (by decide)
        (fun i ↦ TauCeti.Probability.multivariateGaussianPDFReal (μ i) (S i)) = 1 := by
    rw [densityPowerMeanNorm_def]
    simp_rw [densityPowerMean_apply, Real.powerMean_zero, Fin.prod_univ_one]
    simp only [Nat.cast_one, div_one, Real.rpow_one]
    exact (hp 0).isProbDensity.integral_eq_one
  have hprinted : printedGaussianNormFormulaZero μ S = Real.exp (-(3 / 16 : ℝ)) := by
    unfold printedGaussianNormFormulaZero
    dsimp only
    simp only [Nat.cast_one, div_one]
    exact counterexample_printed_core
  refine ⟨counterexampleS_posDef, hp, hZ_true, hprinted, ?_⟩
  rw [hprinted, hZ_true]
  exact exp_neg_three_sixteenths_ne_one

end PropositionC1Erratum

end Papers.arxiv_2603_04204
