module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vedang M. Deshpande, Raktim Bhattacharya,
   "On Improved Statistical Accuracy of Low-Order Polynomial Chaos Approximations",
   arXiv:2606.07912 (v1), https://arxiv.org/abs/2606.07912. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_07912.LegendreBenchmarks

import Mathlib.MeasureTheory.Function.L2Space

/-!
# Genuine-Carrier Probability-Space Counterexamples

Provides complete probability-space counterexamples on
`TauCeti.Probability.uniformMeasure (-1) 1` and discrete Gauss–Legendre quadrature measures
`quadratureMeasure gaussLegendreThreeNodes gaussLegendreThreeWeights` with the `PaperLib`
orthonormal Legendre basis `Polynomial.probLegendreFun (-1) 1` (`probLegendreBasis`) and genuine
PCE carriers (`l2ErrorSq`, `paperConstrainedL2Coeff`, `lsGramMatrix`, `empiricalE1`, `empiricalE2`,
`empiricalL2ErrorSq`, `paperConstrainedLittleL2Coeff`) for the statement discrepancies in
Theorem 2 and Theorem 3 of `arXiv:2606.07912v1`.

## Main declarations

* `procrustesSuboptStiefel`, `weightedProcrustes_suboptimal_counterexample`,
  `paperConstrainedL2Coeff_suboptimal_counterexample`:
  genuine probability-space counterexample (`n = 2, N = 2`) where unweighted SVD projection of
  `L⁻¹ R W₁⁻¹/²` (`paperConstrainedL2Coeff`) yields `l2ErrorSq` equal to `40` vs. `1148 / 29 < 40`
  for a moment-exact rotation across every full SVD.
* `underdeterminedTarget`, `underdeterminedGrid`,
  `collocation_missing_dim_bound_counterexample`:
  genuine probability-space counterexample (`n = 2 > N = 1`, `N_p = 3 ≥ N + 1`) on the injective
  grid `![-1, 0, 1]` with nonsingular `lsGramMatrix` and `empiricalE2` showing that `U* U*ᵀ = 1`
  and moment exactness are both impossible without `n ≤ N`.
* `collocationSuboptTarget`, `collocationSuboptCholesky`, `collocationSuboptGrid`,
  `collocation_nonproportional_gram_counterexample`,
  `paperConstrainedLittleL2Coeff_suboptimal_counterexample`:
  genuine probability-space counterexample (`n = 1 ≤ N = 2`, `N_p = 6 = 2 * (N + 1)`) on the
  injective 6-point grid `![-1, -3 / 5, -1 / 5, 1 / 5, 3 / 5, 1]` with nonsingular `lsGramMatrix`
  and `empiricalE2` showing strict `empiricalL2ErrorSq` suboptimality
  (`1593024 / 3125 < 1801824 / 3125`) of `paperConstrainedLittleL2Coeff`.
* `gaussLegendreThreeNodes`, `gaussLegendreThreeWeights`,
  `quadrature_nonproportional_gram_counterexample`,
  `paperConstrainedLittleL2Coeff_quadrature_suboptimal_counterexample`:
  discrete 3-point Gauss–Legendre quadrature counterexample (`n = 1 ≤ N = 2`, `M = 3` quadrature
  nodes vs. separate `N_p = 6` regression grid) showing strict `empiricalL2ErrorSq` suboptimality
  (`5089173 / 6250 < 6152523 / 6250`) of `paperConstrainedLittleL2Coeff`.

## Source correspondence

Corresponds to `acc2026_v2.tex` (`arXiv:2606.07912v1`) under
standard Lean axioms:
* Section 2, Theorem 2 (`\label{thm:bestL2}`, lines 236–274):
  `weightedProcrustes_suboptimal_counterexample`,
  `paperConstrainedL2Coeff_suboptimal_counterexample`.
* Section 3, Theorem 3 (`\label{thm:bestl2}`, lines 390, 402–452):
  `collocation_missing_dim_bound_counterexample`,
  `collocation_nonproportional_gram_counterexample`,
  `paperConstrainedLittleL2Coeff_suboptimal_counterexample`,
  `quadrature_nonproportional_gram_counterexample`,
  `paperConstrainedLittleL2Coeff_quadrature_suboptimal_counterexample`.

## Formalization Notes

Provides compiling probability-space and discrete weighted-quadrature counterexamples with
`Polynomial.probLegendreFun (-1) 1` for the weighted Stiefel Procrustes discrepancy in Theorem 2
and the missing `n ≤ N` condition and non-proportional empirical Gram
discrepancy in Theorem 3.
-/

public section

namespace Papers.arxiv_2606_07912

open Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Matrix

local instance instIsProbabilityMeasureUniformNegOneOneCounterexamples :
    IsProbabilityMeasure (uniformMeasure (-1) 1) :=
  isProbabilityMeasure_uniformMeasure (by norm_num)

/-! ### 1. Probability-Space Counterexample to Unweighted Stiefel Projection in `L²` -/

section WeightedProcrustesCounterexample

/-- Rational `2 × 2` orthogonal rotation matrix `Matrix.of ![![144 / 145, -17 / 145],
![17 / 145, 144 / 145]]` that strictly improves the `L²` residual error over the unweighted
SVD projection of `L⁻¹ R W₁⁻¹/²`. -/
noncomputable def procrustesSuboptStiefel : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![144 / 145, -17 / 145], ![17 / 145, 144 / 145]]

/-- Definitional formula for `procrustesSuboptStiefel`. -/
theorem procrustesSuboptStiefel_def :
    procrustesSuboptStiefel =
      Matrix.of ![![144 / 145, -17 / 145], ![17 / 145, 144 / 145]] := by rfl

private lemma l2ErrorSq_procrustesSuboptTarget (F₁ : Matrix (Fin 2) (Fin 2) ℝ) :
    (∫ x, ∑ k : Fin 2,
      (procrustesSuboptTarget x k -
        pcEval (probLegendreBasis 2) (pcCoeffMatrix 0 F₁) x k) ^ 2
      ∂uniformMeasure (-1) 1) =
      (4 - F₁ 0 0) ^ 2 + (-F₁ 0 1) ^ 2 + (4 - F₁ 1 0) ^ 2 + (3 - F₁ 1 1) ^ 2 + 34 := by
  let errCoeff : Fin 2 → Fin 5 → ℝ
    | 0 => ![0, 4 - F₁ 0 0, -F₁ 0 1, 3, 0]
    | 1 => ![0, 4 - F₁ 1 0, 3 - F₁ 1 1, 3, 4]
  have herr_eq (k : Fin 2) :
      (fun x ↦ procrustesSuboptTarget x k -
        pcEval (probLegendreBasis 2) (pcCoeffMatrix 0 F₁) x k) =
        fun x ↦ ∑ m : Fin 5, errCoeff k m * Polynomial.probLegendreFun (-1) 1 m.1 x := by
    ext x
    rcases (by fin_cases k <;> decide : k = 0 ∨ k = 1) with rfl | rfl <;>
      · rw [pcEval_apply, Fin.sum_univ_succ, Fin.sum_univ_two, Fin.sum_univ_five,
          pcCoeffMatrix_zero, pcCoeffMatrix_succ, pcCoeffMatrix_succ]
        simp only [errCoeff, Pi.zero_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
          procrustesSuboptTarget_zero, procrustesSuboptTarget_one, probLegendreBasis_apply,
          Fin.coe_ofNat_eq_mod, Nat.reduceMod, Polynomial.probLegendreFun_zero,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
  have hint (k : Fin 2) : Integrable (fun x ↦
      (procrustesSuboptTarget x k -
        pcEval (probLegendreBasis 2) (pcCoeffMatrix 0 F₁) x k) ^ 2)
      (uniformMeasure (-1) 1) := by
    simp_rw [congrFun (herr_eq k)]
    exact integrable_uniformMeasure_neg_one_one_of_continuous
      ((continuous_sum_probLegendreFun _).pow 2)
  rw [integral_finsetSum Finset.univ fun k _ ↦ hint k, Fin.sum_univ_two]
  simp_rw [congrFun (herr_eq 0), congrFun (herr_eq 1), integral_sum_probLegendreFun_sq]
  simp only [Fin.sum_univ_five, errCoeff, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- Genuine probability-space counterexample on `([-1, 1], uniformMeasure (-1) 1)` (`n = 2`,
`N = 2`) with orthonormal Legendre basis `probLegendreBasis 2`: all standing PCE and Cholesky
assumptions hold for `f = procrustesSuboptTarget` and `L = procrustesSuboptCholesky`
(`IsUnit L.det`), the rotation `U_alt = procrustesSuboptStiefel` yields a first- and
second-moment-exact coefficient matrix `F_alt` with `L²` residual error `1148 / 29`, whereas for
**every** full SVD `D` of `L⁻¹ * R * W₁⁻¹/²` (including `procrustesMaxTrace`), the unweighted
SVD-projected coefficient matrix `F_svd` has `L²` residual error `40 = 1160 / 29 > 1148 / 29`. -/
theorem weightedProcrustes_suboptimal_counterexample :
    let μ := uniformMeasure (-1) 1
    let φ := probLegendreBasis 2
    let f := procrustesSuboptTarget
    let L := procrustesSuboptCholesky
    let R := galerkinCrossMatrix μ φ f
    let W₁inv := reducedGramInvSqrt μ φ
    let U_gp := L⁻¹ * R * W₁inv
    let U_alt := procrustesSuboptStiefel
    let F_alt := pcCoeffMatrix (expectVec μ f) (L * U_alt * W₁inv)
    L.IsLowerTriangular ∧ (∀ i, 0 < L i i) ∧ IsUnit L.det ∧
      L * Lᵀ = covMatrix μ f ∧
      U_alt * U_altᵀ = 1 ∧
      expectVec μ (pcEval φ F_alt) = expectVec μ f ∧
      secondMomentMatrix μ (pcEval φ F_alt) = secondMomentMatrix μ f ∧
      (∫ x, ∑ k : Fin 2, (f x k - pcEval φ F_alt x k) ^ 2 ∂μ) = 1148 / 29 ∧
      ∀ D : Matrix.FullSVD 2 2, D.IsFullSVD U_gp →
        let U_svd := D.U * stiefelTruncMatrix 2 2 * D.Vᵀ
        let F_svd := pcCoeffMatrix (expectVec μ f) (L * U_svd * W₁inv)
        (∫ x, ∑ k : Fin 2, (f x k - pcEval φ F_svd x k) ^ 2 ∂μ) = 40 ∧
          (∫ x, ∑ k : Fin 2, (f x k - pcEval φ F_alt x k) ^ 2 ∂μ) <
            ∫ x, ∑ k : Fin 2, (f x k - pcEval φ F_svd x k) ^ 2 ∂μ := by
  intro μ φ f L R W₁inv U_gp U_alt F_alt
  have hdiag (i : Fin 2) : 0 < L i i := by
    change 0 < procrustesSuboptCholesky i i
    rw [procrustesSuboptCholesky_def]; fin_cases i <;> norm_num
  have hunit : IsUnit L.det := by
    have hdet : L.det = 25 := by
      change procrustesSuboptCholesky.det = 25
      rw [procrustesSuboptCholesky_def]; norm_num [Matrix.det_fin_two]
    rw [hdet]; norm_num
  have hLinv : L⁻¹ = Matrix.of ![![(1 : ℝ) / 5, 0], ![-1 / 5, 1 / 5]] := by
    refine Matrix.inv_eq_left_inv ?_; dsimp only [L]; rw [procrustesSuboptCholesky_def]; ext i j
    rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by fin_cases j <;> decide : j = 0 ∨ j = 1) with rfl | rfl <;>
      · rw [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hU_gp : U_gp = Matrix.of ![![(4 : ℝ) / 5, 0], ![0, 3 / 5]] := by
    change L⁻¹ * R * W₁inv = _
    rw [hLinv, show R = Matrix.of ![![(4 : ℝ), 0], ![4, 3]] from
      galerkinCrossMatrix_procrustesSuboptTarget,
      show W₁inv = 1 from reducedGramInvSqrt_probLegendreBasis 2, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  let D₀ : Matrix.FullSVD 2 2 := ⟨1, ![4 / 5, 3 / 5], 1⟩
  have hD₀ : D₀.IsFullSVD U_gp := by
    rw [Matrix.FullSVD.isFullSVD_iff]
    refine ⟨Submonoid.one_mem _, Submonoid.one_mem _, fun i ↦ by fin_cases i <;> norm_num [D₀],
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [D₀] at hij ⊢; norm_num, ?_⟩
    rw [hU_gp]; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [D₀, Matrix.FullSVD.eval_def, Matrix.FullSVD.sigmaMatrix_apply]
  have hD₀_pos (i : Fin 2) : 0 < D₀.s ⟨i.1, Nat.lt_min.2 ⟨i.2, i.2⟩⟩ := by
    fin_cases i <;> norm_num [D₀]
  have hU_alt : U_alt * U_altᵀ = 1 := by
    change procrustesSuboptStiefel * procrustesSuboptStiefelᵀ = 1
    rw [procrustesSuboptStiefel_def]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have hexact_alt := secondMomentExact_of_stiefel μ φ (probLegendreBasis_zero 2)
    (memLp_probLegendreBasis 2) (orth_probLegendreBasis 2)
    (basisGramDiag_probLegendreBasis_pos 2) f memLp_procrustesSuboptTarget
    cholesky_mul_transpose_procrustesSuboptTarget hU_alt
  have herr_alt :
      (∫ x, ∑ k : Fin 2, (f x k - pcEval φ F_alt x k) ^ 2 ∂μ) = 1148 / 29 := by
    rw [show F_alt = pcCoeffMatrix 0 (L * U_alt) by
      simp [F_alt, μ, φ, f, W₁inv, expectVec_procrustesSuboptTarget,
        reducedGramInvSqrt_probLegendreBasis],
      l2ErrorSq_procrustesSuboptTarget (L * U_alt)]
    change (4 - (procrustesSuboptCholesky * procrustesSuboptStiefel) 0 0) ^ 2 +
      (-(procrustesSuboptCholesky * procrustesSuboptStiefel) 0 1) ^ 2 +
      (4 - (procrustesSuboptCholesky * procrustesSuboptStiefel) 1 0) ^ 2 +
      (3 - (procrustesSuboptCholesky * procrustesSuboptStiefel) 1 1) ^ 2 + 34 = 1148 / 29
    rw [procrustesSuboptCholesky_def, procrustesSuboptStiefel_def]
    norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨isLowerTriangular_procrustesSuboptCholesky, hdiag, hunit,
    cholesky_mul_transpose_procrustesSuboptTarget, hU_alt, hexact_alt.1, hexact_alt.2,
    herr_alt, fun D hD ↦ ?_⟩
  have hU_svd_eq : D.U * stiefelTruncMatrix 2 2 * D.Vᵀ = 1 := by
    rw [fullSVD_stiefel_eq_of_pos le_rfl hD₀ hD hD₀_pos]
    ext i j; fin_cases i <;> fin_cases j <;> simp [D₀]
  have herr_svd :
      (∫ x, ∑ k : Fin 2,
        (f x k - pcEval φ
          (pcCoeffMatrix (expectVec μ f)
            (L * (D.U * stiefelTruncMatrix 2 2 * D.Vᵀ) * W₁inv)) x k) ^ 2 ∂μ) = 40 := by
    rw [hU_svd_eq, show pcCoeffMatrix (expectVec μ f) (L * 1 * W₁inv) =
      pcCoeffMatrix 0 L by simp [μ, φ, f, W₁inv, expectVec_procrustesSuboptTarget,
        reducedGramInvSqrt_probLegendreBasis], l2ErrorSq_procrustesSuboptTarget L]
    change (4 - procrustesSuboptCholesky 0 0) ^ 2 + (-procrustesSuboptCholesky 0 1) ^ 2 +
      (4 - procrustesSuboptCholesky 1 0) ^ 2 + (3 - procrustesSuboptCholesky 1 1) ^ 2 + 34 = 40
    rw [procrustesSuboptCholesky_def]; norm_num
  exact ⟨herr_svd, by rw [herr_alt, herr_svd]; norm_num⟩

/-- Direct specialization of `weightedProcrustes_suboptimal_counterexample` to `l2ErrorSq` and
`paperConstrainedL2Coeff` on `([-1, 1], uniformMeasure (-1) 1)`: all standing probability-space,
basis, target, and Cholesky hypotheses hold, and `F_alt` reproduces both first and second
statistical moments of `procrustesSuboptTarget` while achieving strictly smaller `l2ErrorSq`
(`1148 / 29 < 40`) than `paperConstrainedL2Coeff`. -/
theorem paperConstrainedL2Coeff_suboptimal_counterexample :
    let μ := uniformMeasure (-1) 1
    let φ := probLegendreBasis 2
    let f := procrustesSuboptTarget
    let L := procrustesSuboptCholesky
    let F_alt :=
      pcCoeffMatrix (expectVec μ f) (L * procrustesSuboptStiefel * reducedGramInvSqrt μ φ)
    IsProbabilityMeasure μ ∧
      (∀ x, φ 0 x = 1) ∧
      (∀ i, MemLp (φ i) 2 μ) ∧
      (∀ i j, i ≠ j → ∫ x, φ i x * φ j x ∂μ = 0) ∧
      (∀ i : Fin 2, 0 < basisGramDiag μ φ i.succ) ∧
      (∀ k, MemLp (fun x ↦ f x k) 2 μ) ∧
      L.IsLowerTriangular ∧ (∀ i, 0 < L i i) ∧ IsUnit L.det ∧
      L * Lᵀ = covMatrix μ f ∧
      expectVec μ (pcEval φ F_alt) = expectVec μ f ∧
      secondMomentMatrix μ (pcEval φ F_alt) = secondMomentMatrix μ f ∧
      l2ErrorSq μ φ f F_alt < l2ErrorSq μ φ f (paperConstrainedL2Coeff μ φ f L) := by
  obtain ⟨htri, hdiag, hdet, hcov, -, hm1, hm2, -, hforall⟩ :=
    weightedProcrustes_suboptimal_counterexample
  have hsvd := hforall _ (Matrix.isFullSVD_canonicalFullSVD _)
  refine ⟨instIsProbabilityMeasureUniformNegOneOneCounterexamples, probLegendreBasis_zero 2,
    memLp_probLegendreBasis 2, orth_probLegendreBasis 2, basisGramDiag_probLegendreBasis_pos 2,
    memLp_procrustesSuboptTarget, htri, hdiag, hdet, hcov, hm1, hm2, ?_⟩
  rw [l2ErrorSq_def, l2ErrorSq_def, paperConstrainedL2Coeff_def, paperConstrainedL2Stiefel_def,
    procrustesMaxTrace_def]
  exact hsvd.2

end WeightedProcrustesCounterexample

/-! ### 2. Probability-Space Counterexamples to Unconstrained-Dimension and Empirical-Gram `l₂` -/

section CollocationCounterexamples

/-- Rank-2 vector polynomial target
`f(x) = ![Polynomial.probLegendreFun (-1) 1 1 x, Polynomial.probLegendreFun (-1) 1 2 x]` on
`([-1, 1], uniformMeasure (-1) 1)` used for the `n = 2 > N = 1` infeasibility counterexample. -/
noncomputable def underdeterminedTarget (x : ℝ) : Fin 2 → ℝ :=
  ![Polynomial.probLegendreFun (-1) 1 1 x, Polynomial.probLegendreFun (-1) 1 2 x]

/-- Definitional formula for `underdeterminedTarget`. -/
theorem underdeterminedTarget_def :
    underdeterminedTarget = fun x ↦
      ![Polynomial.probLegendreFun (-1) 1 1 x, Polynomial.probLegendreFun (-1) 1 2 x] := by rfl

@[simp, grind =] theorem underdeterminedTarget_zero (x : ℝ) :
    underdeterminedTarget x 0 = Polynomial.probLegendreFun (-1) 1 1 x := by rfl

@[simp, grind =] theorem underdeterminedTarget_one (x : ℝ) :
    underdeterminedTarget x 1 = Polynomial.probLegendreFun (-1) 1 2 x := by rfl

/-- Three-point injective collocation grid `![-1, 0, 1]` in `[-1, 1]` (`N_p = 3 ≥ N + 1` for
`N = 1`). -/
def underdeterminedGrid : Fin 3 → ℝ := ![-1, 0, 1]

/-- Definitional formula for `underdeterminedGrid`. -/
theorem underdeterminedGrid_def : underdeterminedGrid = ![-1, 0, 1] := by rfl

/-- Genuine probability-space counterexample on `([-1, 1], uniformMeasure (-1) 1)` for
`n = 2 > N = 1` and `N_p = 3 ≥ N + 1` on the injective grid `![-1, 0, 1]`: all standing PCE basis,
positivity, orthogonality, positive-definite covariance (`L = 1`), and full-rank `lsGramMatrix` and
`empiricalE2` conditions hold, yet (1) for every orthogonal pair `(M₁, M₂)`,
`U* = M₁ * stiefelTruncMatrix 2 1 * M₂ᵀ` fails `U* * U*ᵀ = 1`, and (2) **no** coefficient matrix
`F : Matrix (Fin 2) (Fin 2) ℝ` can match both the first and second statistical moments of
`underdeterminedTarget`. -/
theorem collocation_missing_dim_bound_counterexample :
    let μ := uniformMeasure (-1) 1
    let φ := probLegendreBasis 1
    let f := underdeterminedTarget
    let grid := underdeterminedGrid
    IsProbabilityMeasure μ ∧
      (∀ x, φ 0 x = 1) ∧
      (∀ i, MemLp (φ i) 2 μ) ∧
      (∀ i j, i ≠ j → ∫ x, φ i x * φ j x ∂μ = 0) ∧
      (∀ i : Fin 1, 0 < basisGramDiag μ φ i.succ) ∧
      1 + 1 ≤ 3 ∧
      Function.Injective grid ∧
      (∀ p : Fin 3, grid p ∈ Set.Icc (-1 : ℝ) 1) ∧
      IsUnit (lsGramMatrix φ grid).det ∧
      IsUnit (empiricalE2 φ grid).det ∧
      (∀ k, MemLp (fun x ↦ f x k) 2 μ) ∧
      covMatrix μ f = 1 ∧
      (∀ M₁ : Matrix (Fin 2) (Fin 2) ℝ, M₁ ∈ Matrix.orthogonalGroup (Fin 2) ℝ →
        ∀ M₂ : Matrix (Fin 1) (Fin 1) ℝ, M₂ ∈ Matrix.orthogonalGroup (Fin 1) ℝ →
          (M₁ * stiefelTruncMatrix 2 1 * M₂ᵀ) *
            (M₁ * stiefelTruncMatrix 2 1 * M₂ᵀ)ᵀ ≠ 1) ∧
      ∀ F : Matrix (Fin 2) (Fin 2) ℝ,
        ¬ (expectVec μ (pcEval φ F) = expectVec μ f ∧
            secondMomentMatrix μ (pcEval φ F) = secondMomentMatrix μ f) := by
  intro μ φ f grid
  have hinj : Function.Injective grid := by
    intro p q hpq; dsimp only [grid] at hpq; rw [underdeterminedGrid_def] at hpq
    rcases (by fin_cases p <;> decide : p = 0 ∨ p = 1 ∨ p = 2) with rfl | rfl | rfl <;>
    rcases (by fin_cases q <;> decide : q = 0 ∨ q = 1 ∨ q = 2) with rfl | rfl | rfl <;>
      first | rfl | (norm_num at hpq)
  have hgrid (p : Fin 3) : grid p ∈ Set.Icc (-1 : ℝ) 1 := by
    change underdeterminedGrid p ∈ Set.Icc (-1 : ℝ) 1
    rw [underdeterminedGrid_def]; fin_cases p <;> norm_num
  have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hH₂ : lsGramMatrix φ grid = Matrix.of ![![(3 : ℝ), 0], ![0, 6]] := by
    ext i j
    rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by fin_cases j <;> decide : j = 0 ∨ j = 1) with rfl | rfl
    · simp [lsGramMatrix_apply, φ]
    · simp only [lsGramMatrix_apply, Fin.sum_univ_three, φ, probLegendreBasis_zero,
        probLegendreBasis_one_one, grid, underdeterminedGrid_def, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    · simp only [lsGramMatrix_apply, Fin.sum_univ_three, φ, probLegendreBasis_zero,
        probLegendreBasis_one_one, grid, underdeterminedGrid_def, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    · simp only [lsGramMatrix_apply, Fin.sum_univ_three, φ, probLegendreBasis_one_one, grid,
        underdeterminedGrid_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      linear_combination 2 * hs3
  have hunit_H₂ : IsUnit (lsGramMatrix φ grid).det := by
    have hdet : (lsGramMatrix φ grid).det = 18 := by rw [hH₂, Matrix.det_fin_two]; norm_num
    rw [hdet]; norm_num
  have hunit_E₂ : IsUnit (empiricalE2 φ grid).det := by
    have hE₂ : (empiricalE2 φ grid).det = 6 := by
      simp only [Matrix.det_fin_one, empiricalE2_apply, Fin.sum_univ_three, Fin.succ_zero_eq_one,
        φ, probLegendreBasis_one_one, grid, underdeterminedGrid_def, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      linear_combination 2 * hs3
    rw [hE₂]; norm_num
  let coeff : Fin 2 → Fin 5 → ℝ
    | 0 => ![0, 1, 0, 0, 0]
    | 1 => ![0, 0, 1, 0, 0]
  have hf_eq (x : ℝ) (k : Fin 2) :
      f x k = ∑ m : Fin 5, coeff k m * Polynomial.probLegendreFun (-1) 1 m.1 x := by
    rcases (by fin_cases k <;> decide : k = 0 ∨ k = 1) with rfl | rfl <;>
      simp [f, coeff, Fin.sum_univ_five]
  have hf_lp (k : Fin 2) : MemLp (fun x ↦ f x k) 2 μ := by
    simpa only [← hf_eq] using memLp_sum_probLegendreFun (coeff k)
  have hmean : expectVec μ f = 0 := by
    ext k; rw [expectVec_apply]; simp_rw [hf_eq]; rw [integral_sum_probLegendreFun]
    fin_cases k <;> rfl
  have hsec : secondMomentMatrix μ f = 1 := by
    ext k l; rw [secondMomentMatrix_apply]; simp_rw [hf_eq]; rw [integral_sum_probLegendreFun_mul]
    fin_cases k <;> fin_cases l <;> norm_num [coeff, Fin.sum_univ_five]
  have hcov : covMatrix μ f = 1 := by
    rw [covMatrix_eq_secondMoment_sub μ f hf_lp, hmean, hsec]
    ext k l; fin_cases k <;> fin_cases l <;> simp
  have hstiefel_ne (M₁ : Matrix (Fin 2) (Fin 2) ℝ) (hM₁ : M₁ ∈ Matrix.orthogonalGroup (Fin 2) ℝ)
      (M₂ : Matrix (Fin 1) (Fin 1) ℝ) (hM₂ : M₂ ∈ Matrix.orthogonalGroup (Fin 1) ℝ) :
      (M₁ * stiefelTruncMatrix 2 1 * M₂ᵀ) * (M₁ * stiefelTruncMatrix 2 1 * M₂ᵀ)ᵀ ≠ 1 := by
    intro heq
    have hM₁_mul : M₁ᵀ * M₁ = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp hM₁
    have hM₂_mul : M₂ᵀ * M₂ = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 1) ℝ).mp hM₂
    have hT : stiefelTruncMatrix 2 1 * (stiefelTruncMatrix 2 1)ᵀ = 1 := by
      calc stiefelTruncMatrix 2 1 * (stiefelTruncMatrix 2 1)ᵀ
          = (M₁ᵀ * M₁) * stiefelTruncMatrix 2 1 * (M₂ᵀ * M₂) *
              (stiefelTruncMatrix 2 1)ᵀ * (M₁ᵀ * M₁) := by
            rw [hM₁_mul, hM₂_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
        _ = M₁ᵀ * ((M₁ * stiefelTruncMatrix 2 1 * M₂ᵀ) *
              (M₁ * stiefelTruncMatrix 2 1 * M₂ᵀ)ᵀ) * M₁ := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = 1 := by rw [heq, Matrix.mul_one, hM₁_mul]
    have h11 := congrFun (congrFun hT 1) 1
    norm_num [Matrix.mul_apply, stiefelTruncMatrix_apply] at h11
  have hno_F (F : Matrix (Fin 2) (Fin 2) ℝ) :
      ¬ (expectVec μ (pcEval φ F) = expectVec μ f ∧
          secondMomentMatrix μ (pcEval φ F) = secondMomentMatrix μ f) := by
    rintro ⟨hFm, hFs⟩
    have hsplit := eq_pcCoeffMatrix F
    rw [hsplit, expectVec_pcEval μ φ (probLegendreBasis_zero 1)
      (memLp_probLegendreBasis 1) (orth_probLegendreBasis 1), hmean] at hFm
    rw [hsplit, hFm, secondMomentMatrix_pcEval_block μ φ (probLegendreBasis_zero 1)
      (memLp_probLegendreBasis 1) (orth_probLegendreBasis 1),
      show reducedGramMatrix μ φ = 1 from reducedGramMatrix_probLegendreBasis 1,
      Matrix.mul_one, hsec] at hFs
    have h00 := congrFun (congrFun hFs 0) 0
    have h01 := congrFun (congrFun hFs 0) 1
    have h11 := congrFun (congrFun hFs 1) 1
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply, Pi.zero_apply, mul_zero, zero_add,
      Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply, Matrix.one_apply] at h00 h01 h11
    norm_num at h00 h01 h11; rcases h01 with h | h <;> nlinarith
  exact ⟨instIsProbabilityMeasureUniformNegOneOneCounterexamples, probLegendreBasis_zero 1,
    memLp_probLegendreBasis 1, orth_probLegendreBasis 1, basisGramDiag_probLegendreBasis_pos 1,
    by decide, hinj, hgrid, hunit_H₂, hunit_E₂, hf_lp, hcov, hstiefel_ne, hno_F⟩

/-- Degree-4 polynomial target combining degree-2 and degree-4 orthonormal Legendre modes on
`([-1, 1], uniformMeasure (-1) 1)` (`n = 1, N = 2`) for the non-proportional empirical Gram
counterexample. -/
noncomputable def collocationSuboptTarget (x : ℝ) : Fin 1 → ℝ :=
  ![-4 * Polynomial.probLegendreFun (-1) 1 2 x +
    2 * Real.sqrt 5 * Polynomial.probLegendreFun (-1) 1 4 x]

/-- Definitional formula for `collocationSuboptTarget`. -/
theorem collocationSuboptTarget_def :
    collocationSuboptTarget = fun x ↦
      ![-4 * Polynomial.probLegendreFun (-1) 1 2 x +
        2 * Real.sqrt 5 * Polynomial.probLegendreFun (-1) 1 4 x] := by rfl

@[simp, grind =] theorem collocationSuboptTarget_apply (x : ℝ) (k : Fin 1) :
    collocationSuboptTarget x k =
      -4 * Polynomial.probLegendreFun (-1) 1 2 x +
        2 * Real.sqrt 5 * Polynomial.probLegendreFun (-1) 1 4 x := by fin_cases k; rfl

/-- Positive Cholesky factor `L = Matrix.of ![![6]]` of
`covMatrix (uniformMeasure (-1) 1) collocationSuboptTarget`. -/
def collocationSuboptCholesky : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![6]]

/-- Definitional formula for `collocationSuboptCholesky`. -/
theorem collocationSuboptCholesky_def : collocationSuboptCholesky = Matrix.of ![![6]] := by rfl

/-- Strictly increasing 6-point rational collocation grid
`![-1, -3 / 5, -1 / 5, 1 / 5, 3 / 5, 1]` in `[-1, 1]` (`N_p = 6 = 2 * (N + 1)` for `N = 2`). -/
noncomputable def collocationSuboptGrid : Fin 6 → ℝ := ![-1, -3 / 5, -1 / 5, 1 / 5, 3 / 5, 1]

/-- Definitional formula for `collocationSuboptGrid`. -/
theorem collocationSuboptGrid_def :
    collocationSuboptGrid = ![-1, -3 / 5, -1 / 5, 1 / 5, 3 / 5, 1] := by rfl

private lemma sum_fin_six (g : Fin 6 → ℝ) :
    ∑ p : Fin 6, g p = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_four]
  have h1 : (Fin.succ 0 : Fin 6) = 1 := rfl
  have h2 : ((Fin.succ 0 : Fin 5).succ : Fin 6) = 2 := rfl
  have h3 : ((Fin.succ 1 : Fin 5).succ : Fin 6) = 3 := rfl
  have h4 : ((Fin.succ 2 : Fin 5).succ : Fin 6) = 4 := rfl
  have h5 : ((Fin.succ 3 : Fin 5).succ : Fin 6) = 5 := rfl
  rw [h1, h2, h3, h4, h5]; ring

private lemma collocationErrorSq_eval (a b : ℝ) :
    (∑ p : Fin 6, ∑ k : Fin 1,
      (pcEval (probLegendreBasis 2) (pcCoeffMatrix 0 (Matrix.of ![![a, b]]))
        (collocationSuboptGrid p) k -
        collocationSuboptTarget (collocationSuboptGrid p) k) ^ 2) =
      (42 / 5) * a ^ 2 + (1494 / 125) * b ^ 2 - (1272 / 125) * b + 648024 / 3125 := by
  have h3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [sum_fin_six]
  simp only [pcEval_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, pcCoeffMatrix_zero,
    pcCoeffMatrix_succ]
  simp only [Pi.zero_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    collocationSuboptTarget_apply, collocationSuboptGrid_def, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, probLegendreBasis_zero,
    probLegendreBasis_two_one, probLegendreBasis_two_two, probLegendreFun_neg_one_one_two,
    probLegendreFun_neg_one_one_four]
  linear_combination ((14 / 5) * a ^ 2) * h3_sq +
    ((1494 / 625) * b ^ 2 - (1272 / 625) * b + 648024 / 15625) * h5_sq

private lemma collocationSuboptGrid_injective : Function.Injective collocationSuboptGrid := by
  intro p q hpq; rw [collocationSuboptGrid_def] at hpq
  rcases (by fin_cases p <;> decide : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases (by fin_cases q <;> decide : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | (norm_num at hpq)

private lemma collocationSuboptGrid_mem_Icc (p : Fin 6) :
    collocationSuboptGrid p ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [collocationSuboptGrid_def]; fin_cases p <;> norm_num

private lemma empiricalE2_collocationSuboptGrid :
    empiricalE2 (probLegendreBasis 2) collocationSuboptGrid =
      Matrix.of ![![(42 : ℝ) / 5, 0], ![0, 1494 / 125]] := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  ext i j
  rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1) with rfl | rfl <;>
  rcases (by fin_cases j <;> decide : j = 0 ∨ j = 1) with rfl | rfl
  · simp only [empiricalE2_apply, Fin.succ_zero_eq_one, sum_fin_six, probLegendreBasis_two_one,
      collocationSuboptGrid_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    linear_combination (14 / 5) * h3
  · simp only [empiricalE2_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, sum_fin_six,
      probLegendreBasis_two_one, probLegendreBasis_two_two, collocationSuboptGrid_def,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  · simp only [empiricalE2_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, sum_fin_six,
      probLegendreBasis_two_one, probLegendreBasis_two_two, collocationSuboptGrid_def,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  · simp only [empiricalE2_apply, Fin.succ_one_eq_two, sum_fin_six, probLegendreBasis_two_two,
      collocationSuboptGrid_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    linear_combination (1494 / 625) * h5

private lemma empiricalE2_collocationSuboptGrid_det_isUnit :
    IsUnit (empiricalE2 (probLegendreBasis 2) collocationSuboptGrid).det := by
  rw [empiricalE2_collocationSuboptGrid]; norm_num [Matrix.det_fin_two]

private lemma empiricalE2_collocationSuboptGrid_inv :
    (empiricalE2 (probLegendreBasis 2) collocationSuboptGrid)⁻¹ =
      Matrix.of ![![(5 : ℝ) / 42, 0], ![0, 125 / 1494]] := by
  rw [empiricalE2_collocationSuboptGrid]; refine Matrix.inv_eq_left_inv ?_; ext i j
  rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1) with rfl | rfl <;>
  rcases (by fin_cases j <;> decide : j = 0 ∨ j = 1) with rfl | rfl <;>
    · rw [Matrix.mul_apply, Fin.sum_univ_two]; norm_num

private lemma lsGramMatrix_collocationSuboptGrid_det_isUnit :
    IsUnit (lsGramMatrix (probLegendreBasis 2) collocationSuboptGrid).det := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hH₂ : lsGramMatrix (probLegendreBasis 2) collocationSuboptGrid =
      Matrix.of ![![6, 0, (6 / 5) * Real.sqrt 5], ![0, 42 / 5, 0],
        ![(6 / 5) * Real.sqrt 5, 0, 1494 / 125]] := by
    ext i j
    rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    rcases (by fin_cases j <;> decide : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · simp [lsGramMatrix_apply]
    · simp only [lsGramMatrix_apply, probLegendreBasis_zero, sum_fin_six,
        probLegendreBasis_two_one, collocationSuboptGrid_def, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    · simp only [lsGramMatrix_apply, probLegendreBasis_zero, sum_fin_six,
        probLegendreBasis_two_two, collocationSuboptGrid_def, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    · simp only [lsGramMatrix_apply, probLegendreBasis_zero, sum_fin_six,
        probLegendreBasis_two_one, collocationSuboptGrid_def, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    · simp only [lsGramMatrix_apply, sum_fin_six, probLegendreBasis_two_one,
        collocationSuboptGrid_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      linear_combination (14 / 5) * h3
    · simp only [lsGramMatrix_apply, sum_fin_six, probLegendreBasis_two_one,
        probLegendreBasis_two_two, collocationSuboptGrid_def, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    · simp only [lsGramMatrix_apply, probLegendreBasis_zero, sum_fin_six,
        probLegendreBasis_two_two, collocationSuboptGrid_def, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    · simp only [lsGramMatrix_apply, sum_fin_six, probLegendreBasis_two_one,
        probLegendreBasis_two_two, collocationSuboptGrid_def, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    · simp only [lsGramMatrix_apply, sum_fin_six, probLegendreBasis_two_two,
        collocationSuboptGrid_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      linear_combination (1494 / 625) * h5
  have hdet : (lsGramMatrix (probLegendreBasis 2) collocationSuboptGrid).det = 338688 / 625 := by
    rw [hH₂, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination -(1512 / 125) * h5
  rw [hdet]; norm_num

private lemma empiricalE1_collocationSubopt_of_expectVec_zero {μ : Measure ℝ}
    (hmean : expectVec μ collocationSuboptTarget = 0) :
    empiricalE1 μ (probLegendreBasis 2) collocationSuboptTarget collocationSuboptGrid =
      Matrix.of ![![(0 : ℝ)], ![636 / 125]] := by
  have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  ext i k; rw [Subsingleton.elim k 0]
  rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1) with rfl | rfl
  · simp only [empiricalE1_apply, hmean, Pi.zero_apply, sub_zero, sum_fin_six,
      Fin.succ_zero_eq_one, probLegendreBasis_two_one, collocationSuboptTarget_apply,
      collocationSuboptGrid_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, probLegendreFun_neg_one_one_two, probLegendreFun_neg_one_one_four]; ring
  · simp only [empiricalE1_apply, hmean, Pi.zero_apply, sub_zero, sum_fin_six,
      Fin.succ_one_eq_two, probLegendreBasis_two_two, collocationSuboptTarget_apply,
      collocationSuboptGrid_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, probLegendreFun_neg_one_one_two, probLegendreFun_neg_one_one_four]
    linear_combination (636 / 625) * h5

/-- Genuine probability-space counterexample on `([-1, 1], uniformMeasure (-1) 1)` for
`n = 1 ≤ N = 2` and `N_p = 6 = 2 * (N + 1) ≥ N + 1` with orthonormal Legendre basis
`probLegendreBasis 2` on the injective 6-point grid `![-1, -3 / 5, -1 / 5, 1 / 5, 3 / 5, 1]`:
all standing PCE, Cholesky (`L = Matrix.of ![![6]]`), nonsingular `lsGramMatrix`, and nonsingular
`empiricalE2` hypotheses hold, the Stiefel matrix `U_alt = Matrix.of ![![1, 0]]` produces a
first- and second-moment-exact coefficient matrix `F_alt` with empirical `l₂` error
`1593024 / 3125`, whereas for **every** full SVD `D` of `U_hat = L⁻¹ * E₁ᵀ * E₂⁻¹ * W₁¹/²`
(including `procrustesMaxTrace U_hat`), the SVD-projected coefficient matrix `F_svd` incurs
strictly larger empirical `l₂` error `1801824 / 3125 > 1593024 / 3125`. -/
theorem collocation_nonproportional_gram_counterexample :
    let μ := uniformMeasure (-1) 1
    let φ := probLegendreBasis 2
    let f := collocationSuboptTarget
    let L := collocationSuboptCholesky
    let grid := collocationSuboptGrid
    let E₁ := empiricalE1 μ φ f grid
    let E₂ := empiricalE2 φ grid
    let W₁sqrt := reducedGramSqrt μ φ
    let W₁inv := reducedGramInvSqrt μ φ
    let U_hat := L⁻¹ * E₁ᵀ * E₂⁻¹ * W₁sqrt
    let U_alt : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    let F_alt := pcCoeffMatrix (expectVec μ f) (L * U_alt * W₁inv)
    1 ≤ 2 ∧ 2 + 1 ≤ 6 ∧ 2 * (2 + 1) = 6 ∧
      Function.Injective grid ∧ (∀ p : Fin 6, grid p ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ k, MemLp (fun x ↦ f x k) 2 μ) ∧
      L.IsLowerTriangular ∧ (∀ i, 0 < L i i) ∧ IsUnit L.det ∧ L * Lᵀ = covMatrix μ f ∧
      IsUnit (lsGramMatrix φ grid).det ∧ IsUnit E₂.det ∧ U_alt * U_altᵀ = 1 ∧
      expectVec μ (pcEval φ F_alt) = expectVec μ f ∧
      secondMomentMatrix μ (pcEval φ F_alt) = secondMomentMatrix μ f ∧
      empiricalL2ErrorSq φ f grid F_alt = 1593024 / 3125 ∧
      ∀ D : Matrix.FullSVD 1 2, D.IsFullSVD U_hat →
        let U_svd := D.U * stiefelTruncMatrix 1 2 * D.Vᵀ
        let F_svd := pcCoeffMatrix (expectVec μ f) (L * U_svd * W₁inv)
        empiricalL2ErrorSq φ f grid F_svd = 1801824 / 3125 ∧
          empiricalL2ErrorSq φ f grid F_alt < empiricalL2ErrorSq φ f grid F_svd := by
  intro μ φ f L grid E₁ E₂ W₁sqrt W₁inv U_hat U_alt F_alt
  have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  let c : Fin 5 → ℝ := ![0, 0, -4, 0, 2 * Real.sqrt 5]
  have hf_eq (x : ℝ) : f x 0 = ∑ m : Fin 5, c m * Polynomial.probLegendreFun (-1) 1 m.1 x := by
    simp [f, c, Fin.sum_univ_five]
  have hf_lp (k : Fin 1) : MemLp (fun x ↦ f x k) 2 μ := by
    rw [Subsingleton.elim k 0]; simpa only [← hf_eq] using memLp_sum_probLegendreFun c
  have hmean : expectVec μ f = 0 := by
    ext k; rw [Subsingleton.elim k 0, expectVec_apply]; simp_rw [hf_eq]
    rw [integral_sum_probLegendreFun]; rfl
  have hsec : secondMomentMatrix μ f = Matrix.of ![![(36 : ℝ)]] := by
    ext k l; rw [Subsingleton.elim k 0, Subsingleton.elim l 0, secondMomentMatrix_apply]
    simp_rw [hf_eq]; rw [integral_sum_probLegendreFun_mul]
    simp only [Fin.sum_univ_five, c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.of_apply]
    linear_combination 4 * h5
  have hcov : covMatrix μ f = Matrix.of ![![(36 : ℝ)]] := by
    rw [covMatrix_eq_secondMoment_sub μ f hf_lp, hmean, hsec]
    ext k l; rw [Subsingleton.elim k 0, Subsingleton.elim l 0]; simp
  have htri : L.IsLowerTriangular := fun i j hij ↦ by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0] at hij; exact absurd hij (lt_irrefl 0)
  have hdiag (i : Fin 1) : 0 < L i i := by
    rw [Subsingleton.elim i 0]; dsimp only [L]; rw [collocationSuboptCholesky_def]; norm_num
  have hL_det : IsUnit L.det := by
    dsimp only [L]; rw [collocationSuboptCholesky_def]; norm_num [Matrix.det_fin_one]
  have hL_cov : L * Lᵀ = covMatrix μ f := by
    rw [hcov]; dsimp only [L]; rw [collocationSuboptCholesky_def]; ext k l
    fin_cases k; fin_cases l; norm_num [Matrix.mul_apply, Fin.sum_univ_one]
  have hLinv : L⁻¹ = Matrix.of ![![(1 : ℝ) / 6]] := by
    refine Matrix.inv_eq_left_inv ?_; dsimp only [L]; rw [collocationSuboptCholesky_def]; ext i j
    fin_cases i; fin_cases j; norm_num [Matrix.mul_apply, Fin.sum_univ_one]
  have hU_hat : U_hat = Matrix.of ![![(0 : ℝ), 53 / 747]] := by
    change L⁻¹ * E₁ᵀ * E₂⁻¹ * W₁sqrt = _
    dsimp only [E₁, E₂]
    rw [hLinv, empiricalE1_collocationSubopt_of_expectVec_zero hmean,
      empiricalE2_collocationSuboptGrid_inv,
      show W₁sqrt = 1 from reducedGramSqrt_probLegendreBasis 2, Matrix.mul_one]
    ext i j; rw [Subsingleton.elim i 0]
    rcases (by fin_cases j <;> decide : j = 0 ∨ j = 1) with rfl | rfl <;>
      · rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
          Fin.sum_univ_one, Fin.sum_univ_one]; norm_num
  let V₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
  have hV₀ : V₀ ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]; ext i j
    rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by fin_cases j <;> decide : j = 0 ∨ j = 1) with rfl | rfl <;>
      · rw [Matrix.mul_apply, Fin.sum_univ_two]; norm_num [V₀]
  let D₀ : Matrix.FullSVD 1 2 := ⟨1, ![53 / 747], V₀⟩
  have hD₀ : D₀.IsFullSVD U_hat := by
    rw [Matrix.FullSVD.isFullSVD_iff]
    refine ⟨Submonoid.one_mem _, hV₀,
      fun i ↦ by rw [show i = ⟨0, by omega⟩ from Fin.ext (by omega)]; norm_num [D₀],
      fun i j _ ↦ by rw [show i = j from Fin.ext (by omega)], ?_⟩
    rw [hU_hat]; ext i j; rw [Subsingleton.elim i 0]
    rcases (by fin_cases j <;> decide : j = 0 ∨ j = 1) with rfl | rfl <;>
      · rw [Matrix.FullSVD.eval_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply,
          Matrix.mul_apply, Fin.sum_univ_one, Fin.sum_univ_one]
        norm_num [D₀, V₀, Matrix.FullSVD.sigmaMatrix_apply]
  have hD₀_pos (i : Fin 1) : 0 < D₀.s ⟨i.1, Nat.lt_min.2 ⟨i.2, by omega⟩⟩ := by
    rw [Subsingleton.elim i 0]; norm_num [D₀]
  have hU_alt : U_alt * U_altᵀ = 1 := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num [U_alt]
  have hexact_alt := secondMomentExact_of_stiefel μ φ (probLegendreBasis_zero 2)
    (memLp_probLegendreBasis 2) (orth_probLegendreBasis 2)
    (basisGramDiag_probLegendreBasis_pos 2) f hf_lp hL_cov hU_alt
  have hF_eval (u₀ u₁ : ℝ) :
      pcCoeffMatrix (expectVec μ f) (L * Matrix.of ![![u₀, u₁]] * W₁inv) =
        pcCoeffMatrix 0 (Matrix.of ![![6 * u₀, 6 * u₁]]) := by
    rw [hmean, show W₁inv = 1 from reducedGramInvSqrt_probLegendreBasis 2, Matrix.mul_one]
    congr 1; dsimp only [L]; rw [collocationSuboptCholesky_def]; ext i j
    rw [Subsingleton.elim i 0]
    rcases (by fin_cases j <;> decide : j = 0 ∨ j = 1) with rfl | rfl <;>
      · rw [Matrix.mul_apply, Fin.sum_univ_one]; norm_num
  have herr_alt : empiricalL2ErrorSq φ f grid F_alt = 1593024 / 3125 := by
    rw [empiricalL2ErrorSq_apply]
    change (∑ p : Fin 6, ∑ k : Fin 1,
      (pcEval φ (pcCoeffMatrix (expectVec μ f) (L * Matrix.of ![![1, 0]] * W₁inv))
        (grid p) k - f (grid p) k) ^ 2) = 1593024 / 3125
    rw [hF_eval 1 0]; simp only [mul_one, mul_zero]; rw [collocationErrorSq_eval 6 0]; norm_num
  refine ⟨by decide, by decide, by decide, collocationSuboptGrid_injective,
    collocationSuboptGrid_mem_Icc, hf_lp, htri, hdiag, hL_det, hL_cov,
    lsGramMatrix_collocationSuboptGrid_det_isUnit, empiricalE2_collocationSuboptGrid_det_isUnit,
    hU_alt, hexact_alt.1, hexact_alt.2, herr_alt, fun D hD ↦ ?_⟩
  have hU_svd_eq : D.U * stiefelTruncMatrix 1 2 * D.Vᵀ = Matrix.of ![![(0 : ℝ), 1]] := by
    rw [fullSVD_stiefel_eq_of_pos (by decide : 1 ≤ 2) hD₀ hD hD₀_pos]
    ext i j; rw [Subsingleton.elim i 0]
    rcases (by fin_cases j <;> decide : j = 0 ∨ j = 1) with rfl | rfl <;>
      · rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
          Fin.sum_univ_one, Fin.sum_univ_one]; norm_num [D₀, V₀, stiefelTruncMatrix_apply]
  have herr_svd :
      empiricalL2ErrorSq φ f grid
        (pcCoeffMatrix (expectVec μ f)
          (L * (D.U * stiefelTruncMatrix 1 2 * D.Vᵀ) * W₁inv)) = 1801824 / 3125 := by
    rw [empiricalL2ErrorSq_apply, hU_svd_eq, hF_eval 0 1]; simp only [mul_zero, mul_one]
    rw [collocationErrorSq_eval 0 6]; norm_num
  exact ⟨herr_svd, by rw [herr_alt, herr_svd]; norm_num⟩

/-- Direct specialization of `collocation_nonproportional_gram_counterexample` to
`paperConstrainedLittleL2Coeff`: on `([-1, 1], uniformMeasure (-1) 1)` with `n = 1 ≤ N = 2` and
the 6-point injective grid `![-1, -3 / 5, -1 / 5, 1 / 5, 3 / 5, 1]`, all standing PCE basis,
target, grid, and nonsingular Gram hypotheses hold, and `F_alt` reproduces both first and second
statistical moments of `collocationSuboptTarget` while achieving strictly smaller
`empiricalL2ErrorSq` (`1593024 / 3125 < 1801824 / 3125`) than `paperConstrainedLittleL2Coeff`. -/
theorem paperConstrainedLittleL2Coeff_suboptimal_counterexample :
    let μ := uniformMeasure (-1) 1
    let φ := probLegendreBasis 2
    let f := collocationSuboptTarget
    let L := collocationSuboptCholesky
    let grid := collocationSuboptGrid
    let U_alt : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    let F_alt := pcCoeffMatrix (expectVec μ f) (L * U_alt * reducedGramInvSqrt μ φ)
    IsProbabilityMeasure μ ∧
      (∀ x, φ 0 x = 1) ∧
      (∀ i, MemLp (φ i) 2 μ) ∧
      (∀ i j, i ≠ j → ∫ x, φ i x * φ j x ∂μ = 0) ∧
      (∀ i : Fin 2, 0 < basisGramDiag μ φ i.succ) ∧
      (∀ k, MemLp (fun x ↦ f x k) 2 μ) ∧
      2 * (2 + 1) = 6 ∧ Function.Injective grid ∧ (∀ p : Fin 6, grid p ∈ Set.Icc (-1 : ℝ) 1) ∧
      IsUnit (lsGramMatrix φ grid).det ∧ IsUnit (empiricalE2 φ grid).det ∧
      L * Lᵀ = covMatrix μ f ∧
      expectVec μ (pcEval φ F_alt) = expectVec μ f ∧
      secondMomentMatrix μ (pcEval φ F_alt) = secondMomentMatrix μ f ∧
      empiricalL2ErrorSq φ f grid F_alt <
        empiricalL2ErrorSq φ f grid (paperConstrainedLittleL2Coeff μ φ f grid L) := by
  obtain ⟨-, -, hN6, hinj, hgrid, hf_lp, -, -, -, hcov, hH2, hE2, -, hm1, hm2, -, hforall⟩ :=
    collocation_nonproportional_gram_counterexample
  have hsvd := hforall _ (Matrix.isFullSVD_canonicalFullSVD _)
  refine ⟨instIsProbabilityMeasureUniformNegOneOneCounterexamples, probLegendreBasis_zero 2,
    memLp_probLegendreBasis 2, orth_probLegendreBasis 2, basisGramDiag_probLegendreBasis_pos 2,
    hf_lp, hN6, hinj, hgrid, hH2, hE2, hcov, hm1, hm2, ?_⟩
  rw [paperConstrainedLittleL2Coeff_def, paperConstrainedLittleL2Stiefel_def,
    paperConstrainedLittleL2Target_def, procrustesMaxTrace_def]
  exact hsvd.2

end CollocationCounterexamples

/-! ### 3. Discrete Weighted-Quadrature Counterexample to Theorem 3 -/

section DiscreteQuadratureCounterexample

/-- Three-point Gauss–Legendre quadrature nodes `![-√(3 / 5), 0, √(3 / 5)]` on `[-1, 1]`. -/
noncomputable def gaussLegendreThreeNodes : Fin 3 → ℝ :=
  ![-Real.sqrt (3 / 5), 0, Real.sqrt (3 / 5)]

/-- Definitional formula for `gaussLegendreThreeNodes`. -/
theorem gaussLegendreThreeNodes_def :
    gaussLegendreThreeNodes = ![-Real.sqrt (3 / 5), 0, Real.sqrt (3 / 5)] := by rfl

/-- Three-point Gauss–Legendre quadrature weights `![5 / 18, 8 / 18, 5 / 18]` on `[-1, 1]`. -/
noncomputable def gaussLegendreThreeWeights : Fin 3 → ℝ := ![5 / 18, 8 / 18, 5 / 18]

/-- Definitional formula for `gaussLegendreThreeWeights`. -/
theorem gaussLegendreThreeWeights_def :
    gaussLegendreThreeWeights = ![5 / 18, 8 / 18, 5 / 18] := by rfl

/-- Discrete weighted-quadrature counterexample to Theorem 3 (`\label{thm:bestl2}`,
`acc2026_v2.tex` lines 390, 402–452): with reference moments defined by the 3-point
Gauss–Legendre quadrature rule `(gaussLegendreThreeNodes, gaussLegendreThreeWeights)` (`M = 3`)
and regression performed on the separate 6-point grid `collocationSuboptGrid`
(`N_p = 6 = 2 * (N + 1)` for `N = 2`, `n = 1`), all discrete quadrature orthonormality,
probability-measure, Cholesky (`L_quad = Matrix.of ![![17 / 2]]`), and full-rank `lsGramMatrix` /
`empiricalE2` hypotheses hold, yet `U_hat = L_quad⁻¹ * E₁ᵀ * E₂⁻¹ * W₁¹/²` equals
`Matrix.of ![![0, 212 / 4233]]` with strictly positive singular value `212 / 4233 > 0`, so every
full SVD induces `U_svd = Matrix.of ![![0, 1]]` with empirical `l₂` error `6152523 / 6250`,
whereas `U_alt = Matrix.of ![![1, 0]]` reproduces the exact discrete quadrature first and second
moments (`0` and `289 / 4`) with strictly smaller empirical `l₂` error
`5089173 / 6250 < 6152523 / 6250`. -/
theorem quadrature_nonproportional_gram_counterexample :
    let G_quad := gaussLegendreThreeNodes
    let w := gaussLegendreThreeWeights
    let μ_quad := quadratureMeasure G_quad w
    let φ := probLegendreBasis 2
    let f := collocationSuboptTarget
    let L_quad : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![17 / 2]]
    let grid := collocationSuboptGrid
    let E₁ := empiricalE1 μ_quad φ f grid
    let E₂ := empiricalE2 φ grid
    let W₁sqrt := reducedGramSqrt μ_quad φ
    let W₁inv := reducedGramInvSqrt μ_quad φ
    let U_hat := L_quad⁻¹ * E₁ᵀ * E₂⁻¹ * W₁sqrt
    let U_alt : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    let F_alt := pcCoeffMatrix (expectVec μ_quad f) (L_quad * U_alt * W₁inv)
    1 ≤ 2 ∧ 2 + 1 ≤ 6 ∧ 2 * (2 + 1) = 6 ∧
      (∀ m : Fin 3, 0 < w m) ∧
      (∑ m : Fin 3, w m = 1) ∧
      IsProbabilityMeasure μ_quad ∧
      (∀ x, φ 0 x = 1) ∧
      (∀ i, MemLp (φ i) 2 μ_quad) ∧
      (∀ i j : Fin 3, i ≠ j → ∑ m : Fin 3, w m * (φ i (G_quad m) * φ j (G_quad m)) = 0) ∧
      (∀ i j : Fin 3, i ≠ j → ∫ x, φ i x * φ j x ∂μ_quad = 0) ∧
      (∀ i : Fin 2, 0 < ∑ m : Fin 3, w m * φ i.succ (G_quad m) ^ 2) ∧
      (∀ i : Fin 2, 0 < basisGramDiag μ_quad φ i.succ) ∧
      reducedGramMatrix μ_quad φ = 1 ∧
      (∀ k, MemLp (fun x ↦ f x k) 2 μ_quad) ∧
      (fun k ↦ ∑ m : Fin 3, w m * f (G_quad m) k) = 0 ∧
      (Matrix.of fun k l ↦ ∑ m : Fin 3, w m * (f (G_quad m) k * f (G_quad m) l)) =
        Matrix.of ![![289 / 4]] ∧
      Function.Injective grid ∧ (∀ p : Fin 6, grid p ∈ Set.Icc (-1 : ℝ) 1) ∧
      L_quad.IsLowerTriangular ∧ (∀ i, 0 < L_quad i i) ∧ IsUnit L_quad.det ∧
      L_quad * L_quadᵀ = covMatrix μ_quad f ∧
      IsUnit (lsGramMatrix φ grid).det ∧ IsUnit E₂.det ∧ U_alt * U_altᵀ = 1 ∧
      (fun k ↦ ∑ m : Fin 3, w m * pcEval φ F_alt (G_quad m) k) =
        (fun k ↦ ∑ m : Fin 3, w m * f (G_quad m) k) ∧
      (Matrix.of fun k l ↦
          ∑ m : Fin 3, w m * (pcEval φ F_alt (G_quad m) k * pcEval φ F_alt (G_quad m) l)) =
        (Matrix.of fun k l ↦ ∑ m : Fin 3, w m * (f (G_quad m) k * f (G_quad m) l)) ∧
      expectVec μ_quad (pcEval φ F_alt) = expectVec μ_quad f ∧
      secondMomentMatrix μ_quad (pcEval φ F_alt) = secondMomentMatrix μ_quad f ∧
      empiricalL2ErrorSq φ f grid F_alt = 5089173 / 6250 ∧
      ∀ D : Matrix.FullSVD 1 2, D.IsFullSVD U_hat →
        let U_svd := D.U * stiefelTruncMatrix 1 2 * D.Vᵀ
        let F_svd := pcCoeffMatrix (expectVec μ_quad f) (L_quad * U_svd * W₁inv)
        empiricalL2ErrorSq φ f grid F_svd = 6152523 / 6250 ∧
          empiricalL2ErrorSq φ f grid F_alt < empiricalL2ErrorSq φ f grid F_svd := by
  intro G_quad w μ_quad φ f L_quad grid E₁ E₂ W₁sqrt W₁inv U_hat U_alt F_alt
  have hs35 : Real.sqrt (3 / 5) ^ 2 = 3 / 5 := Real.sq_sqrt (by norm_num)
  have hs35_4 : Real.sqrt (3 / 5) ^ 4 = 9 / 25 := by
    linear_combination (Real.sqrt (3 / 5) ^ 2 + 3 / 5) * hs35
  have hneg35_2 : (-Real.sqrt (3 / 5)) ^ 2 = 3 / 5 := by rw [neg_sq]; exact hs35
  have hneg35_4 : (-Real.sqrt (3 / 5)) ^ 4 = 9 / 25 := by
    linear_combination ((-Real.sqrt (3 / 5)) ^ 2 + 3 / 5) * hneg35_2
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hw_pos (m : Fin 3) : 0 < w m := by
    dsimp only [w]; rw [gaussLegendreThreeWeights_def]; fin_cases m <;> norm_num
  have hw_nonneg (m : Fin 3) : 0 ≤ w m := (hw_pos m).le
  have hw_sum : ∑ m : Fin 3, w m = 1 := by
    rw [Fin.sum_univ_three]; dsimp only [w]; rw [gaussLegendreThreeWeights_def]; norm_num
  have hprob : IsProbabilityMeasure μ_quad :=
    isProbabilityMeasure_quadratureMeasure G_quad w hw_nonneg hw_sum
  have hφ_quad_orth :
      ∀ i j : Fin 3, i ≠ j → ∑ m : Fin 3, w m * (φ i (G_quad m) * φ j (G_quad m)) = 0 := by
    have h01 : ∑ m : Fin 3, w m * (φ 0 (G_quad m) * φ 1 (G_quad m)) = 0 := by
      rw [Fin.sum_univ_three]
      simp only [w, G_quad, φ, gaussLegendreThreeWeights_def, gaussLegendreThreeNodes_def,
        probLegendreBasis_zero, probLegendreBasis_two_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      ring
    have h02 : ∑ m : Fin 3, w m * (φ 0 (G_quad m) * φ 2 (G_quad m)) = 0 := by
      rw [Fin.sum_univ_three]
      simp only [w, G_quad, φ, gaussLegendreThreeWeights_def, gaussLegendreThreeNodes_def,
        probLegendreBasis_zero, probLegendreBasis_two_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      rw [hneg35_2, hs35]
      ring
    have h12 : ∑ m : Fin 3, w m * (φ 1 (G_quad m) * φ 2 (G_quad m)) = 0 := by
      rw [Fin.sum_univ_three]
      simp only [w, G_quad, φ, gaussLegendreThreeWeights_def, gaussLegendreThreeNodes_def,
        probLegendreBasis_two_one, probLegendreBasis_two_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      ring
    intro i j hij
    rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    rcases (by fin_cases j <;> decide : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · exact absurd rfl hij
    · exact h01
    · exact h02
    · simpa only [mul_comm] using h01
    · exact absurd rfl hij
    · exact h12
    · simpa only [mul_comm] using h02
    · simpa only [mul_comm] using h12
    · exact absurd rfl hij
  have hφ_int_orth : ∀ i j : Fin 3, i ≠ j → ∫ x, φ i x * φ j x ∂μ_quad = 0 := by
    intro i j hij; rw [integral_quadratureMeasure G_quad w hw_nonneg]; exact hφ_quad_orth i j hij
  have hφ_quad_sq (i : Fin 3) : ∑ m : Fin 3, w m * φ i (G_quad m) ^ 2 = 1 := by
    rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · rw [Fin.sum_univ_three]
      simp only [w, G_quad, φ, gaussLegendreThreeWeights_def, gaussLegendreThreeNodes_def,
        probLegendreBasis_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    · rw [Fin.sum_univ_three]
      simp only [w, G_quad, φ, gaussLegendreThreeWeights_def, gaussLegendreThreeNodes_def,
        probLegendreBasis_two_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [mul_pow, mul_pow, mul_pow, hneg35_2, hs35, h3]; norm_num
    · rw [Fin.sum_univ_three]
      simp only [w, G_quad, φ, gaussLegendreThreeWeights_def, gaussLegendreThreeNodes_def,
        probLegendreBasis_two_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hneg35_2, hs35]; ring_nf; rw [h5]; norm_num
  have hW₁_quad (i : Fin 2) : 0 < ∑ m : Fin 3, w m * φ i.succ (G_quad m) ^ 2 := by
    rw [hφ_quad_sq]; exact zero_lt_one
  have hgram_diag (i : Fin 3) : basisGramDiag μ_quad φ i = 1 := by
    rw [basisGramDiag_quadratureMeasure G_quad w hw_nonneg, hφ_quad_sq]
  have hW₁_pos (i : Fin 2) : 0 < basisGramDiag μ_quad φ i.succ := by
    rw [hgram_diag]; exact zero_lt_one
  have hW₁_eq : reducedGramMatrix μ_quad φ = 1 := by
    ext i j; simp [reducedGramMatrix_def, hgram_diag, Matrix.diagonal_apply, Matrix.one_apply]
  have hW₁_sqrt : W₁sqrt = 1 := by
    ext i j; simp [W₁sqrt, reducedGramSqrt_def, hgram_diag, Matrix.one_apply]
  have hW₁_inv : W₁inv = 1 := by
    ext i j; simp [W₁inv, reducedGramInvSqrt_def, hgram_diag, Matrix.one_apply]
  have hf_quad_m1 : (fun k ↦ ∑ m : Fin 3, w m * f (G_quad m) k) = 0 := by
    ext k; rw [Subsingleton.elim k 0, Fin.sum_univ_three]
    simp only [w, G_quad, f, gaussLegendreThreeWeights_def, gaussLegendreThreeNodes_def,
      collocationSuboptTarget_apply, probLegendreFun_neg_one_one_two,
      probLegendreFun_neg_one_one_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.zero_apply]
    rw [hneg35_2, hneg35_4, hs35, hs35_4]; ring
  have hf_quad_m2 :
      (Matrix.of fun k l ↦ ∑ m : Fin 3, w m * (f (G_quad m) k * f (G_quad m) l)) =
        Matrix.of ![![289 / 4]] := by
    ext k l; rw [Subsingleton.elim k 0, Subsingleton.elim l 0]
    simp only [Matrix.of_apply, Fin.sum_univ_three, w, G_quad, f, gaussLegendreThreeWeights_def,
      gaussLegendreThreeNodes_def, collocationSuboptTarget_apply, probLegendreFun_neg_one_one_two,
      probLegendreFun_neg_one_one_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hneg35_2, hneg35_4, hs35, hs35_4]; ring_nf; rw [h5]; norm_num
  have hmean : expectVec μ_quad f = 0 := by
    rw [expectVec_quadratureMeasure G_quad w hw_nonneg]; exact hf_quad_m1
  have hsec : secondMomentMatrix μ_quad f = Matrix.of ![![289 / 4]] := by
    rw [secondMomentMatrix_quadratureMeasure G_quad w hw_nonneg]; exact hf_quad_m2
  have hf_lp (k : Fin 1) : MemLp (fun x ↦ f x k) 2 μ_quad :=
    memLp_quadratureMeasure G_quad w (fun x ↦ f x k)
  have hcov : covMatrix μ_quad f = Matrix.of ![![289 / 4]] := by
    rw [covMatrix_eq_secondMoment_sub μ_quad f hf_lp, hmean, hsec]
    ext k l; rw [Subsingleton.elim k 0, Subsingleton.elim l 0]; simp
  have htri : L_quad.IsLowerTriangular := fun i j hij ↦ by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0] at hij; exact absurd hij (lt_irrefl 0)
  have hdiag (i : Fin 1) : 0 < L_quad i i := by
    rw [Subsingleton.elim i 0]; dsimp only [L_quad, Matrix.of_apply, Matrix.cons_val_zero]; norm_num
  have hL_det : IsUnit L_quad.det := by
    dsimp only [L_quad]; norm_num [Matrix.det_fin_one]
  have hL_cov : L_quad * L_quadᵀ = covMatrix μ_quad f := by
    rw [hcov]; dsimp only [L_quad]; ext k l
    fin_cases k; fin_cases l; norm_num [Matrix.mul_apply, Fin.sum_univ_one]
  have hLinv : L_quad⁻¹ = Matrix.of ![![(2 : ℝ) / 17]] := by
    refine Matrix.inv_eq_left_inv ?_; dsimp only [L_quad]; ext i j
    fin_cases i; fin_cases j; norm_num [Matrix.mul_apply, Fin.sum_univ_one]
  have hU_hat : U_hat = Matrix.of ![![(0 : ℝ), 212 / 4233]] := by
    change L_quad⁻¹ * E₁ᵀ * E₂⁻¹ * W₁sqrt = _
    dsimp only [E₁, E₂]
    rw [hLinv, empiricalE1_collocationSubopt_of_expectVec_zero hmean,
      empiricalE2_collocationSuboptGrid_inv, hW₁_sqrt, Matrix.mul_one]
    ext i j; rw [Subsingleton.elim i 0]
    rcases (by fin_cases j <;> decide : j = 0 ∨ j = 1) with rfl | rfl <;>
      · rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
          Fin.sum_univ_one, Fin.sum_univ_one]; norm_num
  let V₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
  have hV₀ : V₀ ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]; ext i j
    rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by fin_cases j <;> decide : j = 0 ∨ j = 1) with rfl | rfl <;>
      · rw [Matrix.mul_apply, Fin.sum_univ_two]; norm_num [V₀]
  let D₀ : Matrix.FullSVD 1 2 := ⟨1, ![212 / 4233], V₀⟩
  have hD₀ : D₀.IsFullSVD U_hat := by
    rw [Matrix.FullSVD.isFullSVD_iff]
    refine ⟨Submonoid.one_mem _, hV₀,
      fun i ↦ by rw [show i = ⟨0, by omega⟩ from Fin.ext (by omega)]; norm_num [D₀],
      fun i j _ ↦ by rw [show i = j from Fin.ext (by omega)], ?_⟩
    rw [hU_hat]; ext i j; rw [Subsingleton.elim i 0]
    rcases (by fin_cases j <;> decide : j = 0 ∨ j = 1) with rfl | rfl <;>
      · rw [Matrix.FullSVD.eval_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply,
          Matrix.mul_apply, Fin.sum_univ_one, Fin.sum_univ_one]
        norm_num [D₀, V₀, Matrix.FullSVD.sigmaMatrix_apply]
  have hD₀_pos (i : Fin 1) : 0 < D₀.s ⟨i.1, Nat.lt_min.2 ⟨i.2, by omega⟩⟩ := by
    rw [Subsingleton.elim i 0]; norm_num [D₀]
  have hU_alt : U_alt * U_altᵀ = 1 := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num [U_alt]
  have hexact_alt := secondMomentExact_of_stiefel μ_quad φ (probLegendreBasis_zero 2)
    (fun i ↦ memLp_quadratureMeasure G_quad w (φ i)) hφ_int_orth hW₁_pos f hf_lp hL_cov hU_alt
  have hquad_alt_m1 :
      (fun k ↦ ∑ m : Fin 3, w m * pcEval φ F_alt (G_quad m) k) =
        (fun k ↦ ∑ m : Fin 3, w m * f (G_quad m) k) := by
    rw [← expectVec_quadratureMeasure G_quad w hw_nonneg,
      ← expectVec_quadratureMeasure G_quad w hw_nonneg]
    exact hexact_alt.1
  have hquad_alt_m2 :
      (Matrix.of fun k l ↦
          ∑ m : Fin 3, w m * (pcEval φ F_alt (G_quad m) k * pcEval φ F_alt (G_quad m) l)) =
        (Matrix.of fun k l ↦ ∑ m : Fin 3, w m * (f (G_quad m) k * f (G_quad m) l)) := by
    rw [← secondMomentMatrix_quadratureMeasure G_quad w hw_nonneg,
      ← secondMomentMatrix_quadratureMeasure G_quad w hw_nonneg]
    exact hexact_alt.2
  have hF_eval (u₀ u₁ : ℝ) :
      pcCoeffMatrix (expectVec μ_quad f) (L_quad * Matrix.of ![![u₀, u₁]] * W₁inv) =
        pcCoeffMatrix 0 (Matrix.of ![![(17 / 2) * u₀, (17 / 2) * u₁]]) := by
    rw [hmean, hW₁_inv, Matrix.mul_one]
    congr 1; dsimp only [L_quad]; ext i j
    rw [Subsingleton.elim i 0]
    rcases (by fin_cases j <;> decide : j = 0 ∨ j = 1) with rfl | rfl <;>
      · rw [Matrix.mul_apply, Fin.sum_univ_one]; norm_num
  have herr_alt : empiricalL2ErrorSq φ f grid F_alt = 5089173 / 6250 := by
    rw [empiricalL2ErrorSq_apply]
    change (∑ p : Fin 6, ∑ k : Fin 1,
      (pcEval φ (pcCoeffMatrix (expectVec μ_quad f) (L_quad * Matrix.of ![![1, 0]] * W₁inv))
        (grid p) k - f (grid p) k) ^ 2) = 5089173 / 6250
    rw [hF_eval 1 0]; simp only [mul_one, mul_zero]
    rw [collocationErrorSq_eval (17 / 2) 0]; norm_num
  refine ⟨by decide, by decide, by decide, hw_pos, hw_sum, hprob, probLegendreBasis_zero 2,
    fun i ↦ memLp_quadratureMeasure G_quad w (φ i), hφ_quad_orth, hφ_int_orth, hW₁_quad,
    hW₁_pos, hW₁_eq, hf_lp, hf_quad_m1, hf_quad_m2, collocationSuboptGrid_injective,
    collocationSuboptGrid_mem_Icc, htri, hdiag, hL_det, hL_cov,
    lsGramMatrix_collocationSuboptGrid_det_isUnit, empiricalE2_collocationSuboptGrid_det_isUnit,
    hU_alt, hquad_alt_m1, hquad_alt_m2, hexact_alt.1, hexact_alt.2, herr_alt, fun D hD ↦ ?_⟩
  have hU_svd_eq : D.U * stiefelTruncMatrix 1 2 * D.Vᵀ = Matrix.of ![![(0 : ℝ), 1]] := by
    rw [fullSVD_stiefel_eq_of_pos (by decide : 1 ≤ 2) hD₀ hD hD₀_pos]
    ext i j; rw [Subsingleton.elim i 0]
    rcases (by fin_cases j <;> decide : j = 0 ∨ j = 1) with rfl | rfl <;>
      · rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
          Fin.sum_univ_one, Fin.sum_univ_one]; norm_num [D₀, V₀, stiefelTruncMatrix_apply]
  have herr_svd :
      empiricalL2ErrorSq φ f grid
        (pcCoeffMatrix (expectVec μ_quad f)
          (L_quad * (D.U * stiefelTruncMatrix 1 2 * D.Vᵀ) * W₁inv)) = 6152523 / 6250 := by
    rw [empiricalL2ErrorSq_apply, hU_svd_eq, hF_eval 0 1]; simp only [mul_zero, mul_one]
    rw [collocationErrorSq_eval 0 (17 / 2)]; norm_num
  exact ⟨herr_svd, by rw [herr_alt, herr_svd]; norm_num⟩

/-- Direct specialization of `quadrature_nonproportional_gram_counterexample` to
`paperConstrainedLittleL2Coeff`: with reference moments defined by the 3-point Gauss–Legendre
quadrature rule `(gaussLegendreThreeNodes, gaussLegendreThreeWeights)` and regression on the
separate 6-point grid `collocationSuboptGrid`, all standing discrete quadrature, PCE basis,
target, grid, and nonsingular Gram hypotheses hold, and `F_alt` reproduces both discrete
quadrature first and second moments of `collocationSuboptTarget` while achieving strictly smaller
`empiricalL2ErrorSq` (`5089173 / 6250 < 6152523 / 6250`) than `paperConstrainedLittleL2Coeff`. -/
theorem paperConstrainedLittleL2Coeff_quadrature_suboptimal_counterexample :
    let G_quad := gaussLegendreThreeNodes
    let w := gaussLegendreThreeWeights
    let μ_quad := quadratureMeasure G_quad w
    let φ := probLegendreBasis 2
    let f := collocationSuboptTarget
    let L_quad : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![17 / 2]]
    let grid := collocationSuboptGrid
    let U_alt : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    let F_alt := pcCoeffMatrix (expectVec μ_quad f) (L_quad * U_alt * reducedGramInvSqrt μ_quad φ)
    (∀ m : Fin 3, 0 < w m) ∧
      (∑ m : Fin 3, w m = 1) ∧
      IsProbabilityMeasure μ_quad ∧
      (∀ x, φ 0 x = 1) ∧
      (∀ i, MemLp (φ i) 2 μ_quad) ∧
      (∀ i j : Fin 3, i ≠ j → ∑ m : Fin 3, w m * (φ i (G_quad m) * φ j (G_quad m)) = 0) ∧
      (∀ i j : Fin 3, i ≠ j → ∫ x, φ i x * φ j x ∂μ_quad = 0) ∧
      (∀ i : Fin 2, 0 < ∑ m : Fin 3, w m * φ i.succ (G_quad m) ^ 2) ∧
      (∀ i : Fin 2, 0 < basisGramDiag μ_quad φ i.succ) ∧
      (∀ k, MemLp (fun x ↦ f x k) 2 μ_quad) ∧
      2 * (2 + 1) = 6 ∧
      Function.Injective grid ∧
      (∀ p : Fin 6, grid p ∈ Set.Icc (-1 : ℝ) 1) ∧
      IsUnit (lsGramMatrix φ grid).det ∧
      IsUnit (empiricalE2 φ grid).det ∧
      L_quad * L_quadᵀ = covMatrix μ_quad f ∧
      (fun k ↦ ∑ m : Fin 3, w m * pcEval φ F_alt (G_quad m) k) =
        (fun k ↦ ∑ m : Fin 3, w m * f (G_quad m) k) ∧
      (Matrix.of fun k l ↦
          ∑ m : Fin 3, w m * (pcEval φ F_alt (G_quad m) k * pcEval φ F_alt (G_quad m) l)) =
        (Matrix.of fun k l ↦ ∑ m : Fin 3, w m * (f (G_quad m) k * f (G_quad m) l)) ∧
      expectVec μ_quad (pcEval φ F_alt) = expectVec μ_quad f ∧
      secondMomentMatrix μ_quad (pcEval φ F_alt) = secondMomentMatrix μ_quad f ∧
      empiricalL2ErrorSq φ f grid F_alt <
        empiricalL2ErrorSq φ f grid
          (paperConstrainedLittleL2Coeff μ_quad φ f grid L_quad) := by
  obtain ⟨-, -, hN6, hw_pos, hw_sum, hprob, hφ0, hφ_lp, hφ_quad_orth, hφ_int_orth, hW₁_quad,
    hW₁_pos, -, hf_lp, -, -, hinj, hgrid, -, -, -, hcov, hH2, hE2, -, hqm1, hqm2, hm1, hm2, -,
    hforall⟩ := quadrature_nonproportional_gram_counterexample
  have hsvd := hforall _ (Matrix.isFullSVD_canonicalFullSVD _)
  refine ⟨hw_pos, hw_sum, hprob, hφ0, hφ_lp, hφ_quad_orth, hφ_int_orth, hW₁_quad, hW₁_pos,
    hf_lp, hN6, hinj, hgrid, hH2, hE2, hcov, hqm1, hqm2, hm1, hm2, ?_⟩
  rw [paperConstrainedLittleL2Coeff_def, paperConstrainedLittleL2Stiefel_def,
    paperConstrainedLittleL2Target_def, procrustesMaxTrace_def]
  exact hsvd.2

end DiscreteQuadratureCounterexample

end Papers.arxiv_2606_07912
