module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Ditlevsen, Peter Ditlevsen, "Early
   Warning Signals Can Vanish or Amplify: Dimensionality in Complex Systems", arXiv:2609.01164,
   https://arxiv.org/abs/2609.01164. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.LinearQuadraticGaussian.LinearItoMoment
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Saddle-Node Model Driven by Colored Ornstein–Uhlenbeck Noise

Formalization of Section 4 ("Saddlenode model driven by colored noise") of Susanne Ditlevsen
and Peter Ditlevsen, *Early Warning Signals Can Vanish or Amplify: Dimensionality in Complex
Systems* (`arXiv:2609.01164v1`, `main.tex` lines 549–622):
$$dX_t = (-\alpha X_t + Y_t)\,dt, \qquad dY_t = -\beta Y_t\,dt + \sigma\,dW_t.$$

## Main declarations

- `coloredDriftMat`, `coloredNoiseMat`, `coloredDriftMat_mulVec_first`,
  `coloredDriftMat_mulVec_second`, `coloredDriftMat_charpoly`, `exp_coloredDriftMat_of_ne`,
  `exp_coloredDriftMat_eq`
- `coloredStationaryCov`, `coloredStationaryCov_isSymm`, `coloredStationaryCov_posDef`,
  `coloredDriftMat_lyapunov`, `coloredDriftMat_lyapunov_unique`, `coloredFiniteCov`,
  `coloredFiniteCov_eq_of_ne`, `tendsto_coloredFiniteCov`, `coloredRedNoiseSDE_vecCrossMoment`
- `coloredAutoCov`, `coloredAutoCov_eq_of_ne`, `coloredPosVar`, `coloredPosAutocorr`,
  `coloredStationaryCov_zero_zero`, `coloredAutoCov_zero_zero_div_coloredPosVar`,
  `tendsto_coloredPosVar_nhdsWithin_zero`, `tendsto_coloredPosAutocorr_nhdsWithin_zero`,
  `coloredPosAutocorr_eq_exp_add_integral`, `exp_lt_coloredPosAutocorr`,
  `strictAnti_coloredPosAutocorr`, `strictAntiOn_coloredPosAutocorr`, `coloredPosVar_eq_matched`,
  `coloredPosVar_gt_white_of_matched`, `strictAntiOn_coloredAmplificationFactor`

## Source correspondence & errata

- `main.tex`, Section 4 (`\label{eq:OUapproxRedNoiseX}`, lines 549–622).
- Errata (`arXiv:2609.01164v1`, Sec. 4): line 565 states `\alpha, \beta` for `-\alpha, -\beta`;
  line 579 prints a nonzero `(2, 1)` entry in `e^{A(\lambda)\Delta}` instead of `0`; line 595
  omits `2\beta` in `COV_{12}`; line 605 writes `\lambda \to 0`; line 607 writes `\alpha_0 - \beta`
  instead of `\alpha_0 + \beta` in the variance-matching relation.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_01164

open MeasureTheory ProbabilityTheory Filter Set Matrix Polynomial TauCeti TauCeti.Probability
open scoped NNReal Topology Matrix

/-! ### 1. Drift Matrix, Noise Matrix, and Eigenstructure -/

section DriftAndEigenstructure

/-- Linearized `2 × 2` drift matrix `A_{\mathrm{red}}(\alpha, \beta)`. -/
def coloredDriftMat (alpha beta : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => -alpha | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => -beta

/-- Definitional unfolding of `coloredDriftMat`. -/
theorem coloredDriftMat_def (alpha beta : ℝ) : coloredDriftMat alpha beta = Matrix.of fun i j ↦
    match i, j with | 0, 0 => -alpha | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => -beta := rfl

/-- Entrywise evaluation of `coloredDriftMat`. -/
@[simp, grind =]
theorem coloredDriftMat_apply (alpha beta : ℝ) (i j : Fin 2) : coloredDriftMat alpha beta i j =
    match i, j with | 0, 0 => -alpha | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => -beta := rfl

/-- Noise injection matrix `\Sigma = (0, \sigma)^\top` driving the OU coordinate. -/
def coloredNoiseMat (sigma : ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 0 else sigma

/-- Definitional unfolding of `coloredNoiseMat`. -/
theorem coloredNoiseMat_def (sigma : ℝ) :
    coloredNoiseMat sigma = Matrix.of fun i _ ↦ if i = 0 then 0 else sigma := rfl

/-- Entrywise evaluation of `coloredNoiseMat`. -/
@[simp, grind =]
theorem coloredNoiseMat_apply (sigma : ℝ) (i : Fin 2) (j : Fin 1) :
    coloredNoiseMat sigma i j = if i = 0 then 0 else sigma := rfl

private lemma coloredNoiseMat_mul_transpose_apply (sigma : ℝ) (i j : Fin 2) :
    (coloredNoiseMat sigma * (coloredNoiseMat sigma)ᵀ) i j =
      if i = 1 ∧ j = 1 then sigma ^ 2 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, sq]

/-- First eigenvector of `coloredDriftMat alpha beta` with eigenvalue `-\alpha`. -/
theorem coloredDriftMat_mulVec_first (alpha beta : ℝ) :
    (coloredDriftMat alpha beta).mulVec ![1, 0] = (-alpha) • ![1, 0] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Second eigenvector of `coloredDriftMat alpha beta` with eigenvalue `-\beta` (`α ≠ β`). -/
theorem coloredDriftMat_mulVec_second {alpha beta : ℝ} (h : alpha ≠ beta) :
    (coloredDriftMat alpha beta).mulVec ![1 / (alpha - beta), 1] =
      (-beta) • ![1 / (alpha - beta), 1] := by
  have hsub : alpha - beta ≠ 0 := sub_ne_zero.mpr h
  ext i; fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; field_simp; ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Characteristic polynomial `(X + \alpha)(X + \beta)` of `coloredDriftMat alpha beta`. -/
theorem coloredDriftMat_charpoly (alpha beta : ℝ) :
    (coloredDriftMat alpha beta).charpoly = (X + C alpha) * (X + C beta) := by
  rw [Matrix.charpoly_fin_two]
  have htr : (coloredDriftMat alpha beta).trace = -(alpha + beta) := by
    simp [Matrix.trace, Fin.sum_univ_two]; ring
  have hdet : (coloredDriftMat alpha beta).det = alpha * beta := by simp [Matrix.det_fin_two]
  rw [htr, hdet, map_neg, map_add, map_mul]; ring

end DriftAndEigenstructure

/-! ### 2. Exact Matrix Exponential via ODE Uniqueness -/

section MatrixNormODE
open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace

private lemma matrix_hasDerivAt_of_entries {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {M' : Matrix (Fin 2) (Fin 2) ℝ} {t : ℝ}
    (hM : ∀ i j : Fin 2, HasDerivAt (fun s ↦ M s i j) (M' i j) t) : HasDerivAt M M' t := by
  have hsum (N : Matrix (Fin 2) (Fin 2) ℝ) :
      (∑ i : Fin 2, ∑ j : Fin 2, N i j • Matrix.single i j (1 : ℝ)) = N := by
    ext i j; simpa [smul_eq_mul, Matrix.single] using
      congrFun (congrFun (Matrix.matrix_eq_sum_single N).symm i) j
  rw [← show (fun s ↦ ∑ i : Fin 2, ∑ j : Fin 2, M s i j • Matrix.single i j (1 : ℝ)) = M from
      funext fun s ↦ hsum (M s), ← hsum M']
  exact HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
    (hM i j).smul_const (Matrix.single i j (1 : ℝ))

private lemma exp_smul_eq_of_hasDerivAt_aux (A : Matrix (Fin 2) (Fin 2) ℝ)
    (M : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (hM0 : M 0 = 1)
    (hMd : ∀ t : ℝ, ∀ i j : Fin 2, HasDerivAt (fun s ↦ M s i j) ((A * M t) i j) t) (Δ : ℝ) :
    NormedSpace.exp (Δ • A) = M Δ := by
  let G : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ NormedSpace.exp (t • (-A)) * M t
  have hG (t : ℝ) : HasDerivAt G 0 t := by
    convert (hasDerivAt_exp_smul_const (-A) t).mul (matrix_hasDerivAt_of_entries (hMd t)) using 1
    noncomm_ring
  have hprod : NormedSpace.exp (-(Δ • A)) * M Δ = 1 := by
    simpa [G, smul_neg, neg_smul, hM0] using is_const_of_deriv_eq_zero
      (fun t ↦ (hG t).differentiableAt) (fun t ↦ (hG t).deriv) Δ 0
  calc NormedSpace.exp (Δ • A) =
      NormedSpace.exp (Δ • A) * (NormedSpace.exp (-(Δ • A)) * M Δ) := by rw [hprod, Matrix.mul_one]
    _ = M Δ := Matrix.exp_mul_exp_neg_mul (Δ • A) (M Δ)

private lemma integral_exp_drift_eq_of_lyapunov_integral_aux
    (A Q : Matrix (Fin 2) (Fin 2) ℝ) (M : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (hM_cont : Continuous M)
    (hM_int : ∀ r : ℝ, 0 ≤ r → ∀ i j : Fin 2,
      M r i j = ∫ x in (0 : ℝ)..r, (A * M x + M x * Aᵀ + Q) i j) (t : ℝ≥0) :
    M (t : ℝ) = Matrix.of fun i j ↦ ∫ s in (0 : ℝ)..(t : ℝ),
      (NormedSpace.exp (((t : ℝ) - s) • A) * Q * NormedSpace.exp (((t : ℝ) - s) • Aᵀ)) i j := by
  let G : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun r ↦ A * M r + M r * Aᵀ + Q
  have hG_cont : Continuous G := ((continuous_const.matrix_mul hM_cont).add
    (hM_cont.matrix_mul continuous_const)).add continuous_const
  let F : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun r ↦ Matrix.of fun i j ↦ ∫ x in (0 : ℝ)..r, G x i j
  have hMF {r : ℝ} (hr : 0 ≤ r) : M r = F r := by ext i j; exact hM_int r hr i j
  let H (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
    NormedSpace.exp (((t : ℝ) - s) • A) * F s * NormedSpace.exp (((t : ℝ) - s) • Aᵀ)
  have hH_deriv (s : ℝ) (hs : s ∈ Set.uIcc (0 : ℝ) (t : ℝ)) : HasDerivAt H
      (NormedSpace.exp (((t : ℝ) - s) • A) * Q * NormedSpace.exp (((t : ℝ) - s) • Aᵀ)) s := by
    have hlin : HasDerivAt (fun x : ℝ ↦ (t : ℝ) - x) (-1) s :=
      ((hasDerivAt_id s).neg.const_add (t : ℝ)).congr_of_eventuallyEq
        (.of_forall fun x ↦ (sub_eq_add_neg _ x).symm)
    have hE1 : HasDerivAt (fun x ↦ NormedSpace.exp (((t : ℝ) - x) • A))
        (-(NormedSpace.exp (((t : ℝ) - s) • A) * A)) s := by
      simpa [Function.comp_def] using (hasDerivAt_exp_smul_const A ((t : ℝ) - s)).scomp s hlin
    have hE2 : HasDerivAt (fun x ↦ NormedSpace.exp (((t : ℝ) - x) • Aᵀ))
        (-(Aᵀ * NormedSpace.exp (((t : ℝ) - s) • Aᵀ))) s := by
      simpa [Function.comp_def] using (hasDerivAt_exp_smul_const' Aᵀ ((t : ℝ) - s)).scomp s hlin
    have hF' : HasDerivAt F (A * F s + F s * Aᵀ + Q) s := matrix_hasDerivAt_of_entries fun i j ↦ by
      have hGc : Continuous (fun x ↦ G x i j) :=
        (continuous_apply j).comp ((continuous_apply i).comp hG_cont)
      simpa [F, G, hMF (le_trans (le_min le_rfl t.coe_nonneg) hs.1)] using
        intervalIntegral.integral_hasDerivAt_right (hGc.intervalIntegrable 0 s)
          (hGc.stronglyMeasurableAtFilter volume (𝓝 s)) hGc.continuousAt
    convert ((hE1.mul hF').mul hE2) using 1
    simp only [Pi.mul_apply, sub_eq_add_neg]; noncomm_ring
  ext i j
  let eL : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
    ⟨Matrix.entryLinearMap ℝ ℝ i j, continuous_id.matrix_elem i j⟩
  have hexp (B : Matrix (Fin 2) (Fin 2) ℝ) :
      Continuous (fun s : ℝ ↦ NormedSpace.exp (((t : ℝ) - s) • B)) :=
    (NormedSpace.exp_continuous (𝔸 := Matrix (Fin 2) (Fin 2) ℝ)).comp
      ((continuous_const.sub continuous_id).smul continuous_const)
  have hcont_int : Continuous (fun s : ℝ ↦ (NormedSpace.exp (((t : ℝ) - s) • A) * Q *
      NormedSpace.exp (((t : ℝ) - s) • Aᵀ)) i j) := (continuous_apply j).comp
    ((continuous_apply i).comp (((hexp A).matrix_mul continuous_const).matrix_mul (hexp Aᵀ)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ eL.hasFDerivAt.comp_hasDerivAt s (hH_deriv s hs))
    (hcont_int.intervalIntegrable 0 (t : ℝ))
  change ∫ y in (0 : ℝ)..(t : ℝ), (NormedSpace.exp (((t : ℝ) - y) • A) * Q *
    NormedSpace.exp (((t : ℝ) - y) • Aᵀ)) i j = H (t : ℝ) i j - H 0 i j at hftc
  have hF0 : F 0 = 0 := by ext a b; simp [F]
  rw [← show H (t : ℝ) = M (t : ℝ) by simp [H, hMF t.coe_nonneg], Matrix.of_apply, hftc,
    show H 0 = 0 by simp [H, hF0], Matrix.zero_apply, sub_zero]
end MatrixNormODE

section MatrixExponential
private lemma hasDerivAt_exp_neg_mul (c t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (-c * s)) (Real.exp (-c * t) * (-c)) t := by
  simpa using ((hasDerivAt_id t).const_mul (-c)).exp

/-- Exact matrix exponential `NormedSpace.exp (Δ • coloredDriftMat alpha beta)` (`α ≠ β`). -/
theorem exp_coloredDriftMat_of_ne {alpha beta : ℝ} (hne : alpha ≠ beta) (Δ : ℝ) :
    NormedSpace.exp (Δ • coloredDriftMat alpha beta) = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => Real.exp (-alpha * Δ)
      | 0, 1 => (Real.exp (-beta * Δ) - Real.exp (-alpha * Δ)) / (alpha - beta)
      | 1, 0 => 0 | 1, 1 => Real.exp (-beta * Δ) := by
  have hsub : alpha - beta ≠ 0 := sub_ne_zero.mpr hne
  let M : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Real.exp (-alpha * t)
    | 0, 1 => (Real.exp (-beta * t) - Real.exp (-alpha * t)) / (alpha - beta)
    | 1, 0 => 0 | 1, 1 => Real.exp (-beta * t)
  simpa only [Matrix.linftyOpTopologicalSpace_eq] using
    exp_smul_eq_of_hasDerivAt_aux (coloredDriftMat alpha beta) M
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [M]) (fun t i j ↦ by
        have ha := hasDerivAt_exp_neg_mul alpha t; have hb := hasDerivAt_exp_neg_mul beta t
        fin_cases i <;> fin_cases j <;> dsimp only
        · exact ha.congr_deriv (by simp [M, Matrix.mul_apply, Fin.sum_univ_two]; ring)
        · exact (((hb.sub ha).div_const (alpha - beta)).congr_of_eventuallyEq
            (.of_forall fun _ ↦ rfl)).congr_deriv
            (by simp [M, Matrix.mul_apply, Fin.sum_univ_two]; field_simp; ring)
        · exact (hasDerivAt_const t (0 : ℝ)).congr_deriv
            (by simp [M, Matrix.mul_apply, Fin.sum_univ_two])
        · exact hb.congr_deriv (by simp [M, Matrix.mul_apply, Fin.sum_univ_two]; ring)) Δ

/-- Exact matrix exponential `NormedSpace.exp (Δ • coloredDriftMat beta beta)` (`α = β`). -/
theorem exp_coloredDriftMat_eq (beta Δ : ℝ) :
    NormedSpace.exp (Δ • coloredDriftMat beta beta) = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => Real.exp (-beta * Δ) | 0, 1 => Δ * Real.exp (-beta * Δ)
      | 1, 0 => 0 | 1, 1 => Real.exp (-beta * Δ) := by
  let M : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Real.exp (-beta * t) | 0, 1 => t * Real.exp (-beta * t)
    | 1, 0 => 0 | 1, 1 => Real.exp (-beta * t)
  simpa only [Matrix.linftyOpTopologicalSpace_eq] using
    exp_smul_eq_of_hasDerivAt_aux (coloredDriftMat beta beta) M
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [M]) (fun t i j ↦ by
        have hb := hasDerivAt_exp_neg_mul beta t
        fin_cases i <;> fin_cases j <;> dsimp only
        · exact hb.congr_deriv (by simp [M, Matrix.mul_apply, Fin.sum_univ_two]; ring)
        · exact (((hasDerivAt_id t).mul hb).congr_of_eventuallyEq
            (.of_forall fun _ ↦ rfl)).congr_deriv
            (by simp [M, Matrix.mul_apply, Fin.sum_univ_two]; ring)
        · exact (hasDerivAt_const t (0 : ℝ)).congr_deriv
            (by simp [M, Matrix.mul_apply, Fin.sum_univ_two])
        · exact hb.congr_deriv (by simp [M, Matrix.mul_apply, Fin.sum_univ_two]; ring)) Δ
end MatrixExponential

/-! ### 3. Stationary Covariance, Lyapunov Equation, Finite-Horizon Integral, and Itô SDE -/

section CovarianceAndSDE

/-- Stationary `2 × 2` covariance matrix `\Omega_{\mathrm{red}}(\alpha, \beta, \sigma)`. -/
def coloredStationaryCov (alpha beta sigma : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (sigma ^ 2 / (2 * beta)) • Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => 1 / (alpha * (alpha + beta)) | 0, 1 => 1 / (alpha + beta)
    | 1, 0 => 1 / (alpha + beta) | 1, 1 => 1

/-- Definitional unfolding of `coloredStationaryCov`. -/
theorem coloredStationaryCov_def (alpha beta sigma : ℝ) : coloredStationaryCov alpha beta sigma =
    (sigma ^ 2 / (2 * beta)) • Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => 1 / (alpha * (alpha + beta)) | 0, 1 => 1 / (alpha + beta)
      | 1, 0 => 1 / (alpha + beta) | 1, 1 => 1 := rfl

/-- Entrywise evaluation of `coloredStationaryCov`. -/
@[simp, grind =]
theorem coloredStationaryCov_apply (alpha beta sigma : ℝ) (i j : Fin 2) :
    coloredStationaryCov alpha beta sigma i j = (sigma ^ 2 / (2 * beta)) * match i, j with
      | 0, 0 => 1 / (alpha * (alpha + beta)) | 0, 1 => 1 / (alpha + beta)
      | 1, 0 => 1 / (alpha + beta) | 1, 1 => 1 := rfl

/-- Symmetry of `coloredStationaryCov`. -/
theorem coloredStationaryCov_isSymm (alpha beta sigma : ℝ) :
    (coloredStationaryCov alpha beta sigma).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Positive definiteness of `coloredStationaryCov` (`\alpha > 0, \beta > 0, \sigma \ne 0`). -/
theorem coloredStationaryCov_posDef {alpha beta sigma : ℝ}
    (halpha : 0 < alpha) (hbeta : 0 < beta) (hsigma : sigma ≠ 0) :
    (coloredStationaryCov alpha beta sigma).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_iff_isSymm.mpr
    (coloredStationaryCov_isSymm alpha beta sigma), fun x hx ↦ ?_⟩
  have hc : 0 < sigma ^ 2 / (2 * beta) := by positivity
  have hab : 0 < alpha + beta := add_pos halpha hbeta
  have hquad : star x ⬝ᵥ (coloredStationaryCov alpha beta sigma *ᵥ x) = (sigma ^ 2 / (2 * beta)) *
      ((x 1 + x 0 / (alpha + beta)) ^ 2 + (beta / (alpha * (alpha + beta) ^ 2)) * x 0 ^ 2) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      coloredStationaryCov_apply]; field_simp; ring
  rw [hquad]; refine mul_pos hc ?_
  rcases eq_or_ne (x 0) 0 with hx0 | hx0
  · have hx1 : x 1 ≠ 0 := fun h1 ↦ hx (by ext i; fin_cases i <;> assumption)
    rw [hx0, zero_div, add_zero, zero_pow two_ne_zero, mul_zero, add_zero]
    exact sq_pos_iff.mpr hx1
  · have := sq_nonneg (x 1 + x 0 / (alpha + beta))
    have : 0 < (beta / (alpha * (alpha + beta) ^ 2)) * x 0 ^ 2 := by positivity
    linarith

/-- Continuous Lyapunov equation
`A_{\mathrm{red}} \Omega_{\mathrm{red}} + \Omega_{\mathrm{red}} A_{\mathrm{red}}^\top +`
`\Sigma \Sigma^\top = 0`. -/
theorem coloredDriftMat_lyapunov {alpha beta : ℝ} (sigma : ℝ)
    (halpha : alpha ≠ 0) (hbeta : beta ≠ 0) (hab : alpha + beta ≠ 0) :
    coloredDriftMat alpha beta * coloredStationaryCov alpha beta sigma +
      coloredStationaryCov alpha beta sigma * (coloredDriftMat alpha beta)ᵀ +
      coloredNoiseMat sigma * (coloredNoiseMat sigma)ᵀ = 0 := by
  ext i j; rw [Matrix.add_apply, Matrix.add_apply, coloredNoiseMat_mul_transpose_apply]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

/-- Uniqueness of the `2 × 2` continuous Lyapunov solution (`\alpha > 0, \beta > 0`). -/
theorem coloredDriftMat_lyapunov_unique {alpha beta sigma : ℝ}
    (halpha : 0 < alpha) (hbeta : 0 < beta) {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : coloredDriftMat alpha beta * P + P * (coloredDriftMat alpha beta)ᵀ +
      coloredNoiseMat sigma * (coloredNoiseMat sigma)ᵀ = 0) :
    P = coloredStationaryCov alpha beta sigma := by
  have hb0 : beta ≠ 0 := hbeta.ne'; have ha0 : alpha ≠ 0 := halpha.ne'
  have hab : alpha + beta ≠ 0 := by positivity
  have he (i j : Fin 2) : (coloredDriftMat alpha beta * P + P * (coloredDriftMat alpha beta)ᵀ) i j +
      (if i = 1 ∧ j = 1 then sigma ^ 2 else 0) = 0 := by
    rw [← coloredNoiseMat_mul_transpose_apply sigma i j, ← Matrix.add_apply, hP]; rfl
  have h11 : P 1 1 = sigma ^ 2 / (2 * beta) := by
    have h : -beta * P 1 1 + P 1 1 * -beta + sigma ^ 2 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using he 1 1
    field_simp; linarith
  have h01 : P 0 1 = sigma ^ 2 / (2 * beta * (alpha + beta)) := by
    have h : (-alpha * P 0 1 + P 1 1) + P 0 1 * -beta = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using he 0 1
    rw [h11] at h; field_simp at h ⊢; linarith
  have h10 : P 1 0 = sigma ^ 2 / (2 * beta * (alpha + beta)) := by
    have h : -beta * P 1 0 + (P 1 0 * -alpha + P 1 1) = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using he 1 0
    rw [h11] at h; field_simp at h ⊢; linarith
  have h00 : P 0 0 = sigma ^ 2 / (2 * alpha * beta * (alpha + beta)) := by
    have h : (-alpha * P 0 0 + P 1 0) + (P 0 0 * -alpha + P 0 1) = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using he 0 0
    rw [h01, h10] at h; field_simp at h ⊢; linarith
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [coloredStationaryCov_apply, h00, h01, h10, h11] <;> field_simp

/-- Finite-horizon covariance integral
`\int_0^\Delta e^{(\Delta - s) A_{\mathrm{red}}} \Sigma \Sigma^\top`
`e^{(\Delta - s) A_{\mathrm{red}}^\top}\,ds`. -/
def coloredFiniteCov (alpha beta sigma Δ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ ∫ s in (0 : ℝ)..Δ,
    (NormedSpace.exp ((Δ - s) • coloredDriftMat alpha beta) *
      (coloredNoiseMat sigma * (coloredNoiseMat sigma)ᵀ) *
      NormedSpace.exp ((Δ - s) • (coloredDriftMat alpha beta)ᵀ)) i j

/-- Definitional unfolding of `coloredFiniteCov`. -/
theorem coloredFiniteCov_def (alpha beta sigma Δ : ℝ) : coloredFiniteCov alpha beta sigma Δ =
    Matrix.of fun i j ↦ ∫ s in (0 : ℝ)..Δ,
      (NormedSpace.exp ((Δ - s) • coloredDriftMat alpha beta) *
        (coloredNoiseMat sigma * (coloredNoiseMat sigma)ᵀ) *
        NormedSpace.exp ((Δ - s) • (coloredDriftMat alpha beta)ᵀ)) i j := rfl

/-- Entrywise evaluation of `coloredFiniteCov`. -/
@[simp, grind =]
theorem coloredFiniteCov_apply (alpha beta sigma Δ : ℝ) (i j : Fin 2) :
    coloredFiniteCov alpha beta sigma Δ i j = ∫ s in (0 : ℝ)..Δ,
      (NormedSpace.exp ((Δ - s) • coloredDriftMat alpha beta) *
        (coloredNoiseMat sigma * (coloredNoiseMat sigma)ᵀ) *
        NormedSpace.exp ((Δ - s) • (coloredDriftMat alpha beta)ᵀ)) i j := rfl

private lemma coloredFiniteCov_eq_integral_col (alpha beta sigma Δ : ℝ) (i j : Fin 2) :
    coloredFiniteCov alpha beta sigma Δ i j = sigma ^ 2 * ∫ u in (0 : ℝ)..Δ,
      NormedSpace.exp (u • coloredDriftMat alpha beta) i 1 *
        NormedSpace.exp (u • coloredDriftMat alpha beta) j 1 := by
  have hint_pt (u : ℝ) : (NormedSpace.exp (u • coloredDriftMat alpha beta) *
      (coloredNoiseMat sigma * (coloredNoiseMat sigma)ᵀ) *
      NormedSpace.exp (u • (coloredDriftMat alpha beta)ᵀ)) i j = sigma ^ 2 *
      (NormedSpace.exp (u • coloredDriftMat alpha beta) i 1 *
        NormedSpace.exp (u • coloredDriftMat alpha beta) j 1) := by
    rw [show NormedSpace.exp (u • (coloredDriftMat alpha beta)ᵀ) =
        (NormedSpace.exp (u • coloredDriftMat alpha beta))ᵀ by
      rw [← Matrix.transpose_smul, Matrix.exp_transpose]]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, coloredNoiseMat_apply]
    simp; ring
  rw [coloredFiniteCov_apply]; simp_rw [hint_pt]
  rw [intervalIntegral.integral_comp_sub_left (fun u ↦ sigma ^ 2 *
    (NormedSpace.exp (u • coloredDriftMat alpha beta) i 1 *
      NormedSpace.exp (u • coloredDriftMat alpha beta) j 1)) Δ, sub_zero, sub_self,
    intervalIntegral.integral_const_mul]

private lemma coloredFiniteCov_one_zero (alpha beta sigma Δ : ℝ) :
    coloredFiniteCov alpha beta sigma Δ 1 0 = coloredFiniteCov alpha beta sigma Δ 0 1 := by
  simp_rw [coloredFiniteCov_eq_integral_col, mul_comm]

private lemma exp_neg_mul_exp_neg (a b u : ℝ) :
    Real.exp (-a * u) * Real.exp (-b * u) = Real.exp (-(a + b) * u) := by
  rw [← Real.exp_add]; congr 1; ring

private lemma integral_quad_mul_exp_neg (A B C c Δ : ℝ) :
    ∫ u in (0 : ℝ)..Δ, ((2 * A * u + B) - c * (A * u ^ 2 + B * u + C)) * Real.exp (-c * u) =
      (A * Δ ^ 2 + B * Δ + C) * Real.exp (-c * Δ) - C := by
  have hd (u : ℝ) : HasDerivAt (fun x ↦ (A * x ^ 2 + B * x + C) * Real.exp (-c * x))
      (((2 * A * u + B) - c * (A * u ^ 2 + B * u + C)) * Real.exp (-c * u)) u := by
    have hp := (((hasDerivAt_pow 2 u).const_mul A).add ((hasDerivAt_id u).const_mul B)).add_const C
    dsimp only [Pi.add_apply, id_eq] at hp
    exact (hp.mul (hasDerivAt_exp_neg_mul c u)).congr_deriv (by norm_num; ring)
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd u)
    (Continuous.intervalIntegrable (by fun_prop) 0 Δ)

private lemma integral_exp_neg_mul {c : ℝ} (hc : c ≠ 0) (Δ : ℝ) :
    ∫ u in (0 : ℝ)..Δ, Real.exp (-c * u) = (1 - Real.exp (-c * Δ)) / c := by
  convert integral_quad_mul_exp_neg 0 0 (-1 / c) c Δ using 1
  · congr 1; ext u; field_simp; ring
  · field_simp; ring

private lemma integral_u_mul_exp_neg {c : ℝ} (hc : c ≠ 0) (Δ : ℝ) :
    ∫ u in (0 : ℝ)..Δ, u * Real.exp (-c * u) =
      (-Δ / c - 1 / c ^ 2) * Real.exp (-c * Δ) + 1 / c ^ 2 := by
  convert integral_quad_mul_exp_neg 0 (-1 / c) (-1 / c ^ 2) c Δ using 1
  · congr 1; ext u; field_simp; ring
  · ring

private lemma integral_u_sq_mul_exp_neg {c : ℝ} (hc : c ≠ 0) (Δ : ℝ) :
    ∫ u in (0 : ℝ)..Δ, u ^ 2 * Real.exp (-c * u) =
      (-Δ ^ 2 / c - 2 * Δ / c ^ 2 - 2 / c ^ 3) * Real.exp (-c * Δ) + 2 / c ^ 3 := by
  convert integral_quad_mul_exp_neg (-1 / c) (-2 / c ^ 2) (-2 / c ^ 3) c Δ using 1
  · congr 1; ext u; field_simp; ring
  · ring

/-- Closed-form evaluation of `coloredFiniteCov` (`\alpha > 0, \beta > 0, \alpha \ne \beta`). -/
theorem coloredFiniteCov_eq_of_ne {alpha beta : ℝ} (sigma : ℝ)
    (halpha : 0 < alpha) (hbeta : 0 < beta) (hne : alpha ≠ beta) (Δ : ℝ) :
    coloredFiniteCov alpha beta sigma Δ = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => sigma ^ 2 / (alpha - beta) ^ 2 * ((1 - Real.exp (-2 * beta * Δ)) / (2 * beta) -
          2 * (1 - Real.exp (-(alpha + beta) * Δ)) / (alpha + beta) +
          (1 - Real.exp (-2 * alpha * Δ)) / (2 * alpha))
      | 0, 1 => sigma ^ 2 / (alpha - beta) * ((1 - Real.exp (-2 * beta * Δ)) / (2 * beta) -
          (1 - Real.exp (-(alpha + beta) * Δ)) / (alpha + beta))
      | 1, 0 => sigma ^ 2 / (alpha - beta) * ((1 - Real.exp (-2 * beta * Δ)) / (2 * beta) -
          (1 - Real.exp (-(alpha + beta) * Δ)) / (alpha + beta))
      | 1, 1 => sigma ^ 2 / (2 * beta) * (1 - Real.exp (-2 * beta * Δ)) := by
  have e2 (c u : ℝ) : Real.exp (-c * u) * Real.exp (-c * u) = Real.exp (-(2 * c) * u) := by
    simpa [two_mul] using exp_neg_mul_exp_neg c c u
  have h01 : coloredFiniteCov alpha beta sigma Δ 0 1 = sigma ^ 2 / (alpha - beta) *
      ((1 - Real.exp (-2 * beta * Δ)) / (2 * beta) -
        (1 - Real.exp (-(alpha + beta) * Δ)) / (alpha + beta)) := by
    rw [coloredFiniteCov_eq_integral_col, show (fun u ↦ NormedSpace.exp
        (u • coloredDriftMat alpha beta) 0 1 * NormedSpace.exp (u • coloredDriftMat alpha beta) 1 1)
        = fun u ↦ (Real.exp (-(2 * beta) * u) - Real.exp (-(alpha + beta) * u)) / (alpha - beta) by
      ext u; rw [exp_coloredDriftMat_of_ne hne u]; simp only [Matrix.of_apply]
      rw [div_mul_eq_mul_div, sub_mul, e2 beta u, exp_neg_mul_exp_neg alpha beta u]]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) 0 Δ)
        (Continuous.intervalIntegrable (by fun_prop) 0 Δ),
      integral_exp_neg_mul (by positivity) Δ, integral_exp_neg_mul (by positivity) Δ]
    simp only [neg_mul]; ring
  ext i j; fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply]
  · rw [coloredFiniteCov_eq_integral_col, show (fun u ↦ NormedSpace.exp
        (u • coloredDriftMat alpha beta) 0 1 * NormedSpace.exp (u • coloredDriftMat alpha beta) 0 1)
        = fun u ↦ (Real.exp (-(2 * beta) * u) - 2 * Real.exp (-(alpha + beta) * u) +
          Real.exp (-(2 * alpha) * u)) / (alpha - beta) ^ 2 by
      ext u; rw [exp_coloredDriftMat_of_ne hne u]; simp only [Matrix.of_apply]
      rw [← sq, div_pow, sub_sq, sq, sq, e2 beta u, e2 alpha u, mul_assoc,
        mul_comm (Real.exp (-beta * u)), exp_neg_mul_exp_neg alpha beta u]]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add
        ((Continuous.intervalIntegrable (by fun_prop) 0 Δ).sub
          (Continuous.intervalIntegrable (by fun_prop) 0 Δ))
        (Continuous.intervalIntegrable (by fun_prop) 0 Δ),
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 Δ)
        (Continuous.intervalIntegrable (by fun_prop) 0 Δ),
      intervalIntegral.integral_const_mul, integral_exp_neg_mul (by positivity) Δ,
      integral_exp_neg_mul (by positivity) Δ, integral_exp_neg_mul (by positivity) Δ]
    simp only [neg_mul]; ring
  · exact h01
  · rw [coloredFiniteCov_one_zero]; exact h01
  · rw [coloredFiniteCov_eq_integral_col, show (fun u ↦ NormedSpace.exp
        (u • coloredDriftMat alpha beta) 1 1 * NormedSpace.exp (u • coloredDriftMat alpha beta) 1 1)
        = fun u ↦ Real.exp (-(2 * beta) * u) by
      ext u; rw [exp_coloredDriftMat_of_ne hne u]; simp only [Matrix.of_apply]; exact e2 beta u]
    rw [integral_exp_neg_mul (by positivity) Δ]; simp only [neg_mul]; ring

private lemma tendsto_pow_mul_exp_neg_mul {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Tendsto (fun Δ : ℝ ↦ Δ ^ k * Real.exp (-c * Δ)) atTop (𝓝 0) := by
  have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    (tendsto_id.const_mul_atTop hc)).div_const (c ^ k)
  rw [zero_div] at h1
  refine h1.congr fun Δ ↦ ?_
  dsimp only [Function.comp_def, id_eq]; rw [mul_pow, neg_mul]; field_simp [hc.ne']

private lemma tendsto_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    Tendsto (fun Δ : ℝ ↦ Real.exp (-c * Δ)) atTop (𝓝 0) := by
  simpa using tendsto_pow_mul_exp_neg_mul hc 0

private lemma tendsto_one_sub_exp_div {c : ℝ} (hc : 0 < c) :
    Tendsto (fun Δ : ℝ ↦ (1 - Real.exp (-c * Δ)) / c) atTop (𝓝 (1 / c)) := by
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_exp_neg_mul hc)).div_const c

private lemma tendsto_quad_exp_neg_mul {A B C c : ℝ} (hc : 0 < c) :
    Tendsto (fun Δ : ℝ ↦ (A * Δ ^ 2 + B * Δ + C) * Real.exp (-c * Δ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun Δ ↦ B * (Δ * Real.exp (-c * Δ))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_mul_exp_neg_mul hc 1).const_mul B
  simpa [add_mul, mul_assoc] using (((tendsto_pow_mul_exp_neg_mul hc 2).const_mul A).add h1).add
    ((tendsto_exp_neg_mul hc).const_mul C)

private lemma coloredFiniteCov_self (alpha sigma Δ : ℝ) (halpha : 0 < alpha) :
    coloredFiniteCov alpha alpha sigma Δ = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => sigma ^ 2 * ((-1 / (2 * alpha) * Δ ^ 2 + (-2 / (2 * alpha) ^ 2) * Δ +
          (-2 / (2 * alpha) ^ 3)) * Real.exp (-(2 * alpha) * Δ) + 2 / (2 * alpha) ^ 3)
      | 0, 1 => sigma ^ 2 * ((0 * Δ ^ 2 + (-1 / (2 * alpha)) * Δ + (-1 / (2 * alpha) ^ 2)) *
          Real.exp (-(2 * alpha) * Δ) + 1 / (2 * alpha) ^ 2)
      | 1, 0 => sigma ^ 2 * ((0 * Δ ^ 2 + (-1 / (2 * alpha)) * Δ + (-1 / (2 * alpha) ^ 2)) *
          Real.exp (-(2 * alpha) * Δ) + 1 / (2 * alpha) ^ 2)
      | 1, 1 => sigma ^ 2 * ((1 - Real.exp (-(2 * alpha) * Δ)) / (2 * alpha)) := by
  have hc2a : 2 * alpha ≠ 0 := by positivity
  have h01 : coloredFiniteCov alpha alpha sigma Δ 0 1 = sigma ^ 2 * ((0 * Δ ^ 2 +
      (-1 / (2 * alpha)) * Δ + (-1 / (2 * alpha) ^ 2)) * Real.exp (-(2 * alpha) * Δ) +
      1 / (2 * alpha) ^ 2) := by
    rw [coloredFiniteCov_eq_integral_col, show (fun u ↦ NormedSpace.exp
        (u • coloredDriftMat alpha alpha) 0 1 *
        NormedSpace.exp (u • coloredDriftMat alpha alpha) 1 1) =
        fun u ↦ u * Real.exp (-(2 * alpha) * u) by
      ext u; rw [exp_coloredDriftMat_eq alpha u]; simp only [Matrix.of_apply]
      rw [mul_assoc, exp_neg_mul_exp_neg, two_mul], integral_u_mul_exp_neg hc2a Δ]; ring
  ext i j; fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply]
  · rw [coloredFiniteCov_eq_integral_col, show (fun u ↦ NormedSpace.exp
        (u • coloredDriftMat alpha alpha) 0 1 *
        NormedSpace.exp (u • coloredDriftMat alpha alpha) 0 1) =
        fun u ↦ u ^ 2 * Real.exp (-(2 * alpha) * u) by
      ext u; rw [exp_coloredDriftMat_eq alpha u]; simp only [Matrix.of_apply]
      calc (u * Real.exp (-alpha * u)) * (u * Real.exp (-alpha * u))
          = u ^ 2 * (Real.exp (-alpha * u) * Real.exp (-alpha * u)) := by ring
        _ = u ^ 2 * Real.exp (-(2 * alpha) * u) := by rw [exp_neg_mul_exp_neg, two_mul],
      integral_u_sq_mul_exp_neg hc2a Δ]; ring
  · exact h01
  · rw [coloredFiniteCov_one_zero]; exact h01
  · rw [coloredFiniteCov_eq_integral_col, show (fun u ↦ NormedSpace.exp
        (u • coloredDriftMat alpha alpha) 1 1 *
        NormedSpace.exp (u • coloredDriftMat alpha alpha) 1 1) =
        fun u ↦ Real.exp (-(2 * alpha) * u) by
      ext u; rw [exp_coloredDriftMat_eq alpha u]; simp only [Matrix.of_apply]
      rw [exp_neg_mul_exp_neg, two_mul], integral_exp_neg_mul hc2a Δ]

/-- Convergence of `coloredFiniteCov` to `coloredStationaryCov` as `\Delta \to \infty`
(`\alpha > 0, \beta > 0`). -/
theorem tendsto_coloredFiniteCov {alpha beta : ℝ} (sigma : ℝ)
    (halpha : 0 < alpha) (hbeta : 0 < beta) (i j : Fin 2) :
    Tendsto (fun Δ ↦ coloredFiniteCov alpha beta sigma Δ i j) atTop
      (𝓝 (coloredStationaryCov alpha beta sigma i j)) := by
  by_cases hab : alpha = beta
  · subst hab; have h2a : 0 < 2 * alpha := by positivity
    simp_rw [coloredFiniteCov_self alpha sigma _ halpha]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply]
    · convert ((tendsto_quad_exp_neg_mul h2a).add
        (tendsto_const_nhds (x := 2 / (2 * alpha) ^ 3))).const_mul (sigma ^ 2) using 2
      simp only [coloredStationaryCov_apply]; field_simp; ring
    · convert ((tendsto_quad_exp_neg_mul h2a).add
        (tendsto_const_nhds (x := 1 / (2 * alpha) ^ 2))).const_mul (sigma ^ 2) using 2
      simp only [coloredStationaryCov_apply]; field_simp; ring
    · convert ((tendsto_quad_exp_neg_mul h2a).add
        (tendsto_const_nhds (x := 1 / (2 * alpha) ^ 2))).const_mul (sigma ^ 2) using 2
      simp only [coloredStationaryCov_apply]; field_simp; ring
    · convert (tendsto_one_sub_exp_div h2a).const_mul (sigma ^ 2) using 2
      simp only [coloredStationaryCov_apply]; ring
  · have h2b : Tendsto (fun Δ ↦ (1 - Real.exp (-2 * beta * Δ)) / (2 * beta)) atTop
        (𝓝 (1 / (2 * beta))) := by
      simpa [neg_mul] using tendsto_one_sub_exp_div (by positivity : 0 < 2 * beta)
    have hab' := tendsto_one_sub_exp_div (by positivity : 0 < alpha + beta)
    have h2a : Tendsto (fun Δ ↦ (1 - Real.exp (-2 * alpha * Δ)) / (2 * alpha)) atTop
        (𝓝 (1 / (2 * alpha))) := by
      simpa [neg_mul] using tendsto_one_sub_exp_div (by positivity : 0 < 2 * alpha)
    have hsub : alpha - beta ≠ 0 := sub_ne_zero.mpr hab
    have h01 : Tendsto (fun Δ ↦ sigma ^ 2 / (alpha - beta) *
        ((1 - Real.exp (-2 * beta * Δ)) / (2 * beta) -
          (1 - Real.exp (-(alpha + beta) * Δ)) / (alpha + beta))) atTop
        (𝓝 (coloredStationaryCov alpha beta sigma 0 1)) := by
      convert (h2b.sub hab').const_mul (sigma ^ 2 / (alpha - beta)) using 2
      simp only [coloredStationaryCov_apply]; field_simp; ring
    simp_rw [coloredFiniteCov_eq_of_ne sigma halpha hbeta hab]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply]
    · convert ((h2b.sub (hab'.const_mul 2)).add h2a).const_mul
        (sigma ^ 2 / (alpha - beta) ^ 2) using 1
      · ext Δ; ring
      · congr 1; simp only [coloredStationaryCov_apply]; field_simp; ring
    · exact h01
    · simpa [coloredStationaryCov_apply] using h01
    · have hexp2b : Tendsto (fun Δ ↦ Real.exp (-2 * beta * Δ)) atTop (𝓝 0) := by
        simpa [neg_mul] using tendsto_exp_neg_mul (by positivity : 0 < 2 * beta)
      convert ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp2b).const_mul
        (sigma ^ 2 / (2 * beta)) using 2
      simp only [coloredStationaryCov_apply]; ring

private lemma setIntegral_Ioc_coe_nnvolume_real (g : ℝ → ℝ) (t : ℝ≥0) :
    ∫ s in Set.Ioc 0 t, g (s : ℝ) ∂nnvolume = ∫ r in (0 : ℝ)..(t : ℝ), g r := by
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (t : ℝ) = Set.Ioc 0 t := by
    ext s; simp [Set.mem_Ioc]
  rw [intervalIntegral.integral_of_le t.coe_nonneg, ← hpre,
    ← NNReal.isClosedEmbedding_coe.measurableEmbedding.setIntegral_map g (Set.Ioc 0 (t : ℝ)),
    map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr fun r (hr : r ∈ Set.Ioc (0 : ℝ) (t : ℝ)) ↦ hr.1.le]

/-- Strong `L²` Itô SDE realization of the colored-noise saddle-node model on
`MultiWienerSpace (Fin 1)`: starting from `Y_0 = 0`, the second-moment matrix of
`linearItoSDE` at time `t` equals `coloredFiniteCov`. -/
theorem coloredRedNoiseSDE_vecCrossMoment (alpha beta sigma : ℝ) :
    let ℱ := multiWienerFiltration (Fin 1)
    let P := multiWienerMeasure (Fin 1)
    let W := multiWienerCoord (κ := Fin 1)
    let hW := isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 1)
    let σ_diff : Fin 1 → ℝ≥0 → MultiWienerSpace (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
      fun _ _ _ ↦ WithLp.toLp 2 fun i ↦ coloredNoiseMat sigma i 0
    let Y := linearItoSDE ℱ W P hW (fun _ ↦ coloredDriftMat alpha beta) 0 0 σ_diff 0
    IsLinearItoSDESolution ℱ W P hW (fun _ ↦ coloredDriftMat alpha beta) 0 0 σ_diff 0 Y ∧
      ∀ t : ℝ≥0, vecCrossMoment P (Y t) (Y t) = coloredFiniteCov alpha beta sigma t := by
  intro ℱ P W hW σ_diff Y; let A := coloredDriftMat alpha beta
  have hW_cont : ∀ k : Fin 1, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω) :=
    fun k ↦ .of_forall (continuous_multiWienerCoord k)
  have hA_bdd : ∀ T : ℝ≥0, ∀ i j : Fin 2, BddAbove ((fun _ : ℝ≥0 ↦ |A i j|) '' Set.Icc 0 T) :=
    fun _ i j ↦ ⟨|A i j|, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩
  have hb0 (i : Fin 2) : BrownianIntegrable ℱ P (fun _ _ ↦ (0 : ℝ)) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 0⟩
  have hσ (k : Fin 1) (i : Fin 2) : BrownianIntegrable ℱ P (fun s ω ↦ (σ_diff k s ω).ofLp i) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const _⟩
  have hsol : IsLinearItoSDESolution ℱ W P hW (fun _ ↦ A) 0 0 σ_diff 0 Y :=
    isLinearItoSDESolution_linearItoSDE hW hW_cont measurable_const hA_bdd hb0
      (fun _ ↦ measurable_const) (fun _ _ _ _ ↦ ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩) hσ
      stronglyMeasurable_zero MemLp.zero
  refine ⟨hsol, fun t ↦ ?_⟩
  have hW_orth : IsCrossOrthogonalBrownian ℱ W P hW := isCrossOrthogonalBrownian_of_subsingleton
  let M : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun r ↦ vecCrossMoment P (Y r.toNNReal) (Y r.toNNReal)
  let Q : Matrix (Fin 2) (Fin 2) ℝ := coloredNoiseMat sigma * (coloredNoiseMat sigma)ᵀ
  have hM_cont : Continuous M := (hsol.isVectorMultiItoProcess.continuous_vecCrossMoment hW_cont
    hW_orth hsol.isVectorMultiItoProcess).comp continuous_real_toNNReal
  have hM_int (r : ℝ) (hr : 0 ≤ r) (i j : Fin 2) :
      M r i j = ∫ x in (0 : ℝ)..r, (A * M x + M x * Aᵀ + Q) i j := by
    have hsub := hsol.isVectorMultiItoProcess.vecCrossMoment_sub_eq hW_cont hW_orth
      hsol.isVectorMultiItoProcess r.toNNReal
    rw [vecCrossMoment_zero_left, sub_zero] at hsub
    calc M r i j = vecCrossMoment P (Y r.toNNReal) (Y r.toNNReal) i j := rfl
      _ = _ := congrFun (congrFun hsub i) j
      _ = ∫ s in Set.Ioc 0 r.toNNReal, (A * M (s : ℝ) + M (s : ℝ) * Aᵀ + Q) i j ∂nnvolume := by
        refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
        have hlp := hsol.memLp s
        have h1 : vecCrossMoment P (Y s) (fun ω ↦ WithLp.toLp 2 (A *ᵥ (Y s ω).ofLp)) =
            vecCrossMoment P (Y s) (Y s) * Aᵀ := by
          simpa [Matrix.one_mulVec, WithLp.toLp_ofLp, Matrix.one_mul] using
            vecCrossMoment_mulVec (1 : Matrix (Fin 2) (Fin 2) ℝ) A hlp hlp
        have h2 : vecCrossMoment P (fun ω ↦ WithLp.toLp 2 (A *ᵥ (Y s ω).ofLp)) (Y s) =
            A * vecCrossMoment P (Y s) (Y s) := by
          simpa [Matrix.one_mulVec, WithLp.toLp_ofLp, Matrix.transpose_one, Matrix.mul_one] using
            vecCrossMoment_mulVec A (1 : Matrix (Fin 2) (Fin 2) ℝ) hlp hlp
        have h3 : vecCrossMoment P (σ_diff 0 s) (σ_diff 0 s) = Q := by
          ext a b; simp [σ_diff, Q, Matrix.mul_apply, Matrix.transpose_apply]
        simp only [Pi.zero_apply, Matrix.zero_mulVec, WithLp.toLp_zero, add_zero, zero_add,
          Fin.sum_univ_one]
        rw [h1, h2, h3]; simp only [M, Real.toNNReal_coe, Matrix.add_apply]; ring
      _ = ∫ x in (0 : ℝ)..r, (A * M x + M x * Aᵀ + Q) i j := by
        rw [setIntegral_Ioc_coe_nnvolume_real (fun x ↦ (A * M x + M x * Aᵀ + Q) i j) r.toNNReal,
          Real.coe_toNNReal r hr]
  have hM' : @Continuous ℝ (Matrix (Fin 2) (Fin 2) ℝ) _
      (Matrix.linftyOpTopologicalSpace (Fin 2) (Fin 2) ℝ) M :=
    (Matrix.linftyOpTopologicalSpace_eq (Fin 2) (Fin 2) ℝ).symm ▸ hM_cont
  simpa [M, Real.toNNReal_coe, coloredFiniteCov, A, Q, Matrix.linftyOpTopologicalSpace_eq] using
    integral_exp_drift_eq_of_lyapunov_integral_aux A Q M hM' hM_int t

end CovarianceAndSDE

/-! ### 4. Lag-$\Delta$ Autocovariance, Bifurcation Limits, and White-Noise Comparison -/

section AutocovarianceAndEWS

/-- Lag-`\Delta` stationary autocovariance matrix
`e^{\Delta A_{\mathrm{red}}} \Omega_{\mathrm{red}}`. -/
def coloredAutoCov (alpha beta sigma Δ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  NormedSpace.exp (Δ • coloredDriftMat alpha beta) * coloredStationaryCov alpha beta sigma

/-- Definitional unfolding of `coloredAutoCov`. -/
theorem coloredAutoCov_def (alpha beta sigma Δ : ℝ) : coloredAutoCov alpha beta sigma Δ =
    NormedSpace.exp (Δ • coloredDriftMat alpha beta) * coloredStationaryCov alpha beta sigma := rfl

/-- Entrywise evaluation of `coloredAutoCov`. -/
@[simp, grind =]
theorem coloredAutoCov_apply (alpha beta sigma Δ : ℝ) (i j : Fin 2) :
    coloredAutoCov alpha beta sigma Δ i j = (NormedSpace.exp (Δ • coloredDriftMat alpha beta) *
      coloredStationaryCov alpha beta sigma) i j := rfl

/-- Exact closed-form entries of `coloredAutoCov` (`\alpha > 0, \beta > 0, \alpha \ne \beta`). -/
theorem coloredAutoCov_eq_of_ne {alpha beta : ℝ} (sigma Δ : ℝ)
    (halpha : 0 < alpha) (hbeta : 0 < beta) (hne : alpha ≠ beta) :
    coloredAutoCov alpha beta sigma Δ = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => sigma ^ 2 * (alpha * Real.exp (-beta * Δ) - beta * Real.exp (-alpha * Δ)) /
          (2 * alpha * beta * (alpha + beta) * (alpha - beta))
      | 0, 1 => sigma ^ 2 * ((alpha + beta) * Real.exp (-beta * Δ) -
          2 * beta * Real.exp (-alpha * Δ)) / (2 * beta * (alpha + beta) * (alpha - beta))
      | 1, 0 => sigma ^ 2 * Real.exp (-beta * Δ) / (2 * beta * (alpha + beta))
      | 1, 1 => sigma ^ 2 * Real.exp (-beta * Δ) / (2 * beta) := by
  have ha0 : alpha ≠ 0 := halpha.ne'; have hb0 : beta ≠ 0 := hbeta.ne'
  have hab : alpha + beta ≠ 0 := by positivity
  have hsub : alpha - beta ≠ 0 := sub_ne_zero.mpr hne
  ext i j; rw [coloredAutoCov_apply, exp_coloredDriftMat_of_ne hne Δ]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, coloredStationaryCov_apply] <;> field_simp <;> ring

/-- Stationary position variance `\mathrm{Var}(X_t) = \sigma^2 / (2\alpha\beta(\alpha + \beta))`. -/
def coloredPosVar (alpha beta sigma : ℝ) : ℝ := sigma ^ 2 / (2 * alpha * beta * (alpha + beta))

/-- Definitional unfolding of `coloredPosVar`. -/
theorem coloredPosVar_def (alpha beta sigma : ℝ) :
    coloredPosVar alpha beta sigma = sigma ^ 2 / (2 * alpha * beta * (alpha + beta)) := rfl

/-- Lag-`\Delta` stationary position autocorrelation under colored noise. -/
def coloredPosAutocorr (alpha beta Δ : ℝ) : ℝ :=
  if alpha = beta then (1 + beta * Δ) * Real.exp (-beta * Δ)
  else (alpha * Real.exp (-beta * Δ) - beta * Real.exp (-alpha * Δ)) / (alpha - beta)

/-- Definitional unfolding of `coloredPosAutocorr`. -/
theorem coloredPosAutocorr_def (alpha beta Δ : ℝ) : coloredPosAutocorr alpha beta Δ =
    if alpha = beta then (1 + beta * Δ) * Real.exp (-beta * Δ)
    else (alpha * Real.exp (-beta * Δ) - beta * Real.exp (-alpha * Δ)) / (alpha - beta) := rfl

/-- Evaluation of `coloredPosAutocorr` at `\alpha = \beta`. -/
@[simp]
theorem coloredPosAutocorr_self (beta Δ : ℝ) :
    coloredPosAutocorr beta beta Δ = (1 + beta * Δ) * Real.exp (-beta * Δ) := by
  simp [coloredPosAutocorr_def]

/-- Evaluation of `coloredPosAutocorr` when `\alpha \ne \beta`. -/
@[simp]
theorem coloredPosAutocorr_of_ne {alpha beta : ℝ} (hne : alpha ≠ beta) (Δ : ℝ) :
    coloredPosAutocorr alpha beta Δ =
      (alpha * Real.exp (-beta * Δ) - beta * Real.exp (-alpha * Δ)) / (alpha - beta) := by
  simp [coloredPosAutocorr_def, hne]

/-- The `(0, 0)` entry of `coloredStationaryCov` equals `coloredPosVar`. -/
theorem coloredStationaryCov_zero_zero (alpha beta sigma : ℝ) :
    coloredStationaryCov alpha beta sigma 0 0 = coloredPosVar alpha beta sigma := by
  simp only [coloredStationaryCov_apply, coloredPosVar_def, div_eq_mul_inv, mul_inv]; ring

/-- Ratio of `(0, 0)` lag-`\Delta` autocovariance to stationary position variance equals
`coloredPosAutocorr alpha beta Δ`. -/
theorem coloredAutoCov_zero_zero_div_coloredPosVar {alpha beta sigma : ℝ}
    (halpha : 0 < alpha) (hbeta : 0 < beta) (hsigma : sigma ≠ 0) (Δ : ℝ) :
    coloredAutoCov alpha beta sigma Δ 0 0 / coloredPosVar alpha beta sigma =
      coloredPosAutocorr alpha beta Δ := by
  have ha0 : alpha ≠ 0 := halpha.ne'; have hb0 : beta ≠ 0 := hbeta.ne'
  have hab : alpha + beta ≠ 0 := by positivity
  by_cases hne : alpha = beta
  · subst hne; rw [coloredAutoCov_apply, exp_coloredDriftMat_eq alpha Δ, coloredPosAutocorr_self]
    simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, coloredStationaryCov_apply,
      coloredPosVar_def]; field_simp
  · rw [coloredAutoCov_eq_of_ne sigma Δ halpha hbeta hne, coloredPosAutocorr_of_ne hne]
    simp only [Matrix.of_apply, coloredPosVar_def]
    have hsub : alpha - beta ≠ 0 := sub_ne_zero.mpr hne; field_simp

/-- Variance divergence as `\alpha \downarrow 0^+` for fixed `\beta > 0` and `\sigma \ne 0`. -/
theorem tendsto_coloredPosVar_nhdsWithin_zero {beta sigma : ℝ}
    (hbeta : 0 < beta) (hsigma : sigma ≠ 0) :
    Tendsto (fun alpha ↦ coloredPosVar alpha beta sigma) (𝓝[>] (0 : ℝ)) atTop := by
  have hc : 0 < sigma ^ 2 / (2 * beta) := by positivity
  have hprod : Tendsto (fun alpha : ℝ ↦ alpha * (alpha + beta)) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using ((by fun_prop : Continuous fun a : ℝ ↦
      a * (a + beta)).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))),
      by filter_upwards [self_mem_nhdsWithin] with a ha; exact mul_pos ha (add_pos ha hbeta)⟩
  refine ((tendsto_inv_nhdsGT_zero.comp hprod).const_mul_atTop hc).congr fun alpha ↦ ?_
  simp only [Function.comp_def, coloredPosVar_def, div_eq_mul_inv, mul_inv]; ring

/-- Convergence of lag-`\Delta` position autocorrelation to `1` as `\alpha \downarrow 0^+`. -/
theorem tendsto_coloredPosAutocorr_nhdsWithin_zero {beta : ℝ} (hbeta : 0 < beta) (Δ : ℝ) :
    Tendsto (fun alpha ↦ coloredPosAutocorr alpha beta Δ) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hev : (fun alpha ↦ coloredPosAutocorr alpha beta Δ) =ᶠ[𝓝[>] (0 : ℝ)] fun alpha ↦
      (alpha * Real.exp (-beta * Δ) - beta * Real.exp (-alpha * Δ)) / (alpha - beta) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hbeta)]
      with alpha (hlt : alpha < beta)
    exact coloredPosAutocorr_of_ne hlt.ne Δ
  refine Tendsto.congr' hev.symm ?_
  have hnum : Tendsto (fun alpha : ℝ ↦ alpha * Real.exp (-beta * Δ) - beta * Real.exp (-alpha * Δ))
      (𝓝[>] (0 : ℝ)) (𝓝 (-beta)) := by
    simpa using ((by fun_prop : Continuous fun a : ℝ ↦
      a * Real.exp (-beta * Δ) - beta * Real.exp (-a * Δ)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hden : Tendsto (fun alpha : ℝ ↦ alpha - beta) (𝓝[>] (0 : ℝ)) (𝓝 (-beta)) := by
    simpa using ((by fun_prop : Continuous fun a : ℝ ↦ a - beta).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hq := hnum.div hden (neg_ne_zero.mpr hbeta.ne')
  rw [div_self (neg_ne_zero.mpr hbeta.ne')] at hq; exact hq

/-- Integral representation of the colored-noise position autocorrelation:
`\mathrm{AC}_\Delta(X_t) = e^{-\alpha \Delta} +`
`\alpha \Delta \int_0^1 e^{-((1-s)\alpha + s\beta)\Delta}\,ds`. -/
theorem coloredPosAutocorr_eq_exp_add_integral (alpha beta Δ : ℝ) :
    coloredPosAutocorr alpha beta Δ = Real.exp (-alpha * Δ) + alpha * Δ *
      ∫ s in (0 : ℝ)..1, Real.exp (-((1 - s) * alpha + s * beta) * Δ) := by
  by_cases hab : alpha = beta
  · subst hab
    simp_rw [show ∀ s : ℝ, Real.exp (-((1 - s) * alpha + s * alpha) * Δ) = Real.exp (-alpha * Δ)
      from fun s ↦ by congr 1; ring, intervalIntegral.integral_const, sub_zero, one_smul,
      coloredPosAutocorr_self]; ring
  · by_cases hΔ : Δ = 0
    · subst hΔ; simp [coloredPosAutocorr_of_ne hab, sub_ne_zero.mpr hab]
    · have hsub : alpha - beta ≠ 0 := sub_ne_zero.mpr hab
      have hden : (alpha - beta) * Δ ≠ 0 := mul_ne_zero hsub hΔ
      let F : ℝ → ℝ := fun s ↦ Real.exp (-((1 - s) * alpha + s * beta) * Δ) / ((alpha - beta) * Δ)
      have hFd (s : ℝ) : HasDerivAt F (Real.exp (-((1 - s) * alpha + s * beta) * Δ)) s := by
        have harg : HasDerivAt (fun x : ℝ ↦ -((1 - x) * alpha + x * beta) * Δ)
            ((alpha - beta) * Δ) s := by
          rw [show (fun x : ℝ ↦ -((1 - x) * alpha + x * beta) * Δ) =
              fun x ↦ -alpha * Δ + ((alpha - beta) * Δ) * x by ext x; ring]
          simpa using ((hasDerivAt_id s).const_mul ((alpha - beta) * Δ)).const_add (-alpha * Δ)
        exact (harg.exp.div_const ((alpha - beta) * Δ)).congr_deriv (by field_simp)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hFd s)
        (Continuous.intervalIntegrable (by fun_prop) 0 1), coloredPosAutocorr_of_ne hab]
      simp only [F, sub_self, zero_mul, zero_add, one_mul, sub_zero, add_zero]; field_simp; ring

/-- Strict enhancement of colored-noise autocorrelation over white noise
(`\alpha > 0, \Delta > 0`). -/
theorem exp_lt_coloredPosAutocorr {alpha Δ : ℝ} (halpha : 0 < alpha) (beta : ℝ) (hΔ : 0 < Δ) :
    Real.exp (-alpha * Δ) < coloredPosAutocorr alpha beta Δ := by
  rw [coloredPosAutocorr_eq_exp_add_integral]
  have hint_pos : 0 < ∫ s in (0 : ℝ)..1, Real.exp (-((1 - s) * alpha + s * beta) * Δ) := by
    simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      zero_lt_one continuousOn_const (by fun_prop) (fun s _ ↦ (Real.exp_pos _).le)
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, Real.exp_pos _⟩
  have := mul_pos (mul_pos halpha hΔ) hint_pos; linarith

/-- Strict antitonicity of `coloredPosAutocorr alpha · Δ` on `ℝ` (`\alpha > 0, \Delta > 0`). -/
theorem strictAnti_coloredPosAutocorr {alpha Δ : ℝ} (halpha : 0 < alpha) (hΔ : 0 < Δ) :
    StrictAnti (fun beta ↦ coloredPosAutocorr alpha beta Δ) := by
  intro beta₁ beta₂ hlt; dsimp only
  rw [coloredPosAutocorr_eq_exp_add_integral, coloredPosAutocorr_eq_exp_add_integral]
  have hint_lt :
      (∫ s in (0 : ℝ)..1, Real.exp (-((1 - s) * alpha + s * beta₂) * Δ)) <
        ∫ s in (0 : ℝ)..1, Real.exp (-((1 - s) * alpha + s * beta₁) * Δ) :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      zero_lt_one (by fun_prop) (by fun_prop)
      (fun s hs ↦ Real.exp_le_exp.mpr (by nlinarith [mul_pos hs.1 hΔ, hlt]))
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, Real.exp_lt_exp.mpr (by nlinarith [hlt, hΔ])⟩
  have haΔ : 0 < alpha * Δ := mul_pos halpha hΔ; nlinarith

/-- Strict antitonicity of `coloredPosAutocorr alpha · Δ` on `(0, \infty)`
(`\alpha > 0, \Delta > 0`). -/
theorem strictAntiOn_coloredPosAutocorr {alpha Δ : ℝ} (halpha : 0 < alpha) (hΔ : 0 < Δ) :
    StrictAntiOn (fun beta ↦ coloredPosAutocorr alpha beta Δ) (Set.Ioi 0) :=
  (strictAnti_coloredPosAutocorr halpha hΔ).strictAntiOn _

/-- Variance-matched amplification identity: when baseline variances at `\alpha_0 > 0` match via
`\sigma_{\mathrm{white}}^2 = \sigma_{\mathrm{red}}^2 / (\beta(\alpha_0 + \beta))`, the colored
variance at `\alpha \ne 0` equals `(sigmaWhite^2/(2*alpha)) * ((alpha0 + beta)/(alpha + beta))`. -/
theorem coloredPosVar_eq_matched {alpha alpha0 beta sigmaWhite sigmaRed : ℝ}
    (halpha0 : 0 < alpha0) (hbeta : 0 < beta) (halpha : alpha ≠ 0) (hab : alpha + beta ≠ 0)
    (hmatch : sigmaWhite ^ 2 = sigmaRed ^ 2 / (beta * (alpha0 + beta))) :
    coloredPosVar alpha0 beta sigmaRed = sigmaWhite ^ 2 / (2 * alpha0) ∧
      coloredPosVar alpha beta sigmaRed =
        (sigmaWhite ^ 2 / (2 * alpha)) * ((alpha0 + beta) / (alpha + beta)) := by
  have hb0 : beta ≠ 0 := hbeta.ne'; have ha0 : alpha0 ≠ 0 := halpha0.ne'
  have ha0b : alpha0 + beta ≠ 0 := by positivity
  have hred : sigmaRed ^ 2 = sigmaWhite ^ 2 * (beta * (alpha0 + beta)) := by rw [hmatch]; field_simp
  refine ⟨?_, ?_⟩ <;> simp only [coloredPosVar_def, hred] <;> field_simp

/-- Strict variance amplification over white noise
(`0 < \alpha < \alpha_0, \sigma_{\mathrm{white}} \ne 0`). -/
theorem coloredPosVar_gt_white_of_matched {alpha alpha0 beta sigmaWhite sigmaRed : ℝ}
    (halpha : 0 < alpha) (hlt : alpha < alpha0) (hbeta : 0 < beta) (hsigma : sigmaWhite ≠ 0)
    (hmatch : sigmaWhite ^ 2 = sigmaRed ^ 2 / (beta * (alpha0 + beta))) :
    sigmaWhite ^ 2 / (2 * alpha) < coloredPosVar alpha beta sigmaRed := by
  have halpha0 : 0 < alpha0 := halpha.trans hlt; have hab : alpha + beta ≠ 0 := by positivity
  rw [(coloredPosVar_eq_matched halpha0 hbeta halpha.ne' hab hmatch).2]
  have hvar : 0 < sigmaWhite ^ 2 / (2 * alpha) := by positivity
  have hfac : 1 < (alpha0 + beta) / (alpha + beta) := (one_lt_div (by positivity)).mpr (by linarith)
  simpa using mul_lt_mul_of_pos_left hfac hvar

/-- For `0 < \alpha < \alpha_0`, `(\alpha_0 + \beta)/(\alpha + \beta)` is strictly decreasing in
`\beta > 0`. -/
theorem strictAntiOn_coloredAmplificationFactor {alpha alpha0 : ℝ}
    (halpha : 0 < alpha) (hlt : alpha < alpha0) :
    StrictAntiOn (fun beta ↦ (alpha0 + beta) / (alpha + beta)) (Set.Ioi 0) := by
  intro beta₁ hb1 beta₂ hb2 h12
  have d1 : 0 < alpha + beta₁ := add_pos halpha hb1
  have d2 : 0 < alpha + beta₂ := add_pos halpha hb2
  rw [div_lt_div_iff₀ d2 d1]; nlinarith

end AutocovarianceAndEWS

end Papers.arxiv_2609_01164

end
end
