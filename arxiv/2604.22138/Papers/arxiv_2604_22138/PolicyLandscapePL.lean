module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jhojan A. Rodriguez-Gil, César A. Uribe,
   "Training Dynamics and Induced Preconditioning of ReLU Policy Gradient for Scalar LQR",
   arXiv:2604.22138 (v2), https://arxiv.org/abs/2604.22138. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2604_22138.PolicyLandscapeSmooth

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Quadratic Growth, Polyak–Łojasiewicz Inequality, and Uniform Gradient Bound

This module formalizes Lemma 2(ii)–(iv) (`\label{lemma_J_geometry}`), Eq. `\label{eq_exact_gap}`,
Eq. `\label{eq_explicit_pl}`, and Eq. `\label{eq_cgrad}` from Section 3
(`\label{section_policy_level}`) of Jhojan A. Rodriguez-Gil and César A. Uribe, *Training Dynamics
and Induced Preconditioning of ReLU Policy Gradient for Scalar LQR* (`arXiv:2604.22138v2`,
`main.tex`, up to `\end{document}`), proved entirely under
standard Lean axioms:

- Lemma 2(ii): Exact performance-difference decomposition (`expectedCost_sub_optimal_eq`, Eq.
  `\label{eq_exact_gap}`) and quadratic growth lower bound around `optimalTwoGain`
  (`expectedCost_sub_optimal_ge`).
- Lemma 2(iii): Polyak–Łojasiewicz inequality (`plConstant`, `plConstant_pos`,
  `plConstant_pos_of_margin`, `plConstant_le_lipschitz`, `policyGrad_norm_sq_ge_pl`, Eq.
  `\label{eq_explicit_pl}`), stationarity and quadratic gradient upper bound
  (`policyGrad_optimalTwoGain`, `gradUpperConst`, `gradUpperConst_pos`,
  `policyGrad_norm_sq_le_gradUpperConst`, Eq. `\label{eq_cgrad}`), and geometric convergence of
  policy-level gradient descent (`policyGDIter`, `policyGD_cost_gap_le`,
  `policyGD_tendsto_optimal`).
- Lemma 2(iv): Uniform Euclidean norm bound on `policyGrad` across `safeSet a b δ`
  (`maxPolicyGradNorm`, `maxPolicyGradNorm_pos`, `norm_policyGrad_le_maxPolicyGradNorm`, Eq.
  `\label{eq_grad_ingredients}`).

## Main declarations

- `Papers.«arxiv-2604.22138».expectedCost_sub_optimal_eq`,
  `Papers.«arxiv-2604.22138».expectedCost_sub_optimal_ge`.
- `Papers.«arxiv-2604.22138».plConstant`,
  `Papers.«arxiv-2604.22138».plConstant_pos`,
  `Papers.«arxiv-2604.22138».plConstant_pos_of_margin`,
  `Papers.«arxiv-2604.22138».plConstant_le_lipschitz`,
  `Papers.«arxiv-2604.22138».policyGrad_norm_sq_ge_pl`,
  `Papers.«arxiv-2604.22138».policyGrad_optimalTwoGain`,
  `Papers.«arxiv-2604.22138».gradUpperConst`,
  `Papers.«arxiv-2604.22138».gradUpperConst_pos`,
  `Papers.«arxiv-2604.22138».policyGrad_norm_sq_le_gradUpperConst`,
  `Papers.«arxiv-2604.22138».policyGDIter`,
  `Papers.«arxiv-2604.22138».policyGD_cost_gap_le`,
  `Papers.«arxiv-2604.22138».policyGD_tendsto_optimal`.
- `Papers.«arxiv-2604.22138».maxPolicyGradNorm`,
  `Papers.«arxiv-2604.22138».maxPolicyGradNorm_pos`,
  `Papers.«arxiv-2604.22138».norm_policyGrad_le_maxPolicyGradNorm`.

## Source correspondence

- `main.tex` (Section 3 `\label{section_policy_level}`, Lemma 2
  `\label{lemma_J_geometry}`):
  - Lemma 2(ii), Eq. `\label{eq_exact_gap}`: `expectedCost_sub_optimal_eq`,
    `expectedCost_sub_optimal_ge`.
  - Lemma 2(iii), Eq. `\label{eq_explicit_pl}`, Eq. `\label{eq_cgrad}`: `plConstant`,
    `plConstant_pos`, `plConstant_pos_of_margin`, `plConstant_le_lipschitz`,
    `policyGrad_norm_sq_ge_pl`, `policyGrad_optimalTwoGain`, `gradUpperConst`, `gradUpperConst_pos`,
    `policyGrad_norm_sq_le_gradUpperConst`, `policyGDIter`, `policyGD_cost_gap_le`,
    `policyGD_tendsto_optimal`.
  - Lemma 2(iv), Eq. `\label{eq_grad_ingredients}`: `maxPolicyGradNorm`, `maxPolicyGradNorm_pos`,
    `norm_policyGrad_le_maxPolicyGradNorm`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Real Topology
open scoped Matrix BigOperators InnerProductSpace

namespace Papers.arxiv_2604_22138

/-! ### Lemma 2(ii): Exact performance difference and quadratic growth around `optimalTwoGain` -/

/-- **Lemma 2(ii) (`lemma_J_geometry`), exact performance-difference identity**
(Eq. `eq_exact_gap`): for every `μ ∈ safeSet a b δ`,
`𝓙_ρ(μ) - 𝓙_ρ(μ⋆) = (r + γ b^2 P⋆) * (d₁(μ) (K₁ - K⋆)^2 + d₂(μ) (K₂ - K⋆)^2)`. -/
theorem expectedCost_sub_optimal_eq {a b q r γ σ₁Sq σ₂Sq δ δ₀ : ℝ} {ρ : Measure ℝ}
    (hρ : HasInitialMoments ρ σ₁Sq σ₂Sq) (hb : b ≠ 0) (hq : 0 < q) (hr : 0 < r)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hδ0 : 0 < δ) (hδ2 : δ < 2)
    (hδ_le : δ ≤ δ₀) (hopt : |a + b * optimalGain a b q r γ| ≤ 1 - δ₀)
    {μ : EuclideanSpace ℝ (Fin 2)} (hμ : μ ∈ safeSet a b δ) :
    expectedCost a b q r γ ρ (twoGainPolicy μ) -
        expectedCost a b q r γ ρ (twoGainPolicy (optimalTwoGain a b q r γ)) =
      (r + γ * b ^ 2 * riccatiCoeff a b q r γ) *
        (posOccupancyMoment a b γ ρ μ * (μ 0 - optimalGain a b q r γ) ^ 2 +
          negOccupancyMoment a b γ ρ μ * (μ 1 - optimalGain a b q r γ) ^ 2) := by
  have ha_μ := safeSet_contraction_lt_one hγ0.le hγ1 hδ0 hδ2 hμ
  have hδ₀_pos : 0 < δ₀ := hδ0.trans_le hδ_le
  rw [expectedCost_twoGainPolicy hρ hγ0.le ha_μ.1 ha_μ.2,
    expectedCost_optimalTwoGain_of_margin hρ hb hq hr hγ0 hγ1 hδ₀_pos hopt,
    totalSecondMoment_def]
  let M : Matrix (Fin 2) (Fin 2) ℝ := 1 - γ • closedLoopTransitionMatrix a b μ
  let D : Fin 2 → ℝ := fun i ↦ valueCoeffVec a b q r γ μ i - riccatiCoeff a b q r γ
  let rhs : Fin 2 → ℝ := (r + γ * b ^ 2 * riccatiCoeff a b q r γ) •
    ![(μ 0 - optimalGain a b q r γ) ^ 2, (μ 1 - optimalGain a b q r γ) ^ 2]
  have hsys : M *ᵥ D = rhs :=
    one_sub_transitionMatrix_mulVec_sub_riccati hb hq hr hγ0 ha_μ.1 ha_μ.2
  have hunit : IsUnit M.det := by
    dsimp [M]
    rw [transitionDet_eq_det]
    exact (transitionDet_pos hγ0.le ha_μ.1 ha_μ.2).ne'.isUnit
  have hD : D = M⁻¹ *ᵥ rhs := by
    rw [← hsys, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
  have hocc := occupancyMomentVec_eq hρ hγ0.le ha_μ.1 ha_μ.2
  have hdot : ![σ₁Sq, σ₂Sq] ⬝ᵥ D = occupancyMomentVec a b γ ρ μ ⬝ᵥ rhs := by
    calc
      ![σ₁Sq, σ₂Sq] ⬝ᵥ D = ![σ₁Sq, σ₂Sq] ⬝ᵥ (M⁻¹ *ᵥ rhs) := by rw [hD]
      _ = ((M⁻¹)ᵀ *ᵥ ![σ₁Sq, σ₂Sq]) ⬝ᵥ rhs := by
            simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.transpose_apply]
            ring
      _ = occupancyMomentVec a b γ ρ μ ⬝ᵥ rhs := by rw [← hocc]
  have hlhs :
      σ₁Sq * valueCoeff1 a b q r γ μ + σ₂Sq * valueCoeff2 a b q r γ μ -
        (σ₁Sq + σ₂Sq) * riccatiCoeff a b q r γ = ![σ₁Sq, σ₂Sq] ⬝ᵥ D := by
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, D,
      valueCoeffVec_zero, valueCoeffVec_one]
    ring
  have hrhs :
      occupancyMomentVec a b γ ρ μ ⬝ᵥ rhs =
        (r + γ * b ^ 2 * riccatiCoeff a b q r γ) *
          (posOccupancyMoment a b γ ρ μ * (μ 0 - optimalGain a b q r γ) ^ 2 +
            negOccupancyMoment a b γ ρ μ * (μ 1 - optimalGain a b q r γ) ^ 2) := by
    simp only [dotProduct, Fin.sum_univ_two, occupancyMomentVec_zero, occupancyMomentVec_one,
      rhs, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hlhs, hdot, hrhs]

/-- **Lemma 2(ii) (`lemma_J_geometry`), quadratic growth lower bound**:
for every `μ ∈ safeSet a b δ`,
`(r + γ b^2 P⋆) * minSecondMoment σ₁Sq σ₂Sq * ‖μ - μ⋆‖^2 ≤ 𝓙_ρ(μ) - 𝓙_ρ(μ⋆)`. -/
theorem expectedCost_sub_optimal_ge {a b q r γ σ₁Sq σ₂Sq δ δ₀ : ℝ} {ρ : Measure ℝ}
    (hρ : HasInitialMoments ρ σ₁Sq σ₂Sq) (hb : b ≠ 0) (hq : 0 < q) (hr : 0 < r)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hδ0 : 0 < δ) (hδ2 : δ < 2)
    (hδ_le : δ ≤ δ₀) (hopt : |a + b * optimalGain a b q r γ| ≤ 1 - δ₀)
    {μ : EuclideanSpace ℝ (Fin 2)} (hμ : μ ∈ safeSet a b δ) :
    (r + γ * b ^ 2 * riccatiCoeff a b q r γ) * minSecondMoment σ₁Sq σ₂Sq *
        ‖μ - optimalTwoGain a b q r γ‖ ^ 2 ≤
      expectedCost a b q r γ ρ (twoGainPolicy μ) -
        expectedCost a b q r γ ρ (twoGainPolicy (optimalTwoGain a b q r γ)) := by
  rw [expectedCost_sub_optimal_eq hρ hb hq hr hγ0 hγ1 hδ0 hδ2 hδ_le hopt hμ,
    norm_sub_sq_eq, optimalTwoGain_def, twoGain_apply_zero, twoGain_apply_one]
  have hP := riccatiCoeff_pos (a := a) hb hq hr hγ0
  have hC : 0 < r + γ * b ^ 2 * riccatiCoeff a b q r γ := by positivity
  have hc1 := posOccupancyMoment_ge_of_mem_safeSet hρ hγ0.le hγ1 hδ0 hδ2 hμ
  have hc2 := negOccupancyMoment_ge_of_mem_safeSet hρ hγ0.le hγ1 hδ0 hδ2 hμ
  have hmin1 : minSecondMoment σ₁Sq σ₂Sq ≤ posOccupancyMoment a b γ ρ μ :=
    (minSecondMoment_le_left σ₁Sq σ₂Sq).trans hc1
  have hmin2 : minSecondMoment σ₁Sq σ₂Sq ≤ negOccupancyMoment a b γ ρ μ :=
    (minSecondMoment_le_right σ₁Sq σ₂Sq).trans hc2
  have hsum_ge :
      minSecondMoment σ₁Sq σ₂Sq *
          ((μ 0 - optimalGain a b q r γ) ^ 2 + (μ 1 - optimalGain a b q r γ) ^ 2) ≤
        posOccupancyMoment a b γ ρ μ * (μ 0 - optimalGain a b q r γ) ^ 2 +
          negOccupancyMoment a b γ ρ μ * (μ 1 - optimalGain a b q r γ) ^ 2 := by
    have h0 := mul_le_mul_of_nonneg_right hmin1 (sq_nonneg (μ 0 - optimalGain a b q r γ))
    have h1 := mul_le_mul_of_nonneg_right hmin2 (sq_nonneg (μ 1 - optimalGain a b q r γ))
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum_ge hC.le
  linarith

/-! ### Lemma 2(iii): Polyak–Łojasiewicz inequality and policy-level gradient descent -/

/-- Explicit Polyak–Łojasiewicz constant
`α_μ = 2 * R⋆ / max (d₁(μ⋆) / (σ₁²)^2) (d₂(μ⋆) / (σ₂²)^2)` from Eq. (`eq_explicit_pl`). -/
def plConstant (a b q r γ σ₁Sq σ₂Sq : ℝ) (ρ : Measure ℝ) : ℝ :=
  let μ_opt := optimalTwoGain a b q r γ
  let R_star := r + γ * b ^ 2 * riccatiCoeff a b q r γ
  let d₁_star := posOccupancyMoment a b γ ρ μ_opt
  let d₂_star := negOccupancyMoment a b γ ρ μ_opt
  2 * R_star / max (d₁_star / σ₁Sq ^ 2) (d₂_star / σ₂Sq ^ 2)

/-- Defining formula for `plConstant`. -/
theorem plConstant_def (a b q r γ σ₁Sq σ₂Sq : ℝ) (ρ : Measure ℝ) :
    plConstant a b q r γ σ₁Sq σ₂Sq ρ =
      2 * (r + γ * b ^ 2 * riccatiCoeff a b q r γ) /
        max (posOccupancyMoment a b γ ρ (optimalTwoGain a b q r γ) / σ₁Sq ^ 2)
          (negOccupancyMoment a b γ ρ (optimalTwoGain a b q r γ) / σ₂Sq ^ 2) := rfl

private lemma optimalTwoGain_contraction_lt_one {a b q r γ : ℝ}
    (hγ1 : γ < 1) (hopt : |a + b * optimalGain a b q r γ| < 1) :
    γ * (a + b * optimalTwoGain a b q r γ 0) ^ 2 < 1 ∧
      γ * (a + b * optimalTwoGain a b q r γ 1) ^ 2 < 1 := by
  have hsq : (a + b * optimalGain a b q r γ) ^ 2 < 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (a + b * optimalGain a b q r γ)]
  have hlt : γ * (a + b * optimalGain a b q r γ) ^ 2 < 1 := by
    nlinarith [sq_nonneg (a + b * optimalGain a b q r γ)]
  simpa [optimalTwoGain_def] using And.intro hlt hlt

/-- Positivity of `plConstant a b q r γ σ₁Sq σ₂Sq ρ` when `HasInitialMoments ρ σ₁Sq σ₂Sq`,
`b ≠ 0`, `q, r > 0`, `0 < γ < 1`, and `|a + b * K⋆| < 1`. -/
theorem plConstant_pos {a b q r γ σ₁Sq σ₂Sq : ℝ} {ρ : Measure ℝ}
    (hρ : HasInitialMoments ρ σ₁Sq σ₂Sq) (hb : b ≠ 0) (hq : 0 < q) (hr : 0 < r)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hopt : |a + b * optimalGain a b q r γ| < 1) :
    0 < plConstant a b q r γ σ₁Sq σ₂Sq ρ := by
  have hP := riccatiCoeff_pos (a := a) hb hq hr hγ0
  have ha_opt := optimalTwoGain_contraction_lt_one (q := q) (r := r) hγ1 hopt
  have hd1 := posOccupancyMoment_ge hρ hγ0.le ha_opt.1 ha_opt.2
  have hσ₁ : 0 < σ₁Sq := hρ.1
  have hd1_pos : 0 < posOccupancyMoment a b γ ρ (optimalTwoGain a b q r γ) := hσ₁.trans_le hd1
  have hden_pos : 0 < max (posOccupancyMoment a b γ ρ (optimalTwoGain a b q r γ) / σ₁Sq ^ 2)
      (negOccupancyMoment a b γ ρ (optimalTwoGain a b q r γ) / σ₂Sq ^ 2) :=
    lt_max_of_lt_left (div_pos hd1_pos (sq_pos_of_pos hσ₁))
  rw [plConstant_def]
  positivity

/-- Margin-parameterized positivity of `plConstant a b q r γ σ₁Sq σ₂Sq ρ` assuming
`0 < δ₀` and `|a + b * K⋆| ≤ 1 - δ₀`. -/
theorem plConstant_pos_of_margin {a b q r γ σ₁Sq σ₂Sq δ₀ : ℝ} {ρ : Measure ℝ}
    (hρ : HasInitialMoments ρ σ₁Sq σ₂Sq) (hb : b ≠ 0) (hq : 0 < q) (hr : 0 < r)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hδ₀ : 0 < δ₀)
    (hopt : |a + b * optimalGain a b q r γ| ≤ 1 - δ₀) :
    0 < plConstant a b q r γ σ₁Sq σ₂Sq ρ :=
  plConstant_pos hρ hb hq hr hγ0 hγ1 (by linarith)

/-- Stationarity of the optimal linear LQR gain pair `μ⋆ = (K⋆, K⋆)`:
`policyGrad a b q r γ σ₁Sq σ₂Sq (optimalTwoGain a b q r γ) = 0`. -/
theorem policyGrad_optimalTwoGain {a b q r γ : ℝ} (hb : b ≠ 0) (hq : 0 < q) (hr : 0 < r)
    (hγ0 : 0 < γ) (σ₁Sq σ₂Sq : ℝ) :
    policyGrad a b q r γ σ₁Sq σ₂Sq (optimalTwoGain a b q r γ) = 0 := by
  set μ_opt := optimalTwoGain a b q r γ
  set P_opt := riccatiCoeff a b q r γ
  set K_opt := optimalGain a b q r γ
  have hP := riccatiCoeff_pos (a := a) hb hq hr hγ0
  have hden : r + γ * b ^ 2 * P_opt ≠ 0 := by positivity
  have hV := valueCoeff_optimalTwoGain (a := a) hb hq hr hγ0
  have hK_rel : (r + γ * b ^ 2 * P_opt) * K_opt + γ * a * b * P_opt = 0 := by
    rw [show K_opt = -(γ * a * b * P_opt) / (r + γ * b ^ 2 * P_opt) from optimalGain_def a b q r γ,
      mul_div_cancel₀ _ hden]
    ring
  have hmax_sub (z : ℝ) : max 0 z - max 0 (-z) = z := by
    rcases le_total 0 z with hz | hz
    · rw [max_eq_right hz, max_eq_left (neg_nonpos.mpr hz), sub_zero]
    · rw [max_eq_left hz, max_eq_right (neg_nonneg.mpr hz), zero_sub, neg_neg]
  have hrhs0 : ∀ i : Fin 2,
      stageCostVecDeriv r μ_opt i +
        γ • (transitionMatrixDeriv a b μ_opt i *ᵥ valueCoeffVec a b q r γ μ_opt) = 0 := by
    intro i; ext k
    fin_cases i <;> fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, stageCostVecDeriv,
        transitionMatrixDeriv, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        valueCoeffVec_zero, valueCoeffVec_one]
    · rw [hV.1, hV.2]
      simp only [μ_opt, optimalTwoGain_def, twoGain_apply_zero]
      calc
        2 * r * K_opt +
            γ * (2 * b * max 0 (a + b * K_opt) * P_opt + -2 * b * max 0 (-(a + b * K_opt)) * P_opt)
            = 2 * r * K_opt +
                2 * γ * b * P_opt * (max 0 (a + b * K_opt) - max 0 (-(a + b * K_opt))) := by ring
        _ = 2 * ((r + γ * b ^ 2 * P_opt) * K_opt + γ * a * b * P_opt) := by rw [hmax_sub]; ring
        _ = 0 := by rw [hK_rel, mul_zero]
    · ring
    · ring
    · rw [hV.1, hV.2]
      simp only [μ_opt, optimalTwoGain_def, twoGain_apply_one]
      calc
        2 * r * K_opt +
            γ * (-2 * b * max 0 (-(a + b * K_opt)) * P_opt + 2 * b * max 0 (a + b * K_opt) * P_opt)
            = 2 * r * K_opt +
                2 * γ * b * P_opt * (max 0 (a + b * K_opt) - max 0 (-(a + b * K_opt))) := by ring
        _ = 2 * ((r + γ * b ^ 2 * P_opt) * K_opt + γ * a * b * P_opt) := by rw [hmax_sub]; ring
        _ = 0 := by rw [hK_rel, mul_zero]
  have hdP0 : ∀ i : Fin 2, valueCoeffVecDeriv a b q r γ μ_opt i = 0 := fun i ↦ by
    rw [valueCoeffVecDeriv, hrhs0 i, Matrix.mulVec_zero]
  ext k
  fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, policyGrad_apply_zero, policyGrad_apply_one,
      hdP0 0, hdP0 1, Pi.zero_apply, mul_zero, add_zero, PiLp.zero_apply]

private lemma plConstant_le_two_mul_riccati_mul_sigma {a b q r γ σ₁Sq σ₂Sq : ℝ}
    {ρ : Measure ℝ} (hρ : HasInitialMoments ρ σ₁Sq σ₂Sq) (hb : b ≠ 0) (hq : 0 < q) (hr : 0 < r)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hopt : |a + b * optimalGain a b q r γ| < 1) :
    plConstant a b q r γ σ₁Sq σ₂Sq ρ ≤
      2 * (r + γ * b ^ 2 * riccatiCoeff a b q r γ) * σ₁Sq := by
  have hP := riccatiCoeff_pos (a := a) hb hq hr hγ0
  have ha_opt := optimalTwoGain_contraction_lt_one (q := q) (r := r) hγ1 hopt
  have hd1 := posOccupancyMoment_ge hρ hγ0.le ha_opt.1 ha_opt.2
  have hσ₁ : 0 < σ₁Sq := hρ.1
  set R_star := r + γ * b ^ 2 * riccatiCoeff a b q r γ
  set d₁_star := posOccupancyMoment a b γ ρ (optimalTwoGain a b q r γ)
  set d₂_star := negOccupancyMoment a b γ ρ (optimalTwoGain a b q r γ)
  have hinv_le : 1 / σ₁Sq ≤ d₁_star / σ₁Sq ^ 2 := by
    rw [show 1 / σ₁Sq = σ₁Sq / σ₁Sq ^ 2 by field_simp [hσ₁.ne']]
    exact div_le_div_of_nonneg_right hd1 (sq_nonneg σ₁Sq)
  have hden_ge : 1 / σ₁Sq ≤ max (d₁_star / σ₁Sq ^ 2) (d₂_star / σ₂Sq ^ 2) :=
    hinv_le.trans (le_max_left _ _)
  rw [plConstant_def]
  calc
    2 * R_star / max (d₁_star / σ₁Sq ^ 2) (d₂_star / σ₂Sq ^ 2)
        ≤ 2 * R_star / (1 / σ₁Sq) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
    _ = 2 * R_star * σ₁Sq := by field_simp [hσ₁.ne']

/-- **Lemma 2(iii) (`lemma_J_geometry`), PL constant vs. Lipschitz constant**:
every Lipschitz constant `L_μ ≥ 0` of `policyGrad` on `safeSet a b δ` (with `0 < δ < 2`,
`δ ≤ δ₀`, `|a + b * K⋆| ≤ 1 - δ₀`) satisfies `plConstant a b q r γ σ₁Sq σ₂Sq ρ ≤ L_μ`. -/
theorem plConstant_le_lipschitz {a b q r γ σ₁Sq σ₂Sq δ δ₀ L_μ : ℝ} {ρ : Measure ℝ}
    (hρ : HasInitialMoments ρ σ₁Sq σ₂Sq) (hb : b ≠ 0) (hq : 0 < q) (hr : 0 < r)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hδ0 : 0 < δ) (hδ2 : δ < 2)
    (hδ_le : δ ≤ δ₀) (hopt : |a + b * optimalGain a b q r γ| ≤ 1 - δ₀) (hL0 : 0 ≤ L_μ)
    (hLip : ∀ μ₁ ∈ safeSet a b δ, ∀ μ₂ ∈ safeSet a b δ,
      ‖policyGrad a b q r γ σ₁Sq σ₂Sq μ₁ - policyGrad a b q r γ σ₁Sq σ₂Sq μ₂‖ ≤
        L_μ * ‖μ₁ - μ₂‖) :
    plConstant a b q r γ σ₁Sq σ₂Sq ρ ≤ L_μ := by
  have hb_pos : 0 < |b| := abs_pos.mpr hb
  set K_opt := optimalGain a b q r γ
  set μ_opt := optimalTwoGain a b q r γ
  set t := (δ / 2) / |b|
  have ht_pos : 0 < t := div_pos (by linarith) hb_pos
  let μ₁ : EuclideanSpace ℝ (Fin 2) := twoGain (K_opt + t) K_opt
  have hopt_safe : μ_opt ∈ safeSet a b δ :=
    stabilizingSet_subset_safeSet hδ0.le (optimalTwoGain_mem_stabilizingSet hδ_le hopt)
  have hμ₁_safe : μ₁ ∈ safeSet a b δ := by
    rw [mem_safeSet, twoGain_apply_zero, twoGain_apply_one]
    have h0 : |a + b * (K_opt + t)| ≤ 1 - δ / 2 := by
      have hbt : |b * t| = δ / 2 := by
        rw [abs_mul]
        dsimp [t]
        rw [abs_div, abs_abs, abs_of_pos (by linarith : 0 < δ / 2), mul_div_cancel₀ _ hb_pos.ne']
      calc
        |a + b * (K_opt + t)| = |(a + b * K_opt) + b * t| := by ring_nf
        _ ≤ |a + b * K_opt| + |b * t| := abs_add_le _ _
        _ ≤ (1 - δ₀) + δ / 2 := by linarith [hopt, hbt]
        _ ≤ 1 - δ / 2 := by linarith
    have h1 : |a + b * K_opt| ≤ 1 - δ / 2 := by linarith
    exact ⟨h0, h1⟩
  have hupper := expectedCost_sub_le_linear_add_quad hρ hγ0.le hγ1 hδ0 hδ2 hL0 hLip
    hopt_safe hμ₁_safe
  rw [policyGrad_optimalTwoGain hb hq hr hγ0 σ₁Sq σ₂Sq, inner_zero_left, zero_add] at hupper
  have hnorm_sq : ‖μ₁ - μ_opt‖ ^ 2 = t ^ 2 := by
    rw [norm_sub_sq_eq]
    dsimp [μ₁, μ_opt]
    rw [optimalTwoGain_def, twoGain_apply_zero, twoGain_apply_one]
    ring
  rw [hnorm_sq] at hupper
  have hexact := expectedCost_sub_optimal_eq hρ hb hq hr hγ0 hγ1 hδ0 hδ2 hδ_le hopt hμ₁_safe
  have hsub_coords : (μ₁ 0 - K_opt) ^ 2 = t ^ 2 ∧ (μ₁ 1 - K_opt) ^ 2 = 0 := by
    simp only [μ₁, twoGain_apply_zero, twoGain_apply_one]
    constructor <;> ring
  rw [hsub_coords.1, hsub_coords.2, mul_zero, add_zero] at hexact
  have hP := riccatiCoeff_pos (a := a) hb hq hr hγ0
  set R_star := r + γ * b ^ 2 * riccatiCoeff a b q r γ
  have hR_pos : 0 < R_star := by positivity
  have hd1_ge := posOccupancyMoment_ge_of_mem_safeSet hρ hγ0.le hγ1 hδ0 hδ2 hμ₁_safe
  have hlow : R_star * σ₁Sq * t ^ 2 ≤
      expectedCost a b q r γ ρ (twoGainPolicy μ₁) -
        expectedCost a b q r γ ρ (twoGainPolicy μ_opt) := by
    rw [hexact]
    have h1 : R_star * σ₁Sq * t ^ 2 ≤ R_star * (posOccupancyMoment a b γ ρ μ₁ * t ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_right hd1_ge (sq_nonneg t)
      have hmul2 := mul_le_mul_of_nonneg_left hmul hR_pos.le
      linarith
    exact h1
  have hcomb : R_star * σ₁Sq * t ^ 2 ≤ (L_μ / 2) * t ^ 2 := hlow.trans hupper
  have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
  have hdiv : R_star * σ₁Sq ≤ L_μ / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hcomb (inv_nonneg.mpr ht2_pos.le),
      mul_inv_cancel₀ ht2_pos.ne']
  have h2R : 2 * R_star * σ₁Sq ≤ L_μ := by linarith
  have hδ₀_pos : 0 < δ₀ := hδ0.trans_le hδ_le
  have hpl_le := plConstant_le_two_mul_riccati_mul_sigma hρ hb hq hr hγ0 hγ1
    (by linarith : |a + b * K_opt| < 1)
  exact hpl_le.trans h2R

/-- **Lemma 2(iii) (`lemma_J_geometry`), Polyak–Łojasiewicz inequality**:
for every `μ ∈ safeSet a b δ`,
`(1 / 2) * ‖∇_μ 𝓙_ρ(μ)‖^2 ≥ plConstant a b q r γ σ₁Sq σ₂Sq ρ * (𝓙_ρ(μ) - 𝓙_ρ(μ⋆))`. -/
theorem policyGrad_norm_sq_ge_pl {a b q r γ σ₁Sq σ₂Sq δ δ₀ : ℝ} {ρ : Measure ℝ}
    (hρ : HasInitialMoments ρ σ₁Sq σ₂Sq) (hb : b ≠ 0) (hq : 0 < q) (hr : 0 < r)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hδ0 : 0 < δ) (hδ2 : δ < 2)
    (hδ_le : δ ≤ δ₀) (hopt : |a + b * optimalGain a b q r γ| ≤ 1 - δ₀)
    {μ : EuclideanSpace ℝ (Fin 2)} (hμ : μ ∈ safeSet a b δ) :
    (1 / 2) * ‖policyGrad a b q r γ σ₁Sq σ₂Sq μ‖ ^ 2 ≥
      plConstant a b q r γ σ₁Sq σ₂Sq ρ *
        (expectedCost a b q r γ ρ (twoGainPolicy μ) -
          expectedCost a b q r γ ρ (twoGainPolicy (optimalTwoGain a b q r γ))) := by
  have ha_μ := safeSet_contraction_lt_one hγ0.le hγ1 hδ0 hδ2 hμ
  have hopt_safe : optimalTwoGain a b q r γ ∈ safeSet a b δ :=
    stabilizingSet_subset_safeSet hδ0.le (optimalTwoGain_mem_stabilizingSet hδ_le hopt)
  have ha_opt := safeSet_contraction_lt_one hγ0.le hγ1 hδ0 hδ2 hopt_safe
  set μ_opt := optimalTwoGain a b q r γ
  set K_opt := optimalGain a b q r γ
  set P_opt := riccatiCoeff a b q r γ
  set R_star := r + γ * b ^ 2 * P_opt
  set P₁ := valueCoeff1 a b q r γ μ
  set P₂ := valueCoeff2 a b q r γ μ
  set d₁ := posOccupancyMoment a b γ ρ μ
  set d₂ := negOccupancyMoment a b γ ρ μ
  set d₁_star := posOccupancyMoment a b γ ρ μ_opt
  set d₂_star := negOccupancyMoment a b γ ρ μ_opt
  set g := policyGrad a b q r γ σ₁Sq σ₂Sq μ
  have hP_pos := riccatiCoeff_pos (a := a) hb hq hr hγ0
  have hR_pos : 0 < R_star := by positivity
  have hP_le := riccatiCoeff_le_valueCoeff hb hq hr hγ0 ha_μ.1 ha_μ.2
  have hsub := expectedCost_sub_eq_tsum_stateActionValue (q := q) (r := r) hρ hγ0.le
    ha_opt.1 ha_opt.2 ha_μ.1 ha_μ.2
  have hocc_props := occupancy_terms_properties hρ hγ0.le ha_opt.1 ha_opt.2
  let D₁ : ℝ :=
    halfLineActionRatio a b q r γ P₁ P₂ (μ 0) - halfLineActionRatio a b q r γ P₁ P₂ K_opt
  let D₂ : ℝ :=
    halfLineActionRatio a b q r γ P₂ P₁ (μ 1) - halfLineActionRatio a b q r γ P₂ P₁ K_opt
  have hpt (x : ℝ) :
      stateActionValue a b q r γ μ x (twoGainPolicy μ_opt x) -
        stateValue a b q r γ (twoGainPolicy μ) x =
      (-D₁) * (if 0 ≤ x then x ^ 2 else 0) + (-D₂) * (if x < 0 then x ^ 2 else 0) := by
    rw [stateValue_bellman (q := q) (r := r) hγ0.le ha_μ.1 ha_μ.2 x, ← stateActionValue_def]
    rcases lt_or_ge x 0 with hx | hx
    · have hnot : ¬ (0 ≤ x) := not_le.mpr hx
      rw [twoGainPolicy_of_neg μ hx, twoGainPolicy_of_neg μ_opt hx]
      simp only [μ_opt, optimalTwoGain_def, twoGain_apply_one, hnot, hx, ↓reduceIte, mul_zero,
        zero_add]
      rw [stateActionValue_mul_eq_halfLineActionRatio_of_nonpos hγ0.le ha_μ.1 ha_μ.2 hx.le
        K_opt, stateActionValue_mul_eq_halfLineActionRatio_of_nonpos hγ0.le ha_μ.1 ha_μ.2
        hx.le (μ 1)]
      dsimp [D₂, P₁, P₂]
      ring
    · have hnot : ¬ (x < 0) := not_lt.mpr hx
      rw [twoGainPolicy_of_nonneg μ hx, twoGainPolicy_of_nonneg μ_opt hx]
      simp only [μ_opt, optimalTwoGain_def, twoGain_apply_zero, hx, hnot, ↓reduceIte, mul_zero,
        add_zero]
      rw [stateActionValue_mul_eq_halfLineActionRatio_of_nonneg hγ0.le ha_μ.1 ha_μ.2 hx
        K_opt, stateActionValue_mul_eq_halfLineActionRatio_of_nonneg hγ0.le ha_μ.1 ha_μ.2
        hx (μ 0)]
      dsimp [D₁, P₁, P₂]
      ring
  let traj := fun t x₀ ↦ closedLoopTraj a b (twoGainPolicy μ_opt) x₀ t
  let ind_p : ℕ → ℝ → ℝ := fun t x₀ ↦ if 0 ≤ traj t x₀ then traj t x₀ ^ 2 else 0
  let ind_n : ℕ → ℝ → ℝ := fun t x₀ ↦ if traj t x₀ < 0 then traj t x₀ ^ 2 else 0
  have hint (t : ℕ) :
      (∫ x₀, (stateActionValue a b q r γ μ (traj t x₀) (twoGainPolicy μ_opt (traj t x₀)) -
        stateValue a b q r γ (twoGainPolicy μ) (traj t x₀)) ∂ρ) =
      (-D₁) * (∫ x₀, ind_p t x₀ ∂ρ) + (-D₂) * (∫ x₀, ind_n t x₀ ∂ρ) := by
    rw [show (fun x₀ : ℝ ↦ stateActionValue a b q r γ μ (traj t x₀)
          (twoGainPolicy μ_opt (traj t x₀)) -
        stateValue a b q r γ (twoGainPolicy μ) (traj t x₀)) = fun x₀ : ℝ ↦
          (-D₁) * ind_p t x₀ + (-D₂) * ind_n t x₀ from funext fun x₀ ↦ hpt (traj t x₀),
      integral_add ((hocc_props.1 t).const_mul _) ((hocc_props.2.1 t).const_mul _),
      integral_const_mul, integral_const_mul]
  have hterm : (fun t : ℕ ↦ γ ^ t * ∫ x₀, (stateActionValue a b q r γ μ (traj t x₀)
        (twoGainPolicy μ_opt (traj t x₀)) -
      stateValue a b q r γ (twoGainPolicy μ) (traj t x₀)) ∂ρ) = fun t : ℕ ↦
      (-D₁) * (γ ^ t * ∫ x₀, ind_p t x₀ ∂ρ) + (-D₂) * (γ ^ t * ∫ x₀, ind_n t x₀ ∂ρ) := by
    ext t; rw [hint t]; ring
  rw [hterm, Summable.tsum_add (hocc_props.2.2.1.mul_left _) (hocc_props.2.2.2.mul_left _),
    tsum_mul_left, tsum_mul_left] at hsub
  have hgap_eq :
      expectedCost a b q r γ ρ (twoGainPolicy μ) -
        expectedCost a b q r γ ρ (twoGainPolicy μ_opt) = d₁_star * D₁ + d₂_star * D₂ := by
    have hsub' : expectedCost a b q r γ ρ (twoGainPolicy μ) -
        expectedCost a b q r γ ρ (twoGainPolicy μ_opt) =
        D₁ * (∑' t : ℕ, γ ^ t * ∫ x₀, ind_p t x₀ ∂ρ) +
        D₂ * (∑' t : ℕ, γ ^ t * ∫ x₀, ind_n t x₀ ∂ρ) := by
      calc
        expectedCost a b q r γ ρ (twoGainPolicy μ) -
            expectedCost a b q r γ ρ (twoGainPolicy μ_opt)
            = -(expectedCost a b q r γ ρ (twoGainPolicy μ_opt) -
                expectedCost a b q r γ ρ (twoGainPolicy μ)) := by ring
        _ = -((-D₁) * (∑' t : ℕ, γ ^ t * ∫ x₀, ind_p t x₀ ∂ρ) +
              (-D₂) * (∑' t : ℕ, γ ^ t * ∫ x₀, ind_n t x₀ ∂ρ)) := by rw [hsub]
        _ = _ := by ring
    rw [hsub', show (∑' t : ℕ, γ ^ t * ∫ x₀, ind_p t x₀ ∂ρ) = d₁_star from
        (posOccupancyMoment_def a b γ ρ μ_opt).symm,
      show (∑' t : ℕ, γ ^ t * ∫ x₀, ind_n t x₀ ∂ρ) = d₂_star from
        (negOccupancyMoment_def a b γ ρ μ_opt).symm]
    ring
  have hd1_ge : σ₁Sq ≤ d₁ := posOccupancyMoment_ge hρ hγ0.le ha_μ.1 ha_μ.2
  have hd2_ge : σ₂Sq ≤ d₂ := negOccupancyMoment_ge hρ hγ0.le ha_μ.1 ha_μ.2
  have hσ₁ : 0 < σ₁Sq := hρ.1
  have hσ₂ : 0 < σ₂Sq := hρ.2.1
  have hd1_pos : 0 < d₁ := hσ₁.trans_le hd1_ge
  have hd2_pos : 0 < d₂ := hσ₂.trans_le hd2_ge
  have hg0 := policyGrad_apply_zero_eq_occupancy (q := q) (r := r) hρ hγ0.le ha_μ.1 ha_μ.2
  have hg1 := policyGrad_apply_one_eq_occupancy (q := q) (r := r) hρ hγ0.le ha_μ.1 ha_μ.2
  have hD1_le : D₁ ≤ (g 0 ^ 2 / (4 * R_star)) / σ₁Sq ^ 2 := by
    have hsc := halfLineActionRatio_sub_le (a := a) (b := b) (q := q) (r := r) hγ0.le
      hP_le.1 hP_le.2 hR_pos (μ 0) K_opt
    have hder : 2 * (r * μ 0 + γ * b * (a + b * μ 0) *
        (if 0 ≤ a + b * μ 0 then P₁ else P₂)) = g 0 / d₁ := by
      have hg0' : g 0 = 2 * d₁ * (r * μ 0 + γ * b * (a + b * μ 0) *
          (if 0 ≤ a + b * μ 0 then P₁ else P₂)) := by
        simpa [g, d₁, P₁, P₂, nextValueCoeff_zero] using hg0
      rw [hg0']
      field_simp [hd1_pos.ne']
    have hdiv_le : (g 0 / d₁) ^ 2 / (4 * R_star) ≤ (g 0 ^ 2 / (4 * R_star)) / σ₁Sq ^ 2 := by
      rw [show (g 0 / d₁) ^ 2 / (4 * R_star) = (g 0 ^ 2 / (4 * R_star)) / d₁ ^ 2 by ring]
      exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hσ₁)
        (sq_le_sq' (by linarith) hd1_ge)
    change D₁ ≤ _
    dsimp [D₁]
    rw [hder] at hsc
    exact hsc.trans hdiv_le
  have hD2_le : D₂ ≤ (g 1 ^ 2 / (4 * R_star)) / σ₂Sq ^ 2 := by
    have hsc := halfLineActionRatio_sub_le (a := a) (b := b) (q := q) (r := r) hγ0.le
      hP_le.2 hP_le.1 hR_pos (μ 1) K_opt
    have hder : 2 * (r * μ 1 + γ * b * (a + b * μ 1) *
        (if 0 ≤ a + b * μ 1 then P₂ else P₁)) = g 1 / d₂ := by
      have hg1' : g 1 = 2 * d₂ * (r * μ 1 + γ * b * (a + b * μ 1) *
          (if 0 ≤ a + b * μ 1 then P₂ else P₁)) := by
        simpa [g, d₂, P₁, P₂, nextValueCoeff_one] using hg1
      rw [hg1']
      field_simp [hd2_pos.ne']
    have hdiv_le : (g 1 / d₂) ^ 2 / (4 * R_star) ≤ (g 1 ^ 2 / (4 * R_star)) / σ₂Sq ^ 2 := by
      rw [show (g 1 / d₂) ^ 2 / (4 * R_star) = (g 1 ^ 2 / (4 * R_star)) / d₂ ^ 2 by ring]
      exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hσ₂)
        (sq_le_sq' (by linarith) hd2_ge)
    change D₂ ≤ _
    dsimp [D₂]
    rw [hder] at hsc
    exact hsc.trans hdiv_le
  have hd1_star_ge := posOccupancyMoment_ge hρ hγ0.le ha_opt.1 ha_opt.2
  have hd2_star_ge := negOccupancyMoment_ge hρ hγ0.le ha_opt.1 ha_opt.2
  have hd1_star_pos : 0 < d₁_star := hσ₁.trans_le hd1_star_ge
  have hd2_star_pos : 0 < d₂_star := hσ₂.trans_le hd2_star_ge
  set M_den := max (d₁_star / σ₁Sq ^ 2) (d₂_star / σ₂Sq ^ 2)
  have hM_pos : 0 < M_den := lt_max_of_lt_left (div_pos hd1_star_pos (sq_pos_of_pos hσ₁))
  have ht1 : d₁_star * D₁ ≤ M_den * (g 0 ^ 2 / (4 * R_star)) := by
    calc
      d₁_star * D₁ ≤ d₁_star * ((g 0 ^ 2 / (4 * R_star)) / σ₁Sq ^ 2) :=
        mul_le_mul_of_nonneg_left hD1_le hd1_star_pos.le
      _ = (d₁_star / σ₁Sq ^ 2) * (g 0 ^ 2 / (4 * R_star)) := by ring
      _ ≤ M_den * (g 0 ^ 2 / (4 * R_star)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have ht2 : d₂_star * D₂ ≤ M_den * (g 1 ^ 2 / (4 * R_star)) := by
    calc
      d₂_star * D₂ ≤ d₂_star * ((g 1 ^ 2 / (4 * R_star)) / σ₂Sq ^ 2) :=
        mul_le_mul_of_nonneg_left hD2_le hd2_star_pos.le
      _ = (d₂_star / σ₂Sq ^ 2) * (g 1 ^ 2 / (4 * R_star)) := by ring
      _ ≤ M_den * (g 1 ^ 2 / (4 * R_star)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hgap_le :
      expectedCost a b q r γ ρ (twoGainPolicy μ) -
        expectedCost a b q r γ ρ (twoGainPolicy μ_opt) ≤
      (M_den / (4 * R_star)) * ‖g‖ ^ 2 := by
    rw [hgap_eq, norm_sq_twoGain_eq]
    have hsum := add_le_add ht1 ht2
    linarith [show M_den * (g 0 ^ 2 / (4 * R_star)) + M_den * (g 1 ^ 2 / (4 * R_star)) =
      (M_den / (4 * R_star)) * (g 0 ^ 2 + g 1 ^ 2) by ring]
  have hpl_eq : plConstant a b q r γ σ₁Sq σ₂Sq ρ = 2 * R_star / M_den := rfl
  have hpl_pos : 0 < plConstant a b q r γ σ₁Sq σ₂Sq ρ := by rw [hpl_eq]; positivity
  rw [ge_iff_le]
  calc
    plConstant a b q r γ σ₁Sq σ₂Sq ρ *
        (expectedCost a b q r γ ρ (twoGainPolicy μ) -
          expectedCost a b q r γ ρ (twoGainPolicy μ_opt))
        ≤ plConstant a b q r γ σ₁Sq σ₂Sq ρ * ((M_den / (4 * R_star)) * ‖g‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hgap_le hpl_pos.le
    _ = (1 / 2) * ‖g‖ ^ 2 := by
          rw [hpl_eq]
          field_simp [hM_pos.ne', hR_pos.ne']
          ring

/-- Quadratic gradient upper-bound constant
`C_grad = L_μ^2 / ((r + γ * b^2 * P⋆) * minSecondMoment σ₁Sq σ₂Sq)` (Eq. `eq_cgrad`). -/
def gradUpperConst (a b q r γ σ₁Sq σ₂Sq L_μ : ℝ) : ℝ :=
  L_μ ^ 2 / ((r + γ * b ^ 2 * riccatiCoeff a b q r γ) * minSecondMoment σ₁Sq σ₂Sq)

/-- Defining formula for `gradUpperConst`. -/
theorem gradUpperConst_def (a b q r γ σ₁Sq σ₂Sq L_μ : ℝ) :
    gradUpperConst a b q r γ σ₁Sq σ₂Sq L_μ =
      L_μ ^ 2 / ((r + γ * b ^ 2 * riccatiCoeff a b q r γ) * minSecondMoment σ₁Sq σ₂Sq) := rfl

/-- Positivity of `gradUpperConst a b q r γ σ₁Sq σ₂Sq L_μ` when `b ≠ 0`,
`q, r, γ, σ₁Sq, σ₂Sq, L_μ > 0`. -/
theorem gradUpperConst_pos {a b q r γ σ₁Sq σ₂Sq L_μ : ℝ} (hb : b ≠ 0) (hq : 0 < q) (hr : 0 < r)
    (hγ0 : 0 < γ) (hσ₁ : 0 < σ₁Sq) (hσ₂ : 0 < σ₂Sq) (hL : 0 < L_μ) :
    0 < gradUpperConst a b q r γ σ₁Sq σ₂Sq L_μ := by
  rw [gradUpperConst_def]
  have hP := riccatiCoeff_pos (a := a) hb hq hr hγ0
  have hmin := minSecondMoment_pos hσ₁ hσ₂
  positivity

/-- **Lemma 2 (`lemma_J_geometry`), quadratic gradient upper bound (Eq. `eq_cgrad`)**:
for every `μ ∈ safeSet a b δ`,
`‖∇_μ 𝓙_ρ(μ)‖^2 ≤ C_grad * (𝓙_ρ(μ) - 𝓙_ρ(μ⋆))`. -/
theorem policyGrad_norm_sq_le_gradUpperConst {a b q r γ σ₁Sq σ₂Sq δ δ₀ L_μ : ℝ} {ρ : Measure ℝ}
    (hρ : HasInitialMoments ρ σ₁Sq σ₂Sq) (hb : b ≠ 0) (hq : 0 < q) (hr : 0 < r)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hδ0 : 0 < δ) (hδ2 : δ < 2)
    (hδ_le : δ ≤ δ₀) (hopt : |a + b * optimalGain a b q r γ| ≤ 1 - δ₀) (hL0 : 0 ≤ L_μ)
    (hLip : ∀ μ₁ ∈ safeSet a b δ, ∀ μ₂ ∈ safeSet a b δ,
      ‖policyGrad a b q r γ σ₁Sq σ₂Sq μ₁ - policyGrad a b q r γ σ₁Sq σ₂Sq μ₂‖ ≤
        L_μ * ‖μ₁ - μ₂‖)
    {μ : EuclideanSpace ℝ (Fin 2)} (hμ : μ ∈ safeSet a b δ) :
    ‖policyGrad a b q r γ σ₁Sq σ₂Sq μ‖ ^ 2 ≤
      gradUpperConst a b q r γ σ₁Sq σ₂Sq L_μ *
        (expectedCost a b q r γ ρ (twoGainPolicy μ) -
          expectedCost a b q r γ ρ (twoGainPolicy (optimalTwoGain a b q r γ))) := by
  have hopt_safe : optimalTwoGain a b q r γ ∈ safeSet a b δ :=
    stabilizingSet_subset_safeSet hδ0.le (optimalTwoGain_mem_stabilizingSet hδ_le hopt)
  have hlip_opt : ‖policyGrad a b q r γ σ₁Sq σ₂Sq μ‖ ≤
      L_μ * ‖μ - optimalTwoGain a b q r γ‖ := by
    simpa [policyGrad_optimalTwoGain hb hq hr hγ0 σ₁Sq σ₂Sq] using
      hLip μ hμ (optimalTwoGain a b q r γ) hopt_safe
  have hgrad_sq : ‖policyGrad a b q r γ σ₁Sq σ₂Sq μ‖ ^ 2 ≤
      L_μ ^ 2 * ‖μ - optimalTwoGain a b q r γ‖ ^ 2 := by
    calc
      ‖policyGrad a b q r γ σ₁Sq σ₂Sq μ‖ ^ 2
          ≤ (L_μ * ‖μ - optimalTwoGain a b q r γ‖) ^ 2 :=
            sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL0 (norm_nonneg _)) |>.mpr hlip_opt
      _ = L_μ ^ 2 * ‖μ - optimalTwoGain a b q r γ‖ ^ 2 := by ring
  have hgap := expectedCost_sub_optimal_ge hρ hb hq hr hγ0 hγ1 hδ0 hδ2 hδ_le hopt hμ
  have hP := riccatiCoeff_pos (a := a) hb hq hr hγ0
  have hmin := hρ.minSecondMoment_pos
  set denom := (r + γ * b ^ 2 * riccatiCoeff a b q r γ) * minSecondMoment σ₁Sq σ₂Sq
  have hdenom : 0 < denom := by positivity
  rw [gradUpperConst_def]
  calc
    ‖policyGrad a b q r γ σ₁Sq σ₂Sq μ‖ ^ 2 ≤ L_μ ^ 2 * ‖μ - optimalTwoGain a b q r γ‖ ^ 2 :=
      hgrad_sq
    _ = (L_μ ^ 2 / denom) * (denom * ‖μ - optimalTwoGain a b q r γ‖ ^ 2) := by
          field_simp [hdenom.ne']
    _ ≤ (L_μ ^ 2 / denom) *
          (expectedCost a b q r γ ρ (twoGainPolicy μ) -
            expectedCost a b q r γ ρ (twoGainPolicy (optimalTwoGain a b q r γ))) := by gcongr

/-- Policy-level gradient descent iterates `μ_{k+1} = μ_k - ι • ∇_μ 𝓙_ρ(μ_k)`. -/
def policyGDIter (a b q r γ σ₁Sq σ₂Sq ι : ℝ) (μ₀ : EuclideanSpace ℝ (Fin 2)) :
    ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => μ₀
  | k + 1 =>
      policyGDIter a b q r γ σ₁Sq σ₂Sq ι μ₀ k -
        ι • policyGrad a b q r γ σ₁Sq σ₂Sq (policyGDIter a b q r γ σ₁Sq σ₂Sq ι μ₀ k)

/-- Defining formula for `policyGDIter`. -/
theorem policyGDIter_def (a b q r γ σ₁Sq σ₂Sq ι : ℝ) (μ₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    policyGDIter a b q r γ σ₁Sq σ₂Sq ι μ₀ k =
      Nat.rec μ₀ (fun _ μ ↦ μ - ι • policyGrad a b q r γ σ₁Sq σ₂Sq μ) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [policyGDIter, ih]

/-- Initial iterate `policyGDIter a b q r γ σ₁Sq σ₂Sq ι μ₀ 0 = μ₀`. -/
@[simp, grind =]
theorem policyGDIter_zero (a b q r γ σ₁Sq σ₂Sq ι : ℝ) (μ₀ : EuclideanSpace ℝ (Fin 2)) :
    policyGDIter a b q r γ σ₁Sq σ₂Sq ι μ₀ 0 = μ₀ := rfl

/-- Step recurrence `policyGDIter ... (k + 1) = μ_k - ι • policyGrad ... μ_k`. -/
@[simp, grind =]
theorem policyGDIter_succ (a b q r γ σ₁Sq σ₂Sq ι : ℝ) (μ₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    policyGDIter a b q r γ σ₁Sq σ₂Sq ι μ₀ (k + 1) =
      policyGDIter a b q r γ σ₁Sq σ₂Sq ι μ₀ k -
        ι • policyGrad a b q r γ σ₁Sq σ₂Sq (policyGDIter a b q r γ σ₁Sq σ₂Sq ι μ₀ k) := rfl

/-- **Lemma 2(ii)–(iii) (`lemma_J_geometry`), geometric cost-gap decay under policy GD**:
if `{μ_k} ⊂ safeSet a b δ` and `0 < ι ≤ 1 / L_μ`, then for all `k : ℕ`,
`𝓙_ρ(μ_k) - 𝓙_ρ(μ⋆) ≤ (1 - ι * α_μ)^k * (𝓙_ρ(μ₀) - 𝓙_ρ(μ⋆))`. -/
theorem policyGD_cost_gap_le {a b q r γ σ₁Sq σ₂Sq δ δ₀ L_μ ι : ℝ} {ρ : Measure ℝ}
    (hρ : HasInitialMoments ρ σ₁Sq σ₂Sq) (hb : b ≠ 0) (hq : 0 < q) (hr : 0 < r)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hδ0 : 0 < δ) (hδ2 : δ < 2)
    (hδ_le : δ ≤ δ₀) (hopt : |a + b * optimalGain a b q r γ| ≤ 1 - δ₀) (hL0 : 0 < L_μ)
    (hLip : ∀ μ₁ ∈ safeSet a b δ, ∀ μ₂ ∈ safeSet a b δ,
      ‖policyGrad a b q r γ σ₁Sq σ₂Sq μ₁ - policyGrad a b q r γ σ₁Sq σ₂Sq μ₂‖ ≤
        L_μ * ‖μ₁ - μ₂‖)
    (hι0 : 0 < ι) (hι_le : ι ≤ 1 / L_μ)
    {μ₀ : EuclideanSpace ℝ (Fin 2)}
    (hsafe : ∀ k : ℕ, policyGDIter a b q r γ σ₁Sq σ₂Sq ι μ₀ k ∈ safeSet a b δ)
    (k : ℕ) :
    expectedCost a b q r γ ρ (twoGainPolicy (policyGDIter a b q r γ σ₁Sq σ₂Sq ι μ₀ k)) -
        expectedCost a b q r γ ρ (twoGainPolicy (optimalTwoGain a b q r γ)) ≤
      (1 - ι * plConstant a b q r γ σ₁Sq σ₂Sq ρ) ^ k *
        (expectedCost a b q r γ ρ (twoGainPolicy μ₀) -
          expectedCost a b q r γ ρ (twoGainPolicy (optimalTwoGain a b q r γ))) := by
  let μ_seq := policyGDIter a b q r γ σ₁Sq σ₂Sq ι μ₀
  let μ_opt := optimalTwoGain a b q r γ
  let α := plConstant a b q r γ σ₁Sq σ₂Sq ρ
  let gap : ℕ → ℝ := fun n ↦
    expectedCost a b q r γ ρ (twoGainPolicy (μ_seq n)) -
      expectedCost a b q r γ ρ (twoGainPolicy μ_opt)
  have hιL : ι * L_μ ≤ 1 := (le_div_iff₀ hL0).mp hι_le
  have hα_le : α ≤ L_μ :=
    plConstant_le_lipschitz hρ hb hq hr hγ0 hγ1 hδ0 hδ2 hδ_le hopt hL0.le hLip
  have hrate_nn : 0 ≤ 1 - ι * α := by
    have hmul : ι * α ≤ ι * L_μ := mul_le_mul_of_nonneg_left hα_le hι0.le
    linarith
  have hstep (n : ℕ) : gap (n + 1) ≤ (1 - ι * α) * gap n := by
    have hdesc := expectedCost_sub_le_linear_add_quad hρ hγ0.le hγ1 hδ0 hδ2 hL0.le hLip
      (hsafe n) (hsafe (n + 1))
    have hdiff : μ_seq (n + 1) - μ_seq n = -(ι • policyGrad a b q r γ σ₁Sq σ₂Sq (μ_seq n)) := by
      simp [μ_seq, policyGDIter_succ]
    rw [hdiff, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_neg,
      norm_smul, Real.norm_eq_abs, abs_of_pos hι0] at hdesc
    have hquad_le :
        -(ι * ‖policyGrad a b q r γ σ₁Sq σ₂Sq (μ_seq n)‖ ^ 2) +
          (L_μ / 2) * (ι * ‖policyGrad a b q r γ σ₁Sq σ₂Sq (μ_seq n)‖) ^ 2 ≤
        -ι * ((1 / 2) * ‖policyGrad a b q r γ σ₁Sq σ₂Sq (μ_seq n)‖ ^ 2) := by
      rw [show -(ι * ‖policyGrad a b q r γ σ₁Sq σ₂Sq (μ_seq n)‖ ^ 2) +
          (L_μ / 2) * (ι * ‖policyGrad a b q r γ σ₁Sq σ₂Sq (μ_seq n)‖) ^ 2 =
        -(ι * (1 - ι * L_μ / 2) * ‖policyGrad a b q r γ σ₁Sq σ₂Sq (μ_seq n)‖ ^ 2) by ring]
      have h12 : 1 / 2 ≤ 1 - ι * L_μ / 2 := by linarith
      have hnn : 0 ≤ ι * ‖policyGrad a b q r γ σ₁Sq σ₂Sq (μ_seq n)‖ ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_right h12 hnn
      linarith
    have hpl := policyGrad_norm_sq_ge_pl hρ hb hq hr hγ0 hγ1 hδ0 hδ2 hδ_le hopt (hsafe n)
    have hpl_mul := mul_le_mul_of_nonneg_left hpl hι0.le
    dsimp [gap]; linarith
  change gap k ≤ (1 - ι * α) ^ k * gap 0
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      gap (k + 1) ≤ (1 - ι * α) * gap k := hstep k
      _ ≤ (1 - ι * α) * ((1 - ι * α) ^ k * gap 0) := mul_le_mul_of_nonneg_left ih hrate_nn
      _ = (1 - ι * α) ^ (k + 1) * gap 0 := by rw [pow_succ']; ring

/-- **Lemma 2(ii)–(iii) (`lemma_J_geometry`), global convergence of policy-level GD**:
if `{μ_k} ⊂ safeSet a b δ` and `0 < ι ≤ 1 / L_μ`, then `μ_k → optimalTwoGain a b q r γ`. -/
theorem policyGD_tendsto_optimal {a b q r γ σ₁Sq σ₂Sq δ δ₀ L_μ ι : ℝ} {ρ : Measure ℝ}
    (hρ : HasInitialMoments ρ σ₁Sq σ₂Sq) (hb : b ≠ 0) (hq : 0 < q) (hr : 0 < r)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hδ0 : 0 < δ) (hδ2 : δ < 2)
    (hδ_le : δ ≤ δ₀) (hopt : |a + b * optimalGain a b q r γ| ≤ 1 - δ₀) (hL0 : 0 < L_μ)
    (hLip : ∀ μ₁ ∈ safeSet a b δ, ∀ μ₂ ∈ safeSet a b δ,
      ‖policyGrad a b q r γ σ₁Sq σ₂Sq μ₁ - policyGrad a b q r γ σ₁Sq σ₂Sq μ₂‖ ≤
        L_μ * ‖μ₁ - μ₂‖)
    (hι0 : 0 < ι) (hι_le : ι ≤ 1 / L_μ)
    {μ₀ : EuclideanSpace ℝ (Fin 2)}
    (hsafe : ∀ k : ℕ, policyGDIter a b q r γ σ₁Sq σ₂Sq ι μ₀ k ∈ safeSet a b δ) :
    Tendsto (policyGDIter a b q r γ σ₁Sq σ₂Sq ι μ₀) atTop (nhds (optimalTwoGain a b q r γ)) := by
  let μ_seq := policyGDIter a b q r γ σ₁Sq σ₂Sq ι μ₀
  let μ_opt := optimalTwoGain a b q r γ
  let α := plConstant a b q r γ σ₁Sq σ₂Sq ρ
  let gap : ℕ → ℝ := fun n ↦
    expectedCost a b q r γ ρ (twoGainPolicy (μ_seq n)) -
      expectedCost a b q r γ ρ (twoGainPolicy μ_opt)
  have hδ₀_pos : 0 < δ₀ := hδ0.trans_le hδ_le
  have hα_pos : 0 < α := plConstant_pos_of_margin hρ hb hq hr hγ0 hγ1 hδ₀_pos hopt
  have hα_le : α ≤ L_μ :=
    plConstant_le_lipschitz hρ hb hq hr hγ0 hγ1 hδ0 hδ2 hδ_le hopt hL0.le hLip
  have hιL : ι * L_μ ≤ 1 := (le_div_iff₀ hL0).mp hι_le
  have hrate_nn : 0 ≤ 1 - ι * α := by
    have hmul : ι * α ≤ ι * L_μ := mul_le_mul_of_nonneg_left hα_le hι0.le
    linarith
  have hP := riccatiCoeff_pos (a := a) hb hq hr hγ0
  have hmin := hρ.minSecondMoment_pos
  set c := (r + γ * b ^ 2 * riccatiCoeff a b q r γ) * minSecondMoment σ₁Sq σ₂Sq
  have hc_pos : 0 < c := by positivity
  have hgap_nn (n : ℕ) : 0 ≤ gap n :=
    (by positivity : 0 ≤ c * ‖μ_seq n - μ_opt‖ ^ 2).trans
      (expectedCost_sub_optimal_ge hρ hb hq hr hγ0 hγ1 hδ0 hδ2 hδ_le hopt (hsafe n))
  have hdecay :=
    policyGD_cost_gap_le hρ hb hq hr hγ0 hγ1 hδ0 hδ2 hδ_le hopt hL0 hLip hι0 hι_le hsafe
  have hgap_lim : Tendsto gap atTop (nhds 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ (1 - ι * α) ^ n * gap 0) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hrate_nn
        (by linarith [mul_pos hι0 hα_pos])).mul_const (gap 0)
    exact squeeze_zero hgap_nn hdecay hpow
  have hnorm_sq_lim : Tendsto (fun n : ℕ ↦ ‖μ_seq n - μ_opt‖ ^ 2) atTop (nhds 0) := by
    have hdiv : Tendsto (fun n : ℕ ↦ gap n / c) atTop (nhds (0 / c)) := hgap_lim.div_const c
    rw [zero_div] at hdiv
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hdiv
    rw [le_div_iff₀ hc_pos]
    have hge := expectedCost_sub_optimal_ge hρ hb hq hr hγ0 hγ1 hδ0 hδ2 hδ_le hopt (hsafe n)
    dsimp [c, gap, μ_seq, μ_opt]; linarith
  have hnorm_lim : Tendsto (fun n : ℕ ↦ ‖μ_seq n - μ_opt‖) atTop (nhds 0) := by
    have hsqrt := hnorm_sq_lim.sqrt
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_lim

/-! ### Lemma 2(iv): Uniform gradient norm bound on `safeSet a b δ` -/

/-- Uniform Euclidean norm upper bound `G_max` on `policyGrad` over `safeSet a b δ`
(Lemma 2(iv) `\label{lemma_J_geometry}`). -/
def maxPolicyGradNorm (a b q r γ σ₁Sq σ₂Sq δ : ℝ) : ℝ :=
  2 * Real.sqrt 2 * totalSecondMoment σ₁Sq σ₂Sq *
    (r * maxGainBound a b δ + γ * |b| * (1 - δ / 2) * maxValueBound a b q r γ δ) /
    (1 - γ * (1 - δ / 2) ^ 2)

/-- Defining formula for `maxPolicyGradNorm`. -/
theorem maxPolicyGradNorm_def (a b q r γ σ₁Sq σ₂Sq δ : ℝ) :
    maxPolicyGradNorm a b q r γ σ₁Sq σ₂Sq δ =
      2 * Real.sqrt 2 * totalSecondMoment σ₁Sq σ₂Sq *
        (r * maxGainBound a b δ + γ * |b| * (1 - δ / 2) * maxValueBound a b q r γ δ) /
        (1 - γ * (1 - δ / 2) ^ 2) := rfl

/-- Positivity of `maxPolicyGradNorm a b q r γ σ₁Sq σ₂Sq δ` when `b ≠ 0`, `q ≥ 0`, `r > 0`,
`0 ≤ γ < 1`, `0 < δ < 2`, and `0 < σ₁Sq + σ₂Sq`. -/
theorem maxPolicyGradNorm_pos {a b q r γ σ₁Sq σ₂Sq δ : ℝ}
    (hb : b ≠ 0) (hq : 0 ≤ q) (hr : 0 < r) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hδ0 : 0 < δ) (hδ2 : δ < 2) (hσD : 0 < σ₁Sq + σ₂Sq) :
    0 < maxPolicyGradNorm a b q r γ σ₁Sq σ₂Sq δ := by
  rw [maxPolicyGradNorm_def, totalSecondMoment_def]
  have hbpos : 0 < |b| := abs_pos.mpr hb
  have hM0 : 0 < 1 - δ / 2 := by linarith
  have hM1 : 1 - δ / 2 < 1 := by linarith
  have hM2 : (1 - δ / 2) ^ 2 ≤ 1 := by nlinarith
  have hd0 : 0 < 1 - γ * (1 - δ / 2) ^ 2 := by nlinarith
  have hK : 0 < maxGainBound a b δ := by
    rw [maxGainBound_def]
    exact div_pos (by linarith [abs_nonneg a]) hbpos
  have hP : 0 ≤ maxValueBound a b q r γ δ := by
    rw [maxValueBound_def, maxStageCost_def]
    exact div_nonneg (by positivity) hd0.le
  positivity

/-- **Lemma 2(iv) (`lemma_J_geometry`), uniform gradient norm bound (Eq. `eq_grad_ingredients`)**:
for every `μ ∈ safeSet a b δ`, `‖∇_μ 𝓙_ρ(μ)‖_2 ≤ G_max`. -/
theorem norm_policyGrad_le_maxPolicyGradNorm {a b q r γ σ₁Sq σ₂Sq δ : ℝ}
    (hb : b ≠ 0) (hq : 0 ≤ q) (hr : 0 ≤ r) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hδ0 : 0 < δ) (hδ2 : δ < 2) (hσ₁ : 0 ≤ σ₁Sq) (hσ₂ : 0 ≤ σ₂Sq)
    {μ : EuclideanSpace ℝ (Fin 2)} (hμ : μ ∈ safeSet a b δ) :
    ‖policyGrad a b q r γ σ₁Sq σ₂Sq μ‖ ≤ maxPolicyGradNorm a b q r γ σ₁Sq σ₂Sq δ := by
  have ha := safeSet_contraction_lt_one hγ0 hγ1 hδ0 hδ2 hμ
  have hK := abs_gain_le_maxGainBound hb hμ
  have hP := valueCoeff_bounds hb hq hr hγ0 hγ1 hδ0 hδ2 hμ
  have hsafe := mem_safeSet.mp hμ
  set M := 1 - δ / 2
  have hM0 : 0 < M := by dsimp [M]; linarith
  have hM1 : M < 1 := by dsimp [M]; linarith
  set d₀ := 1 - γ * M ^ 2
  have hd₀ : 0 < d₀ := by
    have hM2 : M ^ 2 ≤ 1 := by nlinarith
    dsimp [d₀]
    nlinarith
  set K_max := maxGainBound a b δ
  set P_max := maxValueBound a b q r γ δ
  have hK_max0 : 0 ≤ K_max := (abs_nonneg (μ 0)).trans hK.1
  have hP_max0 : 0 ≤ P_max := hq.trans (hP.1.trans hP.2.2.1)
  have hP1_nn : 0 ≤ valueCoeff1 a b q r γ μ := hq.trans hP.1
  have hP2_nn : 0 ≤ valueCoeff2 a b q r γ μ := hq.trans hP.2.1
  set B_rhs := 2 * (r * K_max + γ * |b| * M * P_max)
  have hB_rhs0 : 0 ≤ B_rhs := by positivity
  have hrhs_bound (i r' : Fin 2) :
      |(stageCostVecDeriv r μ i +
          γ • (transitionMatrixDeriv a b μ i *ᵥ valueCoeffVec a b q r γ μ)) r'| ≤ B_rhs := by
    have h1 : |stageCostVecDeriv r μ i r'| ≤ 2 * r * K_max := by
      fin_cases i <;> fin_cases r' <;>
        simp only [Fin.zero_eta, Fin.mk_one, stageCostVecDeriv, Matrix.cons_val_zero,
          Matrix.cons_val_one, abs_zero]
      · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2), abs_of_nonneg hr]
        exact mul_le_mul_of_nonneg_left hK.1 (by positivity)
      · positivity
      · positivity
      · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2), abs_of_nonneg hr]
        exact mul_le_mul_of_nonneg_left hK.2 (by positivity)
    have hpair_le (k : Fin 2) (Q₁ Q₂ : ℝ) (hQ1 : 0 ≤ Q₁) (hQ2 : 0 ≤ Q₂)
        (hQ1' : Q₁ ≤ P_max) (hQ2' : Q₂ ≤ P_max) :
        |2 * b * max 0 (a + b * μ k) * Q₁ + -2 * b * max 0 (-(a + b * μ k)) * Q₂| ≤
          2 * |b| * M * P_max := by
      have hact_sum : max 0 (a + b * μ k) + max 0 (-(a + b * μ k)) = |a + b * μ k| := by
        rcases le_total 0 (a + b * μ k) with hk | hk
        · rw [max_eq_right hk, max_eq_left (neg_nonpos.mpr hk), add_zero, abs_of_nonneg hk]
        · rw [max_eq_left hk, max_eq_right (neg_nonneg.mpr hk), zero_add, abs_of_nonpos hk]
      calc
        |2 * b * max 0 (a + b * μ k) * Q₁ + -2 * b * max 0 (-(a + b * μ k)) * Q₂|
            ≤ |2 * b * max 0 (a + b * μ k) * Q₁| + |-2 * b * max 0 (-(a + b * μ k)) * Q₂| :=
              abs_add_le _ _
        _ = 2 * |b| * max 0 (a + b * μ k) * Q₁ + 2 * |b| * max 0 (-(a + b * μ k)) * Q₂ := by
              simp only [abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
                abs_of_nonneg (le_max_left (0 : ℝ) _), abs_of_nonneg hQ1, abs_of_nonneg hQ2]
        _ ≤ 2 * |b| * max 0 (a + b * μ k) * P_max + 2 * |b| * max 0 (-(a + b * μ k)) * P_max := by
              gcongr
        _ = 2 * |b| * (max 0 (a + b * μ k) + max 0 (-(a + b * μ k))) * P_max := by ring
        _ = 2 * |b| * |a + b * μ k| * P_max := by rw [hact_sum]
        _ ≤ 2 * |b| * M * P_max := by
              gcongr
              fin_cases k
              · exact hsafe.1
              · exact hsafe.2
    have h2 : |(transitionMatrixDeriv a b μ i *ᵥ valueCoeffVec a b q r γ μ) r'| ≤
        2 * |b| * M * P_max := by
      fin_cases i <;> fin_cases r' <;>
        simp only [Fin.zero_eta, Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          transitionMatrixDeriv, Matrix.of_apply, valueCoeffVec_zero, valueCoeffVec_one,
          zero_mul, add_zero, abs_zero]
      · exact hpair_le 0 _ _ hP1_nn hP2_nn hP.2.2.1 hP.2.2.2
      · positivity
      · positivity
      · rw [add_comm]
        exact hpair_le 1 _ _ hP2_nn hP1_nn hP.2.2.2 hP.2.2.1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      |stageCostVecDeriv r μ i r' +
          γ * (transitionMatrixDeriv a b μ i *ᵥ valueCoeffVec a b q r γ μ) r'|
          ≤ |stageCostVecDeriv r μ i r'| +
              |γ * (transitionMatrixDeriv a b μ i *ᵥ valueCoeffVec a b q r γ μ) r'| :=
            abs_add_le _ _
      _ = |stageCostVecDeriv r μ i r'| +
            γ * |(transitionMatrixDeriv a b μ i *ᵥ valueCoeffVec a b q r γ μ) r'| := by
          rw [abs_mul, abs_of_nonneg hγ0]
      _ ≤ 2 * r * K_max + γ * (2 * |b| * M * P_max) := by gcongr
      _ = B_rhs := by dsimp [B_rhs]; ring
  have hdP_bound (i j : Fin 2) : |valueCoeffVecDeriv a b q r γ μ i j| ≤ d₀⁻¹ * B_rhs := by
    rw [valueCoeffVecDeriv, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    set Mmat_inv := (1 - γ • closedLoopTransitionMatrix a b μ)⁻¹
    set rhs := stageCostVecDeriv r μ i +
      γ • (transitionMatrixDeriv a b μ i *ᵥ valueCoeffVec a b q r γ μ)
    have hnn0 := inv_one_sub_transitionMatrix_nonneg hγ0 ha.1 ha.2 j 0
    have hnn1 := inv_one_sub_transitionMatrix_nonneg hγ0 ha.1 ha.2 j 1
    have hrow := inv_one_sub_transitionMatrix_row_sum_le hγ0 hγ1 hδ0 hδ2 hμ j
    calc
      |Mmat_inv j 0 * rhs 0 + Mmat_inv j 1 * rhs 1|
          ≤ |Mmat_inv j 0 * rhs 0| + |Mmat_inv j 1 * rhs 1| := abs_add_le _ _
      _ = Mmat_inv j 0 * |rhs 0| + Mmat_inv j 1 * |rhs 1| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hnn0, abs_of_nonneg hnn1]
      _ ≤ Mmat_inv j 0 * B_rhs + Mmat_inv j 1 * B_rhs :=
            add_le_add (mul_le_mul_of_nonneg_left (hrhs_bound i 0) hnn0)
              (mul_le_mul_of_nonneg_left (hrhs_bound i 1) hnn1)
      _ = (Mmat_inv j 0 + Mmat_inv j 1) * B_rhs := by ring
      _ ≤ d₀⁻¹ * B_rhs := mul_le_mul_of_nonneg_right hrow hB_rhs0
  set M_coord := totalSecondMoment σ₁Sq σ₂Sq * (d₀⁻¹ * B_rhs)
  have hgrad_coord (i : Fin 2) : |policyGrad a b q r γ σ₁Sq σ₂Sq μ i| ≤ M_coord := by
    have hbound_i :
        |σ₁Sq * valueCoeffVecDeriv a b q r γ μ i 0 +
            σ₂Sq * valueCoeffVecDeriv a b q r γ μ i 1| ≤ M_coord := by
      calc
        |σ₁Sq * valueCoeffVecDeriv a b q r γ μ i 0 +
            σ₂Sq * valueCoeffVecDeriv a b q r γ μ i 1|
            ≤ |σ₁Sq * valueCoeffVecDeriv a b q r γ μ i 0| +
                |σ₂Sq * valueCoeffVecDeriv a b q r γ μ i 1| := abs_add_le _ _
        _ = σ₁Sq * |valueCoeffVecDeriv a b q r γ μ i 0| +
              σ₂Sq * |valueCoeffVecDeriv a b q r γ μ i 1| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hσ₁, abs_of_nonneg hσ₂]
        _ ≤ σ₁Sq * (d₀⁻¹ * B_rhs) + σ₂Sq * (d₀⁻¹ * B_rhs) :=
              add_le_add (mul_le_mul_of_nonneg_left (hdP_bound i 0) hσ₁)
                (mul_le_mul_of_nonneg_left (hdP_bound i 1) hσ₂)
        _ = M_coord := by
              dsimp [M_coord]
              rw [totalSecondMoment_def]
              ring
    fin_cases i
    · simpa [policyGrad_apply_zero] using hbound_i
    · simpa [policyGrad_apply_one] using hbound_i
  have hG_eq : maxPolicyGradNorm a b q r γ σ₁Sq σ₂Sq δ = Real.sqrt 2 * M_coord := by
    rw [maxPolicyGradNorm_def, div_eq_mul_inv]
    dsimp [M_coord, B_rhs, K_max, P_max, d₀, M]
    ring
  have hcoord_sq (i : Fin 2) : policyGrad a b q r γ σ₁Sq σ₂Sq μ i ^ 2 ≤ M_coord ^ 2 := by
    have h1 := hgrad_coord i
    have h2 := abs_nonneg (policyGrad a b q r γ σ₁Sq σ₂Sq μ i)
    rw [← sq_abs]
    exact sq_le_sq' (by linarith) h1
  have hsq : ‖policyGrad a b q r γ σ₁Sq σ₂Sq μ‖ ^ 2 ≤
      (maxPolicyGradNorm a b q r γ σ₁Sq σ₂Sq δ) ^ 2 := by
    rw [norm_sq_twoGain_eq, hG_eq, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]
    linarith [hcoord_sq 0, hcoord_sq 1]
  have hM_coord_nn : 0 ≤ M_coord := by
    dsimp [M_coord]
    rw [totalSecondMoment_def]
    positivity
  nlinarith [norm_nonneg (policyGrad a b q r γ σ₁Sq σ₂Sq μ),
    (by rw [hG_eq]; exact mul_nonneg (Real.sqrt_nonneg 2) hM_coord_nn :
      0 ≤ maxPolicyGradNorm a b q r γ σ₁Sq σ₂Sq δ)]

end Papers.arxiv_2604_22138
