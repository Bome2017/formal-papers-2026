module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaniv Shulman, "Generalized Local
   Polynomial Regression with Decomposed Context-Aware Kernels", arXiv:2604.25237 (v1),
   https://arxiv.org/abs/2604.25237. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25237.Assumptions

/-!
# Generalized Context-Aware LPR: Population Targets and Variance Structure

This module formalizes the population identification theory of `arXiv:2604.25237v1`:
conditional weighted least-squares optimality of the context-smoothed mean `m_W`, reduction of
the population GC-LPR objective to a standard effective LPR objective under design density
`q_x = f_Z γ_x`, exact context-selection equality, local positivity of `γ_x` and `q_x` near
`z = ψ_0(x★)`, and the observation-model decomposition of `Φ(x★)` with its structural
corollaries.

## Main declarations

- `Papers.«arxiv-2604.25237».DecomposedKernel.condWeightedLoss`,
  `DecomposedKernel.condWeightedLoss_decomp`,
  `DecomposedKernel.smoothedMean_isUniqueMin_condWeightedLoss`,
  `DecomposedKernel.condWeightedLoss_fn_decomp`: conditional weighted squared-error objective,
  orthogonal decomposition, unique scalar minimizer `m_W(u; x)`, and functional form.
- `Papers.«arxiv-2604.25237».DecomposedKernel.popResidualConst`,
  `DecomposedKernel.popLoss_eq_popResidualConst_add_effectivePopLoss`: reduction of `popLoss` to
  `popResidualConst + effectivePopLoss`.
- `Papers.«arxiv-2604.25237».DecomposedKernel.smoothedMean_eq_mCond_of_exactSelection`,
  `Papers.«arxiv-2604.25237».exists_ball_pos_condWeight_effectiveDensity`: exact context
  selection and uniform positivity on a closed ball around `ψ_0(x★)`.
- `Papers.«arxiv-2604.25237».DecomposedKernel.residualFactor_eq_of_observationModel`,
  `DecomposedKernel.residualFactor_eq_const_of_unitWeight_homoskedastic`,
  `DecomposedKernel.residualFactor_pos_of_contextMixing`,
  `DecomposedKernel.residualFactor_ge_of_weightInflation`: observation-model formula for
  `Φ(x★)` and its three structural remarks.

## Source correspondence

- Section 5.0 (`gclpr.tex:300-321`, `\label{lem:mw_target}`) and Appendix A.2
  (`gclpr.tex:854-911`, `\label{app:proof_mw_target}`)
- Section 5.1 (`gclpr.tex:339-340, 379`, `\label{ass:data}`, `\label{ass:positivity}`)
- Section 5.2 (`gclpr.tex:398-423, 449-451, 474-488`, `\label{lem:weighted_target}`) and
  Appendix A.4 (`gclpr.tex:967, 1011-1021`)

-/

public section

namespace Papers.arxiv_2604_25237

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix

private lemma abs_le_sq_add_one_div_two (y : ℝ) : |y| ≤ (y ^ 2 + 1) / 2 := by
  have h : 0 ≤ (|y| - 1) ^ 2 := sq_nonneg _
  rw [sub_sq, sq_abs] at h
  linarith

private lemma integral_const_prob {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (c : ℝ) : ∫ _ : α, c ∂μ = c := by
  simp

/-! ### Context-smoothed conditional target -/

section CondWeightedTarget

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {d J : ℕ} {𝒞 Η : Fin J → Type*}
  (𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η) (κ : Kernel (EuclideanSpace ℝ (Fin d)) (𝒳 × ℝ))

/-- Conditional context-weighted squared-error objective
`L_u(α) = 𝔼[(Y - α)^2 W(x, X) | Z = u]`. -/
noncomputable def DecomposedKernel.condWeightedLoss
    (x : 𝒳) (u : EuclideanSpace ℝ (Fin d)) (α : ℝ) : ℝ :=
  ∫ xy, (xy.2 - α) ^ 2 * 𝒟.contextWeight x xy.1 ∂(κ u)

lemma DecomposedKernel.condWeightedLoss_def (x : 𝒳) (u : EuclideanSpace ℝ (Fin d)) :
    𝒟.condWeightedLoss κ x u =
      fun α ↦ ∫ xy, (xy.2 - α) ^ 2 * 𝒟.contextWeight x xy.1 ∂(κ u) := by rfl

@[simp]
lemma DecomposedKernel.condWeightedLoss_apply
    (x : 𝒳) (u : EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    𝒟.condWeightedLoss κ x u α =
      ∫ xy, (xy.2 - α) ^ 2 * 𝒟.contextWeight x xy.1 ∂(κ u) := by rfl

/-- Integrability of `Y W(x, X)` under `κ u` from integrability of `W(x, X)` and
`Y^2 W(x, X)` via `|y| w ≤ (y^2 w + w) / 2`. -/
lemma DecomposedKernel.integrable_mul_contextWeight
    {x : 𝒳} {u : EuclideanSpace ℝ (Fin d)} (hW_nonneg : ∀ x', 0 ≤ 𝒟.contextWeight x x')
    (hIntW : Integrable (fun xy ↦ 𝒟.contextWeight x xy.1) (κ u))
    (hIntYSqW : Integrable (fun xy ↦ xy.2 ^ 2 * 𝒟.contextWeight x xy.1) (κ u)) :
    Integrable (fun xy ↦ xy.2 * 𝒟.contextWeight x xy.1) (κ u) := by
  refine ((hIntYSqW.add hIntW).div_const 2).mono'
    (measurable_snd.aestronglyMeasurable.mul hIntW.aestronglyMeasurable)
    (Eventually.of_forall fun xy ↦ ?_)
  have hw := hW_nonneg xy.1
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
  calc |xy.2| * 𝒟.contextWeight x xy.1
      ≤ (xy.2 ^ 2 + 1) / 2 * 𝒟.contextWeight x xy.1 :=
        mul_le_mul_of_nonneg_right (abs_le_sq_add_one_div_two xy.2) hw
    _ = (xy.2 ^ 2 * 𝒟.contextWeight x xy.1 + 𝒟.contextWeight x xy.1) / 2 := by ring

/-- Integrability of `(Y - α)^2 W(x, X)` under `κ u` for every scalar `α`. -/
lemma DecomposedKernel.integrable_sub_sq_mul_contextWeight
    {x : 𝒳} {u : EuclideanSpace ℝ (Fin d)} (hW_nonneg : ∀ x', 0 ≤ 𝒟.contextWeight x x')
    (hIntW : Integrable (fun xy ↦ 𝒟.contextWeight x xy.1) (κ u))
    (hIntYSqW : Integrable (fun xy ↦ xy.2 ^ 2 * 𝒟.contextWeight x xy.1) (κ u)) (α : ℝ) :
    Integrable (fun xy ↦ (xy.2 - α) ^ 2 * 𝒟.contextWeight x xy.1) (κ u) := by
  have hIntYW := 𝒟.integrable_mul_contextWeight κ hW_nonneg hIntW hIntYSqW
  have hEq : (fun xy : 𝒳 × ℝ ↦ (xy.2 - α) ^ 2 * 𝒟.contextWeight x xy.1) = fun xy ↦
      (xy.2 ^ 2 * 𝒟.contextWeight x xy.1 - 2 * α * (xy.2 * 𝒟.contextWeight x xy.1)) +
        α ^ 2 * 𝒟.contextWeight x xy.1 := by ext xy; ring
  exact hEq ▸ (hIntYSqW.sub (hIntYW.const_mul (2 * α))).add (hIntW.const_mul (α ^ 2))

/-- Orthogonality of `(Y - m_W(u; x)) W(x, X)` when `γ_x(u) ≠ 0`. -/
lemma DecomposedKernel.condWeightedResidual_integral_eq_zero
    {x : 𝒳} {u : EuclideanSpace ℝ (Fin d)} (hNe : 𝒟.condWeight κ x u ≠ 0)
    (hIntW : Integrable (fun xy ↦ 𝒟.contextWeight x xy.1) (κ u))
    (hIntYW : Integrable (fun xy ↦ xy.2 * 𝒟.contextWeight x xy.1) (κ u)) :
    ∫ xy, (xy.2 - 𝒟.smoothedMean κ x u) * 𝒟.contextWeight x xy.1 ∂(κ u) = 0 := by
  have hEq : (fun xy : 𝒳 × ℝ ↦ (xy.2 - 𝒟.smoothedMean κ x u) * 𝒟.contextWeight x xy.1) =
      fun xy ↦ xy.2 * 𝒟.contextWeight x xy.1 -
        𝒟.smoothedMean κ x u * 𝒟.contextWeight x xy.1 := by ext xy; ring
  rw [hEq, integral_sub hIntYW (hIntW.const_mul _), integral_const_mul,
    ← DecomposedKernel.condWeightedResponse_apply, ← DecomposedKernel.condWeight_apply,
    DecomposedKernel.smoothedMean_apply, div_mul_cancel₀ _ hNe, sub_self]

/-- Unconditional orthogonality of the context-weighted residual under nonnegative weights,
covering both `γ_x(u) > 0` and `γ_x(u) = 0`. -/
lemma DecomposedKernel.condWeightedResidual_integral_eq_zero_of_nonneg
    {x : 𝒳} {u : EuclideanSpace ℝ (Fin d)} (hW_nonneg : ∀ x', 0 ≤ 𝒟.contextWeight x x')
    (hIntW : Integrable (fun xy ↦ 𝒟.contextWeight x xy.1) (κ u))
    (hIntYW : Integrable (fun xy ↦ xy.2 * 𝒟.contextWeight x xy.1) (κ u)) :
    ∫ xy, (xy.2 - 𝒟.smoothedMean κ x u) * 𝒟.contextWeight x xy.1 ∂(κ u) = 0 := by
  by_cases hZero : 𝒟.condWeight κ x u = 0
  · rw [DecomposedKernel.condWeight_apply] at hZero
    have hAeZero :=
      (integral_eq_zero_iff_of_nonneg (fun xy : 𝒳 × ℝ ↦ hW_nonneg xy.1) hIntW).mp hZero
    refine integral_eq_zero_of_ae (hAeZero.mono fun xy hxy ↦ ?_)
    simp only [Pi.zero_apply] at hxy ⊢; rw [hxy, mul_zero]
  · exact 𝒟.condWeightedResidual_integral_eq_zero κ hZero hIntW hIntYW

/-- Orthogonal bias-variance decomposition of `condWeightedLoss` around `m_W(u; x)` for all
`u`. -/
theorem DecomposedKernel.condWeightedLoss_decomp
    {x : 𝒳} {u : EuclideanSpace ℝ (Fin d)} (hW_nonneg : ∀ x', 0 ≤ 𝒟.contextWeight x x')
    (hIntW : Integrable (fun xy ↦ 𝒟.contextWeight x xy.1) (κ u))
    (hIntYSqW : Integrable (fun xy ↦ xy.2 ^ 2 * 𝒟.contextWeight x xy.1) (κ u)) (α : ℝ) :
    𝒟.condWeightedLoss κ x u α =
      𝒟.condWeightedLoss κ x u (𝒟.smoothedMean κ x u) +
        𝒟.condWeight κ x u * (α - 𝒟.smoothedMean κ x u) ^ 2 := by
  set m := 𝒟.smoothedMean κ x u
  have hIntYW := 𝒟.integrable_mul_contextWeight κ hW_nonneg hIntW hIntYSqW
  have hIntM := 𝒟.integrable_sub_sq_mul_contextWeight κ hW_nonneg hIntW hIntYSqW m
  have hIntRes : Integrable (fun xy : 𝒳 × ℝ ↦ (xy.2 - m) * 𝒟.contextWeight x xy.1) (κ u) := by
    have hEq : (fun xy : 𝒳 × ℝ ↦ (xy.2 - m) * 𝒟.contextWeight x xy.1) =
        fun xy ↦ xy.2 * 𝒟.contextWeight x xy.1 - m * 𝒟.contextWeight x xy.1 := by ext xy; ring
    rw [hEq]; exact hIntYW.sub (hIntW.const_mul m)
  have hIntCross := hIntRes.const_mul (2 * (m - α))
  have hIntMC : Integrable (fun xy : 𝒳 × ℝ ↦ (xy.2 - m) ^ 2 * 𝒟.contextWeight x xy.1 +
      2 * (m - α) * ((xy.2 - m) * 𝒟.contextWeight x xy.1)) (κ u) := hIntM.add hIntCross
  have hExpand : (fun xy : 𝒳 × ℝ ↦ (xy.2 - α) ^ 2 * 𝒟.contextWeight x xy.1) =
      fun xy ↦ ((xy.2 - m) ^ 2 * 𝒟.contextWeight x xy.1 +
        2 * (m - α) * ((xy.2 - m) * 𝒟.contextWeight x xy.1)) +
        (α - m) ^ 2 * 𝒟.contextWeight x xy.1 := by ext xy; ring
  rw [DecomposedKernel.condWeightedLoss_apply, hExpand,
    integral_add hIntMC (hIntW.const_mul _), integral_add hIntM hIntCross,
    integral_const_mul, integral_const_mul,
    𝒟.condWeightedResidual_integral_eq_zero_of_nonneg κ hW_nonneg hIntW hIntYW,
    mul_zero, add_zero, DecomposedKernel.condWeightedLoss_apply,
    DecomposedKernel.condWeight_apply, mul_comm]

/-- When `γ_x(u) > 0`, `m_W(u; x)` is the unique global minimizer of `condWeightedLoss`. -/
theorem DecomposedKernel.smoothedMean_isUniqueMin_condWeightedLoss
    {x : 𝒳} {u : EuclideanSpace ℝ (Fin d)} (hPos : 0 < 𝒟.condWeight κ x u)
    (hW_nonneg : ∀ x', 0 ≤ 𝒟.contextWeight x x')
    (hIntW : Integrable (fun xy ↦ 𝒟.contextWeight x xy.1) (κ u))
    (hIntYSqW : Integrable (fun xy ↦ xy.2 ^ 2 * 𝒟.contextWeight x xy.1) (κ u)) :
    (∀ α : ℝ, 𝒟.condWeightedLoss κ x u (𝒟.smoothedMean κ x u) ≤
        𝒟.condWeightedLoss κ x u α) ∧
      (∀ α : ℝ, 𝒟.condWeightedLoss κ x u α =
          𝒟.condWeightedLoss κ x u (𝒟.smoothedMean κ x u) ↔
        α = 𝒟.smoothedMean κ x u) := by
  refine ⟨fun α ↦ ?_, fun α ↦ ?_⟩
  · rw [𝒟.condWeightedLoss_decomp κ hW_nonneg hIntW hIntYSqW α]
    exact le_add_of_nonneg_right (mul_nonneg hPos.le (sq_nonneg _))
  · rw [𝒟.condWeightedLoss_decomp κ hW_nonneg hIntW hIntYSqW α]
    refine ⟨fun hEq ↦ ?_, fun hEq ↦ by rw [hEq, sub_self, sq, mul_zero, mul_zero, add_zero]⟩
    have hProd : 𝒟.condWeight κ x u * (α - 𝒟.smoothedMean κ x u) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp hProd with hγ | hsq
    · exact absurd hγ hPos.ne'
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- Functional orthogonal decomposition of `𝔼[(Y - a(Z))^2 W(x, X) | Z = u]` on `{Z = u}`. -/
theorem DecomposedKernel.condWeightedLoss_fn_decomp
    {x : 𝒳} {u : EuclideanSpace ℝ (Fin d)} (hW_nonneg : ∀ x', 0 ≤ 𝒟.contextWeight x x')
    (hIntW : Integrable (fun xy ↦ 𝒟.contextWeight x xy.1) (κ u))
    (hIntYSqW : Integrable (fun xy ↦ xy.2 ^ 2 * 𝒟.contextWeight x xy.1) (κ u))
    (hChart : ∀ᵐ xy ∂(κ u), 𝒟.chart xy.1 = u) (a : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ xy, (xy.2 - a (𝒟.chart xy.1)) ^ 2 * 𝒟.contextWeight x xy.1 ∂(κ u) =
      𝒟.condWeightedLoss κ x u (𝒟.smoothedMean κ x u) +
        𝒟.condWeight κ x u * (a u - 𝒟.smoothedMean κ x u) ^ 2 := by
  have hCongr :
      (fun xy : 𝒳 × ℝ ↦ (xy.2 - a (𝒟.chart xy.1)) ^ 2 * 𝒟.contextWeight x xy.1) =ᵐ[κ u]
      fun xy ↦ (xy.2 - a u) ^ 2 * 𝒟.contextWeight x xy.1 :=
    hChart.mono fun xy hxy ↦ by dsimp only; rw [hxy]
  rw [integral_congr_ae hCongr]
  exact 𝒟.condWeightedLoss_decomp κ hW_nonneg hIntW hIntYSqW (a u)

end CondWeightedTarget

/-! ### Effective population LPR problem -/

section EffectivePopLoss

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {d J : ℕ} {𝒞 Η : Fin J → Type*}
  (𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η) (κ : Kernel (EuclideanSpace ℝ (Fin d)) (𝒳 × ℝ))

/-- Coefficient-independent population residual constant
`𝔼[(Y - m_W(Z; x))^2 K_{0,H}(Z - ψ_0(x)) W(x, X)]`. -/
noncomputable def DecomposedKernel.popResidualConst
    {Ω : Type*} [MeasurableSpace Ω] (H : Matrix (Fin d) (Fin d) ℝ)
    (P : Measure Ω) (X₀ : Ω → 𝒳) (Y₀ : Ω → ℝ) (x : 𝒳) : ℝ :=
  ∫ ω, (Y₀ ω - 𝒟.smoothedMean κ x (𝒟.chart (X₀ ω))) ^ 2 *
    rescaledKernel 𝒟.baseKernel H (𝒟.chart (X₀ ω) - 𝒟.chart x) *
    𝒟.contextWeight x (X₀ ω) ∂P

lemma DecomposedKernel.popResidualConst_def
    {Ω : Type*} [MeasurableSpace Ω] (H : Matrix (Fin d) (Fin d) ℝ)
    (P : Measure Ω) (X₀ : Ω → 𝒳) (Y₀ : Ω → ℝ) :
    𝒟.popResidualConst κ H P X₀ Y₀ = fun x ↦
      ∫ ω, (Y₀ ω - 𝒟.smoothedMean κ x (𝒟.chart (X₀ ω))) ^ 2 *
        rescaledKernel 𝒟.baseKernel H (𝒟.chart (X₀ ω) - 𝒟.chart x) *
        𝒟.contextWeight x (X₀ ω) ∂P := by rfl

@[simp]
lemma DecomposedKernel.popResidualConst_apply
    {Ω : Type*} [MeasurableSpace Ω] (H : Matrix (Fin d) (Fin d) ℝ)
    (P : Measure Ω) (X₀ : Ω → 𝒳) (Y₀ : Ω → ℝ) (x : 𝒳) :
    𝒟.popResidualConst κ H P X₀ Y₀ x =
      ∫ ω, (Y₀ ω - 𝒟.smoothedMean κ x (𝒟.chart (X₀ ω))) ^ 2 *
        rescaledKernel 𝒟.baseKernel H (𝒟.chart (X₀ ω) - 𝒟.chart x) *
        𝒟.contextWeight x (X₀ ω) ∂P := by rfl

private lemma localPoly_sq_le {d p : ℕ} (z u : EuclideanSpace ℝ (Fin d))
    (β : MultiIndex d p → ℝ) :
    (localPoly z u β) ^ 2 ≤
      2 * (∑ α : MultiIndex d p, |β α|) ^ 2 * (1 + ‖u - z‖ ^ (2 * p)) := by
  have hMono : ∀ α : MultiIndex d p, |monomialBasis d p (u - z) α| ≤ 1 + ‖u - z‖ ^ p := by
    intro α; refine le_trans (abs_monomialBasis_le (u - z) α) ?_
    rcases le_or_gt ‖u - z‖ 1 with hle | hgt
    · linarith [pow_le_one₀ (n := α.degree) (norm_nonneg (u - z)) hle,
        pow_nonneg (norm_nonneg (u - z)) p]
    · linarith [pow_le_pow_right₀ hgt.le α.degree_le]
  have hAbs : |localPoly z u β| ≤ (∑ α : MultiIndex d p, |β α|) * (1 + ‖u - z‖ ^ p) := by
    rw [localPoly_def, dotProduct]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun α _ ↦ ?_
    rw [abs_mul, mul_comm |monomialBasis d p (u - z) α|]
    exact mul_le_mul_of_nonneg_left (hMono α) (abs_nonneg _)
  have hSq1 : (localPoly z u β) ^ 2 ≤ ((∑ α : MultiIndex d p, |β α|) * (1 + ‖u - z‖ ^ p)) ^ 2 :=
    (sq_abs (localPoly z u β)).symm ▸ pow_le_pow_left₀ (abs_nonneg _) hAbs 2
  have hSq2 : (1 + ‖u - z‖ ^ p) ^ 2 ≤ 2 * (1 + ‖u - z‖ ^ (2 * p)) := by
    have hPow : (‖u - z‖ ^ p) ^ 2 = ‖u - z‖ ^ (2 * p) := by rw [← pow_mul, mul_comm p 2]
    nlinarith [sq_nonneg (1 - ‖u - z‖ ^ p), hPow]
  refine le_trans hSq1 ?_; rw [mul_pow]
  calc (∑ α : MultiIndex d p, |β α|) ^ 2 * (1 + ‖u - z‖ ^ p) ^ 2
      ≤ (∑ α : MultiIndex d p, |β α|) ^ 2 * (2 * (1 + ‖u - z‖ ^ (2 * p))) :=
        mul_le_mul_of_nonneg_left hSq2 (sq_nonneg _)
    _ = 2 * (∑ α : MultiIndex d p, |β α|) ^ 2 * (1 + ‖u - z‖ ^ (2 * p)) := by ring

private lemma sq_sub_mul_le_poly {d p : ℕ} (z u : EuclideanSpace ℝ (Fin d))
    {y kw : ℝ} (hkw : 0 ≤ kw) (β : MultiIndex d p → ℝ) :
    (y - localPoly z u β) ^ 2 * kw ≤
      2 * (y ^ 2 * kw) +
        4 * (∑ α : MultiIndex d p, |β α|) ^ 2 * ((1 + ‖u - z‖ ^ (2 * p)) * kw) := by
  have hSq : (y - localPoly z u β) ^ 2 ≤ 2 * y ^ 2 + 2 * (localPoly z u β) ^ 2 := by
    nlinarith [sq_nonneg (y + localPoly z u β)]
  have hPoly := localPoly_sq_le z u β
  have hB := mul_le_mul_of_nonneg_right (by linarith : (y - localPoly z u β) ^ 2 ≤
    2 * y ^ 2 + 2 * (2 * (∑ α : MultiIndex d p, |β α|) ^ 2 * (1 + ‖u - z‖ ^ (2 * p)))) hkw
  linarith

private lemma measurable_localPoly {d p : ℕ} (z : EuclideanSpace ℝ (Fin d))
    (β : MultiIndex d p → ℝ) : Measurable (fun u ↦ localPoly z u β) := by
  have hCont : Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦ localPoly z u β) := by
    simp only [localPoly_def, dotProduct, monomialBasis_def]; fun_prop
  exact hCont.measurable

private lemma measurable_rescaledKernel_sub {d : ℕ} {K₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK₀ : Measurable K₀) (H : Matrix (Fin d) (Fin d) ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun u ↦ rescaledKernel K₀ H (u - z)) := by
  simp only [rescaledKernel_def, applyMatrix_def]
  have hLin : Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦ Matrix.toEuclideanLin H⁻¹ (u - z)) :=
    (Matrix.toEuclideanLin H⁻¹).continuous_of_finiteDimensional.comp
      (continuous_id.sub continuous_const)
  exact measurable_const.mul (hK₀.comp hLin.measurable)

private lemma outer_integrable_of_compProd_nonneg
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [SFinite μ] (κ : Kernel α β) [IsSFiniteKernel κ]
    {F : α × β → ℝ} (hF_nn : ∀ a b, 0 ≤ F (a, b)) (hF_int : Integrable F (μ ⊗ₘ κ)) :
    Integrable (fun a ↦ ∫ b, F (a, b) ∂(κ a)) μ :=
  ((Measure.integrable_compProd_iff hF_int.aestronglyMeasurable).mp hF_int).2.congr
    (Eventually.of_forall fun a ↦ integral_congr_ae (Eventually.of_forall
      fun b ↦ Real.norm_of_nonneg (hF_nn a b)))

private lemma popLoss_fiber_decomp
    {x : 𝒳} {k : EuclideanSpace ℝ (Fin d) → ℝ} (hk_nn : ∀ u, 0 ≤ k u)
    (hW_nonneg : ∀ x', 0 ≤ 𝒟.contextWeight x x') {u : EuclideanSpace ℝ (Fin d)}
    (huY : Integrable (fun xy : 𝒳 × ℝ ↦ xy.2 ^ 2 * k u * 𝒟.contextWeight x xy.1) (κ u))
    (huW : Integrable (fun xy : 𝒳 × ℝ ↦ k u * 𝒟.contextWeight x xy.1) (κ u))
    (huC : ∀ᵐ xy ∂(κ u), 𝒟.chart xy.1 = u) :
    Integrable (fun xy : 𝒳 × ℝ ↦
      (xy.2 - 𝒟.smoothedMean κ x u) ^ 2 * k u * 𝒟.contextWeight x xy.1) (κ u) ∧
    (∀ a : EuclideanSpace ℝ (Fin d) → ℝ,
      ∫ xy, (xy.2 - a (𝒟.chart xy.1)) ^ 2 * k u * 𝒟.contextWeight x xy.1 ∂(κ u) =
        (∫ xy, (xy.2 - 𝒟.smoothedMean κ x u) ^ 2 * k u * 𝒟.contextWeight x xy.1 ∂(κ u)) +
          (a u - 𝒟.smoothedMean κ x u) ^ 2 * k u * 𝒟.condWeight κ x u) ∧
    (∫ xy, (xy.2 - 𝒟.smoothedMean κ x u) ^ 2 * k u * 𝒟.contextWeight x xy.1 ∂(κ u)) ≤
      ∫ xy, xy.2 ^ 2 * k u * 𝒟.contextWeight x xy.1 ∂(κ u) := by
  by_cases hku : k u = 0
  · have hZero : (fun xy : 𝒳 × ℝ ↦
        (xy.2 - 𝒟.smoothedMean κ x u) ^ 2 * k u * 𝒟.contextWeight x xy.1) = 0 := by
      ext xy; simp [hku]
    refine ⟨hZero ▸ integrable_zero _ _ _, fun a ↦ ?_, ?_⟩
    · simp only [hku, mul_zero, zero_mul, integral_zero, add_zero]
    · simp only [hku, mul_zero, zero_mul, integral_zero, le_rfl]
  · have huW' : Integrable (fun xy : 𝒳 × ℝ ↦ 𝒟.contextWeight x xy.1) (κ u) := by
      have hEq : (fun xy : 𝒳 × ℝ ↦ 𝒟.contextWeight x xy.1) =
          fun xy ↦ (k u)⁻¹ * (k u * 𝒟.contextWeight x xy.1) := by
        ext xy; rw [← mul_assoc, inv_mul_cancel₀ hku, one_mul]
      exact hEq ▸ huW.const_mul (k u)⁻¹
    have huY' : Integrable (fun xy : 𝒳 × ℝ ↦ xy.2 ^ 2 * 𝒟.contextWeight x xy.1) (κ u) := by
      have hEq : (fun xy : 𝒳 × ℝ ↦ xy.2 ^ 2 * k u * 𝒟.contextWeight x xy.1) =
          fun xy ↦ k u * (xy.2 ^ 2 * 𝒟.contextWeight x xy.1) := by ext xy; ring
      have hEq2 : (fun xy : 𝒳 × ℝ ↦ xy.2 ^ 2 * 𝒟.contextWeight x xy.1) =
          fun xy ↦ (k u)⁻¹ * (xy.2 ^ 2 * k u * 𝒟.contextWeight x xy.1) := by
        ext xy; field_simp [hku]
      exact hEq2 ▸ huY.const_mul (k u)⁻¹
    have hFm_int : Integrable (fun xy : 𝒳 × ℝ ↦
        (xy.2 - 𝒟.smoothedMean κ x u) ^ 2 * k u * 𝒟.contextWeight x xy.1) (κ u) := by
      have hEq : (fun xy : 𝒳 × ℝ ↦ (xy.2 - 𝒟.smoothedMean κ x u) ^ 2 * k u *
          𝒟.contextWeight x xy.1) = fun xy ↦ k u * ((xy.2 - 𝒟.smoothedMean κ x u) ^ 2 *
          𝒟.contextWeight x xy.1) := by ext xy; ring
      exact hEq ▸ (𝒟.integrable_sub_sq_mul_contextWeight κ hW_nonneg huW' huY' _).const_mul _
    have hId : ∀ a : EuclideanSpace ℝ (Fin d) → ℝ,
        ∫ xy, (xy.2 - a (𝒟.chart xy.1)) ^ 2 * k u * 𝒟.contextWeight x xy.1 ∂(κ u) =
          (∫ xy, (xy.2 - 𝒟.smoothedMean κ x u) ^ 2 * k u * 𝒟.contextWeight x xy.1 ∂(κ u)) +
            (a u - 𝒟.smoothedMean κ x u) ^ 2 * k u * 𝒟.condWeight κ x u := by
      intro a
      have hL : (fun xy : 𝒳 × ℝ ↦ (xy.2 - a (𝒟.chart xy.1)) ^ 2 * k u * 𝒟.contextWeight x xy.1) =
          fun xy ↦ k u * ((xy.2 - a (𝒟.chart xy.1)) ^ 2 * 𝒟.contextWeight x xy.1) := by ext xy; ring
      have hR : (fun xy : 𝒳 × ℝ ↦ (xy.2 - 𝒟.smoothedMean κ x u) ^ 2 * k u *
          𝒟.contextWeight x xy.1) = fun xy ↦ k u * ((xy.2 - 𝒟.smoothedMean κ x u) ^ 2 *
          𝒟.contextWeight x xy.1) := by ext xy; ring
      rw [hL, hR, integral_const_mul, integral_const_mul,
        𝒟.condWeightedLoss_fn_decomp κ hW_nonneg huW' huY' huC a,
        DecomposedKernel.condWeightedLoss_apply]; ring
    refine ⟨hFm_int, hId, ?_⟩
    have h0 := hId (fun _ ↦ 0); simp only [sub_zero, zero_sub] at h0
    have hγ_nn : 0 ≤ 𝒟.condWeight κ x u := by
      rw [DecomposedKernel.condWeight_apply]; exact integral_nonneg fun xy ↦ hW_nonneg xy.1
    linarith [mul_nonneg (mul_nonneg (sq_nonneg (𝒟.smoothedMean κ x u)) (hk_nn u)) hγ_nn]

/-- Decomposition of the population GC-LPR objective into a `β`-independent residual constant
and the effective local polynomial objective over the design density `f_Z γ_x`. -/
theorem DecomposedKernel.popLoss_eq_popResidualConst_add_effectivePopLoss
    {Ω : Type*} [MeasurableSpace Ω] [IsSFiniteKernel κ]
    (p : ℕ) (H : Matrix (Fin d) (Fin d) ℝ) (P : Measure Ω)
    (X₀ : Ω → 𝒳) (Y₀ : Ω → ℝ) (fZ : EuclideanSpace ℝ (Fin d) → ℝ) (x : 𝒳)
    (hCond : HasCondDistrib (fun ω ↦ (X₀ ω, Y₀ ω)) (fun ω ↦ 𝒟.chart (X₀ ω)) κ P)
    (hLawZ : HasLaw (fun ω ↦ 𝒟.chart (X₀ ω))
      (volume.withDensity fun u ↦ ENNReal.ofReal (fZ u)) P)
    (hChart : Measurable 𝒟.chart) (hX₀ : Measurable X₀) (hY₀ : Measurable Y₀)
    (hK₀ : Measurable 𝒟.baseKernel) (hW : Measurable (𝒟.contextWeight x))
    (hfZ : Measurable fZ) (hfZ_nonneg : ∀ u, 0 ≤ fZ u)
    (hK₀_nonneg : ∀ t, 0 ≤ 𝒟.baseKernel t) (hW_nonneg : ∀ x', 0 ≤ 𝒟.contextWeight x x')
    (hIntYSq : Integrable (fun ω ↦ Y₀ ω ^ 2 *
      rescaledKernel 𝒟.baseKernel H (𝒟.chart (X₀ ω) - 𝒟.chart x) *
      𝒟.contextWeight x (X₀ ω)) P)
    (hIntPoly : Integrable (fun ω ↦
      (1 + ‖𝒟.chart (X₀ ω) - 𝒟.chart x‖ ^ (2 * p)) *
      rescaledKernel 𝒟.baseKernel H (𝒟.chart (X₀ ω) - 𝒟.chart x) *
      𝒟.contextWeight x (X₀ ω)) P) :
    ∀ β : MultiIndex d p → ℝ,
      𝒟.popLoss p H P X₀ Y₀ x β =
        𝒟.popResidualConst κ H P X₀ Y₀ x + 𝒟.effectivePopLoss κ p H fZ x β := by
  let μZ : Measure (EuclideanSpace ℝ (Fin d)) := volume.withDensity fun u ↦ ENNReal.ofReal (fZ u)
  have : SFinite μZ := sfinite_of_absolutelyContinuous (withDensity_absolutelyContinuous _ _)
  let k : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ rescaledKernel 𝒟.baseKernel H (u - 𝒟.chart x)
  have hk_meas := measurable_rescaledKernel_sub hK₀ H (𝒟.chart x)
  have hk_nn : ∀ u, 0 ≤ k u := fun u ↦ rescaledKernel_nonneg hK₀_nonneg H _
  have hγ_nn : ∀ u, 0 ≤ 𝒟.condWeight κ x u := fun u ↦ by
    rw [DecomposedKernel.condWeight_apply]; exact integral_nonneg fun xy ↦ hW_nonneg xy.1
  let joint : Ω → EuclideanSpace ℝ (Fin d) × (𝒳 × ℝ) := fun ω ↦ (𝒟.chart (X₀ ω), (X₀ ω, Y₀ ω))
  have hJointLaw : HasLaw joint (μZ ⊗ₘ κ) P := hLawZ.prodMk_of_hasCondDistrib hCond
  have hJointMeas : Measurable joint := (hChart.comp hX₀).prodMk (hX₀.prodMk hY₀)
  have hMP := hJointLaw.measurePreserving hJointMeas
  let Fysq : EuclideanSpace ℝ (Fin d) × (𝒳 × ℝ) → ℝ :=
    fun pxy ↦ pxy.2.2 ^ 2 * k pxy.1 * 𝒟.contextWeight x pxy.2.1
  have hFysq_meas : Measurable Fysq :=
    (((measurable_snd.comp measurable_snd).pow_const 2).mul (hk_meas.comp measurable_fst)).mul
      (hW.comp (measurable_fst.comp measurable_snd))
  have hFysq_int : Integrable Fysq (μZ ⊗ₘ κ) :=
    (hMP.integrable_comp hFysq_meas.aestronglyMeasurable).mp hIntYSq
  have hFysq_fib :=
    (Measure.integrable_compProd_iff hFysq_meas.aestronglyMeasurable).mp hFysq_int |>.1
  have hFysq_outer := outer_integrable_of_compProd_nonneg κ
    (fun u xy ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (hk_nn u)) (hW_nonneg xy.1)) hFysq_int
  let Fone : EuclideanSpace ℝ (Fin d) × (𝒳 × ℝ) → ℝ :=
    fun pxy ↦ k pxy.1 * 𝒟.contextWeight x pxy.2.1
  have hFone_meas : Measurable Fone :=
    (hk_meas.comp measurable_fst).mul (hW.comp (measurable_fst.comp measurable_snd))
  have hFone_intP : Integrable (fun ω ↦ Fone (joint ω)) P := by
    refine hIntPoly.mono' (hFone_meas.comp hJointMeas).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Fone, joint]; rw [Real.norm_of_nonneg (mul_nonneg (hk_nn _) (hW_nonneg _))]
    have h1 : 1 ≤ 1 + ‖𝒟.chart (X₀ ω) - 𝒟.chart x‖ ^ (2 * p) :=
      le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) _)
    have hle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (hk_nn (𝒟.chart (X₀ ω))))
      (hW_nonneg (X₀ ω))
    rwa [one_mul] at hle
  have hFone_fib := (Measure.integrable_compProd_iff hFone_meas.aestronglyMeasurable).mp
    ((hMP.integrable_comp hFone_meas.aestronglyMeasurable).mp hFone_intP) |>.1
  have hProdAe : ∀ᵐ pxy ∂(μZ ⊗ₘ κ), 𝒟.chart pxy.2.1 = pxy.1 := by
    rw [ae_iff]
    have hCompl : MeasurableSet {pxy : EuclideanSpace ℝ (Fin d) × (𝒳 × ℝ) |
        ¬ 𝒟.chart pxy.2.1 = pxy.1} :=
      (measurableSet_eq_fun (hChart.comp (measurable_fst.comp measurable_snd)) measurable_fst).compl
    have hPre := hJointLaw.measure_eq hCompl
    have hEmpty : {ω : Ω | ¬ 𝒟.chart (joint ω).2.1 = (joint ω).1} = ∅ := by ext ω; simp [joint]
    rw [hEmpty, measure_empty] at hPre
    exact hPre.symm
  have hChart_fib : ∀ᵐ u ∂μZ, ∀ᵐ xy ∂(κ u), 𝒟.chart xy.1 = u :=
    Measure.ae_ae_of_ae_compProd hProdAe
  let Fm : EuclideanSpace ℝ (Fin d) × (𝒳 × ℝ) → ℝ :=
    fun pxy ↦ (pxy.2.2 - 𝒟.smoothedMean κ x pxy.1) ^ 2 * k pxy.1 * 𝒟.contextWeight x pxy.2.1
  have hFm_meas : Measurable Fm :=
    ((((measurable_snd.comp measurable_snd).sub ((𝒟.measurable_smoothedMean κ hW).comp
      measurable_fst)).pow_const 2).mul (hk_meas.comp measurable_fst)).mul
      (hW.comp (measurable_fst.comp measurable_snd))
  have hFm_fib : ∀ᵐ u ∂μZ, Integrable (fun xy ↦ Fm (u, xy)) (κ u) ∧
      (∀ a : EuclideanSpace ℝ (Fin d) → ℝ,
        ∫ xy, (xy.2 - a (𝒟.chart xy.1)) ^ 2 * k u * 𝒟.contextWeight x xy.1 ∂(κ u) =
          (∫ xy, Fm (u, xy) ∂(κ u)) +
            (a u - 𝒟.smoothedMean κ x u) ^ 2 * k u * 𝒟.condWeight κ x u) ∧
      ∫ xy, Fm (u, xy) ∂(κ u) ≤ ∫ xy, Fysq (u, xy) ∂(κ u) := by
    filter_upwards [hFysq_fib, hFone_fib, hChart_fib] with u huY huW huC
    exact popLoss_fiber_decomp 𝒟 κ hk_nn hW_nonneg huY huW huC
  have hFm_outer : Integrable (fun u ↦ ∫ xy, Fm (u, xy) ∂(κ u)) μZ := by
    refine hFysq_outer.mono'
      hFm_meas.stronglyMeasurable.integral_kernel_prod_right'.aestronglyMeasurable ?_
    filter_upwards [hFm_fib] with u hu
    rw [Real.norm_of_nonneg (integral_nonneg fun xy : 𝒳 × ℝ ↦
      mul_nonneg (mul_nonneg (sq_nonneg _) (hk_nn u)) (hW_nonneg xy.1))]
    exact hu.2.2
  have hFm_int : Integrable Fm (μZ ⊗ₘ κ) :=
    (Measure.integrable_compProd_iff hFm_meas.aestronglyMeasurable).mpr
      ⟨hFm_fib.mono fun _ h ↦ h.1, hFm_outer.congr (Eventually.of_forall fun u ↦
        integral_congr_ae (Eventually.of_forall fun xy ↦ (Real.norm_of_nonneg
          (mul_nonneg (mul_nonneg (sq_nonneg _) (hk_nn u)) (hW_nonneg xy.1))).symm))⟩
  intro β
  let a : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ localPoly (𝒟.chart x) u β
  have ha_meas := measurable_localPoly (𝒟.chart x) β
  let Fβ : EuclideanSpace ℝ (Fin d) × (𝒳 × ℝ) → ℝ :=
    fun pxy ↦ (pxy.2.2 - a (𝒟.chart pxy.2.1)) ^ 2 * k pxy.1 * 𝒟.contextWeight x pxy.2.1
  have hFβ_meas : Measurable Fβ :=
    ((((measurable_snd.comp measurable_snd).sub
      (ha_meas.comp (hChart.comp (measurable_fst.comp measurable_snd)))).pow_const 2).mul
      (hk_meas.comp measurable_fst)).mul (hW.comp (measurable_fst.comp measurable_snd))
  have hFβ_intP : Integrable (fun ω ↦ Fβ (joint ω)) P := by
    refine ((hIntYSq.const_mul 2).add
      (hIntPoly.const_mul (4 * (∑ α : MultiIndex d p, |β α|) ^ 2))).mono'
      (hFβ_meas.comp hJointMeas).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Pi.add_apply, Fβ, joint, k]
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (hk_nn _)) (hW_nonneg _))]
    have hBoundPoly := sq_sub_mul_le_poly (𝒟.chart x) (𝒟.chart (X₀ ω)) (y := Y₀ ω)
      (mul_nonneg (hk_nn (𝒟.chart (X₀ ω))) (hW_nonneg (X₀ ω))) β
    dsimp only [k] at hBoundPoly
    linarith
  have hFβ_int := (hMP.integrable_comp hFβ_meas.aestronglyMeasurable).mp hFβ_intP
  have hFβ_outer := outer_integrable_of_compProd_nonneg κ
    (fun u xy ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (hk_nn u)) (hW_nonneg xy.1)) hFβ_int
  let Gβ : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun u ↦ (a u - 𝒟.smoothedMean κ x u) ^ 2 * k u * 𝒟.condWeight κ x u
  have hGβ_int : Integrable Gβ μZ := by
    refine hFβ_outer.mono' ((((ha_meas.sub (𝒟.measurable_smoothedMean κ hW)).pow_const 2).mul
      hk_meas).mul (𝒟.measurable_condWeight κ hW)).aestronglyMeasurable ?_
    filter_upwards [hFm_fib] with u hu
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (hk_nn u)) (hγ_nn u))]
    have hFm_nn : 0 ≤ ∫ xy, Fm (u, xy) ∂(κ u) := integral_nonneg fun xy ↦
      mul_nonneg (mul_nonneg (sq_nonneg _) (hk_nn u)) (hW_nonneg xy.1)
    have hEq := hu.2.1 a
    change ∫ xy, Fβ (u, xy) ∂(κ u) = (∫ xy, Fm (u, xy) ∂(κ u)) + Gβ u at hEq
    linarith
  have hPop_eq : 𝒟.popLoss p H P X₀ Y₀ x β = ∫ pxy, Fβ pxy ∂(μZ ⊗ₘ κ) := by
    rw [DecomposedKernel.popLoss_apply]; exact hJointLaw.integral_comp hFβ_meas.aestronglyMeasurable
  have hRes_eq : 𝒟.popResidualConst κ H P X₀ Y₀ x = ∫ pxy, Fm pxy ∂(μZ ⊗ₘ κ) := by
    rw [DecomposedKernel.popResidualConst_apply]
    exact hJointLaw.integral_comp hFm_meas.aestronglyMeasurable
  have hEff_eq : ∫ u, Gβ u ∂μZ = 𝒟.effectivePopLoss κ p H fZ x β := by
    change ∫ u, Gβ u ∂(volume.withDensity fun u ↦ ↑(Real.toNNReal (fZ u))) = _
    rw [integral_withDensity_eq_integral_smul hfZ.real_toNNReal Gβ,
      DecomposedKernel.effectivePopLoss_apply]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_); dsimp only
    rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hfZ_nonneg u)]
    simp only [Gβ, k, a]; ring
  rw [hPop_eq, Measure.integral_compProd hFβ_int]
  have hSplit : (∫ u, ∫ xy, Fβ (u, xy) ∂(κ u) ∂μZ) =
       (∫ u, ∫ xy, Fm (u, xy) ∂(κ u) ∂μZ) + ∫ u, Gβ u ∂μZ := by
    rw [← integral_add hFm_outer hGβ_int]
    exact integral_congr_ae (hFm_fib.mono fun u hu ↦ hu.2.1 a)
  rw [hSplit, ← Measure.integral_compProd hFm_int, ← hRes_eq, hEff_eq]

end EffectivePopLoss

/-! ### Exact context selection, local positivity, and residual variance structure -/

section ContextSelectionAndResidualFactor

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {d J : ℕ} {𝒞 Η : Fin J → Type*}
  (𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η) (κ : Kernel (EuclideanSpace ℝ (Fin d)) (𝒳 × ℝ))

private lemma kernel_comap_snd_apply
    {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (κY : Kernel β γ) (a : α) (b : β) :
    (@Kernel.comap β γ _ _ (α × β) inferInstance κY Prod.snd measurable_snd) (a, b) = κY b :=
  Kernel.comap_apply κY measurable_snd (a, b)

private lemma integrable_compProd_fst_of_integrable
    {κX : Kernel (EuclideanSpace ℝ (Fin d)) 𝒳} {κY : Kernel 𝒳 ℝ}
    [IsSFiniteKernel κX] [IsMarkovKernel κY]
    {g : 𝒳 → ℝ} (hg_meas : Measurable g) {u : EuclideanSpace ℝ (Fin d)}
    (hg_int : Integrable g (κX u)) :
    Integrable (fun xy : 𝒳 × ℝ ↦ g xy.1) ((κX ⊗ₖ (κY.comap Prod.snd measurable_snd)) u) := by
  refine (ProbabilityTheory.integrable_compProd_iff
    (hg_meas.comp measurable_fst).aestronglyMeasurable).mpr ⟨Eventually.of_forall fun x' ↦ ?_, ?_⟩
  · rw [kernel_comap_snd_apply]; exact integrable_const (g x')
  · refine hg_int.norm.congr (Eventually.of_forall fun x' ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [kernel_comap_snd_apply, integral_const, probReal_univ, one_smul]

private lemma condWeight_eq_integral_fst
    {κX : Kernel (EuclideanSpace ℝ (Fin d)) 𝒳} {κY : Kernel 𝒳 ℝ}
    [IsSFiniteKernel κX] [IsMarkovKernel κY]
    (hκ : κ = κX ⊗ₖ (κY.comap Prod.snd measurable_snd))
    {xStar : 𝒳} {u : EuclideanSpace ℝ (Fin d)}
    (hIntW_prod : Integrable (fun xy : 𝒳 × ℝ ↦ 𝒟.contextWeight xStar xy.1) (κ u)) :
    𝒟.condWeight κ xStar u = ∫ x', 𝒟.contextWeight xStar x' ∂(κX u) := by
  have hκu : κ u = (κX ⊗ₖ (κY.comap Prod.snd measurable_snd)) u := congrArg (· u) hκ
  rw [DecomposedKernel.condWeight_apply, hκu,
    ProbabilityTheory.integral_compProd (hκu ▸ hIntW_prod)]
  refine integral_congr_ae (Eventually.of_forall fun x' ↦ ?_)
  dsimp only; rw [kernel_comap_snd_apply, integral_const_prob]

private lemma integrable_id_of_integrable_sq {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h2 : Integrable (fun y : ℝ ↦ y ^ 2) μ) : Integrable (fun y : ℝ ↦ y) μ := by
  refine ((h2.add (integrable_const (1 : ℝ))).div_const 2).mono'
    measurable_id.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
  dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]; exact abs_le_sq_add_one_div_two y

private lemma integrable_sub_sq_of_sq {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h2 : Integrable (fun y : ℝ ↦ y ^ 2) μ) (c : ℝ) : Integrable (fun y : ℝ ↦ (y - c) ^ 2) μ := by
  have h1 := integrable_id_of_integrable_sq h2
  have hEq : (fun y : ℝ ↦ (y - c) ^ 2) = fun y ↦ (y ^ 2 - 2 * c * y) + c ^ 2 := by ext y; ring
  exact hEq ▸ (h2.sub (h1.const_mul (2 * c))).add (integrable_const _)

private lemma cond_sq_sub_eq_of_model
    {𝒞₀ : Type*} {ψC : 𝒳 → 𝒞₀} {mCond : 𝒞₀ → EuclideanSpace ℝ (Fin d) → ℝ}
    {σSq : EuclideanSpace ℝ (Fin d) → 𝒞₀ → ℝ}
    {κX : Kernel (EuclideanSpace ℝ (Fin d)) 𝒳} {κY : Kernel 𝒳 ℝ} [IsMarkovKernel κY]
    (hModel : IsObservationRegressionModel 𝒟 ψC mCond σSq κX κY) (x' : 𝒳) (mW : ℝ) :
    ∫ y, (y - mW) ^ 2 ∂(κY x') =
      σSq (𝒟.chart x') (ψC x') + (mCond (ψC x') (𝒟.chart x') - mW) ^ 2 := by
  set mC := mCond (ψC x') (𝒟.chart x')
  have hY2 := hModel.integrable_sq x'; have hY1 := integrable_id_of_integrable_sq hY2
  have hDiffSq := integrable_sub_sq_of_sq hY2 mC
  have hCross : Integrable (fun y ↦ 2 * (mC - mW) * (y - mC)) (κY x') :=
    (hY1.sub (integrable_const mC)).const_mul _
  have hDC : Integrable (fun y : ℝ ↦ (y - mC) ^ 2 + 2 * (mC - mW) * (y - mC)) (κY x') :=
    hDiffSq.add hCross
  have hExpand : (fun y : ℝ ↦ (y - mW) ^ 2) =
      fun y ↦ ((y - mC) ^ 2 + 2 * (mC - mW) * (y - mC)) + (mC - mW) ^ 2 := by ext y; ring
  rw [hExpand, integral_add hDC (integrable_const _), integral_add hDiffSq hCross,
    hModel.cond_var_eq x', integral_const_mul, integral_sub hY1 (integrable_const mC),
    hModel.cond_mean_eq x', integral_const_prob, sub_self, mul_zero, add_zero, integral_const_prob]

private lemma sq_integral_le_integral_sq_of_prob
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {g : α → ℝ} (hg : Integrable g μ) (hg2 : Integrable (fun x ↦ g x ^ 2) μ) :
    (∫ x, g x ∂μ) ^ 2 ≤ ∫ x, g x ^ 2 ∂μ := by
  set c := ∫ x, g x ∂μ
  have hNonneg : 0 ≤ ∫ x, (g x - c) ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
  have hSub : Integrable (fun x ↦ g x ^ 2 - 2 * c * g x) μ := hg2.sub (hg.const_mul (2 * c))
  have hEq : (fun x ↦ (g x - c) ^ 2) = fun x ↦ (g x ^ 2 - 2 * c * g x) + c ^ 2 := by ext x; ring
  rw [hEq, integral_add hSub (integrable_const _), integral_sub hg2 (hg.const_mul (2 * c)),
    integral_const_mul, integral_const_prob] at hNonneg
  change 0 ≤ (∫ x, g x ^ 2 ∂μ) - 2 * c * c + c ^ 2 at hNonneg; linarith

/-- Under an observation regression model, if every observation with nonzero context weight
shares the query conditional mean `m_{ψ_C(x★)}(u)`, then `m_W(u; x★)` equals `m_{ψ_C(x★)}(u)`
exactly. -/
theorem DecomposedKernel.smoothedMean_eq_mCond_of_exactSelection
    {𝒞₀ : Type*} {ψC : 𝒳 → 𝒞₀} {mCond : 𝒞₀ → EuclideanSpace ℝ (Fin d) → ℝ}
    {σSq : EuclideanSpace ℝ (Fin d) → 𝒞₀ → ℝ}
    {κX : Kernel (EuclideanSpace ℝ (Fin d)) 𝒳} {κY : Kernel 𝒳 ℝ}
    [IsSFiniteKernel κX] [IsMarkovKernel κY]
    (hModel : IsObservationRegressionModel 𝒟 ψC mCond σSq κX κY)
    (hκ : κ = κX ⊗ₖ (κY.comap Prod.snd measurable_snd))
    {xStar : 𝒳} {u : EuclideanSpace ℝ (Fin d)}
    (hExact : ∀ x', 𝒟.contextWeight xStar x' ≠ 0 → mCond (ψC x') u = mCond (ψC xStar) u)
    (hCondPos : 0 < 𝒟.condWeight κ xStar u) (hW_meas : Measurable (𝒟.contextWeight xStar))
    (hIntW : Integrable (𝒟.contextWeight xStar) (κX u))
    (hIntYW : Integrable (fun xy ↦ xy.2 * 𝒟.contextWeight xStar xy.1) (κ u)) :
    𝒟.smoothedMean κ xStar u = mCond (ψC xStar) u := by
  have hκu : κ u = (κX ⊗ₖ (κY.comap Prod.snd measurable_snd)) u := congrArg (· u) hκ
  have hIntW_prod : Integrable (fun xy : 𝒳 × ℝ ↦ 𝒟.contextWeight xStar xy.1) (κ u) :=
    hκu ▸ integrable_compProd_fst_of_integrable hW_meas hIntW
  have hCondW_eq := condWeight_eq_integral_fst 𝒟 κ hκ hIntW_prod
  have hNum_eq : 𝒟.condWeightedResponse κ xStar u =
      mCond (ψC xStar) u * 𝒟.condWeight κ xStar u := by
    rw [DecomposedKernel.condWeightedResponse_apply, hκu,
      ProbabilityTheory.integral_compProd (hκu ▸ hIntYW), hCondW_eq, ← integral_const_mul]
    simp_rw [kernel_comap_snd_apply, integral_mul_const, hModel.cond_mean_eq]
    refine integral_congr_ae ?_
    filter_upwards [hModel.chart_ae_eq u] with x' hx'; rw [hx']
    by_cases hw : 𝒟.contextWeight xStar x' = 0
    · rw [hw, mul_zero, mul_zero]
    · rw [hExact x' hw, mul_comm]
  rw [DecomposedKernel.smoothedMean_apply, hNum_eq, mul_div_cancel_right₀ _ hCondPos.ne']

/-- Local Lipschitz regularity of `γ_{x★}` implies continuity at `z = ψ_0(x★)`. -/
lemma IsContextKernelRegularAt.continuousAt_condWeight
    {𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η} {κ : Kernel (EuclideanSpace ℝ (Fin d)) (𝒳 × ℝ)} {xStar : 𝒳}
    (hCtx : IsContextKernelRegularAt 𝒟 κ xStar) :
    ContinuousAt (𝒟.condWeight κ xStar) (𝒟.chart xStar) := by
  rcases hCtx.locally_lipschitz with ⟨L, hL, δ₀, hδ₀, hLip⟩
  refine Metric.continuousAt_iff.mpr fun ε hε ↦
    ⟨min δ₀ (ε / (L + 1)), lt_min hδ₀ (div_pos hε (by linarith)), fun u hu ↦ ?_⟩
  rw [lt_min_iff] at hu; rw [Real.dist_eq]
  have h1 : L * ‖u - 𝒟.chart xStar‖ ≤ (L + 1) * ‖u - 𝒟.chart xStar‖ :=
    mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have h2 : (L + 1) * ‖u - 𝒟.chart xStar‖ < (L + 1) * (ε / (L + 1)) :=
    mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hu.2) (by linarith)
  have h3 : (L + 1) * (ε / (L + 1)) = ε := mul_div_cancel₀ ε (by linarith)
  linarith [hLip u (by simpa [dist_eq_norm] using hu.1), h1, h2, h3]

/-- Observation-model bias-variance decomposition of the effective residual factor `Φ(x★)`. -/
theorem DecomposedKernel.residualFactor_eq_of_observationModel
    {𝒞₀ : Type*} {ψC : 𝒳 → 𝒞₀} {mCond : 𝒞₀ → EuclideanSpace ℝ (Fin d) → ℝ}
    {σSq : EuclideanSpace ℝ (Fin d) → 𝒞₀ → ℝ}
    {κX : Kernel (EuclideanSpace ℝ (Fin d)) 𝒳} {κY : Kernel 𝒳 ℝ}
    [IsSFiniteKernel κX] [IsMarkovKernel κY]
    (hModel : IsObservationRegressionModel 𝒟 ψC mCond σSq κX κY)
    (hκ : κ = κX ⊗ₖ (κY.comap Prod.snd measurable_snd)) (xStar : 𝒳)
    (hInt : Integrable (fun xy ↦ (𝒟.contextWeight xStar xy.1) ^ 2 *
        (xy.2 - 𝒟.smoothedMean κ xStar (𝒟.chart xStar)) ^ 2) (κ (𝒟.chart xStar))) :
    𝒟.residualFactor κ xStar =
      (∫ x', (𝒟.contextWeight xStar x') ^ 2 *
        (σSq (𝒟.chart xStar) (ψC x') + (mCond (ψC x') (𝒟.chart xStar) -
          𝒟.smoothedMean κ xStar (𝒟.chart xStar)) ^ 2) ∂(κX (𝒟.chart xStar))) /
        (𝒟.condWeight κ xStar (𝒟.chart xStar)) ^ 2 := by
  have hκz : κ (𝒟.chart xStar) =
      (κX ⊗ₖ (κY.comap Prod.snd measurable_snd)) (𝒟.chart xStar) := congrArg (· (𝒟.chart xStar)) hκ
  rw [DecomposedKernel.residualFactor_apply, DecomposedKernel.residualMoment_apply]
  congr 1; rw [hκz, ProbabilityTheory.integral_compProd (hκz ▸ hInt)]
  simp_rw [kernel_comap_snd_apply, integral_const_mul,
    cond_sq_sub_eq_of_model 𝒟 hModel _ (𝒟.smoothedMean κ xStar (𝒟.chart xStar))]
  exact integral_congr_ae
    ((hModel.chart_ae_eq (𝒟.chart xStar)).mono fun x' hx' ↦ by dsimp only; rw [hx'])

/-- When `W(x★, ·) ≡ 1`, the conditional mean `mCond · z` is constant, and errors are
homoskedastic (`σSq z · = σ₀^2`), the effective residual factor recovers `σ₀^2`. -/
theorem DecomposedKernel.residualFactor_eq_const_of_unitWeight_homoskedastic
    {𝒞₀ : Type*} {ψC : 𝒳 → 𝒞₀} {mCond : 𝒞₀ → EuclideanSpace ℝ (Fin d) → ℝ}
    {σSq : EuclideanSpace ℝ (Fin d) → 𝒞₀ → ℝ}
    {κX : Kernel (EuclideanSpace ℝ (Fin d)) 𝒳} {κY : Kernel 𝒳 ℝ}
    [IsSFiniteKernel κX] [IsMarkovKernel κY]
    (hModel : IsObservationRegressionModel 𝒟 ψC mCond σSq κX κY)
    (hκ : κ = κX ⊗ₖ (κY.comap Prod.snd measurable_snd))
    (xStar : 𝒳) [IsProbabilityMeasure (κX (𝒟.chart xStar))]
    (m₀ σ₀Sq : ℝ) (hW1 : ∀ x', 𝒟.contextWeight xStar x' = 1)
    (hm : ∀ c, mCond c (𝒟.chart xStar) = m₀) (hσ : ∀ c, σSq (𝒟.chart xStar) c = σ₀Sq) :
    𝒟.residualFactor κ xStar = σ₀Sq := by
  set z := 𝒟.chart xStar
  have hκz : κ z = (κX ⊗ₖ (κY.comap Prod.snd measurable_snd)) z := congrArg (· z) hκ
  have hIntW_prod : Integrable (fun xy : 𝒳 × ℝ ↦ 𝒟.contextWeight xStar xy.1) (κ z) := by
    have hEq : (fun xy : 𝒳 × ℝ ↦ 𝒟.contextWeight xStar xy.1) = fun _ ↦ 1 := by
      ext xy; exact hW1 xy.1
    rw [hEq, hκz]; exact integrable_compProd_fst_of_integrable measurable_const (integrable_const 1)
  have hCondW1 : 𝒟.condWeight κ xStar z = 1 := by
    rw [condWeight_eq_integral_fst 𝒟 κ hκ hIntW_prod]; simp_rw [hW1]; exact integral_const_prob _ 1
  have hY2_inner : ∀ᵐ x' ∂(κX z), ∫ y, y ^ 2 ∂(κY x') = σ₀Sq + m₀ ^ 2 := by
    filter_upwards [hModel.chart_ae_eq z] with x' hx'
    have hY2 := hModel.integrable_sq x'; have hY1 := integrable_id_of_integrable_sq hY2
    have hD2 : Integrable (fun y : ℝ ↦ (y - m₀) ^ 2 + 2 * m₀ * y) (κY x') :=
      (integrable_sub_sq_of_sq hY2 m₀).add (hY1.const_mul (2 * m₀))
    have hEq : (fun y : ℝ ↦ y ^ 2) = fun y ↦ ((y - m₀) ^ 2 + 2 * m₀ * y) - m₀ ^ 2 := by ext y; ring
    rw [hEq, integral_sub hD2 (integrable_const _),
      integral_add (integrable_sub_sq_of_sq hY2 m₀) (hY1.const_mul (2 * m₀)), integral_const_mul,
      integral_const_prob]
    have hV := hModel.cond_var_eq x'; have hM := hModel.cond_mean_eq x'
    rw [hx', hm, hσ] at hV; rw [hx', hm] at hM; rw [hV, hM]; ring
  have hIntY_prod : Integrable (fun xy : 𝒳 × ℝ ↦ xy.2 * 𝒟.contextWeight xStar xy.1) (κ z) := by
    have hEq : (fun xy : 𝒳 × ℝ ↦ xy.2 * 𝒟.contextWeight xStar xy.1) = fun xy ↦ xy.2 := by
      ext xy; rw [hW1 xy.1, mul_one]
    rw [hEq, hκz]
    refine (ProbabilityTheory.integrable_compProd_iff
      measurable_snd.aestronglyMeasurable).mpr ⟨Eventually.of_forall fun x' ↦ ?_, ?_⟩
    · rw [kernel_comap_snd_apply]; exact integrable_id_of_integrable_sq (hModel.integrable_sq x')
    · simp_rw [kernel_comap_snd_apply]
      refine (integrable_const ((σ₀Sq + m₀ ^ 2 + 1) / 2)).mono'
        stronglyMeasurable_id.norm.integral_kernel.aestronglyMeasurable ?_
      filter_upwards [hY2_inner] with x' hx'
      rw [Real.norm_of_nonneg (integral_nonneg fun y ↦ norm_nonneg y)]
      have hY2 := hModel.integrable_sq x'
      have hDom : Integrable (fun y : ℝ ↦ (y ^ 2 + 1) / 2) (κY x') :=
        (hY2.add (integrable_const (1 : ℝ))).div_const 2
      have hIntLe := integral_mono (integrable_id_of_integrable_sq hY2).norm hDom
        (fun y ↦ by rw [Real.norm_eq_abs]; exact abs_le_sq_add_one_div_two y)
      have hSum : Integrable (fun y : ℝ ↦ y ^ 2 + 1) (κY x') := hY2.add (integrable_const _)
      rw [integral_div, integral_add hY2 (integrable_const _), integral_const_prob, hx'] at hIntLe
      exact hIntLe
  have hmW : 𝒟.smoothedMean κ xStar z = m₀ := by
    rw [DecomposedKernel.smoothedMean_apply, DecomposedKernel.condWeightedResponse_apply, hCondW1,
      div_one, hκz, ProbabilityTheory.integral_compProd (hκz ▸ hIntY_prod)]
    simp_rw [kernel_comap_snd_apply]
    have hInner : ∀ᵐ x' ∂(κX z), ∫ y, y * 𝒟.contextWeight xStar x' ∂(κY x') = m₀ := by
      filter_upwards [hModel.chart_ae_eq z] with x' hx'
      simp_rw [hW1 x', mul_one]
      simpa [hx', hm] using hModel.cond_mean_eq x'
    rw [integral_congr_ae hInner, integral_const_prob]
  have hIntRes : Integrable (fun xy : 𝒳 × ℝ ↦
      (𝒟.contextWeight xStar xy.1) ^ 2 * (xy.2 - 𝒟.smoothedMean κ xStar z) ^ 2) (κ z) := by
    have hEq : (fun xy : 𝒳 × ℝ ↦ (𝒟.contextWeight xStar xy.1) ^ 2 *
        (xy.2 - 𝒟.smoothedMean κ xStar z) ^ 2) = fun xy ↦ (xy.2 - m₀) ^ 2 := by
      ext xy; rw [hW1 xy.1, one_pow, one_mul, hmW]
    rw [hEq, hκz]
    refine (ProbabilityTheory.integrable_compProd_iff
      ((measurable_snd.sub measurable_const).pow_const 2).aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact Eventually.of_forall fun x' ↦
        (kernel_comap_snd_apply κY z x').symm ▸ integrable_sub_sq_of_sq (hModel.integrable_sq x') m₀
    · refine (integrable_const σ₀Sq).congr ?_
      filter_upwards [hModel.chart_ae_eq z] with x' hx'; rw [kernel_comap_snd_apply]
      have hNorm : (fun y : ℝ ↦ ‖((x', y).2 - m₀) ^ 2‖) = fun y ↦ (y - m₀) ^ 2 := by
        ext y; exact Real.norm_of_nonneg (sq_nonneg _)
      dsimp only [Pi.sub_apply]; rw [hNorm]; simpa [hx', hm, hσ] using (hModel.cond_var_eq x').symm
  rw [𝒟.residualFactor_eq_of_observationModel κ hModel hκ xStar hIntRes]
  change (∫ x', (𝒟.contextWeight xStar x') ^ 2 * (σSq z (ψC x') +
    (mCond (ψC x') z - 𝒟.smoothedMean κ xStar z) ^ 2) ∂(κX z)) / (𝒟.condWeight κ xStar z) ^ 2 =
    σ₀Sq
  simp_rw [hW1, hσ, hm, hmW, hCondW1]; simp

/-- Even with zero observation noise (`σ^2(z, ·) = 0`), context mixing yields a strictly
positive residual factor `Φ(x★) > 0` whenever the context-mean discrepancy has positive
squared-weight integral. -/
theorem DecomposedKernel.residualFactor_pos_of_contextMixing
    {𝒞₀ : Type*} {ψC : 𝒳 → 𝒞₀} {mCond : 𝒞₀ → EuclideanSpace ℝ (Fin d) → ℝ}
    {σSq : EuclideanSpace ℝ (Fin d) → 𝒞₀ → ℝ}
    {κX : Kernel (EuclideanSpace ℝ (Fin d)) 𝒳} {κY : Kernel 𝒳 ℝ}
    [IsSFiniteKernel κX] [IsMarkovKernel κY]
    (hModel : IsObservationRegressionModel 𝒟 ψC mCond σSq κX κY)
    (hκ : κ = κX ⊗ₖ (κY.comap Prod.snd measurable_snd)) (xStar : 𝒳)
    (hσ : σSq (𝒟.chart xStar) = 0) (hCondPos : 0 < 𝒟.condWeight κ xStar (𝒟.chart xStar))
    (hInt : Integrable (fun xy ↦ (𝒟.contextWeight xStar xy.1) ^ 2 *
        (xy.2 - 𝒟.smoothedMean κ xStar (𝒟.chart xStar)) ^ 2) (κ (𝒟.chart xStar)))
    (hMixPos : 0 < ∫ x', (𝒟.contextWeight xStar x') ^ 2 *
      (mCond (ψC x') (𝒟.chart xStar) -
        𝒟.smoothedMean κ xStar (𝒟.chart xStar)) ^ 2 ∂(κX (𝒟.chart xStar))) :
    0 < 𝒟.residualFactor κ xStar := by
  rw [𝒟.residualFactor_eq_of_observationModel κ hModel hκ xStar hInt]
  simp only [hσ, Pi.zero_apply, zero_add]; exact div_pos hMixPos (sq_pos_of_pos hCondPos)

/-- Weight-induced variance inflation: whenever the conditional residual variance plus context
discrepancy dominates `σ₀^2 ≥ 0`, Cauchy–Schwarz `(∫ W)^2 ≤ ∫ W^2` gives `σ₀^2 ≤ Φ(x★)`. -/
theorem DecomposedKernel.residualFactor_ge_of_weightInflation
    {𝒞₀ : Type*} {ψC : 𝒳 → 𝒞₀} {mCond : 𝒞₀ → EuclideanSpace ℝ (Fin d) → ℝ}
    {σSq : EuclideanSpace ℝ (Fin d) → 𝒞₀ → ℝ}
    {κX : Kernel (EuclideanSpace ℝ (Fin d)) 𝒳} {κY : Kernel 𝒳 ℝ}
    [IsSFiniteKernel κX] [IsMarkovKernel κY]
    (hModel : IsObservationRegressionModel 𝒟 ψC mCond σSq κX κY)
    (hκ : κ = κX ⊗ₖ (κY.comap Prod.snd measurable_snd))
    (xStar : 𝒳) [IsProbabilityMeasure (κX (𝒟.chart xStar))] (σ₀Sq : ℝ)
    (hCondPos : 0 < 𝒟.condWeight κ xStar (𝒟.chart xStar)) (hσ₀ : 0 ≤ σ₀Sq)
    (hLower : ∀ x', σ₀Sq ≤ σSq (𝒟.chart xStar) (ψC x') +
      (mCond (ψC x') (𝒟.chart xStar) - 𝒟.smoothedMean κ xStar (𝒟.chart xStar)) ^ 2)
    (hW_meas : Measurable (𝒟.contextWeight xStar))
    (hIntWSq : Integrable (fun x' ↦ (𝒟.contextWeight xStar x') ^ 2) (κX (𝒟.chart xStar)))
    (hInt : Integrable (fun xy ↦ (𝒟.contextWeight xStar xy.1) ^ 2 *
        (xy.2 - 𝒟.smoothedMean κ xStar (𝒟.chart xStar)) ^ 2) (κ (𝒟.chart xStar))) :
    σ₀Sq ≤ 𝒟.residualFactor κ xStar := by
  set z := 𝒟.chart xStar
  have hκz : κ z = (κX ⊗ₖ (κY.comap Prod.snd measurable_snd)) z := congrArg (· z) hκ
  have hIntW : Integrable (𝒟.contextWeight xStar) (κX z) := by
    refine ((hIntWSq.add (integrable_const (1 : ℝ))).div_const 2).mono'
      hW_meas.aestronglyMeasurable (Eventually.of_forall fun x' ↦ ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]
    exact abs_le_sq_add_one_div_two (𝒟.contextWeight xStar x')
  have hCondW_eq := condWeight_eq_integral_fst 𝒟 κ hκ
    (hκz ▸ integrable_compProd_fst_of_integrable hW_meas hIntW)
  have hCS := hCondW_eq ▸ sq_integral_le_integral_sq_of_prob hIntW hIntWSq
  have hIntRHS : Integrable (fun x' ↦ (𝒟.contextWeight xStar x') ^ 2 *
      (σSq z (ψC x') + (mCond (ψC x') z - 𝒟.smoothedMean κ xStar z) ^ 2)) (κX z) := by
    refine (hκz ▸ hInt).integral_compProd.congr ?_
    filter_upwards [hModel.chart_ae_eq z] with x' hx'
    rw [kernel_comap_snd_apply, integral_const_mul,
      cond_sq_sub_eq_of_model 𝒟 hModel x' (𝒟.smoothedMean κ xStar z), hx']
  have hNumMono : σ₀Sq * ∫ x', (𝒟.contextWeight xStar x') ^ 2 ∂(κX z) ≤
      ∫ x', (𝒟.contextWeight xStar x') ^ 2 *
        (σSq z (ψC x') + (mCond (ψC x') z - 𝒟.smoothedMean κ xStar z) ^ 2) ∂(κX z) := by
    rw [← integral_const_mul]
    refine integral_mono (hIntWSq.const_mul σ₀Sq) hIntRHS fun x' ↦ ?_
    rw [mul_comm σ₀Sq]; exact mul_le_mul_of_nonneg_left (hLower x') (sq_nonneg _)
  rw [𝒟.residualFactor_eq_of_observationModel κ hModel hκ xStar hInt,
    le_div_iff₀ (sq_pos_of_pos hCondPos)]
  exact le_trans (mul_le_mul_of_nonneg_left hCS hσ₀) hNumMono

end ContextSelectionAndResidualFactor

/-- Under the data, context-regularity, and positivity assumptions, both `γ_{x★}` and the
effective design density `q_{x★} = f_Z γ_{x★}` are uniformly bounded away from zero on a closed
ball inside the smooth neighborhood `U`. -/
theorem exists_ball_pos_condWeight_effectiveDensity
    {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] {d p J : ℕ} {𝒞 Η : Fin J → Type*}
    {P : Measure Ω} {X : ℕ → Ω → 𝒳} {Y : ℕ → Ω → ℝ} {X₀ : Ω → 𝒳} {Y₀ : Ω → ℝ}
    {𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η} {κ : Kernel (EuclideanSpace ℝ (Fin d)) (𝒳 × ℝ)}
    {fZ : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : 𝒳}
    (hData : IsDesignSmoothAt (p := p) P X Y X₀ Y₀ 𝒟 κ fZ xStar)
    (hCtx : IsContextKernelRegularAt 𝒟 κ xStar) (hPos : IsContextWeightPositiveAt 𝒟 κ xStar) :
    ∃ U : Set (EuclideanSpace ℝ (Fin d)),
      IsOpen U ∧ 𝒟.chart xStar ∈ U ∧ ContinuousOn fZ U ∧
      (∀ u ∈ U, Integrable (fun xy ↦ xy.2 * 𝒟.contextWeight xStar xy.1) (κ u)) ∧
      ContDiffOn ℝ ((p + 1 : ℕ) : WithTop ℕ∞) (𝒟.smoothedMean κ xStar) U ∧
      ∃ δ > 0, ∃ cγ > 0, ∃ cq > 0, Metric.closedBall (𝒟.chart xStar) δ ⊆ U ∧
        ∀ u ∈ Metric.closedBall (𝒟.chart xStar) δ,
          cγ ≤ 𝒟.condWeight κ xStar u ∧ cq ≤ 𝒟.effectiveDensity κ fZ xStar u := by
  rcases hData.exists_local_smooth with ⟨U, hU_open, hzU, hfZ_cont, hIntU, hSmooth⟩
  set z := 𝒟.chart xStar
  obtain ⟨r₁, hr₁, hr₁U⟩ := Metric.isOpen_iff.mp hU_open z hzU
  obtain ⟨r₂, hr₂, hr₂f⟩ := Metric.continuousAt_iff.mp
    (hfZ_cont.continuousAt (hU_open.mem_nhds hzU)) (fZ z / 2) (half_pos hData.fZ_pos)
  have hγ_pos : 0 < 𝒟.condWeight κ xStar z := (isContextWeightPositiveAt_iff_pos 𝒟 κ xStar).mp hPos
  obtain ⟨r₃, hr₃, hr₃γ⟩ := Metric.continuousAt_iff.mp hCtx.continuousAt_condWeight
    (𝒟.condWeight κ xStar z / 2) (half_pos hγ_pos)
  refine ⟨U, hU_open, hzU, hfZ_cont, hIntU, hSmooth, min (r₁ / 2) (min (r₂ / 2) (r₃ / 2)),
    lt_min (half_pos hr₁) (lt_min (half_pos hr₂) (half_pos hr₃)),
    𝒟.condWeight κ xStar z / 2, half_pos hγ_pos, (fZ z / 2) * (𝒟.condWeight κ xStar z / 2),
    mul_pos (half_pos hData.fZ_pos) (half_pos hγ_pos), fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · rw [Metric.mem_closedBall] at hu
    exact hr₁U (Metric.mem_ball.mpr (lt_of_le_of_lt (le_trans hu (min_le_left _ _))
      (half_lt_self hr₁)))
  · rw [Metric.mem_closedBall] at hu
    have hfZ_low : fZ z / 2 ≤ fZ u := by
      have := (Real.dist_eq _ _) ▸ hr₂f (lt_of_le_of_lt
        (le_trans hu (le_trans (min_le_right _ _) (min_le_left _ _))) (half_lt_self hr₂))
      linarith [(abs_lt.mp this).1]
    have hγ_low : 𝒟.condWeight κ xStar z / 2 ≤ 𝒟.condWeight κ xStar u := by
      have := (Real.dist_eq _ _) ▸ hr₃γ (lt_of_le_of_lt
        (le_trans hu (le_trans (min_le_right _ _) (min_le_right _ _))) (half_lt_self hr₃))
      linarith [(abs_lt.mp this).1]
    exact ⟨hγ_low, (DecomposedKernel.effectiveDensity_apply 𝒟 κ fZ xStar u).symm ▸
      mul_le_mul hfZ_low hγ_low (half_pos hγ_pos).le (hData.fZ_nonneg u)⟩

end Papers.arxiv_2604_25237
