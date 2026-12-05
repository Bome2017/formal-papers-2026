module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. D. Johnson, R. N. Mohapatra, Shankhadeep
   Mondal, "Inequalities for Pairs of Measure Spaces and Applications", arXiv:2603.06241,
   https://arxiv.org/abs/2603.06241. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Prod

import PaperLib.Analysis.Convex.IntervalJensen.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Product-Measure Kernel Jensen Inequality

This module formalizes the weighted kernel degree `Papers.arxiv_2603_06241.kernelDegree`, the
average kernel degree `Papers.arxiv_2603_06241.avgKernelDegree`, their Fubini mean-degree and
key product-integral identities, and the main Jensen inequality and strict-convexity equality
characterization on arbitrary convex intervals `I ⊆ ℝ`.

## Main declarations

* `Papers.arxiv_2603_06241.kernelDegree`,
  `Papers.arxiv_2603_06241.kernelDegree_def`: weighted kernel degree `∫ e, M v e * wt e ∂τ`,
  together with `@[simp]` zero, constant, scalar-multiplication, and negation lemmas, a.e.
  congruence lemmas, and additivity lemmas.
* `Papers.arxiv_2603_06241.avgKernelDegree`, `Papers.arxiv_2603_06241.avgKernelDegree_def`,
  `Papers.arxiv_2603_06241.avgKernelDegree_eq_average`: normalized mean degree
  `(μ.real Set.univ)⁻¹ * ∫ δ`, shown equal to `⨍ v, δ v ∂μ`, with `@[simp]` and linearity APIs.
* `Papers.arxiv_2603_06241.integrable_kernelDegree`: integrability of `kernelDegree M wt τ`
  from product integrability of `(v, e) ↦ M v e * wt e`.
* `Papers.arxiv_2603_06241.avgKernelDegree_eq`: Fubini identity expressing the average kernel
  degree in terms of the constant marginal integral `c`, total weight integral `∫ e, wt e ∂τ`,
  and `μ.real univ`.
* `Papers.arxiv_2603_06241.integrable_kernelDegree_mul_apply`,
  `Papers.arxiv_2603_06241.integral_prod_mul_kernelDegree`: reduction of the normalized product
  interaction integral to `∫ v, δ v * φ (δ v) ∂μ`.
* `Papers.arxiv_2603_06241.productKernel_jensen_ineq`,
  `Papers.arxiv_2603_06241.productKernel_jensen_eq_iff`,
  `Papers.arxiv_2603_06241.productKernel_integrable_of_bounded`: the product-measure Jensen
  inequality, its strict-convexity equality characterization, and the bounded-`φ` integrability
  sufficiency lemma.
* `Papers.arxiv_2603_06241.productKernel_continuous_nonvacuity_witness`: non-degenerate
  continuous witness on `([0, 1], volume)` and `([0, 2], volume)` with `M v e = v + 1 / 2`,
  `wt e = e + 1`, `φ = Real.log`, and `I = Set.Ioi 0`, establishing strict inequality.

## Source correspondence

* `new_main.tex` (`arXiv:2603.06241`):
  - `\label{t3}`: `Papers.arxiv_2603_06241.productKernel_jensen_ineq`,
    `Papers.arxiv_2603_06241.productKernel_jensen_eq_iff`, and
    `Papers.arxiv_2603_06241.productKernel_integrable_of_bounded`.
  - `\label{eq:key-identity}`: `Papers.arxiv_2603_06241.integral_prod_mul_kernelDegree` and
    `Papers.arxiv_2603_06241.integrable_kernelDegree_mul_apply`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_06241

open Filter MeasureTheory PaperLib

section KernelDegree

/-- The weighted kernel degree `∫ e, M v e * wt e ∂τ` of `v : V` with respect to kernel
`M : V → E → ℝ`, weight `wt : E → ℝ`, and measure `τ : Measure E`. -/
noncomputable def kernelDegree {V E : Type*} [MeasurableSpace E]
    (M : V → E → ℝ) (wt : E → ℝ) (τ : Measure E) (v : V) : ℝ :=
  ∫ e, M v e * wt e ∂τ

/-- Definitional unfolding of `Papers.arxiv_2603_06241.kernelDegree`. -/
theorem kernelDegree_def {V E : Type*} [MeasurableSpace E]
    (M : V → E → ℝ) (wt : E → ℝ) (τ : Measure E) (v : V) :
    kernelDegree M wt τ v = ∫ e, M v e * wt e ∂τ := rfl

@[simp]
theorem kernelDegree_zero_left {V E : Type*} [MeasurableSpace E]
    (wt : E → ℝ) (τ : Measure E) (v : V) :
    kernelDegree (0 : V → E → ℝ) wt τ v = 0 := by
  simp [kernelDegree_def]

@[simp]
theorem kernelDegree_zero_right {V E : Type*} [MeasurableSpace E]
    (M : V → E → ℝ) (τ : Measure E) (v : V) :
    kernelDegree M (0 : E → ℝ) τ v = 0 := by
  simp [kernelDegree_def]

@[simp]
theorem kernelDegree_zero_measure {V E : Type*} [MeasurableSpace E]
    (M : V → E → ℝ) (wt : E → ℝ) (v : V) :
    kernelDegree M wt (0 : Measure E) v = 0 := by
  simp [kernelDegree_def]

@[simp]
theorem kernelDegree_const_left {V E : Type*} [MeasurableSpace E]
    (c : ℝ) (wt : E → ℝ) (τ : Measure E) (v : V) :
    kernelDegree (fun _ _ ↦ c) wt τ v = c * ∫ e, wt e ∂τ := by
  rw [kernelDegree_def, integral_const_mul]

@[simp]
theorem kernelDegree_const_right {V E : Type*} [MeasurableSpace E]
    (M : V → E → ℝ) (c : ℝ) (τ : Measure E) (v : V) :
    kernelDegree M (fun _ ↦ c) τ v = (∫ e, M v e ∂τ) * c := by
  rw [kernelDegree_def, integral_mul_const]

@[simp]
theorem kernelDegree_smul_left {V E : Type*} [MeasurableSpace E]
    (c : ℝ) (M : V → E → ℝ) (wt : E → ℝ) (τ : Measure E) (v : V) :
    kernelDegree (c • M) wt τ v = c * kernelDegree M wt τ v := by
  simp only [kernelDegree_def, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

@[simp]
theorem kernelDegree_smul_right {V E : Type*} [MeasurableSpace E]
    (M : V → E → ℝ) (c : ℝ) (wt : E → ℝ) (τ : Measure E) (v : V) :
    kernelDegree M (c • wt) τ v = c * kernelDegree M wt τ v := by
  simp only [kernelDegree_def, Pi.smul_apply, smul_eq_mul, mul_left_comm, integral_const_mul]

@[simp]
theorem kernelDegree_neg_left {V E : Type*} [MeasurableSpace E]
    (M : V → E → ℝ) (wt : E → ℝ) (τ : Measure E) (v : V) :
    kernelDegree (-M) wt τ v = -kernelDegree M wt τ v := by
  simp only [kernelDegree_def, Pi.neg_apply, neg_mul, integral_neg]

@[simp]
theorem kernelDegree_neg_right {V E : Type*} [MeasurableSpace E]
    (M : V → E → ℝ) (wt : E → ℝ) (τ : Measure E) (v : V) :
    kernelDegree M (-wt) τ v = -kernelDegree M wt τ v := by
  simp only [kernelDegree_def, Pi.neg_apply, mul_neg, integral_neg]

theorem kernelDegree_congr_ae {V E : Type*} [MeasurableSpace E]
    {M₁ M₂ : V → E → ℝ} {wt₁ wt₂ : E → ℝ} {τ : Measure E} {v : V}
    (hM : M₁ v =ᵐ[τ] M₂ v) (hwt : wt₁ =ᵐ[τ] wt₂) :
    kernelDegree M₁ wt₁ τ v = kernelDegree M₂ wt₂ τ v := by
  refine integral_congr_ae ?_
  filter_upwards [hM, hwt] with e hMe hwte
  rw [hMe, hwte]

theorem kernelDegree_congr_left_ae {V E : Type*} [MeasurableSpace E]
    {M₁ M₂ : V → E → ℝ} {wt : E → ℝ} {τ : Measure E} {v : V}
    (hM : M₁ v =ᵐ[τ] M₂ v) :
    kernelDegree M₁ wt τ v = kernelDegree M₂ wt τ v :=
  kernelDegree_congr_ae hM EventuallyEq.rfl

theorem kernelDegree_congr_right_ae {V E : Type*} [MeasurableSpace E]
    {M : V → E → ℝ} {wt₁ wt₂ : E → ℝ} {τ : Measure E} {v : V}
    (hwt : wt₁ =ᵐ[τ] wt₂) :
    kernelDegree M wt₁ τ v = kernelDegree M wt₂ τ v :=
  kernelDegree_congr_ae EventuallyEq.rfl hwt

theorem kernelDegree_add_left {V E : Type*} [MeasurableSpace E]
    {M₁ M₂ : V → E → ℝ} {wt : E → ℝ} {τ : Measure E} {v : V}
    (h₁ : Integrable (fun e ↦ M₁ v e * wt e) τ)
    (h₂ : Integrable (fun e ↦ M₂ v e * wt e) τ) :
    kernelDegree (M₁ + M₂) wt τ v = kernelDegree M₁ wt τ v + kernelDegree M₂ wt τ v := by
  simp only [kernelDegree_def, Pi.add_apply, add_mul]
  exact integral_add h₁ h₂

theorem kernelDegree_add_right {V E : Type*} [MeasurableSpace E]
    {M : V → E → ℝ} {wt₁ wt₂ : E → ℝ} {τ : Measure E} {v : V}
    (h₁ : Integrable (fun e ↦ M v e * wt₁ e) τ)
    (h₂ : Integrable (fun e ↦ M v e * wt₂ e) τ) :
    kernelDegree M (wt₁ + wt₂) τ v = kernelDegree M wt₁ τ v + kernelDegree M wt₂ τ v := by
  simp only [kernelDegree_def, Pi.add_apply, mul_add]
  exact integral_add h₁ h₂

theorem kernelDegree_sub_left {V E : Type*} [MeasurableSpace E]
    {M₁ M₂ : V → E → ℝ} {wt : E → ℝ} {τ : Measure E} {v : V}
    (h₁ : Integrable (fun e ↦ M₁ v e * wt e) τ)
    (h₂ : Integrable (fun e ↦ M₂ v e * wt e) τ) :
    kernelDegree (M₁ - M₂) wt τ v = kernelDegree M₁ wt τ v - kernelDegree M₂ wt τ v := by
  simp only [kernelDegree_def, Pi.sub_apply, sub_mul]
  exact integral_sub h₁ h₂

theorem kernelDegree_sub_right {V E : Type*} [MeasurableSpace E]
    {M : V → E → ℝ} {wt₁ wt₂ : E → ℝ} {τ : Measure E} {v : V}
    (h₁ : Integrable (fun e ↦ M v e * wt₁ e) τ)
    (h₂ : Integrable (fun e ↦ M v e * wt₂ e) τ) :
    kernelDegree M (wt₁ - wt₂) τ v = kernelDegree M wt₁ τ v - kernelDegree M wt₂ τ v := by
  simp only [kernelDegree_def, Pi.sub_apply, mul_sub]
  exact integral_sub h₁ h₂

theorem kernelDegree_nonneg_of_ae {V E : Type*} [MeasurableSpace E]
    {M : V → E → ℝ} {wt : E → ℝ} {τ : Measure E} {v : V}
    (h : ∀ᵐ e ∂τ, 0 ≤ M v e * wt e) :
    0 ≤ kernelDegree M wt τ v :=
  integral_nonneg_of_ae h

end KernelDegree

section AvgKernelDegree

/-- The normalized average `(μ.real Set.univ)⁻¹ * ∫ v, δ v ∂μ` of a degree function
`δ : V → ℝ` with respect to `μ : Measure V`. -/
noncomputable def avgKernelDegree {V : Type*} [MeasurableSpace V]
    (μ : Measure V) (δ : V → ℝ) : ℝ :=
  (μ.real Set.univ)⁻¹ * ∫ v, δ v ∂μ

/-- Definitional unfolding of `Papers.arxiv_2603_06241.avgKernelDegree`. -/
theorem avgKernelDegree_def {V : Type*} [MeasurableSpace V]
    (μ : Measure V) (δ : V → ℝ) :
    avgKernelDegree μ δ = (μ.real Set.univ)⁻¹ * ∫ v, δ v ∂μ := rfl

/-- `Papers.arxiv_2603_06241.avgKernelDegree` agrees unconditionally with
`MeasureTheory.average`. -/
theorem avgKernelDegree_eq_average {V : Type*} [MeasurableSpace V]
    (μ : Measure V) (δ : V → ℝ) :
    avgKernelDegree μ δ = ⨍ v, δ v ∂μ := by
  rw [avgKernelDegree_def, average_eq, smul_eq_mul]

@[simp]
theorem avgKernelDegree_zero {V : Type*} [MeasurableSpace V] (μ : Measure V) :
    avgKernelDegree μ (0 : V → ℝ) = 0 := by
  simp [avgKernelDegree_def]

@[simp]
theorem avgKernelDegree_zero_measure {V : Type*} [MeasurableSpace V] (δ : V → ℝ) :
    avgKernelDegree (0 : Measure V) δ = 0 := by
  simp [avgKernelDegree_def]

@[simp]
theorem avgKernelDegree_const {V : Type*} [MeasurableSpace V]
    (μ : Measure V) [IsFiniteMeasure μ] [NeZero μ] (c : ℝ) :
    avgKernelDegree μ (fun _ ↦ c) = c := by
  rw [avgKernelDegree_eq_average, average_const]

@[simp]
theorem avgKernelDegree_smul {V : Type*} [MeasurableSpace V]
    (μ : Measure V) (c : ℝ) (δ : V → ℝ) :
    avgKernelDegree μ (c • δ) = c * avgKernelDegree μ δ := by
  simp only [avgKernelDegree_def, Pi.smul_def, smul_eq_mul, integral_const_mul]
  ring

@[simp]
theorem avgKernelDegree_neg {V : Type*} [MeasurableSpace V]
    (μ : Measure V) (δ : V → ℝ) :
    avgKernelDegree μ (-δ) = -avgKernelDegree μ δ := by
  simp only [avgKernelDegree_def, Pi.neg_def, integral_neg, mul_neg]

theorem avgKernelDegree_congr_ae {V : Type*} [MeasurableSpace V]
    {μ : Measure V} {δ₁ δ₂ : V → ℝ} (h : δ₁ =ᵐ[μ] δ₂) :
    avgKernelDegree μ δ₁ = avgKernelDegree μ δ₂ := by
  rw [avgKernelDegree_eq_average, avgKernelDegree_eq_average]
  exact average_congr h

theorem avgKernelDegree_add {V : Type*} [MeasurableSpace V]
    {μ : Measure V} {δ₁ δ₂ : V → ℝ} (h₁ : Integrable δ₁ μ) (h₂ : Integrable δ₂ μ) :
    avgKernelDegree μ (δ₁ + δ₂) = avgKernelDegree μ δ₁ + avgKernelDegree μ δ₂ := by
  simp only [avgKernelDegree_eq_average]
  exact average_add h₁ h₂

theorem avgKernelDegree_sub {V : Type*} [MeasurableSpace V]
    {μ : Measure V} {δ₁ δ₂ : V → ℝ} (h₁ : Integrable δ₁ μ) (h₂ : Integrable δ₂ μ) :
    avgKernelDegree μ (δ₁ - δ₂) = avgKernelDegree μ δ₁ - avgKernelDegree μ δ₂ := by
  simp only [avgKernelDegree_eq_average]
  exact average_sub h₁ h₂

theorem avgKernelDegree_nonneg_of_ae {V : Type*} [MeasurableSpace V]
    {μ : Measure V} {δ : V → ℝ} (h : 0 ≤ᵐ[μ] δ) :
    0 ≤ avgKernelDegree μ δ := by
  rw [avgKernelDegree_eq_average]
  exact average_nonneg_of_ae h

end AvgKernelDegree

section FubiniIdentities

/-- Integrability of `kernelDegree M wt τ` with respect to `μ` under product integrability of
`(v, e) ↦ M v e * wt e`. -/
theorem integrable_kernelDegree {V E : Type*} [MeasurableSpace V] [MeasurableSpace E]
    {μ : Measure V} {τ : Measure E} [SFinite τ] {M : V → E → ℝ} {wt : E → ℝ}
    (hMwt : Integrable (fun p : V × E ↦ M p.1 p.2 * wt p.2) (μ.prod τ)) :
    Integrable (kernelDegree M wt τ) μ :=
  hMwt.integral_prod_left

/-- Formula for the average kernel degree in terms of the constant marginal integral `c`, total
weight integral `∫ e, wt e ∂τ`, and `μ.real Set.univ`. -/
theorem avgKernelDegree_eq {V E : Type*} [MeasurableSpace V] [MeasurableSpace E]
    {μ : Measure V} {τ : Measure E} [SFinite τ] {M : V → E → ℝ} {wt : E → ℝ} {c : ℝ}
    (hμ_pos : 0 < μ Set.univ) (hμ_fin : μ Set.univ < ⊤)
    (hMwt : Integrable (fun p : V × E ↦ M p.1 p.2 * wt p.2) (μ.prod τ))
    (hc : ∀ᵐ e ∂τ, ∫ v, M v e ∂μ = c) :
    avgKernelDegree μ (kernelDegree M wt τ) = c * (∫ e, wt e ∂τ) / μ.real Set.univ := by
  have : IsFiniteMeasure μ := ⟨hμ_fin⟩
  have hμ_ne : μ.real Set.univ ≠ 0 := by
    rw [measureReal_def]
    exact (ENNReal.toReal_pos hμ_pos.ne' hμ_fin.ne).ne'
  refine eq_div_of_mul_eq hμ_ne ?_
  calc
    avgKernelDegree μ (kernelDegree M wt τ) * μ.real Set.univ
      = ∫ v, kernelDegree M wt τ v ∂μ := by
          rw [avgKernelDegree_def, mul_comm, ← mul_assoc, mul_inv_cancel₀ hμ_ne, one_mul]
    _ = ∫ p : V × E, M p.1 p.2 * wt p.2 ∂(μ.prod τ) :=
          (integral_prod (fun p : V × E ↦ M p.1 p.2 * wt p.2) hMwt).symm
    _ = ∫ e, (∫ v, M v e * wt e ∂μ) ∂τ :=
          integral_prod_symm (fun p : V × E ↦ M p.1 p.2 * wt p.2) hMwt
    _ = ∫ e, (∫ v, M v e ∂μ) * wt e ∂τ := by
          refine integral_congr_ae (Eventually.of_forall fun e ↦ ?_)
          exact integral_mul_const (wt e) (fun v ↦ M v e)
    _ = ∫ e, c * wt e ∂τ := by
          refine integral_congr_ae ?_
          filter_upwards [hc] with e he
          rw [he]
    _ = c * ∫ e, wt e ∂τ := integral_const_mul c wt

private lemma integral_mul_kernelDegree_eq {V E : Type*} [MeasurableSpace E]
    (M : V → E → ℝ) (wt : E → ℝ) (τ : Measure E) (φ : ℝ → ℝ) (v : V) :
    ∫ e, φ (kernelDegree M wt τ v) * M v e * wt e ∂τ =
      kernelDegree M wt τ v * φ (kernelDegree M wt τ v) := by
  simp_rw [mul_assoc]
  rw [integral_const_mul, ← kernelDegree_def, mul_comm]

/-- Integrability of `v ↦ kernelDegree M wt τ v * φ (kernelDegree M wt τ v)` with respect to `μ`
from product integrability of `(v, e) ↦ φ (kernelDegree M wt τ v) * M v e * wt e`. -/
theorem integrable_kernelDegree_mul_apply {V E : Type*} [MeasurableSpace V] [MeasurableSpace E]
    {μ : Measure V} {τ : Measure E} [SFinite τ]
    {M : V → E → ℝ} {wt : E → ℝ} {φ : ℝ → ℝ}
    (hφMwt : Integrable
      (fun p : V × E ↦ φ (kernelDegree M wt τ p.1) * M p.1 p.2 * wt p.2) (μ.prod τ)) :
    Integrable (fun v ↦ kernelDegree M wt τ v * φ (kernelDegree M wt τ v)) μ := by
  refine hφMwt.integral_prod_left.congr (Eventually.of_forall fun v ↦ ?_)
  exact integral_mul_kernelDegree_eq M wt τ φ v

/-- Key product-integral reduction identity: the normalized integral of
`φ (kernelDegree M wt τ v) * M v e * wt e` over `(V × E, μ.prod τ)` equals the normalized
integral of `kernelDegree M wt τ v * φ (kernelDegree M wt τ v)` over `(V, μ)`. -/
theorem integral_prod_mul_kernelDegree {V E : Type*} [MeasurableSpace V] [MeasurableSpace E]
    {μ : Measure V} {τ : Measure E} [SFinite μ] [SFinite τ]
    {M : V → E → ℝ} {wt : E → ℝ} {φ : ℝ → ℝ}
    (hφMwt : Integrable
      (fun p : V × E ↦ φ (kernelDegree M wt τ p.1) * M p.1 p.2 * wt p.2) (μ.prod τ)) :
    (∫ e, wt e ∂τ)⁻¹ *
        ∫ p : V × E, φ (kernelDegree M wt τ p.1) * M p.1 p.2 * wt p.2 ∂(μ.prod τ) =
      (∫ e, wt e ∂τ)⁻¹ * ∫ v, kernelDegree M wt τ v * φ (kernelDegree M wt τ v) ∂μ := by
  congr 1
  rw [integral_prod _ hφMwt]
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  exact integral_mul_kernelDegree_eq M wt τ φ v

end FubiniIdentities

section ProductKernelJensen

private lemma productKernel_lhs_eq_scaled {V E : Type*} [MeasurableSpace V] [MeasurableSpace E]
    {μ : Measure V} {τ : Measure E} [SFinite τ]
    (M : V → E → ℝ) (wt : E → ℝ) (φ : ℝ → ℝ) (c : ℝ)
    (hμ_pos : 0 < μ Set.univ) (hμ_fin : μ Set.univ < ⊤)
    (hs : 0 < ∫ e, wt e ∂τ)
    (hMwt : Integrable (fun p : V × E ↦ M p.1 p.2 * wt p.2) (μ.prod τ))
    (hc : ∀ᵐ e ∂τ, ∫ v, M v e ∂μ = c) :
    c * φ (avgKernelDegree μ (kernelDegree M wt τ)) =
      (μ.real Set.univ / ∫ e, wt e ∂τ) *
        (avgKernelDegree μ (kernelDegree M wt τ) *
          φ (avgKernelDegree μ (kernelDegree M wt τ))) := by
  have hμ_real_ne : μ.real Set.univ ≠ 0 := by
    rw [measureReal_def]
    exact (ENNReal.toReal_pos hμ_pos.ne' hμ_fin.ne).ne'
  have havg := avgKernelDegree_eq hμ_pos hμ_fin hMwt hc
  calc
    c * φ (avgKernelDegree μ (kernelDegree M wt τ))
      = ((μ.real Set.univ / ∫ e, wt e ∂τ) * (c * (∫ e, wt e ∂τ) / μ.real Set.univ)) *
          φ (avgKernelDegree μ (kernelDegree M wt τ)) := by
            field_simp [hμ_real_ne, hs.ne']
    _ = (μ.real Set.univ / ∫ e, wt e ∂τ) *
          (avgKernelDegree μ (kernelDegree M wt τ) *
            φ (avgKernelDegree μ (kernelDegree M wt τ))) := by
            rw [← havg, mul_assoc]

private lemma productKernel_rhs_eq_scaled {V E : Type*} [MeasurableSpace V] [MeasurableSpace E]
    {μ : Measure V} {τ : Measure E} [SFinite τ]
    (M : V → E → ℝ) (wt : E → ℝ) (φ : ℝ → ℝ)
    (hμ_pos : 0 < μ Set.univ) (hμ_fin : μ Set.univ < ⊤)
    (hφMwt : Integrable
      (fun p : V × E ↦ φ (kernelDegree M wt τ p.1) * M p.1 p.2 * wt p.2) (μ.prod τ)) :
    (∫ e, wt e ∂τ)⁻¹ *
        ∫ p : V × E, φ (kernelDegree M wt τ p.1) * M p.1 p.2 * wt p.2 ∂(μ.prod τ) =
      (μ.real Set.univ / ∫ e, wt e ∂τ) *
        ⨍ v, kernelDegree M wt τ v * φ (kernelDegree M wt τ v) ∂μ := by
  have : IsFiniteMeasure μ := ⟨hμ_fin⟩
  have hμ_real_ne : μ.real Set.univ ≠ 0 := by
    rw [measureReal_def]
    exact (ENNReal.toReal_pos hμ_pos.ne' hμ_fin.ne).ne'
  rw [integral_prod_mul_kernelDegree hφMwt, average_eq, smul_eq_mul]
  field_simp [hμ_real_ne]

/-- **Product-measure kernel Jensen inequality**: for measure spaces `(V, μ)` (`0 < μ V < ∞`) and
`(E, τ)` (`SFinite τ`), a kernel `M` with `τ`-a.e. marginal integral `c`, weight `wt` with
`0 < ∫ wt ∂τ`, and `φ` such that `t ↦ t * φ t` is convex on an interval `I` containing
`kernelDegree M wt τ` `μ`-a.e., the normalized product integral of
`φ (kernelDegree M wt τ v) * M v e * wt e` is bounded below by
`c * φ (avgKernelDegree μ (kernelDegree M wt τ))`. -/
theorem productKernel_jensen_ineq {V E : Type*} [MeasurableSpace V] [MeasurableSpace E]
    {μ : Measure V} {τ : Measure E} [SFinite τ]
    (M : V → E → ℝ) (wt : E → ℝ) (I : Set ℝ) (φ : ℝ → ℝ) (c : ℝ)
    (hμ_pos : 0 < μ Set.univ) (hμ_fin : μ Set.univ < ⊤)
    (hs : 0 < ∫ e, wt e ∂τ)
    (hMwt : Integrable (fun p : V × E ↦ M p.1 p.2 * wt p.2) (μ.prod τ))
    (hc : ∀ᵐ e ∂τ, ∫ v, M v e ∂μ = c)
    (hδI : ∀ᵐ v ∂μ, kernelDegree M wt τ v ∈ I)
    (hφMwt : Integrable
      (fun p : V × E ↦ φ (kernelDegree M wt τ p.1) * M p.1 p.2 * wt p.2) (μ.prod τ))
    (hf : ConvexOn ℝ I (fun t ↦ t * φ t)) :
    c * φ (avgKernelDegree μ (kernelDegree M wt τ)) ≤
      (∫ e, wt e ∂τ)⁻¹ *
        ∫ p : V × E, φ (kernelDegree M wt τ p.1) * M p.1 p.2 * wt p.2 ∂(μ.prod τ) := by
  have : IsFiniteMeasure μ := ⟨hμ_fin⟩
  have : NeZero μ := ⟨fun h ↦ hμ_pos.ne' (by simp [h])⟩
  have hμ_real_pos : 0 < μ.real Set.univ := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos hμ_pos.ne' hμ_fin.ne
  have h_scale_nn : 0 ≤ μ.real Set.univ / ∫ e, wt e ∂τ := (div_pos hμ_real_pos hs).le
  have hjen := hf.map_average_le_real hδI (integrable_kernelDegree hMwt)
    (integrable_kernelDegree_mul_apply hφMwt)
  rw [← avgKernelDegree_eq_average] at hjen
  rw [productKernel_lhs_eq_scaled M wt φ c hμ_pos hμ_fin hs hMwt hc,
    productKernel_rhs_eq_scaled M wt φ hμ_pos hμ_fin hφMwt]
  exact mul_le_mul_of_nonneg_left hjen h_scale_nn

/-- **Equality characterization for the product-measure kernel Jensen inequality**: when
`t ↦ t * φ t` is strictly convex on `I`, equality holds if and only if `kernelDegree M wt τ` is
`μ`-a.e. constant equal to `avgKernelDegree μ (kernelDegree M wt τ)`. -/
theorem productKernel_jensen_eq_iff {V E : Type*} [MeasurableSpace V] [MeasurableSpace E]
    {μ : Measure V} {τ : Measure E} [SFinite τ]
    (M : V → E → ℝ) (wt : E → ℝ) (I : Set ℝ) (φ : ℝ → ℝ) (c : ℝ)
    (hμ_pos : 0 < μ Set.univ) (hμ_fin : μ Set.univ < ⊤)
    (hs : 0 < ∫ e, wt e ∂τ)
    (hMwt : Integrable (fun p : V × E ↦ M p.1 p.2 * wt p.2) (μ.prod τ))
    (hc : ∀ᵐ e ∂τ, ∫ v, M v e ∂μ = c)
    (hδI : ∀ᵐ v ∂μ, kernelDegree M wt τ v ∈ I)
    (hφMwt : Integrable
      (fun p : V × E ↦ φ (kernelDegree M wt τ p.1) * M p.1 p.2 * wt p.2) (μ.prod τ))
    (hf : StrictConvexOn ℝ I (fun t ↦ t * φ t)) :
    (∫ e, wt e ∂τ)⁻¹ *
        ∫ p : V × E, φ (kernelDegree M wt τ p.1) * M p.1 p.2 * wt p.2 ∂(μ.prod τ) =
      c * φ (avgKernelDegree μ (kernelDegree M wt τ)) ↔
      kernelDegree M wt τ =ᵐ[μ] Function.const V (avgKernelDegree μ (kernelDegree M wt τ)) := by
  have : IsFiniteMeasure μ := ⟨hμ_fin⟩
  have : NeZero μ := ⟨fun h ↦ hμ_pos.ne' (by simp [h])⟩
  have hμ_real_pos : 0 < μ.real Set.univ := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos hμ_pos.ne' hμ_fin.ne
  have h_scale_ne : μ.real Set.univ / ∫ e, wt e ∂τ ≠ 0 := (div_pos hμ_real_pos hs).ne'
  rw [productKernel_lhs_eq_scaled M wt φ c hμ_pos hμ_fin hs hMwt hc,
    productKernel_rhs_eq_scaled M wt φ hμ_pos hμ_fin hφMwt,
    mul_right_inj' h_scale_ne, avgKernelDegree_eq_average]
  simpa only [avgKernelDegree_eq_average] using
    hf.map_average_eq_iff_real hδI (integrable_kernelDegree hMwt)
      (integrable_kernelDegree_mul_apply hφMwt)

/-- Product integrability of `(v, e) ↦ φ (kernelDegree M wt τ v) * M v e * wt e` follows
automatically from product integrability of `(v, e) ↦ M v e * wt e`, product a.e. strong
measurability, `kernelDegree M wt τ v ∈ I` a.e., and boundedness of `φ` on `I`. -/
theorem productKernel_integrable_of_bounded {V E : Type*} [MeasurableSpace V] [MeasurableSpace E]
    {μ : Measure V} {τ : Measure E}
    (M : V → E → ℝ) (wt : E → ℝ) (I : Set ℝ) (φ : ℝ → ℝ)
    (hMwt : Integrable (fun p : V × E ↦ M p.1 p.2 * wt p.2) (μ.prod τ))
    (hm : AEStronglyMeasurable
      (fun p : V × E ↦ φ (kernelDegree M wt τ p.1) * M p.1 p.2 * wt p.2) (μ.prod τ))
    (hδI : ∀ᵐ v ∂μ, kernelDegree M wt τ v ∈ I)
    (hφBdd : ∃ B : ℝ, ∀ t ∈ I, |φ t| ≤ B) :
    Integrable (fun p : V × E ↦ φ (kernelDegree M wt τ p.1) * M p.1 p.2 * wt p.2) (μ.prod τ) := by
  rcases hφBdd with ⟨B, hB⟩
  refine (hMwt.norm.const_mul B).mono' hm ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hδI] with p hp
  rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, abs_mul]
  exact mul_le_mul_of_nonneg_right (hB _ hp) (abs_nonneg _)

end ProductKernelJensen

section NonvacuityWitness

/-- Joint intended-domain non-vacuity and strictness witness: on `V = ℝ` with
`μ = volume.restrict (Icc 0 1)` and `E = ℝ` with `τ = volume.restrict (Icc 0 2)`, the nonconstant
kernel `M v e = v + 1 / 2` and nonconstant weight `wt e = e + 1` satisfy every hypothesis of
`Papers.arxiv_2603_06241.productKernel_jensen_eq_iff` for `φ = Real.log` on `I = Ioi 0` with
`c = 1`, and yield strict inequality. -/
theorem productKernel_continuous_nonvacuity_witness :
    (1 : ℝ) * Real.log (avgKernelDegree (volume.restrict (Set.Icc (0 : ℝ) 1))
      (kernelDegree (fun v _ ↦ v + 1 / 2) (fun e ↦ e + 1)
        (volume.restrict (Set.Icc (0 : ℝ) 2)))) <
      (∫ e in Set.Icc (0 : ℝ) 2, (e + 1 : ℝ) ∂volume)⁻¹ *
        ∫ p : ℝ × ℝ,
          Real.log (kernelDegree (fun v _ ↦ v + 1 / 2) (fun e ↦ e + 1)
            (volume.restrict (Set.Icc (0 : ℝ) 2)) p.1) *
            (p.1 + 1 / 2) * (p.2 + 1)
          ∂((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
            (volume.restrict (Set.Icc (0 : ℝ) 2))) := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let τ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 2)
  let M : ℝ → ℝ → ℝ := fun v _ ↦ v + 1 / 2
  let wt : ℝ → ℝ := fun e ↦ e + 1
  have : IsFiniteMeasure τ := ⟨by simp [τ]⟩
  have hμ_pos : 0 < μ Set.univ := by simp [μ]
  have hμ_fin : μ Set.univ < ⊤ := by simp [μ]
  have hs_eq : ∫ e, wt e ∂τ = 4 := by
    rw [show ∫ e, wt e ∂τ = ∫ e in Set.Icc (0 : ℝ) 2, (e + 1) ∂volume by rfl]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
    have hderiv : ∀ e ∈ Set.uIcc (0 : ℝ) 2,
        HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2 + x) (e + 1) e := fun e _ ↦ by
      refine (((hasDerivAt_pow 2 e).div_const 2).add (hasDerivAt_id e)).congr_deriv ?_
      simp [mul_comm]
    have hint : IntervalIntegrable (fun e : ℝ ↦ e + 1) volume 0 2 :=
      (continuous_id.add continuous_const).intervalIntegrable 0 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    norm_num
  have hs : 0 < ∫ e, wt e ∂τ := by
    rw [hs_eq]
    norm_num
  have hM_col : ∫ v, (v + 1 / 2) ∂μ = 1 := by
    rw [show ∫ v, (v + 1 / 2) ∂μ = ∫ v in Set.Icc (0 : ℝ) 1, (v + 1 / 2) ∂volume by rfl]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2 + x / 2) (v + 1 / 2) v := fun v _ ↦ by
      refine (((hasDerivAt_pow 2 v).div_const 2).add
        ((hasDerivAt_id v).div_const 2)).congr_deriv ?_
      simp [mul_comm]
    have hint : IntervalIntegrable (fun v : ℝ ↦ v + 1 / 2) volume 0 1 :=
      (continuous_id.add continuous_const).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    norm_num
  have hc : ∀ᵐ e ∂τ, ∫ v, M v e ∂μ = 1 :=
    Eventually.of_forall fun _ ↦ hM_col
  have hM_int : Integrable (fun v : ℝ ↦ v + 1 / 2) μ :=
    (continuous_id.add continuous_const).continuousOn.integrableOn_Icc
  have hwt_int : Integrable wt τ :=
    (continuous_id.add continuous_const).continuousOn.integrableOn_Icc
  have hMwt : Integrable (fun p : ℝ × ℝ ↦ M p.1 p.2 * wt p.2) (μ.prod τ) :=
    hM_int.mul_prod hwt_int
  have hδ_eq : ∀ v : ℝ, kernelDegree M wt τ v = 4 * v + 2 := fun v ↦ by
    rw [kernelDegree_def]
    change ∫ e, (v + 1 / 2) * wt e ∂τ = 4 * v + 2
    rw [integral_const_mul, hs_eq]
    ring
  have hδI : ∀ᵐ v ∂μ, kernelDegree M wt τ v ∈ Set.Ioi (0 : ℝ) := by
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun v hv ↦ by
      simp only [Set.mem_Ioi, hδ_eq v]
      linarith [hv.1]
  have hφM_int : Integrable (fun v : ℝ ↦ Real.log (kernelDegree M wt τ v) * (v + 1 / 2)) μ := by
    refine ContinuousOn.integrableOn_Icc ?_
    simp_rw [hδ_eq]
    refine (Real.continuousOn_log.comp (by fun_prop) fun v hv ↦ ?_).mul (by fun_prop)
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    linarith [hv.1]
  have hφMwt : Integrable
      (fun p : ℝ × ℝ ↦ Real.log (kernelDegree M wt τ p.1) * M p.1 p.2 * wt p.2) (μ.prod τ) := by
    simpa [M, mul_assoc] using hφM_int.mul_prod hwt_int
  have hf : StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t ↦ t * Real.log t) :=
    Real.strictConvexOn_mul_log.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi 0)
  have hle := productKernel_jensen_ineq M wt (Set.Ioi 0) Real.log 1
    hμ_pos hμ_fin hs hMwt hc hδI hφMwt hf.convexOn
  have heq_iff := productKernel_jensen_eq_iff M wt (Set.Ioi 0) Real.log 1
    hμ_pos hμ_fin hs hMwt hc hδI hφMwt hf
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hconst : kernelDegree M wt τ =ᵐ[μ]
      Function.const ℝ (avgKernelDegree μ (kernelDegree M wt τ)) :=
    heq_iff.mp heq.symm
  set avg := avgKernelDegree μ (kernelDegree M wt τ)
  have hconst' : ∀ᵐ v ∂μ, 4 * v + 2 = avg := by
    filter_upwards [hconst] with v hv
    simpa [hδ_eq v] using hv
  rw [ae_restrict_iff' measurableSet_Icc] at hconst'
  have h_meas : volume {v : ℝ | (0 ≤ v ∧ v ≤ 1) ∧ 4 * v + 2 ≠ avg} = 0 := by
    simpa only [ae_iff, not_imp, Set.mem_Icc] using hconst'
  have h_compl : volume (Set.Icc (0 : ℝ) 1 \ {(avg - 2) / 4}) ≤ 0 := by
    refine (measure_mono fun v hv ↦ ?_).trans h_meas.le
    refine ⟨hv.1, fun heq_v ↦ hv.2 ?_⟩
    simp only [Set.mem_singleton_iff]
    linarith
  have h_pos : (0 : ENNReal) < volume (Set.Icc (0 : ℝ) 1 \ {(avg - 2) / 4}) := by
    rw [measure_sdiff_null (measure_singleton _)]
    simp
  exact absurd (le_antisymm h_compl bot_le) h_pos.ne'

end NonvacuityWitness

end Papers.arxiv_2603_06241
