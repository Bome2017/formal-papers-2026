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

public import Papers.arxiv_2603_06241.ProductMeasureInequality

import PaperLib.Analysis.Convex.IntervalJensen.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Power-Mean, Entropy, and Restricted Erasure Kernel Inequalities

This module formalizes Section 4 of `arXiv:2603.06241` (*Inequalities for Pairs of Measure Spaces
and Applications* by P. D. Johnson, R. N. Mohapatra, and Shankhadeep Mondal): the degree-weighted
probability measure `Papers.arxiv_2603_06241.degreeProbMeasure`, normalized power-mean
monotonicity and equality characterizations for `Papers.arxiv_2603_06241.kernelDegree`,
nonpositivity and equality characterizations for kernel entropy and relative entropy, and
erasure-robustness inequalities on restricted product domains `Set.univ ×ˢ E₀`.

## Main declarations

* `Papers.arxiv_2603_06241.degreeProbMeasure`,
  `Papers.arxiv_2603_06241.degreeProbMeasure_def`,
  `Papers.arxiv_2603_06241.isProbabilityMeasure_degreeProbMeasure`,
  `Papers.arxiv_2603_06241.integrable_degreeProbMeasure_iff`,
  `Papers.arxiv_2603_06241.integral_degreeProbMeasure`,
  `Papers.arxiv_2603_06241.ae_degreeProbMeasure_iff`: degree-weighted measure
  `μ.withDensity (fun v ↦ ENNReal.ofReal (δ v / (c * s)))` and its probability, integrability,
  Bochner integration, and a.e.-equivalence APIs.
* `Papers.arxiv_2603_06241.productKernel_powerMean_ratio_ineq`,
  `Papers.arxiv_2603_06241.productKernel_powerMean_ratio_eq_iff`,
  `Papers.arxiv_2603_06241.productKernel_powerMean_ratio_lt`: normalized `(c * s)⁻¹`
  product-kernel power-mean monotonicity for `0 < q ≤ p`, exact `degreeProbMeasure`-a.e.
  constancy characterization for `q < p`, and strict inequality under `0 <ᵐ[μ] δ` and `μ`-a.e.
  nonconstancy.
* `Papers.arxiv_2603_06241.sub_one_le_sq_mul_log`,
  `Papers.arxiv_2603_06241.sq_mul_log_eq_sub_one_iff`: scalar inequality
  `x - 1 ≤ x ^ 2 * Real.log x` on `(0, ∞)` and its equality characterization `x = 1`.
* `Papers.arxiv_2603_06241.kernelEntropy`, `Papers.arxiv_2603_06241.kernelEntropy_def`,
  `Papers.arxiv_2603_06241.kernelEntropy_nonpos`,
  `Papers.arxiv_2603_06241.kernelEntropy_eq_zero_iff`: product-kernel entropy functional,
  nonpositivity, and `μ`-a.e. constancy characterization.
* `Papers.arxiv_2603_06241.kernelRelativeEntropy`,
  `Papers.arxiv_2603_06241.kernelRelativeEntropy_def`,
  `Papers.arxiv_2603_06241.kernelRelativeEntropy_nonpos`,
  `Papers.arxiv_2603_06241.kernelRelativeEntropy_eq_zero_iff`: normalized log-degree functional
  via Jensen's inequality on `Papers.arxiv_2603_06241.degreeProbMeasure`, nonpositivity, and
  `μ`-a.e. constancy characterization.
* `Papers.arxiv_2603_06241.productKernel_restricted_erasure_ineq`,
  `Papers.arxiv_2603_06241.productKernel_restricted_erasure_eq_iff`: erasure-robustness Jensen
  bound and strict-convexity equality characterization on `Set.univ ×ˢ E₀` with respect to the
  restricted kernel degree `kernelDegree M wt (τ.restrict E₀)`.
* `Papers.arxiv_2603_06241.powerEntropyErasure_continuous_witness`: joint intended-domain
  non-vacuity and strictness witness on `([0, 1], volume)` and `([0, 2], volume)` for the
  power-mean, entropy, relative-entropy, and restricted-erasure inequalities.

## Source correspondence

* `new_main.tex` (`arXiv:2603.06241`, Section 4):
  - Induced probability measure (L351–357): `Papers.arxiv_2603_06241.degreeProbMeasure`,
    `Papers.arxiv_2603_06241.isProbabilityMeasure_degreeProbMeasure`,
    `Papers.arxiv_2603_06241.integrable_degreeProbMeasure_iff`,
    `Papers.arxiv_2603_06241.integral_degreeProbMeasure`.
  - `\label{cor:powermean-proof}` (L364–377):
    `Papers.arxiv_2603_06241.productKernel_powerMean_ratio_ineq`,
    `Papers.arxiv_2603_06241.productKernel_powerMean_ratio_eq_iff`,
    `Papers.arxiv_2603_06241.productKernel_powerMean_ratio_lt`.
  - `\label{cor:entropy-proof}` (L403–485):
    `Papers.arxiv_2603_06241.sub_one_le_sq_mul_log`,
    `Papers.arxiv_2603_06241.sq_mul_log_eq_sub_one_iff`,
    `Papers.arxiv_2603_06241.kernelEntropy`, `Papers.arxiv_2603_06241.kernelEntropy_nonpos`,
    `Papers.arxiv_2603_06241.kernelEntropy_eq_zero_iff`,
    `Papers.arxiv_2603_06241.kernelRelativeEntropy`,
    `Papers.arxiv_2603_06241.kernelRelativeEntropy_nonpos`,
    `Papers.arxiv_2603_06241.kernelRelativeEntropy_eq_zero_iff`.
  - `\label{prop:erasure-proof}` (L493–515):
    `Papers.arxiv_2603_06241.productKernel_restricted_erasure_ineq`,
    `Papers.arxiv_2603_06241.productKernel_restricted_erasure_eq_iff`.

## Formalization notes

1. In `\label{cor:powermean-proof}` (L364–377), the formalized power-mean inequality includes the
   `(c * s)⁻¹` normalization factor when `c * s ≠ 1`, together with `0 < c`, `0 ≤ᵐ[μ] δ`, and
   `L¹(μ × τ)` integrability of the `q` and `p` moments; for strict inequality under `μ`-a.e.
   nonconstancy, the statement assumes `0 <ᵐ[μ] δ`, as `degreeProbMeasure`-a.e. constancy is
   weaker than `μ`-a.e. constancy when `δ` vanishes on a set of positive `μ`-measure.
2. In `\label{cor:entropy-proof}` (L403–485), integrating
   `δ(v) * log (δ(v) / δbar) * M(v, e) * wt(e)` over `V × E` yields
   `∫ δ(v) ^ 2 * log (δ(v) / δbar) dμ` rather than `∫ δ(v) * log (δ(v) / δbar) dμ`.
   Nonpositivity and the equality characterization for `Papers.arxiv_2603_06241.kernelEntropy`
   are proved via `Papers.arxiv_2603_06241.sub_one_le_sq_mul_log`, while the Jensen argument on
   `Papers.arxiv_2603_06241.degreeProbMeasure` with `X = δbar / δ` establishes
   `Papers.arxiv_2603_06241.kernelRelativeEntropy_nonpos` and
   `Papers.arxiv_2603_06241.kernelRelativeEntropy_eq_zero_iff`.
3. In `\label{prop:erasure-proof}` (L493–515), the restricted lower bound is formalized with the
   restricted kernel degree `δ₀ = kernelDegree M wt (τ.restrict E₀)` and restricted marginal
   integral `c`, rather than the un-erased `δ` with `c_{E₀} = τ(E₀)`.
-/

@[expose] public section

namespace Papers.arxiv_2603_06241

open Filter MeasureTheory PaperLib PaperLib.MeasureTheory

private lemma sub_one_add_sq_le_sq_mul_log {x : ℝ} (hx : 0 < x) :
    (x - 1) + (x - 1) ^ 2 ≤ x ^ 2 * Real.log x := by
  have hlog : 1 - x⁻¹ ≤ Real.log x := Real.one_sub_inv_le_log_of_pos hx
  have hmul : x ^ 2 * (1 - x⁻¹) ≤ x ^ 2 * Real.log x :=
    mul_le_mul_of_nonneg_left hlog (sq_nonneg x)
  have halg : x ^ 2 * (1 - x⁻¹) = (x - 1) + (x - 1) ^ 2 := by
    field_simp [hx.ne']
    ring
  linarith

/-- For every `0 < x`, `x - 1 ≤ x ^ 2 * Real.log x`. -/
theorem sub_one_le_sq_mul_log {x : ℝ} (hx : 0 < x) :
    x - 1 ≤ x ^ 2 * Real.log x := by
  have h := sub_one_add_sq_le_sq_mul_log hx
  linarith [sq_nonneg (x - 1)]

/-- For `0 < x`, `x ^ 2 * Real.log x = x - 1` if and only if `x = 1`. -/
theorem sq_mul_log_eq_sub_one_iff {x : ℝ} (hx : 0 < x) :
    x ^ 2 * Real.log x = x - 1 ↔ x = 1 := by
  constructor
  · intro heq
    have hle : (x - 1) + (x - 1) ^ 2 ≤ x ^ 2 * Real.log x := sub_one_add_sq_le_sq_mul_log hx
    have hsq : (x - 1) ^ 2 ≤ 0 := by linarith
    have hzero : x - 1 = 0 := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg (x - 1)))
    linarith
  · rintro rfl
    simp

section DegreeProbMeasure

/-- The measure on `V` induced by a kernel degree density `δ : V → ℝ` with total-mass
normalization `c * s`, defined as `μ.withDensity (fun v ↦ ENNReal.ofReal (δ v / (c * s)))`. -/
noncomputable def degreeProbMeasure {V : Type*} [MeasurableSpace V]
    (μ : Measure V) (δ : V → ℝ) (c s : ℝ) : Measure V :=
  μ.withDensity (fun v ↦ ENNReal.ofReal (δ v / (c * s)))

/-- Definitional unfolding of `Papers.arxiv_2603_06241.degreeProbMeasure`. -/
theorem degreeProbMeasure_def {V : Type*} [MeasurableSpace V]
    (μ : Measure V) (δ : V → ℝ) (c s : ℝ) :
    degreeProbMeasure μ δ c s = μ.withDensity (fun v ↦ ENNReal.ofReal (δ v / (c * s))) := rfl

@[simp]
theorem degreeProbMeasure_zero_measure {V : Type*} [MeasurableSpace V]
    (δ : V → ℝ) (c s : ℝ) :
    degreeProbMeasure (0 : Measure V) δ c s = 0 := by
  rw [degreeProbMeasure_def, withDensity_zero_left]

@[simp]
theorem degreeProbMeasure_zero_density {V : Type*} [MeasurableSpace V]
    (μ : Measure V) (c s : ℝ) :
    degreeProbMeasure μ (0 : V → ℝ) c s = 0 := by
  simp [degreeProbMeasure_def]

/-- `Papers.arxiv_2603_06241.degreeProbMeasure μ δ c s` is absolutely continuous with respect to
`μ`. -/
theorem degreeProbMeasure_absolutelyContinuous {V : Type*} [MeasurableSpace V]
    (μ : Measure V) (δ : V → ℝ) (c s : ℝ) :
    degreeProbMeasure μ δ c s ≪ μ := by
  rw [degreeProbMeasure_def]
  exact withDensity_absolutelyContinuous μ _

theorem degreeProbMeasure_congr_ae {V : Type*} [MeasurableSpace V]
    {μ : Measure V} {δ₁ δ₂ : V → ℝ} {c s : ℝ} (h : δ₁ =ᵐ[μ] δ₂) :
    degreeProbMeasure μ δ₁ c s = degreeProbMeasure μ δ₂ c s := by
  rw [degreeProbMeasure_def, degreeProbMeasure_def]
  refine withDensity_congr_ae ?_
  filter_upwards [h] with v hv
  rw [hv]

/-- Under `0 < c`, `0 < s`, `0 ≤ᵐ[μ] δ`, `Integrable δ μ`, and `∫ v, δ v ∂μ = c * s`,
`Papers.arxiv_2603_06241.degreeProbMeasure μ δ c s` is a probability measure. -/
theorem isProbabilityMeasure_degreeProbMeasure {V : Type*} [MeasurableSpace V]
    {μ : Measure V} {δ : V → ℝ} {c s : ℝ}
    (hc : 0 < c) (hs : 0 < s) (hδ_nn : 0 ≤ᵐ[μ] δ) (hδ_int : Integrable δ μ)
    (hδ_sum : ∫ v, δ v ∂μ = c * s) :
    IsProbabilityMeasure (degreeProbMeasure μ δ c s) := by
  refine ⟨?_⟩
  rw [degreeProbMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hcs : 0 < c * s := mul_pos hc hs
  have hdiv_int : Integrable (fun v ↦ δ v / (c * s)) μ := hδ_int.div_const (c * s)
  have hdiv_nn : 0 ≤ᵐ[μ] fun v ↦ δ v / (c * s) :=
    hδ_nn.mono fun _ hv ↦ div_nonneg hv hcs.le
  rw [← ofReal_integral_eq_lintegral_ofReal hdiv_int hdiv_nn, integral_div, hδ_sum,
    div_self hcs.ne', ENNReal.ofReal_one]

/-- When `0 < c`, `0 < s`, `0 <ᵐ[μ] δ`, and `AEMeasurable δ μ`, a.e. validity with respect to
`Papers.arxiv_2603_06241.degreeProbMeasure μ δ c s` coincides with `μ`-a.e. validity. -/
theorem ae_degreeProbMeasure_iff {V : Type*} [MeasurableSpace V]
    {μ : Measure V} {δ : V → ℝ} {c s : ℝ}
    (hc : 0 < c) (hs : 0 < s) (hδ_pos : ∀ᵐ v ∂μ, 0 < δ v) (hδ_meas : AEMeasurable δ μ)
    {P : V → Prop} :
    (∀ᵐ v ∂degreeProbMeasure μ δ c s, P v) ↔ ∀ᵐ v ∂μ, P v := by
  have hcs : 0 < c * s := mul_pos hc hs
  have hf_meas : AEMeasurable (fun v ↦ ENNReal.ofReal (δ v / (c * s))) μ :=
    (hδ_meas.div_const (c * s)).ennreal_ofReal
  rw [degreeProbMeasure_def, ae_withDensity_iff' hf_meas]
  constructor
  · intro h
    filter_upwards [h, hδ_pos] with v hv hv_pos
    refine hv ?_
    exact (ENNReal.ofReal_pos.mpr (div_pos hv_pos hcs)).ne'
  · intro h
    filter_upwards [h] with v hv _
    exact hv

private lemma degreeProbMeasure_toReal_mul_ae {V : Type*} [MeasurableSpace V]
    {μ : Measure V} {δ : V → ℝ} {c s : ℝ}
    (hc : 0 < c) (hs : 0 < s) (hδ_nn : 0 ≤ᵐ[μ] δ) (g : V → ℝ) :
    (fun v ↦ (ENNReal.ofReal (δ v / (c * s))).toReal * g v) =ᵐ[μ]
      fun v ↦ (c * s)⁻¹ * (g v * δ v) := by
  have hcs : 0 < c * s := mul_pos hc hs
  filter_upwards [hδ_nn] with v hv
  rw [ENNReal.toReal_ofReal (div_nonneg hv hcs.le)]
  ring

/-- A function `g : V → ℝ` is integrable with respect to
`Papers.arxiv_2603_06241.degreeProbMeasure μ δ c s` if and only if `v ↦ g v * δ v` is
integrable with respect to `μ`. -/
theorem integrable_degreeProbMeasure_iff {V : Type*} [MeasurableSpace V]
    {μ : Measure V} {δ : V → ℝ} {c s : ℝ}
    (hc : 0 < c) (hs : 0 < s) (hδ_nn : 0 ≤ᵐ[μ] δ) (hδ_meas : AEMeasurable δ μ) (g : V → ℝ) :
    Integrable g (degreeProbMeasure μ δ c s) ↔ Integrable (fun v ↦ g v * δ v) μ := by
  have hf_meas : AEMeasurable (fun v ↦ ENNReal.ofReal (δ v / (c * s))) μ :=
    (hδ_meas.div_const (c * s)).ennreal_ofReal
  have hf_lt : ∀ᵐ v ∂μ, ENNReal.ofReal (δ v / (c * s)) < ⊤ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [degreeProbMeasure_def, integrable_withDensity_iff_integrable_smul₀' hf_meas hf_lt]
  simp_rw [smul_eq_mul]
  rw [integrable_congr (degreeProbMeasure_toReal_mul_ae hc hs hδ_nn g)]
  have hcs_ne : (c * s)⁻¹ ≠ 0 := inv_ne_zero (mul_pos hc hs).ne'
  exact integrable_const_mul_iff hcs_ne.isUnit _

/-- The Bochner integral of `g : V → ℝ` against
`Papers.arxiv_2603_06241.degreeProbMeasure μ δ c s` equals `(c * s)⁻¹ * ∫ v, g v * δ v ∂μ`. -/
theorem integral_degreeProbMeasure {V : Type*} [MeasurableSpace V]
    {μ : Measure V} {δ : V → ℝ} {c s : ℝ}
    (hc : 0 < c) (hs : 0 < s) (hδ_nn : 0 ≤ᵐ[μ] δ) (hδ_meas : AEMeasurable δ μ) (g : V → ℝ) :
    ∫ v, g v ∂degreeProbMeasure μ δ c s = (c * s)⁻¹ * ∫ v, g v * δ v ∂μ := by
  have hf_meas : AEMeasurable (fun v ↦ ENNReal.ofReal (δ v / (c * s))) μ :=
    (hδ_meas.div_const (c * s)).ennreal_ofReal
  have hf_lt : ∀ᵐ v ∂μ, ENNReal.ofReal (δ v / (c * s)) < ⊤ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [degreeProbMeasure_def, integral_withDensity_eq_integral_toReal_smul₀ hf_meas hf_lt]
  simp_rw [smul_eq_mul]
  rw [integral_congr_ae (degreeProbMeasure_toReal_mul_ae hc hs hδ_nn g), integral_const_mul]

end DegreeProbMeasure

section Helpers

private lemma integral_kernelDegree_eq_of_pos {V E : Type*}
    [MeasurableSpace V] [MeasurableSpace E]
    {μ : Measure V} {τ : Measure E} [SFinite τ]
    {M : V → E → ℝ} {wt : E → ℝ} {c : ℝ}
    (hμ_pos : 0 < μ Set.univ) (hμ_fin : μ Set.univ < ⊤)
    (hMwt : Integrable (fun p : V × E ↦ M p.1 p.2 * wt p.2) (μ.prod τ))
    (hc : ∀ᵐ e ∂τ, ∫ v, M v e ∂μ = c) :
    ∫ v, kernelDegree M wt τ v ∂μ = c * ∫ e, wt e ∂τ := by
  have hμ_real_ne : μ.real Set.univ ≠ 0 := by
    rw [measureReal_def]
    exact (ENNReal.toReal_pos hμ_pos.ne' hμ_fin.ne).ne'
  have havg := avgKernelDegree_eq hμ_pos hμ_fin hMwt hc
  rw [avgKernelDegree_def] at havg
  calc
    ∫ v, kernelDegree M wt τ v ∂μ
      = μ.real Set.univ * ((μ.real Set.univ)⁻¹ * ∫ v, kernelDegree M wt τ v ∂μ) := by
          rw [← mul_assoc, mul_inv_cancel₀ hμ_real_ne, one_mul]
    _ = μ.real Set.univ * (c * (∫ e, wt e ∂τ) / μ.real Set.univ) := by rw [havg]
    _ = c * ∫ e, wt e ∂τ := by field_simp [hμ_real_ne]

private lemma integral_prod_apply_mul_kernelDegree {V E : Type*}
    [MeasurableSpace V] [MeasurableSpace E]
    {μ : Measure V} {τ : Measure E} [SFinite μ] [SFinite τ]
    {M : V → E → ℝ} {wt : E → ℝ} {φ : ℝ → ℝ}
    (hφMwt : Integrable
      (fun p : V × E ↦ φ (kernelDegree M wt τ p.1) * M p.1 p.2 * wt p.2) (μ.prod τ)) :
    ∫ p : V × E, φ (kernelDegree M wt τ p.1) * M p.1 p.2 * wt p.2 ∂(μ.prod τ) =
      ∫ v, φ (kernelDegree M wt τ v) * kernelDegree M wt τ v ∂μ := by
  rw [integral_prod _ hφMwt]
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  simp_rw [mul_assoc, integral_const_mul, ← kernelDegree_def]

private lemma integrable_apply_mul_kernelDegree {V E : Type*}
    [MeasurableSpace V] [MeasurableSpace E]
    {μ : Measure V} {τ : Measure E} [SFinite τ]
    {M : V → E → ℝ} {wt : E → ℝ} {φ : ℝ → ℝ}
    (hφMwt : Integrable
      (fun p : V × E ↦ φ (kernelDegree M wt τ p.1) * M p.1 p.2 * wt p.2) (μ.prod τ)) :
    Integrable (fun v ↦ φ (kernelDegree M wt τ v) * kernelDegree M wt τ v) μ := by
  simpa only [mul_comm] using integrable_kernelDegree_mul_apply hφMwt

private lemma avgKernelDegree_pos_and_c_pos {V E : Type*}
    [MeasurableSpace V] [MeasurableSpace E]
    {μ : Measure V} {τ : Measure E} [SFinite τ]
    {M : V → E → ℝ} {wt : E → ℝ} {c : ℝ}
    (hμ_pos : 0 < μ Set.univ) (hμ_fin : μ Set.univ < ⊤)
    (hs : 0 < ∫ e, wt e ∂τ)
    (hMwt : Integrable (fun p : V × E ↦ M p.1 p.2 * wt p.2) (μ.prod τ))
    (hc : ∀ᵐ e ∂τ, ∫ v, M v e ∂μ = c)
    (hδ_pos : ∀ᵐ v ∂μ, 0 < kernelDegree M wt τ v) :
    0 < avgKernelDegree μ (kernelDegree M wt τ) ∧ 0 < c ∧
      ∫ v, kernelDegree M wt τ v ∂μ = c * ∫ e, wt e ∂τ := by
  have : IsFiniteMeasure μ := ⟨hμ_fin⟩
  have : NeZero μ := ⟨fun h ↦ hμ_pos.ne' (by simp [h])⟩
  have hδ_int : Integrable (kernelDegree M wt τ) μ := integrable_kernelDegree hMwt
  have hδ_nn : 0 ≤ᵐ[μ] kernelDegree M wt τ := hδ_pos.mono fun _ h ↦ h.le
  have hint_pos : 0 < ∫ v, kernelDegree M wt τ v ∂μ := by
    by_contra hle
    push Not at hle
    have hzero : ∫ v, kernelDegree M wt τ v ∂μ = 0 :=
      le_antisymm hle (integral_nonneg_of_ae hδ_nn)
    have hae : kernelDegree M wt τ =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hδ_nn hδ_int).mp hzero
    obtain ⟨v, hv_pos, hv_zero⟩ := (hδ_pos.and hae).exists
    exact hv_pos.ne' hv_zero
  have hμ_real_pos : 0 < μ.real Set.univ := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos hμ_pos.ne' hμ_fin.ne
  have havg_pos : 0 < avgKernelDegree μ (kernelDegree M wt τ) := by
    rw [avgKernelDegree_def]
    exact mul_pos (inv_pos.mpr hμ_real_pos) hint_pos
  have hint_eq := integral_kernelDegree_eq_of_pos hμ_pos hμ_fin hMwt hc
  have hcs_pos : 0 < c * ∫ e, wt e ∂τ := hint_eq ▸ hint_pos
  have hc_pos : 0 < c := (mul_pos_iff_of_pos_right hs).mp hcs_pos
  exact ⟨havg_pos, hc_pos, hint_eq⟩

end Helpers

section PowerMean

private lemma degreeProbMeasure_rpow_reduction {V E : Type*}
    [MeasurableSpace V] [MeasurableSpace E]
    {μ : Measure V} {τ : Measure E} [SFinite μ] [SFinite τ]
    {M : V → E → ℝ} {wt : E → ℝ} {c r : ℝ}
    (hs : 0 < ∫ e, wt e ∂τ)
    (hMwt : Integrable (fun p : V × E ↦ M p.1 p.2 * wt p.2) (μ.prod τ))
    (hc_pos : 0 < c)
    (hδ_nn : ∀ᵐ v ∂μ, 0 ≤ kernelDegree M wt τ v)
    (hr_int : Integrable
      (fun p₀ : V × E ↦ kernelDegree M wt τ p₀.1 ^ r * M p₀.1 p₀.2 * wt p₀.2) (μ.prod τ)) :
    Integrable (fun v ↦ kernelDegree M wt τ v ^ r)
        (degreeProbMeasure μ (kernelDegree M wt τ) c (∫ e, wt e ∂τ)) ∧
      (c * ∫ e, wt e ∂τ)⁻¹ *
          ∫ p₀ : V × E, kernelDegree M wt τ p₀.1 ^ r * M p₀.1 p₀.2 * wt p₀.2 ∂(μ.prod τ) =
        ∫ v, kernelDegree M wt τ v ^ r
          ∂degreeProbMeasure μ (kernelDegree M wt τ) c (∫ e, wt e ∂τ) := by
  have hδ_meas : AEMeasurable (kernelDegree M wt τ) μ := (integrable_kernelDegree hMwt).aemeasurable
  have hr_mul_int : Integrable (fun v ↦ kernelDegree M wt τ v ^ r * kernelDegree M wt τ v) μ :=
    integrable_apply_mul_kernelDegree (φ := fun t ↦ t ^ r) hr_int
  refine ⟨(integrable_degreeProbMeasure_iff hc_pos hs hδ_nn hδ_meas _).mpr hr_mul_int, ?_⟩
  rw [integral_prod_apply_mul_kernelDegree (φ := fun t ↦ t ^ r) hr_int,
    integral_degreeProbMeasure hc_pos hs hδ_nn hδ_meas]

/-- **Normalized product-kernel power-mean inequality**: for `0 < q ≤ p`, nonnegative `μ`-a.e.
kernel degree `δ = kernelDegree M wt τ`, and positive marginal integral `0 < c`, the `(c * s)⁻¹`-
normalized `q`-moment is at most the `(c * s)⁻¹`-normalized `p`-moment. -/
theorem productKernel_powerMean_ratio_ineq {V E : Type*} [MeasurableSpace V] [MeasurableSpace E]
    {μ : Measure V} {τ : Measure E} [SFinite τ]
    (M : V → E → ℝ) (wt : E → ℝ) (c p q : ℝ)
    (hμ_pos : 0 < μ Set.univ) (hμ_fin : μ Set.univ < ⊤)
    (hs : 0 < ∫ e, wt e ∂τ)
    (hMwt : Integrable (fun p₀ : V × E ↦ M p₀.1 p₀.2 * wt p₀.2) (μ.prod τ))
    (hc : ∀ᵐ e ∂τ, ∫ v, M v e ∂μ = c)
    (hc_pos : 0 < c)
    (hδ_nn : ∀ᵐ v ∂μ, 0 ≤ kernelDegree M wt τ v)
    (hq_pos : 0 < q) (hqp : q ≤ p)
    (hq_int : Integrable
      (fun p₀ : V × E ↦ kernelDegree M wt τ p₀.1 ^ q * M p₀.1 p₀.2 * wt p₀.2) (μ.prod τ))
    (hp_int : Integrable
      (fun p₀ : V × E ↦ kernelDegree M wt τ p₀.1 ^ p * M p₀.1 p₀.2 * wt p₀.2) (μ.prod τ)) :
    ((c * ∫ e, wt e ∂τ)⁻¹ *
        ∫ p₀ : V × E, kernelDegree M wt τ p₀.1 ^ q * M p₀.1 p₀.2 * wt p₀.2 ∂(μ.prod τ)) ^
        (1 / q) ≤
      ((c * ∫ e, wt e ∂τ)⁻¹ *
        ∫ p₀ : V × E, kernelDegree M wt τ p₀.1 ^ p * M p₀.1 p₀.2 * wt p₀.2 ∂(μ.prod τ)) ^
        (1 / p) := by
  have : IsFiniteMeasure μ := ⟨hμ_fin⟩
  have hδ_sum : ∫ v, kernelDegree M wt τ v ∂μ = c * ∫ e, wt e ∂τ :=
    integral_kernelDegree_eq_of_pos hμ_pos hμ_fin hMwt hc
  have hprob : IsProbabilityMeasure
      (degreeProbMeasure μ (kernelDegree M wt τ) c (∫ e, wt e ∂τ)) :=
    isProbabilityMeasure_degreeProbMeasure hc_pos hs hδ_nn (integrable_kernelDegree hMwt) hδ_sum
  have hδ_nn_ρ : ∀ᵐ v ∂degreeProbMeasure μ (kernelDegree M wt τ) c (∫ e, wt e ∂τ),
      0 ≤ kernelDegree M wt τ v :=
    (degreeProbMeasure_absolutelyContinuous μ _ _ _).ae_le hδ_nn
  obtain ⟨hq_ρ_int, hq_eq⟩ := degreeProbMeasure_rpow_reduction hs hMwt hc_pos hδ_nn hq_int
  obtain ⟨hp_ρ_int, hp_eq⟩ := degreeProbMeasure_rpow_reduction hs hMwt hc_pos hδ_nn hp_int
  rw [hq_eq, hp_eq]
  exact integral_rpow_le_rpow_of_le hq_pos hqp hδ_nn_ρ hq_ρ_int hp_ρ_int

/-- **Equality characterization for the normalized product-kernel power-mean inequality**: for
`0 < q < p`, equality holds if and only if `kernelDegree M wt τ` is a.e. constant with respect to
`Papers.arxiv_2603_06241.degreeProbMeasure μ (kernelDegree M wt τ) c (∫ e, wt e ∂τ)`. -/
theorem productKernel_powerMean_ratio_eq_iff {V E : Type*} [MeasurableSpace V] [MeasurableSpace E]
    {μ : Measure V} {τ : Measure E} [SFinite τ]
    (M : V → E → ℝ) (wt : E → ℝ) (c p q : ℝ)
    (hμ_pos : 0 < μ Set.univ) (hμ_fin : μ Set.univ < ⊤)
    (hs : 0 < ∫ e, wt e ∂τ)
    (hMwt : Integrable (fun p₀ : V × E ↦ M p₀.1 p₀.2 * wt p₀.2) (μ.prod τ))
    (hc : ∀ᵐ e ∂τ, ∫ v, M v e ∂μ = c)
    (hc_pos : 0 < c)
    (hδ_nn : ∀ᵐ v ∂μ, 0 ≤ kernelDegree M wt τ v)
    (hq_pos : 0 < q) (hqp : q < p)
    (hq_int : Integrable
      (fun p₀ : V × E ↦ kernelDegree M wt τ p₀.1 ^ q * M p₀.1 p₀.2 * wt p₀.2) (μ.prod τ))
    (hp_int : Integrable
      (fun p₀ : V × E ↦ kernelDegree M wt τ p₀.1 ^ p * M p₀.1 p₀.2 * wt p₀.2) (μ.prod τ)) :
    ((c * ∫ e, wt e ∂τ)⁻¹ *
        ∫ p₀ : V × E, kernelDegree M wt τ p₀.1 ^ q * M p₀.1 p₀.2 * wt p₀.2 ∂(μ.prod τ)) ^
        (1 / q) =
      ((c * ∫ e, wt e ∂τ)⁻¹ *
        ∫ p₀ : V × E, kernelDegree M wt τ p₀.1 ^ p * M p₀.1 p₀.2 * wt p₀.2 ∂(μ.prod τ)) ^
        (1 / p) ↔
      ∃ a : ℝ,
        kernelDegree M wt τ =ᵐ[degreeProbMeasure μ (kernelDegree M wt τ) c (∫ e, wt e ∂τ)]
          Function.const V a := by
  have : IsFiniteMeasure μ := ⟨hμ_fin⟩
  have hδ_sum : ∫ v, kernelDegree M wt τ v ∂μ = c * ∫ e, wt e ∂τ :=
    integral_kernelDegree_eq_of_pos hμ_pos hμ_fin hMwt hc
  have hprob : IsProbabilityMeasure
      (degreeProbMeasure μ (kernelDegree M wt τ) c (∫ e, wt e ∂τ)) :=
    isProbabilityMeasure_degreeProbMeasure hc_pos hs hδ_nn (integrable_kernelDegree hMwt) hδ_sum
  have hδ_nn_ρ : ∀ᵐ v ∂degreeProbMeasure μ (kernelDegree M wt τ) c (∫ e, wt e ∂τ),
      0 ≤ kernelDegree M wt τ v :=
    (degreeProbMeasure_absolutelyContinuous μ _ _ _).ae_le hδ_nn
  obtain ⟨hq_ρ_int, hq_eq⟩ := degreeProbMeasure_rpow_reduction hs hMwt hc_pos hδ_nn hq_int
  obtain ⟨hp_ρ_int, hp_eq⟩ := degreeProbMeasure_rpow_reduction hs hMwt hc_pos hδ_nn hp_int
  rw [hq_eq, hp_eq]
  exact integral_rpow_eq_rpow_iff hq_pos hqp hδ_nn_ρ hq_ρ_int hp_ρ_int

/-- **Strict normalized product-kernel power-mean inequality**: when `0 < q < p`,
`0 <ᵐ[μ] kernelDegree M wt τ`, and `kernelDegree M wt τ` is not `μ`-a.e. constant, the normalized
`q`-moment is strictly less than the normalized `p`-moment. -/
theorem productKernel_powerMean_ratio_lt {V E : Type*} [MeasurableSpace V] [MeasurableSpace E]
    {μ : Measure V} {τ : Measure E} [SFinite τ]
    (M : V → E → ℝ) (wt : E → ℝ) (c p q : ℝ)
    (hμ_pos : 0 < μ Set.univ) (hμ_fin : μ Set.univ < ⊤)
    (hs : 0 < ∫ e, wt e ∂τ)
    (hMwt : Integrable (fun p₀ : V × E ↦ M p₀.1 p₀.2 * wt p₀.2) (μ.prod τ))
    (hc : ∀ᵐ e ∂τ, ∫ v, M v e ∂μ = c)
    (hc_pos : 0 < c)
    (hδ_pos : ∀ᵐ v ∂μ, 0 < kernelDegree M wt τ v)
    (hq_pos : 0 < q) (hqp : q < p)
    (hq_int : Integrable
      (fun p₀ : V × E ↦ kernelDegree M wt τ p₀.1 ^ q * M p₀.1 p₀.2 * wt p₀.2) (μ.prod τ))
    (hp_int : Integrable
      (fun p₀ : V × E ↦ kernelDegree M wt τ p₀.1 ^ p * M p₀.1 p₀.2 * wt p₀.2) (μ.prod τ))
    (hnc : ¬ ∃ a : ℝ, kernelDegree M wt τ =ᵐ[μ] Function.const V a) :
    ((c * ∫ e, wt e ∂τ)⁻¹ *
        ∫ p₀ : V × E, kernelDegree M wt τ p₀.1 ^ q * M p₀.1 p₀.2 * wt p₀.2 ∂(μ.prod τ)) ^
        (1 / q) <
      ((c * ∫ e, wt e ∂τ)⁻¹ *
        ∫ p₀ : V × E, kernelDegree M wt τ p₀.1 ^ p * M p₀.1 p₀.2 * wt p₀.2 ∂(μ.prod τ)) ^
        (1 / p) := by
  have hδ_nn : ∀ᵐ v ∂μ, 0 ≤ kernelDegree M wt τ v := hδ_pos.mono fun _ h ↦ h.le
  refine lt_of_le_of_ne
    (productKernel_powerMean_ratio_ineq M wt c p q hμ_pos hμ_fin hs hMwt hc hc_pos hδ_nn
      hq_pos hqp.le hq_int hp_int) ?_
  intro heq
  obtain ⟨a, ha⟩ := (productKernel_powerMean_ratio_eq_iff M wt c p q hμ_pos hμ_fin hs hMwt hc
    hc_pos hδ_nn hq_pos hqp hq_int hp_int).mp heq
  have ha_μ : kernelDegree M wt τ =ᵐ[μ] Function.const V a :=
    (ae_degreeProbMeasure_iff hc_pos hs hδ_pos (integrable_kernelDegree hMwt).aemeasurable).mp ha
  exact hnc ⟨a, ha_μ⟩

end PowerMean

section Entropy

/-- The normalized product-kernel entropy functional
`-((c * ∫ e, wt e ∂τ)⁻¹ * ∫ p, δ p.1 * log (δ p.1 / δbar) * M p.1 p.2 * wt p.2 ∂(μ.prod τ))`
for `δ = kernelDegree M wt τ` and `δbar = avgKernelDegree μ δ`. -/
noncomputable def kernelEntropy {V E : Type*} [MeasurableSpace V] [MeasurableSpace E]
    (M : V → E → ℝ) (wt : E → ℝ) (μ : Measure V) (τ : Measure E) (c : ℝ) : ℝ :=
  -((c * ∫ e, wt e ∂τ)⁻¹ *
    ∫ p : V × E,
      kernelDegree M wt τ p.1 *
        Real.log (kernelDegree M wt τ p.1 / avgKernelDegree μ (kernelDegree M wt τ)) *
        M p.1 p.2 * wt p.2 ∂(μ.prod τ))

/-- Definitional unfolding of `Papers.arxiv_2603_06241.kernelEntropy`. -/
theorem kernelEntropy_def {V E : Type*} [MeasurableSpace V] [MeasurableSpace E]
    (M : V → E → ℝ) (wt : E → ℝ) (μ : Measure V) (τ : Measure E) (c : ℝ) :
    kernelEntropy M wt μ τ c =
      -((c * ∫ e, wt e ∂τ)⁻¹ *
        ∫ p : V × E,
          kernelDegree M wt τ p.1 *
            Real.log (kernelDegree M wt τ p.1 / avgKernelDegree μ (kernelDegree M wt τ)) *
            M p.1 p.2 * wt p.2 ∂(μ.prod τ)) := rfl

private lemma kernelEntropy_reduction {V E : Type*} [MeasurableSpace V] [MeasurableSpace E]
    {μ : Measure V} {τ : Measure E} [SFinite τ]
    (M : V → E → ℝ) (wt : E → ℝ) (c : ℝ)
    (hμ_pos : 0 < μ Set.univ) (hμ_fin : μ Set.univ < ⊤)
    (hs : 0 < ∫ e, wt e ∂τ)
    (hMwt : Integrable (fun p : V × E ↦ M p.1 p.2 * wt p.2) (μ.prod τ))
    (hc : ∀ᵐ e ∂τ, ∫ v, M v e ∂μ = c)
    (hδ_pos : ∀ᵐ v ∂μ, 0 < kernelDegree M wt τ v)
    (hEnt_int : Integrable
      (fun p : V × E ↦
        kernelDegree M wt τ p.1 *
          Real.log (kernelDegree M wt τ p.1 / avgKernelDegree μ (kernelDegree M wt τ)) *
          M p.1 p.2 * wt p.2) (μ.prod τ)) :
    let δ := kernelDegree M wt τ
    let δbar := avgKernelDegree μ δ
    let diff := fun v ↦ δ v ^ 2 * Real.log (δ v / δbar) - δbar * (δ v - δbar)
    0 < δbar ∧ 0 < c ∧ Integrable diff μ ∧ (0 ≤ᵐ[μ] diff) ∧
      kernelEntropy M wt μ τ c = -((c * ∫ e, wt e ∂τ)⁻¹ * ∫ v, diff v ∂μ) := by
  have : IsFiniteMeasure μ := ⟨hμ_fin⟩
  set δ := kernelDegree M wt τ
  set δbar := avgKernelDegree μ δ
  obtain ⟨hδbar_pos, hc_pos, _⟩ := avgKernelDegree_pos_and_c_pos hμ_pos hμ_fin hs hMwt hc hδ_pos
  let φ : ℝ → ℝ := fun t ↦ t * Real.log (t / δbar)
  have hφ_eq : ∫ p : V × E, δ p.1 * Real.log (δ p.1 / δbar) * M p.1 p.2 * wt p.2 ∂(μ.prod τ) =
      ∫ v, δ v ^ 2 * Real.log (δ v / δbar) ∂μ := by
    rw [integral_prod_apply_mul_kernelDegree (φ := φ) hEnt_int]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    dsimp only [φ]
    ring
  have hsq_int : Integrable (fun v ↦ δ v ^ 2 * Real.log (δ v / δbar)) μ := by
    refine (integrable_apply_mul_kernelDegree (φ := φ) hEnt_int).congr
      (Eventually.of_forall fun v ↦ ?_)
    dsimp only [φ]
    ring
  have hmin_int : Integrable (fun v ↦ δbar * (δ v - δbar)) μ :=
    ((integrable_kernelDegree hMwt).sub (integrable_const δbar)).const_mul δbar
  have hmin_zero : ∫ v, δbar * (δ v - δbar) ∂μ = 0 := by
    have hμ_real_ne : μ.real Set.univ ≠ 0 := by
      rw [measureReal_def]
      exact (ENNReal.toReal_pos hμ_pos.ne' hμ_fin.ne).ne'
    have havg : ∫ v, δ v ∂μ = μ.real Set.univ * δbar := by
      rw [show δbar = (μ.real Set.univ)⁻¹ * ∫ v, δ v ∂μ from avgKernelDegree_def μ δ]
      rw [← mul_assoc, mul_inv_cancel₀ hμ_real_ne, one_mul]
    rw [integral_const_mul, integral_sub (integrable_kernelDegree hMwt) (integrable_const δbar),
      integral_const, smul_eq_mul, havg, sub_self, mul_zero]
  have hdiff_nn : 0 ≤ᵐ[μ] fun v ↦ δ v ^ 2 * Real.log (δ v / δbar) - δbar * (δ v - δbar) := by
    have hδbar_ne : δbar ≠ 0 := hδbar_pos.ne'
    filter_upwards [hδ_pos] with v hv
    have hle := sub_one_le_sq_mul_log (div_pos hv hδbar_pos)
    have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg δbar)
    have hlhs : δbar ^ 2 * (δ v / δbar - 1) = δbar * (δ v - δbar) := by
      field_simp [hδbar_ne]
    have hrhs : δbar ^ 2 * ((δ v / δbar) ^ 2 * Real.log (δ v / δbar)) =
        δ v ^ 2 * Real.log (δ v / δbar) := by
      rw [div_pow, ← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 2 hδbar_ne)]
    rw [hlhs, hrhs] at hmul
    exact sub_nonneg.mpr hmul
  have hent_eq : kernelEntropy M wt μ τ c =
      -((c * ∫ e, wt e ∂τ)⁻¹ *
        ∫ v, (δ v ^ 2 * Real.log (δ v / δbar) - δbar * (δ v - δbar)) ∂μ) := by
    rw [kernelEntropy_def, hφ_eq, integral_sub hsq_int hmin_int, hmin_zero, sub_zero]
  exact ⟨hδbar_pos, hc_pos, hsq_int.sub hmin_int, hdiff_nn, hent_eq⟩

/-- **Nonpositivity of product-kernel entropy**: when `0 <ᵐ[μ] kernelDegree M wt τ` and the
entropy integrand is integrable on `(V × E, μ.prod τ)`, `kernelEntropy M wt μ τ c ≤ 0`. -/
theorem kernelEntropy_nonpos {V E : Type*} [MeasurableSpace V] [MeasurableSpace E]
    {μ : Measure V} {τ : Measure E} [SFinite τ]
    (M : V → E → ℝ) (wt : E → ℝ) (c : ℝ)
    (hμ_pos : 0 < μ Set.univ) (hμ_fin : μ Set.univ < ⊤)
    (hs : 0 < ∫ e, wt e ∂τ)
    (hMwt : Integrable (fun p : V × E ↦ M p.1 p.2 * wt p.2) (μ.prod τ))
    (hc : ∀ᵐ e ∂τ, ∫ v, M v e ∂μ = c)
    (hδ_pos : ∀ᵐ v ∂μ, 0 < kernelDegree M wt τ v)
    (hEnt_int : Integrable
      (fun p : V × E ↦
        kernelDegree M wt τ p.1 *
          Real.log (kernelDegree M wt τ p.1 / avgKernelDegree μ (kernelDegree M wt τ)) *
          M p.1 p.2 * wt p.2) (μ.prod τ)) :
    kernelEntropy M wt μ τ c ≤ 0 := by
  obtain ⟨_, hc_pos, _, hdiff_nn, hent_eq⟩ :=
    kernelEntropy_reduction M wt c hμ_pos hμ_fin hs hMwt hc hδ_pos hEnt_int
  rw [hent_eq]
  have hcs_inv_nn : 0 ≤ (c * ∫ e, wt e ∂τ)⁻¹ := (inv_pos.mpr (mul_pos hc_pos hs)).le
  exact neg_nonpos.mpr (mul_nonneg hcs_inv_nn (integral_nonneg_of_ae hdiff_nn))

/-- **Equality characterization for product-kernel entropy**: `kernelEntropy M wt μ τ c = 0` if
and only if `kernelDegree M wt τ` is `μ`-a.e. equal to its average
`avgKernelDegree μ (kernelDegree M wt τ)`. -/
theorem kernelEntropy_eq_zero_iff {V E : Type*} [MeasurableSpace V] [MeasurableSpace E]
    {μ : Measure V} {τ : Measure E} [SFinite τ]
    (M : V → E → ℝ) (wt : E → ℝ) (c : ℝ)
    (hμ_pos : 0 < μ Set.univ) (hμ_fin : μ Set.univ < ⊤)
    (hs : 0 < ∫ e, wt e ∂τ)
    (hMwt : Integrable (fun p : V × E ↦ M p.1 p.2 * wt p.2) (μ.prod τ))
    (hc : ∀ᵐ e ∂τ, ∫ v, M v e ∂μ = c)
    (hδ_pos : ∀ᵐ v ∂μ, 0 < kernelDegree M wt τ v)
    (hEnt_int : Integrable
      (fun p : V × E ↦
        kernelDegree M wt τ p.1 *
          Real.log (kernelDegree M wt τ p.1 / avgKernelDegree μ (kernelDegree M wt τ)) *
          M p.1 p.2 * wt p.2) (μ.prod τ)) :
    kernelEntropy M wt μ τ c = 0 ↔
      kernelDegree M wt τ =ᵐ[μ] Function.const V (avgKernelDegree μ (kernelDegree M wt τ)) := by
  obtain ⟨hδbar_pos, hc_pos, hdiff_int, hdiff_nn, hent_eq⟩ :=
    kernelEntropy_reduction M wt c hμ_pos hμ_fin hs hMwt hc hδ_pos hEnt_int
  set δ := kernelDegree M wt τ
  set δbar := avgKernelDegree μ δ
  have hcs_inv_ne : (c * ∫ e, wt e ∂τ)⁻¹ ≠ 0 := inv_ne_zero (mul_pos hc_pos hs).ne'
  rw [hent_eq, neg_eq_zero, mul_eq_zero, or_iff_right hcs_inv_ne,
    integral_eq_zero_iff_of_nonneg_ae hdiff_nn hdiff_int]
  constructor
  · intro hae
    filter_upwards [hae, hδ_pos] with v hv hv_pos
    have hv_eq : δ v ^ 2 * Real.log (δ v / δbar) = δbar * (δ v - δbar) := sub_eq_zero.mp hv
    have hscaled : (δ v / δbar) ^ 2 * Real.log (δ v / δbar) = δ v / δbar - 1 := by
      have h1 : δbar ^ 2 * ((δ v / δbar) ^ 2 * Real.log (δ v / δbar)) =
          δbar ^ 2 * (δ v / δbar - 1) := by
        calc
          δbar ^ 2 * ((δ v / δbar) ^ 2 * Real.log (δ v / δbar))
            = δ v ^ 2 * Real.log (δ v / δbar) := by field_simp [hδbar_pos.ne']
          _ = δbar * (δ v - δbar) := hv_eq
          _ = δbar ^ 2 * (δ v / δbar - 1) := by field_simp [hδbar_pos.ne']
      exact mul_left_cancel₀ (pow_ne_zero 2 hδbar_pos.ne') h1
    have hdiv_one := (sq_mul_log_eq_sub_one_iff (div_pos hv_pos hδbar_pos)).mp hscaled
    exact (div_eq_one_iff_eq hδbar_pos.ne').mp hdiv_one
  · intro hae
    filter_upwards [hae] with v hv
    change δ v = δbar at hv
    simp [hv, hδbar_pos.ne']

/-- The normalized log-degree functional
`-((c * ∫ e, wt e ∂τ)⁻¹ * ∫ p, log (δ p.1 / δbar) * M p.1 p.2 * wt p.2 ∂(μ.prod τ))`
for `δ = kernelDegree M wt τ` and `δbar = avgKernelDegree μ δ`. -/
noncomputable def kernelRelativeEntropy {V E : Type*} [MeasurableSpace V] [MeasurableSpace E]
    (M : V → E → ℝ) (wt : E → ℝ) (μ : Measure V) (τ : Measure E) (c : ℝ) : ℝ :=
  -((c * ∫ e, wt e ∂τ)⁻¹ *
    ∫ p : V × E,
      Real.log (kernelDegree M wt τ p.1 / avgKernelDegree μ (kernelDegree M wt τ)) *
        M p.1 p.2 * wt p.2 ∂(μ.prod τ))

/-- Definitional unfolding of `Papers.arxiv_2603_06241.kernelRelativeEntropy`. -/
theorem kernelRelativeEntropy_def {V E : Type*} [MeasurableSpace V] [MeasurableSpace E]
    (M : V → E → ℝ) (wt : E → ℝ) (μ : Measure V) (τ : Measure E) (c : ℝ) :
    kernelRelativeEntropy M wt μ τ c =
      -((c * ∫ e, wt e ∂τ)⁻¹ *
        ∫ p : V × E,
          Real.log (kernelDegree M wt τ p.1 / avgKernelDegree μ (kernelDegree M wt τ)) *
            M p.1 p.2 * wt p.2 ∂(μ.prod τ)) := rfl

private lemma kernelRelativeEntropy_prob_reduction {V E : Type*}
    [MeasurableSpace V] [MeasurableSpace E]
    {μ : Measure V} {τ : Measure E} [SFinite τ]
    (M : V → E → ℝ) (wt : E → ℝ) (c : ℝ)
    (hμ_pos : 0 < μ Set.univ) (hμ_fin : μ Set.univ < ⊤)
    (hs : 0 < ∫ e, wt e ∂τ)
    (hMwt : Integrable (fun p : V × E ↦ M p.1 p.2 * wt p.2) (μ.prod τ))
    (hc : ∀ᵐ e ∂τ, ∫ v, M v e ∂μ = c)
    (hδ_pos : ∀ᵐ v ∂μ, 0 < kernelDegree M wt τ v)
    (hRel_int : Integrable
      (fun p : V × E ↦
        Real.log (kernelDegree M wt τ p.1 / avgKernelDegree μ (kernelDegree M wt τ)) *
          M p.1 p.2 * wt p.2) (μ.prod τ)) :
    let δ := kernelDegree M wt τ
    let δbar := avgKernelDegree μ δ
    let s := ∫ e, wt e ∂τ
    let ρ := degreeProbMeasure μ δ c s
    let X : V → ℝ := fun v ↦ δbar / δ v
    0 < δbar ∧ 0 < c ∧ IsProbabilityMeasure ρ ∧ (∀ᵐ v ∂ρ, X v ∈ Set.Ioi (0 : ℝ)) ∧
      Integrable X ρ ∧ Integrable (fun v ↦ Real.log (X v)) ρ ∧
      ∫ v, X v ∂ρ = 1 ∧ kernelRelativeEntropy M wt μ τ c = ∫ v, Real.log (X v) ∂ρ := by
  have : IsFiniteMeasure μ := ⟨hμ_fin⟩
  set δ := kernelDegree M wt τ
  set δbar := avgKernelDegree μ δ
  set s := ∫ e, wt e ∂τ
  set ρ := degreeProbMeasure μ δ c s
  let X : V → ℝ := fun v ↦ δbar / δ v
  obtain ⟨hδbar_pos, hc_pos, hint_eq⟩ :=
    avgKernelDegree_pos_and_c_pos hμ_pos hμ_fin hs hMwt hc hδ_pos
  have hδ_nn : 0 ≤ᵐ[μ] δ := hδ_pos.mono fun _ h ↦ h.le
  have hδ_int : Integrable δ μ := integrable_kernelDegree hMwt
  have hδ_meas : AEMeasurable δ μ := hδ_int.aemeasurable
  have hprob : IsProbabilityMeasure ρ :=
    isProbabilityMeasure_degreeProbMeasure hc_pos hs hδ_nn hδ_int hint_eq
  have hX_pos_ρ : ∀ᵐ v ∂ρ, X v ∈ Set.Ioi (0 : ℝ) := by
    rw [ae_degreeProbMeasure_iff hc_pos hs hδ_pos hδ_meas]
    filter_upwards [hδ_pos] with v hv
    exact div_pos hδbar_pos hv
  have hX_mul_ae : (fun v ↦ X v * δ v) =ᵐ[μ] fun _ ↦ δbar := by
    filter_upwards [hδ_pos] with v hv
    dsimp only [X]
    exact div_mul_cancel₀ δbar hv.ne'
  have hX_mul_int : Integrable (fun v ↦ X v * δ v) μ :=
    (integrable_const δbar).congr hX_mul_ae.symm
  have hX_int : Integrable X ρ :=
    (integrable_degreeProbMeasure_iff hc_pos hs hδ_nn hδ_meas X).mpr hX_mul_int
  have hX_mean : ∫ v, X v ∂ρ = 1 := by
    rw [integral_degreeProbMeasure hc_pos hs hδ_nn hδ_meas X, integral_congr_ae hX_mul_ae,
      integral_const, smul_eq_mul]
    have hμ_real_ne : μ.real Set.univ ≠ 0 := by
      rw [measureReal_def]
      exact (ENNReal.toReal_pos hμ_pos.ne' hμ_fin.ne).ne'
    have havg : μ.real Set.univ * δbar = c * s := by
      rw [show δbar = (μ.real Set.univ)⁻¹ * ∫ v, δ v ∂μ from avgKernelDegree_def μ δ,
        ← mul_assoc, mul_inv_cancel₀ hμ_real_ne, one_mul, hint_eq]
    rw [havg, inv_mul_cancel₀ (mul_pos hc_pos hs).ne']
  have hlog_mul_ae : (fun v ↦ Real.log (X v) * δ v) =ᵐ[μ]
      fun v ↦ -(Real.log (δ v / δbar) * δ v) := by
    filter_upwards [hδ_pos] with v hv
    dsimp only [X]
    rw [← inv_div (δ v) δbar, Real.log_inv, neg_mul]
  have hlog_δ_int : Integrable (fun v ↦ Real.log (δ v / δbar) * δ v) μ :=
    integrable_apply_mul_kernelDegree (φ := fun t ↦ Real.log (t / δbar)) hRel_int
  have hlogX_int : Integrable (fun v ↦ Real.log (X v)) ρ :=
    (integrable_degreeProbMeasure_iff hc_pos hs hδ_nn hδ_meas _).mpr
      (hlog_δ_int.neg.congr hlog_mul_ae.symm)
  have hrel_eq : kernelRelativeEntropy M wt μ τ c = ∫ v, Real.log (X v) ∂ρ := by
    rw [kernelRelativeEntropy_def,
      integral_prod_apply_mul_kernelDegree (φ := fun t ↦ Real.log (t / δbar)) hRel_int,
      integral_degreeProbMeasure hc_pos hs hδ_nn hδ_meas (fun v ↦ Real.log (X v)),
      integral_congr_ae hlog_mul_ae, integral_neg, mul_neg]
  exact ⟨hδbar_pos, hc_pos, hprob, hX_pos_ρ, hX_int, hlogX_int, hX_mean, hrel_eq⟩

/-- **Nonpositivity of normalized relative kernel entropy**: when `0 <ᵐ[μ] kernelDegree M wt τ`
and the log-degree integrand is integrable on `(V × E, μ.prod τ)`,
`kernelRelativeEntropy M wt μ τ c ≤ 0` by Jensen's inequality for `Real.log` on
`Papers.arxiv_2603_06241.degreeProbMeasure` applied to `v ↦ avgKernelDegree μ δ / δ v`. -/
theorem kernelRelativeEntropy_nonpos {V E : Type*} [MeasurableSpace V] [MeasurableSpace E]
    {μ : Measure V} {τ : Measure E} [SFinite τ]
    (M : V → E → ℝ) (wt : E → ℝ) (c : ℝ)
    (hμ_pos : 0 < μ Set.univ) (hμ_fin : μ Set.univ < ⊤)
    (hs : 0 < ∫ e, wt e ∂τ)
    (hMwt : Integrable (fun p : V × E ↦ M p.1 p.2 * wt p.2) (μ.prod τ))
    (hc : ∀ᵐ e ∂τ, ∫ v, M v e ∂μ = c)
    (hδ_pos : ∀ᵐ v ∂μ, 0 < kernelDegree M wt τ v)
    (hRel_int : Integrable
      (fun p : V × E ↦
        Real.log (kernelDegree M wt τ p.1 / avgKernelDegree μ (kernelDegree M wt τ)) *
          M p.1 p.2 * wt p.2) (μ.prod τ)) :
    kernelRelativeEntropy M wt μ τ c ≤ 0 := by
  obtain ⟨_, _, hprob, hX_pos_ρ, hX_int, hlogX_int, hX_mean, hrel_eq⟩ :=
    kernelRelativeEntropy_prob_reduction M wt c hμ_pos hμ_fin hs hMwt hc hδ_pos hRel_int
  have hjen := strictConcaveOn_log_Ioi.concaveOn.le_map_integral_real hX_pos_ρ hX_int hlogX_int
  rw [hX_mean, Real.log_one, ← hrel_eq] at hjen
  exact hjen

/-- **Equality characterization for normalized relative kernel entropy**:
`kernelRelativeEntropy M wt μ τ c = 0` if and only if `kernelDegree M wt τ` is `μ`-a.e. equal to
`avgKernelDegree μ (kernelDegree M wt τ)`. -/
theorem kernelRelativeEntropy_eq_zero_iff {V E : Type*} [MeasurableSpace V] [MeasurableSpace E]
    {μ : Measure V} {τ : Measure E} [SFinite τ]
    (M : V → E → ℝ) (wt : E → ℝ) (c : ℝ)
    (hμ_pos : 0 < μ Set.univ) (hμ_fin : μ Set.univ < ⊤)
    (hs : 0 < ∫ e, wt e ∂τ)
    (hMwt : Integrable (fun p : V × E ↦ M p.1 p.2 * wt p.2) (μ.prod τ))
    (hc : ∀ᵐ e ∂τ, ∫ v, M v e ∂μ = c)
    (hδ_pos : ∀ᵐ v ∂μ, 0 < kernelDegree M wt τ v)
    (hRel_int : Integrable
      (fun p : V × E ↦
        Real.log (kernelDegree M wt τ p.1 / avgKernelDegree μ (kernelDegree M wt τ)) *
          M p.1 p.2 * wt p.2) (μ.prod τ)) :
    kernelRelativeEntropy M wt μ τ c = 0 ↔
      kernelDegree M wt τ =ᵐ[μ] Function.const V (avgKernelDegree μ (kernelDegree M wt τ)) := by
  obtain ⟨hδbar_pos, hc_pos, hprob, hX_pos_ρ, hX_int, hlogX_int, hX_mean, hrel_eq⟩ :=
    kernelRelativeEntropy_prob_reduction M wt c hμ_pos hμ_fin hs hMwt hc hδ_pos hRel_int
  have heq_iff := strictConcaveOn_log_Ioi.map_integral_eq_iff_real hX_pos_ρ hX_int hlogX_int
  rw [hX_mean, Real.log_one, ← hrel_eq] at heq_iff
  change kernelRelativeEntropy M wt μ τ c = 0 ↔
      ∀ᵐ v ∂degreeProbMeasure μ (kernelDegree M wt τ) c (∫ e, wt e ∂τ),
        avgKernelDegree μ (kernelDegree M wt τ) / kernelDegree M wt τ v = 1 at heq_iff
  rw [ae_degreeProbMeasure_iff hc_pos hs hδ_pos (integrable_kernelDegree hMwt).aemeasurable]
    at heq_iff
  refine heq_iff.trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h, hδ_pos] with v hv hv_pos
    exact ((div_eq_one_iff_eq hv_pos.ne').mp hv).symm
  · filter_upwards [h, hδ_pos] with v hv hv_pos
    change kernelDegree M wt τ v = avgKernelDegree μ (kernelDegree M wt τ) at hv
    rw [hv, div_self]
    exact hδbar_pos.ne'

end Entropy

section RestrictedErasure

/-- **Erasure-robustness product-kernel Jensen inequality**: for any subset `E₀ : Set E` (in
particular, any measurable subset) with positive weight integral `0 < ∫ e in E₀, wt e ∂τ` and
restricted marginal integral `c` on `(E₀, τ.restrict E₀)`, the normalized integral over
`Set.univ ×ˢ E₀` evaluated at the restricted kernel degree `δ₀ = kernelDegree M wt (τ.restrict E₀)`
is bounded below by `c * φ (avgKernelDegree μ δ₀)` whenever `t ↦ t * φ t` is convex on `I`. -/
theorem productKernel_restricted_erasure_ineq {V E : Type*}
    [MeasurableSpace V] [MeasurableSpace E]
    {μ : Measure V} {τ : Measure E} [SFinite τ]
    (M : V → E → ℝ) (wt : E → ℝ) (E₀ : Set E) (I : Set ℝ) (φ : ℝ → ℝ) (c : ℝ)
    (hμ_pos : 0 < μ Set.univ) (hμ_fin : μ Set.univ < ⊤)
    (hs₀ : 0 < ∫ e in E₀, wt e ∂τ)
    (hMwt₀ : IntegrableOn (fun p : V × E ↦ M p.1 p.2 * wt p.2) (Set.univ ×ˢ E₀) (μ.prod τ))
    (hc₀ : ∀ᵐ e ∂τ.restrict E₀, ∫ v, M v e ∂μ = c)
    (hδ₀I : ∀ᵐ v ∂μ, kernelDegree M wt (τ.restrict E₀) v ∈ I)
    (hφMwt₀ : IntegrableOn
      (fun p : V × E ↦
        φ (kernelDegree M wt (τ.restrict E₀) p.1) * M p.1 p.2 * wt p.2)
      (Set.univ ×ˢ E₀) (μ.prod τ))
    (hf : ConvexOn ℝ I (fun t ↦ t * φ t)) :
    c * φ (avgKernelDegree μ (kernelDegree M wt (τ.restrict E₀))) ≤
      (∫ e in E₀, wt e ∂τ)⁻¹ *
        ∫ p : V × E in Set.univ ×ˢ E₀,
          φ (kernelDegree M wt (τ.restrict E₀) p.1) * M p.1 p.2 * wt p.2 ∂(μ.prod τ) := by
  have : IsFiniteMeasure μ := ⟨hμ_fin⟩
  have hprod : μ.prod (τ.restrict E₀) = (μ.prod τ).restrict (Set.univ ×ˢ E₀) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hMwt_res : Integrable (fun p : V × E ↦ M p.1 p.2 * wt p.2) (μ.prod (τ.restrict E₀)) := by
    rwa [hprod]
  have hφMwt_res : Integrable
      (fun p : V × E ↦ φ (kernelDegree M wt (τ.restrict E₀) p.1) * M p.1 p.2 * wt p.2)
      (μ.prod (τ.restrict E₀)) := by
    rwa [hprod]
  rw [← hprod]
  exact productKernel_jensen_ineq M wt I φ c hμ_pos hμ_fin hs₀ hMwt_res hc₀ hδ₀I hφMwt_res hf

/-- **Equality characterization for the restricted erasure inequality**: when `t ↦ t * φ t` is
strictly convex on `I`, equality holds on `Set.univ ×ˢ E₀` if and only if
`kernelDegree M wt (τ.restrict E₀)` is `μ`-a.e. constant equal to
`avgKernelDegree μ (kernelDegree M wt (τ.restrict E₀))`. -/
theorem productKernel_restricted_erasure_eq_iff {V E : Type*}
    [MeasurableSpace V] [MeasurableSpace E]
    {μ : Measure V} {τ : Measure E} [SFinite τ]
    (M : V → E → ℝ) (wt : E → ℝ) (E₀ : Set E) (I : Set ℝ) (φ : ℝ → ℝ) (c : ℝ)
    (hμ_pos : 0 < μ Set.univ) (hμ_fin : μ Set.univ < ⊤)
    (hs₀ : 0 < ∫ e in E₀, wt e ∂τ)
    (hMwt₀ : IntegrableOn (fun p : V × E ↦ M p.1 p.2 * wt p.2) (Set.univ ×ˢ E₀) (μ.prod τ))
    (hc₀ : ∀ᵐ e ∂τ.restrict E₀, ∫ v, M v e ∂μ = c)
    (hδ₀I : ∀ᵐ v ∂μ, kernelDegree M wt (τ.restrict E₀) v ∈ I)
    (hφMwt₀ : IntegrableOn
      (fun p : V × E ↦
        φ (kernelDegree M wt (τ.restrict E₀) p.1) * M p.1 p.2 * wt p.2)
      (Set.univ ×ˢ E₀) (μ.prod τ))
    (hf : StrictConvexOn ℝ I (fun t ↦ t * φ t)) :
    (∫ e in E₀, wt e ∂τ)⁻¹ *
        ∫ p : V × E in Set.univ ×ˢ E₀,
          φ (kernelDegree M wt (τ.restrict E₀) p.1) * M p.1 p.2 * wt p.2 ∂(μ.prod τ) =
      c * φ (avgKernelDegree μ (kernelDegree M wt (τ.restrict E₀))) ↔
      kernelDegree M wt (τ.restrict E₀) =ᵐ[μ]
        Function.const V (avgKernelDegree μ (kernelDegree M wt (τ.restrict E₀))) := by
  have : IsFiniteMeasure μ := ⟨hμ_fin⟩
  have hprod : μ.prod (τ.restrict E₀) = (μ.prod τ).restrict (Set.univ ×ˢ E₀) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hMwt_res : Integrable (fun p : V × E ↦ M p.1 p.2 * wt p.2) (μ.prod (τ.restrict E₀)) := by
    rwa [hprod]
  have hφMwt_res : Integrable
      (fun p : V × E ↦ φ (kernelDegree M wt (τ.restrict E₀) p.1) * M p.1 p.2 * wt p.2)
      (μ.prod (τ.restrict E₀)) := by
    rwa [hprod]
  rw [← hprod]
  exact productKernel_jensen_eq_iff M wt I φ c hμ_pos hμ_fin hs₀ hMwt_res hc₀ hδ₀I hφMwt_res hf

end RestrictedErasure

section Witnesses

private lemma not_ae_const_linear_Icc {a b : ℝ} (ha : a ≠ 0) :
    ¬ ∃ k : ℝ, (fun v : ℝ ↦ a * v + b) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
      Function.const ℝ k := by
  rintro ⟨k, hk⟩
  have hk' : ∀ᵐ v ∂volume.restrict (Set.Icc (0 : ℝ) 1), a * v + b = k := hk
  rw [ae_restrict_iff' measurableSet_Icc] at hk'
  have h_meas : volume {v : ℝ | (0 ≤ v ∧ v ≤ 1) ∧ a * v + b ≠ k} = 0 := by
    simpa only [ae_iff, not_imp, Set.mem_Icc] using hk'
  have h_compl : volume (Set.Icc (0 : ℝ) 1 \ {(k - b) / a}) ≤ 0 := by
    refine (measure_mono fun v hv ↦ ?_).trans h_meas.le
    refine ⟨hv.1, fun heq ↦ hv.2 ?_⟩
    simp only [Set.mem_singleton_iff]
    field_simp [ha]
    linarith
  have h_pos : (0 : ENNReal) < volume (Set.Icc (0 : ℝ) 1 \ {(k - b) / a}) := by
    rw [measure_sdiff_null (measure_singleton _)]
    simp
  exact absurd (le_antisymm h_compl bot_le) h_pos.ne'

private lemma integral_Icc_add_const (a b k : ℝ) (hab : a ≤ b) :
    ∫ x in Set.Icc a b, (x + k) ∂volume = (b ^ 2 - a ^ 2) / 2 + k * (b - a) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 + k * t) (x + k) x := fun x _ ↦ by
    refine (((hasDerivAt_pow 2 x).div_const 2).add ((hasDerivAt_id x).const_mul k)).congr_deriv ?_
    simp [mul_comm]
  have hint : IntervalIntegrable (fun x : ℝ ↦ x + k) volume a b :=
    (continuous_id.add continuous_const).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- Joint intended-domain non-vacuity and strictness witness on `([0, 1], volume)` and
`([0, 2], volume)` with `M v e = v + 1 / 2`, `wt e = e + 1`, and erasure subset
`E₀ = Set.Icc (0 : ℝ) 1`: simultaneously establishes strict `(1, 2)` power-mean inequality,
strictly negative `Papers.arxiv_2603_06241.kernelEntropy` and
`Papers.arxiv_2603_06241.kernelRelativeEntropy`, and strict restricted-erasure inequality for
`φ = Real.log`. -/
theorem powerEntropyErasure_continuous_witness :
    let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let τ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 2)
    let E₀ : Set ℝ := Set.Icc (0 : ℝ) 1
    let M : ℝ → ℝ → ℝ := fun v _ ↦ v + 1 / 2
    let wt : ℝ → ℝ := fun e ↦ e + 1
    let δ := kernelDegree M wt τ
    let δ₀ := kernelDegree M wt (τ.restrict E₀)
    ((1 * ∫ e, wt e ∂τ)⁻¹ *
        ∫ p : ℝ × ℝ, δ p.1 ^ (1 : ℝ) * M p.1 p.2 * wt p.2 ∂(μ.prod τ)) ^ (1 / (1 : ℝ)) <
      ((1 * ∫ e, wt e ∂τ)⁻¹ *
        ∫ p : ℝ × ℝ, δ p.1 ^ (2 : ℝ) * M p.1 p.2 * wt p.2 ∂(μ.prod τ)) ^ (1 / (2 : ℝ)) ∧
      kernelEntropy M wt μ τ 1 < 0 ∧
      kernelRelativeEntropy M wt μ τ 1 < 0 ∧
      (1 : ℝ) * Real.log (avgKernelDegree μ δ₀) <
        (∫ e in E₀, wt e ∂τ)⁻¹ *
          ∫ p : ℝ × ℝ in Set.univ ×ˢ E₀, Real.log (δ₀ p.1) * M p.1 p.2 * wt p.2 ∂(μ.prod τ) := by
  intro μ τ E₀ M wt δ δ₀
  have : IsFiniteMeasure τ := ⟨by simp [τ]⟩
  have hμ_pos : 0 < μ Set.univ := by simp [μ]
  have hμ_fin : μ Set.univ < ⊤ := by simp [μ]
  have hs_eq : ∫ e, wt e ∂τ = 4 := by
    change ∫ e in Set.Icc (0 : ℝ) 2, (e + 1) ∂volume = 4
    rw [integral_Icc_add_const 0 2 1 (by norm_num)]
    norm_num
  have hs : 0 < ∫ e, wt e ∂τ := by rw [hs_eq]; norm_num
  have hτ_res : τ.restrict E₀ = volume.restrict (Set.Icc (0 : ℝ) 1) := by
    rw [show τ = volume.restrict (Set.Icc (0 : ℝ) 2) from rfl,
      Measure.restrict_restrict measurableSet_Icc,
      Set.inter_eq_left.mpr (Set.Icc_subset_Icc_right (by norm_num))]
  have hs₀_eq : ∫ e in E₀, wt e ∂τ = 3 / 2 := by
    rw [hτ_res]
    change ∫ e in Set.Icc (0 : ℝ) 1, (e + 1) ∂volume = 3 / 2
    rw [integral_Icc_add_const 0 1 1 (by norm_num)]
    norm_num
  have hs₀ : 0 < ∫ e in E₀, wt e ∂τ := by rw [hs₀_eq]; norm_num
  have hM_col : ∫ v, (v + 1 / 2) ∂μ = 1 := by
    change ∫ v in Set.Icc (0 : ℝ) 1, (v + 1 / 2) ∂volume = 1
    rw [integral_Icc_add_const 0 1 (1 / 2) (by norm_num)]
    norm_num
  have hc : ∀ᵐ e ∂τ, ∫ v, M v e ∂μ = 1 := Eventually.of_forall fun _ ↦ hM_col
  have hc₀ : ∀ᵐ e ∂τ.restrict E₀, ∫ v, M v e ∂μ = 1 := Eventually.of_forall fun _ ↦ hM_col
  have hM_int : Integrable (fun v : ℝ ↦ v + 1 / 2) μ :=
    (continuous_id.add continuous_const).continuousOn.integrableOn_Icc
  have hwt_int : Integrable wt τ :=
    (continuous_id.add continuous_const).continuousOn.integrableOn_Icc
  have hwt₀_int : Integrable wt (τ.restrict E₀) := by
    rw [hτ_res]
    exact (continuous_id.add continuous_const).continuousOn.integrableOn_Icc
  have hMwt : Integrable (fun p : ℝ × ℝ ↦ M p.1 p.2 * wt p.2) (μ.prod τ) :=
    hM_int.mul_prod hwt_int
  have hMwt₀ : IntegrableOn (fun p : ℝ × ℝ ↦ M p.1 p.2 * wt p.2) (Set.univ ×ˢ E₀) (μ.prod τ) := by
    have hprod : μ.prod (τ.restrict E₀) = (μ.prod τ).restrict (Set.univ ×ˢ E₀) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [IntegrableOn, ← hprod]
    exact hM_int.mul_prod hwt₀_int
  have hδ_eq : ∀ v : ℝ, δ v = 4 * v + 2 := fun v ↦ by
    change kernelDegree M wt τ v = 4 * v + 2
    rw [kernelDegree_def]
    change ∫ e, (v + 1 / 2) * wt e ∂τ = 4 * v + 2
    rw [integral_const_mul, hs_eq]
    ring
  have hδ₀_eq : ∀ v : ℝ, δ₀ v = (3 / 2) * v + 3 / 4 := fun v ↦ by
    change kernelDegree M wt (τ.restrict E₀) v = (3 / 2) * v + 3 / 4
    rw [kernelDegree_def]
    change ∫ e, (v + 1 / 2) * wt e ∂(τ.restrict E₀) = (3 / 2) * v + 3 / 4
    rw [integral_const_mul, hs₀_eq]
    ring
  have hδ_pos : ∀ᵐ v ∂μ, 0 < δ v := by
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun v hv ↦ by rw [hδ_eq v]; linarith [hv.1]
  have hδ₀I : ∀ᵐ v ∂μ, δ₀ v ∈ Set.Ioi (0 : ℝ) := by
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun v hv ↦ by
      simp only [Set.mem_Ioi, hδ₀_eq v]
      linarith [hv.1]
  have hq_int : Integrable
      (fun p : ℝ × ℝ ↦ δ p.1 ^ (1 : ℝ) * M p.1 p.2 * wt p.2) (μ.prod τ) := by
    have hfst : Integrable (fun v : ℝ ↦ (4 * v + 2) ^ (1 : ℝ) * (v + 1 / 2)) μ := by
      simp_rw [Real.rpow_one]
      exact ContinuousOn.integrableOn_Icc (by fun_prop)
    simpa [M, hδ_eq, mul_assoc] using hfst.mul_prod hwt_int
  have hp_int : Integrable
      (fun p : ℝ × ℝ ↦ δ p.1 ^ (2 : ℝ) * M p.1 p.2 * wt p.2) (μ.prod τ) := by
    have hfst : Integrable (fun v : ℝ ↦ (4 * v + 2) ^ (2 : ℝ) * (v + 1 / 2)) μ := by
      simp_rw [Real.rpow_two]
      exact ContinuousOn.integrableOn_Icc (by fun_prop)
    simpa [M, hδ_eq, mul_assoc] using hfst.mul_prod hwt_int
  have hδbar_pos : 0 < avgKernelDegree μ δ :=
    (avgKernelDegree_pos_and_c_pos hμ_pos hμ_fin hs hMwt hc hδ_pos).1
  have hlog_cont : ContinuousOn
      (fun v : ℝ ↦ Real.log ((4 * v + 2) / avgKernelDegree μ δ)) (Set.Icc 0 1) := by
    refine Real.continuousOn_log.comp (by fun_prop) fun v hv ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    exact (div_pos (by linarith [hv.1]) hδbar_pos).ne'
  have hEnt_int : Integrable
      (fun p : ℝ × ℝ ↦
        δ p.1 * Real.log (δ p.1 / avgKernelDegree μ δ) * M p.1 p.2 * wt p.2) (μ.prod τ) := by
    have hfst : Integrable
        (fun v : ℝ ↦ (4 * v + 2) * Real.log ((4 * v + 2) / avgKernelDegree μ δ) * (v + 1 / 2))
        μ := by
      refine ContinuousOn.integrableOn_Icc ?_
      exact ((by fun_prop : ContinuousOn (fun v : ℝ ↦ 4 * v + 2) _).mul hlog_cont).mul
        (by fun_prop)
    simpa [M, hδ_eq, mul_assoc] using hfst.mul_prod hwt_int
  have hRel_int : Integrable
      (fun p : ℝ × ℝ ↦
        Real.log (δ p.1 / avgKernelDegree μ δ) * M p.1 p.2 * wt p.2) (μ.prod τ) := by
    have hfst : Integrable
        (fun v : ℝ ↦ Real.log ((4 * v + 2) / avgKernelDegree μ δ) * (v + 1 / 2)) μ :=
      (hlog_cont.mul (by fun_prop)).integrableOn_Icc
    simpa [M, hδ_eq, mul_assoc] using hfst.mul_prod hwt_int
  have hφMwt₀ : IntegrableOn
      (fun p : ℝ × ℝ ↦ Real.log (δ₀ p.1) * M p.1 p.2 * wt p.2) (Set.univ ×ˢ E₀) (μ.prod τ) := by
    have hprod : μ.prod (τ.restrict E₀) = (μ.prod τ).restrict (Set.univ ×ˢ E₀) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [IntegrableOn, ← hprod]
    have hfst : Integrable
        (fun v : ℝ ↦ Real.log ((3 / 2) * v + 3 / 4) * (v + 1 / 2)) μ := by
      refine ContinuousOn.integrableOn_Icc ?_
      refine (Real.continuousOn_log.comp (by fun_prop) fun v hv ↦ ?_).mul (by fun_prop)
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith [hv.1]
    simpa [M, hδ₀_eq, mul_assoc] using hfst.mul_prod hwt₀_int
  have hnot_δ : ¬ ∃ a : ℝ, δ =ᵐ[μ] Function.const ℝ a := by
    rintro ⟨a, ha⟩
    refine not_ae_const_linear_Icc (a := 4) (b := 2) (by norm_num) ⟨a, ?_⟩
    filter_upwards [ha] with v hv
    simpa [hδ_eq v] using hv
  have hnot_δ₀ : ¬ ∃ a : ℝ, δ₀ =ᵐ[μ] Function.const ℝ a := by
    rintro ⟨a, ha⟩
    refine not_ae_const_linear_Icc (a := 3 / 2) (b := 3 / 4) (by norm_num) ⟨a, ?_⟩
    filter_upwards [ha] with v hv
    simpa [hδ₀_eq v] using hv
  have hf_strict : StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t ↦ t * Real.log t) :=
    Real.strictConvexOn_mul_log.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi 0)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact productKernel_powerMean_ratio_lt M wt 1 2 1 hμ_pos hμ_fin hs hMwt hc one_pos
      hδ_pos one_pos one_lt_two hq_int hp_int hnot_δ
  · refine lt_of_le_of_ne
      (kernelEntropy_nonpos M wt 1 hμ_pos hμ_fin hs hMwt hc hδ_pos hEnt_int) ?_
    intro heq
    exact hnot_δ ⟨avgKernelDegree μ δ,
      (kernelEntropy_eq_zero_iff M wt 1 hμ_pos hμ_fin hs hMwt hc hδ_pos hEnt_int).mp heq⟩
  · refine lt_of_le_of_ne
      (kernelRelativeEntropy_nonpos M wt 1 hμ_pos hμ_fin hs hMwt hc hδ_pos hRel_int) ?_
    intro heq
    exact hnot_δ ⟨avgKernelDegree μ δ,
      (kernelRelativeEntropy_eq_zero_iff M wt 1 hμ_pos hμ_fin hs hMwt hc hδ_pos hRel_int).mp heq⟩
  · have hle := productKernel_restricted_erasure_ineq M wt E₀ (Set.Ioi 0) Real.log 1
      hμ_pos hμ_fin hs₀ hMwt₀ hc₀ hδ₀I hφMwt₀ hf_strict.convexOn
    have heq_iff := productKernel_restricted_erasure_eq_iff M wt E₀ (Set.Ioi 0) Real.log 1
      hμ_pos hμ_fin hs₀ hMwt₀ hc₀ hδ₀I hφMwt₀ hf_strict
    refine lt_of_le_of_ne hle ?_
    intro heq
    exact hnot_δ₀ ⟨avgKernelDegree μ δ₀, heq_iff.mp heq.symm⟩

end Witnesses

end Papers.arxiv_2603_06241
