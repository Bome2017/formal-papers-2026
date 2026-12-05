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
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import PaperLib.Analysis.Convex.IntervalJensen.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Quantitative, Concave, and Variational Refinements of Product-Measure Kernel Jensen

This module formalizes the quantitative uniform-convexity stability refinement, the concave
reversal and strict-concavity equality characterization, and the variational extremality principle
for the weighted kernel degree `Papers.arxiv_2603_06241.kernelDegree` and average degree
`Papers.arxiv_2603_06241.avgKernelDegree`.

## Main declarations

* `Papers.arxiv_2603_06241.productKernel_uniformConvex_lower_bound`,
  `Papers.arxiv_2603_06241.productKernel_uniformConvex_baseline_eq_iff`: second-order
  uniform-convexity quadratic lower bound on `[m, M₀] ⊆ (0, ∞)` and exact `μ`-a.e. constancy
  characterization of equality in the baseline Jensen inequality.
* `Papers.arxiv_2603_06241.productKernel_uniformConvex_nonvacuity_witness`: continuous
  non-degenerate witness on `([0, 1], volume)` with `M v e = v + 1`, `wt e = 2 * e`, `φ t = t ^ 2`,
  and `α = 6` on `[1, 2]`, establishing strict improvement over the baseline lower bound.
* `Papers.arxiv_2603_06241.productKernel_concave_ineq`,
  `Papers.arxiv_2603_06241.productKernel_strictConcave_eq_iff`,
  `Papers.arxiv_2603_06241.productKernel_concave_Ioi_ineq`,
  `Papers.arxiv_2603_06241.productKernel_strictConcave_Ioi_eq_iff`: reversed Jensen inequality
  for concave `t ↦ t * φ t`, strict-concavity equality characterization, and `(0, ∞)`
  specializations.
* `Papers.arxiv_2603_06241.reconstructionFunctional`,
  `Papers.arxiv_2603_06241.reconstructionFunctional_def`,
  `Papers.arxiv_2603_06241.reconstructionFunctional_zero`,
  `Papers.arxiv_2603_06241.reconstructionFunctional_zero_measure`,
  `Papers.arxiv_2603_06241.reconstructionFunctional_zero_scale`,
  `Papers.arxiv_2603_06241.reconstructionFunctional_const`,
  `Papers.arxiv_2603_06241.reconstructionFunctional_congr_ae`,
  `Papers.arxiv_2603_06241.reconstructionFunctional_kernelDegree_eq`: variational reconstruction
  functional `s⁻¹ * ∫ v, d v * φ (d v) ∂μ` and its product-integral reduction identity.
* `Papers.arxiv_2603_06241.reconstructionFunctional_min_le`,
  `Papers.arxiv_2603_06241.reconstructionFunctional_eq_min_iff`,
  `Papers.arxiv_2603_06241.reconstructionFunctional_isGlobalMin_iff`,
  `Papers.arxiv_2603_06241.reconstructionFunctional_kernelDegree_min_le`,
  `Papers.arxiv_2603_06241.reconstructionFunctional_kernelDegree_eq_min_iff`,
  `Papers.arxiv_2603_06241.reconstructionFunctional_kernelDegree_isGlobalMin_iff`: global
  minimization of the reconstruction functional at the constant mean-degree profile under fixed
  total mass, global-minimum characterization over all admissible profiles, and kernel-degree
  specializations.

## Source correspondence

* `new_main.tex` (`arXiv:2603.06241`):
  - `\label{thm:stability-proof}` (lines 234–250):
    `Papers.arxiv_2603_06241.productKernel_uniformConvex_lower_bound`,
    `Papers.arxiv_2603_06241.productKernel_uniformConvex_baseline_eq_iff`, and
    `Papers.arxiv_2603_06241.productKernel_uniformConvex_nonvacuity_witness`.
  - `\label{prop:concave-proof}` (lines 283–293):
    `Papers.arxiv_2603_06241.productKernel_concave_ineq`,
    `Papers.arxiv_2603_06241.productKernel_strictConcave_eq_iff`,
    `Papers.arxiv_2603_06241.productKernel_concave_Ioi_ineq`, and
    `Papers.arxiv_2603_06241.productKernel_strictConcave_Ioi_eq_iff`.
  - `\label{thm:variational-proof}` (lines 320–333):
    `Papers.arxiv_2603_06241.reconstructionFunctional`,
    `Papers.arxiv_2603_06241.reconstructionFunctional_def`,
    `Papers.arxiv_2603_06241.reconstructionFunctional_kernelDegree_eq`,
    `Papers.arxiv_2603_06241.reconstructionFunctional_min_le`,
    `Papers.arxiv_2603_06241.reconstructionFunctional_eq_min_iff`,
    `Papers.arxiv_2603_06241.reconstructionFunctional_isGlobalMin_iff`,
    `Papers.arxiv_2603_06241.reconstructionFunctional_kernelDegree_min_le`,
    `Papers.arxiv_2603_06241.reconstructionFunctional_kernelDegree_eq_min_iff`, and
    `Papers.arxiv_2603_06241.reconstructionFunctional_kernelDegree_isGlobalMin_iff`.

## Formalization notes

* `\label{thm:stability-proof}` (line 249): the equality characterization applies to the baseline
  Jensen inequality `(*)` (`s⁻¹ * ∫ φ(δ) * M * wt = c * φ(δbar)`) rather than to the quadratic
  lower bound itself, which holds identically with equality for `f(t) = t ^ 2` and `α = 2` even
  for nonconstant `δ`. Here
  `Papers.arxiv_2603_06241.productKernel_uniformConvex_baseline_eq_iff` formalizes the baseline
  equality equivalence.
* `\label{prop:concave-proof}` (lines 285–292): inheriting convexity of `f` on `I` alongside
  strict concavity on `(0, ∞)` is vacuous, and requiring concavity only on `(0, ∞)` while allowing
  `δ(v) = 0 ∈ I` on a set of positive `μ`-measure fails to reverse the inequality. Here
  `Papers.arxiv_2603_06241.productKernel_concave_ineq` and
  `Papers.arxiv_2603_06241.productKernel_strictConcave_eq_iff` replace convexity on `I` by
  concavity (respectively strict concavity) on `I`, while
  `Papers.arxiv_2603_06241.productKernel_concave_Ioi_ineq` and
  `Papers.arxiv_2603_06241.productKernel_strictConcave_Ioi_eq_iff` specialize to `I = Set.Ioi 0`
  with `0 < kernelDegree M wt τ v` `μ`-a.e.
-/

@[expose] public section

namespace Papers.arxiv_2603_06241

open Filter MeasureTheory PaperLib

section UniformConvexStability

private lemma measureReal_univ_pos' {V : Type*} [MeasurableSpace V] {μ : Measure V}
    (hμ_pos : 0 < μ Set.univ) (hμ_fin : μ Set.univ < ⊤) :
    0 < μ.real Set.univ := by
  rw [measureReal_def]
  exact ENNReal.toReal_pos hμ_pos.ne' hμ_fin.ne

private lemma avgKernelDegree_mem_Icc {V : Type*} [MeasurableSpace V] {μ : Measure V}
    (hμ_pos : 0 < μ Set.univ) (hμ_fin : μ Set.univ < ⊤)
    {δ : V → ℝ} {m M₀ : ℝ} (hδ_int : Integrable δ μ)
    (hδ_range : ∀ᵐ v ∂μ, m ≤ δ v ∧ δ v ≤ M₀) :
    avgKernelDegree μ δ ∈ Set.Icc m M₀ := by
  have : IsFiniteMeasure μ := ⟨hμ_fin⟩
  have : NeZero μ := ⟨fun h ↦ hμ_pos.ne' (by simp [h])⟩
  rw [avgKernelDegree_eq_average]
  exact (convex_Icc m M₀).average_mem_real hδ_range hδ_int

private lemma integrable_sub_avg_sq {V : Type*} [MeasurableSpace V] {μ : Measure V}
    (hμ_fin : μ Set.univ < ⊤) {δ : V → ℝ} {m M₀ : ℝ}
    (hδ_int : Integrable δ μ) (hδ_range : ∀ᵐ v ∂μ, m ≤ δ v ∧ δ v ≤ M₀)
    (hδbar_mem : avgKernelDegree μ δ ∈ Set.Icc m M₀) :
    Integrable (fun v ↦ (δ v - avgKernelDegree μ δ) ^ 2) μ := by
  have : IsFiniteMeasure μ := ⟨hμ_fin⟩
  refine Integrable.of_bound
    (((continuous_id.sub continuous_const).pow 2).comp_aestronglyMeasurable
      hδ_int.aestronglyMeasurable) ((M₀ - m) ^ 2) ?_
  filter_upwards [hδ_range] with v hv
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h_abs : |δ v - avgKernelDegree μ δ| ≤ M₀ - m :=
    abs_le.mpr ⟨by linarith [hv.1, hδbar_mem.2], by linarith [hv.2, hδbar_mem.1]⟩
  calc
    (δ v - avgKernelDegree μ δ) ^ 2 = |δ v - avgKernelDegree μ δ| ^ 2 := (sq_abs _).symm
    _ ≤ (M₀ - m) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h_abs 2

private lemma integral_sub_avgKernelDegree {V : Type*} [MeasurableSpace V] {μ : Measure V}
    (hμ_pos : 0 < μ Set.univ) (hμ_fin : μ Set.univ < ⊤)
    {δ : V → ℝ} (hδ_int : Integrable δ μ) :
    ∫ v, (δ v - avgKernelDegree μ δ) ∂μ = 0 := by
  have : IsFiniteMeasure μ := ⟨hμ_fin⟩
  have hμ_ne : μ.real Set.univ ≠ 0 := (measureReal_univ_pos' hμ_pos hμ_fin).ne'
  rw [integral_sub hδ_int (integrable_const _), integral_const, smul_eq_mul]
  have havg : μ.real Set.univ * avgKernelDegree μ δ = ∫ v, δ v ∂μ := by
    rw [avgKernelDegree_def]
    field_simp [hμ_ne]
  linarith

/-- **Quantitative uniform-convexity stability refinement** of the product-measure kernel Jensen
inequality: if `f(t) = t * φ t` is `C²` on `(0, ∞)`, `m ≤ kernelDegree M wt τ v ≤ M₀` holds
`μ`-a.e. for some `0 < m`, and `α ≤ f''(t)` on `[m, M₀]`, then the normalized product integral
exceeds `c * φ (avgKernelDegree μ (kernelDegree M wt τ))` by at least
`(α / (2 * ∫ e, wt e ∂τ)) *`
`∫ v, (kernelDegree M wt τ v - avgKernelDegree μ (kernelDegree M wt τ)) ^ 2 ∂μ`. -/
theorem productKernel_uniformConvex_lower_bound
    {V E : Type*} [MeasurableSpace V] [MeasurableSpace E]
    {μ : Measure V} {τ : Measure E} [SFinite τ]
    (M : V → E → ℝ) (wt : E → ℝ) (φ : ℝ → ℝ) (c m M₀ α : ℝ)
    (hμ_pos : 0 < μ Set.univ) (hμ_fin : μ Set.univ < ⊤)
    (hs : 0 < ∫ e, wt e ∂τ)
    (hMwt : Integrable (fun p : V × E ↦ M p.1 p.2 * wt p.2) (μ.prod τ))
    (hc : ∀ᵐ e ∂τ, ∫ v, M v e ∂μ = c)
    (hφMwt : Integrable
      (fun p : V × E ↦ φ (kernelDegree M wt τ p.1) * M p.1 p.2 * wt p.2) (μ.prod τ))
    (hfC2 : ContDiffOn ℝ 2 (fun t ↦ t * φ t) (Set.Ioi 0))
    (hm_pos : 0 < m)
    (hδ_range : ∀ᵐ v ∂μ, m ≤ kernelDegree M wt τ v ∧ kernelDegree M wt τ v ≤ M₀)
    (hf'' : ∀ t ∈ Set.Icc m M₀, α ≤ deriv (deriv (fun t ↦ t * φ t)) t) :
    c * φ (avgKernelDegree μ (kernelDegree M wt τ)) +
        (α / (2 * ∫ e, wt e ∂τ)) *
          ∫ v, (kernelDegree M wt τ v - avgKernelDegree μ (kernelDegree M wt τ)) ^ 2 ∂μ ≤
      (∫ e, wt e ∂τ)⁻¹ *
        ∫ p : V × E, φ (kernelDegree M wt τ p.1) * M p.1 p.2 * wt p.2 ∂(μ.prod τ) := by
  have : IsFiniteMeasure μ := ⟨hμ_fin⟩
  set δ := kernelDegree M wt τ
  set δbar := avgKernelDegree μ δ
  set f : ℝ → ℝ := fun t ↦ t * φ t
  have hδ_int : Integrable δ μ := integrable_kernelDegree hMwt
  have hfδ_int : Integrable (fun v ↦ f (δ v)) μ := integrable_kernelDegree_mul_apply hφMwt
  have hδbar_mem : δbar ∈ Set.Icc m M₀ :=
    avgKernelDegree_mem_Icc hμ_pos hμ_fin hδ_int hδ_range
  have hsq_int : Integrable (fun v ↦ (δ v - δbar) ^ 2) μ :=
    integrable_sub_avg_sq hμ_fin hδ_int hδ_range hδbar_mem
  have h_pw : ∀ᵐ v ∂μ,
      f δbar + deriv f δbar * (δ v - δbar) + (α / 2) * (δ v - δbar) ^ 2 ≤ f (δ v) := by
    filter_upwards [hδ_range] with v hv
    exact hfC2.le_add_deriv_add_half_sq_of_second_deriv_ge isOpen_Ioi (convex_Icc m M₀)
      (fun _ hx ↦ hm_pos.trans_le hx.1) hf'' hv hδbar_mem
  have hsub_int : Integrable (fun v ↦ δ v - δbar) μ := hδ_int.sub (integrable_const _)
  have hlin_int : Integrable (fun v ↦ f δbar + deriv f δbar * (δ v - δbar)) μ :=
    (integrable_const _).add (hsub_int.const_mul _)
  have hlhs_int :
      Integrable (fun v ↦ f δbar + deriv f δbar * (δ v - δbar) + (α / 2) * (δ v - δbar) ^ 2) μ :=
    hlin_int.add (hsq_int.const_mul _)
  have h_int_sub := integral_sub_avgKernelDegree hμ_pos hμ_fin hδ_int
  have h_int_lhs :
      ∫ v, (f δbar + deriv f δbar * (δ v - δbar) + (α / 2) * (δ v - δbar) ^ 2) ∂μ =
        μ.real Set.univ * f δbar + (α / 2) * ∫ v, (δ v - δbar) ^ 2 ∂μ := by
    rw [integral_add hlin_int (hsq_int.const_mul _),
      integral_add (integrable_const _) (hsub_int.const_mul _),
      integral_const, smul_eq_mul, integral_const_mul, h_int_sub, mul_zero, add_zero,
      integral_const_mul]
  have h_int_le :
      μ.real Set.univ * f δbar + (α / 2) * ∫ v, (δ v - δbar) ^ 2 ∂μ ≤ ∫ v, f (δ v) ∂μ :=
    h_int_lhs ▸ integral_mono_ae hlhs_int hfδ_int h_pw
  have h_scaled := mul_le_mul_of_nonneg_left h_int_le (inv_nonneg.mpr hs.le)
  have hμ_ne : μ.real Set.univ ≠ 0 := (measureReal_univ_pos' hμ_pos hμ_fin).ne'
  have havg_eq := avgKernelDegree_eq hμ_pos hμ_fin hMwt hc
  have h_lhs_eq :
      (∫ e, wt e ∂τ)⁻¹ * (μ.real Set.univ * f δbar + (α / 2) * ∫ v, (δ v - δbar) ^ 2 ∂μ) =
        c * φ δbar + (α / (2 * ∫ e, wt e ∂τ)) * ∫ v, (δ v - δbar) ^ 2 ∂μ := by
    have h_first : (∫ e, wt e ∂τ)⁻¹ * (μ.real Set.univ * f δbar) = c * φ δbar := by
      dsimp only [f]
      have h_coeff : (∫ e, wt e ∂τ)⁻¹ * (μ.real Set.univ * δbar) = c := by
        rw [show δbar = c * (∫ e, wt e ∂τ) / μ.real Set.univ from havg_eq]
        field_simp [hμ_ne, hs.ne']
      calc
        (∫ e, wt e ∂τ)⁻¹ * (μ.real Set.univ * (δbar * φ δbar))
          = ((∫ e, wt e ∂τ)⁻¹ * (μ.real Set.univ * δbar)) * φ δbar := by ring
        _ = c * φ δbar := by rw [h_coeff]
    calc
      (∫ e, wt e ∂τ)⁻¹ * (μ.real Set.univ * f δbar + (α / 2) * ∫ v, (δ v - δbar) ^ 2 ∂μ)
        = (∫ e, wt e ∂τ)⁻¹ * (μ.real Set.univ * f δbar) +
            (∫ e, wt e ∂τ)⁻¹ * ((α / 2) * ∫ v, (δ v - δbar) ^ 2 ∂μ) := by ring
      _ = c * φ δbar + (α / (2 * ∫ e, wt e ∂τ)) * ∫ v, (δ v - δbar) ^ 2 ∂μ := by
          rw [h_first]; ring
  rw [h_lhs_eq, ← integral_prod_mul_kernelDegree hφMwt] at h_scaled
  exact h_scaled

/-- **Baseline equality characterization under uniform convexity**: under the hypotheses of
`Papers.arxiv_2603_06241.productKernel_uniformConvex_lower_bound` with `0 < α`, equality holds
in the baseline Jensen inequality `(*)` if and only if `kernelDegree M wt τ` is `μ`-a.e. constant
equal to `avgKernelDegree μ (kernelDegree M wt τ)`. -/
theorem productKernel_uniformConvex_baseline_eq_iff
    {V E : Type*} [MeasurableSpace V] [MeasurableSpace E]
    {μ : Measure V} {τ : Measure E} [SFinite τ]
    (M : V → E → ℝ) (wt : E → ℝ) (φ : ℝ → ℝ) (c m M₀ α : ℝ)
    (hμ_pos : 0 < μ Set.univ) (hμ_fin : μ Set.univ < ⊤)
    (hs : 0 < ∫ e, wt e ∂τ)
    (hMwt : Integrable (fun p : V × E ↦ M p.1 p.2 * wt p.2) (μ.prod τ))
    (hc : ∀ᵐ e ∂τ, ∫ v, M v e ∂μ = c)
    (hφMwt : Integrable
      (fun p : V × E ↦ φ (kernelDegree M wt τ p.1) * M p.1 p.2 * wt p.2) (μ.prod τ))
    (hfC2 : ContDiffOn ℝ 2 (fun t ↦ t * φ t) (Set.Ioi 0))
    (hm_pos : 0 < m)
    (hδ_range : ∀ᵐ v ∂μ, m ≤ kernelDegree M wt τ v ∧ kernelDegree M wt τ v ≤ M₀)
    (hα_pos : 0 < α)
    (hf'' : ∀ t ∈ Set.Icc m M₀, α ≤ deriv (deriv (fun t ↦ t * φ t)) t) :
    (∫ e, wt e ∂τ)⁻¹ *
          ∫ p : V × E, φ (kernelDegree M wt τ p.1) * M p.1 p.2 * wt p.2 ∂(μ.prod τ) =
        c * φ (avgKernelDegree μ (kernelDegree M wt τ)) ↔
      kernelDegree M wt τ =ᵐ[μ] Function.const V (avgKernelDegree μ (kernelDegree M wt τ)) := by
  have : IsFiniteMeasure μ := ⟨hμ_fin⟩
  set δ := kernelDegree M wt τ
  set δbar := avgKernelDegree μ δ
  constructor
  · intro heq
    have hlow := productKernel_uniformConvex_lower_bound M wt φ c m M₀ α hμ_pos hμ_fin hs hMwt hc
      hφMwt hfC2 hm_pos hδ_range hf''
    rw [heq] at hlow
    have h_gap_le : (α / (2 * ∫ e, wt e ∂τ)) * ∫ v, (δ v - δbar) ^ 2 ∂μ ≤ 0 := by linarith
    have hcoeff_pos : 0 < α / (2 * ∫ e, wt e ∂τ) := div_pos hα_pos (mul_pos zero_lt_two hs)
    have h_int_le : ∫ v, (δ v - δbar) ^ 2 ∂μ ≤ 0 :=
      nonpos_of_mul_nonpos_right h_gap_le hcoeff_pos
    have h_int_nn : 0 ≤ ∫ v, (δ v - δbar) ^ 2 ∂μ :=
      integral_nonneg_of_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    have h_int_zero : ∫ v, (δ v - δbar) ^ 2 ∂μ = 0 := le_antisymm h_int_le h_int_nn
    have hδ_int : Integrable δ μ := integrable_kernelDegree hMwt
    have hδbar_mem : δbar ∈ Set.Icc m M₀ :=
      avgKernelDegree_mem_Icc hμ_pos hμ_fin hδ_int hδ_range
    have hsq_int : Integrable (fun v ↦ (δ v - δbar) ^ 2) μ :=
      integrable_sub_avg_sq hμ_fin hδ_int hδ_range hδbar_mem
    have h_ae_sq :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _) hsq_int).mp
        h_int_zero
    filter_upwards [h_ae_sq] with v hv
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hv)
  · intro hconst
    have hcomp : (fun v ↦ δ v * φ (δ v)) =ᵐ[μ] fun _ ↦ δbar * φ δbar :=
      hconst.mono fun _ hv ↦ by simp only [hv, Function.const_apply]
    have hμ_ne : μ.real Set.univ ≠ 0 := (measureReal_univ_pos' hμ_pos hμ_fin).ne'
    have havg_eq := avgKernelDegree_eq hμ_pos hμ_fin hMwt hc
    rw [integral_prod_mul_kernelDegree hφMwt, integral_congr_ae hcomp, integral_const, smul_eq_mul]
    have h_coeff : (∫ e, wt e ∂τ)⁻¹ * (μ.real Set.univ * δbar) = c := by
      rw [show δbar = c * (∫ e, wt e ∂τ) / μ.real Set.univ from havg_eq]
      field_simp [hμ_ne, hs.ne']
    calc
      (∫ e, wt e ∂τ)⁻¹ * (μ.real Set.univ * (δbar * φ δbar))
        = ((∫ e, wt e ∂τ)⁻¹ * (μ.real Set.univ * δbar)) * φ δbar := by ring
      _ = c * φ δbar := by rw [h_coeff]

/-- Continuous intended-domain non-vacuity witness for
`Papers.arxiv_2603_06241.productKernel_uniformConvex_lower_bound` and
`Papers.arxiv_2603_06241.productKernel_uniformConvex_baseline_eq_iff`: on `([0, 1], volume)` with
`M v e = v + 1`, `wt e = 2 * e`, `φ t = t ^ 2` (`f(t) = t ^ 3`), `m = 1`, `M₀ = 2`, `α = 6`, and
`c = 3 / 2`, every hypothesis holds and the quantitative quadratic gap is strictly positive. -/
theorem productKernel_uniformConvex_nonvacuity_witness :
    let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let τ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let M : ℝ → ℝ → ℝ := fun v _ ↦ v + 1
    let wt : ℝ → ℝ := fun e ↦ 2 * e
    let φ : ℝ → ℝ := fun t ↦ t ^ 2
    let δ := kernelDegree M wt τ
    let δbar := avgKernelDegree μ δ
    (3 / 2 : ℝ) * φ δbar <
        (3 / 2 : ℝ) * φ δbar +
          ((6 : ℝ) / (2 * ∫ e, wt e ∂τ)) * ∫ v, (δ v - δbar) ^ 2 ∂μ ∧
      (3 / 2 : ℝ) * φ δbar +
          ((6 : ℝ) / (2 * ∫ e, wt e ∂τ)) * ∫ v, (δ v - δbar) ^ 2 ∂μ ≤
        (∫ e, wt e ∂τ)⁻¹ * ∫ p : ℝ × ℝ, φ (δ p.1) * M p.1 p.2 * wt p.2 ∂(μ.prod τ) := by
  intro μ τ M wt φ δ δbar
  have : IsFiniteMeasure τ := ⟨by simp [τ]⟩
  have hμ_pos : 0 < μ Set.univ := by simp [μ]
  have hμ_fin : μ Set.univ < ⊤ := by simp [μ]
  have hs_eq : ∫ e, wt e ∂τ = 1 := by
    rw [show ∫ e, wt e ∂τ = ∫ e in Set.Icc (0 : ℝ) 1, (2 * e) ∂volume by rfl]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hderiv : ∀ e ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * e) e :=
      fun e _ ↦ by simpa using hasDerivAt_pow 2 e
    have hint : IntervalIntegrable (fun e : ℝ ↦ 2 * e) volume 0 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    norm_num
  have hs : 0 < ∫ e, wt e ∂τ := by
    rw [hs_eq]
    norm_num
  have hM_col : ∫ v, (v + 1) ∂μ = 3 / 2 := by
    rw [show ∫ v, (v + 1) ∂μ = ∫ v in Set.Icc (0 : ℝ) 1, (v + 1) ∂volume by rfl]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2 + x) (v + 1) v := fun v _ ↦ by
      refine (((hasDerivAt_pow 2 v).div_const 2).add (hasDerivAt_id v)).congr_deriv ?_
      simp [mul_comm]
    have hint : IntervalIntegrable (fun v : ℝ ↦ v + 1) volume 0 1 :=
      (continuous_id.add continuous_const).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    norm_num
  have hc : ∀ᵐ e ∂τ, ∫ v, M v e ∂μ = 3 / 2 := Eventually.of_forall fun _ ↦ hM_col
  have hM_int : Integrable (fun v : ℝ ↦ v + 1) μ :=
    (continuous_id.add continuous_const).continuousOn.integrableOn_Icc
  have hwt_int : Integrable wt τ :=
    (continuous_const.mul continuous_id).continuousOn.integrableOn_Icc
  have hMwt : Integrable (fun p : ℝ × ℝ ↦ M p.1 p.2 * wt p.2) (μ.prod τ) :=
    hM_int.mul_prod hwt_int
  have hδ_eq : ∀ v : ℝ, δ v = v + 1 := fun v ↦ by
    dsimp only [δ]
    rw [kernelDegree_def]
    change ∫ e, (v + 1) * wt e ∂τ = v + 1
    rw [integral_const_mul, hs_eq, mul_one]
  have hδ_range : ∀ᵐ v ∂μ, (1 : ℝ) ≤ δ v ∧ δ v ≤ 2 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun v hv ↦ by
      rw [hδ_eq v]
      exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hφM_int : Integrable (fun v : ℝ ↦ φ (δ v) * (v + 1)) μ := by
    refine ContinuousOn.integrableOn_Icc ?_
    simp_rw [hδ_eq]
    fun_prop
  have hφMwt : Integrable
      (fun p : ℝ × ℝ ↦ φ (δ p.1) * M p.1 p.2 * wt p.2) (μ.prod τ) := by
    simpa [M, mul_assoc] using hφM_int.mul_prod hwt_int
  have hf_eq : (fun t : ℝ ↦ t * φ t) = fun t : ℝ ↦ t ^ 3 := by
    ext t
    dsimp only [φ]
    ring
  have hfC2 : ContDiffOn ℝ 2 (fun t ↦ t * φ t) (Set.Ioi 0) := by
    rw [hf_eq]
    exact (contDiff_id.pow 3).contDiffOn
  have hf'' : ∀ t ∈ Set.Icc (1 : ℝ) 2, (6 : ℝ) ≤ deriv (deriv (fun t ↦ t * φ t)) t := by
    intro t ht
    rw [hf_eq]
    have hd1 : deriv (fun x : ℝ ↦ x ^ 3) = fun x : ℝ ↦ 3 * x ^ 2 := by
      ext x
      simp
    have hd2 : deriv (fun x : ℝ ↦ 3 * x ^ 2) t = 6 * t := by
      have h : HasDerivAt (fun x : ℝ ↦ 3 * x ^ 2) (3 * (2 * t)) t := by
        simpa using ((hasDerivAt_pow 2 t).const_mul (3 : ℝ))
      linarith [h.deriv]
    rw [hd1, hd2]
    linarith [ht.1]
  have hlow := productKernel_uniformConvex_lower_bound M wt φ (3 / 2) 1 2 6
    hμ_pos hμ_fin hs hMwt hc hφMwt hfC2 zero_lt_one hδ_range hf''
  have hδ_int : Integrable δ μ := integrable_kernelDegree hMwt
  have hδbar_mem : δbar ∈ Set.Icc (1 : ℝ) 2 :=
    avgKernelDegree_mem_Icc hμ_pos hμ_fin hδ_int hδ_range
  have hsq_int : Integrable (fun v ↦ (δ v - δbar) ^ 2) μ :=
    integrable_sub_avg_sq hμ_fin hδ_int hδ_range hδbar_mem
  have hsq_pos : 0 < ∫ v, (δ v - δbar) ^ 2 ∂μ := by
    have hsq_nn : 0 ≤ ∫ v, (δ v - δbar) ^ 2 ∂μ :=
      integral_nonneg_of_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    refine lt_of_le_of_ne hsq_nn ?_
    intro hzero
    have h_ae_sq :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _) hsq_int).mp
        hzero.symm
    have hconst : ∀ᵐ v ∂μ, v + 1 = δbar := by
      filter_upwards [h_ae_sq] with v hv
      rw [← hδ_eq v]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hv)
    rw [ae_restrict_iff' measurableSet_Icc] at hconst
    have h_meas : volume {v : ℝ | (0 ≤ v ∧ v ≤ 1) ∧ v + 1 ≠ δbar} = 0 := by
      simpa only [ae_iff, not_imp, Set.mem_Icc] using hconst
    have h_compl : volume (Set.Icc (0 : ℝ) 1 \ {δbar - 1}) ≤ 0 := by
      refine (measure_mono fun v hv ↦ ?_).trans h_meas.le
      refine ⟨hv.1, fun heq_v ↦ hv.2 ?_⟩
      simp only [Set.mem_singleton_iff]
      linarith
    have h_pos : (0 : ENNReal) < volume (Set.Icc (0 : ℝ) 1 \ {δbar - 1}) := by
      rw [measure_sdiff_null (measure_singleton _)]
      simp
    exact absurd (le_antisymm h_compl bot_le) h_pos.ne'
  have hgap_pos : 0 < ((6 : ℝ) / (2 * ∫ e, wt e ∂τ)) * ∫ v, (δ v - δbar) ^ 2 ∂μ :=
    mul_pos (div_pos (by norm_num) (mul_pos zero_lt_two hs)) hsq_pos
  exact ⟨lt_add_of_pos_right _ hgap_pos, hlow⟩

end UniformConvexStability

section ConcaveReversal

/-- **Concave reversal of the product-measure kernel Jensen inequality**: replacing convexity of
`t ↦ t * φ t` on `I` by `ConcaveOn ℝ I (fun t ↦ t * φ t)` reverses the inequality of
`Papers.arxiv_2603_06241.productKernel_jensen_ineq`. -/
theorem productKernel_concave_ineq {V E : Type*} [MeasurableSpace V] [MeasurableSpace E]
    {μ : Measure V} {τ : Measure E} [SFinite τ]
    (M : V → E → ℝ) (wt : E → ℝ) (I : Set ℝ) (φ : ℝ → ℝ) (c : ℝ)
    (hμ_pos : 0 < μ Set.univ) (hμ_fin : μ Set.univ < ⊤)
    (hs : 0 < ∫ e, wt e ∂τ)
    (hMwt : Integrable (fun p : V × E ↦ M p.1 p.2 * wt p.2) (μ.prod τ))
    (hc : ∀ᵐ e ∂τ, ∫ v, M v e ∂μ = c)
    (hδI : ∀ᵐ v ∂μ, kernelDegree M wt τ v ∈ I)
    (hφMwt : Integrable
      (fun p : V × E ↦ φ (kernelDegree M wt τ p.1) * M p.1 p.2 * wt p.2) (μ.prod τ))
    (hf : ConcaveOn ℝ I (fun t ↦ t * φ t)) :
    (∫ e, wt e ∂τ)⁻¹ *
        ∫ p : V × E, φ (kernelDegree M wt τ p.1) * M p.1 p.2 * wt p.2 ∂(μ.prod τ) ≤
      c * φ (avgKernelDegree μ (kernelDegree M wt τ)) := by
  have hφMwt_neg : Integrable
      (fun p : V × E ↦ (-φ) (kernelDegree M wt τ p.1) * M p.1 p.2 * wt p.2) (μ.prod τ) := by
    simpa only [Pi.neg_def, Pi.neg_apply, neg_mul] using hφMwt.neg
  have hf_neg : ConvexOn ℝ I (fun t ↦ t * (-φ) t) := by
    exact (hf.neg).congr (fun t _ ↦ by simp [mul_neg])
  have hjen := productKernel_jensen_ineq M wt I (-φ) c hμ_pos hμ_fin hs hMwt hc hδI
    hφMwt_neg hf_neg
  have h_int_neg :
      ∫ p : V × E, (-φ) (kernelDegree M wt τ p.1) * M p.1 p.2 * wt p.2 ∂(μ.prod τ) =
        -∫ p : V × E, φ (kernelDegree M wt τ p.1) * M p.1 p.2 * wt p.2 ∂(μ.prod τ) := by
    simp_rw [Pi.neg_apply, neg_mul, integral_neg]
  rw [h_int_neg, Pi.neg_apply, mul_neg, mul_neg, neg_le_neg_iff] at hjen
  exact hjen

/-- **Strict-concavity equality characterization** for
`Papers.arxiv_2603_06241.productKernel_concave_ineq`: when `t ↦ t * φ t` is strictly concave on
`I`, equality holds if and only if `kernelDegree M wt τ` is `μ`-a.e. constant equal to
`avgKernelDegree μ (kernelDegree M wt τ)`. -/
theorem productKernel_strictConcave_eq_iff {V E : Type*} [MeasurableSpace V] [MeasurableSpace E]
    {μ : Measure V} {τ : Measure E} [SFinite τ]
    (M : V → E → ℝ) (wt : E → ℝ) (I : Set ℝ) (φ : ℝ → ℝ) (c : ℝ)
    (hμ_pos : 0 < μ Set.univ) (hμ_fin : μ Set.univ < ⊤)
    (hs : 0 < ∫ e, wt e ∂τ)
    (hMwt : Integrable (fun p : V × E ↦ M p.1 p.2 * wt p.2) (μ.prod τ))
    (hc : ∀ᵐ e ∂τ, ∫ v, M v e ∂μ = c)
    (hδI : ∀ᵐ v ∂μ, kernelDegree M wt τ v ∈ I)
    (hφMwt : Integrable
      (fun p : V × E ↦ φ (kernelDegree M wt τ p.1) * M p.1 p.2 * wt p.2) (μ.prod τ))
    (hf : StrictConcaveOn ℝ I (fun t ↦ t * φ t)) :
    (∫ e, wt e ∂τ)⁻¹ *
          ∫ p : V × E, φ (kernelDegree M wt τ p.1) * M p.1 p.2 * wt p.2 ∂(μ.prod τ) =
        c * φ (avgKernelDegree μ (kernelDegree M wt τ)) ↔
      kernelDegree M wt τ =ᵐ[μ] Function.const V (avgKernelDegree μ (kernelDegree M wt τ)) := by
  have hφMwt_neg : Integrable
      (fun p : V × E ↦ (-φ) (kernelDegree M wt τ p.1) * M p.1 p.2 * wt p.2) (μ.prod τ) := by
    simpa only [Pi.neg_def, Pi.neg_apply, neg_mul] using hφMwt.neg
  have hf_neg : StrictConvexOn ℝ I (fun t ↦ t * (-φ) t) := by
    exact (hf.neg).congr (fun t _ ↦ by simp [mul_neg])
  have heq := productKernel_jensen_eq_iff M wt I (-φ) c hμ_pos hμ_fin hs hMwt hc hδI
    hφMwt_neg hf_neg
  have h_int_neg :
      ∫ p : V × E, (-φ) (kernelDegree M wt τ p.1) * M p.1 p.2 * wt p.2 ∂(μ.prod τ) =
        -∫ p : V × E, φ (kernelDegree M wt τ p.1) * M p.1 p.2 * wt p.2 ∂(μ.prod τ) := by
    simp_rw [Pi.neg_apply, neg_mul, integral_neg]
  rw [h_int_neg, Pi.neg_apply, mul_neg, mul_neg, neg_inj] at heq
  exact heq

/-- Specialization of `Papers.arxiv_2603_06241.productKernel_concave_ineq` to the positive ray
`(0, ∞)` when `0 < kernelDegree M wt τ v` holds `μ`-a.e. -/
theorem productKernel_concave_Ioi_ineq {V E : Type*} [MeasurableSpace V] [MeasurableSpace E]
    {μ : Measure V} {τ : Measure E} [SFinite τ]
    (M : V → E → ℝ) (wt : E → ℝ) (φ : ℝ → ℝ) (c : ℝ)
    (hμ_pos : 0 < μ Set.univ) (hμ_fin : μ Set.univ < ⊤)
    (hs : 0 < ∫ e, wt e ∂τ)
    (hMwt : Integrable (fun p : V × E ↦ M p.1 p.2 * wt p.2) (μ.prod τ))
    (hc : ∀ᵐ e ∂τ, ∫ v, M v e ∂μ = c)
    (hδ_pos : ∀ᵐ v ∂μ, 0 < kernelDegree M wt τ v)
    (hφMwt : Integrable
      (fun p : V × E ↦ φ (kernelDegree M wt τ p.1) * M p.1 p.2 * wt p.2) (μ.prod τ))
    (hf : ConcaveOn ℝ (Set.Ioi 0) (fun t ↦ t * φ t)) :
    (∫ e, wt e ∂τ)⁻¹ *
        ∫ p : V × E, φ (kernelDegree M wt τ p.1) * M p.1 p.2 * wt p.2 ∂(μ.prod τ) ≤
      c * φ (avgKernelDegree μ (kernelDegree M wt τ)) :=
  productKernel_concave_ineq M wt (Set.Ioi 0) φ c hμ_pos hμ_fin hs hMwt hc hδ_pos hφMwt hf

/-- Specialization of `Papers.arxiv_2603_06241.productKernel_strictConcave_eq_iff` to the positive
ray `(0, ∞)` when `0 < kernelDegree M wt τ v` holds `μ`-a.e. -/
theorem productKernel_strictConcave_Ioi_eq_iff {V E : Type*}
    [MeasurableSpace V] [MeasurableSpace E]
    {μ : Measure V} {τ : Measure E} [SFinite τ]
    (M : V → E → ℝ) (wt : E → ℝ) (φ : ℝ → ℝ) (c : ℝ)
    (hμ_pos : 0 < μ Set.univ) (hμ_fin : μ Set.univ < ⊤)
    (hs : 0 < ∫ e, wt e ∂τ)
    (hMwt : Integrable (fun p : V × E ↦ M p.1 p.2 * wt p.2) (μ.prod τ))
    (hc : ∀ᵐ e ∂τ, ∫ v, M v e ∂μ = c)
    (hδ_pos : ∀ᵐ v ∂μ, 0 < kernelDegree M wt τ v)
    (hφMwt : Integrable
      (fun p : V × E ↦ φ (kernelDegree M wt τ p.1) * M p.1 p.2 * wt p.2) (μ.prod τ))
    (hf : StrictConcaveOn ℝ (Set.Ioi 0) (fun t ↦ t * φ t)) :
    (∫ e, wt e ∂τ)⁻¹ *
          ∫ p : V × E, φ (kernelDegree M wt τ p.1) * M p.1 p.2 * wt p.2 ∂(μ.prod τ) =
        c * φ (avgKernelDegree μ (kernelDegree M wt τ)) ↔
      kernelDegree M wt τ =ᵐ[μ] Function.const V (avgKernelDegree μ (kernelDegree M wt τ)) :=
  productKernel_strictConcave_eq_iff M wt (Set.Ioi 0) φ c hμ_pos hμ_fin hs hMwt hc hδ_pos hφMwt hf

end ConcaveReversal

section VariationalExtremality

/-- The variational reconstruction functional `s⁻¹ * ∫ v, d v * φ (d v) ∂μ` associated with
measure `μ : Measure V`, scale `s : ℝ`, and generating profile `t ↦ t * φ t`. -/
noncomputable def reconstructionFunctional {V : Type*} [MeasurableSpace V]
    (μ : Measure V) (s : ℝ) (φ : ℝ → ℝ) (d : V → ℝ) : ℝ :=
  s⁻¹ * ∫ v, d v * φ (d v) ∂μ

/-- Definitional unfolding of `Papers.arxiv_2603_06241.reconstructionFunctional`. -/
theorem reconstructionFunctional_def {V : Type*} [MeasurableSpace V]
    (μ : Measure V) (s : ℝ) (φ : ℝ → ℝ) (d : V → ℝ) :
    reconstructionFunctional μ s φ d = s⁻¹ * ∫ v, d v * φ (d v) ∂μ := rfl

@[simp]
theorem reconstructionFunctional_zero {V : Type*} [MeasurableSpace V]
    (μ : Measure V) (s : ℝ) (φ : ℝ → ℝ) :
    reconstructionFunctional μ s φ (0 : V → ℝ) = 0 := by
  simp [reconstructionFunctional_def]

@[simp]
theorem reconstructionFunctional_zero_measure {V : Type*} [MeasurableSpace V]
    (s : ℝ) (φ : ℝ → ℝ) (d : V → ℝ) :
    reconstructionFunctional (0 : Measure V) s φ d = 0 := by
  simp [reconstructionFunctional_def]

@[simp]
theorem reconstructionFunctional_zero_scale {V : Type*} [MeasurableSpace V]
    (μ : Measure V) (φ : ℝ → ℝ) (d : V → ℝ) :
    reconstructionFunctional μ 0 φ d = 0 := by
  simp [reconstructionFunctional_def]

@[simp]
theorem reconstructionFunctional_const {V : Type*} [MeasurableSpace V]
    (μ : Measure V) (s : ℝ) (φ : ℝ → ℝ) (a : ℝ) :
    reconstructionFunctional μ s φ (Function.const V a) =
      s⁻¹ * (μ.real Set.univ * (a * φ a)) := by
  simp [reconstructionFunctional_def, smul_eq_mul]

theorem reconstructionFunctional_congr_ae {V : Type*} [MeasurableSpace V]
    {μ : Measure V} (s : ℝ) (φ : ℝ → ℝ) {d₁ d₂ : V → ℝ} (hd : d₁ =ᵐ[μ] d₂) :
    reconstructionFunctional μ s φ d₁ = reconstructionFunctional μ s φ d₂ := by
  rw [reconstructionFunctional_def, reconstructionFunctional_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hd] with v hv
  rw [hv]

/-- Identity equating `Papers.arxiv_2603_06241.reconstructionFunctional` at `kernelDegree M wt τ`
with the normalized product interaction integral over `(V × E, μ.prod τ)`. -/
theorem reconstructionFunctional_kernelDegree_eq
    {V E : Type*} [MeasurableSpace V] [MeasurableSpace E]
    {μ : Measure V} {τ : Measure E} [SFinite μ] [SFinite τ]
    (M : V → E → ℝ) (wt : E → ℝ) (φ : ℝ → ℝ)
    (hφMwt : Integrable
      (fun p : V × E ↦ φ (kernelDegree M wt τ p.1) * M p.1 p.2 * wt p.2) (μ.prod τ)) :
    reconstructionFunctional μ (∫ e, wt e ∂τ) φ (kernelDegree M wt τ) =
      (∫ e, wt e ∂τ)⁻¹ *
        ∫ p : V × E, φ (kernelDegree M wt τ p.1) * M p.1 p.2 * wt p.2 ∂(μ.prod τ) := by
  rw [reconstructionFunctional_def, ← integral_prod_mul_kernelDegree hφMwt]

private lemma average_eq_const_mean_of_mass {V : Type*} [MeasurableSpace V] {μ : Measure V}
    (s c : ℝ) {d : V → ℝ} (hd_mass : ∫ v, d v ∂μ = c * s) :
    ⨍ v, d v ∂μ = c * s / μ.real Set.univ := by
  rw [average_eq, smul_eq_mul, hd_mass, div_eq_inv_mul]

private lemma reconstructionFunctional_const_eq_scaled {V : Type*} [MeasurableSpace V]
    {μ : Measure V} (s c : ℝ) (φ : ℝ → ℝ) {d : V → ℝ}
    (hd_mass : ∫ v, d v ∂μ = c * s) :
    reconstructionFunctional μ s φ (Function.const V (c * s / μ.real Set.univ)) =
      (μ.real Set.univ / s) * ((⨍ v, d v ∂μ) * φ (⨍ v, d v ∂μ)) := by
  rw [reconstructionFunctional_const, average_eq_const_mean_of_mass s c hd_mass]
  ring

private lemma reconstructionFunctional_eq_scaled_average {V : Type*} [MeasurableSpace V]
    {μ : Measure V} (s : ℝ) (φ : ℝ → ℝ) (d : V → ℝ)
    (hμ_pos : 0 < μ Set.univ) (hμ_fin : μ Set.univ < ⊤) :
    reconstructionFunctional μ s φ d =
      (μ.real Set.univ / s) * ⨍ v, d v * φ (d v) ∂μ := by
  have hμ_ne : μ.real Set.univ ≠ 0 := (measureReal_univ_pos' hμ_pos hμ_fin).ne'
  rw [reconstructionFunctional_def, average_eq, smul_eq_mul]
  field_simp [hμ_ne]

/-- **Variational minimization**: when `t ↦ t * φ t` is convex on `I`, among all admissible
functions `d : V → ℝ` taking values `μ`-a.e. in `I` with fixed total mass `∫ v, d v ∂μ = c * s`,
the constant profile `c * s / μ.real Set.univ` minimizes
`Papers.arxiv_2603_06241.reconstructionFunctional`. -/
theorem reconstructionFunctional_min_le {V : Type*} [MeasurableSpace V]
    {μ : Measure V} (s : ℝ) (I : Set ℝ) (φ : ℝ → ℝ) (c : ℝ) (d : V → ℝ)
    (hμ_pos : 0 < μ Set.univ) (hμ_fin : μ Set.univ < ⊤)
    (hs : 0 < s)
    (hf : ConvexOn ℝ I (fun t ↦ t * φ t))
    (hdI : ∀ᵐ v ∂μ, d v ∈ I)
    (hd_int : Integrable d μ)
    (hfd_int : Integrable (fun v ↦ d v * φ (d v)) μ)
    (hd_mass : ∫ v, d v ∂μ = c * s) :
    reconstructionFunctional μ s φ (Function.const V (c * s / μ.real Set.univ)) ≤
      reconstructionFunctional μ s φ d := by
  have : IsFiniteMeasure μ := ⟨hμ_fin⟩
  have : NeZero μ := ⟨fun h ↦ hμ_pos.ne' (by simp [h])⟩
  have h_scale_nn : 0 ≤ μ.real Set.univ / s :=
    (div_pos (measureReal_univ_pos' hμ_pos hμ_fin) hs).le
  have hjen := hf.map_average_le_real hdI hd_int hfd_int
  rw [reconstructionFunctional_const_eq_scaled s c φ hd_mass,
    reconstructionFunctional_eq_scaled_average s φ d hμ_pos hμ_fin]
  exact mul_le_mul_of_nonneg_left hjen h_scale_nn

/-- **Variational extremality characterization**: when `t ↦ t * φ t` is strictly convex on `I`, an
admissible function `d : V → ℝ` with total mass `∫ v, d v ∂μ = c * s` attains the global minimum
of `Papers.arxiv_2603_06241.reconstructionFunctional` if and only if `d` is `μ`-a.e. constant
equal to `c * s / μ.real Set.univ`. -/
theorem reconstructionFunctional_eq_min_iff {V : Type*} [MeasurableSpace V]
    {μ : Measure V} (s : ℝ) (I : Set ℝ) (φ : ℝ → ℝ) (c : ℝ) (d : V → ℝ)
    (hμ_pos : 0 < μ Set.univ) (hμ_fin : μ Set.univ < ⊤)
    (hs : 0 < s)
    (hf : StrictConvexOn ℝ I (fun t ↦ t * φ t))
    (hdI : ∀ᵐ v ∂μ, d v ∈ I)
    (hd_int : Integrable d μ)
    (hfd_int : Integrable (fun v ↦ d v * φ (d v)) μ)
    (hd_mass : ∫ v, d v ∂μ = c * s) :
    reconstructionFunctional μ s φ d =
        reconstructionFunctional μ s φ (Function.const V (c * s / μ.real Set.univ)) ↔
      d =ᵐ[μ] Function.const V (c * s / μ.real Set.univ) := by
  have : IsFiniteMeasure μ := ⟨hμ_fin⟩
  have : NeZero μ := ⟨fun h ↦ hμ_pos.ne' (by simp [h])⟩
  have h_scale_ne : μ.real Set.univ / s ≠ 0 :=
    (div_pos (measureReal_univ_pos' hμ_pos hμ_fin) hs).ne'
  rw [reconstructionFunctional_eq_scaled_average s φ d hμ_pos hμ_fin,
    reconstructionFunctional_const_eq_scaled s c φ hd_mass,
    mul_right_inj' h_scale_ne, ← average_eq_const_mean_of_mass s c hd_mass]
  exact hf.map_average_eq_iff_real hdI hd_int hfd_int

/-- **Global variational minimum characterization**: when `t ↦ t * φ t` is strictly convex on
`I`, an admissible function `d : V → ℝ` with total mass `∫ v, d v ∂μ = c * s` is a global
minimizer of `Papers.arxiv_2603_06241.reconstructionFunctional` over all admissible competitors
`d'` with the same total mass if and only if `d` is `μ`-a.e. constant equal to
`c * s / μ.real Set.univ`. -/
theorem reconstructionFunctional_isGlobalMin_iff {V : Type*} [MeasurableSpace V]
    {μ : Measure V} (s : ℝ) (I : Set ℝ) (φ : ℝ → ℝ) (c : ℝ) (d : V → ℝ)
    (hμ_pos : 0 < μ Set.univ) (hμ_fin : μ Set.univ < ⊤)
    (hs : 0 < s)
    (hf : StrictConvexOn ℝ I (fun t ↦ t * φ t))
    (hdI : ∀ᵐ v ∂μ, d v ∈ I)
    (hd_int : Integrable d μ)
    (hfd_int : Integrable (fun v ↦ d v * φ (d v)) μ)
    (hd_mass : ∫ v, d v ∂μ = c * s) :
    (∀ d' : V → ℝ, (∀ᵐ v ∂μ, d' v ∈ I) → Integrable d' μ →
        Integrable (fun v ↦ d' v * φ (d' v)) μ → ∫ v, d' v ∂μ = c * s →
        reconstructionFunctional μ s φ d ≤ reconstructionFunctional μ s φ d') ↔
      d =ᵐ[μ] Function.const V (c * s / μ.real Set.univ) := by
  have : IsFiniteMeasure μ := ⟨hμ_fin⟩
  have : NeZero μ := ⟨fun h ↦ hμ_pos.ne' (by simp [h])⟩
  constructor
  · intro hmin
    let d' : V → ℝ := Function.const V (c * s / μ.real Set.univ)
    have hmean_mem : c * s / μ.real Set.univ ∈ I := by
      rw [← average_eq_const_mean_of_mass s c hd_mass]
      exact hf.1.average_mem_real hdI hd_int
    have hd'I : ∀ᵐ v ∂μ, d' v ∈ I := Eventually.of_forall fun _ ↦ hmean_mem
    have hd'_int : Integrable d' μ := integrable_const _
    have hfd'_int : Integrable (fun v ↦ d' v * φ (d' v)) μ := by
      dsimp only [d', Function.const_apply]
      exact integrable_const _
    have hμ_ne : μ.real Set.univ ≠ 0 := (measureReal_univ_pos' hμ_pos hμ_fin).ne'
    have hd'_mass : ∫ v, d' v ∂μ = c * s := by
      dsimp only [d', Function.const_apply]
      rw [integral_const, smul_eq_mul, mul_comm, div_mul_cancel₀ _ hμ_ne]
    have hle : reconstructionFunctional μ s φ d ≤ reconstructionFunctional μ s φ d' :=
      hmin d' hd'I hd'_int hfd'_int hd'_mass
    have hge : reconstructionFunctional μ s φ d' ≤ reconstructionFunctional μ s φ d :=
      reconstructionFunctional_min_le s I φ c d hμ_pos hμ_fin hs hf.convexOn hdI hd_int hfd_int
        hd_mass
    exact (reconstructionFunctional_eq_min_iff s I φ c d hμ_pos hμ_fin hs hf hdI hd_int hfd_int
      hd_mass).mp (le_antisymm hle hge)
  · intro hconst d' hd'I hd'_int hfd'_int hd'_mass
    rw [reconstructionFunctional_congr_ae s φ hconst]
    exact reconstructionFunctional_min_le s I φ c d' hμ_pos hμ_fin hs hf.convexOn hd'I hd'_int
      hfd'_int hd'_mass

private lemma integral_kernelDegree_eq_mul {V E : Type*} [MeasurableSpace V] [MeasurableSpace E]
    {μ : Measure V} {τ : Measure E} [SFinite τ]
    {M : V → E → ℝ} {wt : E → ℝ} {c : ℝ}
    (hμ_pos : 0 < μ Set.univ) (hμ_fin : μ Set.univ < ⊤)
    (hMwt : Integrable (fun p : V × E ↦ M p.1 p.2 * wt p.2) (μ.prod τ))
    (hc : ∀ᵐ e ∂τ, ∫ v, M v e ∂μ = c) :
    ∫ v, kernelDegree M wt τ v ∂μ = c * ∫ e, wt e ∂τ := by
  have hμ_ne : μ.real Set.univ ≠ 0 := (measureReal_univ_pos' hμ_pos hμ_fin).ne'
  have havg := avgKernelDegree_eq hμ_pos hμ_fin hMwt hc
  rw [avgKernelDegree_def] at havg
  calc
    ∫ v, kernelDegree M wt τ v ∂μ
      = μ.real Set.univ * ((μ.real Set.univ)⁻¹ * ∫ v, kernelDegree M wt τ v ∂μ) := by
          field_simp [hμ_ne]
    _ = μ.real Set.univ * (c * (∫ e, wt e ∂τ) / μ.real Set.univ) := by rw [havg]
    _ = c * ∫ e, wt e ∂τ := by field_simp [hμ_ne]

/-- Kernel-degree specialization of
`Papers.arxiv_2603_06241.reconstructionFunctional_min_le`: under the hypotheses of the
product-measure kernel Jensen inequality, `kernelDegree M wt τ` has reconstruction functional
value at least that of the constant mean-degree profile `avgKernelDegree μ (kernelDegree M wt τ)`.
-/
theorem reconstructionFunctional_kernelDegree_min_le
    {V E : Type*} [MeasurableSpace V] [MeasurableSpace E]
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
    reconstructionFunctional μ (∫ e, wt e ∂τ) φ
        (Function.const V (avgKernelDegree μ (kernelDegree M wt τ))) ≤
      reconstructionFunctional μ (∫ e, wt e ∂τ) φ (kernelDegree M wt τ) := by
  rw [avgKernelDegree_eq hμ_pos hμ_fin hMwt hc]
  exact reconstructionFunctional_min_le (∫ e, wt e ∂τ) I φ c (kernelDegree M wt τ)
    hμ_pos hμ_fin hs hf hδI (integrable_kernelDegree hMwt)
    (integrable_kernelDegree_mul_apply hφMwt) (integral_kernelDegree_eq_mul hμ_pos hμ_fin hMwt hc)

/-- Kernel-degree specialization of
`Papers.arxiv_2603_06241.reconstructionFunctional_eq_min_iff`: under strict convexity of
`t ↦ t * φ t` on `I`, `kernelDegree M wt τ` achieves the minimum of
`Papers.arxiv_2603_06241.reconstructionFunctional` if and only if it is `μ`-a.e. constant equal
to `avgKernelDegree μ (kernelDegree M wt τ)`. -/
theorem reconstructionFunctional_kernelDegree_eq_min_iff
    {V E : Type*} [MeasurableSpace V] [MeasurableSpace E]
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
    reconstructionFunctional μ (∫ e, wt e ∂τ) φ (kernelDegree M wt τ) =
        reconstructionFunctional μ (∫ e, wt e ∂τ) φ
          (Function.const V (avgKernelDegree μ (kernelDegree M wt τ))) ↔
      kernelDegree M wt τ =ᵐ[μ] Function.const V (avgKernelDegree μ (kernelDegree M wt τ)) := by
  rw [avgKernelDegree_eq hμ_pos hμ_fin hMwt hc]
  exact reconstructionFunctional_eq_min_iff (∫ e, wt e ∂τ) I φ c (kernelDegree M wt τ)
    hμ_pos hμ_fin hs hf hδI (integrable_kernelDegree hMwt)
    (integrable_kernelDegree_mul_apply hφMwt) (integral_kernelDegree_eq_mul hμ_pos hμ_fin hMwt hc)

/-- Kernel-degree specialization of
`Papers.arxiv_2603_06241.reconstructionFunctional_isGlobalMin_iff`: under strict convexity of
`t ↦ t * φ t` on `I`, `kernelDegree M wt τ` minimizes
`Papers.arxiv_2603_06241.reconstructionFunctional` globally over all admissible profiles `d'`
with total mass `c * ∫ e, wt e ∂τ` if and only if it is `μ`-a.e. constant equal to
`avgKernelDegree μ (kernelDegree M wt τ)`. -/
theorem reconstructionFunctional_kernelDegree_isGlobalMin_iff
    {V E : Type*} [MeasurableSpace V] [MeasurableSpace E]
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
    (∀ d' : V → ℝ, (∀ᵐ v ∂μ, d' v ∈ I) → Integrable d' μ →
        Integrable (fun v ↦ d' v * φ (d' v)) μ → ∫ v, d' v ∂μ = c * ∫ e, wt e ∂τ →
        reconstructionFunctional μ (∫ e, wt e ∂τ) φ (kernelDegree M wt τ) ≤
          reconstructionFunctional μ (∫ e, wt e ∂τ) φ d') ↔
      kernelDegree M wt τ =ᵐ[μ] Function.const V (avgKernelDegree μ (kernelDegree M wt τ)) := by
  rw [avgKernelDegree_eq hμ_pos hμ_fin hMwt hc]
  exact reconstructionFunctional_isGlobalMin_iff (∫ e, wt e ∂τ) I φ c (kernelDegree M wt τ)
    hμ_pos hμ_fin hs hf hδI (integrable_kernelDegree hMwt)
    (integrable_kernelDegree_mul_apply hφMwt) (integral_kernelDegree_eq_mul hμ_pos hμ_fin hMwt hc)

end VariationalExtremality

end Papers.arxiv_2603_06241
