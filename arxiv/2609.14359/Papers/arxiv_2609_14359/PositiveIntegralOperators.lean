module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shankhadeep Mondal, P. D. Johnson, R. N.
   Mohapatra, David Guinovart, "Jensen-type inequalities on pairs of measure spaces and their
   applications", arXiv:2609.14359, https://arxiv.org/abs/2609.14359. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2609_14359.MeasureSpaceJensen

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Positive Integral Operators and Doubly Stochastic Kernels

This module formalizes Section 2.1 of Shankhadeep Mondal, P. D. Johnson, R. N. Mohapatra, and
David Guinovart, *Jensen-type inequalities on pairs of measure spaces and their applications*
(`arXiv:2609.14359`):

1. **Kernel normalization and doubly stochastic kernels**: `integralOp`, `IsColumnNormalized`,
   `IsRowNormalized`, and `IsDoublyStochasticKernel`.
2. **Two-sided $L^p$-estimates and equality criteria for doubly stochastic operators**:
   `doublyStochastic_eLpNorm_le`, `doublyStochastic_eLpNorm_top_le`,
   `doublyStochastic_lower_bound`, `doublyStochastic_lower_bound_eq_iff`, and
   `doublyStochastic_prob_norm_bounds`.
3. **$L^2$ adjoint identity and Loewner lower bound for mass-preserving operators**:
   `constOneLp`, `integralOp_adjoint_one_eq_one`, `integralOp_l2_norm_sq_ge`, and
   `integralOp_adjoint_comp_self_ge_rankOne`.

## Main declarations

* `Papers.arxiv_2609_14359.integralOp`,
  `Papers.arxiv_2609_14359.IsColumnNormalized`,
  `Papers.arxiv_2609_14359.IsRowNormalized`,
  `Papers.arxiv_2609_14359.IsDoublyStochasticKernel`
* `Papers.arxiv_2609_14359.doublyStochastic_eLpNorm_le`,
  `Papers.arxiv_2609_14359.doublyStochastic_eLpNorm_top_le`
* `Papers.arxiv_2609_14359.doublyStochastic_lower_bound`,
  `Papers.arxiv_2609_14359.doublyStochastic_lower_bound_eq_iff`,
  `Papers.arxiv_2609_14359.doublyStochastic_prob_norm_bounds`
* `Papers.arxiv_2609_14359.constOneLp`,
  `Papers.arxiv_2609_14359.integralOp_adjoint_one_eq_one`,
  `Papers.arxiv_2609_14359.integralOp_l2_norm_sq_ge`,
  `Papers.arxiv_2609_14359.integralOp_adjoint_comp_self_ge_rankOne`

## Source correspondence (`jensen.tex`, `arXiv:2609.14359`)

* `\label{2.1}`, `\label{2.2}`: `integralOp`, `IsColumnNormalized`, `IsRowNormalized`,
  `IsDoublyStochasticKernel`.
* `\label{thm:doubly-stochastic}`: `doublyStochastic_eLpNorm_le`,
  `doublyStochastic_eLpNorm_top_le`, `doublyStochastic_lower_bound`,
  `doublyStochastic_lower_bound_eq_iff`.
* Remark 2.2 (`jensen.tex:283-289`): `doublyStochastic_prob_norm_bounds`.
* `\label{prop:TstarT}`: `constOneLp`, `integralOp_adjoint_one_eq_one`,
  `integralOp_l2_norm_sq_ge`, `integralOp_adjoint_comp_self_ge_rankOne`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2609_14359

public section

noncomputable section

open MeasureTheory Filter Function Set
open scoped ENNReal InnerProductSpace

/-! ### Section 2.1A: Positive integral operators and doubly stochastic kernels -/

section Definitions

variable {V E : Type*} [MeasurableSpace V] [MeasurableSpace E]

/-- Integral operator `(T g)(v) = ∫ e, K v e * g e ∂τ` induced by a kernel `K : V → E → ℝ`. -/
@[expose] def integralOp (K : V → E → ℝ) (τ : Measure E) (g : E → ℝ) (v : V) : ℝ :=
  ∫ e, K v e * g e ∂τ

/-- Column-normalization condition `(1)`: `∫ v, K v e ∂μ = 1` for `τ`-a.e. `e`. -/
@[expose] def IsColumnNormalized (K : V → E → ℝ) (μ : Measure V) (τ : Measure E) : Prop :=
  ∀ᵐ e ∂τ, ∫ v, K v e ∂μ = 1

/-- Row-normalization condition `(2)`: `∫ e, K v e ∂τ = 1` for `μ`-a.e. `v`. -/
@[expose] def IsRowNormalized (K : V → E → ℝ) (μ : Measure V) (τ : Measure E) : Prop :=
  ∀ᵐ v ∂μ, ∫ e, K v e ∂τ = 1

/-- A kernel `K : V → E → ℝ` is doubly stochastic with respect to `(μ, τ)` when `K` is jointly
measurable, pointwise nonnegative, column-normalized, and row-normalized. -/
@[expose] def IsDoublyStochasticKernel (K : V → E → ℝ) (μ : Measure V) (τ : Measure E) : Prop :=
  Measurable (Function.uncurry K) ∧ (∀ v e, 0 ≤ K v e) ∧
    IsColumnNormalized K μ τ ∧ IsRowNormalized K μ τ

omit [MeasurableSpace V] in
lemma integralOp_def (K : V → E → ℝ) (τ : Measure E) :
    integralOp K τ = fun g v ↦ ∫ e, K v e * g e ∂τ :=
  rfl

omit [MeasurableSpace V] in
@[simp] lemma integralOp_apply (K : V → E → ℝ) (τ : Measure E) (g : E → ℝ) (v : V) :
    integralOp K τ g v = ∫ e, K v e * g e ∂τ :=
  rfl

omit [MeasurableSpace V] in
lemma integralOp_eq_generalizedDegree (K : V → E → ℝ) (τ : Measure E) (g : E → ℝ) :
    integralOp K τ g = generalizedDegree K g τ :=
  rfl

@[simp] lemma isColumnNormalized_iff (K : V → E → ℝ) (μ : Measure V) (τ : Measure E) :
    IsColumnNormalized K μ τ ↔ ∀ᵐ e ∂τ, ∫ v, K v e ∂μ = 1 :=
  Iff.rfl

@[simp] lemma isRowNormalized_iff (K : V → E → ℝ) (μ : Measure V) (τ : Measure E) :
    IsRowNormalized K μ τ ↔ ∀ᵐ v ∂μ, ∫ e, K v e ∂τ = 1 :=
  Iff.rfl

@[simp] lemma isDoublyStochasticKernel_iff (K : V → E → ℝ) (μ : Measure V) (τ : Measure E) :
    IsDoublyStochasticKernel K μ τ ↔
      Measurable (Function.uncurry K) ∧ (∀ v e, 0 ≤ K v e) ∧
        IsColumnNormalized K μ τ ∧ IsRowNormalized K μ τ :=
  Iff.rfl

end Definitions

/-! ### Section 2.1B: Two-sided $L^p$ estimates for doubly stochastic operators -/

section DoublyStochasticLp

variable {V E : Type*} [MeasurableSpace V] [MeasurableSpace E]

/-- Any real function whose Bochner integral equals `1` is automatically integrable. -/
private lemma integrable_of_integral_eq_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : ∫ x, f x ∂μ = 1) :
    Integrable f μ := by
  by_contra hnot
  rw [integral_undef hnot] at hf
  exact zero_ne_one hf

/-- Convexity of `t ↦ |t| ^ p` on `ℝ` for `1 ≤ p`. -/
private lemma convexOn_abs_rpow {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ univ (fun t : ℝ ↦ |t| ^ p) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have habs : |a * x + b * y| ≤ a * |x| + b * |y| := by
    calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
      _ = |a| * |x| + |b| * |y| := by rw [abs_mul, abs_mul]
      _ = a * |x| + b * |y| := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
  calc |a * x + b * y| ^ p
      ≤ (a * |x| + b * |y|) ^ p := Real.rpow_le_rpow (abs_nonneg _) habs hp0
    _ ≤ a * |x| ^ p + b * |y| ^ p :=
        (convexOn_rpow hp).2 (mem_Ici.mpr (abs_nonneg x)) (mem_Ici.mpr (abs_nonneg y)) ha hb hab

/-- Pointwise Jensen bound `|∫ e, w e * g e ∂τ| ^ p ≤ ∫ e, w e * |g e| ^ p ∂τ` for `1 ≤ p` and a
measurable probability density `w : E → ℝ` (`w ≥ 0` and `∫ e, w e ∂τ = 1`). -/
private lemma rpow_abs_integral_mul_le {τ : Measure E} {w g : E → ℝ} {p : ℝ}
    (hp : 1 ≤ p) (hw_meas : Measurable w) (hw_nn : ∀ e, 0 ≤ w e)
    (hw_one : ∫ e, w e ∂τ = 1) (hwg : Integrable (fun e ↦ w e * g e) τ)
    (hwgp : Integrable (fun e ↦ w e * |g e| ^ p) τ) :
    |∫ e, w e * g e ∂τ| ^ p ≤ ∫ e, w e * |g e| ^ p ∂τ := by
  let ν : Measure E := τ.withDensity (fun e ↦ ENNReal.ofReal (w e))
  have hw_int : Integrable w τ := integrable_of_integral_eq_one hw_one
  have hν_univ : ν univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hw_int (Eventually.of_forall hw_nn),
      hw_one, ENNReal.ofReal_one]
  have : IsFiniteMeasure ν := ⟨by rw [hν_univ]; exact ENNReal.one_lt_top⟩
  have : NeZero ν := ⟨by intro h; simp [h] at hν_univ⟩
  have hν_real : ν.real univ = 1 := by simp [measureReal_def, hν_univ]
  have hw_enn_meas : Measurable (fun e ↦ ENNReal.ofReal (w e)) := hw_meas.ennreal_ofReal
  have hw_enn_lt : ∀ᵐ e ∂τ, ENNReal.ofReal (w e) < ⊤ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have h_int_eq (h : E → ℝ) : ∫ e, h e ∂ν = ∫ e, w e * h e ∂τ := by
    rw [integral_withDensity_eq_integral_toReal_smul hw_enn_meas hw_enn_lt]
    refine integral_congr_ae (Eventually.of_forall fun e ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hw_nn e), smul_eq_mul]
  have hgν : Integrable g ν := by
    rw [integrable_withDensity_iff hw_enn_meas hw_enn_lt]
    refine hwg.congr (Eventually.of_forall fun e ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hw_nn e), mul_comm]
  have hgpν : Integrable ((fun t : ℝ ↦ |t| ^ p) ∘ g) ν := by
    rw [integrable_withDensity_iff hw_enn_meas hw_enn_lt]
    refine hwgp.congr (Eventually.of_forall fun e ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [ENNReal.toReal_ofReal (hw_nn e), mul_comm]
  have hjensen := (convexOn_abs_rpow hp).mul_map_average_le_integral_of_real
    (Eventually.of_forall fun _ ↦ mem_univ _) hgν hgpν
  have havg : ⨍ e, g e ∂ν = ∫ e, w e * g e ∂τ := by
    rw [average_eq, hν_real, inv_one, one_smul, h_int_eq]
  rw [hν_real, one_mul, havg, h_int_eq] at hjensen
  exact hjensen

/-- A doubly stochastic kernel on `(V, μ) × (E, τ)` with `μ(V) < ∞` is `(μ × τ)`-integrable. -/
private lemma integrable_kernel_prod {μ : Measure V} {τ : Measure E}
    [IsFiniteMeasure μ] [SFinite τ] {K : V → E → ℝ}
    (hK : IsDoublyStochasticKernel K μ τ) :
    Integrable (Function.uncurry K) (μ.prod τ) := by
  refine ⟨hK.1.aestronglyMeasurable, ?_⟩
  change HasFiniteIntegral (fun q : V × E ↦ K q.1 q.2) (μ.prod τ)
  have hm : Measurable (fun q : V × E ↦ ENNReal.ofReal (K q.1 q.2)) := hK.1.ennreal_ofReal
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun q : V × E ↦ hK.2.1 q.1 q.2),
    lintegral_prod _ hm.aemeasurable]
  have hae : (fun v ↦ ∫⁻ e, ENNReal.ofReal (K v e) ∂τ) =ᵐ[μ] fun _ ↦ (1 : ℝ≥0∞) := by
    refine hK.2.2.2.mono fun v hv ↦ ?_
    dsimp only
    have hKv_int : Integrable (K v) τ := integrable_of_integral_eq_one hv
    rw [← ofReal_integral_eq_lintegral_ofReal hKv_int (Eventually.of_forall (hK.2.1 v)),
      hv, ENNReal.ofReal_one]
  rw [lintegral_congr_ae hae, lintegral_const, one_mul]
  exact measure_lt_top μ univ

/-- Product integrability of `(v, e) ↦ K v e * g e` follows from product integrability of
`(v, e) ↦ K v e * |g e| ^ p` (`1 ≤ p`) when `K` is doubly stochastic and `μ` is finite. -/
private lemma integrable_kernel_mul_of_rpow {μ : Measure V} {τ : Measure E}
    [IsFiniteMeasure μ] [SFinite τ] {K : V → E → ℝ} {g : E → ℝ} {p : ℝ}
    (hK : IsDoublyStochasticKernel K μ τ) (hp : 1 ≤ p)
    (hg_meas : AEStronglyMeasurable g τ)
    (hKgp : Integrable (fun q : V × E ↦ K q.1 q.2 * |g q.2| ^ p) (μ.prod τ)) :
    Integrable (fun q : V × E ↦ K q.1 q.2 * g q.2) (μ.prod τ) := by
  have hK_int : Integrable (Function.uncurry K) (μ.prod τ) := integrable_kernel_prod hK
  have hdom : Integrable (fun q : V × E ↦ K q.1 q.2 + K q.1 q.2 * |g q.2| ^ p) (μ.prod τ) :=
    hK_int.add hKgp
  have hmeas : AEStronglyMeasurable (fun q : V × E ↦ K q.1 q.2 * g q.2) (μ.prod τ) :=
    hK.1.aestronglyMeasurable.mul
      (hg_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  refine hdom.mono' hmeas (Eventually.of_forall fun q ↦ ?_)
  have hKnn : 0 ≤ K q.1 q.2 := hK.2.1 q.1 q.2
  have habs_le : |g q.2| ≤ 1 + |g q.2| ^ p := by
    rcases le_total |g q.2| 1 with hle | hge
    · have hp0 : 0 ≤ |g q.2| ^ p := Real.rpow_nonneg (abs_nonneg _) p
      linarith
    · have hrpow : |g q.2| ≤ |g q.2| ^ p := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hge hp
      linarith
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hKnn]
  calc K q.1 q.2 * |g q.2| ≤ K q.1 q.2 * (1 + |g q.2| ^ p) :=
        mul_le_mul_of_nonneg_left habs_le hKnn
    _ = K q.1 q.2 + K q.1 q.2 * |g q.2| ^ p := by ring

/-- Product integrability of `(v, e) ↦ K v e * f e` whenever `K ≥ 0` is measurable and
column-normalized and `f ∈ L^1(E, τ)`. -/
private lemma integrable_kernel_mul_of_integrable {μ : Measure V} {τ : Measure E}
    [IsFiniteMeasure μ] [SFinite τ] {K : V → E → ℝ} {f : E → ℝ}
    (hK_meas : Measurable (Function.uncurry K)) (hK_nn : ∀ v e, 0 ≤ K v e)
    (hcol : IsColumnNormalized K μ τ) (hf : Integrable f τ) :
    Integrable (fun q : V × E ↦ K q.1 q.2 * f q.2) (μ.prod τ) := by
  have hmeas : AEStronglyMeasurable (fun q : V × E ↦ K q.1 q.2 * f q.2) (μ.prod τ) :=
    hK_meas.aestronglyMeasurable.mul
      (hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hmeas.eNorm]
  have hae : (fun e ↦ ∫⁻ v : V, ‖K v e * f e‖ₑ ∂μ) =ᵐ[τ] fun e ↦ ‖f e‖ₑ := by
    refine hcol.mono fun e he ↦ ?_
    have hKe_int : Integrable (fun v ↦ K v e) μ := integrable_of_integral_eq_one he
    have hKe_lint : ∫⁻ v : V, ‖K v e‖ₑ ∂μ = 1 := by
      have h := ofReal_integral_eq_lintegral_ofReal hKe_int (Eventually.of_forall fun v ↦ hK_nn v e)
      rw [he, ENNReal.ofReal_one] at h
      simpa only [Real.eNorm_eq_ofReal (hK_nn _ e)] using h.symm
    calc ∫⁻ v : V, ‖K v e * f e‖ₑ ∂μ
        = ∫⁻ v : V, ‖K v e‖ₑ * ‖f e‖ₑ ∂μ := lintegral_congr fun v ↦ eNorm_mul _ _
      _ = (∫⁻ v : V, ‖K v e‖ₑ ∂μ) * ‖f e‖ₑ := lintegral_mul_const' _ _ eNorm_ne_top
      _ = ‖f e‖ₑ := by rw [hKe_lint, one_mul]
  rw [lintegral_congr_ae hae]
  exact hf.hasFiniteIntegral

/-- Product integrability of `(v, e) ↦ K v e * |g e| ^ p` for `1 ≤ p`, `g ∈ L^p(E, τ)`, and a
doubly stochastic kernel `K`. -/
private lemma integrable_kernel_mul_rpow {μ : Measure V} {τ : Measure E}
    [IsFiniteMeasure μ] [SFinite τ] {K : V → E → ℝ} {g : E → ℝ} {p : ℝ}
    (hK : IsDoublyStochasticKernel K μ τ) (hp : 1 ≤ p)
    (hg : MemLp g (ENNReal.ofReal p) τ) :
    Integrable (fun q : V × E ↦ K q.1 q.2 * |g q.2| ^ p) (μ.prod τ) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hptop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpreal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have hgp_int : Integrable (fun e ↦ |g e| ^ p) τ := by
    have h := hg.integrable_norm_rpow hp0 hptop
    rw [hpreal] at h
    simpa only [Real.norm_eq_abs] using h
  exact integrable_kernel_mul_of_integrable hK.1 hK.2.1 hK.2.2.1 hgp_int

/-- Any `τ`-a.e. strongly measurable `g` for which `(v, e) ↦ K v e * g e` is `(μ × τ)`-integrable
under a column-normalized nonnegative kernel `K` is automatically `τ`-integrable. -/
private lemma integrable_of_integrable_kernel_mul {μ : Measure V} {τ : Measure E}
    [IsFiniteMeasure μ] [SFinite τ] {K : V → E → ℝ} {g : E → ℝ}
    (hK : IsDoublyStochasticKernel K μ τ) (hg_meas : AEStronglyMeasurable g τ)
    (hKg : Integrable (fun q : V × E ↦ K q.1 q.2 * g q.2) (μ.prod τ)) :
    Integrable g τ := by
  refine ⟨hg_meas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hfin : ∫⁻ q : V × E, ‖K q.1 q.2 * g q.2‖ₑ ∂(μ.prod τ) < ⊤ := hKg.hasFiniteIntegral
  rw [lintegral_prod_symm _ hKg.aestronglyMeasurable.eNorm] at hfin
  have hae : (fun e ↦ ∫⁻ v : V, ‖K v e * g e‖ₑ ∂μ) =ᵐ[τ] fun e ↦ ‖g e‖ₑ := by
    refine hK.2.2.1.mono fun e he ↦ ?_
    have hKe_int : Integrable (fun v ↦ K v e) μ := integrable_of_integral_eq_one he
    have hKe_lint : ∫⁻ v : V, ‖K v e‖ₑ ∂μ = 1 := by
      have h := ofReal_integral_eq_lintegral_ofReal hKe_int
        (Eventually.of_forall fun v ↦ hK.2.1 v e)
      rw [he, ENNReal.ofReal_one] at h
      simpa only [Real.eNorm_eq_ofReal (hK.2.1 _ e)] using h.symm
    calc ∫⁻ v : V, ‖K v e * g e‖ₑ ∂μ
        = ∫⁻ v : V, ‖K v e‖ₑ * ‖g e‖ₑ ∂μ := lintegral_congr fun v ↦ eNorm_mul _ _
      _ = (∫⁻ v : V, ‖K v e‖ₑ ∂μ) * ‖g e‖ₑ := lintegral_mul_const' _ _ eNorm_ne_top
      _ = ‖g e‖ₑ := by rw [hKe_lint, one_mul]
  rwa [← lintegral_congr_ae hae]

/-- **Upper `L^p`-contraction bound** (`1 ≤ p < ∞`): for a doubly stochastic kernel `K` on
`(V, μ) × (E, τ)` with `μ(V) < ∞` and any `g ∈ L^p(E, τ)`, `integralOp K τ g ∈ L^p(V, μ)` and
`‖integralOp K τ g‖_{L^p(μ)} ≤ ‖g‖_{L^p(τ)}`. -/
theorem doublyStochastic_eLpNorm_le {μ : Measure V} {τ : Measure E}
    [IsFiniteMeasure μ] [SFinite τ] {K : V → E → ℝ} {g : E → ℝ} {p : ℝ}
    (hK : IsDoublyStochasticKernel K μ τ) (hp : 1 ≤ p)
    (hg : MemLp g (ENNReal.ofReal p) τ) :
    MemLp (integralOp K τ g) (ENNReal.ofReal p) μ ∧
      eLpNorm (integralOp K τ g) (ENNReal.ofReal p) μ ≤ eLpNorm g (ENNReal.ofReal p) τ := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hptop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpreal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have hKgp : Integrable (fun q : V × E ↦ K q.1 q.2 * |g q.2| ^ p) (μ.prod τ) :=
    integrable_kernel_mul_rpow hK hp hg
  have hKg : Integrable (fun q : V × E ↦ K q.1 q.2 * g q.2) (μ.prod τ) :=
    integrable_kernel_mul_of_rpow hK hp hg.aestronglyMeasurable hKgp
  have hTg_int : Integrable (integralOp K τ g) μ := hKg.integral_prod_left
  have hdom_int : Integrable (fun v ↦ ∫ e, K v e * |g e| ^ p ∂τ) μ := hKgp.integral_prod_left
  have hae_bound : ∀ᵐ v ∂μ, ‖integralOp K τ g v‖ ^ p ≤ ∫ e, K v e * |g e| ^ p ∂τ := by
    filter_upwards [hK.2.2.2, hKg.prod_right_ae, hKgp.prod_right_ae] with v hv hKg_v hKgp_v
    have hKv_meas : Measurable (K v) := hK.1.comp measurable_prodMk_left
    rw [Real.norm_eq_abs, integralOp_apply]
    exact rpow_abs_integral_mul_le hp hKv_meas (hK.2.1 v) hv hKg_v hKgp_v
  have hTg_rpow_int : Integrable (fun v ↦ ‖integralOp K τ g v‖ ^ p) μ := by
    refine hdom_int.mono'
      ((hTg_int.aestronglyMeasurable.norm).aemeasurable.pow_const p).aestronglyMeasurable ?_
    filter_upwards [hae_bound] with v hv
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
    exact hv
  have hTg_lp : MemLp (integralOp K τ g) (ENNReal.ofReal p) μ := by
    rw [← memLp_norm_rpow_iff hTg_int.aestronglyMeasurable hp0 hptop, hpreal,
      ENNReal.div_self hp0 hptop, memLp_one_iff_integrable]
    exact hTg_rpow_int
  refine ⟨hTg_lp, ?_⟩
  have hint_le : ∫ v, ‖integralOp K τ g v‖ ^ p ∂μ ≤ ∫ e, ‖g e‖ ^ p ∂τ := by
    calc ∫ v, ‖integralOp K τ g v‖ ^ p ∂μ
        ≤ ∫ v, ∫ e, K v e * |g e| ^ p ∂τ ∂μ := integral_mono_ae hTg_rpow_int hdom_int hae_bound
      _ = ∫ v, generalizedDegree K (fun e ↦ |g e| ^ p) τ v ∂μ := by
          simp only [generalizedDegree_def]
      _ = 1 * ∫ e, |g e| ^ p ∂τ := integral_generalizedDegree_eq hKgp hK.2.2.1
      _ = ∫ e, ‖g e‖ ^ p ∂τ := by simp only [one_mul, Real.norm_eq_abs]
  have hlp_le : lpNorm (integralOp K τ g) (ENNReal.ofReal p) μ ≤ lpNorm g (ENNReal.ofReal p) τ := by
    rw [lpNorm_eq_integral_norm_rpow_toReal hp0 hptop hTg_lp.aestronglyMeasurable,
      lpNorm_eq_integral_norm_rpow_toReal hp0 hptop hg.aestronglyMeasurable, hpreal]
    exact Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
      hint_le (inv_nonneg.mpr hp_pos.le)
  rw [← ofReal_lpNorm hTg_lp, ← ofReal_lpNorm hg]
  exact ENNReal.ofReal_le_ofReal hlp_le

/-- **`L^\infty`-contraction bound** (`p = ∞`): for a doubly stochastic kernel `K` and any
`g ∈ L^\infty(E, τ)`, `‖integralOp K τ g‖_{L^\infty(μ)} ≤ ‖g‖_{L^\infty(τ)}`. -/
theorem doublyStochastic_eLpNorm_top_le {μ : Measure V} {τ : Measure E} [SFinite τ]
    {K : V → E → ℝ} {g : E → ℝ}
    (hK : IsDoublyStochasticKernel K μ τ) (hg : MemLp g ⊤ τ) :
    MemLp (integralOp K τ g) ⊤ μ ∧ eLpNorm (integralOp K τ g) ⊤ μ ≤ eLpNorm g ⊤ τ := by
  set M := lpNorm g ⊤ τ
  have hg_bound : ∀ᵐ e ∂τ, ‖g e‖ ≤ M := ae_le_lpNorm_exponent_top hg
  have hprod_meas : AEStronglyMeasurable (fun q : V × E ↦ K q.1 q.2 * g q.2) (μ.prod τ) :=
    hK.1.aestronglyMeasurable.mul
      (hg.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hTg_meas : AEStronglyMeasurable (integralOp K τ g) μ := hprod_meas.integral_prod_right'
  have hTg_bound : ∀ᵐ v ∂μ, ‖integralOp K τ g v‖ ≤ M := by
    refine hK.2.2.2.mono fun v hv ↦ ?_
    have hKv_int : Integrable (K v) τ := integrable_of_integral_eq_one hv
    have hKv_meas : Measurable (K v) := hK.1.comp measurable_prodMk_left
    have hKg_v : Integrable (fun e ↦ K v e * g e) τ := by
      refine (hKv_int.mul_const M).mono'
        (hKv_meas.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
      filter_upwards [hg_bound] with e he
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.2.1 v e)]
      exact mul_le_mul_of_nonneg_left he (hK.2.1 v e)
    have hKg_norm : Integrable (fun e ↦ K v e * ‖g e‖) τ := by
      refine hKg_v.norm.congr (Eventually.of_forall fun e ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.2.1 v e), Real.norm_eq_abs]
    rw [integralOp_apply]
    calc ‖∫ e, K v e * g e ∂τ‖
        ≤ ∫ e, ‖K v e * g e‖ ∂τ := norm_integral_le_integral_norm _
      _ = ∫ e, K v e * ‖g e‖ ∂τ := by
          refine integral_congr_ae (Eventually.of_forall fun e ↦ ?_)
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.2.1 v e), Real.norm_eq_abs]
      _ ≤ ∫ e, K v e * M ∂τ := by
          refine integral_mono_ae hKg_norm (hKv_int.mul_const M) ?_
          filter_upwards [hg_bound] with e he
          exact mul_le_mul_of_nonneg_left he (hK.2.1 v e)
      _ = (∫ e, K v e ∂τ) * M := integral_mul_const M (K v)
      _ = M := by rw [hv, one_mul]
  have hnorm_le : eLpNorm (integralOp K τ g) ⊤ μ ≤ eLpNorm g ⊤ τ := by
    rw [eLpNorm_exponent_top hTg_meas, ← ofReal_lpNorm hg]
    exact eLpNormEssSup_le_of_ae_bound hTg_bound
  exact ⟨hnorm_le.trans_lt hg.eLpNorm_lt_top, hnorm_le⟩

/-- Helper identity `t * t ^ (p - 1) = t ^ p` on `[0, ∞)` for `1 ≤ p`. -/
private lemma mul_rpow_sub_one_eq_rpow {p t : ℝ} (hp : 1 ≤ p) (ht : 0 ≤ t) :
    t * t ^ (p - 1) = t ^ p := by
  rcases ht.eq_or_lt with rfl | hpos
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    simp [Real.zero_rpow hp0]
  · calc t * t ^ (p - 1) = t ^ (1 : ℝ) * t ^ (p - 1) := by rw [Real.rpow_one]
      _ = t ^ (1 + (p - 1)) := (Real.rpow_add hpos 1 (p - 1)).symm
      _ = t ^ p := by ring_nf

/-- Product integrability of `(v, e) ↦ (T g)(v)^(p - 1) * K(v, e) * g(e)` when `g ∈ L^p(E, τ)` is
nonnegative and `K` is doubly stochastic. -/
private lemma integrable_rpow_sub_one_kernel_mul {μ : Measure V} {τ : Measure E}
    [IsFiniteMeasure μ] [SFinite τ] {K : V → E → ℝ} {g : E → ℝ} {p : ℝ}
    (hK : IsDoublyStochasticKernel K μ τ) (hp : 1 ≤ p)
    (hg_nn : 0 ≤ᵐ[τ] g) (hg_int : Integrable g τ)
    (hKg : Integrable (fun q : V × E ↦ K q.1 q.2 * g q.2) (μ.prod τ))
    (hMemLp : MemLp (integralOp K τ g) (ENNReal.ofReal p) μ) :
    Integrable (fun q : V × E ↦
      (integralOp K τ g q.1) ^ (p - 1) * K q.1 q.2 * g q.2) (μ.prod τ) := by
  set δ := integralOp K τ g
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hTg_nn : ∀ v, 0 ≤ δ v := fun v ↦
    integral_nonneg_of_ae (hg_nn.mono fun e he ↦ mul_nonneg (hK.2.1 v e) he)
  let δ₀ := hMemLp.aestronglyMeasurable.mk δ
  let g₀ := hg_int.aemeasurable.mk g
  have hF₀_meas : Measurable (fun q : V × E ↦ (δ₀ q.1) ^ (p - 1) * K q.1 q.2 * g₀ q.2) :=
    (((hMemLp.aestronglyMeasurable.measurable_mk.comp measurable_fst).pow_const (p - 1)).mul
      hK.1).mul (hg_int.aemeasurable.measurable_mk.comp measurable_snd)
  have hF_ae : (fun q : V × E ↦ (δ q.1) ^ (p - 1) * K q.1 q.2 * g q.2) =ᵐ[μ.prod τ]
      fun q : V × E ↦ (δ₀ q.1) ^ (p - 1) * K q.1 q.2 * g₀ q.2 := by
    have h1 := QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := τ))
      hMemLp.aestronglyMeasurable.ae_eq_mk
    have h2 := QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := τ))
      hg_int.aemeasurable.ae_eq_mk
    filter_upwards [h1, h2] with q hq1 hq2
    rw [hq1, hq2]
  have hF_meas : AEStronglyMeasurable
      (fun q : V × E ↦ (δ q.1) ^ (p - 1) * K q.1 q.2 * g q.2) (μ.prod τ) :=
    hF₀_meas.aestronglyMeasurable.congr hF_ae.symm
  refine ⟨hF_meas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hF_meas.eNorm]
  have hslice : ∀ᵐ v ∂μ,
      ∫⁻ e, ‖(δ v) ^ (p - 1) * K v e * g e‖ₑ ∂τ = ‖δ v‖ₑ ^ p := by
    filter_upwards [hKg.prod_right_ae] with v hv_int
    have hKg_nn : 0 ≤ᵐ[τ] fun e ↦ K v e * g e :=
      hg_nn.mono fun e he ↦ mul_nonneg (hK.2.1 v e) he
    have hKg_lint : ∫⁻ e, ‖K v e * g e‖ₑ ∂τ = ‖δ v‖ₑ := by
      have h := ofReal_integral_eq_lintegral_ofReal hv_int hKg_nn
      rw [← integralOp_apply] at h
      calc ∫⁻ e, ‖K v e * g e‖ₑ ∂τ
          = ∫⁻ e, ENNReal.ofReal (K v e * g e) ∂τ :=
              lintegral_congr_ae (hKg_nn.mono fun e he ↦ Real.eNorm_eq_ofReal he)
        _ = ENNReal.ofReal (δ v) := h.symm
        _ = ‖δ v‖ₑ := (Real.eNorm_eq_ofReal (hTg_nn v)).symm
    calc ∫⁻ e, ‖(δ v) ^ (p - 1) * K v e * g e‖ₑ ∂τ
        = ∫⁻ e, ‖(δ v) ^ (p - 1)‖ₑ * ‖K v e * g e‖ₑ ∂τ :=
            lintegral_congr fun e ↦ by rw [mul_assoc, eNorm_mul]
      _ = ‖(δ v) ^ (p - 1)‖ₑ * ∫⁻ e, ‖K v e * g e‖ₑ ∂τ :=
            lintegral_const_mul' _ _ eNorm_ne_top
      _ = ‖(δ v) ^ (p - 1)‖ₑ * ‖δ v‖ₑ := by rw [hKg_lint]
      _ = ENNReal.ofReal ((δ v) ^ (p - 1) * δ v) := by
            rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (hTg_nn v) _),
              Real.eNorm_eq_ofReal (hTg_nn v),
              ← ENNReal.ofReal_mul (Real.rpow_nonneg (hTg_nn v) _)]
      _ = ENNReal.ofReal ((δ v) ^ p) := by
            congr 1
            rw [mul_comm, mul_rpow_sub_one_eq_rpow hp (hTg_nn v)]
      _ = ‖δ v‖ₑ ^ p := by
            rw [Real.eNorm_eq_ofReal (hTg_nn v), ENNReal.ofReal_rpow_of_nonneg (hTg_nn v) hp_pos.le]
  rw [lintegral_congr_ae hslice]
  have hfin : eLpNorm δ (ENNReal.ofReal p) μ < ⊤ := hMemLp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
    ENNReal.ofReal_ne_top hMemLp.aestronglyMeasurable, ENNReal.toReal_ofReal hp_pos.le] at hfin
  exact (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hp_pos)).mp hfin

/-- Nonnegativity and `L^p(μ)` norm identity for `integralOp K τ g` when `g ∈ L^p(E, τ)` is
nonnegative and `K` is doubly stochastic. -/
private lemma integralOp_nonneg_and_toReal_eLpNorm {μ : Measure V} {τ : Measure E}
    [IsFiniteMeasure μ] [SFinite τ] {K : V → E → ℝ} {g : E → ℝ} {p : ℝ}
    (hK : IsDoublyStochasticKernel K μ τ) (hp : 1 ≤ p)
    (hg_nn : 0 ≤ᵐ[τ] g) (hg : MemLp g (ENNReal.ofReal p) τ) :
    (∀ v, 0 ≤ integralOp K τ g v) ∧
      (eLpNorm (integralOp K τ g) (ENNReal.ofReal p) μ).toReal =
        (∫ v, (integralOp K τ g v) ^ p ∂μ) ^ p⁻¹ := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hptop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpreal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have hTg_nn : ∀ v, 0 ≤ integralOp K τ g v := fun v ↦
    integral_nonneg_of_ae (hg_nn.mono fun e he ↦ mul_nonneg (hK.2.1 v e) he)
  have hTg_lp : MemLp (integralOp K τ g) (ENNReal.ofReal p) μ :=
    (doublyStochastic_eLpNorm_le hK hp hg).1
  refine ⟨hTg_nn, ?_⟩
  rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal hp0 hptop hTg_lp.aestronglyMeasurable,
    hpreal]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  dsimp only
  rw [Real.norm_of_nonneg (hTg_nn v)]

/-- **Lower `L^p`-bound** (`1 ≤ p < ∞`): for a doubly stochastic kernel `K` on `(V, μ) × (E, τ)`
with `0 < μ(V) < ∞` (`τ` s-finite) and `τ`-a.e. nonnegative `g ∈ L^p(E, τ)`,
`μ(V)^{1/p - 1} * ∫ g ∂τ ≤ ‖integralOp K τ g‖_{L^p(μ)}`. -/
theorem doublyStochastic_lower_bound {μ : Measure V} {τ : Measure E}
    [IsFiniteMeasure μ] [NeZero μ] [SFinite τ] {K : V → E → ℝ} {g : E → ℝ} {p : ℝ}
    (hK : IsDoublyStochasticKernel K μ τ) (hp : 1 ≤ p)
    (hg_nn : 0 ≤ᵐ[τ] g) (hg : MemLp g (ENNReal.ofReal p) τ) :
    (μ.real univ) ^ ((1 : ℝ) / p - 1) * (∫ e, g e ∂τ) ≤
      (eLpNorm (integralOp K τ g) (ENNReal.ofReal p) μ).toReal := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hs_nn : 0 ≤ ∫ e, g e ∂τ := integral_nonneg_of_ae hg_nn
  rcases hs_nn.eq_or_lt with hs0 | hs_pos
  · rw [← hs0, mul_zero]
    exact ENNReal.toReal_nonneg
  · have hKgp := integrable_kernel_mul_rpow hK hp hg
    have hKg := integrable_kernel_mul_of_rpow hK hp hg.aestronglyMeasurable hKgp
    have hg_int := integrable_of_integrable_kernel_mul hK hg.aestronglyMeasurable hKg
    have hTg_lp := (doublyStochastic_eLpNorm_le hK hp hg).1
    have hφKg := integrable_rpow_sub_one_kernel_mul hK hp hg_nn hg_int hKg hTg_lp
    obtain ⟨hTg_nn, hnorm_eq⟩ := integralOp_nonneg_and_toReal_eLpNorm hK hp hg_nn hg
    have hf_conv : ConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ t * t ^ (p - 1)) :=
      (convexOn_rpow hp).congr fun _ ht ↦ (mul_rpow_sub_one_eq_rpow hp ht).symm
    have hφKg' : Integrable (fun q : V × E ↦
        (generalizedDegree K g τ q.1) ^ (p - 1) * K q.1 q.2 * g q.2) (μ.prod τ) := by
      simpa only [integralOp_eq_generalizedDegree] using hφKg
    have hjensen := measureSpace_jensen (μ := μ) (τ := τ) (M := K) (wt := g)
      (I := Ici (0 : ℝ)) (φ := fun t ↦ t ^ (p - 1)) (c := 1)
      hf_conv hs_pos hKg hK.2.2.1 (Eventually.of_forall hTg_nn) hφKg'
    rw [one_mul, avgGeneralizedDegree_eq hKg hK.2.2.1, one_mul,
      integral_mul_generalizedDegree_eq (φ := fun t ↦ t ^ (p - 1)) hφKg',
      le_inv_mul_iff₀ hs_pos] at hjensen
    have hint_eq : ∫ v, generalizedDegree K g τ v * (generalizedDegree K g τ v) ^ (p - 1) ∂μ =
        ∫ v, (integralOp K τ g v) ^ p ∂μ := by
      refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
      dsimp only
      rw [← integralOp_eq_generalizedDegree]
      exact mul_rpow_sub_one_eq_rpow hp (hTg_nn v)
    rw [hint_eq] at hjensen
    set s := ∫ e, g e ∂τ
    set m := μ.real univ
    have hm_pos : 0 < m := measureReal_univ_pos (μ := μ)
    have hexp : ((1 : ℝ) / p - 1) * p = 1 - p := by
      field_simp [hp_pos.ne']
    have hlhs_pow : (m ^ ((1 : ℝ) / p - 1) * s) ^ p = s * (s / m) ^ (p - 1) := by
      rw [Real.mul_rpow (Real.rpow_nonneg hm_pos.le _) hs_pos.le,
        ← Real.rpow_mul hm_pos.le, hexp, div_eq_mul_inv,
        Real.mul_rpow hs_pos.le (inv_nonneg.mpr hm_pos.le),
        Real.inv_rpow hm_pos.le, ← Real.rpow_neg hm_pos.le]
      calc m ^ (1 - p) * s ^ p = (s * s ^ (p - 1)) * m ^ (-(p - 1)) := by
            rw [mul_rpow_sub_one_eq_rpow hp hs_pos.le]; ring_nf
        _ = s * (s ^ (p - 1) * m ^ (-(p - 1))) := by ring
    rw [← hlhs_pow] at hjensen
    rw [hnorm_eq]
    calc m ^ ((1 : ℝ) / p - 1) * s
        = ((m ^ ((1 : ℝ) / p - 1) * s) ^ p) ^ p⁻¹ :=
          (Real.rpow_rpow_inv (mul_nonneg (Real.rpow_nonneg hm_pos.le _) hs_pos.le)
            hp_pos.ne').symm
      _ ≤ (∫ v, (integralOp K τ g v) ^ p ∂μ) ^ p⁻¹ :=
          Real.rpow_le_rpow
            (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg hm_pos.le _) hs_pos.le) p)
            hjensen (inv_nonneg.mpr hp_pos.le)

/-- **Equality characterization in the lower `L^p`-bound** (`1 < p < ∞`): for a doubly stochastic
kernel `K` on `(V, μ) × (E, τ)` (`0 < μ(V) < ∞`, `τ` s-finite) and `τ`-a.e. nonnegative
`g ∈ L^p(E, τ)`, equality in the lower `L^p`-bound holds if and only if
`integralOp K τ g =ᵐ[μ] Function.const V ((∫ e, g e ∂τ) / μ.real univ)`. -/
theorem doublyStochastic_lower_bound_eq_iff {μ : Measure V} {τ : Measure E}
    [IsFiniteMeasure μ] [NeZero μ] [SFinite τ] {K : V → E → ℝ} {g : E → ℝ} {p : ℝ}
    (hK : IsDoublyStochasticKernel K μ τ) (hp : 1 < p)
    (hg_nn : 0 ≤ᵐ[τ] g) (hg : MemLp g (ENNReal.ofReal p) τ) :
    ((eLpNorm (integralOp K τ g) (ENNReal.ofReal p) μ).toReal =
      (μ.real univ) ^ ((1 : ℝ) / p - 1) * (∫ e, g e ∂τ)) ↔
      integralOp K τ g =ᵐ[μ] Function.const V ((∫ e, g e ∂τ) / μ.real univ) := by
  have hp1 : 1 ≤ p := hp.le
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hKgp := integrable_kernel_mul_rpow hK hp1 hg
  have hKg := integrable_kernel_mul_of_rpow hK hp1 hg.aestronglyMeasurable hKgp
  have hg_int := integrable_of_integrable_kernel_mul hK hg.aestronglyMeasurable hKg
  have hs_nn : 0 ≤ ∫ e, g e ∂τ := integral_nonneg_of_ae hg_nn
  rcases hs_nn.eq_or_lt with hs0 | hs_pos
  · have hg0 : g =ᵐ[τ] 0 := (integral_eq_zero_iff_of_nonneg_ae hg_nn hg_int).mp hs0.symm
    have hTg0 : integralOp K τ g = fun _ ↦ (0 : ℝ) := by
      ext v
      rw [integralOp_apply]
      have hprod0 : (fun e ↦ K v e * g e) =ᵐ[τ] fun _ ↦ (0 : ℝ) :=
        hg0.mono fun e he ↦ by dsimp only [Pi.zero_apply] at he ⊢; rw [he, mul_zero]
      rw [integral_congr_ae hprod0, integral_zero]
    rw [← hs0, zero_div, mul_zero, hTg0]
    simp only [eLpNorm_fun_zero, ENNReal.toReal_zero, true_iff]
    rfl
  · have hTg_lp := (doublyStochastic_eLpNorm_le hK hp1 hg).1
    have hφKg := integrable_rpow_sub_one_kernel_mul hK hp1 hg_nn hg_int hKg hTg_lp
    obtain ⟨hTg_nn, hnorm_eq⟩ := integralOp_nonneg_and_toReal_eLpNorm hK hp1 hg_nn hg
    have hf_sconv : StrictConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ t * t ^ (p - 1)) :=
      (strictConvexOn_rpow hp).congr fun _ ht ↦ (mul_rpow_sub_one_eq_rpow hp1 ht).symm
    have hφKg' : Integrable (fun q : V × E ↦
        (generalizedDegree K g τ q.1) ^ (p - 1) * K q.1 q.2 * g q.2) (μ.prod τ) := by
      simpa only [integralOp_eq_generalizedDegree] using hφKg
    have hiff := strictConvexOn_measureSpace_jensen_eq_iff (μ := μ) (τ := τ) (M := K) (wt := g)
      (I := Ici (0 : ℝ)) (φ := fun t ↦ t ^ (p - 1)) (c := 1)
      hf_sconv hs_pos hKg hK.2.2.1 (Eventually.of_forall hTg_nn) hφKg'
    rw [one_mul, avgGeneralizedDegree_eq hKg hK.2.2.1, one_mul,
      integral_mul_generalizedDegree_eq (φ := fun t ↦ t ^ (p - 1)) hφKg',
      inv_mul_eq_iff_eq_mul₀ hs_pos.ne', ← integralOp_eq_generalizedDegree] at hiff
    have hint_eq : ∫ v, integralOp K τ g v * (integralOp K τ g v) ^ (p - 1) ∂μ =
        ∫ v, (integralOp K τ g v) ^ p ∂μ := by
      refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
      dsimp only
      exact mul_rpow_sub_one_eq_rpow hp1 (hTg_nn v)
    rw [hint_eq] at hiff
    set s := ∫ e, g e ∂τ
    set m := μ.real univ
    have hm_pos : 0 < m := measureReal_univ_pos (μ := μ)
    have hexp : ((1 : ℝ) / p - 1) * p = 1 - p := by
      field_simp [hp_pos.ne']
    have hlhs_pow : (m ^ ((1 : ℝ) / p - 1) * s) ^ p = s * (s / m) ^ (p - 1) := by
      rw [Real.mul_rpow (Real.rpow_nonneg hm_pos.le _) hs_pos.le,
        ← Real.rpow_mul hm_pos.le, hexp, div_eq_mul_inv,
        Real.mul_rpow hs_pos.le (inv_nonneg.mpr hm_pos.le),
        Real.inv_rpow hm_pos.le, ← Real.rpow_neg hm_pos.le]
      calc m ^ (1 - p) * s ^ p = (s * s ^ (p - 1)) * m ^ (-(p - 1)) := by
            rw [mul_rpow_sub_one_eq_rpow hp1 hs_pos.le]; ring_nf
        _ = s * (s ^ (p - 1) * m ^ (-(p - 1))) := by ring
    rw [hnorm_eq, ← hiff]
    have h1_nonneg : 0 ≤ ∫ v, (integralOp K τ g v) ^ p ∂μ :=
      integral_nonneg fun v ↦ Real.rpow_nonneg (hTg_nn v) p
    have h2_nonneg : 0 ≤ s * (s / m) ^ (p - 1) :=
      mul_nonneg hs_pos.le (Real.rpow_nonneg (div_nonneg hs_pos.le hm_pos.le) _)
    have hrhs_root : (s * (s / m) ^ (p - 1)) ^ p⁻¹ = m ^ ((1 : ℝ) / p - 1) * s := by
      rw [← hlhs_pow]
      exact Real.rpow_rpow_inv (mul_nonneg (Real.rpow_nonneg hm_pos.le _) hs_pos.le) hp_pos.ne'
    rw [← hrhs_root]
    exact (Real.rpow_left_injOn (inv_pos.mpr hp_pos).ne').eq_iff h1_nonneg h2_nonneg

/-- **Probability-measure two-sided `L^p`-bounds** (`1 ≤ p < ∞`): for a doubly stochastic kernel
`K` on `(V, μ) × (E, τ)` with `μ(V) = 1` (`τ` s-finite) and `τ`-a.e. nonnegative `g ∈ L^p(E, τ)`,
`∫ g ∂τ ≤ ‖integralOp K τ g‖_{L^p(μ)} ≤ ‖g‖_{L^p(τ)}`. -/
theorem doublyStochastic_prob_norm_bounds {μ : Measure V} {τ : Measure E}
    [IsFiniteMeasure μ] [SFinite τ] (hμ : μ univ = 1)
    {K : V → E → ℝ} {g : E → ℝ} {p : ℝ}
    (hK : IsDoublyStochasticKernel K μ τ) (hp : 1 ≤ p)
    (hg_nn : 0 ≤ᵐ[τ] g) (hg : MemLp g (ENNReal.ofReal p) τ) :
    ∫ e, g e ∂τ ≤ (eLpNorm (integralOp K τ g) (ENNReal.ofReal p) μ).toReal ∧
      (eLpNorm (integralOp K τ g) (ENNReal.ofReal p) μ).toReal ≤
        (eLpNorm g (ENNReal.ofReal p) τ).toReal := by
  have : NeZero μ := ⟨by intro h; simp [h] at hμ⟩
  have hlow := doublyStochastic_lower_bound hK hp hg_nn hg
  have hm1 : μ.real univ = 1 := by simp [measureReal_def, hμ]
  rw [hm1, Real.one_rpow, one_mul] at hlow
  have hup := (doublyStochastic_eLpNorm_le hK hp hg).2
  exact ⟨hlow, ENNReal.toReal_mono hg.eLpNorm_ne_top hup⟩

end DoublyStochasticLp

/-! ### Section 2.1C: $L^2$ adjoint identity and Loewner lower bound -/

section L2OperatorBound

variable {V E : Type*} [MeasurableSpace V] [MeasurableSpace E]

/-- The constant-one function `1` viewed in `Lp ℝ 2 μ` on a finite measure space. -/
@[expose] def constOneLp {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] :
    Lp ℝ 2 μ :=
  MemLp.toLp (fun _ : α ↦ (1 : ℝ)) (memLp_const (1 : ℝ))

lemma constOneLp_def {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] :
    constOneLp μ = MemLp.toLp (fun _ : α ↦ (1 : ℝ)) (memLp_const (1 : ℝ)) :=
  rfl

lemma constOneLp_coeFn {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] :
    (constOneLp μ : α → ℝ) =ᵐ[μ] fun _ ↦ (1 : ℝ) :=
  MemLp.coeFn_toLp _

/-- Inner product with `constOneLp μ` equals the Bochner integral over `μ`. -/
private lemma inner_constOneLp_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (f : Lp ℝ 2 μ) :
    ⟪f, constOneLp μ⟫_ℝ = ∫ x, f x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ((constOneLp_coeFn μ).mono fun x hx ↦ ?_)
  dsimp only at hx ⊢
  rw [hx, RCLike.inner_apply, conj_trivial, one_mul]

/-- Squared `L^2(μ)` norm of `constOneLp μ` equals `μ.real univ`. -/
private lemma norm_constOneLp_sq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] :
    ‖constOneLp μ‖ ^ 2 = μ.real univ := by
  rw [← real_inner_self_eq_norm_sq, inner_constOneLp_eq_integral,
    integral_congr_ae (constOneLp_coeFn μ), integral_const, smul_eq_mul, mul_one]

/-- **Adjoint action on the constant-one function**: on finite measure spaces `(V, μ)` and
`(E, τ)`, if `T : L^2(E, τ) →L[ℝ] L^2(V, μ)` is represented `μ`-a.e. by a measurable nonnegative
column-normalized kernel `K`, then `T^* 1_V = 1_E`. -/
theorem integralOp_adjoint_one_eq_one {μ : Measure V} {τ : Measure E}
    [IsFiniteMeasure μ] [IsFiniteMeasure τ] {K : V → E → ℝ}
    (hK_meas : Measurable (Function.uncurry K)) (hK_nn : ∀ v e, 0 ≤ K v e)
    (hcol : IsColumnNormalized K μ τ) (T : Lp ℝ 2 τ →L[ℝ] Lp ℝ 2 μ)
    (hT : ∀ g : Lp ℝ 2 τ, (T g : V → ℝ) =ᵐ[μ] fun v ↦ ∫ e, K v e * g e ∂τ) :
    ContinuousLinearMap.adjoint T (constOneLp μ) = constOneLp τ := by
  refine ext_inner_left ℝ fun g ↦ ?_
  have hKg : Integrable (fun q : V × E ↦ K q.1 q.2 * g q.2) (μ.prod τ) :=
    integrable_kernel_mul_of_integrable hK_meas hK_nn hcol ((Lp.memLp g).integrable one_le_two)
  rw [ContinuousLinearMap.adjoint_inner_right, inner_constOneLp_eq_integral,
    inner_constOneLp_eq_integral, integral_congr_ae (hT g)]
  change ∫ v, generalizedDegree K (g : E → ℝ) τ v ∂μ = ∫ e, g e ∂τ
  rw [integral_generalizedDegree_eq hKg hcol, one_mul]

/-- **`L^2` norm lower bound**: if `T : L^2(E, τ) →L[ℝ] L^2(V, μ)` (`0 < μ(V) < ∞`, `τ` finite)
is represented `μ`-a.e. by a measurable nonnegative column-normalized kernel `K`, then for every
`g ∈ L^2(E, τ)`, `μ(V)⁻¹ * (∫ e, g e ∂τ)^2 ≤ ‖T g‖^2`. -/
theorem integralOp_l2_norm_sq_ge {μ : Measure V} {τ : Measure E}
    [IsFiniteMeasure μ] [NeZero μ] [IsFiniteMeasure τ] {K : V → E → ℝ}
    (hK_meas : Measurable (Function.uncurry K)) (hK_nn : ∀ v e, 0 ≤ K v e)
    (hcol : IsColumnNormalized K μ τ) (T : Lp ℝ 2 τ →L[ℝ] Lp ℝ 2 μ)
    (hT : ∀ g : Lp ℝ 2 τ, (T g : V → ℝ) =ᵐ[μ] fun v ↦ ∫ e, K v e * g e ∂τ)
    (g : Lp ℝ 2 τ) :
    (μ.real univ)⁻¹ * (∫ e, g e ∂τ) ^ 2 ≤ ‖T g‖ ^ 2 := by
  have hinner : ∫ e, g e ∂τ = ⟪T g, constOneLp μ⟫_ℝ := by
    rw [← inner_constOneLp_eq_integral,
      ← integralOp_adjoint_one_eq_one hK_meas hK_nn hcol T hT,
      ContinuousLinearMap.adjoint_inner_right]
  have hcs : (∫ e, g e ∂τ) ^ 2 ≤ ‖T g‖ ^ 2 * μ.real univ := by
    rw [hinner, ← sq_abs]
    calc |⟪T g, constOneLp μ⟫_ℝ| ^ 2
        ≤ (‖T g‖ * ‖constOneLp μ‖) ^ 2 := by
          gcongr
          exact abs_real_inner_le_norm (T g) (constOneLp μ)
      _ = ‖T g‖ ^ 2 * ‖constOneLp μ‖ ^ 2 := by ring
      _ = ‖T g‖ ^ 2 * μ.real univ := by rw [norm_constOneLp_sq μ]
  have hm_pos : 0 < μ.real univ := measureReal_univ_pos (μ := μ)
  rw [inv_mul_le_iff₀ hm_pos, mul_comm]
  exact hcs

/-- **Loewner operator-order lower bound**: if `T : L^2(E, τ) →L[ℝ] L^2(V, μ)` (`0 < μ(V) < ∞`,
`τ` finite) is represented `μ`-a.e. by a measurable nonnegative column-normalized kernel `K`, then
`μ(V)⁻¹ • (1_E ⊗ 1_E) ≤ T^* ∘L T` in the Loewner order on `L^2(E, τ) →L[ℝ] L^2(E, τ)`. -/
theorem integralOp_adjoint_comp_self_ge_rankOne {μ : Measure V} {τ : Measure E}
    [IsFiniteMeasure μ] [NeZero μ] [IsFiniteMeasure τ] {K : V → E → ℝ}
    (hK_meas : Measurable (Function.uncurry K)) (hK_nn : ∀ v e, 0 ≤ K v e)
    (hcol : IsColumnNormalized K μ τ) (T : Lp ℝ 2 τ →L[ℝ] Lp ℝ 2 μ)
    (hT : ∀ g : Lp ℝ 2 τ, (T g : V → ℝ) =ᵐ[μ] fun v ↦ ∫ e, K v e * g e ∂τ) :
    (μ.real univ)⁻¹ • InnerProductSpace.rankOne ℝ (constOneLp τ) (constOneLp τ) ≤
      ContinuousLinearMap.adjoint T ∘L T := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff]
  set c : ℝ := (μ.real univ)⁻¹
  set u : Lp ℝ 2 τ := constOneLp τ
  refine ⟨fun x y ↦ ?_, fun g ↦ ?_⟩
  · simp only [ContinuousLinearMap.coe_coe, sub_apply, ContinuousLinearMap.comp_apply,
      smul_apply, InnerProductSpace.rankOne_apply, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, conj_trivial,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
    rw [real_inner_comm u x]
    ring
  · simp only [sub_apply, ContinuousLinearMap.comp_apply, smul_apply,
      InnerProductSpace.rankOne_apply, inner_sub_left, inner_smul_left, conj_trivial,
      sub_nonneg]
    rw [ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq,
      real_inner_comm g u, inner_constOneLp_eq_integral, ← sq]
    exact integralOp_l2_norm_sq_ge hK_meas hK_nn hcol T hT g

end L2OperatorBound

end

end

end Papers.arxiv_2609_14359
