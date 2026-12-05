module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Yukhimchuk, Mladen Kolar, Martin
   Takáč, Sayantan Choudhury, "Gradient Clipping Beyond Vector Norms: A Spectral Approach for
   Matrix-Valued Parameters", arXiv:2605.11838 (v1), https://arxiv.org/abs/2605.11838v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Appendix B Technical Inequalities (Young, Cauchy–Schwarz, Jensen, Hölder, Markov)

This module formalizes the unconditional and conditional algebraic and probability inequalities of
Appendix B of the paper: Young's inequalities (`lemma:young-ineq`), Cauchy–Schwarz and weighted
Young–Cauchy–Schwarz (`eq:CS1`, `lemma:CS2`), convex/concave integral and conditional-power Jensen
inequalities (`eq:jensen_convex`, `eq:jensen_concave`), unconditional and conditional Hölder
inequalities (`eq:holder`), and unconditional and conditional Markov inequalities (`eq:markov`).

## Main declarations

* `Papers.arxiv_2605_11838.norm_add_sq_le_young`,
  `Papers.arxiv_2605_11838.norm_add_sq_le_two_mul`:
  Young's inequalities in normed additive groups.
* `Papers.arxiv_2605_11838.inner_le_norm_mul_norm`,
  `Papers.arxiv_2605_11838.inner_le_young`: Cauchy–Schwarz and weighted Cauchy–Schwarz bounds.
* `Papers.arxiv_2605_11838.jensen_convex_integral`,
  `Papers.arxiv_2605_11838.jensen_concave_integral`,
  `Papers.arxiv_2605_11838.norm_condExp_sq_le_condExp_norm_sq`,
  `Papers.arxiv_2605_11838.condExp_rpow_ge_rpow_condExp`,
  `Papers.arxiv_2605_11838.condExp_rpow_le_rpow_condExp`: integral and conditional Jensen bounds,
  plus `L^p` integrability helpers `integrable_rpow_of_integrable` and
  `integrable_of_integrable_rpow`.
* `Papers.arxiv_2605_11838.integral_abs_mul_le_holder`,
  `Papers.arxiv_2605_11838.condExp_mul_le_condExp_rpow_mul_rpow`,
  `Papers.arxiv_2605_11838.condExp_mul_indicator_le`: unconditional and conditional Hölder bounds.
* `Papers.arxiv_2605_11838.prob_abs_ge_le_integral_div`,
  `Papers.arxiv_2605_11838.condExp_indicator_ge_le_div`,
  `Papers.arxiv_2605_11838.condExp_indicator_gt_le_div`: Markov's inequalities.

## Source correspondence

Read against `neurips26_submission.tex` (`arXiv:2605.11838v1`):

* `\label{lemma:young-ineq}`:
  `norm_add_sq_le_young`, `norm_add_sq_le_two_mul`.
* `\label{eq:CS1}`, `\label{lemma:CS2}`:
  `inner_le_norm_mul_norm`, `inner_le_young`.
* `\label{eq:jensen_convex}`, `\label{eq:jensen_concave}`: `jensen_convex_integral`,
  `jensen_concave_integral`, `norm_condExp_sq_le_condExp_norm_sq`,
  `condExp_rpow_ge_rpow_condExp`, `condExp_rpow_le_rpow_condExp`.
* `\label{eq:holder}`: `integral_abs_mul_le_holder`, `condExp_mul_le_condExp_rpow_mul_rpow`,
  `condExp_mul_indicator_le`.
* `\label{eq:markov}`: `prob_abs_ge_le_integral_div`, `condExp_indicator_ge_le_div`,
  `condExp_indicator_gt_le_div`.

## Formalization Notes

None in this module. (Line 803 of the source text writes `\rva \in \R` when stating Jensen for
`g : \R^{m \times n} \to \R`; we formalize Jensen for finite-dimensional normed spaces including
both `\R` and `\R^{m \times n}`.)
-/

public section

noncomputable section

namespace Papers.arxiv_2605_11838

open Filter MeasureTheory Set
open scoped InnerProductSpace ENNReal Topology

section AppendixBInequalities

/-- **Young's Inequality** (Appendix B, `eq:young1`): for any `A, B` in a normed additive group
and `ω > 0`, `‖A + B‖ ^ 2 ≤ (1 + ω) * ‖A‖ ^ 2 + (1 + 1 / ω) * ‖B‖ ^ 2`. -/
theorem norm_add_sq_le_young {E : Type*} [NormedAddCommGroup E]
    {ω : ℝ} (hω : 0 < ω) (A B : E) :
    ‖A + B‖ ^ 2 ≤ (1 + ω) * ‖A‖ ^ 2 + (1 + 1 / ω) * ‖B‖ ^ 2 := by
  have hsqrt_pos : 0 < Real.sqrt ω := Real.sqrt_pos.mpr hω
  have hsq : 0 ≤ (Real.sqrt ω * ‖A‖ - ‖B‖ / Real.sqrt ω) ^ 2 := sq_nonneg _
  have hcross : 2 * ‖A‖ * ‖B‖ ≤ ω * ‖A‖ ^ 2 + (1 / ω) * ‖B‖ ^ 2 := by
    have hexp : (Real.sqrt ω * ‖A‖ - ‖B‖ / Real.sqrt ω) ^ 2 =
        ω * ‖A‖ ^ 2 - 2 * ‖A‖ * ‖B‖ + (1 / ω) * ‖B‖ ^ 2 := by
      rw [sub_sq, mul_pow, div_pow, Real.sq_sqrt hω.le]
      field_simp [hω.ne', hsqrt_pos.ne']
    linarith
  have htri : ‖A + B‖ ^ 2 ≤ (‖A‖ + ‖B‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le A B) 2
  calc ‖A + B‖ ^ 2
      ≤ ‖A‖ ^ 2 + 2 * ‖A‖ * ‖B‖ + ‖B‖ ^ 2 := by linarith [htri]
    _ ≤ ‖A‖ ^ 2 + (ω * ‖A‖ ^ 2 + (1 / ω) * ‖B‖ ^ 2) + ‖B‖ ^ 2 := by linarith
    _ = (1 + ω) * ‖A‖ ^ 2 + (1 + 1 / ω) * ‖B‖ ^ 2 := by ring

/-- **Young's Inequality (`ω = 1` case)** (`eq:young2`): `‖A + B‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 + 2 * ‖B‖ ^ 2`.
-/
theorem norm_add_sq_le_two_mul {E : Type*} [NormedAddCommGroup E] (A B : E) :
    ‖A + B‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 + 2 * ‖B‖ ^ 2 := by
  simpa only [div_one, one_add_one_eq_two] using norm_add_sq_le_young one_pos A B

/-- **Cauchy–Schwarz Inequality** (`eq:CS1`): `⟪A, B⟫_ℝ ≤ ‖A‖ * ‖B‖`. -/
theorem inner_le_norm_mul_norm {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A B : E) : ⟪A, B⟫_ℝ ≤ ‖A‖ * ‖B‖ :=
  real_inner_le_norm A B

/-- **Weighted Cauchy–Schwarz / Young Inequality** (`lemma:CS2`, `eq:CS2`): for `ω > 0`,
`⟪A, B⟫_ℝ ≤ (ω / 2) * ‖A‖ ^ 2 + (1 / (2 * ω)) * ‖B‖ ^ 2`. -/
theorem inner_le_young {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ω : ℝ} (hω : 0 < ω) (A B : E) :
    ⟪A, B⟫_ℝ ≤ (ω / 2) * ‖A‖ ^ 2 + (1 / (2 * ω)) * ‖B‖ ^ 2 := by
  have hsqrt_pos : 0 < Real.sqrt ω := Real.sqrt_pos.mpr hω
  have hsq : 0 ≤ (Real.sqrt ω * ‖A‖ - ‖B‖ / Real.sqrt ω) ^ 2 := sq_nonneg _
  have hcross : ‖A‖ * ‖B‖ ≤ (ω / 2) * ‖A‖ ^ 2 + (1 / (2 * ω)) * ‖B‖ ^ 2 := by
    have hexp : (Real.sqrt ω * ‖A‖ - ‖B‖ / Real.sqrt ω) ^ 2 =
        ω * ‖A‖ ^ 2 - 2 * ‖A‖ * ‖B‖ + (1 / ω) * ‖B‖ ^ 2 := by
      rw [sub_sq, mul_pow, div_pow, Real.sq_sqrt hω.le]
      field_simp [hω.ne', hsqrt_pos.ne']
    have hhalf : 1 / ω * ‖B‖ ^ 2 = 2 * (1 / (2 * ω) * ‖B‖ ^ 2) := by
      field_simp [hω.ne']
    linarith
  exact (inner_le_norm_mul_norm A B).trans hcross

/-- **Jensen's Inequality (Convex)** (`eq:jensen_convex`) on any finite-dimensional real normed
space (covering both `ℝ` and `Matrix (Fin m) (Fin n) ℝ`). -/
theorem jensen_convex_integral {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] {g : E → ℝ} (hg : ConvexOn ℝ univ g) {f : Ω → E}
    (hf : Integrable f μ) (hgf : Integrable (fun ω ↦ g (f ω)) μ) :
    g (∫ ω, f ω ∂μ) ≤ ∫ ω, g (f ω) ∂μ :=
  hg.map_integral_le (ConvexOn.continuousOn isOpen_univ hg) isClosed_univ (by simp) hf hgf

/-- **Jensen's Inequality (Concave)** (`eq:jensen_concave`) on any finite-dimensional real normed
space. -/
theorem jensen_concave_integral {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] {g : E → ℝ} (hg : ConcaveOn ℝ univ g) {f : Ω → E}
    (hf : Integrable f μ) (hgf : Integrable (fun ω ↦ g (f ω)) μ) :
    ∫ ω, g (f ω) ∂μ ≤ g (∫ ω, f ω ∂μ) :=
  hg.le_map_integral (ConcaveOn.continuousOn isOpen_univ hg) isClosed_univ (by simp) hf hgf

/-- Conditional Jensen inequality for squared norm: `‖𝔼[f | m]‖^2 ≤ᵐ 𝔼[‖f‖^2 | m]`. -/
theorem norm_condExp_sq_le_condExp_norm_sq {Ω E : Type*} {m m₀ : MeasurableSpace Ω}
    {μ : @Measure Ω m₀} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : Ω → E} (hf2 : Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ) :
    (fun ω ↦ ‖(μ[f | m]) ω‖ ^ 2) ≤ᵐ[μ] μ[fun ω ↦ ‖f ω‖ ^ 2 | m] := by
  have h := Integrable.norm_condExp_rpow_le (m := m) (p := 2) one_le_two
    (by simpa only [Real.rpow_two] using hf2)
  filter_upwards [h] with ω hω
  simpa only [Real.rpow_two] using hω

private lemma rpow_le_one_add_of_nonneg {x q : ℝ} (hx : 0 ≤ x) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    x ^ q ≤ 1 + x := by
  by_cases hx1 : x ≤ 1
  · have hq : x ^ q ≤ 1 := by
      calc x ^ q ≤ (1 : ℝ) ^ q := Real.rpow_le_rpow hx hx1 hq0
        _ = 1 := Real.one_rpow q
    linarith
  · have hxgt : 1 ≤ x := (not_le.mp hx1).le
    have hq : x ^ q ≤ x := by
      calc x ^ q ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hxgt hq1
        _ = x := Real.rpow_one x
    linarith

private lemma nonneg_le_one_add_rpow {x p : ℝ} (hx : 0 ≤ x) (hp : 1 ≤ p) :
    x ≤ 1 + x ^ p := by
  by_cases hx1 : x ≤ 1
  · linarith [Real.rpow_nonneg hx p]
  · have hxgt : 1 ≤ x := (not_le.mp hx1).le
    have hp' : x ≤ x ^ p := by
      calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
        _ ≤ x ^ p := Real.rpow_le_rpow_of_exponent_le hxgt hp
    linarith

/-- If `0 ≤ᵐ[μ] X` and `X` is integrable with `0 ≤ q ≤ 1`, then `fun ω ↦ X ω ^ q` is integrable
over any probability measure. -/
theorem integrable_rpow_of_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hX0 : 0 ≤ᵐ[μ] X) (hX : Integrable X μ) :
    Integrable (fun ω ↦ X ω ^ q) μ := by
  refine ((integrable_const (1 : ℝ)).add hX).mono'
    (hX.aemeasurable.pow_const q).aestronglyMeasurable ?_
  filter_upwards [hX0] with ω hω
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hω q)]
  exact rpow_le_one_add_of_nonneg hω hq0 hq1

/-- If `0 ≤ᵐ[μ] X`, `X` is a.e.-measurable, `1 ≤ p`, and `X ^ p` is integrable over a probability
measure, then `X` itself is integrable. -/
theorem integrable_of_integrable_rpow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hX0 : 0 ≤ᵐ[μ] X) (hXm : AEStronglyMeasurable X μ)
    (hXp : Integrable (fun ω ↦ X ω ^ p) μ) :
    Integrable X μ := by
  refine ((integrable_const (1 : ℝ)).add hXp).mono' hXm ?_
  filter_upwards [hX0] with ω hω
  rw [Real.norm_of_nonneg hω]
  exact nonneg_le_one_add_rpow hω hp

/-- Conditional Jensen inequality for convex powers `x ↦ x ^ p` (`1 ≤ p`) on `[0, ∞)`. -/
theorem condExp_rpow_ge_rpow_condExp {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {μ : @Measure Ω m₀} [IsProbabilityMeasure μ] {X : Ω → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hX0 : 0 ≤ᵐ[μ] X) (hXm : AEStronglyMeasurable X μ)
    (hXp : Integrable (fun ω ↦ X ω ^ p) μ) :
    (fun ω ↦ (μ[X | m] ω) ^ p) ≤ᵐ[μ] μ[fun ω ↦ X ω ^ p | m] := by
  have hXp_norm : Integrable (fun ω ↦ ‖X ω‖ ^ p) μ := by
    refine hXp.congr ?_
    filter_upwards [hX0] with ω hω
    rw [Real.norm_of_nonneg hω]
  have hX_int : Integrable X μ := integrable_of_integrable_rpow hp hX0 hXm hXp
  have hcond_nonneg : 0 ≤ᵐ[μ] μ[X | m] := condExp_nonneg hX0
  have hj := Integrable.norm_condExp_rpow_le (m := m) hp hXp_norm
  have hcong : μ[fun ω ↦ ‖X ω‖ ^ p | m] =ᵐ[μ] μ[fun ω ↦ X ω ^ p | m] := by
    refine condExp_congr_ae ?_
    filter_upwards [hX0] with ω hω
    rw [Real.norm_of_nonneg hω]
  filter_upwards [hj, hcond_nonneg, hcong] with ω hω hnn heq
  rw [Real.norm_of_nonneg hnn] at hω
  exact hω.trans_eq heq

/-- Conditional Jensen inequality for concave powers `x ↦ x ^ q` (`0 ≤ q ≤ 1`) on `[0, ∞)`. -/
theorem condExp_rpow_le_rpow_condExp {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {μ : @Measure Ω m₀} [IsProbabilityMeasure μ] (hm : m ≤ m₀) {X : Ω → ℝ} {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hX0 : 0 ≤ᵐ[μ] X) (hX : Integrable X μ) :
    μ[fun ω ↦ X ω ^ q | m] ≤ᵐ[μ] fun ω ↦ (μ[X | m] ω) ^ q := by
  have hXq : Integrable (fun ω ↦ X ω ^ q) μ := integrable_rpow_of_integrable hq0 hq1 hX0 hX
  have hconc : ConcaveOn ℝ (Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ q) := Real.concaveOn_rpow hq0 hq1
  have husc : UpperSemicontinuousOn (fun x : ℝ ↦ x ^ q) (Ici (0 : ℝ)) :=
    (Real.continuous_rpow_const hq0).continuousOn.upperSemicontinuousOn
  have hmem : ∀ᵐ ω ∂μ, X ω ∈ Ici (0 : ℝ) := hX0
  exact hconc.condExp_map_le hm husc hmem isClosed_Ici hX hXq

/-- **Hölder's Inequality (Unconditional)** (`eq:holder`): for conjugate exponents `p, q > 1`
with `1 / p + 1 / q = 1`, `∫ |a * b| ≤ (∫ |a|^p)^(1/p) * (∫ |b|^q)^(1/q)`. -/
theorem integral_abs_mul_le_holder {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p q : ℝ} (hpq : p.HolderConjugate q) {a b : Ω → ℝ}
    (ha_meas : AEStronglyMeasurable a μ) (hb_meas : AEStronglyMeasurable b μ)
    (hap : Integrable (fun ω ↦ |a ω| ^ p) μ) (hbq : Integrable (fun ω ↦ |b ω| ^ q) μ) :
    ∫ ω, |a ω * b ω| ∂μ ≤
      (∫ ω, |a ω| ^ p ∂μ) ^ (1 / p) * (∫ ω, |b ω| ^ q ∂μ) ^ (1 / q) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp [hpq.pos]
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hq0 : ENNReal.ofReal q ≠ 0 := by simp [hpq.symm.pos]
  have hq_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hma : MemLp a (ENNReal.ofReal p) μ := by
    rw [← integrable_norm_rpow_iff ha_meas hp0 hp_top, ENNReal.toReal_ofReal hpq.nonneg]
    simpa only [Real.norm_eq_abs] using hap
  have hmb : MemLp b (ENNReal.ofReal q) μ := by
    rw [← integrable_norm_rpow_iff hb_meas hq0 hq_top, ENNReal.toReal_ofReal hpq.symm.nonneg]
    simpa only [Real.norm_eq_abs] using hbq
  simpa only [abs_mul, Real.norm_eq_abs] using integral_mul_norm_le_Lp_mul_Lq hpq hma hmb

/-- **Conditional Hölder's Inequality** for nonnegative random variables `U, V`:
`𝔼[U * V | m] ≤ᵐ (𝔼[U^p | m])^(1/p) * (𝔼[V^q | m])^(1/q)`. -/
theorem condExp_mul_le_condExp_rpow_mul_rpow {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {μ : @Measure Ω m₀} (hm : m ≤ m₀)
    {p q : ℝ} (hpq : p.HolderConjugate q) {U V : Ω → ℝ}
    (hU0 : 0 ≤ᵐ[μ] U) (hV0 : 0 ≤ᵐ[μ] V)
    (hUp : Integrable (fun ω ↦ U ω ^ p) μ) (hVq : Integrable (fun ω ↦ V ω ^ q) μ)
    (hUV : Integrable (fun ω ↦ U ω * V ω) μ) :
    μ[fun ω ↦ U ω * V ω | m] ≤ᵐ[μ] fun ω ↦
      (μ[fun ω' ↦ U ω' ^ p | m] ω) ^ (1 / p) * (μ[fun ω' ↦ V ω' ^ q | m] ω) ^ (1 / q) := by
  let A : Ω → ℝ := fun ω ↦ max 0 (μ[fun ω' ↦ U ω' ^ p | m] ω)
  let B : Ω → ℝ := fun ω ↦ max 0 (μ[fun ω' ↦ V ω' ^ q | m] ω)
  have hA_meas : StronglyMeasurable[m] A :=
    (measurable_const.max (stronglyMeasurable_condExp (m := m)).measurable).stronglyMeasurable
  have hB_meas : StronglyMeasurable[m] B :=
    (measurable_const.max (stronglyMeasurable_condExp (m := m)).measurable).stronglyMeasurable
  have hA_nn : ∀ ω, 0 ≤ A ω := fun ω ↦ le_max_left 0 _
  have hB_nn : ∀ ω, 0 ≤ B ω := fun ω ↦ le_max_left 0 _
  have hcond_Up_nn : 0 ≤ᵐ[μ] μ[fun ω' ↦ U ω' ^ p | m] := by
    refine condExp_nonneg ?_
    filter_upwards [hU0] with ω hω
    exact Real.rpow_nonneg hω p
  have hcond_Vq_nn : 0 ≤ᵐ[μ] μ[fun ω' ↦ V ω' ^ q | m] := by
    refine condExp_nonneg ?_
    filter_upwards [hV0] with ω hω
    exact Real.rpow_nonneg hω q
  have hstep : ∀ n : ℕ, μ[fun ω ↦ U ω * V ω | m] ≤ᵐ[μ] fun ω ↦
      (A ω + ((n : ℝ) + 1)⁻¹) ^ (1 / p) * (B ω + ((n : ℝ) + 1)⁻¹) ^ (1 / q) := by
    intro n
    set δ : ℝ := ((n : ℝ) + 1)⁻¹
    have hδ : 0 < δ := by positivity
    let Aδ : Ω → ℝ := fun ω ↦ (A ω + δ) ^ (1 / p)
    let Bδ : Ω → ℝ := fun ω ↦ (B ω + δ) ^ (1 / q)
    have hAδ_pos : ∀ ω, 0 < Aδ ω := fun ω ↦ Real.rpow_pos_of_pos (by linarith [hA_nn ω]) _
    have hBδ_pos : ∀ ω, 0 < Bδ ω := fun ω ↦ Real.rpow_pos_of_pos (by linarith [hB_nn ω]) _
    have hAδ_meas : StronglyMeasurable[m] Aδ :=
      ((hA_meas.measurable.add measurable_const).pow_const (1 / p)).stronglyMeasurable
    have hBδ_meas : StronglyMeasurable[m] Bδ :=
      ((hB_meas.measurable.add measurable_const).pow_const (1 / q)).stronglyMeasurable
    let wUV : Ω → ℝ := fun ω ↦ (Aδ ω)⁻¹ * (Bδ ω)⁻¹
    let wU : Ω → ℝ := fun ω ↦ p⁻¹ * (A ω + δ)⁻¹
    let wV : Ω → ℝ := fun ω ↦ q⁻¹ * (B ω + δ)⁻¹
    have hwUV_meas : StronglyMeasurable[m] wUV :=
      (hAδ_meas.measurable.inv.mul hBδ_meas.measurable.inv).stronglyMeasurable
    have hwU_meas : StronglyMeasurable[m] wU :=
      (measurable_const.mul (hA_meas.measurable.add measurable_const).inv).stronglyMeasurable
    have hwV_meas : StronglyMeasurable[m] wV :=
      (measurable_const.mul (hB_meas.measurable.add measurable_const).inv).stronglyMeasurable
    have hwUV_bdd : ∀ ω, ‖wUV ω‖ ≤ (δ ^ (1 / p))⁻¹ * (δ ^ (1 / q))⁻¹ := by
      intro ω
      have hp0 : 0 ≤ 1 / p := div_nonneg zero_le_one hpq.nonneg
      have hq0 : 0 ≤ 1 / q := div_nonneg zero_le_one hpq.symm.nonneg
      have h1 : (Aδ ω)⁻¹ ≤ (δ ^ (1 / p))⁻¹ := by
        rw [inv_le_inv₀ (hAδ_pos ω) (Real.rpow_pos_of_pos hδ _)]
        exact Real.rpow_le_rpow hδ.le (by linarith [hA_nn ω]) hp0
      have h2 : (Bδ ω)⁻¹ ≤ (δ ^ (1 / q))⁻¹ := by
        rw [inv_le_inv₀ (hBδ_pos ω) (Real.rpow_pos_of_pos hδ _)]
        exact Real.rpow_le_rpow hδ.le (by linarith [hB_nn ω]) hq0
      rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (hAδ_pos ω).le)
        (inv_nonneg.mpr (hBδ_pos ω).le))]
      exact mul_le_mul h1 h2 (inv_nonneg.mpr (hBδ_pos ω).le)
        (inv_nonneg.mpr (Real.rpow_nonneg hδ.le _))
    have hwU_bdd : ∀ ω, ‖wU ω‖ ≤ p⁻¹ * δ⁻¹ := by
      intro ω
      rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hpq.nonneg)
        (inv_nonneg.mpr (by linarith [hA_nn ω])))]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hpq.nonneg)
      exact (inv_le_inv₀ (by linarith [hA_nn ω]) hδ).mpr (by linarith [hA_nn ω])
    have hwV_bdd : ∀ ω, ‖wV ω‖ ≤ q⁻¹ * δ⁻¹ := by
      intro ω
      rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hpq.symm.nonneg)
        (inv_nonneg.mpr (by linarith [hB_nn ω])))]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hpq.symm.nonneg)
      exact (inv_le_inv₀ (by linarith [hB_nn ω]) hδ).mpr (by linarith [hB_nn ω])
    have hInt_L : Integrable (fun ω ↦ wUV ω * (U ω * V ω)) μ :=
      hUV.bdd_mul (hwUV_meas.mono hm).aestronglyMeasurable (Eventually.of_forall hwUV_bdd)
    have hInt_U : Integrable (fun ω ↦ wU ω * U ω ^ p) μ :=
      hUp.bdd_mul (hwU_meas.mono hm).aestronglyMeasurable (Eventually.of_forall hwU_bdd)
    have hInt_V : Integrable (fun ω ↦ wV ω * V ω ^ q) μ :=
      hVq.bdd_mul (hwV_meas.mono hm).aestronglyMeasurable (Eventually.of_forall hwV_bdd)
    have hpt : (fun ω ↦ wUV ω * (U ω * V ω)) ≤ᵐ[μ]
        (fun ω ↦ wU ω * U ω ^ p + wV ω * V ω ^ q) := by
      filter_upwards [hU0, hV0] with ω hUω hVω
      have hy := Real.young_inequality_of_nonneg
        (div_nonneg hUω (hAδ_pos ω).le) (div_nonneg hVω (hBδ_pos ω).le) hpq
      have hLHS : wUV ω * (U ω * V ω) = (U ω / Aδ ω) * (V ω / Bδ ω) := by
        simp only [wUV, div_eq_mul_inv]; ring
      have hUpow : (U ω / Aδ ω) ^ p / p = wU ω * U ω ^ p := by
        rw [Real.div_rpow hUω (hAδ_pos ω).le]
        have hAp : Aδ ω ^ p = A ω + δ := by
          dsimp [Aδ]
          rw [← Real.rpow_mul (by linarith [hA_nn ω]), one_div_mul_cancel hpq.ne_zero,
            Real.rpow_one]
        rw [hAp, div_eq_mul_inv, div_eq_mul_inv]
        dsimp [wU]; ring
      have hVpow : (V ω / Bδ ω) ^ q / q = wV ω * V ω ^ q := by
        rw [Real.div_rpow hVω (hBδ_pos ω).le]
        have hBq : Bδ ω ^ q = B ω + δ := by
          dsimp [Bδ]
          rw [← Real.rpow_mul (by linarith [hB_nn ω]), one_div_mul_cancel hpq.symm.ne_zero,
            Real.rpow_one]
        rw [hBq, div_eq_mul_inv, div_eq_mul_inv]
        dsimp [wV]; ring
      linarith
    have hmono := condExp_mono hInt_L (hInt_U.add hInt_V) hpt (m := m)
    have hadd := condExp_add hInt_U hInt_V m
    have hpullL : μ[fun ω ↦ wUV ω * (U ω * V ω) | m] =ᵐ[μ]
        fun ω ↦ wUV ω * μ[fun ω ↦ U ω * V ω | m] ω :=
      condExp_mul_of_stronglyMeasurable_left hwUV_meas hInt_L hUV
    have hpullU : μ[fun ω ↦ wU ω * U ω ^ p | m] =ᵐ[μ]
        fun ω ↦ wU ω * μ[fun ω ↦ U ω ^ p | m] ω :=
      condExp_mul_of_stronglyMeasurable_left hwU_meas hInt_U hUp
    have hpullV : μ[fun ω ↦ wV ω * V ω ^ q | m] =ᵐ[μ]
        fun ω ↦ wV ω * μ[fun ω ↦ V ω ^ q | m] ω :=
      condExp_mul_of_stronglyMeasurable_left hwV_meas hInt_V hVq
    filter_upwards [hmono, hadd, hpullL, hpullU, hpullV, hcond_Up_nn, hcond_Vq_nn] with
      ω h1 h2 h3 h4 h5 hUp_nn hVq_nn
    have hL' : wUV ω * (μ[fun ω ↦ U ω * V ω | m]) ω ≤
        wU ω * (μ[fun ω ↦ U ω ^ p | m]) ω + wV ω * (μ[fun ω ↦ V ω ^ q | m]) ω := by
      have h1' : (μ[fun ω ↦ wUV ω * (U ω * V ω) | m]) ω ≤
          (μ[fun ω ↦ wU ω * U ω ^ p | m]) ω + (μ[fun ω ↦ wV ω * V ω ^ q | m]) ω := by
        simpa only [Pi.add_apply] using h1.trans_eq h2
      simpa only [h3, h4, h5] using h1'
    have hAeq : (μ[fun ω' ↦ U ω' ^ p | m]) ω = A ω := (max_eq_right hUp_nn).symm
    have hBeq : (μ[fun ω' ↦ V ω' ^ q | m]) ω = B ω := (max_eq_right hVq_nn).symm
    have hUle1 : wU ω * A ω ≤ p⁻¹ := by
      have hle : (A ω + δ)⁻¹ * A ω ≤ 1 := by
        rw [mul_comm, ← div_eq_mul_inv, div_le_one (by linarith [hA_nn ω])]
        linarith
      calc wU ω * A ω = p⁻¹ * ((A ω + δ)⁻¹ * A ω) := by dsimp [wU]; ring
        _ ≤ p⁻¹ * 1 := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpq.nonneg)
        _ = p⁻¹ := mul_one _
    have hVle1 : wV ω * B ω ≤ q⁻¹ := by
      have hle : (B ω + δ)⁻¹ * B ω ≤ 1 := by
        rw [mul_comm, ← div_eq_mul_inv, div_le_one (by linarith [hB_nn ω])]
        linarith
      calc wV ω * B ω = q⁻¹ * ((B ω + δ)⁻¹ * B ω) := by dsimp [wV]; ring
        _ ≤ q⁻¹ * 1 := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpq.symm.nonneg)
        _ = q⁻¹ := mul_one _
    have hinv1 : wUV ω * (μ[fun ω ↦ U ω * V ω | m]) ω ≤ 1 := by
      rw [hAeq, hBeq] at hL'
      linarith [hpq.inv_add_inv_eq_one]
    have hprod_pos : 0 < Aδ ω * Bδ ω := mul_pos (hAδ_pos ω) (hBδ_pos ω)
    have hmul := mul_le_mul_of_nonneg_left hinv1 hprod_pos.le
    have hcancel : (Aδ ω * Bδ ω) * (wUV ω * (μ[fun ω ↦ U ω * V ω | m]) ω) =
        (μ[fun ω ↦ U ω * V ω | m]) ω := by
      dsimp [wUV]
      field_simp [(hAδ_pos ω).ne', (hBδ_pos ω).ne']
    rw [hcancel, mul_one] at hmul
    exact hmul
  have hstep' : ∀ᵐ ω ∂μ, ∀ n : ℕ, (μ[fun ω ↦ U ω * V ω | m]) ω ≤
      (A ω + ((n : ℝ) + 1)⁻¹) ^ (1 / p) * (B ω + ((n : ℝ) + 1)⁻¹) ^ (1 / q) :=
    ae_all_iff.mpr hstep
  filter_upwards [hstep', hcond_Up_nn, hcond_Vq_nn] with ω hω hUp_nn hVq_nn
  have hAeq : A ω = (μ[fun ω' ↦ U ω' ^ p | m]) ω := max_eq_right hUp_nn
  have hBeq : B ω = (μ[fun ω' ↦ V ω' ^ q | m]) ω := max_eq_right hVq_nn
  have hp0 : (0 : ℝ) ≤ 1 / p := div_nonneg zero_le_one hpq.nonneg
  have hq0 : (0 : ℝ) ≤ 1 / q := div_nonneg zero_le_one hpq.symm.nonneg
  have htend : Tendsto (fun n : ℕ ↦
      (A ω + ((n : ℝ) + 1)⁻¹) ^ (1 / p) * (B ω + ((n : ℝ) + 1)⁻¹) ^ (1 / q))
      atTop (𝓝 (A ω ^ (1 / p) * B ω ^ (1 / q))) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
        (tendsto_inv_atTop_nhds_zero_nat :
          Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0)).comp (tendsto_add_atTop_nat 1)
    have h1 : Tendsto (fun n : ℕ ↦ A ω + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (A ω + 0)) :=
      tendsto_const_nhds.add hinv
    have h2 : Tendsto (fun n : ℕ ↦ B ω + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (B ω + 0)) :=
      tendsto_const_nhds.add hinv
    rw [add_zero] at h1 h2
    exact ((Real.continuous_rpow_const hp0).continuousAt.tendsto.comp h1).mul
      ((Real.continuous_rpow_const hq0).continuousAt.tendsto.comp h2)
  have hlim : (μ[fun ω' ↦ U ω' * V ω' | m]) ω ≤ A ω ^ (1 / p) * B ω ^ (1 / q) :=
    ge_of_tendsto htend (Eventually.of_forall hω)
  rwa [hAeq, hBeq] at hlim

/-- Conditional Hölder corollary for an indicator function `s.indicator 1`: for `1 < α`,
`𝔼[U * 1_s | m] ≤ᵐ (𝔼[U^α | m])^(1/α) * (𝔼[1_s | m])^(1 - 1/α)`. -/
theorem condExp_mul_indicator_le {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {μ : @Measure Ω m₀} [IsProbabilityMeasure μ] (hm : m ≤ m₀)
    {α : ℝ} (hα : 1 < α) {U : Ω → ℝ} {s : Set Ω} (hs : MeasurableSet s)
    (hU0 : 0 ≤ᵐ[μ] U) (hUα : Integrable (fun ω ↦ U ω ^ α) μ) (hU : Integrable U μ) :
    μ[fun ω ↦ U ω * s.indicator (fun _ ↦ (1 : ℝ)) ω | m] ≤ᵐ[μ]
      fun ω ↦ (μ[fun ω' ↦ U ω' ^ α | m] ω) ^ (1 / α) *
        (μ[s.indicator (fun _ ↦ (1 : ℝ)) | m] ω) ^ (1 - 1 / α) := by
  set q : ℝ := α / (α - 1)
  have hpq : α.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hα).mpr rfl
  let V : Ω → ℝ := s.indicator (fun _ ↦ (1 : ℝ))
  have hV0 : 0 ≤ᵐ[μ] V :=
    Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
  have hVq_eq : (fun ω ↦ V ω ^ q) = V := by
    ext ω
    by_cases hω : ω ∈ s
    · simp [V, hω]
    · simp [V, hω, Real.zero_rpow hpq.symm.ne_zero]
  have hV_int : Integrable V μ := (integrable_const (1 : ℝ)).indicator hs
  have hVq : Integrable (fun ω ↦ V ω ^ q) μ := by simpa only [hVq_eq] using hV_int
  have hUV : Integrable (fun ω ↦ U ω * V ω) μ := by
    have heq : (fun ω ↦ U ω * V ω) = s.indicator U := by
      ext ω
      by_cases hω : ω ∈ s <;> simp [V, hω]
    rw [heq]
    exact hU.indicator hs
  have hcond := condExp_mul_le_condExp_rpow_mul_rpow hm hpq hU0 hV0 hUα hVq hUV
  have h1q : 1 / q = 1 - 1 / α := by
    have hsum := hpq.inv_add_inv_eq_one
    simp only [one_div]
    linarith
  simpa only [V, hVq_eq, h1q] using hcond

/-- **Markov's Inequality (Unconditional)** (`eq:markov`): for `ε > 0`,
`μ.real {ω | ε ≤ |a ω|} ≤ (∫ ω, |a ω| ∂μ) / ε`. -/
theorem prob_abs_ge_le_integral_div {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a : Ω → ℝ} (ha : Integrable a μ) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ |a ω|} ≤ (∫ ω, |a ω| ∂μ) / ε := by
  have hm := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω ↦ abs_nonneg (a ω))
    ha.abs ε
  exact (le_div_iff₀' hε).mpr hm

/-- **Conditional Markov Inequality (`≤`)**: for `0 ≤ᵐ X`, integrable `X`, and `ε > 0`,
`𝔼[1_{ε ≤ X} | m] ≤ᵐ (1 / ε) • 𝔼[X | m]`. -/
theorem condExp_indicator_ge_le_div {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {μ : @Measure Ω m₀} [IsFiniteMeasure μ] {X : Ω → ℝ} (hX0 : 0 ≤ᵐ[μ] X) (hX : Integrable X μ)
    {ε : ℝ} (hε : 0 < ε) (hs : MeasurableSet {ω | ε ≤ X ω}) :
    μ[{ω | ε ≤ X ω}.indicator (fun _ ↦ (1 : ℝ)) | m] ≤ᵐ[μ] (1 / ε) • μ[X | m] := by
  have h1 : Integrable ({ω | ε ≤ X ω}.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hs
  have hpt : {ω | ε ≤ X ω}.indicator (fun _ ↦ (1 : ℝ)) ≤ᵐ[μ] (1 / ε) • X := by
    filter_upwards [hX0] with ω hω
    by_cases h : ε ≤ X ω
    · simp only [Set.indicator, Set.mem_ofPred_eq, h, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
        one_div]
      exact (one_le_inv_mul₀ hε).mpr h
    · simp only [Set.indicator, Set.mem_ofPred_eq, h, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
        one_div]
      exact mul_nonneg (inv_nonneg.mpr hε.le) hω
  exact (condExp_mono h1 (hX.smul (1 / ε)) hpt).trans_eq (condExp_smul (1 / ε) X m)

/-- **Conditional Markov Inequality (`<`)**: for `0 ≤ᵐ X`, integrable `X`, and `ε > 0`,
`𝔼[1_{ε < X} | m] ≤ᵐ (1 / ε) • 𝔼[X | m]`. -/
theorem condExp_indicator_gt_le_div {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {μ : @Measure Ω m₀} [IsFiniteMeasure μ] {X : Ω → ℝ} (hX0 : 0 ≤ᵐ[μ] X) (hX : Integrable X μ)
    {ε : ℝ} (hε : 0 < ε) (hs : MeasurableSet {ω | ε < X ω}) :
    μ[{ω | ε < X ω}.indicator (fun _ ↦ (1 : ℝ)) | m] ≤ᵐ[μ] (1 / ε) • μ[X | m] := by
  have h1 : Integrable ({ω | ε < X ω}.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hs
  have hpt : {ω | ε < X ω}.indicator (fun _ ↦ (1 : ℝ)) ≤ᵐ[μ] (1 / ε) • X := by
    filter_upwards [hX0] with ω hω
    by_cases h : ε < X ω
    · simp only [Set.indicator, Set.mem_ofPred_eq, h, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
        one_div]
      exact (one_le_inv_mul₀ hε).mpr h.le
    · simp only [Set.indicator, Set.mem_ofPred_eq, h, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
        one_div]
      exact mul_nonneg (inv_nonneg.mpr hε.le) hω
  exact (condExp_mono h1 (hX.smul (1 / ε)) hpt).trans_eq (condExp_smul (1 / ε) X m)

end AppendixBInequalities

end Papers.arxiv_2605_11838

end
