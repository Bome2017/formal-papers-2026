module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
TaeHo Yoon and Nicolas Loizou, "Direct Acceleration of Stochastic Root-Finding Without Variance
Reduction and Regularization", arXiv:2608.12043, https://arxiv.org/abs/2608.12043. Original paper
copyright (c) 2026 TaeHo Yoon and Nicolas Loizou, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Papers.arxiv_2608_12043.Algebraic
public import Papers.arxiv_2608_12043.Operators

import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic

/-!
# Stochastic Oracle Model and Mini-Batch Averaging (`arXiv:2608.12043`)

Measure-theoretic stochastic oracle model and i.i.d. mini-batch operators for Yoon and Loizou
(`arXiv:2608.12043`):

- Elementary $L^2$ expectation inequalities (`Papers.arxiv_2608_12043.integral_inner_le_sqrt_mul`,
  `Papers.arxiv_2608_12043.sq_integral_norm_le_integral_norm_sq`, and $L^2$ integrability
  closure lemmas).
- **Assumption 3.1** (`assumption:stochastic-operator-oracle`): unbiasedness and bounded variance
  of a stochastic operator oracle $\widehat{\mathbb{F}}(x; \xi)$ over a probability space
  $(\Xi, \nu)$ (`Papers.arxiv_2608_12043.IsStochasticOracle`).
- **Assumption 3.2** (`assumption:cocoercivity-in-expectation`): cocoercivity in expectation
  $\langle \mathbb{F}(x) - \mathbb{F}(y), x - y \rangle \ge
  \mathbb{E}[\frac{1}{L} \|\widehat{\mathbb{F}}(x; \xi) - \widehat{\mathbb{F}}(y; \xi)\|^2]$
  (`Papers.arxiv_2608_12043.IsCocoerciveInExpectation`), together with deterministic cocoercivity
  (`Papers.arxiv_2608_12043.IsCocoerciveInExpectation.isCocoercive`) and the three canonical
  realizations from Section 3.2
  (`Papers.arxiv_2608_12043.isCocoerciveInExpectation_additiveNoise`,
  `Papers.arxiv_2608_12043.isCocoerciveInExpectation_of_pointwise_isCocoercive`,
  `Papers.arxiv_2608_12043.isCocoerciveInExpectation_of_pointwise_stronglyMonotone_lipschitz`).
- **Mini-batch operators** (`Papers.arxiv_2608_12043.miniBatchOp`,
  `Papers.arxiv_2608_12043.miniBatchT`, `Papers.arxiv_2608_12043.miniBatchMeasure`,
  `arxiv.tex`, lines 300–303): exact unbiasedness
  (`Papers.arxiv_2608_12043.integral_miniBatchOp`),
  variance reduction by $1 / B$ (`Papers.arxiv_2608_12043.integral_norm_miniBatchOp_sub_sq_le`),
  preservation of cocoercivity in expectation
  (`Papers.arxiv_2608_12043.isCocoerciveInExpectation_miniBatchOp`), square-nonexpansivity in
  expectation (`Papers.arxiv_2608_12043.integral_norm_miniBatchT_sub_sq_le_sq_norm`), and
  independent-copy bound (`Papers.arxiv_2608_12043.integral_norm_independent_copy_diff_sq_le`).

## Main declarations

- `Papers.arxiv_2608_12043.sq_integral_norm_le_integral_norm_sq`,
  `Papers.arxiv_2608_12043.integrable_norm_of_integrable_norm_sq`,
  `Papers.arxiv_2608_12043.integrable_of_integrable_norm_sq`,
  `Papers.arxiv_2608_12043.integrable_norm_add_sq`,
  `Papers.arxiv_2608_12043.integrable_norm_sub_sq`,
  `Papers.arxiv_2608_12043.integrable_norm_sum_smul_sq`,
  `Papers.arxiv_2608_12043.integrable_norm_const_sq`,
  `Papers.arxiv_2608_12043.integral_inner_le_sqrt_mul`,
  `Papers.arxiv_2608_12043.integral_inner_const_left`,
  `Papers.arxiv_2608_12043.integral_inner_const_right`,
  `Papers.arxiv_2608_12043.integrable_inner_of_integrable_norm_sq`
- `Papers.arxiv_2608_12043.IsStochasticOracle`,
  `Papers.arxiv_2608_12043.isStochasticOracle_def`,
  `Papers.arxiv_2608_12043.IsStochasticOracle.integrable`,
  `Papers.arxiv_2608_12043.IsStochasticOracle.integrable_error_norm_sq`
- `Papers.arxiv_2608_12043.IsCocoerciveInExpectation`,
  `Papers.arxiv_2608_12043.isCocoerciveInExpectation_def`,
  `Papers.arxiv_2608_12043.IsCocoerciveInExpectation.isCocoercive`,
  `Papers.arxiv_2608_12043.isCocoerciveInExpectation_additiveNoise`,
  `Papers.arxiv_2608_12043.isCocoerciveInExpectation_of_pointwise_isCocoercive`,
  `Papers.arxiv_2608_12043.isCocoerciveInExpectation_of_pointwise_stronglyMonotone_lipschitz`
- `Papers.arxiv_2608_12043.miniBatchOp`, `Papers.arxiv_2608_12043.miniBatchOp_def`,
  `Papers.arxiv_2608_12043.miniBatchT`, `Papers.arxiv_2608_12043.miniBatchT_def`,
  `Papers.arxiv_2608_12043.miniBatchMeasure`, `Papers.arxiv_2608_12043.miniBatchMeasure_def`,
  `Papers.arxiv_2608_12043.measurePreserving_eval_miniBatchMeasure`,
  `Papers.arxiv_2608_12043.measurePreserving_eval_pair_miniBatchMeasure`,
  `Papers.arxiv_2608_12043.aestronglyMeasurable_miniBatchOp`,
  `Papers.arxiv_2608_12043.integrable_norm_sq_miniBatchOp`,
  `Papers.arxiv_2608_12043.integral_miniBatchOp`,
  `Papers.arxiv_2608_12043.integral_norm_miniBatchOp_sub_sq_le`,
  `Papers.arxiv_2608_12043.isStochasticOracle_miniBatchOp`,
  `Papers.arxiv_2608_12043.isCocoerciveInExpectation_miniBatchOp`,
  `Papers.arxiv_2608_12043.integral_miniBatchT`,
  `Papers.arxiv_2608_12043.integral_norm_miniBatchT_sub_sq_le`,
  `Papers.arxiv_2608_12043.integral_norm_miniBatchT_sub_sq_le_sq_norm`,
  `Papers.arxiv_2608_12043.integral_norm_independent_copy_diff_sq_le`

## Source correspondence

- Assumption 3.1 (`assumption:stochastic-operator-oracle`, `arxiv.tex`, lines 275–283):
  `Papers.arxiv_2608_12043.IsStochasticOracle`.
- Assumption 3.2 (`assumption:cocoercivity-in-expectation`, `arxiv.tex`, lines 287–298):
  `Papers.arxiv_2608_12043.IsCocoerciveInExpectation` and its three cases (i)–(iii).
- Section 3.2 mini-batch properties (`arxiv.tex`, lines 300–304):
  `Papers.arxiv_2608_12043.miniBatchOp`, `Papers.arxiv_2608_12043.miniBatchT`,
  `Papers.arxiv_2608_12043.integral_miniBatchOp`,
  `Papers.arxiv_2608_12043.integral_norm_miniBatchOp_sub_sq_le`,
  `Papers.arxiv_2608_12043.isCocoerciveInExpectation_miniBatchOp`,
  `Papers.arxiv_2608_12043.integral_norm_miniBatchT_sub_sq_le_sq_norm`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_12043

open Finset MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace BigOperators ENNReal NNReal

/-! ### Elementary $L^2$ Expectation Inequalities -/

section L2Inequalities

section NormedOnly

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [NormedAddCommGroup E]

/-- Jensen's inequality for expected norms on a probability space:
$(\mathbb{E}[\|X\|])^2 \le \mathbb{E}[\|X\|^2]$. -/
theorem sq_integral_norm_le_integral_norm_sq [IsProbabilityMeasure μ] {X : Ω → E}
    (hX_int : Integrable (fun ω ↦ ‖X ω‖) μ) (hX_sq : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ) :
    (∫ ω, ‖X ω‖ ∂μ) ^ 2 ≤ ∫ ω, ‖X ω‖ ^ 2 ∂μ := by
  set m : ℝ := ∫ ω, ‖X ω‖ ∂μ
  have hpt : ∀ ω, 0 ≤ ‖X ω‖ ^ 2 - 2 * m * ‖X ω‖ + m ^ 2 := fun ω ↦ by
    have h := sq_nonneg (‖X ω‖ - m)
    linarith
  have hint1 : Integrable (fun ω ↦ ‖X ω‖ ^ 2 - 2 * m * ‖X ω‖) μ :=
    hX_sq.sub (hX_int.const_mul (2 * m))
  have h0 : 0 ≤ ∫ ω, (‖X ω‖ ^ 2 - 2 * m * ‖X ω‖ + m ^ 2) ∂μ := integral_nonneg hpt
  rw [integral_add hint1 (integrable_const (m ^ 2)),
    integral_sub hX_sq (hX_int.const_mul (2 * m)),
    integral_const_mul, integral_const, probReal_univ, one_smul] at h0
  change 0 ≤ (∫ ω, ‖X ω‖ ^ 2 ∂μ) - 2 * m * m + m ^ 2 at h0
  nlinarith

/-- Integrability of $x \mapsto \|X(x)\|$ from $L^2$ integrability on a finite measure space. -/
theorem integrable_norm_of_integrable_norm_sq [IsFiniteMeasure μ] {X : Ω → E}
    (hmeas : AEStronglyMeasurable X μ) (hsq : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ) :
    Integrable (fun ω ↦ ‖X ω‖) μ := by
  have hdom : Integrable (fun ω ↦ ‖X ω‖ ^ 2 + 1) μ := hsq.add (integrable_const 1)
  refine hdom.mono' hmeas.norm (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  change ‖X ω‖ ≤ ‖X ω‖ ^ 2 + 1
  nlinarith [sq_nonneg (‖X ω‖ - 1)]

/-- Integrability of $X$ from $L^2$ integrability on a finite measure space. -/
theorem integrable_of_integrable_norm_sq [IsFiniteMeasure μ] {X : Ω → E}
    (hmeas : AEStronglyMeasurable X μ) (hsq : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ) :
    Integrable X μ :=
  (integrable_norm_iff hmeas).mp (integrable_norm_of_integrable_norm_sq hmeas hsq)

/-- Integrability of $\|X + Y\|^2$ from $L^2$ integrability of $X$ and $Y$. -/
theorem integrable_norm_add_sq {X Y : Ω → E}
    (hX_m : AEStronglyMeasurable X μ) (hY_m : AEStronglyMeasurable Y μ)
    (hX_sq : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ) (hY_sq : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) μ) :
    Integrable (fun ω ↦ ‖X ω + Y ω‖ ^ 2) μ := by
  refine ((hX_sq.const_mul 2).add (hY_sq.const_mul 2)).mono'
    ((hX_m.add hY_m).norm.pow 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  change ‖X ω + Y ω‖ ^ 2 ≤ 2 * ‖X ω‖ ^ 2 + 2 * ‖Y ω‖ ^ 2
  have htri : ‖X ω + Y ω‖ ≤ ‖X ω‖ + ‖Y ω‖ := norm_add_le _ _
  have hsq : ‖X ω + Y ω‖ ^ 2 ≤ (‖X ω‖ + ‖Y ω‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖X ω‖ - ‖Y ω‖)]

/-- Integrability of $\|X - Y\|^2$ from $L^2$ integrability of $X$ and $Y$. -/
theorem integrable_norm_sub_sq {X Y : Ω → E}
    (hX_m : AEStronglyMeasurable X μ) (hY_m : AEStronglyMeasurable Y μ)
    (hX_sq : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ) (hY_sq : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) μ) :
    Integrable (fun ω ↦ ‖X ω - Y ω‖ ^ 2) μ := by
  have h := integrable_norm_add_sq hX_m hY_m.neg hX_sq (by simpa [norm_neg] using hY_sq)
  simpa [sub_eq_add_neg] using h

/-- Integrability of $\left\|\sum_{i \in s} c_i X_i\right\|^2$ for finitely many $L^2$ random
vectors. -/
theorem integrable_norm_sum_smul_sq [NormedSpace ℝ E] {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (X : ι → Ω → E)
    (hmeas : ∀ i ∈ s, AEStronglyMeasurable (X i) μ)
    (hsq : ∀ i ∈ s, Integrable (fun ω ↦ ‖X i ω‖ ^ 2) μ) :
    Integrable (fun ω ↦ ‖∑ i ∈ s, c i • X i ω‖ ^ 2) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have h1_m : AEStronglyMeasurable (fun ω ↦ c a • X a ω) μ :=
      (hmeas a (Finset.mem_insert_self a t)).const_smul (c a)
    have h1_sq : Integrable (fun ω ↦ ‖c a • X a ω‖ ^ 2) μ := by
      have heq : (fun ω ↦ ‖c a • X a ω‖ ^ 2) = fun ω ↦ (c a) ^ 2 * ‖X a ω‖ ^ 2 := by
        ext ω
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [heq]
      exact (hsq a (Finset.mem_insert_self a t)).const_mul _
    have h2_m : AEStronglyMeasurable (fun ω ↦ ∑ i ∈ t, c i • X i ω) μ := by
      refine Finset.aestronglyMeasurable_fun_sum t fun i hi ↦ ?_
      exact (hmeas i (Finset.mem_insert_of_mem hi)).const_smul (c i)
    have h2_sq : Integrable (fun ω ↦ ‖∑ i ∈ t, c i • X i ω‖ ^ 2) μ :=
      ih (fun i hi ↦ hmeas i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hsq i (Finset.mem_insert_of_mem hi))
    have hadd := integrable_norm_add_sq h1_m h2_m h1_sq h2_sq
    simpa [Finset.sum_insert ha] using hadd

/-- Integrability of $\|c\|^2$ on a finite measure space. -/
theorem integrable_norm_const_sq [IsFiniteMeasure μ] (c : E) :
    Integrable (fun _ : Ω ↦ ‖c‖ ^ 2) μ :=
  integrable_const _

end NormedOnly

section InnerProduct

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Cauchy–Schwarz inequality for expected inner products:
$\mathbb{E}[\langle X, Y \rangle] \le \sqrt{\mathbb{E}[\|X\|^2] \cdot \mathbb{E}[\|Y\|^2]}$. -/
theorem integral_inner_le_sqrt_mul {X Y : Ω → E}
    (hXY : Integrable (fun ω ↦ ⟪X ω, Y ω⟫_ℝ) μ)
    (hX_sq : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ) (hY_sq : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) μ) :
    ∫ ω, ⟪X ω, Y ω⟫_ℝ ∂μ ≤
      Real.sqrt ((∫ ω, ‖X ω‖ ^ 2 ∂μ) * (∫ ω, ‖Y ω‖ ^ 2 ∂μ)) := by
  set a : ℝ := ∫ ω, ‖X ω‖ ^ 2 ∂μ
  set b : ℝ := ∫ ω, ‖Y ω‖ ^ 2 ∂μ
  have ha : 0 ≤ a := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * a - 2 * t * (∫ ω, ⟪X ω, Y ω⟫_ℝ ∂μ) + b := by
    intro t
    have hpt : ∀ ω, 0 ≤ t ^ 2 * ‖X ω‖ ^ 2 - 2 * t * ⟪X ω, Y ω⟫_ℝ + ‖Y ω‖ ^ 2 := fun ω ↦ by
      have h := sq_nonneg ‖t • X ω - Y ω‖
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_left] at h
      linarith
    have hint1 : Integrable (fun ω ↦ t ^ 2 * ‖X ω‖ ^ 2 - 2 * t * ⟪X ω, Y ω⟫_ℝ) μ :=
      (hX_sq.const_mul (t ^ 2)).sub (hXY.const_mul (2 * t))
    have h0 : 0 ≤ ∫ ω, (t ^ 2 * ‖X ω‖ ^ 2 - 2 * t * ⟪X ω, Y ω⟫_ℝ + ‖Y ω‖ ^ 2) ∂μ :=
      integral_nonneg hpt
    rw [integral_add hint1 hY_sq, integral_sub (hX_sq.const_mul (t ^ 2)) (hXY.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at h0
    exact h0
  rcases eq_or_lt_of_le ha with ha0 | ha_pos
  · have hzero : ∫ ω, ⟪X ω, Y ω⟫_ℝ ∂μ = 0 := by
      by_contra hne
      have h := hquad ((b + 1) / (2 * ∫ ω, ⟪X ω, Y ω⟫_ℝ ∂μ))
      rw [← ha0, mul_zero, zero_sub] at h
      have h2 : 2 * ∫ ω, ⟪X ω, Y ω⟫_ℝ ∂μ ≠ 0 := mul_ne_zero two_ne_zero hne
      have hcancel : 2 * ((b + 1) / (2 * ∫ ω, ⟪X ω, Y ω⟫_ℝ ∂μ)) * ∫ ω, ⟪X ω, Y ω⟫_ℝ ∂μ =
          b + 1 := by
        field_simp [h2]
      linarith
    rw [hzero]
    exact Real.sqrt_nonneg _
  · have hdisc : (∫ ω, ⟪X ω, Y ω⟫_ℝ ∂μ) ^ 2 ≤ a * b := by
      have h := hquad ((∫ ω, ⟪X ω, Y ω⟫_ℝ ∂μ) / a)
      have ha' : a ≠ 0 := ha_pos.ne'
      have hcalc : ((∫ ω, ⟪X ω, Y ω⟫_ℝ ∂μ) / a) ^ 2 * a -
          2 * ((∫ ω, ⟪X ω, Y ω⟫_ℝ ∂μ) / a) * (∫ ω, ⟪X ω, Y ω⟫_ℝ ∂μ) + b =
          b - (∫ ω, ⟪X ω, Y ω⟫_ℝ ∂μ) ^ 2 / a := by
        field_simp [ha']
        ring
      rw [hcalc] at h
      have hle : (∫ ω, ⟪X ω, Y ω⟫_ℝ ∂μ) ^ 2 / a ≤ b := by linarith
      have hmul := (div_le_iff₀ ha_pos).mp hle
      linarith
    exact Real.le_sqrt_of_sq_le hdisc

/-- Inner product of a constant vector with a Bochner integral commutes with integration. -/
theorem integral_inner_const_left [CompleteSpace E] (v : E) {X : Ω → E}
    (hX : Integrable X μ) :
    ∫ ω, ⟪v, X ω⟫_ℝ ∂μ = ⟪v, ∫ ω, X ω ∂μ⟫_ℝ :=
  (innerSL ℝ v).integral_comp_comm hX

/-- Inner product with a constant vector on the right commutes with integration. -/
theorem integral_inner_const_right [CompleteSpace E] {X : Ω → E} (v : E)
    (hX : Integrable X μ) :
    ∫ ω, ⟪X ω, v⟫_ℝ ∂μ = ⟪∫ ω, X ω ∂μ, v⟫_ℝ := by
  have heq : (fun ω ↦ ⟪X ω, v⟫_ℝ) = fun ω ↦ ⟪v, X ω⟫_ℝ := by
    ext ω
    exact real_inner_comm v (X ω)
  rw [heq, integral_inner_const_left v hX, real_inner_comm]

/-- Integrability of $\langle X, Y \rangle$ from $L^2$ integrability of $X$ and $Y$. -/
theorem integrable_inner_of_integrable_norm_sq {X Y : Ω → E}
    (hX_m : AEStronglyMeasurable X μ) (hY_m : AEStronglyMeasurable Y μ)
    (hX_sq : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ) (hY_sq : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) μ) :
    Integrable (fun ω ↦ ⟪X ω, Y ω⟫_ℝ) μ := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ ⟪X ω, Y ω⟫_ℝ) μ := hX_m.inner hY_m
  refine (hX_sq.add hY_sq).mono' hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  change |⟪X ω, Y ω⟫_ℝ| ≤ ‖X ω‖ ^ 2 + ‖Y ω‖ ^ 2
  have hcs := abs_real_inner_le_norm (X ω) (Y ω)
  nlinarith [sq_nonneg (‖X ω‖ - ‖Y ω‖)]

end InnerProduct

end L2Inequalities

/-! ### Stochastic Operator Oracle & Cocoercivity in Expectation (Assumptions 3.1 & 3.2) -/

section StochasticOracle

variable {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Ξ]
variable {ν : Measure Ξ}

/-- **Assumption 3.1 (Stochastic operator oracle)** (`assumption:stochastic-operator-oracle`,
`arxiv.tex`, lines 275–283): for a deterministic operator $F : E \to E$, a stochastic oracle
$\widehat{F} : E \to \Xi \to E$ on a probability space $(\Xi, \nu)$ is unbiased with variance
bounded by $\sigma^2$ if for every $x \in E$, $\xi \mapsto \widehat{F}(x; \xi)$ is $L^2$-integrable,
$\mathbb{E}[\widehat{F}(x; \xi)] = F(x)$, and
$\mathbb{E}[\|\widehat{F}(x; \xi) - F(x)\|^2] \le \sigma^2$. -/
structure IsStochasticOracle (F : E → E) (Fhat : E → Ξ → E) (ν : Measure Ξ) (σ : ℝ) : Prop where
  aestronglyMeasurable : ∀ x : E, AEStronglyMeasurable (Fhat x) ν
  integrable_norm_sq : ∀ x : E, Integrable (fun ξ ↦ ‖Fhat x ξ‖ ^ 2) ν
  unbiased : ∀ x : E, ∫ ξ, Fhat x ξ ∂ν = F x
  variance_le : ∀ x : E, ∫ ξ, ‖Fhat x ξ - F x‖ ^ 2 ∂ν ≤ σ ^ 2

/-- Definitional expansion of `IsStochasticOracle`. -/
theorem isStochasticOracle_def (F : E → E) (Fhat : E → Ξ → E) (ν : Measure Ξ) (σ : ℝ) :
    IsStochasticOracle F Fhat ν σ ↔
      (∀ x : E, AEStronglyMeasurable (Fhat x) ν) ∧
      (∀ x : E, Integrable (fun ξ ↦ ‖Fhat x ξ‖ ^ 2) ν) ∧
      (∀ x : E, ∫ ξ, Fhat x ξ ∂ν = F x) ∧
      (∀ x : E, ∫ ξ, ‖Fhat x ξ - F x‖ ^ 2 ∂ν ≤ σ ^ 2) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Every stochastic oracle satisfies $\xi \mapsto \widehat{F}(x; \xi)$ integrable on a probability
space. -/
theorem IsStochasticOracle.integrable [IsProbabilityMeasure ν]
    {F : E → E} {Fhat : E → Ξ → E} {σ : ℝ} (h : IsStochasticOracle F Fhat ν σ) (x : E) :
    Integrable (Fhat x) ν :=
  integrable_of_integrable_norm_sq (h.aestronglyMeasurable x) (h.integrable_norm_sq x)

/-- Every stochastic oracle has integrable centered squared error
$\|\widehat{F}(x; \xi) - F(x)\|^2$. -/
theorem IsStochasticOracle.integrable_error_norm_sq [IsProbabilityMeasure ν]
    {F : E → E} {Fhat : E → Ξ → E} {σ : ℝ} (h : IsStochasticOracle F Fhat ν σ) (x : E) :
    Integrable (fun ξ ↦ ‖Fhat x ξ - F x‖ ^ 2) ν :=
  integrable_norm_sub_sq (h.aestronglyMeasurable x) aestronglyMeasurable_const
    (h.integrable_norm_sq x) (integrable_const _)

/-- **Assumption 3.2 (Cocoercivity in expectation)** (`assumption:cocoercivity-in-expectation`,
`arxiv.tex`, lines 287–293): for every $x, y \in E$,
$\mathbb{E}\left[\frac{1}{L} \|\widehat{F}(x; \xi) - \widehat{F}(y; \xi)\|^2\right]
\le \langle F(x) - F(y), x - y \rangle$. -/
def IsCocoerciveInExpectation (L : ℝ) (F : E → E) (Fhat : E → Ξ → E) (ν : Measure Ξ) : Prop :=
  ∀ x y : E,
    ∫ ξ, (1 / L) * ‖Fhat x ξ - Fhat y ξ‖ ^ 2 ∂ν ≤ ⟪F x - F y, x - y⟫_ℝ

/-- Definitional expansion of `IsCocoerciveInExpectation`. -/
theorem isCocoerciveInExpectation_def (L : ℝ) (F : E → E) (Fhat : E → Ξ → E) (ν : Measure Ξ) :
    IsCocoerciveInExpectation L F Fhat ν =
      (∀ x y : E, ∫ ξ, (1 / L) * ‖Fhat x ξ - Fhat y ξ‖ ^ 2 ∂ν ≤ ⟪F x - F y, x - y⟫_ℝ) :=
  rfl

/-- Cocoercivity in expectation implies deterministic $(1 / L)$-cocoercivity of the mean operator
$F$ via Jensen's inequality on a probability space. -/
theorem IsCocoerciveInExpectation.isCocoercive [IsProbabilityMeasure ν]
    {L σ : ℝ} (hL : 0 < L) {F : E → E} {Fhat : E → Ξ → E}
    (horacle : IsStochasticOracle F Fhat ν σ)
    (hcoc : IsCocoerciveInExpectation L F Fhat ν) :
    IsCocoercive (1 / L) F := by
  intro x y
  have hdiff_int : Integrable (fun ξ ↦ Fhat x ξ - Fhat y ξ) ν :=
    (horacle.integrable x).sub (horacle.integrable y)
  have hdiff_sq : Integrable (fun ξ ↦ ‖Fhat x ξ - Fhat y ξ‖ ^ 2) ν :=
    integrable_norm_sub_sq (horacle.aestronglyMeasurable x) (horacle.aestronglyMeasurable y)
      (horacle.integrable_norm_sq x) (horacle.integrable_norm_sq y)
  have hmean : ∫ ξ, (Fhat x ξ - Fhat y ξ) ∂ν = F x - F y := by
    rw [integral_sub (horacle.integrable x) (horacle.integrable y),
      horacle.unbiased x, horacle.unbiased y]
  have hjensen : ‖F x - F y‖ ^ 2 ≤ ∫ ξ, ‖Fhat x ξ - Fhat y ξ‖ ^ 2 ∂ν := by
    have hnorm : ‖∫ ξ, (Fhat x ξ - Fhat y ξ) ∂ν‖ ≤ ∫ ξ, ‖Fhat x ξ - Fhat y ξ‖ ∂ν :=
      norm_integral_le_integral_norm _
    rw [hmean] at hnorm
    calc ‖F x - F y‖ ^ 2 ≤ (∫ ξ, ‖Fhat x ξ - Fhat y ξ‖ ∂ν) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ ≤ ∫ ξ, ‖Fhat x ξ - Fhat y ξ‖ ^ 2 ∂ν :=
          sq_integral_norm_le_integral_norm_sq hdiff_int.norm hdiff_sq
  have hmul : (1 / L) * ‖F x - F y‖ ^ 2 ≤ (1 / L) * ∫ ξ, ‖Fhat x ξ - Fhat y ξ‖ ^ 2 ∂ν :=
    mul_le_mul_of_nonneg_left hjensen (by positivity)
  rw [← integral_const_mul] at hmul
  exact hmul.trans (hcoc x y)

/-- Case (i) of Section 3.2 (`arxiv.tex`, line 295): an additive noise oracle
$\widehat{F}(x; \xi) = F(x) + \zeta(\xi)$ with $x$-independent noise $\zeta$ and
$(1 / L)$-cocoercive $F$ satisfies Assumption 3.2. -/
theorem isCocoerciveInExpectation_additiveNoise [IsProbabilityMeasure ν]
    {L : ℝ} {F : E → E} (hF : IsCocoercive (1 / L) F) (ζ : Ξ → E) :
    IsCocoerciveInExpectation L F (fun x ξ ↦ F x + ζ ξ) ν := by
  intro x y
  have hsub : ∀ ξ, (F x + ζ ξ) - (F y + ζ ξ) = F x - F y := fun ξ ↦ by abel
  simp_rw [hsub]
  rw [integral_const, probReal_univ, one_smul]
  exact hF x y

/-- Case (ii) of Section 3.2 (`arxiv.tex`, line 295): if each sample operator
$\widehat{F}(\cdot; \xi)$ is $(1 / L)$-cocoercive and unbiased for $F$, then Assumption 3.2
holds. -/
theorem isCocoerciveInExpectation_of_pointwise_isCocoercive [CompleteSpace E]
    {L : ℝ} {F : E → E} {Fhat : E → Ξ → E}
    (hint : ∀ x, Integrable (Fhat x) ν)
    (hunb : ∀ x, ∫ ξ, Fhat x ξ ∂ν = F x)
    (hsq : ∀ x y, Integrable (fun ξ ↦ ‖Fhat x ξ - Fhat y ξ‖ ^ 2) ν)
    (hpt : ∀ ξ, IsCocoercive (1 / L) (fun x ↦ Fhat x ξ)) :
    IsCocoerciveInExpectation L F Fhat ν := by
  intro x y
  have hint_diff : Integrable (fun ξ ↦ Fhat x ξ - Fhat y ξ) ν := (hint x).sub (hint y)
  have hint_inner : Integrable (fun ξ ↦ ⟪Fhat x ξ - Fhat y ξ, x - y⟫_ℝ) ν := by
    refine ((innerSL ℝ (x - y)).integrable_comp hint_diff).congr
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    change ⟪x - y, Fhat x ξ - Fhat y ξ⟫_ℝ = ⟪Fhat x ξ - Fhat y ξ, x - y⟫_ℝ
    exact real_inner_comm _ _
  have hle : ∫ ξ, (1 / L) * ‖Fhat x ξ - Fhat y ξ‖ ^ 2 ∂ν ≤
      ∫ ξ, ⟪Fhat x ξ - Fhat y ξ, x - y⟫_ℝ ∂ν :=
    integral_mono ((hsq x y).const_mul (1 / L)) hint_inner fun ξ ↦ hpt ξ x y
  rw [integral_inner_const_right (x - y) hint_diff,
    integral_sub (hint x) (hint y), hunb x, hunb y] at hle
  exact hle

/-- Case (iii) of Section 3.2 (`arxiv.tex`, line 295): if each sample operator
$\widehat{F}(\cdot; \xi)$ is $\mu$-strongly monotone and $M$-Lipschitz ($\mu, M > 0$) and unbiased
for $F$, then Assumption 3.2 holds with $L = M^2 / \mu$. -/
theorem isCocoerciveInExpectation_of_pointwise_stronglyMonotone_lipschitz [CompleteSpace E]
    {μ M : ℝ} (hμ : 0 < μ) (hM : 0 < M)
    {F : E → E} {Fhat : E → Ξ → E}
    (hint : ∀ x, Integrable (Fhat x) ν)
    (hunb : ∀ x, ∫ ξ, Fhat x ξ ∂ν = F x)
    (hsq : ∀ x y, Integrable (fun ξ ↦ ‖Fhat x ξ - Fhat y ξ‖ ^ 2) ν)
    (hmono : ∀ ξ, IsStronglyMonotoneOperator μ (fun x ↦ Fhat x ξ))
    (hlip : ∀ ξ x y, ‖Fhat x ξ - Fhat y ξ‖ ≤ M * ‖x - y‖) :
    IsCocoerciveInExpectation (M ^ 2 / μ) F Fhat ν := by
  refine isCocoerciveInExpectation_of_pointwise_isCocoercive hint hunb hsq fun ξ ↦ ?_
  have h := isCocoercive_of_isStronglyMonotone_of_lipschitz hμ hM (hmono ξ) (hlip ξ)
  have heq : 1 / (M ^ 2 / μ) = μ / M ^ 2 := by field_simp [hμ.ne', hM.ne']
  rwa [heq]

end StochasticOracle

/-! ### Mini-Batch Averaging and Square-Nonexpansivity in Expectation (Section 3.2) -/

section MiniBatchPure

variable {E Ξ : Type*} [AddCommGroup E] [Module ℝ E]

/-- Mini-batch operator average
$\mathbb{F}_{\mathcal{B}}(x) = \frac{1}{B} \sum_{b=1}^B \widehat{\mathbb{F}}(x; \xi_b)$
(`arxiv.tex`, line 300). -/
noncomputable def miniBatchOp {B : ℕ} (Fhat : E → Ξ → E) (x : E) (batch : Fin B → Ξ) : E :=
  (1 / (B : ℝ)) • ∑ b : Fin B, Fhat x (batch b)

/-- Definitional expansion of `miniBatchOp`. -/
theorem miniBatchOp_def {B : ℕ} (Fhat : E → Ξ → E) (x : E) (batch : Fin B → Ξ) :
    miniBatchOp Fhat x batch = (1 / (B : ℝ)) • ∑ b : Fin B, Fhat x (batch b) :=
  rfl

/-- Mini-batch fixed-point operator
$\mathbb{T}_{\mathcal{B}}(x) = x - \alpha \mathbb{F}_{\mathcal{B}}(x)$
(`arxiv.tex`, line 302). -/
noncomputable def miniBatchT {B : ℕ} (α : ℝ) (Fhat : E → Ξ → E) (x : E)
    (batch : Fin B → Ξ) : E :=
  x - α • miniBatchOp Fhat x batch

/-- Definitional expansion of `miniBatchT`. -/
theorem miniBatchT_def {B : ℕ} (α : ℝ) (Fhat : E → Ξ → E) (x : E) (batch : Fin B → Ξ) :
    miniBatchT α Fhat x batch = x - α • miniBatchOp Fhat x batch :=
  rfl

end MiniBatchPure

section MiniBatch

variable {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Ξ]

/-- Product probability measure $\nu^{\otimes B}$ on $B$-element i.i.d. mini-batches
$\mathrm{Fin}\,B \to \Xi$. -/
noncomputable def miniBatchMeasure (B : ℕ) (ν : Measure Ξ) : Measure (Fin B → Ξ) :=
  Measure.pi fun _ : Fin B ↦ ν

/-- Definitional expansion of `miniBatchMeasure`. -/
theorem miniBatchMeasure_def (B : ℕ) (ν : Measure Ξ) :
    miniBatchMeasure B ν = Measure.pi fun _ : Fin B ↦ ν :=
  rfl

/-- `miniBatchMeasure B ν` is a probability measure whenever `ν` is a probability measure. -/
instance isProbabilityMeasure_miniBatchMeasure (B : ℕ) (ν : Measure Ξ)
    [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (miniBatchMeasure B ν) := by
  unfold miniBatchMeasure
  infer_instance

/-- Coordinate projection `batch ↦ batch b` is measure-preserving from `miniBatchMeasure B ν`
to `ν`. -/
theorem measurePreserving_eval_miniBatchMeasure {B : ℕ} (ν : Measure Ξ)
    [IsProbabilityMeasure ν] (b : Fin B) :
    MeasurePreserving (fun batch : Fin B → Ξ ↦ batch b) (miniBatchMeasure B ν) ν :=
  measurePreserving_eval (fun _ : Fin B ↦ ν) b

/-- Integral pushforward along a measure-preserving map: if `MeasurePreserving f μ₁ μ₂` and `g` is
`μ₂`-a.e. strongly measurable, then `∫ x, g (f x) ∂μ₁ = ∫ y, g y ∂μ₂`. -/
private lemma integral_comp_measurePreserving {α β G : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {μ₁ : Measure α} {μ₂ : Measure β} {f : α → β}
    (hf : MeasurePreserving f μ₁ μ₂) {g : β → G} (hg : AEStronglyMeasurable g μ₂) :
    ∫ x, g (f x) ∂μ₁ = ∫ y, g y ∂μ₂ := by
  have hg' : AEStronglyMeasurable g (Measure.map f μ₁) := by rwa [hf.map_eq]
  exact (integral_map hf.measurable.aemeasurable hg').symm.trans (by rw [hf.map_eq])

/-- Integrability pullback along a measure-preserving map: if `MeasurePreserving f μ₁ μ₂` and
`Integrable g μ₂`, then `Integrable (fun x ↦ g (f x)) μ₁`. -/
private lemma integrable_comp_measurePreserving {α β G : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup G]
    {μ₁ : Measure α} {μ₂ : Measure β} {f : α → β} {g : β → G}
    (hg : Integrable g μ₂) (hf : MeasurePreserving f μ₁ μ₂) :
    Integrable (fun x ↦ g (f x)) μ₁ := by
  rw [← memLp_one_iff_integrable] at hg ⊢
  exact hg.comp_measurePreserving hf

/-- Pair projection `batch ↦ (batch b₁, batch b₂)` for distinct indices $b_1 \neq b_2$ is
measure-preserving from `miniBatchMeasure B ν` to `ν.prod ν`. -/
theorem measurePreserving_eval_pair_miniBatchMeasure {B : ℕ} (ν : Measure Ξ)
    [IsProbabilityMeasure ν] {b₁ b₂ : Fin B} (hne : b₁ ≠ b₂) :
    MeasurePreserving (fun batch : Fin B → Ξ ↦ (batch b₁, batch b₂))
      (miniBatchMeasure B ν) (ν.prod ν) := by
  have hind : IndepFun (fun batch : Fin B → Ξ ↦ batch b₁) (fun batch : Fin B → Ξ ↦ batch b₂)
      (miniBatchMeasure B ν) := by
    have hi := ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin B ↦ ν)
      (X := fun (_ : Fin B) (ξ : Ξ) ↦ ξ) (fun _ ↦ aemeasurable_id)
    exact hi.indepFun hne
  have hm1 : Measurable (fun batch : Fin B → Ξ ↦ batch b₁) := measurable_pi_apply b₁
  have hm2 : Measurable (fun batch : Fin B → Ξ ↦ batch b₂) := measurable_pi_apply b₂
  refine ⟨hm1.prodMk hm2, ?_⟩
  rw [hind.map_prod_eq_prod_map_map hm1.aemeasurable hm2.aemeasurable,
    (measurePreserving_eval_miniBatchMeasure ν b₁).map_eq,
    (measurePreserving_eval_miniBatchMeasure ν b₂).map_eq]

/-- `miniBatchOp Fhat x` is a.e. strongly measurable under `miniBatchMeasure B ν`. -/
theorem aestronglyMeasurable_miniBatchOp {B : ℕ} {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {F : E → E} {Fhat : E → Ξ → E} {σ : ℝ} (h : IsStochasticOracle F Fhat ν σ) (x : E) :
    AEStronglyMeasurable (miniBatchOp (B := B) Fhat x) (miniBatchMeasure B ν) := by
  refine (Finset.aestronglyMeasurable_fun_sum Finset.univ fun b _ ↦ ?_).const_smul _
  exact (h.aestronglyMeasurable x).comp_measurePreserving
    (measurePreserving_eval_miniBatchMeasure ν b)

/-- $L^2$-integrability of `miniBatchOp Fhat x` under `miniBatchMeasure B ν`. -/
theorem integrable_norm_sq_miniBatchOp {B : ℕ} {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {F : E → E} {Fhat : E → Ξ → E} {σ : ℝ} (h : IsStochasticOracle F Fhat ν σ) (x : E) :
    Integrable (fun batch ↦ ‖miniBatchOp (B := B) Fhat x batch‖ ^ 2) (miniBatchMeasure B ν) := by
  have heq : (fun batch ↦ ‖miniBatchOp (B := B) Fhat x batch‖ ^ 2) =
      fun batch ↦ ‖∑ b ∈ (Finset.univ : Finset (Fin B)), (1 / (B : ℝ)) • Fhat x (batch b)‖ ^ 2 := by
    ext batch
    rw [miniBatchOp_def, Finset.smul_sum]
  rw [heq]
  exact integrable_norm_sum_smul_sq (μ := miniBatchMeasure B ν) (E := E)
    (Finset.univ : Finset (Fin B)) (fun _ ↦ 1 / (B : ℝ)) (fun b batch ↦ Fhat x (batch b))
    (fun b _ ↦ (h.aestronglyMeasurable x).comp_measurePreserving
      (measurePreserving_eval_miniBatchMeasure ν b))
    (fun b _ ↦ integrable_comp_measurePreserving (h.integrable_norm_sq x)
      (measurePreserving_eval_miniBatchMeasure ν b))

/-- Unbiasedness of the mini-batch estimator (`arxiv.tex`, line 301): for $B \ge 1$,
$\mathbb{E}[\mathbb{F}_{\mathcal{B}}(x)] = \mathbb{F}(x)$. -/
theorem integral_miniBatchOp {B : ℕ} (hB : 0 < B) {ν : Measure Ξ}
    [IsProbabilityMeasure ν] {F : E → E} {Fhat : E → Ξ → E} {σ : ℝ}
    (h : IsStochasticOracle F Fhat ν σ) (x : E) :
    ∫ batch, miniBatchOp (B := B) Fhat x batch ∂(miniBatchMeasure B ν) = F x := by
  have hint : ∀ b : Fin B, Integrable (fun batch : Fin B → Ξ ↦ Fhat x (batch b))
      (miniBatchMeasure B ν) := fun b ↦
    integrable_comp_measurePreserving (h.integrable x)
      (measurePreserving_eval_miniBatchMeasure ν b)
  simp_rw [miniBatchOp_def]
  rw [integral_smul, integral_finsetSum _ fun b _ ↦ hint b]
  have hterm : ∀ b : Fin B,
      ∫ batch, Fhat x (batch b) ∂(miniBatchMeasure B ν) = F x := fun b ↦ by
    rw [integral_comp_measurePreserving (measurePreserving_eval_miniBatchMeasure ν b)
      (h.aestronglyMeasurable x), h.unbiased x]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ B (F x), smul_smul]
  have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  rw [one_div_mul_cancel hBne, one_smul]

/-- Cross-term vanishing for distinct i.i.d. coordinates in a mini-batch:
$\mathbb{E}[\langle \widehat{F}(x; \xi_{b_1}) - F(x), \widehat{F}(x; \xi_{b_2}) - F(x) \rangle] = 0$
for $b_1 \neq b_2$. -/
private lemma integral_cross_miniBatch_eq_zero [CompleteSpace E] {B : ℕ} {ν : Measure Ξ}
    [IsProbabilityMeasure ν] {F : E → E} {Fhat : E → Ξ → E} {σ : ℝ}
    (h : IsStochasticOracle F Fhat ν σ) (x : E) {b₁ b₂ : Fin B} (hne : b₁ ≠ b₂) :
    ∫ batch, ⟪Fhat x (batch b₁) - F x, Fhat x (batch b₂) - F x⟫_ℝ ∂(miniBatchMeasure B ν) = 0 := by
  let g : Ξ → E := fun ξ ↦ Fhat x ξ - F x
  have hg_m : AEStronglyMeasurable g ν := (h.aestronglyMeasurable x).sub aestronglyMeasurable_const
  have hg_int : Integrable g ν := (h.integrable x).sub (integrable_const _)
  have hg_mean : ∫ ξ, g ξ ∂ν = 0 := by
    change ∫ ξ, (Fhat x ξ - F x) ∂ν = 0
    rw [integral_sub (h.integrable x) (integrable_const (F x)),
      h.unbiased x, integral_const, probReal_univ, one_smul, sub_self]
  have hmp := measurePreserving_eval_pair_miniBatchMeasure ν hne
  have hg_pair_m : AEStronglyMeasurable (fun p : Ξ × Ξ ↦ ⟪g p.1, g p.2⟫_ℝ) (ν.prod ν) :=
    (hg_m.comp_fst).inner (hg_m.comp_snd)
  have hcomp :
      ∫ batch, ⟪g (batch b₁), g (batch b₂)⟫_ℝ ∂(miniBatchMeasure B ν) =
        ∫ p : Ξ × Ξ, ⟪g p.1, g p.2⟫_ℝ ∂(ν.prod ν) :=
    integral_comp_measurePreserving hmp hg_pair_m
  change ∫ batch, ⟪g (batch b₁), g (batch b₂)⟫_ℝ ∂(miniBatchMeasure B ν) = 0
  rw [hcomp]
  have hprod : ∫ p : Ξ × Ξ, (innerSL ℝ) (g p.1) (g p.2) ∂(ν.prod ν) =
      (innerSL ℝ) (∫ ξ₁, g ξ₁ ∂ν) (∫ ξ₂, g ξ₂ ∂ν) :=
    integral_prod_bilin (innerSL ℝ) hg_int hg_int
  simp only [innerSL_apply_apply] at hprod
  rw [hprod, hg_mean, inner_zero_left]

/-- Variance reduction of the mini-batch estimator (`arxiv.tex`, line 301): for $B \ge 1$,
$\mathbb{E}[\|\mathbb{F}_{\mathcal{B}}(x) - \mathbb{F}(x)\|^2] \le \frac{\sigma^2}{B}$. -/
theorem integral_norm_miniBatchOp_sub_sq_le [CompleteSpace E] {B : ℕ} (hB : 0 < B)
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {F : E → E} {Fhat : E → Ξ → E} {σ : ℝ}
    (h : IsStochasticOracle F Fhat ν σ) (x : E) :
    ∫ batch, ‖miniBatchOp (B := B) Fhat x batch - F x‖ ^ 2 ∂(miniBatchMeasure B ν) ≤
      σ ^ 2 / (B : ℝ) := by
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  let g : Ξ → E := fun ξ ↦ Fhat x ξ - F x
  have hg_m : ∀ b : Fin B, AEStronglyMeasurable (fun batch : Fin B → Ξ ↦ g (batch b))
      (miniBatchMeasure B ν) := fun b ↦
    ((h.aestronglyMeasurable x).sub aestronglyMeasurable_const).comp_measurePreserving
      (measurePreserving_eval_miniBatchMeasure ν b)
  have hg_sq : ∀ b : Fin B, Integrable (fun batch : Fin B → Ξ ↦ ‖g (batch b)‖ ^ 2)
      (miniBatchMeasure B ν) := fun b ↦
    integrable_comp_measurePreserving (h.integrable_error_norm_sq x)
      (measurePreserving_eval_miniBatchMeasure ν b)
  have hdiff : ∀ batch : Fin B → Ξ,
      miniBatchOp (B := B) Fhat x batch - F x = (1 / (B : ℝ)) • ∑ b : Fin B, g (batch b) := by
    intro batch
    rw [miniBatchOp_def]
    have hF : F x = (1 / (B : ℝ)) • ∑ _b : Fin B, F x := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ B (F x), smul_smul, one_div_mul_cancel hBpos.ne', one_smul]
    nth_rw 1 [hF]
    rw [← smul_sub, ← Finset.sum_sub_distrib]
  have hexp : ∀ batch : Fin B → Ξ,
      ‖miniBatchOp (B := B) Fhat x batch - F x‖ ^ 2 =
        (1 / (B : ℝ) ^ 2) * ∑ b₁ : Fin B, ∑ b₂ : Fin B, ⟪g (batch b₁), g (batch b₂)⟫_ℝ := by
    intro batch
    rw [hdiff batch, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (B : ℝ)),
      mul_pow, one_div_pow, ← real_inner_self_eq_norm_sq, sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun b₁ _ ↦ inner_sum _ _ _
  have hint_pair : ∀ b₁ b₂ : Fin B,
      Integrable (fun batch : Fin B → Ξ ↦ ⟪g (batch b₁), g (batch b₂)⟫_ℝ)
        (miniBatchMeasure B ν) := fun b₁ b₂ ↦
    integrable_inner_of_integrable_norm_sq (hg_m b₁) (hg_m b₂) (hg_sq b₁) (hg_sq b₂)
  simp_rw [hexp]
  rw [integral_const_mul,
    integral_finsetSum _ fun b₁ _ ↦ integrable_finsetSum _ fun b₂ _ ↦ hint_pair b₁ b₂]
  have hinner_sum : ∀ b₁ : Fin B,
      ∫ batch, ∑ b₂ : Fin B, ⟪g (batch b₁), g (batch b₂)⟫_ℝ ∂(miniBatchMeasure B ν) ≤ σ ^ 2 := by
    intro b₁
    rw [integral_finsetSum _ fun b₂ _ ↦ hint_pair b₁ b₂]
    have hdiag : ∑ b₂ : Fin B,
        ∫ batch, ⟪g (batch b₁), g (batch b₂)⟫_ℝ ∂(miniBatchMeasure B ν) =
        ∫ batch, ‖g (batch b₁)‖ ^ 2 ∂(miniBatchMeasure B ν) := by
      rw [Finset.sum_eq_single b₁]
      · simp_rw [real_inner_self_eq_norm_sq]
      · intro b₂ _ hne
        exact integral_cross_miniBatch_eq_zero h x hne.symm
      · intro hnot
        exact (hnot (Finset.mem_univ b₁)).elim
    rw [hdiag]
    have hg_sq_m : AEStronglyMeasurable (fun ξ : Ξ ↦ ‖g ξ‖ ^ 2) ν :=
      ((h.aestronglyMeasurable x).sub aestronglyMeasurable_const).norm.pow 2
    rw [integral_comp_measurePreserving (measurePreserving_eval_miniBatchMeasure ν b₁) hg_sq_m]
    exact h.variance_le x
  have hsum_le :
      ∑ b₁ : Fin B, ∫ batch, ∑ b₂ : Fin B, ⟪g (batch b₁), g (batch b₂)⟫_ℝ
          ∂(miniBatchMeasure B ν) ≤ (B : ℝ) * σ ^ 2 := by
    calc ∑ b₁ : Fin B, ∫ batch, ∑ b₂ : Fin B, ⟪g (batch b₁), g (batch b₂)⟫_ℝ
            ∂(miniBatchMeasure B ν)
        ≤ ∑ _b₁ : Fin B, σ ^ 2 := Finset.sum_le_sum fun b₁ _ ↦ hinner_sum b₁
      _ = (B : ℝ) * σ ^ 2 := by simp [nsmul_eq_mul]
  calc (1 / (B : ℝ) ^ 2) * ∑ b₁ : Fin B,
          ∫ batch, ∑ b₂ : Fin B, ⟪g (batch b₁), g (batch b₂)⟫_ℝ ∂(miniBatchMeasure B ν)
      ≤ (1 / (B : ℝ) ^ 2) * ((B : ℝ) * σ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = σ ^ 2 / (B : ℝ) := by field_simp [hBpos.ne']

/-- The mini-batch operator is itself a stochastic oracle with variance bound $\sigma^2 / B$. -/
theorem isStochasticOracle_miniBatchOp [CompleteSpace E] {B : ℕ} (hB : 0 < B)
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {F : E → E} {Fhat : E → Ξ → E} {σ : ℝ}
    (h : IsStochasticOracle F Fhat ν σ) :
    IsStochasticOracle F (miniBatchOp (B := B) Fhat) (miniBatchMeasure B ν)
      (σ / Real.sqrt (B : ℝ)) where
  aestronglyMeasurable := aestronglyMeasurable_miniBatchOp h
  integrable_norm_sq := integrable_norm_sq_miniBatchOp h
  unbiased := integral_miniBatchOp hB h
  variance_le := fun x ↦ by
    have hvar := integral_norm_miniBatchOp_sub_sq_le hB h x
    have hsq : (σ / Real.sqrt (B : ℝ)) ^ 2 = σ ^ 2 / (B : ℝ) := by
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg B)]
    rwa [hsq]

/-- Mini-batching preserves cocoercivity in expectation (`arxiv.tex`, line 301) by Jensen's
inequality. -/
theorem isCocoerciveInExpectation_miniBatchOp {B : ℕ} (hB : 0 < B)
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {L σ : ℝ} (hL : 0 < L)
    {F : E → E} {Fhat : E → Ξ → E}
    (horacle : IsStochasticOracle F Fhat ν σ)
    (hcoc : IsCocoerciveInExpectation L F Fhat ν) :
    IsCocoerciveInExpectation L F (miniBatchOp (B := B) Fhat) (miniBatchMeasure B ν) := by
  intro x y
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hpt : ∀ batch : Fin B → Ξ,
      (1 / L) * ‖miniBatchOp (B := B) Fhat x batch - miniBatchOp (B := B) Fhat y batch‖ ^ 2 ≤
        (1 / (B : ℝ)) * ∑ b : Fin B, (1 / L) * ‖Fhat x (batch b) - Fhat y (batch b)‖ ^ 2 := by
    intro batch
    have hsub : miniBatchOp (B := B) Fhat x batch - miniBatchOp (B := B) Fhat y batch =
        ∑ b : Fin B, (1 / (B : ℝ)) • (Fhat x (batch b) - Fhat y (batch b)) := by
      simp only [miniBatchOp_def, ← smul_sub, ← Finset.sum_sub_distrib, Finset.smul_sum]
    have hsum_w : ∑ _b : Fin B, (1 / (B : ℝ)) ≤ 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one_div_cancel hBpos.ne']
    have hj := norm_sum_smul_sq_le (Finset.univ : Finset (Fin B))
      (fun _ _ ↦ by positivity : ∀ _ ∈ Finset.univ, (0 : ℝ) ≤ 1 / (B : ℝ)) hsum_w
      (fun b ↦ Fhat x (batch b) - Fhat y (batch b))
    rw [← hsub] at hj
    have hmul := mul_le_mul_of_nonneg_left hj (by positivity : (0 : ℝ) ≤ 1 / L)
    calc (1 / L) * ‖miniBatchOp (B := B) Fhat x batch - miniBatchOp (B := B) Fhat y batch‖ ^ 2
        ≤ (1 / L) * ∑ b : Fin B, (1 / (B : ℝ)) * ‖Fhat x (batch b) - Fhat y (batch b)‖ ^ 2 := hmul
      _ = (1 / (B : ℝ)) * ∑ b : Fin B, (1 / L) * ‖Fhat x (batch b) - Fhat y (batch b)‖ ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have hint_lhs : Integrable
      (fun batch ↦ (1 / L) * ‖miniBatchOp (B := B) Fhat x batch -
        miniBatchOp (B := B) Fhat y batch‖ ^ 2) (miniBatchMeasure B ν) :=
    (integrable_norm_sub_sq (aestronglyMeasurable_miniBatchOp horacle x)
      (aestronglyMeasurable_miniBatchOp horacle y)
      (integrable_norm_sq_miniBatchOp horacle x)
      (integrable_norm_sq_miniBatchOp horacle y)).const_mul (1 / L)
  have hint_base : Integrable (fun ξ ↦ (1 / L) * ‖Fhat x ξ - Fhat y ξ‖ ^ 2) ν :=
    (integrable_norm_sub_sq (horacle.aestronglyMeasurable x) (horacle.aestronglyMeasurable y)
      (horacle.integrable_norm_sq x) (horacle.integrable_norm_sq y)).const_mul (1 / L)
  have hint_b : ∀ b : Fin B, Integrable
      (fun batch : Fin B → Ξ ↦ (1 / L) * ‖Fhat x (batch b) - Fhat y (batch b)‖ ^ 2)
      (miniBatchMeasure B ν) := fun b ↦
    integrable_comp_measurePreserving (f := fun batch : Fin B → Ξ ↦ batch b)
      (g := fun ξ ↦ (1 / L) * ‖Fhat x ξ - Fhat y ξ‖ ^ 2)
      hint_base (measurePreserving_eval_miniBatchMeasure ν b)
  have hint_rhs : Integrable
      (fun batch ↦ (1 / (B : ℝ)) * ∑ b ∈ (Finset.univ : Finset (Fin B)),
        (1 / L) * ‖Fhat x (batch b) - Fhat y (batch b)‖ ^ 2) (miniBatchMeasure B ν) :=
    (integrable_finsetSum Finset.univ fun b _ ↦ hint_b b).const_mul (1 / (B : ℝ))
  have hmono : ∫ batch, (1 / L) * ‖miniBatchOp (B := B) Fhat x batch -
          miniBatchOp (B := B) Fhat y batch‖ ^ 2 ∂(miniBatchMeasure B ν) ≤
        ∫ batch, (1 / (B : ℝ)) * ∑ b ∈ (Finset.univ : Finset (Fin B)),
          (1 / L) * ‖Fhat x (batch b) - Fhat y (batch b)‖ ^ 2 ∂(miniBatchMeasure B ν) :=
    integral_mono hint_lhs hint_rhs hpt
  have hrhs_eq : ∫ batch, (1 / (B : ℝ)) * ∑ b ∈ (Finset.univ : Finset (Fin B)),
        (1 / L) * ‖Fhat x (batch b) - Fhat y (batch b)‖ ^ 2 ∂(miniBatchMeasure B ν) =
      (1 / (B : ℝ)) * ∑ b ∈ (Finset.univ : Finset (Fin B)),
        ∫ batch, (1 / L) * ‖Fhat x (batch b) - Fhat y (batch b)‖ ^ 2 ∂(miniBatchMeasure B ν) := by
    rw [integral_const_mul, integral_finsetSum Finset.univ fun b _ ↦ hint_b b]
  rw [hrhs_eq] at hmono
  have hterm : ∀ b : Fin B,
      ∫ batch, (1 / L) * ‖Fhat x (batch b) - Fhat y (batch b)‖ ^ 2 ∂(miniBatchMeasure B ν) ≤
        ⟪F x - F y, x - y⟫_ℝ := fun b ↦ by
    rw [integral_comp_measurePreserving (measurePreserving_eval_miniBatchMeasure ν b)
      hint_base.aestronglyMeasurable]
    exact hcoc x y
  calc ∫ batch, (1 / L) * ‖miniBatchOp (B := B) Fhat x batch -
          miniBatchOp (B := B) Fhat y batch‖ ^ 2 ∂(miniBatchMeasure B ν)
      ≤ (1 / (B : ℝ)) * ∑ b : Fin B,
          ∫ batch, (1 / L) * ‖Fhat x (batch b) - Fhat y (batch b)‖ ^ 2 ∂(miniBatchMeasure B ν) :=
        hmono
    _ ≤ (1 / (B : ℝ)) * ∑ _b : Fin B, ⟪F x - F y, x - y⟫_ℝ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ ↦ hterm b) (by positivity)
    _ = ⟪F x - F y, x - y⟫_ℝ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          one_div_mul_cancel hBpos.ne', one_mul]

/-- Unbiasedness of the mini-batch fixed-point operator (`arxiv.tex`, line 302):
$\mathbb{E}[\mathbb{T}_{\mathcal{B}}(x)] = \mathbb{T}(x)$. -/
theorem integral_miniBatchT [CompleteSpace E] {B : ℕ} (hB : 0 < B) {ν : Measure Ξ}
    [IsProbabilityMeasure ν] {F : E → E} {Fhat : E → Ξ → E} {σ : ℝ}
    (h : IsStochasticOracle F Fhat ν σ) (α : ℝ) (x : E) :
    ∫ batch, miniBatchT (B := B) α Fhat x batch ∂(miniBatchMeasure B ν) =
      nonexpansiveOp α F x := by
  have hint : Integrable (miniBatchOp (B := B) Fhat x) (miniBatchMeasure B ν) :=
    integrable_of_integrable_norm_sq (aestronglyMeasurable_miniBatchOp h x)
      (integrable_norm_sq_miniBatchOp h x)
  have hint_smul : Integrable (fun batch ↦ α • miniBatchOp (B := B) Fhat x batch)
      (miniBatchMeasure B ν) := hint.smul α
  simp_rw [miniBatchT_def]
  rw [integral_sub (integrable_const x) hint_smul, integral_const, probReal_univ, one_smul,
    integral_smul, integral_miniBatchOp hB h x, nonexpansiveOp_apply]

/-- Variance bound for the mini-batch fixed-point operator (`arxiv.tex`, line 302):
$\mathbb{E}[\|\mathbb{T}_{\mathcal{B}}(x) - \mathbb{T}(x)\|^2] \le \frac{\alpha^2 \sigma^2}{B}$. -/
theorem integral_norm_miniBatchT_sub_sq_le [CompleteSpace E] {B : ℕ} (hB : 0 < B)
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {F : E → E} {Fhat : E → Ξ → E} {σ : ℝ}
    (h : IsStochasticOracle F Fhat ν σ) (α : ℝ) (x : E) :
    ∫ batch, ‖miniBatchT (B := B) α Fhat x batch - nonexpansiveOp α F x‖ ^ 2
      ∂(miniBatchMeasure B ν) ≤ α ^ 2 * σ ^ 2 / (B : ℝ) := by
  have hsub : ∀ batch : Fin B → Ξ,
      ‖miniBatchT (B := B) α Fhat x batch - nonexpansiveOp α F x‖ ^ 2 =
        α ^ 2 * ‖miniBatchOp (B := B) Fhat x batch - F x‖ ^ 2 := by
    intro batch
    have hv : miniBatchT (B := B) α Fhat x batch - nonexpansiveOp α F x =
        -(α • (miniBatchOp (B := B) Fhat x batch - F x)) := by
      simp only [miniBatchT_def, nonexpansiveOp_apply, smul_sub]
      abel
    rw [hv, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simp_rw [hsub]
  rw [integral_const_mul]
  calc α ^ 2 * ∫ batch, ‖miniBatchOp (B := B) Fhat x batch - F x‖ ^ 2 ∂(miniBatchMeasure B ν)
      ≤ α ^ 2 * (σ ^ 2 / (B : ℝ)) :=
        mul_le_mul_of_nonneg_left (integral_norm_miniBatchOp_sub_sq_le hB h x) (sq_nonneg α)
    _ = α ^ 2 * σ ^ 2 / (B : ℝ) := by ring

/-- **Square-nonexpansivity in expectation** (`arxiv.tex`, line 303): under Assumptions 3.1 and
3.2, for $0 \le \alpha \le 2 / L$ and $B \ge 1$,
$\mathbb{E}[\|\mathbb{T}_{\mathcal{B}}(x) - \mathbb{T}_{\mathcal{B}}(y)\|^2] \le \|x - y\|^2$. -/
theorem integral_norm_miniBatchT_sub_sq_le_sq_norm [CompleteSpace E] {B : ℕ} (hB : 0 < B)
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {L α σ : ℝ} (hL : 0 < L)
    (hα₀ : 0 ≤ α) (hα : α ≤ 2 / L) {F : E → E} {Fhat : E → Ξ → E}
    (horacle : IsStochasticOracle F Fhat ν σ)
    (hcoc : IsCocoerciveInExpectation L F Fhat ν) (x y : E) :
    ∫ batch, ‖miniBatchT (B := B) α Fhat x batch - miniBatchT (B := B) α Fhat y batch‖ ^ 2
      ∂(miniBatchMeasure B ν) ≤ ‖x - y‖ ^ 2 := by
  have hF_m : ∀ z, AEStronglyMeasurable (miniBatchOp (B := B) Fhat z) (miniBatchMeasure B ν) :=
    aestronglyMeasurable_miniBatchOp horacle
  have hF_sq : ∀ z, Integrable (fun batch ↦ ‖miniBatchOp (B := B) Fhat z batch‖ ^ 2)
      (miniBatchMeasure B ν) := integrable_norm_sq_miniBatchOp horacle
  have hFx_int : Integrable (miniBatchOp (B := B) Fhat x) (miniBatchMeasure B ν) :=
    integrable_of_integrable_norm_sq (hF_m x) (hF_sq x)
  have hFy_int : Integrable (miniBatchOp (B := B) Fhat y) (miniBatchMeasure B ν) :=
    integrable_of_integrable_norm_sq (hF_m y) (hF_sq y)
  have hdiff_int : Integrable
      (fun batch ↦ miniBatchOp (B := B) Fhat x batch - miniBatchOp (B := B) Fhat y batch)
      (miniBatchMeasure B ν) := hFx_int.sub hFy_int
  have hdiff_sq : Integrable
      (fun batch ↦ ‖miniBatchOp (B := B) Fhat x batch - miniBatchOp (B := B) Fhat y batch‖ ^ 2)
      (miniBatchMeasure B ν) :=
    integrable_norm_sub_sq (hF_m x) (hF_m y) (hF_sq x) (hF_sq y)
  have hinner_int : Integrable
      (fun batch ↦ ⟪miniBatchOp (B := B) Fhat x batch - miniBatchOp (B := B) Fhat y batch,
        x - y⟫_ℝ) (miniBatchMeasure B ν) := by
    refine ((innerSL ℝ (x - y)).integrable_comp hdiff_int).congr
      (Filter.Eventually.of_forall fun batch ↦ ?_)
    change ⟪x - y, miniBatchOp (B := B) Fhat x batch - miniBatchOp (B := B) Fhat y batch⟫_ℝ = _
    exact real_inner_comm _ _
  have hexp : ∀ batch : Fin B → Ξ,
      ‖miniBatchT (B := B) α Fhat x batch - miniBatchT (B := B) α Fhat y batch‖ ^ 2 =
        ‖x - y‖ ^ 2 -
          2 * α * ⟪miniBatchOp (B := B) Fhat x batch - miniBatchOp (B := B) Fhat y batch,
            x - y⟫_ℝ +
          α ^ 2 * ‖miniBatchOp (B := B) Fhat x batch - miniBatchOp (B := B) Fhat y batch‖ ^ 2 := by
    intro batch
    have hsub : miniBatchT (B := B) α Fhat x batch - miniBatchT (B := B) α Fhat y batch =
        (x - y) - α • (miniBatchOp (B := B) Fhat x batch - miniBatchOp (B := B) Fhat y batch) := by
      simp only [miniBatchT_def, smul_sub]
      abel
    rw [hsub, norm_sub_sq_real, real_inner_smul_right, real_inner_comm,
      norm_smul, Real.norm_of_nonneg hα₀, mul_pow]
    ring
  simp_rw [hexp]
  have hp1 : Integrable (fun batch ↦ ‖x - y‖ ^ 2 -
      2 * α * ⟪miniBatchOp (B := B) Fhat x batch - miniBatchOp (B := B) Fhat y batch, x - y⟫_ℝ)
      (miniBatchMeasure B ν) :=
    (integrable_const (‖x - y‖ ^ 2)).sub (hinner_int.const_mul (2 * α))
  have hp2 : Integrable (fun batch ↦
      α ^ 2 * ‖miniBatchOp (B := B) Fhat x batch - miniBatchOp (B := B) Fhat y batch‖ ^ 2)
      (miniBatchMeasure B ν) := hdiff_sq.const_mul (α ^ 2)
  rw [integral_add hp1 hp2,
    integral_sub (integrable_const (‖x - y‖ ^ 2)) (hinner_int.const_mul (2 * α)),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    integral_inner_const_right (x - y) hdiff_int, integral_sub hFx_int hFy_int,
    integral_miniBatchOp hB horacle x, integral_miniBatchOp hB horacle y]
  have hmb_coc := isCocoerciveInExpectation_miniBatchOp hB hL horacle hcoc x y
  rw [integral_const_mul] at hmb_coc
  have hαL : α * L ≤ 2 := (le_div_iff₀ hL).mp hα
  have hcoef : α ^ 2 ≤ 2 * α * (1 / L) := by
    have h1 : α * (α * L) ≤ α * 2 := mul_le_mul_of_nonneg_left hαL hα₀
    have hL' : L ≠ 0 := hL.ne'
    calc α ^ 2 = α * (α * L) / L := by field_simp [hL']
      _ ≤ (α * 2) / L := div_le_div_of_nonneg_right h1 hL.le
      _ = 2 * α * (1 / L) := by ring
  have hnonneg : 0 ≤ ∫ batch,
      ‖miniBatchOp (B := B) Fhat x batch - miniBatchOp (B := B) Fhat y batch‖ ^ 2
      ∂(miniBatchMeasure B ν) := integral_nonneg fun _ ↦ sq_nonneg _
  have h1 : 2 * α * ((1 / L) * ∫ batch,
      ‖miniBatchOp (B := B) Fhat x batch - miniBatchOp (B := B) Fhat y batch‖ ^ 2
      ∂(miniBatchMeasure B ν)) ≤ 2 * α * ⟪F x - F y, x - y⟫_ℝ :=
    mul_le_mul_of_nonneg_left hmb_coc (by positivity)
  have h2 : α ^ 2 * ∫ batch,
      ‖miniBatchOp (B := B) Fhat x batch - miniBatchOp (B := B) Fhat y batch‖ ^ 2
      ∂(miniBatchMeasure B ν) ≤
      (2 * α * (1 / L)) * ∫ batch,
      ‖miniBatchOp (B := B) Fhat x batch - miniBatchOp (B := B) Fhat y batch‖ ^ 2
      ∂(miniBatchMeasure B ν) := mul_le_mul_of_nonneg_right hcoef hnonneg
  linarith

/-- Independent copy squared difference bound (used in the base case of Lemma A.2, `arxiv.tex`,
line 916): for two independent mini-batches $\mathcal{B}, \mathcal{B}'$,
$\mathbb{E}[\|\mathbb{T}_{\mathcal{B}}(x) - \mathbb{T}_{\mathcal{B}'}(x)\|^2]
\le 2 \frac{\alpha^2 \sigma^2}{B}$. -/
theorem integral_norm_independent_copy_diff_sq_le [CompleteSpace E] {B : ℕ} (hB : 0 < B)
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {F : E → E} {Fhat : E → Ξ → E} {σ : ℝ}
    (h : IsStochasticOracle F Fhat ν σ) (α : ℝ) (x : E) :
    ∫ p : (Fin B → Ξ) × (Fin B → Ξ),
        ‖miniBatchT (B := B) α Fhat x p.1 - miniBatchT (B := B) α Fhat x p.2‖ ^ 2
        ∂((miniBatchMeasure B ν).prod (miniBatchMeasure B ν)) ≤
      2 * (α ^ 2 * σ ^ 2 / (B : ℝ)) := by
  let μB := miniBatchMeasure B ν
  let e : (Fin B → Ξ) → E := fun b ↦ miniBatchT (B := B) α Fhat x b - nonexpansiveOp α F x
  have he_m : AEStronglyMeasurable e μB :=
    (aestronglyMeasurable_const.sub ((aestronglyMeasurable_miniBatchOp h x).const_smul α)).sub
      aestronglyMeasurable_const
  have he_sq : Integrable (fun b ↦ ‖e b‖ ^ 2) μB := by
    have hnorm : (fun b ↦ ‖e b‖ ^ 2) =
        fun b ↦ α ^ 2 * ‖miniBatchOp (B := B) Fhat x b - F x‖ ^ 2 := by
      ext b
      have hv : e b = -(α • (miniBatchOp (B := B) Fhat x b - F x)) := by
        simp only [e, miniBatchT_def, nonexpansiveOp_apply, smul_sub]
        abel
      rw [hv, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hnorm]
    exact (integrable_norm_sub_sq (aestronglyMeasurable_miniBatchOp h x) aestronglyMeasurable_const
      (integrable_norm_sq_miniBatchOp h x) (integrable_const _)).const_mul (α ^ 2)
  have he_int : Integrable e μB := integrable_of_integrable_norm_sq he_m he_sq
  have he_mean : ∫ b, e b ∂μB = 0 := by
    have hT_int : Integrable (miniBatchT (B := B) α Fhat x) μB :=
      (integrable_const x).sub
        ((integrable_of_integrable_norm_sq (aestronglyMeasurable_miniBatchOp h x)
          (integrable_norm_sq_miniBatchOp h x)).smul α)
    change ∫ b, (miniBatchT (B := B) α Fhat x b - nonexpansiveOp α F x) ∂μB = 0
    rw [integral_sub hT_int (integrable_const (nonexpansiveOp α F x)),
      integral_miniBatchT hB h α x, integral_const, probReal_univ, one_smul, sub_self]
  have hexp : ∀ p : (Fin B → Ξ) × (Fin B → Ξ),
      ‖miniBatchT (B := B) α Fhat x p.1 - miniBatchT (B := B) α Fhat x p.2‖ ^ 2 =
        ‖e p.1‖ ^ 2 - 2 * ⟪e p.1, e p.2⟫_ℝ + ‖e p.2‖ ^ 2 := by
    intro p
    have hsub : miniBatchT (B := B) α Fhat x p.1 - miniBatchT (B := B) α Fhat x p.2 =
        e p.1 - e p.2 := by
      simp only [e]
      abel
    rw [hsub, norm_sub_sq_real]
  have h1_int : Integrable (fun p : (Fin B → Ξ) × (Fin B → Ξ) ↦ ‖e p.1‖ ^ 2) (μB.prod μB) :=
    he_sq.comp_fst μB
  have h2_int : Integrable (fun p : (Fin B → Ξ) × (Fin B → Ξ) ↦ ‖e p.2‖ ^ 2) (μB.prod μB) :=
    he_sq.comp_snd μB
  have hcross_int : Integrable (fun p : (Fin B → Ξ) × (Fin B → Ξ) ↦ ⟪e p.1, e p.2⟫_ℝ)
      (μB.prod μB) :=
    integrable_inner_of_integrable_norm_sq (he_m.comp_fst) (he_m.comp_snd) h1_int h2_int
  have hsub_int :
      Integrable (fun p : (Fin B → Ξ) × (Fin B → Ξ) ↦ ‖e p.1‖ ^ 2 - 2 * ⟪e p.1, e p.2⟫_ℝ)
      (μB.prod μB) := h1_int.sub (hcross_int.const_mul 2)
  simp_rw [hexp]
  change ∫ p : (Fin B → Ξ) × (Fin B → Ξ),
      (‖e p.1‖ ^ 2 - 2 * ⟪e p.1, e p.2⟫_ℝ + ‖e p.2‖ ^ 2) ∂(μB.prod μB) ≤
    2 * (α ^ 2 * σ ^ 2 / (B : ℝ))
  rw [integral_add hsub_int h2_int,
    integral_sub h1_int (hcross_int.const_mul 2), integral_const_mul]
  have h1_eq : ∫ p : (Fin B → Ξ) × (Fin B → Ξ), ‖e p.1‖ ^ 2 ∂(μB.prod μB) =
      ∫ b, ‖e b‖ ^ 2 ∂μB := by
    rw [integral_prod _ h1_int]
    simp [probReal_univ]
  have h2_eq : ∫ p : (Fin B → Ξ) × (Fin B → Ξ), ‖e p.2‖ ^ 2 ∂(μB.prod μB) =
      ∫ b, ‖e b‖ ^ 2 ∂μB := by
    rw [integral_prod_symm _ h2_int]
    simp [probReal_univ]
  have hcross_eq : ∫ p : (Fin B → Ξ) × (Fin B → Ξ), ⟪e p.1, e p.2⟫_ℝ ∂(μB.prod μB) = 0 := by
    have hprod : ∫ p : (Fin B → Ξ) × (Fin B → Ξ), (innerSL ℝ) (e p.1) (e p.2) ∂(μB.prod μB) =
        (innerSL ℝ) (∫ b₁, e b₁ ∂μB) (∫ b₂, e b₂ ∂μB) :=
      integral_prod_bilin (innerSL ℝ) he_int he_int
    simp only [innerSL_apply_apply] at hprod
    rw [hprod, he_mean, inner_zero_left]
  rw [h1_eq, h2_eq, hcross_eq]
  have hvar := integral_norm_miniBatchT_sub_sq_le hB h α x
  change ∫ b, ‖e b‖ ^ 2 ∂μB ≤ α ^ 2 * σ ^ 2 / (B : ℝ) at hvar
  linarith

end MiniBatch

end Papers.arxiv_2608_12043
