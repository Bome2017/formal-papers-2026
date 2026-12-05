module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boao Kong, Hengrui Zhang, Kun Yuan, "On the
   Convergence of Stochastic Gradient Descent with Perturbed Forward-Backward Passes",
   arXiv:2602.20646 (v1), https://arxiv.org/abs/2602.20646. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_20646.Smoothness
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.CompositeError.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import TauCeti.Probability.Independence.CondExp

/-!
# Stochastic Assumptions, Moment Inequalities, and Unbiasedness Bridge

This module formalizes Assumptions 1, 2, and 4 of `arXiv:2602.20646v1` together with conditional
Jensen / tower moment inequalities, regularizer continuity and linear growth, and the step-wise
independence bridge from the population stochastic gradient oracle (`HasStochasticOracle`) to its
filtration-conditional counterpart (`HasIterGradOracle`) under standard Lean axioms.

## Main definitions and results

* `Papers.arxiv_2602_20646.HasSmoothLoss`: Assumption 1 (`L_{∇ℓ}`-smoothness of `ℓ`).
* `Papers.arxiv_2602_20646.HasStochasticOracle`,
  `Papers.arxiv_2602_20646.HasIterGradOracle`: Assumption 2 (unbiased stochastic gradient
  and variance bound `σ²` on the data distribution and conditioned on `ℱ t`).
* `Papers.arxiv_2602_20646.HasPLCondition`, `Papers.arxiv_2602_20646.initGap`:
  Assumption 4 (`μ`-Polyak–Łojasiewicz inequality) and initial optimality gap `Δ₀ = ℓ(w₀) - ℓ*`.
* `Papers.arxiv_2602_20646.integral_norm_condExp_sq_le`,
  `Papers.arxiv_2602_20646.integral_norm_condExp_sq_le_of_le`,
  `Papers.arxiv_2602_20646.integral_norm_condExp_pow_four_le`,
  `Papers.arxiv_2602_20646.integral_sq_condExp_norm_sq_le`: conditional Jensen and tower
  inequalities for second and fourth moments.
* `Papers.arxiv_2602_20646.HasStochasticOracle.condExp_grad_and_sq_dev_of_indep`: derives
  conditional unbiasedness and variance bounds from sample independence.
-/

public section

namespace Papers.arxiv_2602_20646

open MeasureTheory PaperLib
open scoped InnerProductSpace

/-! ### Assumptions 1, 2, and 4 -/

/-- Assumption 1 (`main.tex:443–446`): the population objective `ℓ` has `L_{∇ℓ}`-Lipschitz
continuous gradient with `L_{∇ℓ} > 0`. -/
structure HasSmoothLoss {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (dataDist : Measure (EuclideanSpace ℝ (Fin (d_y 0))))
    (L_dl : ℝ) : Prop where
  /-- Positivity of the gradient Lipschitz constant `L_{∇ℓ} > 0`. -/
  l_dl_pos : 0 < L_dl
  /-- `L_{∇ℓ}`-Lipschitz gradient property of `populationLoss net dataDist`. -/
  lipGrad : TauCeti.HasLipschitzGrad L_dl (populationLoss net dataDist)
    (gradient (populationLoss net dataDist))

/-- Quadratic smoothness `Optimization.HasQuadSmooth` derived from `HasSmoothLoss`. -/
theorem HasSmoothLoss.hasQuadSmooth {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    {net : OperatorChain N d_y d_w} {dataDist : Measure (EuclideanSpace ℝ (Fin (d_y 0)))}
    {L_dl : ℝ} (h : HasSmoothLoss net dataDist L_dl) :
    Optimization.HasQuadSmooth L_dl (populationLoss net dataDist)
      (gradient (populationLoss net dataDist)) :=
  Optimization.HasQuadSmooth.of_hasLipschitzGrad h.l_dl_pos h.lipGrad

/-- Quadratic descent upper bound for `populationLoss` under `HasSmoothLoss`. -/
theorem HasSmoothLoss.apply_le_add_inner_add_div_norm_sq {N : ℕ} {d_y : Fin (N + 1) → ℕ}
    {d_w : Fin N → ℕ} {net : OperatorChain N d_y d_w}
    {dataDist : Measure (EuclideanSpace ℝ (Fin (d_y 0)))} {L_dl : ℝ}
    (h : HasSmoothLoss net dataDist L_dl) (w w' : WeightSpace N d_w) :
    populationLoss net dataDist w' ≤ populationLoss net dataDist w +
      ⟪gradient (populationLoss net dataDist) w, w' - w⟫_ℝ + L_dl / 2 * ‖w' - w‖ ^ 2 :=
  h.lipGrad.apply_le_add_inner_add_div_norm_sq w w'

/-- Assumption 4 (`main.tex:483–489`): `populationLoss` satisfies the `μ`-Polyak–Łojasiewicz
condition with optimal value `ℓ*` and `μ > 0`. -/
structure HasPLCondition {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (dataDist : Measure (EuclideanSpace ℝ (Fin (d_y 0))))
    (μ ℓStar : ℝ) : Prop where
  /-- `μ`-Polyak–Łojasiewicz inequality `2 μ (ℓ(w) - ℓ*) ≤ ‖∇ℓ(w)‖²` with `ℓ* ≤ ℓ(w)`. -/
  pl : TauCeti.IsPolyakLojasiewicz μ ℓStar (populationLoss net dataDist)
    (gradient (populationLoss net dataDist))

/-- Under `HasPLCondition`, `0 < μ`. -/
theorem HasPLCondition.mu_pos {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    {net : OperatorChain N d_y d_w} {dataDist : Measure (EuclideanSpace ℝ (Fin (d_y 0)))}
    {μ ℓStar : ℝ} (h : HasPLCondition net dataDist μ ℓStar) : 0 < μ :=
  h.pl.pos

/-- Under `HasPLCondition`, `ℓ* ≤ ℓ(w)`. -/
theorem HasPLCondition.le_apply {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    {net : OperatorChain N d_y d_w} {dataDist : Measure (EuclideanSpace ℝ (Fin (d_y 0)))}
    {μ ℓStar : ℝ} (h : HasPLCondition net dataDist μ ℓStar) (w : WeightSpace N d_w) :
    ℓStar ≤ populationLoss net dataDist w :=
  h.pl.le_apply w

/-- Under `HasPLCondition`, `2 μ (ℓ(w) - ℓ*) ≤ ‖∇ℓ(w)‖²`. -/
theorem HasPLCondition.two_mul_sub_le_norm_sq {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    {net : OperatorChain N d_y d_w} {dataDist : Measure (EuclideanSpace ℝ (Fin (d_y 0)))}
    {μ ℓStar : ℝ} (h : HasPLCondition net dataDist μ ℓStar) (w : WeightSpace N d_w) :
    2 * μ * (populationLoss net dataDist w - ℓStar) ≤
      ‖gradient (populationLoss net dataDist) w‖ ^ 2 :=
  h.pl.two_mul_sub_le_norm_sq w

/-- Under both `HasSmoothLoss` and `HasPLCondition`, either `ℓ` is identically `ℓ*` or
`μ ≤ L_{∇ℓ}`. -/
theorem HasSmoothLoss.le_of_hasPLCondition {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    {net : OperatorChain N d_y d_w} {dataDist : Measure (EuclideanSpace ℝ (Fin (d_y 0)))}
    {L_dl μ ℓStar : ℝ} (hs : HasSmoothLoss net dataDist L_dl)
    (hpl : HasPLCondition net dataDist μ ℓStar) :
    (∀ w : WeightSpace N d_w, populationLoss net dataDist w = ℓStar) ∨ μ ≤ L_dl :=
  hs.hasQuadSmooth.le_of_isPolyakLojasiewicz hpl.pl

/-- Initial optimality gap `Δ₀ = ℓ(w₀) - ℓ*` (`main.tex:400`). -/
noncomputable def initGap {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (dataDist : Measure (EuclideanSpace ℝ (Fin (d_y 0))))
    (ℓStar : ℝ) (w₀ : WeightSpace N d_w) : ℝ :=
  populationLoss net dataDist w₀ - ℓStar

/-- Unapplied unfolding equation for `initGap`. -/
theorem initGap_def {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (dataDist : Measure (EuclideanSpace ℝ (Fin (d_y 0))))
    (ℓStar : ℝ) (w₀ : WeightSpace N d_w) :
    initGap net dataDist ℓStar w₀ = populationLoss net dataDist w₀ - ℓStar := by rfl

/-- Assumption 2 (`main.tex:448–454`) on the data distribution: unperturbed sample gradients
`u + r` have expectation `∇ℓ(w)` and bounded variance `≤ σ²` with `σ > 0`. -/
structure HasStochasticOracle {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (dataDist : Measure (EuclideanSpace ℝ (Fin (d_y 0))))
    (σ : ℝ) : Prop where
  /-- Positivity of the stochastic noise bound `σ > 0`. -/
  sigma_pos : 0 < σ
  /-- Integrability of the unperturbed sample gradient under `dataDist`. -/
  integrable_grad : ∀ w : WeightSpace N d_w,
    Integrable (fun x ↦ weightGrad net x w + regGrad net w) dataDist
  /-- Integrability of the squared stochastic gradient deviation under `dataDist`. -/
  integrable_sq_dev : ∀ w : WeightSpace N d_w,
    Integrable (fun x ↦
      ‖(weightGrad net x w + regGrad net w) - gradient (populationLoss net dataDist) w‖ ^ 2)
      dataDist
  /-- Unbiasedness `E_{x ~ D}[u(x, w) + r(w)] = ∇ℓ(w)`. -/
  unbiased : ∀ w : WeightSpace N d_w,
    ∫ x, (weightGrad net x w + regGrad net w) ∂dataDist =
      gradient (populationLoss net dataDist) w
  /-- Bounded variance `E_{x ~ D}[‖u(x, w) + r(w) - ∇ℓ(w)‖²] ≤ σ²`. -/
  var_le : ∀ w : WeightSpace N d_w,
    ∫ x, ‖(weightGrad net x w + regGrad net w) -
      gradient (populationLoss net dataDist) w‖ ^ 2 ∂dataDist ≤ σ ^ 2

/-- Conditional form of Assumption 2 (`main.tex:818, 825`) along the stochastic iterate
sequence `w` with respect to the iteration filtration `ℱ`. -/
structure HasIterGradOracle {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (dataDist : Measure (EuclideanSpace ℝ (Fin (d_y 0))))
    (P : @Measure Ω mΩ) (ℱ : Filtration ℕ mΩ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin (d_y 0)))
    (w : ℕ → Ω → WeightSpace N d_w) (σ : ℝ) : Prop where
  /-- Positivity of the stochastic noise bound `σ > 0`. -/
  sigma_pos : 0 < σ
  /-- Integrability of the exact stochastic gradient `u^(t) + r^(t)`. -/
  integrable_grad : ∀ t, Integrable (fun ω ↦ weightGrad net (x t ω) (w t ω) + regGrad net (w t ω)) P
  /-- Integrability of the squared gradient noise `‖(u^(t) + r^(t)) - ∇ℓ(w^(t))‖²`. -/
  integrable_sq_dev : ∀ t, Integrable (fun ω ↦
    ‖(weightGrad net (x t ω) (w t ω) + regGrad net (w t ω)) -
      gradient (populationLoss net dataDist) (w t ω)‖ ^ 2) P
  /-- Conditional unbiasedness `E_t[u^(t) + r^(t)] = ∇ℓ(w^(t))` a.s. -/
  condExp_grad_eq : ∀ t,
    P[fun ω ↦ weightGrad net (x t ω) (w t ω) + regGrad net (w t ω) | ℱ t] =ᵐ[P]
      fun ω ↦ gradient (populationLoss net dataDist) (w t ω)
  /-- Conditional variance bound `E_t[‖(u^(t) + r^(t)) - ∇ℓ(w^(t))‖²] ≤ σ²` a.s. -/
  condExp_sq_dev_le : ∀ t,
    P[fun ω ↦ ‖(weightGrad net (x t ω) (w t ω) + regGrad net (w t ω)) -
        gradient (populationLoss net dataDist) (w t ω)‖ ^ 2 | ℱ t] ≤ᵐ[P]
      fun _ ↦ σ ^ 2

/-! ### Elementary norm and conditional expectation bounds -/

/-- Two-term Cauchy-Schwarz square bound `‖a + b‖² ≤ 2‖a‖² + 2‖b‖²`. -/
theorem norm_add_sq_le_two {E : Type*} [SeminormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have htri : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have hsq : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr htri
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- Three-term Cauchy-Schwarz square bound `‖a + b + c‖² ≤ 3‖a‖² + 3‖b‖² + 3‖c‖²`. -/
theorem norm_add_three_sq_le_three {E : Type*} [SeminormedAddCommGroup E] (a b c : E) :
    ‖a + b + c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
  have htri : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
    linarith [norm_add_le (a + b) c, norm_add_le a b]
  have hsq : ‖a + b + c‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
      (norm_nonneg _))).mpr htri
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖)]

/-- Two-term fourth-power bound `‖a + b‖⁴ ≤ 8‖a‖⁴ + 8‖b‖⁴`. -/
theorem norm_add_pow_four_le_eight {E : Type*} [SeminormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 4 ≤ 8 * ‖a‖ ^ 4 + 8 * ‖b‖ ^ 4 := by
  have h1 : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := norm_add_sq_le_two a b
  have h2 : (‖a + b‖ ^ 2) ^ 2 ≤ (2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2) ^ 2 :=
    (sq_le_sq₀ (sq_nonneg _) (by positivity)).mpr h1
  nlinarith [sq_nonneg (‖a‖ ^ 2 - ‖b‖ ^ 2), show ‖a + b‖ ^ 4 = (‖a + b‖ ^ 2) ^ 2 by ring,
    show ‖a‖ ^ 4 = (‖a‖ ^ 2) ^ 2 by ring, show ‖b‖ ^ 4 = (‖b‖ ^ 2) ^ 2 by ring]

/-- Conditional Jensen inequality for the squared norm: `‖P[Z | m]‖² ≤ᵐ[P] P[‖Z‖² | m]`. -/
theorem norm_condExp_sq_ae_le {Ω E : Type*} {m m₀ : MeasurableSpace Ω} {P : @Measure Ω m₀}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Z : Ω → E} (hZ2 : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) P) :
    (fun ω ↦ ‖P[Z | m] ω‖ ^ 2) ≤ᵐ[P] P[fun ω ↦ ‖Z ω‖ ^ 2 | m] := by
  simpa using Integrable.norm_condExp_rpow_le (m := m) (μ := P) (f := Z)
    (by norm_num : (1 : ℝ) ≤ 2) (by simpa using hZ2)

/-- Conditional Jensen inequality for the fourth power of the norm:
`‖P[Z | m]‖⁴ ≤ᵐ[P] P[‖Z‖⁴ | m]`. -/
theorem norm_condExp_pow_four_ae_le {Ω E : Type*} {m m₀ : MeasurableSpace Ω} {P : @Measure Ω m₀}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Z : Ω → E} (hZ4 : Integrable (fun ω ↦ ‖Z ω‖ ^ 4) P) :
    (fun ω ↦ ‖P[Z | m] ω‖ ^ 4) ≤ᵐ[P] P[fun ω ↦ ‖Z ω‖ ^ 4 | m] := by
  simpa using Integrable.norm_condExp_rpow_le (m := m) (μ := P) (f := Z)
    (by norm_num : (1 : ℝ) ≤ 4) (by simpa using hZ4)

/-- Expectation of squared conditional expectation is bounded by expectation of the squared norm:
`∫ ‖P[Z | m]‖² ∂P ≤ ∫ ‖Z‖² ∂P`. -/
theorem integral_norm_condExp_sq_le {Ω E : Type*} {m m₀ : MeasurableSpace Ω} {P : @Measure Ω m₀}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hm : m ≤ m₀) [SigmaFinite (P.trim hm)]
    {Z : Ω → E} (hZ2 : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) P) :
    ∫ ω, ‖P[Z | m] ω‖ ^ 2 ∂P ≤ ∫ ω, ‖Z ω‖ ^ 2 ∂P := by
  have hint_c : Integrable (P[fun ω ↦ ‖Z ω‖ ^ 2 | m]) P := integrable_condExp
  have hint_lhs : Integrable (fun ω ↦ ‖P[Z | m] ω‖ ^ 2) P := by
    have hsm : StronglyMeasurable (fun ω ↦ ‖P[Z | m] ω‖ ^ 2) :=
      ((stronglyMeasurable_condExp (m := m) (μ := P) (f := Z)).mono hm).norm.pow 2
    refine hint_c.mono' hsm.aestronglyMeasurable ?_
    filter_upwards [norm_condExp_sq_ae_le (m := m) hZ2] with ω hω
    simpa [Real.norm_of_nonneg (sq_nonneg _)] using hω
  calc ∫ ω, ‖P[Z | m] ω‖ ^ 2 ∂P
    _ ≤ ∫ ω, P[fun ω' ↦ ‖Z ω'‖ ^ 2 | m] ω ∂P :=
        integral_mono_ae hint_lhs hint_c (norm_condExp_sq_ae_le (m := m) hZ2)
    _ = ∫ ω, ‖Z ω‖ ^ 2 ∂P := integral_condExp hm

/-- Tower monotonicity for conditional second moments: if `m₁ ≤ m₂`, then
`∫ ‖P[Z | m₁]‖² ∂P ≤ ∫ ‖P[Z | m₂]‖² ∂P`. -/
theorem integral_norm_condExp_sq_le_of_le {Ω E : Type*} {m₁ m₂ m₀ : MeasurableSpace Ω}
    {P : @Measure Ω m₀} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀) [SigmaFinite (P.trim (hm₁₂.trans hm₂))]
    [SigmaFinite (P.trim hm₂)] {Z : Ω → E} (hZ2 : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) P) :
    ∫ ω, ‖P[Z | m₁] ω‖ ^ 2 ∂P ≤ ∫ ω, ‖P[Z | m₂] ω‖ ^ 2 ∂P := by
  have hZ2_m₂ : Integrable (fun ω ↦ ‖P[Z | m₂] ω‖ ^ 2) P := by
    have hsm : StronglyMeasurable (fun ω ↦ ‖P[Z | m₂] ω‖ ^ 2) :=
      ((stronglyMeasurable_condExp (m := m₂) (μ := P) (f := Z)).mono hm₂).norm.pow 2
    refine (integrable_condExp (m := m₂) (μ := P) (f := fun ω ↦ ‖Z ω‖ ^ 2)).mono'
      hsm.aestronglyMeasurable ?_
    filter_upwards [norm_condExp_sq_ae_le (m := m₂) hZ2] with ω hω
    simpa [Real.norm_of_nonneg (sq_nonneg _)] using hω
  have htower : P[Z | m₁] =ᵐ[P] P[P[Z | m₂] | m₁] := (condExp_condExp_of_le hm₁₂ hm₂).symm
  have hcongr : ∫ ω, ‖P[Z | m₁] ω‖ ^ 2 ∂P = ∫ ω, ‖P[P[Z | m₂] | m₁] ω‖ ^ 2 ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [htower] with ω hω
    rw [hω]
  rw [hcongr]
  exact integral_norm_condExp_sq_le (hm₁₂.trans hm₂) hZ2_m₂

/-- On a finite measure space, `L²` integrability follows from `L¹` measurability + `L²` norm. -/
theorem integrable_of_integrable_norm_sq {Ω E : Type*} {m₀ : MeasurableSpace Ω}
    {P : @Measure Ω m₀} [IsFiniteMeasure P] [NormedAddCommGroup E] {Z : Ω → E}
    (hZ_meas : AEStronglyMeasurable Z P) (hZ2 : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) P) :
    Integrable Z P := by
  refine ((integrable_const (1 : ℝ)).add hZ2).mono' hZ_meas ?_
  filter_upwards with ω
  rw [Pi.add_apply]
  nlinarith [sq_nonneg (‖Z ω‖ - 1 / 2)]

/-- On a finite measure space, `L²` norm integrability follows from `L⁴` norm integrability. -/
theorem integrable_norm_sq_of_integrable_norm_pow_four {Ω E : Type*} {m₀ : MeasurableSpace Ω}
    {P : @Measure Ω m₀} [IsFiniteMeasure P] [NormedAddCommGroup E] {Z : Ω → E}
    (hZ4 : Integrable (fun ω ↦ ‖Z ω‖ ^ 4) P) :
    Integrable (fun ω ↦ ‖Z ω‖ ^ 2) P := by
  have hsm : AEStronglyMeasurable (fun ω ↦ ‖Z ω‖ ^ 2) P := by
    have heq : (fun ω ↦ ‖Z ω‖ ^ 2) = fun ω ↦ Real.sqrt (‖Z ω‖ ^ 4) := by
      ext ω
      rw [show ‖Z ω‖ ^ 4 = (‖Z ω‖ ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
    rw [heq]
    exact Real.continuous_sqrt.comp_aestronglyMeasurable hZ4.aestronglyMeasurable
  refine ((integrable_const (1 : ℝ)).add hZ4).mono' hsm ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
  nlinarith [sq_nonneg (‖Z ω‖ ^ 2 - 1 / 2)]

/-- Integrability of `ω ↦ ‖P[Z | m] ω‖²` from integrability of `ω ↦ ‖Z ω‖²`. -/
theorem integrable_norm_condExp_sq {Ω E : Type*} {m m₀ : MeasurableSpace Ω} {P : @Measure Ω m₀}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hm : m ≤ m₀) {Z : Ω → E} (hZ2 : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) P) :
    Integrable (fun ω ↦ ‖P[Z | m] ω‖ ^ 2) P := by
  have hsm : StronglyMeasurable (fun ω ↦ ‖P[Z | m] ω‖ ^ 2) :=
    ((stronglyMeasurable_condExp (m := m) (μ := P) (f := Z)).mono hm).norm.pow 2
  refine (integrable_condExp (m := m) (μ := P) (f := fun ω ↦ ‖Z ω‖ ^ 2)).mono'
    hsm.aestronglyMeasurable ?_
  filter_upwards [norm_condExp_sq_ae_le (m := m) hZ2] with ω hω
  simpa [Real.norm_of_nonneg (sq_nonneg _)] using hω

/-- Expectation of `‖P[Z | m]‖⁴` is bounded by expectation of `‖Z‖⁴`. -/
theorem integral_norm_condExp_pow_four_le {Ω E : Type*} {m m₀ : MeasurableSpace Ω}
    {P : @Measure Ω m₀} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hm : m ≤ m₀) [SigmaFinite (P.trim hm)]
    {Z : Ω → E} (hZ4 : Integrable (fun ω ↦ ‖Z ω‖ ^ 4) P) :
    ∫ ω, ‖P[Z | m] ω‖ ^ 4 ∂P ≤ ∫ ω, ‖Z ω‖ ^ 4 ∂P := by
  have hint_c : Integrable (P[fun ω ↦ ‖Z ω‖ ^ 4 | m]) P := integrable_condExp
  have hint_lhs : Integrable (fun ω ↦ ‖P[Z | m] ω‖ ^ 4) P := by
    have hsm : StronglyMeasurable (fun ω ↦ ‖P[Z | m] ω‖ ^ 4) :=
      ((stronglyMeasurable_condExp (m := m) (μ := P) (f := Z)).mono hm).norm.pow 4
    refine hint_c.mono' hsm.aestronglyMeasurable ?_
    filter_upwards [norm_condExp_pow_four_ae_le (m := m) hZ4] with ω hω
    simpa [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)] using hω
  calc ∫ ω, ‖P[Z | m] ω‖ ^ 4 ∂P
    _ ≤ ∫ ω, P[fun ω' ↦ ‖Z ω'‖ ^ 4 | m] ω ∂P :=
        integral_mono_ae hint_lhs hint_c (norm_condExp_pow_four_ae_le (m := m) hZ4)
    _ = ∫ ω, ‖Z ω‖ ^ 4 ∂P := integral_condExp hm

/-- Expectation of `(P[‖Z‖² | m])²` is bounded by expectation of `‖Z‖⁴`. -/
theorem integral_sq_condExp_norm_sq_le {Ω E : Type*} {m m₀ : MeasurableSpace Ω}
    {P : @Measure Ω m₀} [NormedAddCommGroup E]
    (hm : m ≤ m₀) [SigmaFinite (P.trim hm)]
    {Z : Ω → E} (hZ4 : Integrable (fun ω ↦ ‖Z ω‖ ^ 4) P) :
    ∫ ω, (P[fun ω' ↦ ‖Z ω'‖ ^ 2 | m] ω) ^ 2 ∂P ≤ ∫ ω, ‖Z ω‖ ^ 4 ∂P := by
  have hY2 : Integrable (fun ω ↦ ‖‖Z ω‖ ^ 2‖ ^ 2) P := by
    simpa [Real.norm_of_nonneg (sq_nonneg _), show ∀ ω, (‖Z ω‖ ^ 2) ^ 2 = ‖Z ω‖ ^ 4 by
      intro ω; ring] using hZ4
  have h := integral_norm_condExp_sq_le (E := ℝ) hm hY2
  calc ∫ ω, (P[fun ω' ↦ ‖Z ω'‖ ^ 2 | m] ω) ^ 2 ∂P
    _ = ∫ ω, ‖P[fun ω' ↦ ‖Z ω'‖ ^ 2 | m] ω‖ ^ 2 ∂P := by
        simp_rw [Real.norm_eq_abs, sq_abs]
    _ ≤ ∫ ω, ‖‖Z ω‖ ^ 2‖ ^ 2 ∂P := h
    _ = ∫ ω, ‖Z ω‖ ^ 4 ∂P := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        dsimp only
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        ring

/-! ### Loss integrability, regularizer continuity, and stochastic oracle bridge -/

/-- Quadratic growth bound `|ℓ(w) - ℓ(0)| ≤ ‖∇ℓ(0)‖ * ‖w‖ + (L_{∇ℓ} / 2) * ‖w‖²`. -/
theorem HasSmoothLoss.abs_sub_apply_zero_le {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    {net : OperatorChain N d_y d_w} {dataDist : Measure (EuclideanSpace ℝ (Fin (d_y 0)))}
    {L_dl : ℝ} (hs : HasSmoothLoss net dataDist L_dl) (w : WeightSpace N d_w) :
    |populationLoss net dataDist w - populationLoss net dataDist 0| ≤
      ‖gradient (populationLoss net dataDist) 0‖ * ‖w‖ + L_dl / 2 * ‖w‖ ^ 2 := by
  have hsand := hs.lipGrad.abs_sub_sub_inner_le 0 w
  rw [sub_zero] at hsand
  have htri : |populationLoss net dataDist w - populationLoss net dataDist 0| ≤
      |populationLoss net dataDist w - populationLoss net dataDist 0 -
        ⟪gradient (populationLoss net dataDist) 0, w⟫_ℝ| +
      |⟪gradient (populationLoss net dataDist) 0, w⟫_ℝ| := by
    have h1 := abs_add_le
      (populationLoss net dataDist w - populationLoss net dataDist 0 -
        ⟪gradient (populationLoss net dataDist) 0, w⟫_ℝ)
      ⟪gradient (populationLoss net dataDist) 0, w⟫_ℝ
    simpa [sub_add_cancel] using h1
  have hcs : |⟪gradient (populationLoss net dataDist) 0, w⟫_ℝ| ≤
      ‖gradient (populationLoss net dataDist) 0‖ * ‖w‖ :=
    abs_real_inner_le_norm _ _
  linarith

/-- On a finite measure space, `ℓ(w(·))` is integrable whenever `‖w(·)‖²` is integrable. -/
theorem HasSmoothLoss.integrable_loss_of_integrable_sq {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : @Measure Ω m₀} [IsFiniteMeasure P]
    {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    {net : OperatorChain N d_y d_w} {dataDist : Measure (EuclideanSpace ℝ (Fin (d_y 0)))}
    {L_dl : ℝ} (hs : HasSmoothLoss net dataDist L_dl) {w : Ω → WeightSpace N d_w}
    (hw_meas : AEStronglyMeasurable w P) (hw2 : Integrable (fun ω ↦ ‖w ω‖ ^ 2) P) :
    Integrable (fun ω ↦ populationLoss net dataDist (w ω)) P := by
  have hw1 : Integrable (fun ω ↦ ‖w ω‖) P := (integrable_of_integrable_norm_sq hw_meas hw2).norm
  have hbound : Integrable (fun ω ↦
      |populationLoss net dataDist 0| +
      ‖gradient (populationLoss net dataDist) 0‖ * ‖w ω‖ + L_dl / 2 * ‖w ω‖ ^ 2) P :=
    ((integrable_const _).add (hw1.const_mul _)).add (hw2.const_mul _)
  refine hbound.mono' (hs.lipGrad.continuous.comp_aestronglyMeasurable hw_meas) ?_
  filter_upwards with ω
  have hsub := hs.abs_sub_apply_zero_le (w ω)
  have hle : |populationLoss net dataDist (w ω)| ≤
      |populationLoss net dataDist 0| +
      |populationLoss net dataDist (w ω) - populationLoss net dataDist 0| := by
    have h1 := abs_add_le (populationLoss net dataDist 0)
      (populationLoss net dataDist (w ω) - populationLoss net dataDist 0)
    simpa [add_sub_cancel] using h1
  rw [Real.norm_eq_abs]
  linarith

/-- On a finite measure space, `‖∇ℓ(w(·))‖²` is integrable whenever `‖w(·)‖²` is integrable. -/
theorem HasSmoothLoss.integrable_sq_grad_of_integrable_sq {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : @Measure Ω m₀} [IsFiniteMeasure P]
    {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    {net : OperatorChain N d_y d_w} {dataDist : Measure (EuclideanSpace ℝ (Fin (d_y 0)))}
    {L_dl : ℝ} (hs : HasSmoothLoss net dataDist L_dl) {w : Ω → WeightSpace N d_w}
    (hw_meas : AEStronglyMeasurable w P) (hw2 : Integrable (fun ω ↦ ‖w ω‖ ^ 2) P) :
    Integrable (fun ω ↦ ‖gradient (populationLoss net dataDist) (w ω)‖ ^ 2) P := by
  have hbound : Integrable (fun ω ↦
      2 * ‖gradient (populationLoss net dataDist) 0‖ ^ 2 + 2 * L_dl ^ 2 * ‖w ω‖ ^ 2) P :=
    (integrable_const _).add (hw2.const_mul _)
  refine hbound.mono'
    ((hs.lipGrad.continuous_grad.norm.pow 2).comp_aestronglyMeasurable hw_meas) ?_
  filter_upwards with ω
  have hlip := hs.lipGrad.lipschitz (w ω) 0
  rw [sub_zero] at hlip
  have hnorm : ‖gradient (populationLoss net dataDist) (w ω)‖ ≤
      ‖gradient (populationLoss net dataDist) 0‖ + L_dl * ‖w ω‖ := by
    have h1 := norm_add_le
      (gradient (populationLoss net dataDist) (w ω) - gradient (populationLoss net dataDist) 0)
      (gradient (populationLoss net dataDist) 0)
    rw [sub_add_cancel] at h1
    linarith
  have hsq : ‖gradient (populationLoss net dataDist) (w ω)‖ ^ 2 ≤
      (‖gradient (populationLoss net dataDist) 0‖ + L_dl * ‖w ω‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _)
      (add_nonneg (norm_nonneg _) (mul_nonneg hs.l_dl_pos.le (norm_nonneg _)))).mpr hnorm
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (‖gradient (populationLoss net dataDist) 0‖ - L_dl * ‖w ω‖)]

/-- Under `HasOperatorSmoothness` and `HasStochasticOracle` on a probability measure `dataDist`,
`regGrad net w` equals `∇ℓ(w) - E_{x ~ dataDist}[weightGrad net x w]`. -/
theorem regGrad_eq_gradient_sub_integral {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    {net : OperatorChain N d_y d_w} {dataDist : Measure (EuclideanSpace ℝ (Fin (d_y 0)))}
    [IsProbabilityMeasure dataDist] {C_df C_d2f L_f L_df L_d2f σ : ℝ}
    (hop : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) (hdN : d_y (Fin.last N) = 1)
    (hor : HasStochasticOracle net dataDist σ) (w : WeightSpace N d_w) :
    regGrad net w =
      gradient (populationLoss net dataDist) w - ∫ x, weightGrad net x w ∂dataDist := by
  have hint_wg : Integrable (fun x ↦ weightGrad net x w) dataDist := by
    refine (integrable_const (Real.sqrt N * C_df * constCv N C_df)).mono'
      ((continuous_weightGrad net (fun i ↦ hop.contDiff_one i)).comp
        (continuous_id.prodMk continuous_const)).aestronglyMeasurable ?_
    filter_upwards with x
    exact hop.norm_weightGrad_le hdN x w
  have hint_rg : Integrable (fun _ : EuclideanSpace ℝ (Fin (d_y 0)) ↦ regGrad net w) dataDist :=
    integrable_const _
  have hunb := hor.unbiased w
  rw [integral_add hint_wg hint_rg, integral_const, probReal_univ, one_smul] at hunb
  exact eq_sub_of_add_eq' hunb

/-- Under `HasSmoothLoss`, `HasOperatorSmoothness`, and `HasStochasticOracle` on a probability
measure `dataDist`, `regGrad net` is continuous. -/
theorem continuous_regGrad_of_oracle {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    {net : OperatorChain N d_y d_w} {dataDist : Measure (EuclideanSpace ℝ (Fin (d_y 0)))}
    [IsProbabilityMeasure dataDist] {L_dl C_df C_d2f L_f L_df L_d2f σ : ℝ}
    (hs : HasSmoothLoss net dataDist L_dl)
    (hop : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) (hdN : d_y (Fin.last N) = 1)
    (hor : HasStochasticOracle net dataDist σ) :
    Continuous (regGrad net) := by
  have heq : regGrad net = fun w ↦
      gradient (populationLoss net dataDist) w - ∫ x, weightGrad net x w ∂dataDist := by
    ext w i
    rw [regGrad_eq_gradient_sub_integral hop hdN hor w]
  rw [heq]
  refine hs.lipGrad.continuous_grad.sub ?_
  refine continuous_of_dominated (F := fun w x ↦ weightGrad net x w)
    (bound := fun _ ↦ Real.sqrt N * C_df * constCv N C_df) ?_ ?_
    (integrable_const _) ?_
  · intro w
    exact ((continuous_weightGrad net (fun i ↦ hop.contDiff_one i)).comp
      (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  · intro w
    filter_upwards with x
    exact hop.norm_weightGrad_le hdN x w
  · exact Filter.Eventually.of_forall fun x ↦
      (continuous_weightGrad net (fun i ↦ hop.contDiff_one i)).comp
        (continuous_const.prodMk continuous_id)

/-- Linear growth bound on `‖regGrad net w‖` from `HasSmoothLoss`, `HasOperatorSmoothness`, and
`HasStochasticOracle`. -/
theorem norm_regGrad_le_of_oracle {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    {net : OperatorChain N d_y d_w} {dataDist : Measure (EuclideanSpace ℝ (Fin (d_y 0)))}
    [IsProbabilityMeasure dataDist] {L_dl C_df C_d2f L_f L_df L_d2f σ : ℝ}
    (hs : HasSmoothLoss net dataDist L_dl)
    (hop : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) (hdN : d_y (Fin.last N) = 1)
    (hor : HasStochasticOracle net dataDist σ) (w : WeightSpace N d_w) :
    ‖regGrad net w‖ ≤
      ‖gradient (populationLoss net dataDist) 0‖ +
        Real.sqrt N * C_df * constCv N C_df + L_dl * ‖w‖ := by
  rw [regGrad_eq_gradient_sub_integral hop hdN hor w]
  have h1 : ‖gradient (populationLoss net dataDist) w‖ ≤
      ‖gradient (populationLoss net dataDist) 0‖ + L_dl * ‖w‖ := by
    have hlip := hs.lipGrad.lipschitz w 0
    rw [sub_zero] at hlip
    have htri := norm_add_le
      (gradient (populationLoss net dataDist) w - gradient (populationLoss net dataDist) 0)
      (gradient (populationLoss net dataDist) 0)
    rw [sub_add_cancel] at htri
    linarith
  have h2 : ‖∫ x, weightGrad net x w ∂dataDist‖ ≤ Real.sqrt N * C_df * constCv N C_df := by
    calc ‖∫ x, weightGrad net x w ∂dataDist‖
      _ ≤ ∫ x, ‖weightGrad net x w‖ ∂dataDist := norm_integral_le_integral_norm _
      _ ≤ ∫ _x, Real.sqrt N * C_df * constCv N C_df ∂dataDist := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall fun x ↦
              hop.norm_weightGrad_le hdN x w)
      _ = Real.sqrt N * C_df * constCv N C_df := by simp
  have hsub := norm_sub_le (gradient (populationLoss net dataDist) w)
    (∫ x, weightGrad net x w ∂dataDist)
  linarith

/-- Independence bridge deriving conditional unbiasedness and conditional variance bound at step
`t` from `HasStochasticOracle`, `HasSmoothLoss`, and `HasOperatorSmoothness`. -/
theorem HasStochasticOracle.condExp_grad_and_sq_dev_of_indep
    {Ω : Type*} {m mΩ : MeasurableSpace Ω} {P : @Measure Ω mΩ} [IsProbabilityMeasure P]
    (hm : m ≤ mΩ)
    {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    {net : OperatorChain N d_y d_w} {dataDist : Measure (EuclideanSpace ℝ (Fin (d_y 0)))}
    [IsProbabilityMeasure dataDist] {L_dl C_df C_d2f L_f L_df L_d2f σ : ℝ}
    (hs : HasSmoothLoss net dataDist L_dl)
    (hop : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) (hdN : d_y (Fin.last N) = 1)
    (hor : HasStochasticOracle net dataDist σ)
    {x : Ω → EuclideanSpace ℝ (Fin (d_y 0))} {w : Ω → WeightSpace N d_w}
    (hx_meas : Measurable x) (hx_law : Measure.map x P = dataDist)
    (hx_indep : ProbabilityTheory.Indep (MeasurableSpace.comap x inferInstance) m P)
    (hw_meas : Measurable[m] w) (hw2 : Integrable (fun ω ↦ ‖w ω‖ ^ 2) P) :
    Integrable (fun ω ↦ weightGrad net (x ω) (w ω) + regGrad net (w ω)) P ∧
      Integrable (fun ω ↦ ‖(weightGrad net (x ω) (w ω) + regGrad net (w ω)) -
        gradient (populationLoss net dataDist) (w ω)‖ ^ 2) P ∧
      P[fun ω ↦ weightGrad net (x ω) (w ω) + regGrad net (w ω) | m] =ᵐ[P]
        (fun ω ↦ gradient (populationLoss net dataDist) (w ω)) ∧
      P[fun ω ↦ ‖(weightGrad net (x ω) (w ω) + regGrad net (w ω)) -
          gradient (populationLoss net dataDist) (w ω)‖ ^ 2 | m] ≤ᵐ[P]
        (fun _ ↦ σ ^ 2) := by
  have hcont_wg : Continuous (fun p : WeightSpace N d_w × EuclideanSpace ℝ (Fin (d_y 0)) ↦
      weightGrad net p.2 p.1) :=
    (continuous_weightGrad net (fun i ↦ hop.contDiff_one i)).comp continuous_swap
  have hcont_rg : Continuous (regGrad net) :=
    continuous_regGrad_of_oracle hs hop hdN hor
  let fgrad : WeightSpace N d_w × EuclideanSpace ℝ (Fin (d_y 0)) → WeightSpace N d_w :=
    fun p ↦ weightGrad net p.2 p.1 + regGrad net p.1
  have hfgrad_sm : StronglyMeasurable fgrad :=
    (hcont_wg.add (hcont_rg.comp continuous_fst)).stronglyMeasurable
  have hw_sm : AEStronglyMeasurable w P :=
    (hw_meas.mono hm le_rfl).stronglyMeasurable.aestronglyMeasurable
  have hw1 : Integrable (fun ω ↦ ‖w ω‖) P := (integrable_of_integrable_norm_sq hw_sm hw2).norm
  have hint_f : Integrable (fun ω ↦ fgrad (w ω, x ω)) P := by
    have hsm : AEStronglyMeasurable (fun ω ↦ fgrad (w ω, x ω)) P :=
      hfgrad_sm.aestronglyMeasurable.comp_measurable ((hw_meas.mono hm le_rfl).prodMk hx_meas)
    let C₀ := 2 * (Real.sqrt N * C_df * constCv N C_df) +
      ‖gradient (populationLoss net dataDist) 0‖
    have hdom : Integrable (fun ω ↦ C₀ + L_dl * ‖w ω‖) P :=
      (integrable_const C₀).add (hw1.const_mul L_dl)
    refine hdom.mono' hsm ?_
    filter_upwards with ω
    have hwg := hop.norm_weightGrad_le hdN (x ω) (w ω)
    have hrg := norm_regGrad_le_of_oracle hs hop hdN hor (w ω)
    have htri := norm_add_le (weightGrad net (x ω) (w ω)) (regGrad net (w ω))
    dsimp only [fgrad, C₀]
    linarith
  let gvar : WeightSpace N d_w × EuclideanSpace ℝ (Fin (d_y 0)) → ℝ := fun p ↦
    ‖(weightGrad net p.2 p.1 + regGrad net p.1) - gradient (populationLoss net dataDist) p.1‖ ^ 2
  have hgvar_sm : StronglyMeasurable gvar :=
    ((hcont_wg.add (hcont_rg.comp continuous_fst)).sub
      (hs.lipGrad.continuous_grad.comp continuous_fst)).norm.pow 2 |>.stronglyMeasurable
  have hint_g : Integrable (fun ω ↦ gvar (w ω, x ω)) P := by
    have hsm : AEStronglyMeasurable (fun ω ↦ gvar (w ω, x ω)) P :=
      hgvar_sm.aestronglyMeasurable.comp_measurable ((hw_meas.mono hm le_rfl).prodMk hx_meas)
    have hdom : Integrable (fun _ ↦ (2 * (Real.sqrt N * C_df * constCv N C_df)) ^ 2) P :=
      integrable_const _
    refine hdom.mono' hsm ?_
    filter_upwards with ω
    have hwg := hop.norm_weightGrad_le hdN (x ω) (w ω)
    have hdiff : (weightGrad net (x ω) (w ω) + regGrad net (w ω)) -
        gradient (populationLoss net dataDist) (w ω) =
        weightGrad net (x ω) (w ω) - ∫ y, weightGrad net y (w ω) ∂dataDist := by
      rw [regGrad_eq_gradient_sub_integral hop hdN hor (w ω)]
      abel
    have hint_norm : ‖∫ y, weightGrad net y (w ω) ∂dataDist‖ ≤
        Real.sqrt N * C_df * constCv N C_df := by
      calc ‖∫ y, weightGrad net y (w ω) ∂dataDist‖
        _ ≤ ∫ y, ‖weightGrad net y (w ω)‖ ∂dataDist := norm_integral_le_integral_norm _
        _ ≤ ∫ _y, Real.sqrt N * C_df * constCv N C_df ∂dataDist := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
              (integrable_const _) (Filter.Eventually.of_forall fun y ↦
                hop.norm_weightGrad_le hdN y (w ω))
        _ = Real.sqrt N * C_df * constCv N C_df := by simp
    have hle : ‖(weightGrad net (x ω) (w ω) + regGrad net (w ω)) -
        gradient (populationLoss net dataDist) (w ω)‖ ≤
        2 * (Real.sqrt N * C_df * constCv N C_df) := by
      rw [hdiff]
      calc ‖weightGrad net (x ω) (w ω) - ∫ y, weightGrad net y (w ω) ∂dataDist‖
        _ ≤ ‖weightGrad net (x ω) (w ω)‖ + ‖∫ y, weightGrad net y (w ω) ∂dataDist‖ :=
            norm_sub_le _ _
        _ ≤ Real.sqrt N * C_df * constCv N C_df + Real.sqrt N * C_df * constCv N C_df :=
            add_le_add hwg hint_norm
        _ = 2 * (Real.sqrt N * C_df * constCv N C_df) := by ring
    dsimp only [gvar]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hnonneg : 0 ≤ 2 * (Real.sqrt N * C_df * constCv N C_df) :=
      mul_nonneg zero_le_two
        (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hop.c_df_pos.le) (constCv_pos N C_df).le)
    exact (sq_le_sq₀ (norm_nonneg _) hnonneg).mpr hle
  have hcond_f := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    hm hw_meas hx_meas hx_indep hfgrad_sm hint_f
  have hcond_g := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    hm hw_meas hx_meas hx_indep hgvar_sm hint_g
  refine ⟨hint_f, hint_g, ?_, ?_⟩
  · filter_upwards [hcond_f] with ω hω
    simpa [fgrad, hx_law, hor.unbiased (w ω)] using hω
  · filter_upwards [hcond_g] with ω hω
    rw [hω, hx_law]
    exact hor.var_le (w ω)

end Papers.arxiv_2602_20646
