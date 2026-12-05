module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikael Møller Høgsgaard,
   Patrick Rebeschini, and Tobias Wegel, "Aggregation with Exponential Weights
   is Optimal in Expectation", arXiv:2607.02247 (v1),
   https://arxiv.org/abs/2607.02247. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2607.02247/README.md. -/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.Analysis.Convex.Strong

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Model Selection Aggregation with Exponential Weights: Core Definitions

This module formalizes the statistical learning setup, loss regularity class, aggregation with
exponential weights (AEW) estimator, exponentially tilted leave-one-out weights, and the finite
Gibbs variational inequality from `arXiv:2607.02247v1`
(`EW_main.tex`):

1. **Squared loss (`Papers.arxiv_2607_02247.sqLoss`)**: evaluation, nonnegativity, symmetry, and
   product and subtype measurability.
2. **Bounded, Lipschitz, strongly convex losses
   (`Papers.arxiv_2607_02247.IsBoundedLipStrongConvexLoss`)**:
   convex prediction/label domain $Y \subseteq \mathbb{R}$, nonnegativity and upper bound $B > 0$,
   $L$-Lipschitz continuity in the first argument, $\mu$-strong convexity via convexity of
   $\widehat{y} \mapsto \ell(\widehat{y}, y) - \frac{\mu}{2}\widehat{y}^2$, equivalence with
   `StrongConvexOn`, instantiation for squared loss on $[0, b]$ with $(B, L, \mu) = (b^2, 2b, 2)$,
   and failure of strong convexity for linear loss on $[0, 1]$.
3. **Population risk, i.i.d. sample law, empirical risk, AEW weights, and AEW estimator**:
   `Papers.arxiv_2607_02247.expectedRisk`, `Papers.arxiv_2607_02247.sampleLaw`,
   `Papers.arxiv_2607_02247.empiricalRisk`, `Papers.arxiv_2607_02247.aewWeight`, and
   `aewEstimator`, together with simplex normalization, softmax representation,
   convex-codomain preservation, joint measurability, and sample-law integrability of the population
   risk of the AEW estimator.
4. **Exponentially tilted weights and leave-one-out weight identity**:
   `Papers.arxiv_2607_02247.tiltedWeight`, partition-function positivity and lower bound `1 ≤ Z`,
   simplex preservation, and the exact leave-one-out identity expressing `aewWeight` on
   `i.removeNth z` as `tiltedWeight` applied to the full-sample `aewWeight` on `z`.
5. **Elementary variational inequality for exponential weights**:
   `Papers.arxiv_2607_02247.sum_softmax_neg_div_mul_le_inf'_add`,
   `Papers.arxiv_2607_02247.sum_exp_neg_div_mul_le_inf'_add`, and
   `Papers.arxiv_2607_02247.sum_aewWeight_mul_sum_loss_le`.

## Main declarations

- `Papers.arxiv_2607_02247.sqLoss`, `Papers.arxiv_2607_02247.sqLoss_def`,
  `Papers.arxiv_2607_02247.sqLoss_apply`, `Papers.arxiv_2607_02247.sqLoss_nonneg`,
  `Papers.arxiv_2607_02247.sqLoss_self`, `Papers.arxiv_2607_02247.sqLoss_comm`,
  `Papers.arxiv_2607_02247.measurable_sqLoss`,
  `Papers.arxiv_2607_02247.measurable_sqLoss_subtype`.
- `Papers.arxiv_2607_02247.IsBoundedLipStrongConvexLoss`,
  `Papers.arxiv_2607_02247.isBoundedLipStrongConvexLoss_iff`,
  `Papers.arxiv_2607_02247.IsBoundedLipStrongConvexLoss.strongConvexOn`,
  `Papers.arxiv_2607_02247.IsBoundedLipStrongConvexLoss.convexOn`,
  `Papers.arxiv_2607_02247.isBoundedLipStrongConvexLoss_sqLoss`,
  `Papers.arxiv_2607_02247.not_isBoundedLipStrongConvexLoss_fst`.
- `Papers.arxiv_2607_02247.expectedRisk`, `Papers.arxiv_2607_02247.expectedRisk_def`,
  `Papers.arxiv_2607_02247.expectedRisk_apply`, `Papers.arxiv_2607_02247.expectedRisk_nonneg`,
  `Papers.arxiv_2607_02247.expectedRisk_dirac`,
  `Papers.arxiv_2607_02247.expectedRisk_dirac_of_measurable`,
  `Papers.arxiv_2607_02247.integrable_loss_of_mem`.
- `Papers.arxiv_2607_02247.sampleLaw`, `Papers.arxiv_2607_02247.sampleLaw_def`,
  `Papers.arxiv_2607_02247.sampleLaw_eq_pi`,
  `Papers.arxiv_2607_02247.instIsProbabilityMeasureSampleLaw`,
  `Papers.arxiv_2607_02247.sampleLaw_dirac`.
- `Papers.arxiv_2607_02247.empiricalRisk`, `Papers.arxiv_2607_02247.empiricalRisk_def`,
  `Papers.arxiv_2607_02247.empiricalRisk_apply`, `Papers.arxiv_2607_02247.empiricalRisk_nonneg`,
  `Papers.arxiv_2607_02247.mul_empiricalRisk_eq_sum`,
  `Papers.arxiv_2607_02247.empiricalRisk_eq_const_of_forall`,
  `Papers.arxiv_2607_02247.measurable_empiricalRisk`.
- `Papers.arxiv_2607_02247.aewWeight`, `Papers.arxiv_2607_02247.aewWeight_def`,
  `Papers.arxiv_2607_02247.aewWeight_apply`, `Papers.arxiv_2607_02247.aewWeight_eq_softmax`,
  `Papers.arxiv_2607_02247.aewWeight_eq_exp_neg_sum_div`,
  `Papers.arxiv_2607_02247.aewWeight_nonneg`, `Papers.arxiv_2607_02247.aewWeight_pos`,
  `Papers.arxiv_2607_02247.aewWeight_le_one`, `Papers.arxiv_2607_02247.sum_aewWeight`,
  `Papers.arxiv_2607_02247.isSimplexWeightOn_aewWeight`,
  `Papers.arxiv_2607_02247.measurable_aewWeight`.
- `Papers.arxiv_2607_02247.aewEstimator`, `Papers.arxiv_2607_02247.aewEstimator_def`,
  `Papers.arxiv_2607_02247.aewEstimator_apply`, `Papers.arxiv_2607_02247.aewEstimator_mem`,
  `Papers.arxiv_2607_02247.measurable_aewEstimator_right`,
  `Papers.arxiv_2607_02247.measurable_aewEstimator_uncurry`,
  `Papers.arxiv_2607_02247.integrable_expectedRisk_aewEstimator`.
- `Papers.arxiv_2607_02247.tiltedWeight`, `Papers.arxiv_2607_02247.tiltedWeight_def`,
  `Papers.arxiv_2607_02247.tiltedWeight_apply`, `Papers.arxiv_2607_02247.sum_mul_exp_pos`,
  `Papers.arxiv_2607_02247.one_le_sum_mul_exp`, `Papers.arxiv_2607_02247.tiltedWeight_nonneg`,
  `Papers.arxiv_2607_02247.sum_tiltedWeight`,
  `Papers.arxiv_2607_02247.isSimplexWeightOn_tiltedWeight`,
  `Papers.arxiv_2607_02247.sum_tiltedWeight_mul_mem`,
  `Papers.arxiv_2607_02247.aewWeight_removeNth_eq_tiltedWeight`,
  `Papers.arxiv_2607_02247.aewEstimator_removeNth_eq_sum_tiltedWeight`.
- `Papers.arxiv_2607_02247.sum_softmax_neg_div_mul_le_inf'_add`,
  `Papers.arxiv_2607_02247.sum_exp_neg_div_mul_le_inf'_add`,
  `Papers.arxiv_2607_02247.sum_aewWeight_mul_sum_loss_le`.

## Source correspondence

- Section 1 (`EW_main.tex`, lines 33–60):
  - Population risk $\mathcal{R}_P(f) = \mathbb{E}_{(X,Y) \sim P}[\ell(f(X), Y)]$ and i.i.d. sample
    law $P^n$ (lines 33–37): `Papers.arxiv_2607_02247.expectedRisk`,
    `Papers.arxiv_2607_02247.sampleLaw`.
  - Loss regularity assumption (`\label{asm:loss}`, lines 39–47) and squared-loss specialization on
    $[0, b]$ with $(B, L, \mu) = (b^2, 2b, 2)$ (line 48):
    `Papers.arxiv_2607_02247.IsBoundedLipStrongConvexLoss`, `Papers.arxiv_2607_02247.sqLoss`,
    `Papers.arxiv_2607_02247.isBoundedLipStrongConvexLoss_sqLoss`.
  - Empirical risk $\widehat{\mathcal{R}}_{\mathbf{S}}(f)$ and aggregation with exponential weights
    estimator $\widehat{f}_T = \sum_{k=1}^M \widehat{\theta}_k f_k$ (`\label{eqn:EW-definition}`,
    lines 56–60): `Papers.arxiv_2607_02247.empiricalRisk`, `Papers.arxiv_2607_02247.aewWeight`,
    `Papers.arxiv_2607_02247.aewEstimator`.
- Section 2 (`EW_main.tex`, lines 143–146, 181–184, 207–210):
  - Exponentially tilted distribution $q_j = p_j \exp(\ell(\widehat{y}_j, y)/T) / Z$ and
    leave-one-out weight identity
    $p_j^{(-i)} = p_j \exp(\ell_{ij}/T) / \sum_k p_k \exp(\ell_{ik}/T)$:
    `Papers.arxiv_2607_02247.tiltedWeight`,
    `Papers.arxiv_2607_02247.aewWeight_removeNth_eq_tiltedWeight`,
    `Papers.arxiv_2607_02247.aewEstimator_removeNth_eq_sum_tiltedWeight`.
- Section 2.1 & Section 2.4 (`EW_main.tex`, `\label{lem:variational-exponential}`, lines 221–227,
  347–364):
  - Elementary variational inequality
    $\sum_{j=1}^M p_j S_j \le \min_{1 \le j \le M} S_j + T \log M$:
    `Papers.arxiv_2607_02247.sum_softmax_neg_div_mul_le_inf'_add`,
    `Papers.arxiv_2607_02247.sum_exp_neg_div_mul_le_inf'_add`,
    `Papers.arxiv_2607_02247.sum_aewWeight_mul_sum_loss_le`.
-/

@[expose] public section

namespace Papers.arxiv_2607_02247

open MeasureTheory

/-! ### 1. Squared loss -/

/-- The squared loss $(\widehat{y} - y)^2$ of predicting `yhat` when the true label is `y`. -/
def sqLoss (yhat y : ℝ) : ℝ :=
  (yhat - y) ^ 2

/-- Function-level definitional expansion of `Papers.arxiv_2607_02247.sqLoss`. -/
lemma sqLoss_def : sqLoss = fun yhat y ↦ (yhat - y) ^ 2 :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2607_02247.sqLoss`. -/
@[simp, grind =]
lemma sqLoss_apply (yhat y : ℝ) : sqLoss yhat y = (yhat - y) ^ 2 :=
  rfl

/-- Squared loss is nonnegative for all real predictions and labels. -/
theorem sqLoss_nonneg (yhat y : ℝ) : 0 ≤ sqLoss yhat y :=
  sq_nonneg (yhat - y)

/-- Squared loss vanishes when prediction and label coincide. -/
theorem sqLoss_self (y : ℝ) : sqLoss y y = 0 := by
  simp

/-- Squared loss is symmetric in its two arguments. -/
theorem sqLoss_comm (yhat y : ℝ) : sqLoss yhat y = sqLoss y yhat :=
  sub_sq_comm yhat y

/-- The uncurried squared loss `Function.uncurry sqLoss : ℝ × ℝ → ℝ` is Borel-measurable. -/
theorem measurable_sqLoss : Measurable (Function.uncurry sqLoss) := by
  change Measurable (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2)
  fun_prop

/-- On any subset `Y : Set ℝ`, the restriction `fun p : ↥Y × ↥Y ↦ sqLoss p.1 p.2` is measurable. -/
theorem measurable_sqLoss_subtype {Y : Set ℝ} :
    Measurable (fun p : ↥Y × ↥Y ↦ sqLoss p.1 p.2) := by
  simp only [sqLoss_apply]
  fun_prop

/-! ### 2. Bounded, Lipschitz, strongly convex losses -/

/-- `IsBoundedLipStrongConvexLoss Y B L μ ℓ` states that `Y ⊆ ℝ` is convex, `B, L, μ > 0`, and on
`Y × Y` the loss `ℓ : ℝ → ℝ → ℝ` takes values in `[0, B]`, is `L`-Lipschitz in its first argument,
and is `μ`-strongly convex in its first argument in the sense that
`yhat ↦ ℓ yhat y - μ / 2 * yhat ^ 2` is convex on `Y` for every `y ∈ Y`. -/
structure IsBoundedLipStrongConvexLoss (Y : Set ℝ) (B L μ : ℝ) (ℓ : ℝ → ℝ → ℝ) : Prop where
  /-- Convexity of the prediction and label space `Y`. -/
  convex_domain : Convex ℝ Y
  /-- Strict positivity of the uniform loss upper bound `B`. -/
  bound_pos : 0 < B
  /-- Strict positivity of the Lipschitz constant `L`. -/
  lip_pos : 0 < L
  /-- Strict positivity of the strong convexity modulus `μ`. -/
  mod_pos : 0 < μ
  /-- Nonnegativity of `ℓ yhat y` on `Y × Y`. -/
  loss_nonneg : ∀ ⦃yhat y : ℝ⦄, yhat ∈ Y → y ∈ Y → 0 ≤ ℓ yhat y
  /-- Uniform upper bound `ℓ yhat y ≤ B` on `Y × Y`. -/
  loss_le : ∀ ⦃yhat y : ℝ⦄, yhat ∈ Y → y ∈ Y → ℓ yhat y ≤ B
  /-- `L`-Lipschitz continuity of `yhat ↦ ℓ yhat y` on `Y` for each `y ∈ Y`. -/
  abs_loss_sub_le :
    ∀ ⦃y yhat yhat' : ℝ⦄, y ∈ Y → yhat ∈ Y → yhat' ∈ Y →
      |ℓ yhat y - ℓ yhat' y| ≤ L * |yhat - yhat'|
  /-- `μ`-strong convexity of `yhat ↦ ℓ yhat y` on `Y`, expressed via convexity of subtracting
  `μ / 2 * yhat ^ 2`. -/
  convexOn_sub_sq :
    ∀ ⦃y : ℝ⦄, y ∈ Y → ConvexOn ℝ Y (fun yhat ↦ ℓ yhat y - μ / 2 * yhat ^ 2)

/-- Unfolding characterization of `Papers.arxiv_2607_02247.IsBoundedLipStrongConvexLoss`. -/
@[simp, grind =]
lemma isBoundedLipStrongConvexLoss_iff {Y : Set ℝ} {B L μ : ℝ} {ℓ : ℝ → ℝ → ℝ} :
    IsBoundedLipStrongConvexLoss Y B L μ ℓ ↔
      Convex ℝ Y ∧ 0 < B ∧ 0 < L ∧ 0 < μ ∧
        (∀ ⦃yhat y : ℝ⦄, yhat ∈ Y → y ∈ Y → 0 ≤ ℓ yhat y) ∧
        (∀ ⦃yhat y : ℝ⦄, yhat ∈ Y → y ∈ Y → ℓ yhat y ≤ B) ∧
        (∀ ⦃y yhat yhat' : ℝ⦄, y ∈ Y → yhat ∈ Y → yhat' ∈ Y →
          |ℓ yhat y - ℓ yhat' y| ≤ L * |yhat - yhat'|) ∧
        (∀ ⦃y : ℝ⦄, y ∈ Y → ConvexOn ℝ Y (fun yhat ↦ ℓ yhat y - μ / 2 * yhat ^ 2)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

/-- Every loss satisfying `IsBoundedLipStrongConvexLoss Y B L μ ℓ` is `StrongConvexOn Y μ` in its
first argument for every `y ∈ Y`. -/
theorem IsBoundedLipStrongConvexLoss.strongConvexOn {Y : Set ℝ} {B L μ : ℝ} {ℓ : ℝ → ℝ → ℝ}
    (hℓ : IsBoundedLipStrongConvexLoss Y B L μ ℓ) ⦃y : ℝ⦄ (hy : y ∈ Y) :
    StrongConvexOn Y μ (fun yhat ↦ ℓ yhat y) := by
  rw [strongConvexOn_iff_convex]
  simpa only [Real.norm_eq_abs, sq_abs] using hℓ.convexOn_sub_sq hy

/-- Every loss satisfying `IsBoundedLipStrongConvexLoss Y B L μ ℓ` is convex on `Y` in its first
argument for every `y ∈ Y`. -/
theorem IsBoundedLipStrongConvexLoss.convexOn {Y : Set ℝ} {B L μ : ℝ} {ℓ : ℝ → ℝ → ℝ}
    (hℓ : IsBoundedLipStrongConvexLoss Y B L μ ℓ) ⦃y : ℝ⦄ (hy : y ∈ Y) :
    ConvexOn ℝ Y (fun yhat ↦ ℓ yhat y) :=
  strongConvexOn_zero.mp ((hℓ.strongConvexOn hy).mono hℓ.mod_pos.le)

/-- For every `b > 0`, the squared loss `sqLoss` on `Set.Icc 0 b` satisfies
`IsBoundedLipStrongConvexLoss` with bound `B = b ^ 2`, Lipschitz constant `L = 2 * b`, and strong
convexity parameter `μ = 2`. -/
theorem isBoundedLipStrongConvexLoss_sqLoss {b : ℝ} (hb : 0 < b) :
    IsBoundedLipStrongConvexLoss (Set.Icc 0 b) (b ^ 2) (2 * b) 2 sqLoss where
  convex_domain := convex_Icc 0 b
  bound_pos := pow_pos hb 2
  lip_pos := by positivity
  mod_pos := by norm_num
  loss_nonneg yhat y _ _ := sqLoss_nonneg yhat y
  loss_le yhat y hyhat hy := by
    rw [sqLoss_apply]
    nlinarith [hyhat.1, hyhat.2, hy.1, hy.2]
  abs_loss_sub_le y yhat yhat' hy hyhat hyhat' := by
    rw [sqLoss_apply, sqLoss_apply]
    have hfac : (yhat - y) ^ 2 - (yhat' - y) ^ 2 = (yhat + yhat' - 2 * y) * (yhat - yhat') := by
      ring
    have habs_sum : |yhat + yhat' - 2 * y| ≤ 2 * b :=
      abs_le.mpr ⟨by linarith [hyhat.1, hyhat'.1, hy.2], by linarith [hyhat.2, hyhat'.2, hy.1]⟩
    rw [hfac, abs_mul]
    exact mul_le_mul_of_nonneg_right habs_sum (abs_nonneg (yhat - yhat'))
  convexOn_sub_sq y _ := by
    refine ⟨convex_Icc 0 b, fun u _ v _ p q _ _ hpq ↦ ?_⟩
    simp only [sqLoss_apply, smul_eq_mul]
    have hq : q = 1 - p := eq_sub_of_add_eq' hpq
    subst hq
    linarith [sq_nonneg u, sq_nonneg v]

/-- Linear first-coordinate loss `fun yhat _ ↦ yhat` on `Set.Icc 0 1` fails
`IsBoundedLipStrongConvexLoss` for every choice of parameters `B, L, μ`, since strict positivity
`0 < μ` forces strict concavity of `yhat ↦ yhat - μ / 2 * yhat ^ 2` on `[0, 1]`. -/
theorem not_isBoundedLipStrongConvexLoss_fst {B L μ : ℝ} :
    ¬ IsBoundedLipStrongConvexLoss (Set.Icc 0 1) B L μ (fun yhat _ ↦ yhat) := by
  intro h
  have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hconv := @(h.convexOn_sub_sq h0).2 0 h0 1 h1 (1 / 2) (1 / 2) (by norm_num)
    (by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hconv
  linarith [h.mod_pos]

/-! ### 3. Population risk, sample law, empirical risk, AEW weights, and AEW estimator -/

section RiskAndAEW

variable {X : Type*} [MeasurableSpace X] {Y : Set ℝ}

/-- The population risk $\mathcal{R}_P(g) = \int \ell(g(x), y)\,dP(x, y)$ of a predictor
`g : X → ℝ` under a distribution `P` on `X × ↥Y` and loss function `ℓ : ℝ → ℝ → ℝ`. -/
noncomputable def expectedRisk (P : Measure (X × ↥Y)) (ℓ : ℝ → ℝ → ℝ) (g : X → ℝ) : ℝ :=
  ∫ z, ℓ (g z.1) (z.2 : ℝ) ∂P

/-- Function-level definitional expansion of `Papers.arxiv_2607_02247.expectedRisk`. -/
lemma expectedRisk_def (P : Measure (X × ↥Y)) (ℓ : ℝ → ℝ → ℝ) :
    expectedRisk P ℓ = fun g ↦ ∫ z, ℓ (g z.1) (z.2 : ℝ) ∂P :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2607_02247.expectedRisk`. -/
@[simp, grind =]
lemma expectedRisk_apply (P : Measure (X × ↥Y)) (ℓ : ℝ → ℝ → ℝ) (g : X → ℝ) :
    expectedRisk P ℓ g = ∫ z, ℓ (g z.1) (z.2 : ℝ) ∂P :=
  rfl

/-- If `0 ≤ ℓ (g x) y` for all `x : X` and `y ∈ Y`, then `0 ≤ expectedRisk P ℓ g`. -/
theorem expectedRisk_nonneg (P : Measure (X × ↥Y)) {ℓ : ℝ → ℝ → ℝ} {g : X → ℝ}
    (hnonneg : ∀ x, ∀ y ∈ Y, 0 ≤ ℓ (g x) y) :
    0 ≤ expectedRisk P ℓ g :=
  integral_nonneg fun z ↦ hnonneg z.1 z.2 z.2.2

/-- Under a Dirac point mass `Measure.dirac (x₀, y₀)` on a space `X` with measurable singletons,
the population risk evaluates to `ℓ (g x₀) y₀`. -/
theorem expectedRisk_dirac [MeasurableSingletonClass X] (x₀ : X) (y₀ : ↥Y)
    (ℓ : ℝ → ℝ → ℝ) (g : X → ℝ) :
    expectedRisk (Measure.dirac (x₀, y₀)) ℓ g = ℓ (g x₀) y₀ :=
  integral_dirac (fun z : X × ↥Y ↦ ℓ (g z.1) (z.2 : ℝ)) (x₀, y₀)

/-- Under a Dirac point mass `Measure.dirac (x₀, y₀)` on an arbitrary measurable space `X`, if
`z ↦ ℓ (g z.1) z.2` is measurable, then
`expectedRisk (Measure.dirac (x₀, y₀)) ℓ g = ℓ (g x₀) y₀`. -/
theorem expectedRisk_dirac_of_measurable (x₀ : X) (y₀ : ↥Y) {ℓ : ℝ → ℝ → ℝ} {g : X → ℝ}
    (hm : Measurable fun z : X × ↥Y ↦ ℓ (g z.1) (z.2 : ℝ)) :
    expectedRisk (Measure.dirac (x₀, y₀)) ℓ g = ℓ (g x₀) y₀ :=
  integral_dirac' (fun z : X × ↥Y ↦ ℓ (g z.1) (z.2 : ℝ)) (x₀, y₀) hm.stronglyMeasurable

/-- On a finite measure space `P` over `X × ↥Y`, if `ℓ` is measurable on `↥Y × ↥Y` and takes values
in `[0, B]` on `Y × Y`, then `z ↦ ℓ (g z.1) z.2` is `P`-integrable for every measurable predictor
`g : X → ℝ` taking values in `Y`. -/
theorem integrable_loss_of_mem (P : Measure (X × ↥Y)) [IsFiniteMeasure P] {B : ℝ}
    {ℓ : ℝ → ℝ → ℝ} (hℓ : Measurable fun p : ↥Y × ↥Y ↦ ℓ p.1 p.2)
    (hnonneg : ∀ ⦃yhat y : ℝ⦄, yhat ∈ Y → y ∈ Y → 0 ≤ ℓ yhat y)
    (hle : ∀ ⦃yhat y : ℝ⦄, yhat ∈ Y → y ∈ Y → ℓ yhat y ≤ B)
    {g : X → ℝ} (hg : Measurable g) (hgY : ∀ x, g x ∈ Y) :
    Integrable (fun z : X × ↥Y ↦ ℓ (g z.1) (z.2 : ℝ)) P := by
  have hg1 : Measurable (fun z : X × ↥Y ↦ (⟨g z.1, hgY z.1⟩ : ↥Y)) :=
    (hg.comp measurable_fst).subtype_mk
  have hm : Measurable (fun z : X × ↥Y ↦ ℓ (g z.1) (z.2 : ℝ)) :=
    hℓ.comp (hg1.prodMk measurable_snd)
  refine Integrable.of_bound hm.aestronglyMeasurable B (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (hnonneg (hgY z.1) z.2.2)]
  exact hle (hgY z.1) z.2.2

end RiskAndAEW

section SampleLaw

/-- The $n$-fold i.i.d. product law $P^n$ on `Fin n → Z` associated with a measure `P` on `Z`. -/
noncomputable def sampleLaw {Z : Type*} [MeasurableSpace Z] (P : Measure Z) (n : ℕ) :
    Measure (Fin n → Z) :=
  Measure.pi (fun _ : Fin n ↦ P)

/-- Definitional expansion of `Papers.arxiv_2607_02247.sampleLaw`. -/
lemma sampleLaw_def {Z : Type*} [MeasurableSpace Z] (P : Measure Z) (n : ℕ) :
    sampleLaw P n = Measure.pi (fun _ : Fin n ↦ P) :=
  rfl

/-- `sampleLaw P n` coincides with `Measure.pi (fun _ : Fin n ↦ P)`. -/
@[simp, grind =]
lemma sampleLaw_eq_pi {Z : Type*} [MeasurableSpace Z] (P : Measure Z) (n : ℕ) :
    sampleLaw P n = Measure.pi (fun _ : Fin n ↦ P) :=
  rfl

/-- If `P` is a probability measure on `Z`, then `sampleLaw P n` is a probability measure on
`Fin n → Z`. -/
instance instIsProbabilityMeasureSampleLaw {Z : Type*} [MeasurableSpace Z] (P : Measure Z) (n : ℕ)
    [IsProbabilityMeasure P] : IsProbabilityMeasure (sampleLaw P n) := by
  rw [sampleLaw_eq_pi]
  infer_instance

/-- The $n$-fold sample law of a Dirac mass `Measure.dirac z₀` is the Dirac mass at the constant
sample `fun _ : Fin n ↦ z₀`, without requiring measurable singletons on `Z`. -/
theorem sampleLaw_dirac {Z : Type*} [MeasurableSpace Z] (z₀ : Z) (n : ℕ) :
    sampleLaw (Measure.dirac z₀) n = Measure.dirac (fun _ : Fin n ↦ z₀) := by
  rw [sampleLaw_eq_pi]
  refine Measure.pi_eq (μ := fun _ : Fin n ↦ Measure.dirac z₀) fun s hs ↦ ?_
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  classical
  by_cases hmem : ∀ i : Fin n, z₀ ∈ s i
  · have hpi : (fun _ : Fin n ↦ z₀) ∈ Set.univ.pi s := fun i _ ↦ hmem i
    rw [Set.indicator_of_mem hpi, Pi.one_apply]
    symm
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [Measure.dirac_apply' z₀ (hs i), Set.indicator_of_mem (hmem i), Pi.one_apply]
  · push Not at hmem
    obtain ⟨i₀, hi₀⟩ := hmem
    have hpi : (fun _ : Fin n ↦ z₀) ∉ Set.univ.pi s := fun h ↦ hi₀ (h i₀ (Set.mem_univ i₀))
    rw [Set.indicator_of_notMem hpi]
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rw [Measure.dirac_apply' z₀ (hs i₀), Set.indicator_of_notMem hi₀]

end SampleLaw

section EmpiricalAndEstimator

/-- The empirical risk $\widehat{\mathcal{R}}_S(g) = \frac{1}{n} \sum_{i=1}^n \ell(g(X_i), Y_i)$ of
a predictor `g : X → ℝ` on a sample `S : Fin n → X × ↥Y`. For `n = 0` this evaluates to `0`. -/
noncomputable def empiricalRisk {X : Type*} {Y : Set ℝ} {n : ℕ} (ℓ : ℝ → ℝ → ℝ) (g : X → ℝ)
    (S : Fin n → X × ↥Y) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (g (S i).1) (S i).2

/-- Function-level definitional expansion of `Papers.arxiv_2607_02247.empiricalRisk`. -/
lemma empiricalRisk_def {X : Type*} {Y : Set ℝ} {n : ℕ} (ℓ : ℝ → ℝ → ℝ) (g : X → ℝ) :
    empiricalRisk (Y := Y) (n := n) ℓ g =
      fun S ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (g (S i).1) (S i).2 :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2607_02247.empiricalRisk`. -/
@[simp, grind =]
lemma empiricalRisk_apply {X : Type*} {Y : Set ℝ} {n : ℕ} (ℓ : ℝ → ℝ → ℝ) (g : X → ℝ)
    (S : Fin n → X × ↥Y) :
    empiricalRisk ℓ g S = (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (g (S i).1) (S i).2 :=
  rfl

/-- If `0 ≤ ℓ (g x) y` for all `x : X` and `y ∈ Y`, then `0 ≤ empiricalRisk ℓ g S`. -/
theorem empiricalRisk_nonneg {X : Type*} {Y : Set ℝ} {n : ℕ} {ℓ : ℝ → ℝ → ℝ} {g : X → ℝ}
    (hnonneg : ∀ x, ∀ y ∈ Y, 0 ≤ ℓ (g x) y) (S : Fin n → X × ↥Y) :
    0 ≤ empiricalRisk ℓ g S :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun i _ ↦ hnonneg (S i).1 (S i).2 (S i).2.2)

/-- Multiplying `empiricalRisk ℓ g S` by `(n : ℝ)` recovers the cumulative sample loss
`∑ i : Fin n, ℓ (g (S i).1) (S i).2` for every `n : ℕ` (including `n = 0`). -/
theorem mul_empiricalRisk_eq_sum {X : Type*} {Y : Set ℝ} {n : ℕ} (ℓ : ℝ → ℝ → ℝ) (g : X → ℝ)
    (S : Fin n → X × ↥Y) :
    (n : ℝ) * empiricalRisk ℓ g S = ∑ i : Fin n, ℓ (g (S i).1) (S i).2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [empiricalRisk_apply]
  · rw [empiricalRisk_apply, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne')]

/-- On a nonempty sample (`1 ≤ n`), if every sample loss `ℓ (g (S i).1) (S i).2` equals `c`, then
`empiricalRisk ℓ g S = c`. -/
theorem empiricalRisk_eq_const_of_forall {X : Type*} {Y : Set ℝ} {n : ℕ} (hn : 1 ≤ n)
    {ℓ : ℝ → ℝ → ℝ} {g : X → ℝ} {S : Fin n → X × ↥Y} {c : ℝ}
    (hc : ∀ i : Fin n, ℓ (g (S i).1) (S i).2 = c) :
    empiricalRisk ℓ g S = c := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [empiricalRisk_apply, Finset.sum_congr rfl fun i _ ↦ hc i, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hn0]

/-- If `ℓ` is measurable on `↥Y × ↥Y` and `g : X → ℝ` is measurable with values in `Y`, then
`empiricalRisk ℓ g` is measurable on the sample space `Fin n → X × ↥Y`. -/
theorem measurable_empiricalRisk {X : Type*} [MeasurableSpace X] {Y : Set ℝ} {n : ℕ}
    {ℓ : ℝ → ℝ → ℝ} (hℓ : Measurable fun p : ↥Y × ↥Y ↦ ℓ p.1 p.2)
    {g : X → ℝ} (hg : Measurable g) (hgY : ∀ x, g x ∈ Y) :
    Measurable (empiricalRisk ℓ g : (Fin n → X × ↥Y) → ℝ) := by
  rw [empiricalRisk_def]
  refine Measurable.const_mul ?_ _
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  have hproj : Measurable (fun S : Fin n → X × ↥Y ↦ S i) := measurable_pi_apply i
  have hg1 : Measurable (fun S : Fin n → X × ↥Y ↦ (⟨g (S i).1, hgY (S i).1⟩ : ↥Y)) :=
    (hg.comp hproj.fst).subtype_mk
  exact hℓ.comp (hg1.prodMk hproj.snd)

/-- The aggregation with exponential weights (AEW) weight
$\widehat{\theta}_k = \exp(-\frac{n}{T}\widehat{\mathcal{R}}_S(f_k)) /
\sum_{j=1}^M \exp(-\frac{n}{T}\widehat{\mathcal{R}}_S(f_j))$ assigned to dictionary element `k`
at temperature `T` on sample `S`. -/
noncomputable def aewWeight {X : Type*} {Y : Set ℝ} {M n : ℕ} (ℓ : ℝ → ℝ → ℝ) (T : ℝ)
    (f : Fin M → X → ℝ) (S : Fin n → X × ↥Y) (k : Fin M) : ℝ :=
  Real.exp (-(n : ℝ) / T * empiricalRisk ℓ (f k) S) /
    ∑ j : Fin M, Real.exp (-(n : ℝ) / T * empiricalRisk ℓ (f j) S)

/-- Function-level definitional expansion of `Papers.arxiv_2607_02247.aewWeight`. -/
lemma aewWeight_def {X : Type*} {Y : Set ℝ} {M n : ℕ} (ℓ : ℝ → ℝ → ℝ) (T : ℝ)
    (f : Fin M → X → ℝ) (S : Fin n → X × ↥Y) :
    aewWeight ℓ T f S = fun k ↦
      Real.exp (-(n : ℝ) / T * empiricalRisk ℓ (f k) S) /
        ∑ j : Fin M, Real.exp (-(n : ℝ) / T * empiricalRisk ℓ (f j) S) :=
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2607_02247.aewWeight`. -/
lemma aewWeight_apply {X : Type*} {Y : Set ℝ} {M n : ℕ} (ℓ : ℝ → ℝ → ℝ) (T : ℝ)
    (f : Fin M → X → ℝ) (S : Fin n → X × ↥Y) (k : Fin M) :
    aewWeight ℓ T f S k =
      Real.exp (-(n : ℝ) / T * empiricalRisk ℓ (f k) S) /
        ∑ j : Fin M, Real.exp (-(n : ℝ) / T * empiricalRisk ℓ (f j) S) :=
  rfl

/-- For every `n : ℕ` (including `n = 0`), `aewWeight ℓ T f S k` equals `Finset.univ.softmax` of
the negative scaled cumulative losses `j ↦ -(∑ i, ℓ (f j (S i).1) (S i).2) / T`. -/
theorem aewWeight_eq_softmax {X : Type*} {Y : Set ℝ} {M n : ℕ} (ℓ : ℝ → ℝ → ℝ) (T : ℝ)
    (f : Fin M → X → ℝ) (S : Fin n → X × ↥Y) (k : Fin M) :
    aewWeight ℓ T f S k =
      (Finset.univ : Finset (Fin M)).softmax
        (fun j ↦ -(∑ i : Fin n, ℓ (f j (S i).1) (S i).2) / T) k := by
  have hexp (j : Fin M) :
      -(n : ℝ) / T * empiricalRisk ℓ (f j) S =
        -(∑ i : Fin n, ℓ (f j (S i).1) (S i).2) / T := by
    calc
      -(n : ℝ) / T * empiricalRisk ℓ (f j) S
        = -((n : ℝ) * empiricalRisk ℓ (f j) S) / T := by ring
      _ = -(∑ i : Fin n, ℓ (f j (S i).1) (S i).2) / T := by rw [mul_empiricalRisk_eq_sum]
  rw [aewWeight_apply, Finset.softmax_apply]
  simp_rw [hexp]

/-- Cumulative-loss quotient formula for `aewWeight`, valid for every `n : ℕ`. -/
theorem aewWeight_eq_exp_neg_sum_div {X : Type*} {Y : Set ℝ} {M n : ℕ} (ℓ : ℝ → ℝ → ℝ) (T : ℝ)
    (f : Fin M → X → ℝ) (S : Fin n → X × ↥Y) (k : Fin M) :
    aewWeight ℓ T f S k =
      Real.exp (-(∑ i : Fin n, ℓ (f k (S i).1) (S i).2) / T) /
        ∑ j : Fin M, Real.exp (-(∑ i : Fin n, ℓ (f j (S i).1) (S i).2) / T) := by
  rw [aewWeight_eq_softmax, Finset.softmax_apply]

/-- Every AEW weight `aewWeight ℓ T f S k` is nonnegative. -/
theorem aewWeight_nonneg {X : Type*} {Y : Set ℝ} {M n : ℕ} (ℓ : ℝ → ℝ → ℝ) (T : ℝ)
    (f : Fin M → X → ℝ) (S : Fin n → X × ↥Y) (k : Fin M) :
    0 ≤ aewWeight ℓ T f S k := by
  rw [aewWeight_eq_softmax]
  exact Finset.softmax_nonneg _ _ k

/-- Every AEW weight `aewWeight ℓ T f S k` at an index `k : Fin M` is strictly positive. -/
theorem aewWeight_pos {X : Type*} {Y : Set ℝ} {M n : ℕ} (ℓ : ℝ → ℝ → ℝ) (T : ℝ)
    (f : Fin M → X → ℝ) (S : Fin n → X × ↥Y) (k : Fin M) :
    0 < aewWeight ℓ T f S k := by
  rw [aewWeight_eq_softmax]
  exact Finset.softmax_pos ⟨k, Finset.mem_univ k⟩ _ k

/-- Every AEW weight `aewWeight ℓ T f S k` is bounded above by `1`. -/
theorem aewWeight_le_one {X : Type*} {Y : Set ℝ} {M n : ℕ} (ℓ : ℝ → ℝ → ℝ) (T : ℝ)
    (f : Fin M → X → ℝ) (S : Fin n → X × ↥Y) (k : Fin M) :
    aewWeight ℓ T f S k ≤ 1 := by
  rw [aewWeight_eq_softmax]
  exact Finset.softmax_le_one _ (Finset.mem_univ k)

/-- On a nonempty dictionary (`1 ≤ M`), the AEW weights sum to `1`. -/
@[simp, grind =]
theorem sum_aewWeight {X : Type*} {Y : Set ℝ} {M n : ℕ} (hM : 1 ≤ M) (ℓ : ℝ → ℝ → ℝ) (T : ℝ)
    (f : Fin M → X → ℝ) (S : Fin n → X × ↥Y) :
    ∑ k : Fin M, aewWeight ℓ T f S k = 1 := by
  simp_rw [aewWeight_eq_softmax]
  exact Finset.sum_softmax ⟨⟨0, hM⟩, Finset.mem_univ _⟩ _

/-- On a nonempty dictionary (`1 ≤ M`), `aewWeight ℓ T f S` forms a probability simplex weight on
`Finset.univ`. -/
theorem isSimplexWeightOn_aewWeight {X : Type*} {Y : Set ℝ} {M n : ℕ} (hM : 1 ≤ M)
    (ℓ : ℝ → ℝ → ℝ) (T : ℝ) (f : Fin M → X → ℝ) (S : Fin n → X × ↥Y) :
    (Finset.univ : Finset (Fin M)).IsSimplexWeightOn (aewWeight ℓ T f S) := by
  rw [Finset.isSimplexWeightOn_iff]
  exact ⟨fun k _ ↦ aewWeight_nonneg ℓ T f S k, sum_aewWeight hM ℓ T f S⟩

/-- If `ℓ` is measurable on `↥Y × ↥Y` and every dictionary function `f k : X → ℝ` is measurable
with values in `Y`, then each weight `S ↦ aewWeight ℓ T f S k` is measurable. -/
theorem measurable_aewWeight {X : Type*} [MeasurableSpace X] {Y : Set ℝ} {M n : ℕ}
    {ℓ : ℝ → ℝ → ℝ} (hℓ : Measurable fun p : ↥Y × ↥Y ↦ ℓ p.1 p.2) (T : ℝ)
    {f : Fin M → X → ℝ} (hf : ∀ k, Measurable (f k)) (hfY : ∀ k x, f k x ∈ Y) (k : Fin M) :
    Measurable (fun S : Fin n → X × ↥Y ↦ aewWeight ℓ T f S k) := by
  simp_rw [aewWeight_apply]
  have hexp (j : Fin M) :
      Measurable (fun S : Fin n → X × ↥Y ↦ Real.exp (-(n : ℝ) / T * empiricalRisk ℓ (f j) S)) :=
    Real.measurable_exp.comp
      ((measurable_empiricalRisk hℓ (hf j) (hfY j)).const_mul (-(n : ℝ) / T))
  exact (hexp k).div (Finset.measurable_sum Finset.univ fun j _ ↦ hexp j)

/-- The aggregation with exponential weights (AEW) estimator
$\widehat{f}_T(x) = \sum_{k=1}^M \widehat{\theta}_k f_k(x)$ at temperature `T` on sample `S`. -/
noncomputable def aewEstimator {X : Type*} {Y : Set ℝ} {M n : ℕ} (ℓ : ℝ → ℝ → ℝ) (T : ℝ)
    (f : Fin M → X → ℝ) (S : Fin n → X × ↥Y) (x : X) : ℝ :=
  ∑ k : Fin M, aewWeight ℓ T f S k * f k x

/-- Function-level definitional expansion of `Papers.arxiv_2607_02247.aewEstimator`. -/
lemma aewEstimator_def {X : Type*} {Y : Set ℝ} {M n : ℕ} (ℓ : ℝ → ℝ → ℝ) (T : ℝ)
    (f : Fin M → X → ℝ) (S : Fin n → X × ↥Y) :
    aewEstimator ℓ T f S = fun x ↦ ∑ k : Fin M, aewWeight ℓ T f S k * f k x :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2607_02247.aewEstimator`. -/
@[simp, grind =]
lemma aewEstimator_apply {X : Type*} {Y : Set ℝ} {M n : ℕ} (ℓ : ℝ → ℝ → ℝ) (T : ℝ)
    (f : Fin M → X → ℝ) (S : Fin n → X × ↥Y) (x : X) :
    aewEstimator ℓ T f S x = ∑ k : Fin M, aewWeight ℓ T f S k * f k x :=
  rfl

/-- When `Y` is convex, `1 ≤ M`, and every dictionary element `f k` maps `X` into `Y`, the AEW
estimator `aewEstimator ℓ T f S` also maps `X` into `Y`. -/
theorem aewEstimator_mem {X : Type*} {Y : Set ℝ} {M n : ℕ} (hY : Convex ℝ Y) (hM : 1 ≤ M)
    (ℓ : ℝ → ℝ → ℝ) (T : ℝ) {f : Fin M → X → ℝ} (hfY : ∀ k x, f k x ∈ Y)
    (S : Fin n → X × ↥Y) (x : X) :
    aewEstimator ℓ T f S x ∈ Y := by
  rw [aewEstimator_apply]
  simpa only [smul_eq_mul] using
    hY.sum_mem (fun k _ ↦ aewWeight_nonneg ℓ T f S k) (sum_aewWeight hM ℓ T f S)
      (fun k _ ↦ hfY k x)

/-- For any fixed sample `S`, if every dictionary function `f k` is measurable on `X`, then
`aewEstimator ℓ T f S : X → ℝ` is measurable. -/
theorem measurable_aewEstimator_right {X : Type*} [MeasurableSpace X] {Y : Set ℝ} {M n : ℕ}
    (ℓ : ℝ → ℝ → ℝ) (T : ℝ) {f : Fin M → X → ℝ} (hf : ∀ k, Measurable (f k))
    (S : Fin n → X × ↥Y) :
    Measurable (aewEstimator ℓ T f S) := by
  rw [aewEstimator_def]
  exact Finset.measurable_sum Finset.univ fun k _ ↦ (hf k).const_mul (aewWeight ℓ T f S k)

/-- Joint measurability of `(S, x) ↦ aewEstimator ℓ T f S x` on `(Fin n → X × ↥Y) × X`. -/
theorem measurable_aewEstimator_uncurry {X : Type*} [MeasurableSpace X] {Y : Set ℝ} {M n : ℕ}
    {ℓ : ℝ → ℝ → ℝ} (hℓ : Measurable fun p : ↥Y × ↥Y ↦ ℓ p.1 p.2) (T : ℝ)
    {f : Fin M → X → ℝ} (hf : ∀ k, Measurable (f k)) (hfY : ∀ k x, f k x ∈ Y) :
    Measurable (fun p : (Fin n → X × ↥Y) × X ↦ aewEstimator ℓ T f p.1 p.2) := by
  simp_rw [aewEstimator_apply]
  refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
  exact ((measurable_aewWeight hℓ T hf hfY k).comp measurable_fst).mul
    ((hf k).comp measurable_snd)

/-- For any probability distribution `P` on `X × ↥Y`, bounded nonnegative measurable loss `ℓ` on
convex `Y`, and nonempty dictionary of measurable `Y`-valued predictors `f`, the population risk
`S ↦ expectedRisk P ℓ (aewEstimator ℓ T f S)` is integrable under `sampleLaw P n`. -/
theorem integrable_expectedRisk_aewEstimator {X : Type*} [MeasurableSpace X] {Y : Set ℝ}
    (P : Measure (X × ↥Y)) [IsProbabilityMeasure P] {M : ℕ} (n : ℕ) {B : ℝ} {ℓ : ℝ → ℝ → ℝ}
    (hℓ : Measurable fun p : ↥Y × ↥Y ↦ ℓ p.1 p.2)
    (hnonneg : ∀ ⦃yhat y : ℝ⦄, yhat ∈ Y → y ∈ Y → 0 ≤ ℓ yhat y)
    (hle : ∀ ⦃yhat y : ℝ⦄, yhat ∈ Y → y ∈ Y → ℓ yhat y ≤ B)
    (hY : Convex ℝ Y) (hM : 1 ≤ M) (T : ℝ) {f : Fin M → X → ℝ}
    (hf : ∀ k, Measurable (f k)) (hfY : ∀ k x, f k x ∈ Y) :
    Integrable (fun S ↦ expectedRisk P ℓ (aewEstimator ℓ T f S)) (sampleLaw P n) := by
  let Q := (Fin n → X × ↥Y) × (X × ↥Y)
  have harg : Measurable (fun q : Q ↦ (q.1, q.2.1)) :=
    measurable_fst.prodMk (measurable_snd.fst)
  have hm_est : Measurable (fun q : Q ↦
      (⟨aewEstimator ℓ T f q.1 q.2.1, aewEstimator_mem hY hM ℓ T hfY q.1 q.2.1⟩ : ↥Y)) :=
    ((measurable_aewEstimator_uncurry hℓ T hf hfY).comp harg).subtype_mk
  have hm_loss : Measurable (fun q : Q ↦ ℓ (aewEstimator ℓ T f q.1 q.2.1) (q.2.2 : ℝ)) :=
    hℓ.comp (hm_est.prodMk measurable_snd.snd)
  have hint_prod : Integrable
      (fun q : Q ↦ ℓ (aewEstimator ℓ T f q.1 q.2.1) (q.2.2 : ℝ))
      ((sampleLaw P n).prod P) := by
    refine Integrable.of_bound hm_loss.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun q ↦ ?_)
    have hmem : aewEstimator ℓ T f q.1 q.2.1 ∈ Y := aewEstimator_mem hY hM ℓ T hfY q.1 q.2.1
    rw [Real.norm_of_nonneg (hnonneg hmem q.2.2.2)]
    exact hle hmem q.2.2.2
  simpa only [expectedRisk_apply] using hint_prod.integral_prod_left

end EmpiricalAndEstimator

/-! ### 4. Exponentially tilted weights and leave-one-out weight identity -/

section TiltedWeights

/-- The exponentially tilted weight
$q_j = p_j \exp(\ell(\widehat{y}_j, y)/T) / \sum_{k=1}^M p_k \exp(\ell(\widehat{y}_k, y)/T)$
obtained by tilting prior weights `p : Fin M → ℝ` upward by loss evaluations at `(yhat, y)`. -/
noncomputable def tiltedWeight {M : ℕ} (ℓ : ℝ → ℝ → ℝ) (T : ℝ) (p : Fin M → ℝ)
    (yhat : Fin M → ℝ) (y : ℝ) (j : Fin M) : ℝ :=
  p j * Real.exp (ℓ (yhat j) y / T) / ∑ k : Fin M, p k * Real.exp (ℓ (yhat k) y / T)

/-- Function-level definitional expansion of `Papers.arxiv_2607_02247.tiltedWeight`. -/
lemma tiltedWeight_def {M : ℕ} (ℓ : ℝ → ℝ → ℝ) (T : ℝ) (p : Fin M → ℝ) (yhat : Fin M → ℝ)
    (y : ℝ) :
    tiltedWeight ℓ T p yhat y = fun j ↦
      p j * Real.exp (ℓ (yhat j) y / T) / ∑ k : Fin M, p k * Real.exp (ℓ (yhat k) y / T) :=
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2607_02247.tiltedWeight`. -/
lemma tiltedWeight_apply {M : ℕ} (ℓ : ℝ → ℝ → ℝ) (T : ℝ) (p : Fin M → ℝ) (yhat : Fin M → ℝ)
    (y : ℝ) (j : Fin M) :
    tiltedWeight ℓ T p yhat y j =
      p j * Real.exp (ℓ (yhat j) y / T) / ∑ k : Fin M, p k * Real.exp (ℓ (yhat k) y / T) :=
  rfl

/-- For any probability simplex weight `p` on `Fin M` and potential `g : Fin M → ℝ`, the tilted
partition function `∑ k : Fin M, p k * Real.exp (g k)` is strictly positive. -/
theorem sum_mul_exp_pos {M : ℕ} {p : Fin M → ℝ}
    (hp : (Finset.univ : Finset (Fin M)).IsSimplexWeightOn p) (g : Fin M → ℝ) :
    0 < ∑ k : Fin M, p k * Real.exp (g k) := by
  obtain ⟨hp0, hpsum⟩ := Finset.isSimplexWeightOn_iff.mp hp
  have hex : ∃ k : Fin M, 0 < p k := by
    by_contra! hle
    have hzero : ∑ k : Fin M, p k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ le_antisymm (hle k) (hp0 k hk)
    linarith
  obtain ⟨k₀, hk₀⟩ := hex
  exact lt_of_lt_of_le (mul_pos hk₀ (Real.exp_pos (g k₀)))
    (Finset.single_le_sum (fun k hk ↦ mul_nonneg (hp0 k hk) (Real.exp_nonneg (g k)))
      (Finset.mem_univ k₀))

/-- When `p` is a probability simplex weight on `Fin M`, `0 < T`, and every loss evaluation
`ℓ (yhat k) y` is nonnegative, the tilted normalization constant satisfies
`1 ≤ ∑ k : Fin M, p k * Real.exp (ℓ (yhat k) y / T)`. -/
theorem one_le_sum_mul_exp {M : ℕ} {ℓ : ℝ → ℝ → ℝ} {T : ℝ} {p : Fin M → ℝ}
    {yhat : Fin M → ℝ} {y : ℝ}
    (hp : (Finset.univ : Finset (Fin M)).IsSimplexWeightOn p) (hT : 0 < T)
    (hnonneg : ∀ k, 0 ≤ ℓ (yhat k) y) :
    1 ≤ ∑ k : Fin M, p k * Real.exp (ℓ (yhat k) y / T) := by
  obtain ⟨hp0, hpsum⟩ := Finset.isSimplexWeightOn_iff.mp hp
  calc
    (1 : ℝ) = ∑ k : Fin M, p k := hpsum.symm
    _ ≤ ∑ k : Fin M, p k * Real.exp (ℓ (yhat k) y / T) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      exact le_mul_of_one_le_right (hp0 k hk)
        (Real.one_le_exp (div_nonneg (hnonneg k) hT.le))

/-- For any probability simplex weight `p` on `Fin M`, every tilted weight is nonnegative. -/
theorem tiltedWeight_nonneg {M : ℕ} (ℓ : ℝ → ℝ → ℝ) (T : ℝ) {p : Fin M → ℝ}
    (hp : (Finset.univ : Finset (Fin M)).IsSimplexWeightOn p) (yhat : Fin M → ℝ) (y : ℝ)
    (j : Fin M) :
    0 ≤ tiltedWeight ℓ T p yhat y j := by
  obtain ⟨hp0, _⟩ := Finset.isSimplexWeightOn_iff.mp hp
  rw [tiltedWeight_apply]
  exact div_nonneg (mul_nonneg (hp0 j (Finset.mem_univ j)) (Real.exp_nonneg _))
    (Finset.sum_nonneg fun k hk ↦ mul_nonneg (hp0 k hk) (Real.exp_nonneg _))

/-- For any probability simplex weight `p` on `Fin M`, the tilted weights sum to `1`. -/
@[grind =]
theorem sum_tiltedWeight {M : ℕ} (ℓ : ℝ → ℝ → ℝ) (T : ℝ) {p : Fin M → ℝ}
    (hp : (Finset.univ : Finset (Fin M)).IsSimplexWeightOn p) (yhat : Fin M → ℝ) (y : ℝ) :
    ∑ j : Fin M, tiltedWeight ℓ T p yhat y j = 1 := by
  simp_rw [tiltedWeight_apply, ← Finset.sum_div]
  exact div_self (sum_mul_exp_pos hp fun k ↦ ℓ (yhat k) y / T).ne'

/-- Exponential tilting preserves probability simplex weights on `Fin M`. -/
theorem isSimplexWeightOn_tiltedWeight {M : ℕ} (ℓ : ℝ → ℝ → ℝ) (T : ℝ) {p : Fin M → ℝ}
    (hp : (Finset.univ : Finset (Fin M)).IsSimplexWeightOn p) (yhat : Fin M → ℝ) (y : ℝ) :
    (Finset.univ : Finset (Fin M)).IsSimplexWeightOn (tiltedWeight ℓ T p yhat y) := by
  rw [Finset.isSimplexWeightOn_iff]
  exact ⟨fun j _ ↦ tiltedWeight_nonneg ℓ T hp yhat y j, sum_tiltedWeight ℓ T hp yhat y⟩

/-- Convex-hull preservation under `tiltedWeight`: if `Y ⊆ ℝ` is convex, `p` is a simplex weight on
`Fin M`, and every `yhat k ∈ Y`, then `∑ j : Fin M, tiltedWeight ℓ T p yhat y j * yhat j ∈ Y`. -/
theorem sum_tiltedWeight_mul_mem {M : ℕ} {Y : Set ℝ} (hY : Convex ℝ Y) (ℓ : ℝ → ℝ → ℝ) (T : ℝ)
    {p : Fin M → ℝ} (hp : (Finset.univ : Finset (Fin M)).IsSimplexWeightOn p)
    {yhat : Fin M → ℝ} (hyhat : ∀ k, yhat k ∈ Y) (y : ℝ) :
    ∑ j : Fin M, tiltedWeight ℓ T p yhat y j * yhat j ∈ Y := by
  simpa only [smul_eq_mul] using
    hY.sum_mem (fun j _ ↦ tiltedWeight_nonneg ℓ T hp yhat y j) (sum_tiltedWeight ℓ T hp yhat y)
      (fun j _ ↦ hyhat j)

/-- Leave-one-out tilting identity: removing the `i`-th observation from a sample
`z : Fin (n + 1) → X × ↥Y` tilts the full-sample AEW weights `aewWeight ℓ T f z` by
`exp (ℓ (f k (z i).1) (z i).2 / T)`. -/
theorem aewWeight_removeNth_eq_tiltedWeight {X : Type*} {Y : Set ℝ} {M n : ℕ}
    (ℓ : ℝ → ℝ → ℝ) (T : ℝ) (f : Fin M → X → ℝ) (z : Fin (n + 1) → X × ↥Y)
    (i : Fin (n + 1)) (j : Fin M) :
    aewWeight ℓ T f (i.removeNth z) j =
      tiltedWeight ℓ T (aewWeight ℓ T f z) (fun k ↦ f k (z i).1) (z i).2 j := by
  set S : Fin M → ℝ := fun k ↦ ∑ m : Fin (n + 1), ℓ (f k (z m).1) (z m).2
  set Z : ℝ := ∑ r : Fin M, Real.exp (-S r / T)
  have hZ : Z ≠ 0 := (Finset.sum_exp_pos ⟨j, Finset.mem_univ j⟩ (fun r ↦ -S r / T)).ne'
  have hrem (k : Fin M) :
      Real.exp (-(∑ m : Fin n, ℓ (f k (i.removeNth z m).1) (i.removeNth z m).2) / T) =
        Real.exp (-S k / T) * Real.exp (ℓ (f k (z i).1) (z i).2 / T) := by
    have hadd :
        ℓ (f k (z i).1) (z i).2 +
            ∑ m : Fin n, ℓ (f k (i.removeNth z m).1) (i.removeNth z m).2 = S k := by
      simpa only [S, Fin.removeNth_apply] using
        Fin.add_sum_removeNth i (fun m ↦ ℓ (f k (z m).1) (z m).2)
    have hdiv :
        -(∑ m : Fin n, ℓ (f k (i.removeNth z m).1) (i.removeNth z m).2) / T =
          -S k / T + ℓ (f k (z i).1) (z i).2 / T := by
      have hsub :
          ∑ m : Fin n, ℓ (f k (i.removeNth z m).1) (i.removeNth z m).2 =
            S k - ℓ (f k (z i).1) (z i).2 := by linarith
      rw [hsub]
      ring
    rw [hdiv, Real.exp_add]
  have hterm (k : Fin M) :
      aewWeight ℓ T f z k * Real.exp (ℓ (f k (z i).1) (z i).2 / T) =
        Real.exp (-S k / T) * Real.exp (ℓ (f k (z i).1) (z i).2 / T) * Z⁻¹ := by
    rw [aewWeight_eq_exp_neg_sum_div]
    change (Real.exp (-S k / T) / Z) * Real.exp (ℓ (f k (z i).1) (z i).2 / T) = _
    ring
  rw [aewWeight_eq_exp_neg_sum_div, tiltedWeight_apply]
  simp_rw [hrem, hterm, ← Finset.sum_mul]
  exact (mul_div_mul_right _ _ (inv_ne_zero hZ)).symm

/-- Leave-one-out representation of the AEW estimator: evaluating `aewEstimator` on `i.removeNth z`
equals the `tiltedWeight`-weighted combination of dictionary predictions at `(z i)`. -/
theorem aewEstimator_removeNth_eq_sum_tiltedWeight {X : Type*} {Y : Set ℝ} {M n : ℕ}
    (ℓ : ℝ → ℝ → ℝ) (T : ℝ) (f : Fin M → X → ℝ) (z : Fin (n + 1) → X × ↥Y)
    (i : Fin (n + 1)) (x : X) :
    aewEstimator ℓ T f (i.removeNth z) x =
      ∑ j : Fin M,
        tiltedWeight ℓ T (aewWeight ℓ T f z) (fun k ↦ f k (z i).1) (z i).2 j * f j x := by
  rw [aewEstimator_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [aewWeight_removeNth_eq_tiltedWeight]

end TiltedWeights

/-! ### 5. Elementary variational inequality for exponential weights -/

section VariationalInequality

/-- Elementary variational inequality for `Finset.softmax` exponential weights on `Fin M`: for
`1 ≤ M`, `S : Fin M → ℝ`, and temperature `T > 0`, the Boltzmann-weighted average loss is at most
`min_j S_j + T * log M`. -/
theorem sum_softmax_neg_div_mul_le_inf'_add {M : ℕ} (hM : 1 ≤ M) (S : Fin M → ℝ) {T : ℝ}
    (hT : 0 < T) :
    ∑ j : Fin M, (Finset.univ : Finset (Fin M)).softmax (fun k ↦ -S k / T) j * S j ≤
      (Finset.univ : Finset (Fin M)).inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ S + T * Real.log M := by
  set u : Finset (Fin M) := Finset.univ
  have hu : u.Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  have hβ : 0 < T⁻¹ := inv_pos.mpr hT
  have hpot : (fun k : Fin M ↦ -(T⁻¹ * S k)) = fun k ↦ -S k / T := by
    ext k
    ring
  let p : Fin M → ℝ := u.softmax (fun k ↦ -(T⁻¹ * S k))
  have hp : u.IsSimplexWeightOn p := Finset.isSimplexWeightOn_softmax hu _
  have hfree : ∑ j ∈ u, p j * S j + (T⁻¹)⁻¹ * ∑ j ∈ u, p j * Real.log (p j) = u.softmin T⁻¹ S :=
    (Finset.sum_mul_add_inv_mul_sum_mul_log_eq_softmin_iff hp hβ S).mpr fun _ _ ↦ rfl
  rw [inv_inv] at hfree
  have hsoft : u.softmin T⁻¹ S ≤ u.inf' hu S := Finset.softmin_le_inf' hu hβ S
  have hent : -∑ j ∈ u, p j * Real.log (p j) ≤ Real.log M := by
    have h0 := Finset.sum_mul_sub_sum_mul_log_le_logSumExp hp (fun _ ↦ (0 : ℝ))
    rw [Finset.logSumExp_const hu 0] at h0
    simpa only [u, mul_zero, Finset.sum_const_zero, zero_sub, zero_add, Finset.card_univ,
      Fintype.card_fin] using h0
  have hTent : T * (-∑ j ∈ u, p j * Real.log (p j)) ≤ T * Real.log M :=
    mul_le_mul_of_nonneg_left hent hT.le
  have hmain : ∑ j ∈ u, p j * S j ≤ u.inf' hu S + T * Real.log M := by
    linarith [hfree, hsoft, hTent]
  simpa only [p, hpot, u] using hmain

/-- Elementary variational inequality for exponential weights in explicit quotient form: for
`1 ≤ M`, `S : Fin M → ℝ`, and `0 < T`,
`∑ j, (exp (-S j / T) / ∑ k, exp (-S k / T)) * S j ≤ inf' S + T * log M`. -/
theorem sum_exp_neg_div_mul_le_inf'_add {M : ℕ} (hM : 1 ≤ M) (S : Fin M → ℝ) {T : ℝ}
    (hT : 0 < T) :
    ∑ j : Fin M, (Real.exp (-S j / T) / ∑ k : Fin M, Real.exp (-S k / T)) * S j ≤
      (Finset.univ : Finset (Fin M)).inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ S + T * Real.log M := by
  simpa only [Finset.softmax_apply] using sum_softmax_neg_div_mul_le_inf'_add hM S hT

/-- Cumulative-loss variational bound for `aewWeight`: on a nonempty dictionary
(`1 ≤ M`) at temperature `T > 0`, the `aewWeight`-weighted cumulative sample loss is bounded above
by the minimum cumulative sample loss across the dictionary plus `T * Real.log M`. -/
theorem sum_aewWeight_mul_sum_loss_le {X : Type*} {Y : Set ℝ} {M n : ℕ} (hM : 1 ≤ M)
    (ℓ : ℝ → ℝ → ℝ) {T : ℝ} (hT : 0 < T) (f : Fin M → X → ℝ) (S : Fin n → X × ↥Y) :
    ∑ j : Fin M, aewWeight ℓ T f S j * (∑ i : Fin n, ℓ (f j (S i).1) (S i).2) ≤
      (Finset.univ : Finset (Fin M)).inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩
        (fun j ↦ ∑ i : Fin n, ℓ (f j (S i).1) (S i).2) + T * Real.log M := by
  simp_rw [aewWeight_eq_softmax]
  exact sum_softmax_neg_div_mul_le_inf'_add hM (fun j ↦ ∑ i : Fin n, ℓ (f j (S i).1) (S i).2) hT

end VariationalInequality

end Papers.arxiv_2607_02247
