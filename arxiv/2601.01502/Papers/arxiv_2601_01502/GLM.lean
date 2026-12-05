module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milind Nakul, Tianjiao Li, Ashwin
   Pananjady, "Multiscale replay: A robust algorithm for stochastic variational inequalities
   with a Markovian buffer", arXiv:2601.01502, https://arxiv.org/abs/2601.01502. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Papers.arxiv_2601_01502.EmulationIID
public import Papers.arxiv_2601_01502.MainConvergence

import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Kernel.CondDistrib
import TauCeti.MeasureTheory.Constructions.Polish.GDelta

/-!
# Generalized Linear Models under Multiscale Experience Replay

This module formalizes the generalized linear model (GLM) / single-index model example, the total
variation mixing assumption, and the resulting finite-time convergence and i.i.d.-emulation
corollaries from Sections 2.1, 5, 5.1, 7.5, and 7.6 of Nakul, Li, and Pananjady, *"Multiscale
replay: A robust algorithm for stochastic variational inequalities with a Markovian buffer"*
(`arXiv:2601.01502`).

## Main declarations

- **GLM sample spaces and operators**: `GLMRawSample`, `GLMSample`, `GLMBoundedSample`,
  `glmOperator`, `glmStochOperator`, `glmBoundedStochOperator`, `glmOperator_apply`,
  `glmStochOperator_apply`, `glmBoundedStochOperator_apply`.
- **Deterministic operator regularity (Section 2.1)**: `glmOperator_self`,
  `glmOperator_isVISolution`, `glmOperator_lipschitz`, `glmOperator_stronglyMonotone`,
  `glmOperator_genStronglyMonotone`.
- **Total variation mixing (Section 5.1)**: `HasTVMixing`, `hasTVMixing_def`, `hasTVMixing_iff`,
  `hasDiffBiasDecay_of_hasTVMixing`, `hasTVMixing_markovChainLaw`.
- **Stochastic GLM verification and Corollary 1 (Sections 5.1 & 7.5)**:
  `glmStochOperator_lipschitz1`, `glm_hasStateDependentNoise`,
  `glm_hasStateDependentNoise_of_indep`, `glm_hasOptimalBiasDecay`, `corollary_GLM_1`.
- **Sample-argument Lipschitzness and Corollary 2 (Sections 5.1 & 7.6)**: `glm_lipschitz2`,
  `sserIterate_congr_on_set`, `corollary_GLM_2`.
- **Source discrepancy counterexamples**: `erratum_glm_2_sqrt2_counterexample`,
  `erratum_glm_2_diam_counterexample`.

## Source correspondence

- `\label{sec:GLM}`, `\label{eq:glm_definition}`: `GLMSample`,
  `GLMBoundedSample`, `glmOperator`, `glmStochOperator`, `glmOperator_isVISolution`,
  `glmOperator_lipschitz`, `glmOperator_stronglyMonotone`, `glmOperator_genStronglyMonotone`.
- `\label{assmp:TV_mixing}`, `\label{def:TV_distance}`: `HasTVMixing`,
  `hasDiffBiasDecay_of_hasTVMixing`, `hasTVMixing_markovChainLaw`.
- `\label{corollary:GLM_1}`, `\label{sec:pf_corollary_GLM_1}`: `glmStochOperator_lipschitz1`,
  `glm_hasStateDependentNoise`, `glm_hasOptimalBiasDecay`, `corollary_GLM_1`.
- `\label{eq:f_bound}`, `\label{sec:pf_corollary_GLM_2}`:
  `glm_lipschitz2`, `corollary_GLM_2`.

## Formalization Notes

In `arXiv:2601.01502`, Corollary `corollary:GLM_2` prints the sample-argument Lipschitz constant
as `max (L_f * D_a * D_x + D_f + D_y) D_a` without the `√2` factor derived in its proof
(Section `sec:pf_corollary_GLM_2`), and states `diam(X) ≤ D_x` (`Metric.diam X ≤ D_x`) while the
proof substitutes `‖x‖ ≤ D_x`, in addition to inheriting the stationary spread factor `Δ_π` and
geometric tail factor `(1 - T ^ (-(3 / 2)))⁻¹` from Theorem `thm:emulate_iid`. Even with `d = 1`,
`f = 0`, `D_a = D_y = 1`, `L_f = D_f = 0`, and `x = 0`, evaluating the stochastic operator at
`(a₁, y₁) = (1, 1)` and `(a₂, y₂) = (1 / 2, 1 / 2)` yields operator difference
`3 / 4 > √2 / 2 = max (0 + 0 + 1) 1 * dist ξ₁ ξ₂` (`erratum_glm_2_sqrt2_counterexample`), and on
`X = {100 • e₀}` (`diam(X) = 0`, `0 ∉ X`) the bound also fails
(`erratum_glm_2_diam_counterexample`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped InnerProductSpace MeasureTheory Topology ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2601_01502

/-! ### GLM Sample Spaces and Operators -/

section GLMOperators

/-- Ambient `L²` covariate-response space `ℝ^d × ℝ` for generalized linear models. -/
abbrev GLMRawSample (d : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)

/-- Covariate-bounded GLM sample space `{(a, y) ∈ ℝ^d × ℝ | ‖a‖ ≤ D_a}` equipped with the
subspace `L²` metric and Borel σ-algebra. -/
abbrev GLMSample (d : ℕ) (D_a : ℝ) : Type :=
  {z : GLMRawSample d // ‖z.fst‖ ≤ D_a}

/-- Doubly bounded GLM sample space `{(a, y) ∈ ℝ^d × ℝ | ‖a‖ ≤ D_a ∧ |y| ≤ D_y}` equipped with
the subspace `L²` metric and Borel σ-algebra. -/
abbrev GLMBoundedSample (d : ℕ) (D_a D_y : ℝ) : Type :=
  {z : GLMRawSample d // ‖z.fst‖ ≤ D_a ∧ |z.snd| ≤ D_y}

/-- The covariate-bounded GLM sample set is closed in the `L²` product space. -/
theorem isClosed_glmSampleSet (d : ℕ) (D_a : ℝ) :
    IsClosed {z : GLMRawSample d | ‖z.fst‖ ≤ D_a} :=
  isClosed_le ((WithLp.continuous_fst 2 (EuclideanSpace ℝ (Fin d)) ℝ).norm) continuous_const

/-- The doubly bounded GLM sample set is closed in the `L²` product space. -/
theorem isClosed_glmBoundedSampleSet (d : ℕ) (D_a D_y : ℝ) :
    IsClosed {z : GLMRawSample d | ‖z.fst‖ ≤ D_a ∧ |z.snd| ≤ D_y} :=
  (isClosed_glmSampleSet d D_a).inter
    (isClosed_le ((WithLp.continuous_snd 2 (EuclideanSpace ℝ (Fin d)) ℝ).abs) continuous_const)

/-- Completeness of `GLMSample d D_a`. -/
theorem completeSpace_glmSample (d : ℕ) (D_a : ℝ) : CompleteSpace (GLMSample d D_a) :=
  (isClosed_glmSampleSet d D_a).completeSpace_coe

/-- Standard Borel space structure on `GLMSample d D_a`. -/
theorem standardBorelSpace_glmSample (d : ℕ) (D_a : ℝ) : StandardBorelSpace (GLMSample d D_a) :=
  (isClosed_glmSampleSet d D_a).isGδ.standardBorelSpace

/-- Completeness of `GLMBoundedSample d D_a D_y`. -/
theorem completeSpace_glmBoundedSample (d : ℕ) (D_a D_y : ℝ) :
    CompleteSpace (GLMBoundedSample d D_a D_y) :=
  (isClosed_glmBoundedSampleSet d D_a D_y).completeSpace_coe

/-- Standard Borel space structure on `GLMBoundedSample d D_a D_y`. -/
theorem standardBorelSpace_glmBoundedSample (d : ℕ) (D_a D_y : ℝ) :
    StandardBorelSpace (GLMBoundedSample d D_a D_y) :=
  (isClosed_glmBoundedSampleSet d D_a D_y).isGδ.standardBorelSpace

/-- Nonemptiness of `GLMSample d D_a` when `0 ≤ D_a`. -/
theorem nonempty_glmSample {d : ℕ} {D_a : ℝ} (hDa : 0 ≤ D_a) : Nonempty (GLMSample d D_a) :=
  ⟨⟨WithLp.toLp 2 (0, 0), by simp [hDa]⟩⟩

/-- Nonemptiness of `GLMBoundedSample d D_a D_y` when `0 ≤ D_a` and `0 ≤ D_y`. -/
theorem nonempty_glmBoundedSample {d : ℕ} {D_a D_y : ℝ} (hDa : 0 ≤ D_a) (hDy : 0 ≤ D_y) :
    Nonempty (GLMBoundedSample d D_a D_y) :=
  ⟨⟨WithLp.toLp 2 (0, 0), by simp [hDa, hDy]⟩⟩

/-- Deterministic variational inequality operator for the generalized linear model:
`F(x) = ∫ a, (f ⟪a, x⟫_ℝ - f ⟪a, xStar⟫_ℝ) • a ∂π_a`. -/
def glmOperator {d : ℕ} (π_a : Measure (EuclideanSpace ℝ (Fin d))) (f : ℝ → ℝ)
    (xStar x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∫ a, (f (inner ℝ a x) - f (inner ℝ a xStar)) • a ∂π_a

/-- Definitional characterization of `glmOperator`. -/
theorem glmOperator_def {d : ℕ} (π_a : Measure (EuclideanSpace ℝ (Fin d))) (f : ℝ → ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) :
    glmOperator π_a f xStar =
      fun x ↦ ∫ a, (f (inner ℝ a x) - f (inner ℝ a xStar)) • a ∂π_a := by
  funext x; rfl

/-- Evaluation lemma for `glmOperator`. -/
@[simp, grind =]
theorem glmOperator_apply {d : ℕ} (π_a : Measure (EuclideanSpace ℝ (Fin d))) (f : ℝ → ℝ)
    (xStar x : EuclideanSpace ℝ (Fin d)) :
    glmOperator π_a f xStar x = ∫ a, (f (inner ℝ a x) - f (inner ℝ a xStar)) • a ∂π_a := by
  rfl

/-- Stochastic variational inequality operator on covariate-bounded GLM samples
`ξ = (a, y) ∈ GLMSample d D_a`: `Ftilde(x, (a, y)) = (f ⟪a, x⟫_ℝ - y) • a`. -/
def glmStochOperator {d : ℕ} {D_a : ℝ} (f : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (ξ : GLMSample d D_a) : EuclideanSpace ℝ (Fin d) :=
  (f (inner ℝ ξ.val.fst x) - ξ.val.snd) • ξ.val.fst

/-- Definitional characterization of `glmStochOperator`. -/
theorem glmStochOperator_def {d : ℕ} {D_a : ℝ} (f : ℝ → ℝ) :
    glmStochOperator (d := d) (D_a := D_a) f =
      fun x ξ ↦ (f (inner ℝ ξ.val.fst x) - ξ.val.snd) • ξ.val.fst := by
  funext x ξ; rfl

/-- Evaluation lemma for `glmStochOperator`. -/
@[simp, grind =]
theorem glmStochOperator_apply {d : ℕ} {D_a : ℝ} (f : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (ξ : GLMSample d D_a) :
    glmStochOperator f x ξ = (f (inner ℝ ξ.val.fst x) - ξ.val.snd) • ξ.val.fst := by
  rfl

/-- Stochastic variational inequality operator on doubly bounded GLM samples
`ξ = (a, y) ∈ GLMBoundedSample d D_a D_y`: `Ftilde(x, (a, y)) = (f ⟪a, x⟫_ℝ - y) • a`. -/
def glmBoundedStochOperator {d : ℕ} {D_a D_y : ℝ} (f : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (ξ : GLMBoundedSample d D_a D_y) :
    EuclideanSpace ℝ (Fin d) :=
  (f (inner ℝ ξ.val.fst x) - ξ.val.snd) • ξ.val.fst

/-- Definitional characterization of `glmBoundedStochOperator`. -/
theorem glmBoundedStochOperator_def {d : ℕ} {D_a D_y : ℝ} (f : ℝ → ℝ) :
    glmBoundedStochOperator (d := d) (D_a := D_a) (D_y := D_y) f =
      fun x ξ ↦ (f (inner ℝ ξ.val.fst x) - ξ.val.snd) • ξ.val.fst := by
  funext x ξ; rfl

/-- Evaluation lemma for `glmBoundedStochOperator`. -/
@[simp, grind =]
theorem glmBoundedStochOperator_apply {d : ℕ} {D_a D_y : ℝ} (f : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (ξ : GLMBoundedSample d D_a D_y) :
    glmBoundedStochOperator f x ξ = (f (inner ℝ ξ.val.fst x) - ξ.val.snd) • ξ.val.fst := by
  rfl

private lemma nonneg_of_abs_sub_le {f : ℝ → ℝ} {L_f : ℝ}
    (hf : ∀ u v : ℝ, |f u - f v| ≤ L_f * |u - v|) : 0 ≤ L_f := by
  have h0 := hf 1 0
  have h1 : |(1 : ℝ) - 0| = 1 := by norm_num
  rw [h1, mul_one] at h0
  exact (abs_nonneg _).trans h0

private lemma continuous_of_abs_sub_le {f : ℝ → ℝ} {L_f : ℝ}
    (hf : ∀ u v : ℝ, |f u - f v| ≤ L_f * |u - v|) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun v ↦ Metric.tendsto_nhds.mpr fun ε hε ↦
    Metric.eventually_nhds_iff.mpr ⟨ε / (|L_f| + 1), by positivity, fun u hu ↦ ?_⟩
  rw [Real.dist_eq] at hu ⊢
  calc |f u - f v| ≤ L_f * |u - v| := hf u v
    _ ≤ |L_f| * |u - v| := mul_le_mul_of_nonneg_right (le_abs_self L_f) (abs_nonneg _)
    _ < (|L_f| + 1) * (ε / (|L_f| + 1)) := by
        by_cases h0 : |u - v| = 0
        · simp only [h0, mul_zero]; positivity
        · calc |L_f| * |u - v| < (|L_f| + 1) * |u - v| :=
                mul_lt_mul_of_pos_right (by linarith) (lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0))
            _ < (|L_f| + 1) * (ε / (|L_f| + 1)) := mul_lt_mul_of_pos_left hu (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Joint measurability of `Function.uncurry (glmStochOperator f)` for any `L_f`-Lipschitz link
function `f`. -/
theorem measurable_uncurry_glmStochOperator {d : ℕ} {D_a : ℝ} {f : ℝ → ℝ} {L_f : ℝ}
    (hf_lip : ∀ u v : ℝ, |f u - f v| ≤ L_f * |u - v|) :
    Measurable (Function.uncurry (glmStochOperator (d := d) (D_a := D_a) f)) := by
  have hf_cont : Continuous f := continuous_of_abs_sub_le hf_lip
  have hfst : Continuous (fun p : EuclideanSpace ℝ (Fin d) × GLMSample d D_a ↦ p.2.val.fst) :=
    (WithLp.continuous_fst 2 (EuclideanSpace ℝ (Fin d)) ℝ).comp
      (continuous_subtype_val.comp continuous_snd)
  have hsnd : Continuous (fun p : EuclideanSpace ℝ (Fin d) × GLMSample d D_a ↦ p.2.val.snd) :=
    (WithLp.continuous_snd 2 (EuclideanSpace ℝ (Fin d)) ℝ).comp
      (continuous_subtype_val.comp continuous_snd)
  exact (((hf_cont.comp (hfst.inner continuous_fst)).sub hsnd).smul hfst).measurable

end GLMOperators

/-! ### Deterministic Operator Regularity (Section 2.1) -/

section DeterministicGLM

variable {d : ℕ} {π_a : Measure (EuclideanSpace ℝ (Fin d))}

/-- Evaluating the GLM deterministic operator at the true parameter `xStar` yields zero. -/
theorem glmOperator_self (f : ℝ → ℝ) (xStar : EuclideanSpace ℝ (Fin d)) :
    glmOperator π_a f xStar xStar = 0 := by
  simp [glmOperator_apply]

/-- The true parameter `xStar ∈ X` solves the GLM variational inequality on `X`. -/
theorem glmOperator_isVISolution {X : Set (EuclideanSpace ℝ (Fin d))} {f : ℝ → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ X) :
    IsVISolution X (glmOperator π_a f xStar) xStar := by
  refine ⟨hxStar, fun x _ ↦ ?_⟩
  simp

variable [IsProbabilityMeasure π_a]

private lemma norm_glm_diff_le {f : ℝ → ℝ} {L_f : ℝ}
    (hf_lip : ∀ u v : ℝ, |f u - f v| ≤ L_f * |u - v|)
    (a x₁ x₂ : EuclideanSpace ℝ (Fin d)) :
    ‖(f (inner ℝ a x₁) - f (inner ℝ a x₂)) • a‖ ≤ L_f * ‖a‖ ^ 2 * ‖x₁ - x₂‖ := by
  have hL_nn : 0 ≤ L_f := nonneg_of_abs_sub_le hf_lip
  have hcs : |inner ℝ a (x₁ - x₂)| ≤ ‖a‖ * ‖x₁ - x₂‖ := abs_real_inner_le_norm a (x₁ - x₂)
  rw [norm_smul, Real.norm_eq_abs]
  calc |f (inner ℝ a x₁) - f (inner ℝ a x₂)| * ‖a‖
      ≤ (L_f * |inner ℝ a x₁ - inner ℝ a x₂|) * ‖a‖ :=
        mul_le_mul_of_nonneg_right (hf_lip _ _) (norm_nonneg a)
    _ = L_f * |inner ℝ a (x₁ - x₂)| * ‖a‖ := by rw [← inner_sub_right]
    _ ≤ L_f * (‖a‖ * ‖x₁ - x₂‖) * ‖a‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcs hL_nn) (norm_nonneg a)
    _ = L_f * ‖a‖ ^ 2 * ‖x₁ - x₂‖ := by ring

private lemma integrable_glm_integrand {f : ℝ → ℝ} {L_f D_a : ℝ} (hDa : 0 ≤ D_a)
    (hf_lip : ∀ u v : ℝ, |f u - f v| ≤ L_f * |u - v|)
    (ha_bdd : ∀ᵐ a ∂π_a, ‖a‖ ≤ D_a) (xStar x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun a ↦ (f (inner ℝ a x) - f (inner ℝ a xStar)) • a) π_a := by
  have hL_nn : 0 ≤ L_f := nonneg_of_abs_sub_le hf_lip
  have hf_cont : Continuous f := continuous_of_abs_sub_le hf_lip
  have hcont : Continuous (fun a : EuclideanSpace ℝ (Fin d) ↦
      (f (inner ℝ a x) - f (inner ℝ a xStar)) • a) :=
    ((hf_cont.comp (continuous_id.inner continuous_const)).sub
      (hf_cont.comp (continuous_id.inner continuous_const))).smul continuous_id
  refine (integrable_const (L_f * D_a ^ 2 * ‖x - xStar‖)).mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ha_bdd] with a ha
  have ha_sq : ‖a‖ ^ 2 ≤ D_a ^ 2 := (sq_le_sq₀ (norm_nonneg a) hDa).mpr ha
  calc ‖(f (inner ℝ a x) - f (inner ℝ a xStar)) • a‖
      ≤ L_f * ‖a‖ ^ 2 * ‖x - xStar‖ := norm_glm_diff_le hf_lip a x xStar
    _ ≤ L_f * D_a ^ 2 * ‖x - xStar‖ := by gcongr

/-- The deterministic GLM operator `F` is `L_f * D_a ^ 2`-Lipschitz on any set `X` when `f` is
`L_f`-Lipschitz and `‖a‖ ≤ D_a` almost surely under `π_a`. -/
theorem glmOperator_lipschitz {X : Set (EuclideanSpace ℝ (Fin d))} {f : ℝ → ℝ} {L_f D_a : ℝ}
    (hDa : 0 ≤ D_a) (hf_lip : ∀ u v : ℝ, |f u - f v| ≤ L_f * |u - v|)
    (ha_bdd : ∀ᵐ a ∂π_a, ‖a‖ ≤ D_a) (xStar : EuclideanSpace ℝ (Fin d)) :
    IsLipschitzOnSet X (glmOperator π_a f xStar) (L_f * D_a ^ 2) := by
  have hL_nn : 0 ≤ L_f := nonneg_of_abs_sub_le hf_lip
  intro x₁ _ x₂ _
  rw [glmOperator_apply, glmOperator_apply]
  have hint1 := integrable_glm_integrand (π_a := π_a) hDa hf_lip ha_bdd xStar x₁
  have hint2 := integrable_glm_integrand (π_a := π_a) hDa hf_lip ha_bdd xStar x₂
  rw [← integral_sub hint1 hint2]
  have hsub_eq : (fun a ↦ (f (inner ℝ a x₁) - f (inner ℝ a xStar)) • a -
      (f (inner ℝ a x₂) - f (inner ℝ a xStar)) • a) =
      fun a ↦ (f (inner ℝ a x₁) - f (inner ℝ a x₂)) • a := by
    funext a; rw [← sub_smul]; congr 1; ring
  have hdiff_int : Integrable (fun a ↦ (f (inner ℝ a x₁) - f (inner ℝ a x₂)) • a) π_a :=
    hsub_eq ▸ hint1.sub hint2
  rw [hsub_eq]
  calc ‖∫ a, (f (inner ℝ a x₁) - f (inner ℝ a x₂)) • a ∂π_a‖
      ≤ ∫ a, ‖(f (inner ℝ a x₁) - f (inner ℝ a x₂)) • a‖ ∂π_a := norm_integral_le_integral_norm _
    _ ≤ ∫ _, L_f * D_a ^ 2 * ‖x₁ - x₂‖ ∂π_a := by
        refine integral_mono_ae hdiff_int.norm (integrable_const _) ?_
        filter_upwards [ha_bdd] with a ha
        have ha_sq : ‖a‖ ^ 2 ≤ D_a ^ 2 := (sq_le_sq₀ (norm_nonneg a) hDa).mpr ha
        calc ‖(f (inner ℝ a x₁) - f (inner ℝ a x₂)) • a‖
            ≤ L_f * ‖a‖ ^ 2 * ‖x₁ - x₂‖ := norm_glm_diff_le hf_lip a x₁ x₂
          _ ≤ L_f * D_a ^ 2 * ‖x₁ - x₂‖ := by gcongr
    _ = L_f * D_a ^ 2 * ‖x₁ - x₂‖ := by rw [integral_const, probReal_univ, one_smul]

/-- The deterministic GLM operator `F` is `μ_f * κ`-strongly monotone on any set `X` when `f` is
`L_f`-Lipschitz and `μ_f`-strongly monotone, `‖a‖ ≤ D_a` almost surely under `π_a`, and the
stationary covariate covariance satisfies `κ * ‖u‖ ^ 2 ≤ ∫ a, ⟪a, u⟫_ℝ ^ 2 ∂π_a`. -/
theorem glmOperator_stronglyMonotone {X : Set (EuclideanSpace ℝ (Fin d))} {f : ℝ → ℝ}
    {L_f μ_f D_a κ : ℝ} (hDa : 0 ≤ D_a) (hμf : 0 ≤ μ_f)
    (hf_lip : ∀ u v : ℝ, |f u - f v| ≤ L_f * |u - v|)
    (hf_mono : ∀ u v : ℝ, μ_f * (u - v) ^ 2 ≤ (f u - f v) * (u - v))
    (ha_bdd : ∀ᵐ a ∂π_a, ‖a‖ ≤ D_a)
    (hcov : ∀ u : EuclideanSpace ℝ (Fin d), κ * ‖u‖ ^ 2 ≤ ∫ a, (inner ℝ a u) ^ 2 ∂π_a)
    (xStar : EuclideanSpace ℝ (Fin d)) :
    IsStronglyMonotoneOn X (glmOperator π_a f xStar) (μ_f * κ) := by
  intro x₁ _ x₂ _
  rw [glmOperator_apply, glmOperator_apply]
  have hint1 := integrable_glm_integrand (π_a := π_a) hDa hf_lip ha_bdd xStar x₁
  have hint2 := integrable_glm_integrand (π_a := π_a) hDa hf_lip ha_bdd xStar x₂
  rw [← integral_sub hint1 hint2]
  have hsub_eq : (fun a ↦ (f (inner ℝ a x₁) - f (inner ℝ a xStar)) • a -
      (f (inner ℝ a x₂) - f (inner ℝ a xStar)) • a) =
      fun a ↦ (f (inner ℝ a x₁) - f (inner ℝ a x₂)) • a := by
    funext a; rw [← sub_smul]; congr 1; ring
  have hdiff_int : Integrable (fun a ↦ (f (inner ℝ a x₁) - f (inner ℝ a x₂)) • a) π_a :=
    hsub_eq ▸ hint1.sub hint2
  rw [hsub_eq]
  have hlin : inner ℝ (∫ a, (f (inner ℝ a x₁) - f (inner ℝ a x₂)) • a ∂π_a) (x₁ - x₂) =
      ∫ a, (f (inner ℝ a x₁) - f (inner ℝ a x₂)) * inner ℝ a (x₁ - x₂) ∂π_a := by
    have hcomm := (innerSL ℝ (x₁ - x₂)).integral_comp_comm hdiff_int
    rw [real_inner_comm]
    change innerSL ℝ (x₁ - x₂) (∫ a, (f (inner ℝ a x₁) - f (inner ℝ a x₂)) • a ∂π_a) = _
    rw [← hcomm]
    refine integral_congr_ae (.of_forall fun a ↦ ?_)
    dsimp only
    rw [innerSL_apply_apply, real_inner_smul_right, real_inner_comm (x₁ - x₂) a]
  rw [hlin]
  have hsq_int : Integrable (fun a ↦ (inner ℝ a (x₁ - x₂)) ^ 2) π_a := by
    refine (integrable_const ((D_a * ‖x₁ - x₂‖) ^ 2)).mono'
      ((continuous_id.inner continuous_const).pow 2).aestronglyMeasurable ?_
    filter_upwards [ha_bdd] with a ha
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hcs : |inner ℝ a (x₁ - x₂)| ≤ D_a * ‖x₁ - x₂‖ :=
      (abs_real_inner_le_norm a (x₁ - x₂)).trans
        (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
    calc (inner ℝ a (x₁ - x₂)) ^ 2 = |inner ℝ a (x₁ - x₂)| ^ 2 := (sq_abs _).symm
      _ ≤ (D_a * ‖x₁ - x₂‖) ^ 2 := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hcs
  have hprod_int : Integrable
      (fun a ↦ (f (inner ℝ a x₁) - f (inner ℝ a x₂)) * inner ℝ a (x₁ - x₂)) π_a := by
    have heq : (fun a ↦ (f (inner ℝ a x₁) - f (inner ℝ a x₂)) * inner ℝ a (x₁ - x₂)) =
        fun a ↦ innerSL ℝ (x₁ - x₂) ((f (inner ℝ a x₁) - f (inner ℝ a x₂)) • a) := by
      funext a
      rw [innerSL_apply_apply, real_inner_smul_right, real_inner_comm (x₁ - x₂) a]
    rw [heq]
    exact (innerSL ℝ (x₁ - x₂)).integrable_comp hdiff_int
  calc μ_f * κ * ‖x₁ - x₂‖ ^ 2
      = μ_f * (κ * ‖x₁ - x₂‖ ^ 2) := by ring
    _ ≤ μ_f * ∫ a, (inner ℝ a (x₁ - x₂)) ^ 2 ∂π_a :=
        mul_le_mul_of_nonneg_left (hcov (x₁ - x₂)) hμf
    _ = ∫ a, μ_f * (inner ℝ a (x₁ - x₂)) ^ 2 ∂π_a := (integral_const_mul _ _).symm
    _ ≤ ∫ a, (f (inner ℝ a x₁) - f (inner ℝ a x₂)) * inner ℝ a (x₁ - x₂) ∂π_a := by
        refine integral_mono (hsq_int.const_mul μ_f) hprod_int fun a ↦ ?_
        have h := hf_mono (inner ℝ a x₁) (inner ℝ a x₂)
        rwa [← inner_sub_right] at h

/-- The deterministic GLM operator `F` is `μ_f * κ`-generalized strongly monotone around
`xStar ∈ X`. -/
theorem glmOperator_genStronglyMonotone {X : Set (EuclideanSpace ℝ (Fin d))} {f : ℝ → ℝ}
    {L_f μ_f D_a κ : ℝ} (hDa : 0 ≤ D_a) (hμf : 0 ≤ μ_f)
    (hf_lip : ∀ u v : ℝ, |f u - f v| ≤ L_f * |u - v|)
    (hf_mono : ∀ u v : ℝ, μ_f * (u - v) ^ 2 ≤ (f u - f v) * (u - v))
    (ha_bdd : ∀ᵐ a ∂π_a, ‖a‖ ≤ D_a)
    (hcov : ∀ u : EuclideanSpace ℝ (Fin d), κ * ‖u‖ ^ 2 ≤ ∫ a, (inner ℝ a u) ^ 2 ∂π_a)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ X) :
    IsGenStronglyMonotone X (glmOperator π_a f xStar) xStar (μ_f * κ) :=
  strongMonotoneOn_imp_genStronglyMonotone (glmOperator_isVISolution hxStar)
    (glmOperator_stronglyMonotone hDa hμf hf_lip hf_mono ha_bdd hcov xStar)

/-- For the GLM parameters, `μ_f * κ ≤ L_f * D_a ^ 2` holds automatically whenever `0 < d`. -/
theorem glm_mu_le_lipschitz {f : ℝ → ℝ} {L_f μ_f D_a κ : ℝ} (hd : 0 < d) (hDa : 0 ≤ D_a)
    (hμf : 0 ≤ μ_f) (hf_lip : ∀ u v : ℝ, |f u - f v| ≤ L_f * |u - v|)
    (hf_mono : ∀ u v : ℝ, μ_f * (u - v) ^ 2 ≤ (f u - f v) * (u - v))
    (ha_bdd : ∀ᵐ a ∂π_a, ‖a‖ ≤ D_a)
    (hcov : ∀ u : EuclideanSpace ℝ (Fin d), κ * ‖u‖ ^ 2 ≤ ∫ a, (inner ℝ a u) ^ 2 ∂π_a) :
    μ_f * κ ≤ L_f * D_a ^ 2 := by
  have hμf_le_Lf : μ_f ≤ L_f := by
    have h1 := hf_mono 1 0; have h2 := hf_lip 1 0
    have h3 : (f 1 - f 0) * (1 - 0) ≤ |f 1 - f 0| := by rw [sub_zero, mul_one]; exact le_abs_self _
    rw [show |(1 : ℝ) - 0| = 1 by norm_num, mul_one] at h2
    nlinarith
  have hκ_le : κ ≤ D_a ^ 2 := by
    let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
    have he_norm : ‖e‖ = 1 := by simp [e]
    have h1 := hcov e; rw [he_norm, one_pow, mul_one] at h1
    have hae : ∀ᵐ a ∂π_a, (inner ℝ a e) ^ 2 ≤ D_a ^ 2 := by
      filter_upwards [ha_bdd] with a ha
      have hcs : |inner ℝ a e| ≤ D_a := by
        calc |inner ℝ a e| ≤ ‖a‖ * ‖e‖ := abs_real_inner_le_norm a e
          _ = ‖a‖ := by rw [he_norm, mul_one]
          _ ≤ D_a := ha
      exact (sq_abs _).symm.trans_le ((sq_le_sq₀ (abs_nonneg _) hDa).mpr hcs)
    have hsq_int : Integrable (fun a ↦ (inner ℝ a e) ^ 2) π_a := by
      refine (integrable_const (D_a ^ 2)).mono'
        ((continuous_id.inner continuous_const).pow 2).aestronglyMeasurable ?_
      filter_upwards [hae] with a ha; rwa [Real.norm_of_nonneg (sq_nonneg _)]
    have h2 : ∫ a, (inner ℝ a e) ^ 2 ∂π_a ≤ D_a ^ 2 := by
      calc ∫ a, (inner ℝ a e) ^ 2 ∂π_a ≤ ∫ _, D_a ^ 2 ∂π_a :=
            integral_mono_ae hsq_int (integrable_const _) hae
        _ = D_a ^ 2 := by rw [integral_const, probReal_univ, one_smul]
    exact h1.trans h2
  calc μ_f * κ ≤ μ_f * D_a ^ 2 := mul_le_mul_of_nonneg_left hκ_le hμf
    _ ≤ L_f * D_a ^ 2 := mul_le_mul_of_nonneg_right hμf_le_Lf (sq_nonneg D_a)

end DeterministicGLM

/-! ### Total Variation Mixing (Section 5.1) -/

section TVMixing

/-- Geometric total variation mixing of the regular conditional distribution `P_{t-1}^{t'}` of
`ξ t'` given `ℱ (t - 1)` toward the stationary distribution `π`, using the probability total
variation distance `TV(μ, μ') = (1 / 2) * MeasureTheory.tvDist μ μ'`. -/
def HasTVMixing {Ω Ξ : Type*} {m₀ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    [StandardBorelSpace Ξ] [Nonempty Ξ]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ m₀)
    (π : Measure Ξ) (ξ : ℕ → Ω → Ξ) (C_TV ρ_TV : ℝ) : Prop :=
  ∀ t t' : ℕ, 1 ≤ t → t ≤ t' →
    ∀ᵐ ω ∂P,
      (1 / 2 : ℝ) * MeasureTheory.tvDist π
        (@ProbabilityTheory.condDistrib Ω Ω Ξ _ _ _ m₀ (ℱ (t - 1)) (ξ t') id P _ ω) ≤
      C_TV * ρ_TV ^ (t' - t)

/-- Definitional characterization of `HasTVMixing`. -/
theorem hasTVMixing_def {Ω Ξ : Type*} {m₀ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    [StandardBorelSpace Ξ] [Nonempty Ξ]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ m₀)
    (π : Measure Ξ) (ξ : ℕ → Ω → Ξ) (C_TV ρ_TV : ℝ) :
    HasTVMixing P ℱ π ξ C_TV ρ_TV ↔
      ∀ t t' : ℕ, 1 ≤ t → t ≤ t' →
        ∀ᵐ ω ∂P,
          (1 / 2 : ℝ) * MeasureTheory.tvDist π
            (@ProbabilityTheory.condDistrib Ω Ω Ξ _ _ _ m₀ (ℱ (t - 1)) (ξ t') id P _ ω) ≤
          C_TV * ρ_TV ^ (t' - t) :=
  Iff.rfl

/-- Equivalence unfolding of `HasTVMixing`. -/
@[simp, grind =]
theorem hasTVMixing_iff {Ω Ξ : Type*} {m₀ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    [StandardBorelSpace Ξ] [Nonempty Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m₀}
    {π : Measure Ξ} {ξ : ℕ → Ω → Ξ} {C_TV ρ_TV : ℝ} :
    HasTVMixing P ℱ π ξ C_TV ρ_TV ↔
      ∀ t t' : ℕ, 1 ≤ t → t ≤ t' →
        ∀ᵐ ω ∂P,
          (1 / 2 : ℝ) * MeasureTheory.tvDist π
            (@ProbabilityTheory.condDistrib Ω Ω Ξ _ _ _ m₀ (ℱ (t - 1)) (ξ t') id P _ ω) ≤
          C_TV * ρ_TV ^ (t' - t) :=
  Iff.rfl

/-- General bridge lemma: total variation mixing (`HasTVMixing`) together with uniform
`L1Tilde`-Lipschitz continuity of `Ftilde` in `x` and
`F x - F y = ∫ z, (Ftilde x z - Ftilde y z) ∂π` implies `HasDiffBiasDecay` with constant
`CB = 2 * L1Tilde * C_TV` and rate `ρ_TV`. -/
theorem hasDiffBiasDecay_of_hasTVMixing {Ω Ξ E : Type*} {m₀ : MeasurableSpace Ω}
    [MeasurableSpace Ξ] [StandardBorelSpace Ξ] [Nonempty Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m₀}
    {π : Measure Ξ} [IsProbabilityMeasure π] {X : Set E}
    {F : E → E} {Ftilde : E → Ξ → E} {ξ : ℕ → Ω → Ξ} {L1Tilde C_TV ρ_TV : ℝ}
    (hξ_meas : ∀ n, Measurable (ξ n))
    (hFtilde_meas : ∀ x : E, StronglyMeasurable (Ftilde x))
    (hFtilde_lip : IsStochasticLipschitz1 Ftilde L1Tilde)
    (hF_diff : ∀ x ∈ X, ∀ y ∈ X, F x - F y = ∫ z, (Ftilde x z - Ftilde y z) ∂π)
    (hInt : ∀ x ∈ X, ∀ n, Integrable (fun ω ↦ Ftilde x (ξ n ω)) P)
    (hTV : HasTVMixing P ℱ π ξ C_TV ρ_TV) :
    HasDiffBiasDecay P ℱ X F Ftilde ξ (2 * L1Tilde * C_TV) ρ_TV := by
  intro x hx y hy t t' ht htt'
  by_cases hxy : x = y
  · subst hxy
    refine .of_forall fun ω ↦ ?_
    have h0 : F x - (P[fun ω' ↦ Ftilde x (ξ t' ω') | ℱ (t - 1)]) ω - F x +
        (P[fun ω' ↦ Ftilde x (ξ t' ω') | ℱ (t - 1)]) ω = 0 := by abel
    rw [h0, sub_self, norm_zero, mul_zero]
  have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hL1_nn : 0 ≤ L1Tilde := by
    obtain ⟨z₀⟩ := ‹Nonempty Ξ›
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hFtilde_lip x y z₀)) hxy_pos
  have hm : ℱ (t - 1) ≤ m₀ := ℱ.le (t - 1)
  have hg_sm : StronglyMeasurable (fun z : Ξ ↦ Ftilde x z - Ftilde y z) :=
    (hFtilde_meas x).sub (hFtilde_meas y)
  have hg_prod_sm : @StronglyMeasurable (Ω × Ξ) E _ ((ℱ (t - 1)).prod ‹MeasurableSpace Ξ›)
      (fun p ↦ Ftilde x p.2 - Ftilde y p.2) :=
    hg_sm.comp_measurable measurable_snd
  have hg_int : Integrable (fun ω ↦ Ftilde x (ξ t' ω) - Ftilde y (ξ t' ω)) P :=
    Integrable.sub (hInt x hx t') (hInt y hy t')
  have hce_sub : P[fun ω ↦ Ftilde x (ξ t' ω) - Ftilde y (ξ t' ω) | ℱ (t - 1)] =ᵐ[P]
      P[fun ω ↦ Ftilde x (ξ t' ω) | ℱ (t - 1)] - P[fun ω ↦ Ftilde y (ξ t' ω) | ℱ (t - 1)] :=
    condExp_sub (hInt x hx t') (hInt y hy t') (ℱ (t - 1))
  have hce_cd : P[fun ω ↦ Ftilde x (ξ t' ω) - Ftilde y (ξ t' ω) | ℱ (t - 1)] =ᵐ[P]
      fun ω ↦ ∫ z, (Ftilde x z - Ftilde y z) ∂(@ProbabilityTheory.condDistrib Ω Ω Ξ
        _ _ _ m₀ (ℱ (t - 1)) (ξ t') id P _ ω) := by
    simpa only [MeasurableSpace.comap_id, id_eq] using
      @ProbabilityTheory.condExp_prod_ae_eq_integral_condDistrib Ω Ω Ξ E
        _ _ _ _ m₀ P _ id (ξ t') (ℱ (t - 1)) (fun p ↦ Ftilde x p.2 - Ftilde y p.2) _ _
        (measurable_id'' hm) (hξ_meas t').aemeasurable hg_prod_sm hg_int
  filter_upwards [hce_sub, hce_cd, hTV t t' ht htt'] with ω hsub hcd htv
  have hsub' : (P[fun ω' ↦ Ftilde x (ξ t' ω') | ℱ (t - 1)]) ω -
      (P[fun ω' ↦ Ftilde y (ξ t' ω') | ℱ (t - 1)]) ω =
      ∫ z, (Ftilde x z - Ftilde y z) ∂(@ProbabilityTheory.condDistrib Ω Ω Ξ
        _ _ _ m₀ (ℱ (t - 1)) (ξ t') id P _ ω) := by
    have h1 : P[fun ω' ↦ Ftilde x (ξ t' ω') - Ftilde y (ξ t' ω') | ℱ (t - 1)] ω =
        (P[fun ω' ↦ Ftilde x (ξ t' ω') | ℱ (t - 1)]) ω -
          (P[fun ω' ↦ Ftilde y (ξ t' ω') | ℱ (t - 1)]) ω := hsub
    exact h1.symm.trans hcd
  have hrew : F x - (P[fun ω' ↦ Ftilde x (ξ t' ω') | ℱ (t - 1)]) ω - F y +
      (P[fun ω' ↦ Ftilde y (ξ t' ω') | ℱ (t - 1)]) ω =
      (F x - F y) - ((P[fun ω' ↦ Ftilde x (ξ t' ω') | ℱ (t - 1)]) ω -
        (P[fun ω' ↦ Ftilde y (ξ t' ω') | ℱ (t - 1)]) ω) := by abel
  rw [hrew, hF_diff x hx y hy, hsub']
  have htv_bound := norm_integral_sub_integral_le_mul_tvDist π
    (@ProbabilityTheory.condDistrib Ω Ω Ξ _ _ _ m₀ (ℱ (t - 1)) (ξ t') id P _ ω)
    hg_sm (fun z ↦ hFtilde_lip x y z)
  have htv2 : MeasureTheory.tvDist π
      (@ProbabilityTheory.condDistrib Ω Ω Ξ _ _ _ m₀ (ℱ (t - 1)) (ξ t') id P _ ω) ≤
      2 * C_TV * ρ_TV ^ (t' - t) := by linarith
  calc ‖∫ z, (Ftilde x z - Ftilde y z) ∂π -
        ∫ z, (Ftilde x z - Ftilde y z) ∂(@ProbabilityTheory.condDistrib Ω Ω Ξ
          _ _ _ m₀ (ℱ (t - 1)) (ξ t') id P _ ω)‖
      ≤ (L1Tilde * ‖x - y‖) * MeasureTheory.tvDist π
          (@ProbabilityTheory.condDistrib Ω Ω Ξ _ _ _ m₀ (ℱ (t - 1)) (ξ t') id P _ ω) :=
        htv_bound
    _ ≤ (L1Tilde * ‖x - y‖) * (2 * C_TV * ρ_TV ^ (t' - t)) :=
        mul_le_mul_of_nonneg_left htv2 (mul_nonneg hL1_nn (norm_nonneg _))
    _ = 2 * L1Tilde * C_TV * ρ_TV ^ (t' - t) * ‖x - y‖ := by ring

/-- Instantiation of `HasTVMixing` on the canonical path-space Markov chain law
`TauCeti.Probability.markovChainLaw π K` with natural filtration `Filtration.piLE`: if the
`(k + 1)`-step transition kernel satisfies `(1 / 2) * tvDist π ((K ^ (k + 1)) z) ≤ C_TV * ρ_TV ^ k`
for all `z : Ξ` and `k : ℕ`, then the canonical Markov chain satisfies `HasTVMixing`. -/
theorem hasTVMixing_markovChainLaw {Ξ : Type*} [MeasurableSpace Ξ] [StandardBorelSpace Ξ]
    [Nonempty Ξ] (π : Measure Ξ) [IsProbabilityMeasure π] (K : Kernel Ξ Ξ) [IsMarkovKernel K]
    {C_TV ρ_TV : ℝ}
    (hK_tv : ∀ (k : ℕ) (z : Ξ),
      (1 / 2 : ℝ) * MeasureTheory.tvDist π ((K ^ (k + 1) : Kernel Ξ Ξ) z) ≤ C_TV * ρ_TV ^ k) :
    HasTVMixing (TauCeti.Probability.markovChainLaw π K)
      (Filtration.piLE (X := fun _ : ℕ ↦ Ξ)) π (fun n (x : ℕ → Ξ) ↦ x n) C_TV ρ_TV := by
  intro t t' ht htt'
  set P := TauCeti.Probability.markovChainLaw π K
  set n := t - 1
  set m := t' - t + 1
  have htm : t' = n + m := by omega
  let mN : MeasurableSpace (ℕ → Ξ) := Filtration.piLE (X := fun _ : ℕ ↦ Ξ) n
  let κ_path : @Kernel (ℕ → Ξ) Ξ mN _ :=
    (K ^ m : Kernel Ξ Ξ).comap (fun x : ℕ → Ξ ↦ x n)
      (Filtration.adapted_piLE (X := fun _ : ℕ ↦ Ξ) n)
  have hmN_le : mN ≤ MeasurableSpace.pi := (Filtration.piLE (X := fun _ : ℕ ↦ Ξ)).le n
  have hid_meas : @Measurable (ℕ → Ξ) (ℕ → Ξ) MeasurableSpace.pi mN id := measurable_id'' hmN_le
  have hprod_meas : @Measurable (ℕ → Ξ) ((ℕ → Ξ) × Ξ) MeasurableSpace.pi (mN.prod inferInstance)
      (fun x ↦ (x, x t')) :=
    @Measurable.prodMk (ℕ → Ξ) MeasurableSpace.pi (ℕ → Ξ) Ξ mN inferInstance id (fun x ↦ x t')
      hid_meas (measurable_pi_apply t')
  have hcomp_eq :
      @Measure.map (ℕ → Ξ) ((ℕ → Ξ) × Ξ) MeasurableSpace.pi (mN.prod inferInstance)
        (fun x ↦ (x, x t')) P =
      (@Measure.map (ℕ → Ξ) (ℕ → Ξ) MeasurableSpace.pi mN id P) ⊗ₘ κ_path := by
    refine @Measure.ext_prod (ℕ → Ξ) Ξ mN inferInstance
      (@Measure.map (ℕ → Ξ) ((ℕ → Ξ) × Ξ) MeasurableSpace.pi (mN.prod inferInstance)
        (fun x ↦ (x, x t')) P)
      ((@Measure.map (ℕ → Ξ) (ℕ → Ξ) MeasurableSpace.pi mN id P) ⊗ₘ κ_path) ?_ ?_
    · exact @Measure.isFiniteMeasure_map (ℕ → Ξ) ((ℕ → Ξ) × Ξ) (mN.prod inferInstance)
        MeasurableSpace.pi P inferInstance (fun x ↦ (x, x t'))
    intro A B hA hB
    have hpre_eq : mN = MeasurableSpace.comap (fun x (i : Fin (n + 1)) ↦ x i.1) inferInstance :=
      Filtration.piLE_eq_comap_prefix n
    have hA_comap : MeasurableSet[MeasurableSpace.comap (fun x (i : Fin (n + 1)) ↦ x i.1)
        inferInstance] A := hpre_eq ▸ hA
    obtain ⟨A₀, hA₀, rfl⟩ := hA_comap
    rw [@Measure.map_apply (ℕ → Ξ) ((ℕ → Ξ) × Ξ) MeasurableSpace.pi (mN.prod inferInstance) P _
        hprod_meas _ (@MeasurableSet.prod (ℕ → Ξ) Ξ mN _ _ _ hA hB)]
    rw [@Measure.compProd_apply_prod (ℕ → Ξ) Ξ mN _ _ _ _ _ _ _ hA hB]
    have hpreimage : (fun x : ℕ → Ξ ↦ (x, x t')) ⁻¹'
        (((fun x (i : Fin (n + 1)) ↦ x i.1) ⁻¹' A₀) ×ˢ B) =
        ((fun x (i : Fin (n + 1)) ↦ x i.1) ⁻¹' A₀) ∩ ((fun x ↦ x t') ⁻¹' B) := by
      ext x; simp
    rw [hpreimage]
    have hshift_pre : (fun x : ℕ → Ξ ↦ x t') ⁻¹' B =
        (TauCeti.Probability.shift Ξ)^[n] ⁻¹' ((fun y : ℕ → Ξ ↦ y m) ⁻¹' B) := by
      ext x; simp [TauCeti.Probability.shift_iterate_apply, htm, add_comm]
    have hlhs : P (((fun x (i : Fin (n + 1)) ↦ x i.1) ⁻¹' A₀) ∩ ((fun x ↦ x t') ⁻¹' B)) =
        ∫⁻ x in (fun x (i : Fin (n + 1)) ↦ x i.1) ⁻¹' A₀, (K ^ m : Kernel Ξ Ξ) (x n) B ∂P := by
      rw [Set.inter_comm, ← Measure.restrict_apply ((measurable_pi_apply t') hB),
        hshift_pre,
        ← Measure.map_apply (TauCeti.Probability.measurable_shift_iterate n)
          ((measurable_pi_apply m) hB),
        Measure.markovChainLaw_restrict_map_shift_iterate π K n hA₀,
        ← Measure.map_apply (measurable_pi_apply m) hB,
        Measure.markovChainLaw_map_eval,
        Measure.bind_apply hB (Kernel.aemeasurable _),
        @lintegral_map (ℕ → Ξ) Ξ MeasurableSpace.pi _ (P.restrict _) _ _
          (Kernel.measurable_coe _ hB) (measurable_pi_apply n)]
    rw [hlhs]
    have hrhs : ∫⁻ x in (fun x (i : Fin (n + 1)) ↦ x i.1) ⁻¹' A₀, κ_path x B
        ∂(@Measure.map (ℕ → Ξ) (ℕ → Ξ) MeasurableSpace.pi mN id P) =
        ∫⁻ x in (fun x (i : Fin (n + 1)) ↦ x i.1) ⁻¹' A₀, (K ^ m : Kernel Ξ Ξ) (x n) B ∂P := by
      have h1 := @setLIntegral_map (ℕ → Ξ) (ℕ → Ξ) MeasurableSpace.pi mN P
        (fun x ↦ κ_path x B) id _ hA (Kernel.measurable_coe κ_path hB) hid_meas
      simpa only [Set.preimage_id_eq, id_eq, κ_path, Kernel.comap_apply] using h1
    exact hrhs.symm
  have hcd_ae : ∀ᵐ x ∂(@Measure.map (ℕ → Ξ) (ℕ → Ξ) MeasurableSpace.pi mN id P),
      @ProbabilityTheory.condDistrib (ℕ → Ξ) (ℕ → Ξ) Ξ _ _ _ MeasurableSpace.pi mN
        (fun x ↦ x t') id P _ x = κ_path x :=
    @ProbabilityTheory.condDistrib_ae_eq_of_measure_eq_compProd (ℕ → Ξ) (ℕ → Ξ) Ξ _ _ _
      MeasurableSpace.pi P _ id (fun x ↦ x t') mN hid_meas.aemeasurable
      (measurable_pi_apply t').aemeasurable κ_path inferInstance hcomp_eq
  have hcd_P : ∀ᵐ x ∂P,
      @ProbabilityTheory.condDistrib (ℕ → Ξ) (ℕ → Ξ) Ξ _ _ _ MeasurableSpace.pi mN
        (fun x ↦ x t') id P _ x = (K ^ m : Kernel Ξ Ξ) (x n) := by
    have hpull := @ae_of_ae_map (ℕ → Ξ) (ℕ → Ξ) MeasurableSpace.pi mN P id
      hid_meas.aemeasurable
      (fun x ↦ @ProbabilityTheory.condDistrib (ℕ → Ξ) (ℕ → Ξ) Ξ _ _ _ MeasurableSpace.pi mN
        (fun x ↦ x t') id P _ x = κ_path x) hcd_ae
    filter_upwards [hpull] with x hx
    simpa [κ_path, Kernel.comap_apply] using hx
  filter_upwards [hcd_P] with x hx
  rw [hx]
  exact hK_tv (t' - t) (x n)

end TVMixing

/-! ### Stochastic GLM Verification and MER Convergence (Sections 5.1 & 7.5) -/

section GLMCorollary1

/-- The stochastic GLM operator `glmStochOperator f` is uniformly `L_f * D_a ^ 2`-Lipschitz in its
state argument `x` across all covariate-bounded samples `ξ ∈ GLMSample d D_a`. -/
theorem glmStochOperator_lipschitz1 {d : ℕ} {D_a : ℝ} {f : ℝ → ℝ} {L_f : ℝ}
    (hDa : 0 ≤ D_a) (hf_lip : ∀ u v : ℝ, |f u - f v| ≤ L_f * |u - v|) :
    IsStochasticLipschitz1 (glmStochOperator (d := d) (D_a := D_a) f) (L_f * D_a ^ 2) := by
  have hL_nn : 0 ≤ L_f := nonneg_of_abs_sub_le hf_lip
  intro x₁ x₂ ξ
  rw [glmStochOperator_apply, glmStochOperator_apply, ← sub_smul]
  have hsub : (f (inner ℝ ξ.val.fst x₁) - ξ.val.snd) - (f (inner ℝ ξ.val.fst x₂) - ξ.val.snd) =
      f (inner ℝ ξ.val.fst x₁) - f (inner ℝ ξ.val.fst x₂) := by ring
  rw [hsub]
  have ha_sq : ‖ξ.val.fst‖ ^ 2 ≤ D_a ^ 2 := (sq_le_sq₀ (norm_nonneg _) hDa).mpr ξ.property
  calc ‖(f (inner ℝ ξ.val.fst x₁) - f (inner ℝ ξ.val.fst x₂)) • ξ.val.fst‖
      ≤ L_f * ‖ξ.val.fst‖ ^ 2 * ‖x₁ - x₂‖ := norm_glm_diff_le hf_lip ξ.val.fst x₁ x₂
    _ ≤ L_f * D_a ^ 2 * ‖x₁ - x₂‖ := by gcongr

private lemma norm_add_three_sq_le {E : Type*} [SeminormedAddCommGroup E] (u v w : E) :
    ‖u + v + w‖ ^ 2 ≤ 3 * ‖u‖ ^ 2 + 3 * ‖v‖ ^ 2 + 3 * ‖w‖ ^ 2 := by
  have htri : ‖u + v + w‖ ≤ ‖u‖ + ‖v‖ + ‖w‖ :=
    (norm_add_le (u + v) w).trans (add_le_add_left (norm_add_le u v) _)
  have hsq : ‖u + v + w‖ ^ 2 ≤ (‖u‖ + ‖v‖ + ‖w‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr htri
  nlinarith [sq_nonneg (‖u‖ - ‖v‖), sq_nonneg (‖v‖ - ‖w‖), sq_nonneg (‖w‖ - ‖u‖)]

/-- Under the GLM observation equation `y_{t'} = f ⟪a_{t'}, xStar⟫_ℝ + v_{t'}` with zero
conditional score `E[v_{t'} • a_{t'} | ℱ_{t-1}] = 0` and conditional noise second moment
`E[v_{t'}^2 ‖a_{t'}‖^2 | ℱ_{t-1}] ≤ D_a^2 σ_v^2`, `glmStochOperator f` satisfies
`HasStateDependentNoise` with `σ = Real.sqrt 6 * D_a * σ_v` (`σ ^ 2 = 6 * D_a ^ 2 * σ_v ^ 2`) and
`ζ = Real.sqrt 12 * L_f * D_a ^ 2` (`ζ ^ 2 = 12 * L_f ^ 2 * D_a ^ 4`). -/
theorem glm_hasStateDependentNoise {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {d : ℕ} {D_a L_f σ_v : ℝ} (hDa : 0 ≤ D_a)
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ m₀)
    (X : Set (EuclideanSpace ℝ (Fin d))) {f : ℝ → ℝ}
    (hf_lip : ∀ u v : ℝ, |f u - f v| ≤ L_f * |u - v|)
    (xStar : EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Ω → GLMSample d D_a) (hξ_meas : ∀ n, Measurable (ξ n))
    (v : ℕ → Ω → ℝ)
    (hmodel : ∀ n ω, (ξ n ω).val.snd = f (inner ℝ (ξ n ω).val.fst xStar) + v n ω)
    (hv_int_sq : ∀ n, Integrable (fun ω ↦ ‖v n ω • (ξ n ω).val.fst‖ ^ 2) P)
    (hv_zero_mean : ∀ t t' : ℕ, 1 ≤ t → t ≤ t' →
      P[fun ω ↦ v t' ω • (ξ t' ω).val.fst | ℱ (t - 1)] =ᵐ[P] 0)
    (hv_var : ∀ t t' : ℕ, 1 ≤ t → t ≤ t' →
      ∀ᵐ ω ∂P,
        (P[fun ω' ↦ ‖v t' ω' • (ξ t' ω').val.fst‖ ^ 2 | ℱ (t - 1)]) ω ≤
          D_a ^ 2 * σ_v ^ 2) :
    HasStateDependentNoise P ℱ X (glmStochOperator (d := d) (D_a := D_a) f) ξ xStar
      (Real.sqrt 6 * D_a * σ_v) (Real.sqrt 12 * L_f * D_a ^ 2) := by
  have hL_nn : 0 ≤ L_f := nonneg_of_abs_sub_le hf_lip
  have hFtilde_lip := glmStochOperator_lipschitz1 (d := d) (D_a := D_a) hDa hf_lip
  have hFtilde_meas := measurable_uncurry_glmStochOperator (d := d) (D_a := D_a) hf_lip
  intro x _ t t' ht htt'
  have hm : ℱ (t - 1) ≤ m₀ := ℱ.le (t - 1)
  let g : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    (f (inner ℝ (ξ t' ω).val.fst x) - f (inner ℝ (ξ t' ω).val.fst xStar)) • (ξ t' ω).val.fst
  let noise : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ -(v t' ω • (ξ t' ω).val.fst)
  have hsplit : ∀ ω, glmStochOperator f x (ξ t' ω) = g ω + noise ω := fun ω ↦ by
    simp only [glmStochOperator_apply, g, noise, hmodel t' ω]
    rw [← neg_smul, ← add_smul]; congr 1; ring
  have hstar_eq : ∀ ω, glmStochOperator f xStar (ξ t' ω) = noise ω := fun ω ↦ by
    simp only [glmStochOperator_apply, noise, hmodel t' ω]
    rw [← neg_smul]; congr 1; ring
  have hg_bound : ∀ ω, ‖g ω‖ ≤ L_f * D_a ^ 2 * ‖x - xStar‖ := fun ω ↦ by
    have h1 := hFtilde_lip x xStar (ξ t' ω)
    have heq : glmStochOperator f x (ξ t' ω) - glmStochOperator f xStar (ξ t' ω) = g ω := by
      rw [hsplit ω, hstar_eq ω]; abel
    rwa [heq] at h1
  have hg_sm : StronglyMeasurable[m₀] g := by
    have h1 : StronglyMeasurable[m₀] (fun ω ↦ glmStochOperator f x (ξ t' ω)) :=
      (hFtilde_meas.comp (measurable_const.prodMk (hξ_meas t'))).stronglyMeasurable
    have h2 : StronglyMeasurable[m₀] (fun ω ↦ glmStochOperator f xStar (ξ t' ω)) :=
      (hFtilde_meas.comp (measurable_const.prodMk (hξ_meas t'))).stronglyMeasurable
    have heq : g = fun ω ↦ glmStochOperator f x (ξ t' ω) - glmStochOperator f xStar (ξ t' ω) := by
      funext ω; rw [hsplit ω, hstar_eq ω]; abel
    rw [heq]; exact h1.sub h2
  have hg_int : Integrable g P :=
    (integrable_const (L_f * D_a ^ 2 * ‖x - xStar‖)).mono' hg_sm.aestronglyMeasurable
      (.of_forall hg_bound)
  have hg_sq_int : Integrable (fun ω ↦ ‖g ω‖ ^ 2) P :=
    (integrable_const ((L_f * D_a ^ 2 * ‖x - xStar‖) ^ 2)).mono'
      (hg_sm.norm.pow 2).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (hg_bound ω))
  have hnoise_sm : StronglyMeasurable[m₀] noise := by
    have heq : noise = fun ω ↦ glmStochOperator f xStar (ξ t' ω) := funext fun ω ↦ (hstar_eq ω).symm
    rw [heq]; exact (hFtilde_meas.comp (measurable_const.prodMk (hξ_meas t'))).stronglyMeasurable
  have hnoise_sq_int : Integrable (fun ω ↦ ‖noise ω‖ ^ 2) P := by
    simpa only [noise, norm_neg] using hv_int_sq t'
  have hnoise_memLp : MemLp noise 2 P :=
    (memLp_two_iff_integrable_sq_norm hnoise_sm.aestronglyMeasurable).mpr hnoise_sq_int
  have hnoise_int : Integrable noise P := hnoise_memLp.integrable one_le_two
  have hce_noise : P[noise | ℱ (t - 1)] =ᵐ[P] 0 := by
    have hnoise_eq : noise = -(fun ω ↦ v t' ω • (ξ t' ω).val.fst) := rfl
    have hneg := condExp_neg (fun ω ↦ v t' ω • (ξ t' ω).val.fst) (ℱ (t - 1)) (μ := P)
    filter_upwards [hneg, hv_zero_mean t t' ht htt'] with ω h1 h2
    simp only [Pi.neg_apply, Pi.zero_apply] at h1 h2 ⊢
    rw [hnoise_eq, h1, h2, neg_zero]
  have hce_full : P[fun ω ↦ glmStochOperator f x (ξ t' ω) | ℱ (t - 1)] =ᵐ[P] P[g | ℱ (t - 1)] := by
    have hfun : (fun ω ↦ glmStochOperator f x (ξ t' ω)) = g + noise := funext hsplit
    rw [hfun]
    filter_upwards [condExp_add hg_int hnoise_int (ℱ (t - 1)), hce_noise] with ω hadd h0
    simp only [Pi.add_apply, Pi.zero_apply] at hadd h0 ⊢
    rw [hadd, h0, add_zero]
  have hce_g_bound : ∀ᵐ ω ∂P, ‖(P[g | ℱ (t - 1)]) ω‖ ≤ L_f * D_a ^ 2 * ‖x - xStar‖ := by
    have hmono := condExp_mono (m := ℱ (t - 1)) hg_int.norm
      (integrable_const (L_f * D_a ^ 2 * ‖x - xStar‖)) (.of_forall hg_bound)
    have hconst : P[fun _ : Ω ↦ L_f * D_a ^ 2 * ‖x - xStar‖ | ℱ (t - 1)] =
        fun _ ↦ L_f * D_a ^ 2 * ‖x - xStar‖ := condExp_const hm _
    filter_upwards [_root_.norm_condExp_le (m := ℱ (t - 1)) (μ := P) g, hmono] with ω h1 h2
    exact h1.trans (h2.trans_eq (congrFun hconst ω))
  have hpt_le :
      (fun ω ↦ ‖glmStochOperator f x (ξ t' ω) -
        (P[fun ω'' ↦ glmStochOperator f x (ξ t' ω'') | ℱ (t - 1)]) ω‖ ^ 2) ≤ᵐ[P]
      (fun ω ↦ 6 * (L_f * D_a ^ 2 * ‖x - xStar‖) ^ 2 + 3 * ‖noise ω‖ ^ 2) := by
    filter_upwards [hce_full, hce_g_bound] with ω hcf hcg
    rw [hsplit ω, hcf, sub_eq_add_neg]
    have h3 := norm_add_three_sq_le (g ω) (noise ω) (-(P[g | ℱ (t - 1)]) ω)
    have hnn_neg : ‖-(P[g | ℱ (t - 1)]) ω‖ ^ 2 = ‖(P[g | ℱ (t - 1)]) ω‖ ^ 2 := by rw [norm_neg]
    have hg_sq : ‖g ω‖ ^ 2 ≤ (L_f * D_a ^ 2 * ‖x - xStar‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (hg_bound ω)
    have hcg_sq : ‖(P[g | ℱ (t - 1)]) ω‖ ^ 2 ≤ (L_f * D_a ^ 2 * ‖x - xStar‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hcg
    linarith
  have hfull_memLp : MemLp (fun ω ↦ glmStochOperator f x (ξ t' ω)) 2 P := by
    rw [show (fun ω ↦ glmStochOperator f x (ξ t' ω)) = fun ω ↦ g ω + noise ω from funext hsplit]
    exact ((memLp_two_iff_integrable_sq_norm hg_sm.aestronglyMeasurable).mpr hg_sq_int).add
      hnoise_memLp
  have hce_memLp : MemLp (P[fun ω'' ↦ glmStochOperator f x (ξ t' ω'') | ℱ (t - 1)]) 2 P :=
    hfull_memLp.condExp one_le_two
  have hlhs_int : Integrable (fun ω ↦ ‖glmStochOperator f x (ξ t' ω) -
      (P[fun ω'' ↦ glmStochOperator f x (ξ t' ω'') | ℱ (t - 1)]) ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm
      (hfull_memLp.aestronglyMeasurable.sub hce_memLp.aestronglyMeasurable)).mp
      (hfull_memLp.sub hce_memLp)
  have hrhs_int : Integrable
      (fun ω ↦ 6 * (L_f * D_a ^ 2 * ‖x - xStar‖) ^ 2 + 3 * ‖noise ω‖ ^ 2) P :=
    (integrable_const _).add (hnoise_sq_int.const_mul 3)
  have hmono_ce := condExp_mono (m := ℱ (t - 1)) hlhs_int hrhs_int hpt_le
  have hce_rhs : P[fun ω ↦ 6 * (L_f * D_a ^ 2 * ‖x - xStar‖) ^ 2 + 3 * ‖noise ω‖ ^ 2 |
      ℱ (t - 1)] =ᵐ[P]
      fun ω ↦ 6 * (L_f * D_a ^ 2 * ‖x - xStar‖) ^ 2 +
        3 * (P[fun ω' ↦ ‖v t' ω' • (ξ t' ω').val.fst‖ ^ 2 | ℱ (t - 1)]) ω := by
    refine (condExp_add (integrable_const _) (hnoise_sq_int.const_mul 3) (ℱ (t - 1))).trans ?_
    rw [condExp_const hm]
    have heq : (fun ω ↦ 3 * ‖noise ω‖ ^ 2) =
        (3 : ℝ) • (fun ω ↦ ‖v t' ω • (ξ t' ω).val.fst‖ ^ 2) := by
      funext ω; simp only [noise, norm_neg, Pi.smul_apply, smul_eq_mul]
    have hsm : P[fun ω ↦ 3 * ‖noise ω‖ ^ 2 | ℱ (t - 1)] =ᵐ[P]
        fun ω ↦ 3 * (P[fun ω' ↦ ‖v t' ω' • (ξ t' ω').val.fst‖ ^ 2 | ℱ (t - 1)]) ω := by
      rw [heq]; exact condExp_smul (3 : ℝ) (fun ω ↦ ‖v t' ω • (ξ t' ω).val.fst‖ ^ 2) (ℱ (t - 1))
    exact EventuallyEq.rfl.add hsm
  filter_upwards [hmono_ce, hce_rhs, hv_var t t' ht htt'] with ω h1 h2 h3
  have h12 : (P[fun ω' ↦ ‖glmStochOperator f x (ξ t' ω') -
      (P[fun ω'' ↦ glmStochOperator f x (ξ t' ω'') | ℱ (t - 1)]) ω'‖ ^ 2 | ℱ (t - 1)]) ω ≤
      6 * (L_f * D_a ^ 2 * ‖x - xStar‖) ^ 2 + 3 * (D_a ^ 2 * σ_v ^ 2) := by
    have h1' := h1.trans_eq h2; linarith
  have hsig_sq : (Real.sqrt 6 * D_a * σ_v) ^ 2 / 2 = 3 * (D_a ^ 2 * σ_v ^ 2) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
  have hzeta_sq : (Real.sqrt 12 * L_f * D_a ^ 2) ^ 2 / 2 * ‖x - xStar‖ ^ 2 =
      6 * (L_f * D_a ^ 2 * ‖x - xStar‖) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
  linarith

/-- Helper lemma: if `v_{t'}` has mean `0` and second moment `≤ σ_v ^ 2` and is independent of
`ℱ (t - 1) ⊔ MeasurableSpace.comap (fun ω ↦ (ξ t' ω).val.fst) inferInstance`, then the two
conditional noise moments required by `glm_hasStateDependentNoise` hold automatically. -/
theorem glm_noise_condMoments_of_indep {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {d : ℕ} {D_a σ_v : ℝ} (hDa : 0 ≤ D_a)
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ m₀)
    (ξ : ℕ → Ω → GLMSample d D_a) (hξ_meas : ∀ n, Measurable (ξ n))
    (v : ℕ → Ω → ℝ) (hv_meas : ∀ n, Measurable (v n))
    (hv_int_sq : ∀ n, Integrable (fun ω ↦ (v n ω) ^ 2) P)
    (hv_mean : ∀ n, ∫ ω, v n ω ∂P = 0)
    (hv_second : ∀ n, ∫ ω, (v n ω) ^ 2 ∂P ≤ σ_v ^ 2)
    (hv_indep : ∀ t t' : ℕ, 1 ≤ t → t ≤ t' →
      Indep (MeasurableSpace.comap (v t') inferInstance)
        (ℱ (t - 1) ⊔ MeasurableSpace.comap (fun ω ↦ (ξ t' ω).val.fst) inferInstance) P) :
    (∀ n, Integrable (fun ω ↦ ‖v n ω • (ξ n ω).val.fst‖ ^ 2) P) ∧
    (∀ t t' : ℕ, 1 ≤ t → t ≤ t' →
      P[fun ω ↦ v t' ω • (ξ t' ω).val.fst | ℱ (t - 1)] =ᵐ[P] 0) ∧
    (∀ t t' : ℕ, 1 ≤ t → t ≤ t' →
      ∀ᵐ ω ∂P,
        (P[fun ω' ↦ ‖v t' ω' • (ξ t' ω').val.fst‖ ^ 2 | ℱ (t - 1)]) ω ≤
          D_a ^ 2 * σ_v ^ 2) := by
  have hfst_meas : Measurable (fun z : GLMSample d D_a ↦ z.val.fst) :=
    ((WithLp.continuous_fst 2 (EuclideanSpace ℝ (Fin d)) ℝ).comp continuous_subtype_val).measurable
  have ha_meas : ∀ n, Measurable (fun ω ↦ (ξ n ω).val.fst) := fun n ↦
    hfst_meas.comp (hξ_meas n)
  have hsq_int : ∀ n, Integrable (fun ω ↦ ‖v n ω • (ξ n ω).val.fst‖ ^ 2) P := fun n ↦ by
    refine ((hv_int_sq n).const_mul (D_a ^ 2)).mono'
      ((((hv_meas n).stronglyMeasurable.smul
        (ha_meas n).stronglyMeasurable).norm).pow 2).aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have ha_sq : ‖(ξ n ω).val.fst‖ ^ 2 ≤ D_a ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) hDa).mpr (ξ n ω).property
    calc (v n ω) ^ 2 * ‖(ξ n ω).val.fst‖ ^ 2
        ≤ (v n ω) ^ 2 * D_a ^ 2 := mul_le_mul_of_nonneg_left ha_sq (sq_nonneg _)
      _ = D_a ^ 2 * (v n ω) ^ 2 := mul_comm _ _
  refine ⟨hsq_int, ?_, ?_⟩ <;> intro t t' ht htt'
  · let m1 : MeasurableSpace Ω := MeasurableSpace.comap (v t') inferInstance
    let m2 : MeasurableSpace Ω :=
      ℱ (t - 1) ⊔ MeasurableSpace.comap (fun ω ↦ (ξ t' ω).val.fst) inferInstance
    have hm1 : m1 ≤ m₀ := (hv_meas t').comap_le
    have hm2 : m2 ≤ m₀ := sup_le (ℱ.le (t - 1)) (ha_meas t').comap_le
    have hv_sm1 : StronglyMeasurable[m1] (v t') := (comap_measurable (v t')).stronglyMeasurable
    have ha_sm2 : StronglyMeasurable[m2] (fun ω ↦ (ξ t' ω).val.fst) :=
      (comap_measurable (fun ω ↦ (ξ t' ω).val.fst)).stronglyMeasurable.mono le_sup_right
    have hv_int : Integrable (v t') P :=
      ((memLp_two_iff_integrable_sq_norm (hv_meas t').aestronglyMeasurable).mpr
        (by simpa only [Real.norm_eq_abs, sq_abs] using hv_int_sq t')).integrable one_le_two
    have hva_int : Integrable (fun ω ↦ v t' ω • (ξ t' ω).val.fst) P :=
      ((memLp_two_iff_integrable_sq_norm
        ((hv_meas t').stronglyMeasurable.smul
          (ha_meas t').stronglyMeasurable).aestronglyMeasurable).mpr
        (hsq_int t')).integrable one_le_two
    have hce_v : P[v t' | m2] =ᵐ[P] fun _ ↦ 0 := by
      simpa only [hv_mean t'] using condExp_indep_eq hm1 hm2 hv_sm1 (hv_indep t t' ht htt')
    have hpull : P[fun ω ↦ v t' ω • (ξ t' ω).val.fst | m2] =ᵐ[P]
        fun ω ↦ (P[v t' | m2] ω) • (ξ t' ω).val.fst :=
      condExp_smul_of_aestronglyMeasurable_right hv_int hva_int ha_sm2.aestronglyMeasurable
    have hce_m2 : P[fun ω ↦ v t' ω • (ξ t' ω).val.fst | m2] =ᵐ[P] 0 := by
      filter_upwards [hpull, hce_v] with ω h1 h2
      simp only [Pi.zero_apply] at h1 h2 ⊢
      exact h1.trans (by rw [h2, zero_smul])
    have htw := condExp_condExp_of_le (μ := P)
      (f := fun ω ↦ v t' ω • (ξ t' ω).val.fst) (le_sup_left : ℱ (t - 1) ≤ m2) hm2
    have hzero : P[(0 : Ω → EuclideanSpace ℝ (Fin d)) | ℱ (t - 1)] = 0 := condExp_zero
    exact htw.symm.trans ((condExp_congr_ae hce_m2).trans (EventuallyEq.of_eq hzero))
  · let m1 : MeasurableSpace Ω := MeasurableSpace.comap (v t') inferInstance
    let m2 : MeasurableSpace Ω :=
      ℱ (t - 1) ⊔ MeasurableSpace.comap (fun ω ↦ (ξ t' ω).val.fst) inferInstance
    have hm1 : m1 ≤ m₀ := (hv_meas t').comap_le
    have hm2 : m2 ≤ m₀ := sup_le (ℱ.le (t - 1)) (ha_meas t').comap_le
    have ha_le : MeasurableSpace.comap (fun ω ↦ (ξ t' ω).val.fst) inferInstance ≤ m2 :=
      le_sup_right
    have hv2_sm1 : StronglyMeasurable[m1] (fun ω ↦ (v t' ω) ^ 2) :=
      ((comap_measurable (v t')).pow_const 2).stronglyMeasurable
    have hce_v2 := condExp_indep_eq hm1 hm2 hv2_sm1 (hv_indep t t' ht htt')
    have ha_sm2 : StronglyMeasurable[m2] (fun ω ↦ (ξ t' ω).val.fst) :=
      (comap_measurable (fun ω ↦ (ξ t' ω).val.fst)).stronglyMeasurable.mono ha_le
    have ha2_sm2 : StronglyMeasurable[m2] (fun ω ↦ ‖(ξ t' ω).val.fst‖ ^ 2) :=
      (ha_sm2.norm).pow 2
    have hrew : (fun ω ↦ ‖v t' ω • (ξ t' ω).val.fst‖ ^ 2) =
        (fun ω ↦ (v t' ω) ^ 2) * (fun ω ↦ ‖(ξ t' ω).val.fst‖ ^ 2) := by
      funext ω; simp only [Pi.mul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hpull : P[fun ω ↦ ‖v t' ω • (ξ t' ω).val.fst‖ ^ 2 | m2] =ᵐ[P]
        fun ω ↦ (P[fun ω' ↦ (v t' ω') ^ 2 | m2] ω) * ‖(ξ t' ω).val.fst‖ ^ 2 := by
      rw [hrew]
      exact condExp_mul_of_stronglyMeasurable_right ha2_sm2 (hrew ▸ hsq_int t') (hv_int_sq t')
    have hce_m2_le : P[fun ω ↦ ‖v t' ω • (ξ t' ω).val.fst‖ ^ 2 | m2] ≤ᵐ[P]
        fun _ ↦ D_a ^ 2 * σ_v ^ 2 := by
      filter_upwards [hpull, hce_v2] with ω h1 h2
      rw [h1, h2]
      have ha_sq : ‖(ξ t' ω).val.fst‖ ^ 2 ≤ D_a ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) hDa).mpr (ξ t' ω).property
      calc (∫ ω', (v t' ω') ^ 2 ∂P) * ‖(ξ t' ω).val.fst‖ ^ 2
          ≤ σ_v ^ 2 * D_a ^ 2 := mul_le_mul (hv_second t') ha_sq (sq_nonneg _) (sq_nonneg _)
        _ = D_a ^ 2 * σ_v ^ 2 := mul_comm _ _
    have hmono := condExp_mono (m := ℱ (t - 1)) integrable_condExp (integrable_const _) hce_m2_le
    have hconst : P[fun _ : Ω ↦ D_a ^ 2 * σ_v ^ 2 | ℱ (t - 1)] = fun _ ↦ D_a ^ 2 * σ_v ^ 2 :=
      condExp_const (ℱ.le (t - 1)) _
    have htw := condExp_condExp_of_le (μ := P)
      (f := fun ω ↦ ‖v t' ω • (ξ t' ω).val.fst‖ ^ 2) (le_sup_left : ℱ (t - 1) ≤ m2) hm2
    filter_upwards [htw, hmono] with ω htw' hle
    exact htw'.symm.trans_le (hle.trans_eq (congrFun hconst ω))

/-- Convenience corollary of `glm_hasStateDependentNoise` and `glm_noise_condMoments_of_indep`:
independent zero-mean noise with variance at most `σ_v ^ 2` directly yields
`HasStateDependentNoise`. -/
theorem glm_hasStateDependentNoise_of_indep {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {d : ℕ} {D_a L_f σ_v : ℝ} (hDa : 0 ≤ D_a)
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ m₀)
    (X : Set (EuclideanSpace ℝ (Fin d))) {f : ℝ → ℝ}
    (hf_lip : ∀ u v : ℝ, |f u - f v| ≤ L_f * |u - v|)
    (xStar : EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Ω → GLMSample d D_a) (hξ_meas : ∀ n, Measurable (ξ n))
    (v : ℕ → Ω → ℝ) (hv_meas : ∀ n, Measurable (v n))
    (hmodel : ∀ n ω, (ξ n ω).val.snd = f (inner ℝ (ξ n ω).val.fst xStar) + v n ω)
    (hv_int_sq : ∀ n, Integrable (fun ω ↦ (v n ω) ^ 2) P)
    (hv_mean : ∀ n, ∫ ω, v n ω ∂P = 0)
    (hv_second : ∀ n, ∫ ω, (v n ω) ^ 2 ∂P ≤ σ_v ^ 2)
    (hv_indep : ∀ t t' : ℕ, 1 ≤ t → t ≤ t' →
      Indep (MeasurableSpace.comap (v t') inferInstance)
        (ℱ (t - 1) ⊔ MeasurableSpace.comap (fun ω ↦ (ξ t' ω).val.fst) inferInstance) P) :
    HasStateDependentNoise P ℱ X (glmStochOperator (d := d) (D_a := D_a) f) ξ xStar
      (Real.sqrt 6 * D_a * σ_v) (Real.sqrt 12 * L_f * D_a ^ 2) := by
  obtain ⟨h1, h2, h3⟩ := glm_noise_condMoments_of_indep hDa P ℱ ξ hξ_meas v hv_meas
    hv_int_sq hv_mean hv_second hv_indep
  exact glm_hasStateDependentNoise hDa P ℱ X hf_lip xStar ξ hξ_meas v hmodel h1 h2 h3

/-- Since `F xStar = 0` and `E[glmStochOperator f xStar (ξ t') | ℱ (t - 1)] = 0` under zero
conditional noise mean, `HasOptimalBiasDecay` holds with `CM = 0` for any rate `ρ`. -/
theorem glm_hasOptimalBiasDecay {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {d : ℕ} {D_a : ℝ} (P : Measure Ω) (ℱ : Filtration ℕ m₀)
    (π_a : Measure (EuclideanSpace ℝ (Fin d))) (f : ℝ → ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Ω → GLMSample d D_a) (v : ℕ → Ω → ℝ)
    (hmodel : ∀ n ω, (ξ n ω).val.snd = f (inner ℝ (ξ n ω).val.fst xStar) + v n ω)
    (hv_zero_mean : ∀ t t' : ℕ, 1 ≤ t → t ≤ t' →
      P[fun ω ↦ v t' ω • (ξ t' ω).val.fst | ℱ (t - 1)] =ᵐ[P] 0)
    (ρ : ℝ) :
    HasOptimalBiasDecay P ℱ (glmOperator π_a f xStar)
      (glmStochOperator (d := d) (D_a := D_a) f) ξ xStar 0 ρ := by
  intro t t' ht htt'
  have hstar_eq : (fun ω ↦ glmStochOperator f xStar (ξ t' ω)) =
      -(fun ω ↦ v t' ω • (ξ t' ω).val.fst) := by
    funext ω
    simp only [glmStochOperator_apply, hmodel t' ω, Pi.neg_apply]
    rw [← neg_smul]; congr 1; ring
  have hce : P[fun ω ↦ glmStochOperator f xStar (ξ t' ω) | ℱ (t - 1)] =ᵐ[P] 0 := by
    rw [hstar_eq]
    filter_upwards [condExp_neg (fun ω ↦ v t' ω • (ξ t' ω).val.fst) (ℱ (t - 1)),
      hv_zero_mean t t' ht htt'] with ω h1 h2
    simp only [Pi.neg_apply, Pi.zero_apply] at h1 h2 ⊢
    rw [h1, h2, neg_zero]
  filter_upwards [hce] with ω hω
  simp only [Pi.zero_apply] at hω
  have hF0 : glmOperator π_a f xStar xStar = 0 := by simp [glmOperator_apply]
  rw [hF0, hω, sub_zero, norm_zero, zero_mul]

private lemma glmOperator_sub_eq_integral_stoch {d : ℕ} {D_a : ℝ} (hDa : 0 ≤ D_a)
    {π : Measure (GLMSample d D_a)} [IsProbabilityMeasure π]
    {π_a : Measure (EuclideanSpace ℝ (Fin d))}
    (hπ_marg : π.map (fun z : GLMSample d D_a ↦ z.val.fst) = π_a)
    {f : ℝ → ℝ} {L_f : ℝ} (hf_lip : ∀ u v : ℝ, |f u - f v| ≤ L_f * |u - v|)
    (xStar x y : EuclideanSpace ℝ (Fin d)) :
    glmOperator π_a f xStar x - glmOperator π_a f xStar y =
      ∫ z, (glmStochOperator f x z - glmStochOperator f y z) ∂π := by
  have hmap_cont : Continuous (fun z : GLMSample d D_a ↦ z.val.fst) :=
    (WithLp.continuous_fst 2 (EuclideanSpace ℝ (Fin d)) ℝ).comp continuous_subtype_val
  have : IsProbabilityMeasure π_a :=
    hπ_marg ▸ (Measure.isProbabilityMeasure_map_iff hmap_cont.aemeasurable).mpr inferInstance
  have ha_bdd : ∀ᵐ a ∂π_a, ‖a‖ ≤ D_a := by
    rw [← hπ_marg, ae_map_iff hmap_cont.aemeasurable
      (isClosed_le continuous_norm continuous_const).measurableSet]
    exact .of_forall fun z ↦ z.property
  have hint1 := integrable_glm_integrand (π_a := π_a) hDa hf_lip ha_bdd xStar x
  have hint2 := integrable_glm_integrand (π_a := π_a) hDa hf_lip ha_bdd xStar y
  rw [glmOperator_apply, glmOperator_apply, ← integral_sub hint1 hint2]
  have hsub_eq : (fun a ↦ (f (inner ℝ a x) - f (inner ℝ a xStar)) • a -
      (f (inner ℝ a y) - f (inner ℝ a xStar)) • a) =
      fun a ↦ (f (inner ℝ a x) - f (inner ℝ a y)) • a := by
    funext a; rw [← sub_smul]; congr 1; ring
  rw [hsub_eq, ← hπ_marg]
  have hf_cont : Continuous f := continuous_of_abs_sub_le hf_lip
  have hg_cont : Continuous (fun a : EuclideanSpace ℝ (Fin d) ↦
      (f (inner ℝ a x) - f (inner ℝ a y)) • a) :=
    ((hf_cont.comp (continuous_id.inner continuous_const)).sub
      (hf_cont.comp (continuous_id.inner continuous_const))).smul continuous_id
  rw [integral_map hmap_cont.aemeasurable hg_cont.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp only [glmStochOperator_apply, ← sub_smul]; congr 1; ring

/-- Finite-time expected squared error guarantee for Multiscale Experience Replay (MER) on a
generalized linear model with geometrically TV-mixing covariates and zero-mean conditional
noise. -/
theorem corollary_GLM_1 {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {d : ℕ} (hd : 0 < d) {D_a L_f μ_f κ σ_v C_TV ρ_TV D : ℝ}
    (hDa : 0 ≤ D_a) (hμf : 0 < μ_f) (hκ : 0 < κ) (hCTV : 0 ≤ C_TV)
    (hρ0 : 0 < ρ_TV) (hρ1 : ρ_TV < 1)
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ m₀)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    {f : ℝ → ℝ}
    (hf_lip : ∀ u v : ℝ, |f u - f v| ≤ L_f * |u - v|)
    (hf_mono : ∀ u v : ℝ, μ_f * (u - v) ^ 2 ≤ (f u - f v) * (u - v))
    (π : Measure (GLMSample d D_a)) [IsProbabilityMeasure π]
    (π_a : Measure (EuclideanSpace ℝ (Fin d)))
    (hπ_marg : π.map (fun z : GLMSample d D_a ↦ z.val.fst) = π_a)
    (hcov : ∀ u : EuclideanSpace ℝ (Fin d), κ * ‖u‖ ^ 2 ≤ ∫ a, (inner ℝ a u) ^ 2 ∂π_a)
    (xStar : EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Ω → GLMSample d D_a) (hξ_adapt : ∀ n, Measurable[ℱ n] (ξ n))
    (v : ℕ → Ω → ℝ)
    (hmodel : ∀ n ω, (ξ n ω).val.snd = f (inner ℝ (ξ n ω).val.fst xStar) + v n ω)
    (hv_int_sq : ∀ n, Integrable (fun ω ↦ ‖v n ω • (ξ n ω).val.fst‖ ^ 2) P)
    (hv_zero_mean : ∀ t t' : ℕ, 1 ≤ t → t ≤ t' →
      P[fun ω ↦ v t' ω • (ξ t' ω).val.fst | ℱ (t - 1)] =ᵐ[P] 0)
    (hv_var : ∀ t t' : ℕ, 1 ≤ t → t ≤ t' →
      ∀ᵐ ω ∂P,
        (P[fun ω' ↦ ‖v t' ω' • (ξ t' ω').val.fst‖ ^ 2 | ℱ (t - 1)]) ω ≤
          D_a ^ 2 * σ_v ^ 2)
    (hTV :
      let : StandardBorelSpace (GLMSample d D_a) := standardBorelSpace_glmSample d D_a
      let : Nonempty (GLMSample d D_a) := nonempty_glmSample hDa
      HasTVMixing P ℱ π ξ C_TV ρ_TV)
    {B k : ℕ} (hk : 1 ≤ k) (hBk : 2 ^ k ≤ B) (hdvd : 2 ^ k ∣ B)
    (xInit : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hbound : HasBoundedDomainAndInit X xStar (xInit k) D)
    (hxInit_meas : StronglyMeasurable[ℱ 0] (xInit k))
    (hC_mu : 2 * (L_f * D_a ^ 2) * C_TV = 0 ∨
      μ_f * κ ≤ 18 * (2 * (L_f * D_a ^ 2) * C_TV))
    (hQ₀ :
      let μ := μ_f * κ
      let CB := 2 * (L_f * D_a ^ 2) * C_TV
      let M := detPrefactor CB 0 μ
      let σ := Real.sqrt 6 * D_a * σ_v
      1 ≤ μ ^ 2 * M * max 1 (D ^ 2) / (3 * (6 * σ ^ 2)))
    (hB_thresh :
      let μ := μ_f * κ
      let CB := 2 * (L_f * D_a ^ 2) * C_TV
      let M := detPrefactor CB 0 μ
      let σ := Real.sqrt 6 * D_a * σ_v
      let ζ := Real.sqrt 12 * L_f * D_a ^ 2
      let Lbar := 2 * L_f * D_a ^ 2
      let p1 := logExponent μ M D σ 0 1
      let A := 32 * p1 * effectiveMixingTime CB μ ρ_TV *
        (ζ ^ 2 + 16 * Lbar ^ 2) / (3 * μ ^ 2)
      A * Real.log A ≤ (B : ℝ)) :
    let μ := μ_f * κ
    let CB := 2 * (L_f * D_a ^ 2) * C_TV
    let T_k := epochSteps k
    let τk := replayGap B k
    let τM := effectiveMixingTime CB μ ρ_TV
    let αk := alphaParam τM (τk : ℝ)
    let M := detPrefactor CB 0 μ
    let σ := Real.sqrt 6 * D_a * σ_v
    let ζ := Real.sqrt 12 * L_f * D_a ^ 2
    let Lbar := 2 * L_f * D_a ^ 2
    let pk := logExponent μ M D σ 0 k
    let η : ℕ → ℝ := fun j ↦
      merStepSize μ ζ Lbar (logExponent μ M D σ 0 j) (epochSteps j : ℝ)
    ∫ ω, ‖merIterate X (glmStochOperator (d := d) (D_a := D_a) f) B η
        (fun j ↦ xInit j ω) (fun n ↦ ξ n ω) k (T_k + 1) - xStar‖ ^ 2 ∂P ≤
      M * (1 + 3 * μ_f ^ 2 * κ ^ 2 /
          (16 * (αk + 1) * (ζ ^ 2 + 64 * L_f ^ 2 * D_a ^ 4))) ^ (-(T_k : ℝ)) *
          (D ^ 2 + 1) +
        (18 * (2 + pk * Real.log (T_k : ℝ)) / (μ_f ^ 2 * κ ^ 2 * (T_k : ℝ))) *
          ((Nat.ceil αk : ℝ) + 1) * σ ^ 2 := by
  intro μ CB T_k τk τM αk M σ ζ Lbar pk η
  let : StandardBorelSpace (GLMSample d D_a) := standardBorelSpace_glmSample d D_a
  let : Nonempty (GLMSample d D_a) := nonempty_glmSample hDa
  have hmap_cont : Continuous (fun z : GLMSample d D_a ↦ z.val.fst) :=
    (WithLp.continuous_fst 2 (EuclideanSpace ℝ (Fin d)) ℝ).comp continuous_subtype_val
  have : IsProbabilityMeasure π_a :=
    hπ_marg ▸ (Measure.isProbabilityMeasure_map_iff hmap_cont.aemeasurable).mpr inferInstance
  have ha_bdd : ∀ᵐ a ∂π_a, ‖a‖ ≤ D_a := by
    rw [← hπ_marg, ae_map_iff hmap_cont.aemeasurable
      (isClosed_le continuous_norm continuous_const).measurableSet]
    exact .of_forall fun z ↦ z.property
  have hL_nn : 0 ≤ L_f := nonneg_of_abs_sub_le hf_lip
  have hLD_nn : 0 ≤ L_f * D_a ^ 2 := by positivity
  have hμ_pos : 0 < μ := mul_pos hμf hκ
  have hμ_le_LD : μ ≤ L_f * D_a ^ 2 :=
    glm_mu_le_lipschitz hd hDa hμf.le hf_lip hf_mono ha_bdd hcov
  have hLbar_eq : combinedLipschitz (L_f * D_a ^ 2) (L_f * D_a ^ 2) = Lbar := by
    rw [combinedLipschitz_def]; dsimp [Lbar]; ring
  have hμL : μ ≤ combinedLipschitz (L_f * D_a ^ 2) (L_f * D_a ^ 2) := by
    rw [hLbar_eq]; dsimp [Lbar]; linarith
  have hF_lip := glmOperator_lipschitz (X := X) (xStar := xStar) hDa hf_lip ha_bdd
  have hF_mono := glmOperator_genStronglyMonotone hDa hμf.le hf_lip hf_mono ha_bdd hcov hbound.1
  have hFtilde_meas := measurable_uncurry_glmStochOperator (d := d) (D_a := D_a) hf_lip
  have hFtilde_lip := glmStochOperator_lipschitz1 (d := d) (D_a := D_a) hDa hf_lip
  have hξ_meas : ∀ n, Measurable (ξ n) := fun n ↦ (hξ_adapt n).mono (ℱ.le n) le_rfl
  have hVar := glm_hasStateDependentNoise hDa P ℱ X hf_lip xStar ξ hξ_meas v hmodel
    hv_int_sq hv_zero_mean hv_var
  have hopt := glm_hasOptimalBiasDecay P ℱ π_a f xStar ξ v hmodel hv_zero_mean ρ_TV
  have hFtilde_sm : ∀ x : EuclideanSpace ℝ (Fin d),
      StronglyMeasurable (glmStochOperator (d := d) (D_a := D_a) f x) := fun x ↦
    (hFtilde_meas.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable
  have hIntStarSq : ∀ n, Integrable
      (fun ω ↦ ‖glmStochOperator (d := d) (D_a := D_a) f xStar (ξ n ω)‖ ^ 2) P := fun n ↦ by
    have heq : (fun ω ↦ ‖glmStochOperator (d := d) (D_a := D_a) f xStar (ξ n ω)‖ ^ 2) =
        fun ω ↦ ‖v n ω • (ξ n ω).val.fst‖ ^ 2 := by
      funext ω; simp only [glmStochOperator_apply, hmodel n ω]
      rw [show f (inner ℝ (ξ n ω).val.fst xStar) - (f (inner ℝ (ξ n ω).val.fst xStar) + v n ω) =
        -v n ω by ring, neg_smul, norm_neg]
    rw [heq]; exact hv_int_sq n
  have hIntX : ∀ x ∈ X, ∀ n, Integrable
      (fun ω ↦ glmStochOperator (d := d) (D_a := D_a) f x (ξ n ω)) P := fun x _ n ↦ by
    have hstar_int : Integrable
        (fun ω ↦ glmStochOperator (d := d) (D_a := D_a) f xStar (ξ n ω)) P :=
      ((memLp_two_iff_integrable_sq_norm ((hFtilde_sm xStar).comp_measurable
        (hξ_meas n)).aestronglyMeasurable).mpr (hIntStarSq n)).integrable one_le_two
    refine (hstar_int.norm.add (integrable_const (L_f * D_a ^ 2 * ‖x - xStar‖))).mono'
      ((hFtilde_sm x).comp_measurable (hξ_meas n)).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    calc ‖glmStochOperator f x (ξ n ω)‖
        = ‖glmStochOperator f xStar (ξ n ω) +
            (glmStochOperator f x (ξ n ω) - glmStochOperator f xStar (ξ n ω))‖ := by
          congr 1; abel
      _ ≤ ‖glmStochOperator f xStar (ξ n ω)‖ +
            ‖glmStochOperator f x (ξ n ω) - glmStochOperator f xStar (ξ n ω)‖ := norm_add_le _ _
      _ ≤ ‖glmStochOperator f xStar (ξ n ω)‖ + L_f * D_a ^ 2 * ‖x - xStar‖ :=
          add_le_add le_rfl (hFtilde_lip x xStar (ξ n ω))
  have hdiff := hasDiffBiasDecay_of_hasTVMixing hξ_meas hFtilde_sm hFtilde_lip
    (fun x _ y _ ↦ glmOperator_sub_eq_integral_stoch hDa hπ_marg hf_lip xStar x y) hIntX hTV
  have hC_eq : combinedMixingConst 0 CB = CB := by simp [combinedMixingConst_def]
  have hF0_norm : ‖glmOperator π_a f xStar xStar‖ = 0 := by simp [glmOperator_apply]
  have hQ₀' : 1 ≤ μ ^ 2 * detPrefactor (combinedMixingConst 0 CB) 0 μ * max 1 (D ^ 2) /
      (3 * (6 * σ ^ 2 + 4 * ‖glmOperator π_a f xStar xStar‖ ^ 2)) := by
    rw [hC_eq, hF0_norm, show 6 * σ ^ 2 + 4 * (0 : ℝ) ^ 2 = 6 * σ ^ 2 by ring]; exact hQ₀
  have hmain := thm_main_error P ℱ hX_closed hX_conv hLD_nn hLD_nn hF_lip xStar hbound.1 hF_mono
    hμ_pos hμL hFtilde_meas hFtilde_lip ξ hξ_adapt hVar hopt le_rfl hρ0 hρ1 hdiff
    (by positivity) hρ0 hρ1 hIntStarSq hk hBk hdvd xInit hbound hxInit_meas
    (by rwa [hC_eq]) hQ₀' (by rw [hC_eq, hF0_norm, hLbar_eq, max_self]; exact hB_thresh)
  dsimp only at hmain; rw [hC_eq, hF0_norm, hLbar_eq, max_self] at hmain
  refine hmain.trans_eq ?_
  have h16 : 16 * Lbar ^ 2 = 64 * L_f ^ 2 * D_a ^ 4 := by dsimp [Lbar]; ring
  have hμsq : μ ^ 2 = μ_f ^ 2 * κ ^ 2 := by dsimp [μ]; ring
  have hnum : 3 * μ ^ 2 = 3 * μ_f ^ 2 * κ ^ 2 := by rw [hμsq]; ring
  have hmul : μ ^ 2 * (T_k : ℝ) = μ_f ^ 2 * κ ^ 2 * (T_k : ℝ) := by rw [hμsq]
  change M * (1 + 3 * μ ^ 2 / (16 * (αk + 1) * (ζ ^ 2 + 16 * Lbar ^ 2))) ^ (-(T_k : ℝ)) *
        (D ^ 2 + 1) +
      20 * (0 * ρ_TV ^ (τM + (τk : ℝ) - 1) / μ) * (1 + 3 / (128 * (αk + 1))) +
      3 * (2 + pk * Real.log (T_k : ℝ)) / (μ ^ 2 * (T_k : ℝ)) * ((Nat.ceil αk : ℝ) + 1) *
        (6 * σ ^ 2 + 25 * 0 ^ 2 * ρ_TV ^ (2 * (τk - 1)) + 4 * 0 ^ 2) = _
  rw [h16, hnum, hmul]; ring

end GLMCorollary1

/-! ### Sample-Argument Lipschitzness and i.i.d. Emulation (Sections 5.1 & 7.6) -/

section GLMCorollary2

/-- For any `x` with `‖x‖ ≤ D_x` and bounded link function `|f ⟪a, x⟫_ℝ| ≤ D_f` on `‖a‖ ≤ D_a`,
the doubly bounded GLM stochastic operator satisfies
`‖Ftilde x ξ₁ - Ftilde x ξ₂‖ ≤ (L_f * D_a * D_x + D_f + D_y) * ‖a₁ - a₂‖ + D_a * |y₁ - y₂|`
and the `L²`-metric Lipschitz bound with constant
`Real.sqrt 2 * max (L_f * D_a * D_x + D_f + D_y) D_a`. -/
theorem glm_lipschitz2 {d : ℕ} {D_a D_y D_x D_f L_f : ℝ}
    (hDa : 0 ≤ D_a) (hDx : 0 ≤ D_x)
    {f : ℝ → ℝ} (hf_lip : ∀ u v : ℝ, |f u - f v| ≤ L_f * |u - v|)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ D_x)
    (hf_bdd : ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ ≤ D_a → |f (inner ℝ a x)| ≤ D_f)
    (ξ₁ ξ₂ : GLMBoundedSample d D_a D_y) :
    ‖glmBoundedStochOperator f x ξ₁ - glmBoundedStochOperator f x ξ₂‖ ≤
      (L_f * D_a * D_x + D_f + D_y) * ‖ξ₁.val.fst - ξ₂.val.fst‖ +
        D_a * |ξ₁.val.snd - ξ₂.val.snd| ∧
    ‖glmBoundedStochOperator f x ξ₁ - glmBoundedStochOperator f x ξ₂‖ ≤
      Real.sqrt 2 * max (L_f * D_a * D_x + D_f + D_y) D_a * dist ξ₁ ξ₂ := by
  have hL_nn : 0 ≤ L_f := nonneg_of_abs_sub_le hf_lip
  set a₁ := ξ₁.val.fst; set a₂ := ξ₂.val.fst; set y₁ := ξ₁.val.snd; set y₂ := ξ₂.val.snd
  have hdecomp : glmBoundedStochOperator f x ξ₁ - glmBoundedStochOperator f x ξ₂ =
      ((f (inner ℝ a₁ x) - f (inner ℝ a₂ x)) • a₁ + f (inner ℝ a₂ x) • (a₁ - a₂)) +
        (-((y₁ - y₂) • a₁) + (-y₂ • (a₁ - a₂))) := by
    simp only [glmBoundedStochOperator_apply]; module
  have hterm1 : ‖(f (inner ℝ a₁ x) - f (inner ℝ a₂ x)) • a₁‖ ≤
      L_f * D_a * D_x * ‖a₁ - a₂‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hcs := abs_real_inner_le_norm (a₁ - a₂) x
    calc |f (inner ℝ a₁ x) - f (inner ℝ a₂ x)| * ‖a₁‖
        ≤ (L_f * |inner ℝ a₁ x - inner ℝ a₂ x|) * ‖a₁‖ :=
          mul_le_mul_of_nonneg_right (hf_lip _ _) (norm_nonneg a₁)
      _ = L_f * |inner ℝ (a₁ - a₂) x| * ‖a₁‖ := by rw [← inner_sub_left]
      _ ≤ L_f * (‖a₁ - a₂‖ * D_x) * D_a := by
          have h1 := hcs.trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hL_nn) ξ₁.property.1 (norm_nonneg _)
            (by positivity)
      _ = L_f * D_a * D_x * ‖a₁ - a₂‖ := by ring
  have hterm2 : ‖f (inner ℝ a₂ x) • (a₁ - a₂)‖ ≤ D_f * ‖a₁ - a₂‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hf_bdd a₂ ξ₂.property.1) (norm_nonneg _)
  have hterm3 : ‖-((y₁ - y₂) • a₁)‖ ≤ D_a * |y₁ - y₂| := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right ξ₁.property.1 (abs_nonneg _)
  have hterm4 : ‖-y₂ • (a₁ - a₂)‖ ≤ D_y * ‖a₁ - a₂‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg]
    exact mul_le_mul_of_nonneg_right ξ₂.property.2 (norm_nonneg _)
  have hpart1 : ‖glmBoundedStochOperator f x ξ₁ - glmBoundedStochOperator f x ξ₂‖ ≤
      (L_f * D_a * D_x + D_f + D_y) * ‖a₁ - a₂‖ + D_a * |y₁ - y₂| := by
    rw [hdecomp]
    have h1 := norm_add_le
      ((f (inner ℝ a₁ x) - f (inner ℝ a₂ x)) • a₁ + f (inner ℝ a₂ x) • (a₁ - a₂))
      (-((y₁ - y₂) • a₁) + (-y₂ • (a₁ - a₂)))
    have h2 := norm_add_le
      ((f (inner ℝ a₁ x) - f (inner ℝ a₂ x)) • a₁) (f (inner ℝ a₂ x) • (a₁ - a₂))
    have h3 := norm_add_le (-((y₁ - y₂) • a₁)) (-y₂ • (a₁ - a₂))
    linarith
  refine ⟨hpart1, ?_⟩
  set M_lip := max (L_f * D_a * D_x + D_f + D_y) D_a
  have hdist_eq : dist ξ₁ ξ₂ = Real.sqrt (‖a₁ - a₂‖ ^ 2 + |y₁ - y₂| ^ 2) := by
    change dist ξ₁.val ξ₂.val = _; rw [WithLp.prod_dist_eq_of_L2, dist_eq_norm, Real.dist_eq]
  have hcs_sum : ‖a₁ - a₂‖ + |y₁ - y₂| ≤ Real.sqrt 2 * dist ξ₁ ξ₂ := by
    rw [hdist_eq, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (‖a₁ - a₂‖ - |y₁ - y₂|)])
  calc ‖glmBoundedStochOperator f x ξ₁ - glmBoundedStochOperator f x ξ₂‖
      ≤ (L_f * D_a * D_x + D_f + D_y) * ‖a₁ - a₂‖ + D_a * |y₁ - y₂| := hpart1
    _ ≤ M_lip * ‖a₁ - a₂‖ + M_lip * |y₁ - y₂| :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
    _ = M_lip * (‖a₁ - a₂‖ + |y₁ - y₂|) := by ring
    _ ≤ M_lip * (Real.sqrt 2 * dist ξ₁ ξ₂) :=
        mul_le_mul_of_nonneg_left hcs_sum (hDa.trans (le_max_right _ _))
    _ = Real.sqrt 2 * M_lip * dist ξ₁ ξ₂ := by ring

/-- Congruence of `sserIterate` when two stochastic operators agree on the feasible set `X` and
the initialization satisfies `xInit ∈ X`. -/
theorem sserIterate_congr_on_set {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {X : Set E} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    {Ftilde₁ Ftilde₂ : E → Ξ → E}
    (heq : ∀ x ∈ X, ∀ ξ : Ξ, Ftilde₁ x ξ = Ftilde₂ x ξ)
    (η : ℝ) {xInit : E} (hxInit : xInit ∈ X) (ξ : ℕ → Ξ) (stepSkip t : ℕ) :
    sserIterate X Ftilde₁ η xInit ξ stepSkip t = sserIterate X Ftilde₂ η xInit ξ stepSkip t := by
  have haux : ∀ m : ℕ,
      saEpochIterates X Ftilde₁ η xInit (epochSampleSchedule ξ stepSkip) m =
        saEpochIterates X Ftilde₂ η xInit (epochSampleSchedule ξ stepSkip) m := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih =>
      have hmem := saEpochIterates_mem hX_closed hX_conv Ftilde₁ η hxInit
        (epochSampleSchedule ξ stepSkip) m
      rw [saEpochIterates_succ, saEpochIterates_succ, ← ih, heq _ hmem]
  exact haux (t - 1)

/-- i.i.d. emulation bound for SSER on a doubly bounded generalized linear model with
`X ⊆ Metric.closedBall 0 D_x` (`‖x‖ ≤ D_x` for all `x ∈ X`), retaining the `√2` sample-Lipschitz
factor, stationary spread `Δ_π`, and future-tail factor `(1 - T ^ (-(3 / 2)))⁻¹`. -/
theorem corollary_GLM_2 {d : ℕ} {D_a D_y D_x D_f L_f : ℝ}
    (hDa : 0 < D_a) (hDy : 0 ≤ D_y) (hDx : 0 ≤ D_x) (hLf : 0 < L_f)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hX_bdd : ∀ x ∈ X, ‖x‖ ≤ D_x)
    {f : ℝ → ℝ} (hf_lip : ∀ u v : ℝ, |f u - f v| ≤ L_f * |u - v|)
    (hf_bdd : ∀ x ∈ X, ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ ≤ D_a → |f (inner ℝ a x)| ≤ D_f)
    (P : Kernel (GLMBoundedSample d D_a D_y) (GLMBoundedSample d D_a D_y)) [IsMarkovKernel P]
    (π : Measure (GLMBoundedSample d D_a D_y)) [IsProbabilityMeasure π]
    (hπ_stat : P ∘ₘ π = π)
    (k : ℕ) {c₀ : ℝ} (hc₀_nonneg : 0 ≤ c₀) (hc₀_exp : c₀ ≤ Real.exp (-1))
    {T : ℕ} (hT2 : 2 ≤ T)
    (hP : IsWassersteinMixing P k (c₀ ^ Real.log ((T : ℝ) ^ (3 / 2 : ℝ))))
    {η : ℝ} (hη_nonneg : 0 ≤ η) (hη_le : η ≤ 1 / (L_f * D_a ^ 2 * T))
    {x₁ : EuclideanSpace ℝ (Fin d)} (hx₁ : x₁ ∈ X) (xStar : EuclideanSpace ℝ (Fin d))
    {Ω : Type*} [MeasurableSpace Ω] (μΩ : Measure Ω)
    (ξ : ℕ → Ω → GLMBoundedSample d D_a D_y)
    (hξ_meas : ∀ n, Measurable (ξ n))
    (hξ_law : μΩ.map (fun ω n ↦ ξ n ω) = TauCeti.Probability.markovChainLaw π P)
    {Ωtilde : Type*} [MeasurableSpace Ωtilde] (μΩtilde : Measure Ωtilde)
    (ξtilde : ℕ → Ωtilde → GLMBoundedSample d D_a D_y)
    (hξtilde_meas : ∀ n, Measurable (ξtilde n))
    (hξtilde_law :
      μΩtilde.map (fun ω (i : Fin T) ↦ ξtilde ((i.1 + 1) * k) ω) =
        Measure.pi (fun _ : Fin T ↦ π)) :
    let Ftilde := glmBoundedStochOperator (d := d) (D_a := D_a) (D_y := D_y) f
    let Δ := fun ω ↦ sserIterate X Ftilde η x₁ (fun n ↦ ξ n ω) k (T + 1) - xStar
    let Δtilde := fun ω ↦ sserIterate X Ftilde η x₁ (fun n ↦ ξtilde n ω) k (T + 1) - xStar
    let Δπ := ∫ z : GLMBoundedSample d D_a D_y × GLMBoundedSample d D_a D_y,
      dist z.1 z.2 ∂(π.prod π)
    let L2Tilde := Real.sqrt 2 * max (L_f * D_a * D_x + D_f + D_y) D_a
    |∫ ω, ‖Δ ω‖ ∂μΩ - ∫ ω, ‖Δtilde ω‖ ∂μΩtilde| ≤
        3 * Δπ * (L2Tilde / (L_f * D_a ^ 2)) /
          ((1 - (T : ℝ) ^ (-(3 / 2 : ℝ))) * T) ∧
      3 * Δπ * (L2Tilde / (L_f * D_a ^ 2)) /
          ((1 - (T : ℝ) ^ (-(3 / 2 : ℝ))) * T) ≤
        6 * Δπ * (L2Tilde / (L_f * D_a ^ 2)) / T := by
  intro Ftilde Δ Δtilde Δπ L2Tilde
  let : CompleteSpace (GLMBoundedSample d D_a D_y) := completeSpace_glmBoundedSample d D_a D_y
  have hX_ne : X.Nonempty := ⟨x₁, hx₁⟩
  let Fext := projExtendStochOp X Ftilde
  have hproj_mem : ∀ x : EuclideanSpace ℝ (Fin d), Metric.nearestPointProj X x ∈ X := fun x ↦ by
    simpa [viProjStep_def] using viProjStep_mem hX_ne hX_closed hX_conv 0 x 0
  have hL1_pos : 0 < L_f * D_a ^ 2 := by positivity
  have hL1_ext : IsStochasticLipschitz1 Fext (L_f * D_a ^ 2) := fun u v z ↦ by
    have hp := viProjStep_nonexpansive hX_ne hX_closed hX_conv u v
    have h1 : ‖Ftilde (Metric.nearestPointProj X u) z -
        Ftilde (Metric.nearestPointProj X v) z‖ ≤
        L_f * D_a ^ 2 * ‖Metric.nearestPointProj X u - Metric.nearestPointProj X v‖ := by
      dsimp [Ftilde, glmBoundedStochOperator]
      rw [← sub_smul, show (f (inner ℝ z.val.fst (Metric.nearestPointProj X u)) - z.val.snd) -
        (f (inner ℝ z.val.fst (Metric.nearestPointProj X v)) - z.val.snd) =
        f (inner ℝ z.val.fst (Metric.nearestPointProj X u)) -
          f (inner ℝ z.val.fst (Metric.nearestPointProj X v)) by ring]
      have ha_sq : ‖z.val.fst‖ ^ 2 ≤ D_a ^ 2 := (sq_le_sq₀ (norm_nonneg _) hDa.le).mpr z.property.1
      calc ‖(f (inner ℝ z.val.fst (Metric.nearestPointProj X u)) -
              f (inner ℝ z.val.fst (Metric.nearestPointProj X v))) • z.val.fst‖
          ≤ L_f * ‖z.val.fst‖ ^ 2 *
              ‖Metric.nearestPointProj X u - Metric.nearestPointProj X v‖ :=
            norm_glm_diff_le hf_lip z.val.fst _ _
        _ ≤ L_f * D_a ^ 2 * ‖Metric.nearestPointProj X u - Metric.nearestPointProj X v‖ := by
            gcongr
    exact h1.trans (mul_le_mul_of_nonneg_left hp hL1_pos.le)
  have hL2_nn : 0 ≤ L2Tilde :=
    mul_nonneg (Real.sqrt_nonneg 2) (hDa.le.trans (le_max_right _ _))
  have hL2_ext : IsStochasticLipschitz2 Fext L2Tilde := by
    rw [isStochasticLipschitz2_iff]
    intro u z₁ z₂
    exact (glm_lipschitz2 hDa.le hDx hf_lip (hX_bdd _ (hproj_mem u))
      (hf_bdd _ (hproj_mem u)) z₁ z₂).2
  have hΔ_int : Integrable (fun z : GLMBoundedSample d D_a D_y ×
      GLMBoundedSample d D_a D_y ↦ dist z.1 z.2) (π.prod π) := by
    refine (integrable_const (2 * (D_a + D_y))).mono'
      (continuous_fst.dist continuous_snd).aestronglyMeasurable (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg dist_nonneg]
    have hdist_eq : dist z.1 z.2 =
        Real.sqrt (‖z.1.val.fst - z.2.val.fst‖ ^ 2 + |z.1.val.snd - z.2.val.snd| ^ 2) := by
      change dist z.1.val z.2.val = _
      rw [WithLp.prod_dist_eq_of_L2, dist_eq_norm, Real.dist_eq]
    rw [hdist_eq]
    have ha_le : ‖z.1.val.fst - z.2.val.fst‖ ≤ 2 * D_a := by
      have h1 := norm_sub_le z.1.val.fst z.2.val.fst; linarith [z.1.property.1, z.2.property.1]
    have hy_le : |z.1.val.snd - z.2.val.snd| ≤ 2 * D_y := by
      have h1 := abs_sub z.1.val.snd z.2.val.snd; linarith [z.1.property.2, z.2.property.2]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hsq1 : ‖z.1.val.fst - z.2.val.fst‖ ^ 2 ≤ (2 * D_a) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr ha_le
    have hsq2 : |z.1.val.snd - z.2.val.snd| ^ 2 ≤ (2 * D_y) ^ 2 :=
      (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hy_le
    nlinarith
  have hcor := corollary_emulate_iid hX_ne hX_closed hX_conv hL1_ext hL1_pos hL2_ext hL2_nn
    P π hπ_stat hΔ_int k hc₀_nonneg hc₀_exp hT2 hP hη_nonneg hη_le x₁ xStar
    μΩ ξ hξ_meas hξ_law μΩtilde ξtilde hξtilde_meas hξtilde_law
  have hcongr : ∀ s : ℕ → GLMBoundedSample d D_a D_y,
      sserIterate X Fext η x₁ s k (T + 1) = sserIterate X Ftilde η x₁ s k (T + 1) := fun s ↦
    sserIterate_congr_on_set hX_closed hX_conv (fun x hx z ↦ projExtendStochOp_of_mem hx z)
      η hx₁ s k (T + 1)
  have hint1 : ∫ ω, ‖sserIterate X Fext η x₁ (fun n ↦ ξ n ω) k (T + 1) - xStar‖ ∂μΩ =
      ∫ ω, ‖Δ ω‖ ∂μΩ :=
    integral_congr_ae (.of_forall fun ω ↦ by dsimp [Δ]; rw [hcongr])
  have hint2 : ∫ ω, ‖sserIterate X Fext η x₁ (fun n ↦ ξtilde n ω) k (T + 1) - xStar‖ ∂μΩtilde =
      ∫ ω, ‖Δtilde ω‖ ∂μΩtilde :=
    integral_congr_ae (.of_forall fun ω ↦ by dsimp [Δtilde]; rw [hcongr])
  dsimp only at hcor
  rwa [hint1, hint2] at hcor

end GLMCorollary2

/-! ### Source Discrepancy Counterexamples for GLM Sample-Lipschitzness -/

section GLMErratum

/-- Counterexample demonstrating that the `√2` factor cannot be omitted from the sample-Lipschitz
constant of `glmBoundedStochOperator`: for `d = 1`, `f = 0` (`L_f = D_f = 0`), `D_a = D_y = 1`,
`x = 0`, `ξ₁ = (1, 1)`, and `ξ₂ = (1 / 2, 1 / 2)`, the operator difference norm is `3 / 4`, which
strictly exceeds `max (0 + 0 + 1) 1 * dist ξ₁ ξ₂ = √2 / 2`. -/
theorem erratum_glm_2_sqrt2_counterexample :
    ∃ (ξ₁ ξ₂ : GLMBoundedSample 1 1 1),
      let f : ℝ → ℝ := fun _ ↦ 0
      let x : EuclideanSpace ℝ (Fin 1) := 0
      max ((0 : ℝ) * 1 * 0 + 0 + 1) 1 * dist ξ₁ ξ₂ <
        ‖glmBoundedStochOperator f x ξ₁ - glmBoundedStochOperator f x ξ₂‖ := by
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he_norm : ‖e‖ = 1 := by simp [e]
  let ξ₁ : GLMBoundedSample 1 1 1 := ⟨WithLp.toLp 2 (e, (1 : ℝ)), by simp [he_norm]⟩
  let ξ₂ : GLMBoundedSample 1 1 1 :=
    ⟨WithLp.toLp 2 ((1 / 2 : ℝ) • e, (1 / 2 : ℝ)),
      ⟨by simp [norm_smul, he_norm]; norm_num, by norm_num⟩⟩
  refine ⟨ξ₁, ξ₂, ?_⟩; dsimp only
  have hmax : max ((0 : ℝ) * 1 * 0 + 0 + 1) 1 = 1 := by norm_num
  have hdist : dist ξ₁ ξ₂ = Real.sqrt 2 / 2 := by
    change dist ξ₁.val ξ₂.val = _
    rw [WithLp.prod_dist_eq_of_L2, dist_eq_norm, Real.dist_eq,
      show ξ₁.val.fst - ξ₂.val.fst = (1 / 2 : ℝ) • e by
        change e - (1 / 2 : ℝ) • e = (1 / 2 : ℝ) • e; module,
      norm_smul, he_norm]
    change Real.sqrt ((‖(1 / 2 : ℝ)‖ * 1) ^ 2 + |(1 : ℝ) - 1 / 2| ^ 2) = Real.sqrt 2 / 2
    rw [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      show ((1 / 2 : ℝ) * 1) ^ 2 + |(1 : ℝ) - 1 / 2| ^ 2 = 2 / 4 by norm_num,
      Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hop : ‖glmBoundedStochOperator (fun _ ↦ 0) (0 : EuclideanSpace ℝ (Fin 1)) ξ₁ -
      glmBoundedStochOperator (fun _ ↦ 0) (0 : EuclideanSpace ℝ (Fin 1)) ξ₂‖ = 3 / 4 := by
    simp only [glmBoundedStochOperator_apply, zero_sub]
    change ‖-(1 : ℝ) • e - -((1 / 2 : ℝ)) • ((1 / 2 : ℝ) • e)‖ = 3 / 4
    rw [show -(1 : ℝ) • e - -((1 / 2 : ℝ)) • ((1 / 2 : ℝ) • e) = (-(3 / 4 : ℝ)) • e by module,
      norm_smul, he_norm, mul_one, Real.norm_eq_abs]; norm_num
  rw [hmax, one_mul, hdist, hop]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

/-- Counterexample showing that bounding only the diameter `Metric.diam X ≤ D_x` (rather than
`∀ x ∈ X, ‖x‖ ≤ D_x`) is insufficient for the sample-Lipschitz bound of `glmBoundedStochOperator`
when `0 ∉ X`: on `d = 1` with `X = {100 • e₀}` (`IsClosed X`, `Convex ℝ X`, `Metric.diam X = 0`),
`D_x = 0`, `D_a = 1`, `D_y = 0`, `L_f = 1`, `D_f = 1`, and `f z = max (-1) (min 1 (z - 100))`,
every assumption with `diam(X) ≤ D_x` holds, yet at `x = 100 • e₀ ∈ X`, `ξ₁ = (e₀, 0)`, and
`ξ₂ = ((99 / 100) • e₀, 0)`, `dist ξ₁ ξ₂ = 1 / 100` while
`‖Ftilde x ξ₁ - Ftilde x ξ₂‖ = 99 / 100 > √2 / 100`. -/
theorem erratum_glm_2_diam_counterexample :
    let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let X : Set (EuclideanSpace ℝ (Fin 1)) := {(100 : ℝ) • e}
    let D_x : ℝ := 0
    let D_a : ℝ := 1
    let D_y : ℝ := 0
    let L_f : ℝ := 1
    let D_f : ℝ := 1
    let f : ℝ → ℝ := fun z ↦ max (-1) (min 1 (z - 100))
    let x : EuclideanSpace ℝ (Fin 1) := (100 : ℝ) • e
    IsClosed X ∧ Convex ℝ X ∧ Metric.diam X ≤ D_x ∧
      (∀ u v : ℝ, |f u - f v| ≤ L_f * |u - v|) ∧
      (∀ x' ∈ X, ∀ a : EuclideanSpace ℝ (Fin 1), ‖a‖ ≤ D_a → |f (inner ℝ a x')| ≤ D_f) ∧
      x ∈ X ∧
      ∃ ξ₁ ξ₂ : GLMBoundedSample 1 D_a D_y,
        Real.sqrt 2 * max (L_f * D_a * D_x + D_f + D_y) D_a * dist ξ₁ ξ₂ <
          ‖glmBoundedStochOperator f x ξ₁ - glmBoundedStochOperator f x ξ₂‖ := by
  intro e X D_x D_a D_y L_f D_f f x
  have he_norm : ‖e‖ = 1 := by simp [e]
  have he_inner : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he_norm]; norm_num
  have hf_lip : ∀ u v : ℝ, |f u - f v| ≤ L_f * |u - v| := fun u v ↦ by
    dsimp only [f, L_f]; rw [one_mul]
    have hmin : ∀ a b : ℝ, min (1 : ℝ) (a - 100) ≤ min 1 (b - 100) + |a - b| := fun a b ↦ by
      rw [min_add]
      exact le_min ((min_le_left _ _).trans (le_add_of_nonneg_right (abs_nonneg _)))
        (by linarith [min_le_right (1 : ℝ) (a - 100), le_abs_self (a - b)])
    have hle : ∀ a b : ℝ, max (-1 : ℝ) (min 1 (a - 100)) ≤
        max (-1 : ℝ) (min 1 (b - 100)) + |a - b| := fun a b ↦
      max_le (by linarith [le_max_left (-1 : ℝ) (min 1 (b - 100)), abs_nonneg (a - b)])
        ((hmin a b).trans (add_le_add_left (le_max_right _ _) _))
    exact abs_sub_le_iff.mpr ⟨by linarith [hle u v], by linarith [abs_sub_comm u v, hle v u]⟩
  let ξ₁ : GLMBoundedSample 1 D_a D_y :=
    ⟨WithLp.toLp 2 (e, (0 : ℝ)), by simp [he_norm, D_a, D_y]⟩
  let ξ₂ : GLMBoundedSample 1 D_a D_y :=
    ⟨WithLp.toLp 2 ((99 / 100 : ℝ) • e, (0 : ℝ)),
      ⟨by simp [norm_smul, he_norm, D_a]; norm_num, by simp [D_y]⟩⟩
  refine ⟨isClosed_singleton, convex_singleton _, by simp [X, D_x], hf_lip,
    fun x' _ a _ ↦ abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩,
    Set.mem_singleton _, ξ₁, ξ₂, ?_⟩
  have hmax : max (L_f * D_a * D_x + D_f + D_y) D_a = 1 := by
    dsimp only [L_f, D_a, D_x, D_f, D_y]; norm_num
  have hdist : dist ξ₁ ξ₂ = 1 / 100 := by
    change dist ξ₁.val ξ₂.val = _
    rw [WithLp.prod_dist_eq_of_L2, dist_eq_norm, Real.dist_eq,
      show ξ₁.val.fst - ξ₂.val.fst = (1 / 100 : ℝ) • e by
        change e - (99 / 100 : ℝ) • e = _; module,
      norm_smul, he_norm, mul_one, Real.norm_of_nonneg (by norm_num)]
    change Real.sqrt ((1 / 100 : ℝ) ^ 2 + |(0 : ℝ) - 0| ^ 2) = 1 / 100
    rw [show (1 / 100 : ℝ) ^ 2 + |(0 : ℝ) - 0| ^ 2 = (1 / 100 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hf1 : f (inner ℝ e x) = 0 := by
    have hi : inner ℝ e x = 100 := by dsimp [x]; rw [real_inner_smul_right, he_inner]; norm_num
    simp only [f, hi, sub_self]; norm_num
  have hf2 : f (inner ℝ ((99 / 100 : ℝ) • e) x) = -1 := by
    have hi : inner ℝ ((99 / 100 : ℝ) • e) x = 99 := by
      dsimp [x]; rw [real_inner_smul_left, real_inner_smul_right, he_inner]; norm_num
    simp only [f, hi]; norm_num
  have hop : ‖glmBoundedStochOperator f x ξ₁ - glmBoundedStochOperator f x ξ₂‖ = 99 / 100 := by
    simp only [glmBoundedStochOperator_apply]
    change ‖(f (inner ℝ e x) - 0) • e -
      (f (inner ℝ ((99 / 100 : ℝ) • e) x) - 0) • ((99 / 100 : ℝ) • e)‖ = 99 / 100
    rw [hf1, hf2, show (0 - 0 : ℝ) • e - (-1 - 0 : ℝ) • ((99 / 100 : ℝ) • e) =
      (99 / 100 : ℝ) • e by module, norm_smul, he_norm, mul_one, Real.norm_of_nonneg (by norm_num)]
  rw [hmax, mul_one, hdist, hop]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

end GLMErratum

end Papers.arxiv_2601_01502
