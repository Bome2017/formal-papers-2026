module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaichen Shen, Peng Chen, "Sequential
   Bayesian Optimal Experimental Design in Infinite Dimensions via Policy Gradient
   Reinforcement Learning", arXiv:2601.05868 (v1), https://arxiv.org/abs/2601.05868.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_05868.PolicyGradientEstimator

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Concrete Two-Stage Gaussian Policy Gradient Benchmark

This module provides a non-degenerate, fully analytic two-stage Gaussian-observation Markov
decision process (`N = 2`, `Y = ℝ`, Lebesgue volume `ν`, `d_w = 1`, `d_d = 1`) instantiating all
deterministic policy gradient and Monte Carlo estimation theorems from
`Papers.arxiv_2601_05868.PolicyGradientEstimator` for Kaichen Shen and Peng Chen, *Sequential
Bayesian Optimal Experimental Design in Infinite Dimensions via Policy Gradient Reinforcement
Learning* (`arXiv:2601.05868v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_05868.benchGaussMean`: stagewise hyperbolic-tangent observation mean
  $\mu_k(\mathbf{x}_k, \mathbf{d}_k)$.
- `Papers.arxiv_2601_05868.benchGaussKernel`: unit-variance Gaussian stage transition density
  $p_k(\mathbf{x}_k, \mathbf{d}_k, y)$.
- `Papers.arxiv_2601_05868.benchGTerm`: terminal reward $\tanh(y_0) + \tanh(y_1)$.
- `Papers.arxiv_2601_05868.benchPolicyParam`: deterministic hyperbolic-tangent parameterized
  policy sequence at horizon $N = 2$.
- `Papers.arxiv_2601_05868.benchmark_two_stage_gaussian_dpg`: jointly verifies all smoothness,
  local domination, score, reward, and policy regularity hypotheses of
  `coordGrad_mdpDensityObjective_unified`, `integral_mcPolicyGradEstimator_eq_coordGrad`,
  `integral_norm_sq_mcPolicyGradEstimator_sub_le`, and `strict_ascent_actorGradientAscentStep`,
  proving `0 < deriv (fun t ↦ U ![t]) 0`, `coordGrad U 0 ≠ 0`, unbiasedness of the `M`-sample
  Monte Carlo estimator, its `O(1/M)` MSE bound, and local strict ascent of exact policy gradient
  ascent.

## Source correspondence

From `main-r1.tex`, Section 3.1 (lines 321–349) and Section 5.5
(lines 608–613): concrete joint non-vacuity benchmark for `\eqref{eq: policy gradient}`,
`\eqref{eq: MC policy gradient}`, and Algorithm 1 actor gradient ascent.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ContDiff ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2601_05868

/-! ### Concrete Two-Stage Gaussian-Observation MDP Benchmark -/

section BenchmarkTwoStageGaussianDPG

/-- Stagewise unit-variance Gaussian transition mean for the two-stage policy gradient benchmark:
$\mu_0 = \tanh(d_0)$ and $\mu_{k+1} = \tanh(d_0 + \tanh(y_0))$. -/
def benchGaussMean : ∀ k, ExperimentHistory (Fin 1 → ℝ) ℝ k → (Fin 1 → ℝ) → ℝ
  | 0, _, d => Real.tanh (d 0)
  | _ + 1, x, d => Real.tanh (d 0 + Real.tanh ((x ⟨0, Nat.zero_lt_succ _⟩).2))

/-- Definitional stage-0 evaluation of `benchGaussMean`. -/
@[simp, grind =] theorem benchGaussMean_zero (x : ExperimentHistory (Fin 1 → ℝ) ℝ 0)
    (d : Fin 1 → ℝ) : benchGaussMean 0 x d = Real.tanh (d 0) := by rfl

/-- Definitional successor-stage evaluation of `benchGaussMean`. -/
@[simp, grind =] theorem benchGaussMean_succ (k : ℕ)
    (x : ExperimentHistory (Fin 1 → ℝ) ℝ (k + 1)) (d : Fin 1 → ℝ) :
    benchGaussMean (k + 1) x d =
      Real.tanh (d 0 + Real.tanh ((x ⟨0, Nat.zero_lt_succ k⟩).2)) := by rfl

/-- Unit-variance Gaussian stage transition density $p_k(\mathbf{x}_k, \mathbf{d}_k, y) =
\mathcal{N}(y \mid \mu_k(\mathbf{x}_k, \mathbf{d}_k), 1)$ for the benchmark MDP. -/
def benchGaussKernel (k : ℕ) (x : ExperimentHistory (Fin 1 → ℝ) ℝ k)
    (d : Fin 1 → ℝ) (y : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal (benchGaussMean k x d) 1 y

/-- Definitional unfolding of `benchGaussKernel`. -/
theorem benchGaussKernel_def (k : ℕ) (x : ExperimentHistory (Fin 1 → ℝ) ℝ k)
    (d : Fin 1 → ℝ) (y : ℝ) :
    benchGaussKernel k x d y =
      ProbabilityTheory.gaussianPDFReal (benchGaussMean k x d) 1 y := by rfl

/-- Terminal reward $g_2(\mathbf{x}_2) = \tanh(y_0) + \tanh(y_1)$ for the two-stage benchmark. -/
def benchGTerm (x₂ : ExperimentHistory (Fin 1 → ℝ) ℝ 2) : ℝ :=
  Real.tanh (x₂ 0).2 + Real.tanh (x₂ 1).2

/-- Definitional unfolding of `benchGTerm`. -/
theorem benchGTerm_def (x₂ : ExperimentHistory (Fin 1 → ℝ) ℝ 2) :
    benchGTerm x₂ = Real.tanh (x₂ 0).2 + Real.tanh (x₂ 1).2 := by rfl

/-- Deterministic $C^1$ parameterized policy sequence $\pi_{\mathbf{w}}$ for $N = 2$:
$\pi_0(w, x_0) = \tanh(w_0)$ and $\pi_1(w, x_1) = \tanh(w_0 + \tanh(y_0))$. -/
def benchPolicyParam (n : Fin 2) (w : Fin 1 → ℝ)
    (x : ExperimentHistory (Fin 1 → ℝ) ℝ n.val) : Fin 1 → ℝ :=
  match n with
  | ⟨0, _⟩ => fun _ ↦ Real.tanh (w 0)
  | ⟨1, _⟩ => fun _ ↦ Real.tanh (w 0 + Real.tanh (x 0).2)

/-- Definitional stage-0 evaluation of `benchPolicyParam`. -/
@[simp, grind =] theorem benchPolicyParam_zero (w : Fin 1 → ℝ)
    (x : ExperimentHistory (Fin 1 → ℝ) ℝ 0) :
    benchPolicyParam 0 w x = fun _ ↦ Real.tanh (w 0) := by rfl

/-- Definitional stage-1 evaluation of `benchPolicyParam`. -/
@[simp, grind =] theorem benchPolicyParam_one (w : Fin 1 → ℝ)
    (x : ExperimentHistory (Fin 1 → ℝ) ℝ 1) :
    benchPolicyParam 1 w x = fun _ ↦ Real.tanh (w 0 + Real.tanh (x 0).2) := by rfl

private lemma abs_tanh_lt_one (x : ℝ) : |Real.tanh x| < 1 :=
  abs_lt.mpr ⟨Real.neg_one_lt_tanh x, Real.tanh_lt_one x⟩

private lemma benchGaussMean_contDiff (k : ℕ) :
    ContDiff ℝ 1 (fun u : ExperimentHistory (Fin 1 → ℝ) ℝ k × (Fin 1 → ℝ) ↦
      benchGaussMean k u.1 u.2) := by
  cases k with
  | zero =>
    exact Real.contDiff_tanh.comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).contDiff.comp contDiff_snd)
  | succ k' =>
    have hc_d : ContDiff ℝ 1 (fun u : ExperimentHistory (Fin 1 → ℝ) ℝ (k' + 1) × (Fin 1 → ℝ) ↦
        u.2 0) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).contDiff.comp contDiff_snd
    have hc_x : ContDiff ℝ 1 (fun u : ExperimentHistory (Fin 1 → ℝ) ℝ (k' + 1) × (Fin 1 → ℝ) ↦
        (u.1 ⟨0, Nat.zero_lt_succ k'⟩).2) :=
      ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ℝ).comp
        (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin (k' + 1) ↦ (Fin 1 → ℝ) × ℝ)
          ⟨0, Nat.zero_lt_succ k'⟩)).contDiff.comp contDiff_fst
    exact Real.contDiff_tanh.comp (hc_d.add (Real.contDiff_tanh.comp hc_x))

private lemma abs_benchGaussMean_lt (k : ℕ) (x : ExperimentHistory (Fin 1 → ℝ) ℝ k)
    (d : Fin 1 → ℝ) : |benchGaussMean k x d| < 1 := by
  cases k with
  | zero => exact abs_tanh_lt_one (d 0)
  | succ k' => exact abs_tanh_lt_one _

private lemma opNorm_toSpanSingleton_comp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (L : E →L[ℝ] ℝ) :
    ‖(ContinuousLinearMap.toSpanSingleton ℝ a).comp L‖ ≤ |a| * ‖L‖ := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs]

private lemma inv_cosh_sq_pos (t : ℝ) : 0 < 1 / Real.cosh t ^ 2 :=
  one_div_pos.mpr (sq_pos_of_pos (Real.cosh_pos t))

private lemma inv_cosh_sq_le_one (t : ℝ) : 1 / Real.cosh t ^ 2 ≤ 1 :=
  div_le_one_of_le₀ (one_le_pow₀ (Real.one_le_cosh t)) (sq_nonneg _)

private lemma fderiv_benchGaussMean_norm_le (k : ℕ)
    (u : ExperimentHistory (Fin 1 → ℝ) ℝ k × (Fin 1 → ℝ)) :
    ‖fderiv ℝ (fun z : ExperimentHistory (Fin 1 → ℝ) ℝ k × (Fin 1 → ℝ) ↦
      benchGaussMean k z.1 z.2) u‖ ≤ 2 := by
  cases k with
  | zero =>
    let p₀ : (ExperimentHistory (Fin 1 → ℝ) ℝ 0 × (Fin 1 → ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
        (ContinuousLinearMap.snd ℝ (ExperimentHistory (Fin 1 → ℝ) ℝ 0) (Fin 1 → ℝ))
    have hp₀ : ‖p₀‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      rw [one_mul]
      calc ‖p₀ v‖ = |v.2 0| := Real.norm_eq_abs _
        _ ≤ ‖v.2‖ := norm_le_pi_norm v.2 0
        _ ≤ ‖v‖ := le_max_right _ _
    have hfd := (Real.hasDerivAt_tanh (p₀ u)).hasFDerivAt.comp u p₀.hasFDerivAt
    have hfun : (fun z : ExperimentHistory (Fin 1 → ℝ) ℝ 0 × (Fin 1 → ℝ) ↦
        benchGaussMean 0 z.1 z.2) = Real.tanh ∘ p₀ := rfl
    rw [hfun, hfd.fderiv]
    refine (opNorm_toSpanSingleton_comp_le _ _).trans ?_
    rw [abs_of_pos (inv_cosh_sq_pos _)]
    calc (1 / Real.cosh (p₀ u) ^ 2) * ‖p₀‖
        ≤ 1 * 1 := mul_le_mul (inv_cosh_sq_le_one _) hp₀ (norm_nonneg _) zero_le_one
      _ ≤ 2 := by norm_num
  | succ k' =>
    let pd : (ExperimentHistory (Fin 1 → ℝ) ℝ (k' + 1) × (Fin 1 → ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
        (ContinuousLinearMap.snd ℝ (ExperimentHistory (Fin 1 → ℝ) ℝ (k' + 1)) (Fin 1 → ℝ))
    let px : (ExperimentHistory (Fin 1 → ℝ) ℝ (k' + 1) × (Fin 1 → ℝ)) →L[ℝ] ℝ :=
      ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ℝ).comp
        (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin (k' + 1) ↦ (Fin 1 → ℝ) × ℝ) ⟨0, Nat.zero_lt_succ k'⟩)).comp
        (ContinuousLinearMap.fst ℝ (ExperimentHistory (Fin 1 → ℝ) ℝ (k' + 1)) (Fin 1 → ℝ))
    have hpd : ‖pd‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      rw [one_mul]
      calc ‖pd v‖ = |v.2 0| := Real.norm_eq_abs _
        _ ≤ ‖v.2‖ := norm_le_pi_norm v.2 0
        _ ≤ ‖v‖ := le_max_right _ _
    have hpx : ‖px‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      rw [one_mul]
      calc ‖px v‖ = |(v.1 ⟨0, Nat.zero_lt_succ k'⟩).2| := Real.norm_eq_abs _
        _ ≤ ‖v.1 ⟨0, Nat.zero_lt_succ k'⟩‖ := le_max_right _ _
        _ ≤ ‖v.1‖ := norm_le_pi_norm v.1 _
        _ ≤ ‖v‖ := le_max_left _ _
    let c₁ : ℝ := 1 / Real.cosh (px u) ^ 2
    have hc₁ : |c₁| ≤ 1 := by rw [abs_of_pos (inv_cosh_sq_pos _)]; exact inv_cosh_sq_le_one _
    have hsum : HasFDerivAt (fun z : ExperimentHistory (Fin 1 → ℝ) ℝ (k' + 1) × (Fin 1 → ℝ) ↦
        pd z + Real.tanh (px z))
        (pd + (ContinuousLinearMap.toSpanSingleton ℝ c₁).comp px) u := by
      have ht := (Real.hasDerivAt_tanh (px u)).hasFDerivAt.comp u px.hasFDerivAt
      exact pd.hasFDerivAt.fun_add ht
    have hfd := (Real.hasDerivAt_tanh (pd u + Real.tanh (px u))).hasFDerivAt.comp u hsum
    have hfun : (fun z : ExperimentHistory (Fin 1 → ℝ) ℝ (k' + 1) × (Fin 1 → ℝ) ↦
        benchGaussMean (k' + 1) z.1 z.2) =
        Real.tanh ∘ (fun z ↦ pd z + Real.tanh (px z)) := rfl
    rw [hfun, hfd.fderiv]
    refine (opNorm_toSpanSingleton_comp_le _ _).trans ?_
    rw [abs_of_pos (inv_cosh_sq_pos _)]
    have hL2 : ‖pd + (ContinuousLinearMap.toSpanSingleton ℝ c₁).comp px‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      have h2 := (opNorm_toSpanSingleton_comp_le c₁ px).trans
        ((mul_le_mul hc₁ hpx (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
      linarith [hpd, h2]
    exact (mul_le_mul (inv_cosh_sq_le_one _) hL2 (norm_nonneg _) zero_le_one).trans_eq (one_mul 2)

private lemma hasDerivAt_gaussianPDFReal_mean (m y : ℝ) :
    HasDerivAt (fun x : ℝ ↦ ProbabilityTheory.gaussianPDFReal x 1 y)
      ((y - m) * ProbabilityTheory.gaussianPDFReal m 1 y) m := by
  have hfn : (fun x : ℝ ↦ ProbabilityTheory.gaussianPDFReal x 1 y) =
      fun x ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y - x) ^ 2 / 2) := by
    ext x; simp [ProbabilityTheory.gaussianPDFReal_def]
  rw [hfn]
  have hexp_in : HasDerivAt (fun x : ℝ ↦ -(y - x) ^ 2 / 2) (y - m) m := by
    have hs : HasDerivAt (fun x : ℝ ↦ y - x) (-1) m :=
      ((hasDerivAt_const m y).fun_sub (hasDerivAt_id m)).congr_deriv (by ring)
    exact ((hs.pow 2).neg.div_const 2).congr_deriv (by ring)
  refine (((Real.hasDerivAt_exp _).comp m hexp_in).const_mul _).congr_deriv ?_
  simp only [ProbabilityTheory.gaussianPDFReal_def, NNReal.coe_one, mul_one]
  ring

private lemma fderiv_gaussianPDFReal_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : E → ℝ} (u : E) (hμ_diff : DifferentiableAt ℝ μ u) (hμ_bdd : |μ u| ≤ 1)
    (hμ'_bdd : ‖fderiv ℝ μ u‖ ≤ 2) (y : ℝ) :
    ‖fderiv ℝ (fun z ↦ ProbabilityTheory.gaussianPDFReal (μ z) 1 y) u‖ ≤
      2 * (|y| + 1) * ProbabilityTheory.gaussianPDFReal (μ u) 1 y := by
  have hcomp := (hasDerivAt_gaussianPDFReal_mean (μ u) y).hasFDerivAt.comp u hμ_diff.hasFDerivAt
  have hfn : (fun z ↦ ProbabilityTheory.gaussianPDFReal (μ z) 1 y) =
      (fun m : ℝ ↦ ProbabilityTheory.gaussianPDFReal m 1 y) ∘ μ := rfl
  rw [hfn, hcomp.fderiv]
  refine (opNorm_toSpanSingleton_comp_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (ProbabilityTheory.gaussianPDFReal_pos (μ u) 1 y one_ne_zero)]
  have hy_sub : |y - μ u| ≤ |y| + 1 := (abs_sub _ _).trans (by linarith [hμ_bdd])
  calc |y - μ u| * ProbabilityTheory.gaussianPDFReal (μ u) 1 y * ‖fderiv ℝ μ u‖
      ≤ ((|y| + 1) * ProbabilityTheory.gaussianPDFReal (μ u) 1 y) * 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hy_sub
          (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)) hμ'_bdd (norm_nonneg _)
          (mul_nonneg (by positivity) (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _))
    _ = 2 * (|y| + 1) * ProbabilityTheory.gaussianPDFReal (μ u) 1 y := by ring

private lemma gaussianPDFReal_one_le_exp_neg_div_four {m : ℝ} (hm : |m| ≤ 1) (y : ℝ) :
    ProbabilityTheory.gaussianPDFReal m 1 y ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (1 - y ^ 2 / 4) := by
  rw [ProbabilityTheory.gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hm2 : m ^ 2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg m) hm 2
  nlinarith [sq_nonneg (y - 2 * m)]

private lemma gaussian_deriv_dom_bound (m : ℝ) (hm : |m| ≤ 1) (y : ℝ) :
    2 * (|y| + 1) * ProbabilityTheory.gaussianPDFReal m 1 y ≤
      (20 * Real.exp 1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 8 : ℝ) * y ^ 2) := by
  have hy_lin : |y| + 1 ≤ 10 * Real.exp (y ^ 2 / 8) := by
    have hexp_ge : 1 + y ^ 2 / 8 ≤ Real.exp (y ^ 2 / 8) := by
      linarith [Real.add_one_le_exp (y ^ 2 / 8)]
    nlinarith [sq_nonneg (|y| - 4), sq_abs y, Real.exp_pos (y ^ 2 / 8)]
  have hg := gaussianPDFReal_one_le_exp_neg_div_four hm y
  have hexp_mul : Real.exp (y ^ 2 / 8) * Real.exp (1 - y ^ 2 / 4) =
      Real.exp 1 * Real.exp (-(1 / 8 : ℝ) * y ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc 2 * (|y| + 1) * ProbabilityTheory.gaussianPDFReal m 1 y
      ≤ 2 * (10 * Real.exp (y ^ 2 / 8)) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (1 - y ^ 2 / 4)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hy_lin zero_le_two) hg
          (ProbabilityTheory.gaussianPDFReal_nonneg m 1 y) (by positivity)
    _ = (20 / Real.sqrt (2 * Real.pi)) * (Real.exp (y ^ 2 / 8) * Real.exp (1 - y ^ 2 / 4)) := by
        ring
    _ = (20 * Real.exp 1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 8 : ℝ) * y ^ 2) := by
        rw [hexp_mul]; ring

private lemma benchGaussKernel_contDiff (k : ℕ) (y : ℝ) :
    ContDiff ℝ 1 (fun u : ExperimentHistory (Fin 1 → ℝ) ℝ k × (Fin 1 → ℝ) ↦
      benchGaussKernel k u.1 u.2 y) := by
  have hrew : (fun u : ExperimentHistory (Fin 1 → ℝ) ℝ k × (Fin 1 → ℝ) ↦
      benchGaussKernel k u.1 u.2 y) =
      fun u ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-(y - benchGaussMean k u.1 u.2) ^ 2 / 2) := by
    ext u; simp [benchGaussKernel_def, ProbabilityTheory.gaussianPDFReal_def]
  rw [hrew]
  exact contDiff_const.mul
    ((((contDiff_const.sub (benchGaussMean_contDiff k)).pow 2).neg.div_const 2).exp)

private lemma benchGaussKernel_meas (k : ℕ) :
    Measurable fun q : ExperimentHistory (Fin 1 → ℝ) ℝ k × (Fin 1 → ℝ) × ℝ ↦
      benchGaussKernel k q.1 q.2.1 q.2.2 := by
  have hm_mean : Measurable fun q : ExperimentHistory (Fin 1 → ℝ) ℝ k × (Fin 1 → ℝ) ↦
      benchGaussMean k q.1 q.2 := (benchGaussMean_contDiff k).continuous.measurable
  have hcomp : Measurable fun q : ExperimentHistory (Fin 1 → ℝ) ℝ k × (Fin 1 → ℝ) × ℝ ↦
      (benchGaussMean k q.1 q.2.1, (1 : ℝ≥0), q.2.2) :=
    (hm_mean.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (measurable_const.prodMk (measurable_snd.comp measurable_snd))
  exact ProbabilityTheory.measurable_uncurry_gaussianPDFReal.comp hcomp

private lemma integrable_gaussian_deriv_dom :
    Integrable (fun y : ℝ ↦ (20 * Real.exp 1 / Real.sqrt (2 * Real.pi)) *
      Real.exp (-(1 / 8 : ℝ) * y ^ 2)) volume :=
  (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).const_mul _

private lemma benchGaussKernel_score_dom (k : ℕ)
    (u : ExperimentHistory (Fin 1 → ℝ) ℝ k × (Fin 1 → ℝ)) (y : ℝ) :
    ‖fderiv ℝ (fun z : ExperimentHistory (Fin 1 → ℝ) ℝ k × (Fin 1 → ℝ) ↦
      benchGaussKernel k z.1 z.2 y) u‖ ≤
      (20 * Real.exp 1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 8 : ℝ) * y ^ 2) := by
  have hdiff : DifferentiableAt ℝ (fun z : ExperimentHistory (Fin 1 → ℝ) ℝ k × (Fin 1 → ℝ) ↦
      benchGaussMean k z.1 z.2) u := (benchGaussMean_contDiff k).differentiable one_ne_zero u
  have hle1 := fderiv_gaussianPDFReal_norm_le u hdiff (abs_benchGaussMean_lt k u.1 u.2).le
    (fderiv_benchGaussMean_norm_le k u) y
  exact hle1.trans (gaussian_deriv_dom_bound _ (abs_benchGaussMean_lt k u.1 u.2).le y)

private lemma benchPolicyParam_contDiff (k : Fin 2) :
    ContDiff ℝ 1 (fun q : (Fin 1 → ℝ) × ExperimentHistory (Fin 1 → ℝ) ℝ k.val ↦
      benchPolicyParam k q.1 q.2) := by
  fin_cases k
  · refine contDiff_pi.mpr fun _ ↦ Real.contDiff_tanh.comp ?_
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).contDiff.comp
      contDiff_fst
  · refine contDiff_pi.mpr fun _ ↦ Real.contDiff_tanh.comp ?_
    have hw0 : ContDiff ℝ 1 (fun q : (Fin 1 → ℝ) × ExperimentHistory (Fin 1 → ℝ) ℝ 1 ↦ q.1 0) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).contDiff.comp contDiff_fst
    have hx0 : ContDiff ℝ 1 (fun q : (Fin 1 → ℝ) × ExperimentHistory (Fin 1 → ℝ) ℝ 1 ↦
        (q.2 0).2) :=
      ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ℝ).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ (Fin 1 → ℝ) × ℝ) 0)).contDiff.comp
        contDiff_snd
    exact hw0.add (Real.contDiff_tanh.comp hx0)

private lemma norm_pi_const_clm_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E →L[ℝ] ℝ} {C : ℝ} (hC : 0 ≤ C) (hL : ‖L‖ ≤ C) :
    ‖ContinuousLinearMap.pi (fun _ : Fin 1 ↦ L)‖ ≤ C :=
  ContinuousLinearMap.norm_pi_le_of_le (fun _ ↦ hL) hC

private lemma benchPolicyParam_fderiv_norm_le (k : Fin 2)
    (w : Fin 1 → ℝ) (x : ExperimentHistory (Fin 1 → ℝ) ℝ k.val) :
    ‖fderiv ℝ (fun q : (Fin 1 → ℝ) × ExperimentHistory (Fin 1 → ℝ) ℝ k.val ↦
      benchPolicyParam k q.1 q.2) (w, x)‖ ≤ 2 := by
  rcases k with ⟨k_val, hk⟩
  interval_cases k_val
  · let pw : ((Fin 1 → ℝ) × ExperimentHistory (Fin 1 → ℝ) ℝ 0) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
        (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (ExperimentHistory (Fin 1 → ℝ) ℝ 0))
    have hpw : ‖pw‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      rw [one_mul]
      calc ‖pw v‖ = |v.1 0| := Real.norm_eq_abs _
        _ ≤ ‖v.1‖ := norm_le_pi_norm v.1 0
        _ ≤ ‖v‖ := le_max_left _ _
    have hfd_s := (Real.hasDerivAt_tanh (pw (w, x))).hasFDerivAt.comp (w, x) pw.hasFDerivAt
    have hfd : HasFDerivAt (fun q : (Fin 1 → ℝ) × ExperimentHistory (Fin 1 → ℝ) ℝ 0 ↦
        benchPolicyParam 0 q.1 q.2)
        (ContinuousLinearMap.pi fun _ : Fin 1 ↦
          (ContinuousLinearMap.toSpanSingleton ℝ (1 / Real.cosh (pw (w, x)) ^ 2)).comp pw)
        (w, x) :=
      hasFDerivAt_pi.mpr fun _ ↦ hfd_s
    change ‖fderiv ℝ (fun q : (Fin 1 → ℝ) × ExperimentHistory (Fin 1 → ℝ) ℝ 0 ↦
        benchPolicyParam 0 q.1 q.2) (w, x)‖ ≤ 2
    rw [hfd.fderiv]
    refine norm_pi_const_clm_le zero_le_two ((opNorm_toSpanSingleton_comp_le _ _).trans ?_)
    rw [abs_of_pos (inv_cosh_sq_pos _)]
    exact ((mul_le_mul (inv_cosh_sq_le_one _) hpw (norm_nonneg _) zero_le_one).trans_eq
      (one_mul 1)).trans (by norm_num)
  · let pw : ((Fin 1 → ℝ) × ExperimentHistory (Fin 1 → ℝ) ℝ 1) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
        (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (ExperimentHistory (Fin 1 → ℝ) ℝ 1))
    let px : ((Fin 1 → ℝ) × ExperimentHistory (Fin 1 → ℝ) ℝ 1) →L[ℝ] ℝ :=
      ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ℝ).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ (Fin 1 → ℝ) × ℝ) 0)).comp
        (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (ExperimentHistory (Fin 1 → ℝ) ℝ 1))
    have hpw : ‖pw‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      rw [one_mul]
      calc ‖pw v‖ = |v.1 0| := Real.norm_eq_abs _
        _ ≤ ‖v.1‖ := norm_le_pi_norm v.1 0
        _ ≤ ‖v‖ := le_max_left _ _
    have hpx : ‖px‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      rw [one_mul]
      calc ‖px v‖ = |(v.2 0).2| := Real.norm_eq_abs _
        _ ≤ ‖v.2 0‖ := le_max_right _ _
        _ ≤ ‖v.2‖ := norm_le_pi_norm v.2 0
        _ ≤ ‖v‖ := le_max_right _ _
    let c₁ : ℝ := 1 / Real.cosh (px (w, x)) ^ 2
    have hc₁ : |c₁| ≤ 1 := by rw [abs_of_pos (inv_cosh_sq_pos _)]; exact inv_cosh_sq_le_one _
    have hsum : HasFDerivAt (fun q : (Fin 1 → ℝ) × ExperimentHistory (Fin 1 → ℝ) ℝ 1 ↦
        pw q + Real.tanh (px q))
        (pw + (ContinuousLinearMap.toSpanSingleton ℝ c₁).comp px) (w, x) :=
      pw.hasFDerivAt.fun_add ((Real.hasDerivAt_tanh (px (w, x))).hasFDerivAt.comp (w, x)
        px.hasFDerivAt)
    have hfd_s := (Real.hasDerivAt_tanh (pw (w, x) + Real.tanh (px (w, x)))).hasFDerivAt.comp
      (w, x) hsum
    have hfd : HasFDerivAt (fun q : (Fin 1 → ℝ) × ExperimentHistory (Fin 1 → ℝ) ℝ 1 ↦
        benchPolicyParam 1 q.1 q.2)
        (ContinuousLinearMap.pi fun _ : Fin 1 ↦
          (ContinuousLinearMap.toSpanSingleton ℝ
            (1 / Real.cosh (pw (w, x) + Real.tanh (px (w, x))) ^ 2)).comp
            (pw + (ContinuousLinearMap.toSpanSingleton ℝ c₁).comp px))
        (w, x) :=
      hasFDerivAt_pi.mpr fun _ ↦ hfd_s
    change ‖fderiv ℝ (fun q : (Fin 1 → ℝ) × ExperimentHistory (Fin 1 → ℝ) ℝ 1 ↦
        benchPolicyParam 1 q.1 q.2) (w, x)‖ ≤ 2
    rw [hfd.fderiv]
    refine norm_pi_const_clm_le zero_le_two ((opNorm_toSpanSingleton_comp_le _ _).trans ?_)
    rw [abs_of_pos (inv_cosh_sq_pos _)]
    have hL2 : ‖pw + (ContinuousLinearMap.toSpanSingleton ℝ c₁).comp px‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      have h2 := (opNorm_toSpanSingleton_comp_le c₁ px).trans
        ((mul_le_mul hc₁ hpx (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
      linarith [hpw, h2]
    exact (mul_le_mul (inv_cosh_sq_le_one _) hL2 (norm_nonneg _) zero_le_one).trans_eq (one_mul 2)

private lemma benchGTerm_contDiff : ContDiff ℝ 1 benchGTerm := by
  have h0 : ContDiff ℝ 1 (fun x₂ : ExperimentHistory (Fin 1 → ℝ) ℝ 2 ↦ (x₂ 0).2) :=
    ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ℝ).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ (Fin 1 → ℝ) × ℝ) 0)).contDiff
  have h1 : ContDiff ℝ 1 (fun x₂ : ExperimentHistory (Fin 1 → ℝ) ℝ 2 ↦ (x₂ 1).2) :=
    ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ℝ).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ (Fin 1 → ℝ) × ℝ) 1)).contDiff
  exact (Real.contDiff_tanh.comp h0).add (Real.contDiff_tanh.comp h1)

private lemma benchGTerm_fderiv_norm_le (x₂ : ExperimentHistory (Fin 1 → ℝ) ℝ 2) :
    ‖fderiv ℝ benchGTerm x₂‖ ≤ 2 := by
  let p0 : ExperimentHistory (Fin 1 → ℝ) ℝ 2 →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ℝ).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ (Fin 1 → ℝ) × ℝ) 0)
  let p1 : ExperimentHistory (Fin 1 → ℝ) ℝ 2 →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ℝ).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ (Fin 1 → ℝ) × ℝ) 1)
  have hp0 : ‖p0‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul]; exact (le_max_right ‖(v 0).1‖ ‖(v 0).2‖).trans (norm_le_pi_norm v 0)
  have hp1 : ‖p1‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul]; exact (le_max_right ‖(v 1).1‖ ‖(v 1).2‖).trans (norm_le_pi_norm v 1)
  have hfd0 := (Real.hasDerivAt_tanh (p0 x₂)).hasFDerivAt.comp x₂ p0.hasFDerivAt
  have hfd1 := (Real.hasDerivAt_tanh (p1 x₂)).hasFDerivAt.comp x₂ p1.hasFDerivAt
  have hfun : benchGTerm = (Real.tanh ∘ p0) + (Real.tanh ∘ p1) := rfl
  rw [hfun, (hfd0.add hfd1).fderiv]
  refine (norm_add_le _ _).trans ?_
  have hn0 : ‖(ContinuousLinearMap.toSpanSingleton ℝ (1 / Real.cosh (p0 x₂) ^ 2)).comp p0‖ ≤ 1 :=
    (opNorm_toSpanSingleton_comp_le _ _).trans (by
      rw [abs_of_pos (inv_cosh_sq_pos _)]
      exact (mul_le_mul (inv_cosh_sq_le_one _) hp0 (norm_nonneg _) zero_le_one).trans_eq
        (one_mul 1))
  have hn1 : ‖(ContinuousLinearMap.toSpanSingleton ℝ (1 / Real.cosh (p1 x₂) ^ 2)).comp p1‖ ≤ 1 :=
    (opNorm_toSpanSingleton_comp_le _ _).trans (by
      rw [abs_of_pos (inv_cosh_sq_pos _)]
      exact (mul_le_mul (inv_cosh_sq_le_one _) hp1 (norm_nonneg _) zero_le_one).trans_eq
        (one_mul 1))
  linarith

private lemma benchGTerm_bound (x₂ : ExperimentHistory (Fin 1 → ℝ) ℝ 2) :
    |benchGTerm x₂| ≤ 2 := by
  have h0 : |Real.tanh (x₂ 0).2| < 1 := abs_tanh_lt_one _
  have h1 : |Real.tanh (x₂ 1).2| < 1 := abs_tanh_lt_one _
  rw [benchGTerm_def]
  exact (abs_add_le _ _).trans (by linarith)

private lemma bench_two_stage_obj_eq (t : ℝ) :
    let U : (Fin 1 → ℝ) → ℝ := fun w ↦
      mdpDensityObjective volume benchGaussKernel (fun _ _ _ _ ↦ 0) benchGTerm
        (unifiedParamPolicySeq benchPolicyParam w)
    U ![t] =
      ∫ y : Fin 2 → ℝ,
        (Real.tanh (y 0) + Real.tanh (y 1)) *
          (ProbabilityTheory.gaussianPDFReal (Real.tanh (Real.tanh t)) 1 (y 0) *
           ProbabilityTheory.gaussianPDFReal
             (Real.tanh (Real.tanh (t + Real.tanh (y 0)) + Real.tanh (y 0))) 1 (y 1)) := by
  intro U
  dsimp only [U]
  rw [mdpDensityObjective_def]
  refine integral_congr_ae (ae_of_all _ fun y_seq ↦ ?_)
  have hx0 : rolloutHistory (unifiedParamPolicySeq benchPolicyParam ![t]) y_seq 0 (by omega) =
      emptyHistory (Fin 1 → ℝ) ℝ := rolloutHistory_zero _ _
  have hx1 : rolloutHistory (unifiedParamPolicySeq benchPolicyParam ![t]) y_seq 1 (by omega) =
      mdpTransition (emptyHistory (Fin 1 → ℝ) ℝ) (fun _ ↦ Real.tanh t) (y_seq 0) := by
    rw [rolloutHistory_succ]; simp [hx0, unifiedParamPolicySeq_apply, benchPolicyParam_zero]
  have hx1_snd :
      (rolloutHistory (unifiedParamPolicySeq benchPolicyParam ![t]) y_seq 1 (by omega) 0).2 =
        y_seq 0 := by
    rw [hx1]
    exact congrArg Prod.snd (mdpTransition_last (emptyHistory (Fin 1 → ℝ) ℝ) _ (y_seq 0))
  have hx2 : rolloutHistory (unifiedParamPolicySeq benchPolicyParam ![t]) y_seq 2 le_rfl =
      mdpTransition
        (rolloutHistory (unifiedParamPolicySeq benchPolicyParam ![t]) y_seq 1 (by omega))
        (fun _ ↦ Real.tanh (t + Real.tanh (y_seq 0))) (y_seq 1) := by
    rw [rolloutHistory_succ]; congr 1
    simp [unifiedParamPolicySeq_apply, benchPolicyParam_one, hx1_snd]
  have hx2_0 :
      (rolloutHistory (unifiedParamPolicySeq benchPolicyParam ![t]) y_seq 2 le_rfl 0).2 =
        y_seq 0 := by
    rw [hx2]
    have h0 := congrArg Prod.snd (mdpTransition_castSucc
      (rolloutHistory (unifiedParamPolicySeq benchPolicyParam ![t]) y_seq 1 (by omega))
      (fun _ ↦ Real.tanh (t + Real.tanh (y_seq 0))) (y_seq 1) 0)
    exact h0.trans hx1_snd
  have hx2_1 :
      (rolloutHistory (unifiedParamPolicySeq benchPolicyParam ![t]) y_seq 2 le_rfl 1).2 =
        y_seq 1 := by
    rw [hx2]
    exact congrArg Prod.snd (mdpTransition_last _ _ _)
  have hep : episodeReturn (fun _ _ _ _ ↦ 0) benchGTerm
      (unifiedParamPolicySeq benchPolicyParam ![t]) y_seq =
      Real.tanh (y_seq 0) + Real.tanh (y_seq 1) := by
    simp only [episodeReturn_def, Finset.sum_const_zero, zero_add, benchGTerm_def, hx2_0, hx2_1]
  have hdens : trajDensity benchGaussKernel (unifiedParamPolicySeq benchPolicyParam ![t]) y_seq =
      ProbabilityTheory.gaussianPDFReal (Real.tanh (Real.tanh t)) 1 (y_seq 0) *
      ProbabilityTheory.gaussianPDFReal
        (Real.tanh (Real.tanh (t + Real.tanh (y_seq 0)) + Real.tanh (y_seq 0))) 1 (y_seq 1) := by
    rw [trajDensity_def, Fin.prod_univ_two]
    simp only [Fin.val_zero, Fin.val_one, unifiedParamPolicySeq_apply, benchPolicyParam_zero,
      benchPolicyParam_one, benchGaussKernel_def]
    have hm0 : benchGaussMean 0
        (rolloutHistory (unifiedParamPolicySeq benchPolicyParam ![t]) y_seq 0 (by omega))
        (fun _ ↦ Real.tanh (![t] 0)) = Real.tanh (Real.tanh t) := rfl
    have hm1 : benchGaussMean 1
        (rolloutHistory (unifiedParamPolicySeq benchPolicyParam ![t]) y_seq 1 (by omega))
        (fun _ ↦ Real.tanh (![t] 0 + Real.tanh
          (rolloutHistory (unifiedParamPolicySeq benchPolicyParam ![t]) y_seq 1 (by omega) 0).2)) =
        Real.tanh (Real.tanh (t + Real.tanh (y_seq 0)) + Real.tanh (y_seq 0)) := by
      rw [benchGaussMean_succ]
      have hfin0 : (⟨0, Nat.zero_lt_succ 0⟩ : Fin 1) = 0 := rfl
      rw [hfin0, hx1_snd]; simp
    rw [hm0, hm1]
  dsimp only
  rw [hep, hdens]

private lemma integrable_tanh_add_tanh_mul_gaussProd (μ₀ : ℝ) (μ₁ : ℝ → ℝ)
    (hμ₁ : Measurable μ₁) :
    Integrable (fun z : ℝ × ℝ ↦ (Real.tanh z.1 + Real.tanh z.2) *
      (ProbabilityTheory.gaussianPDFReal μ₀ 1 z.1 *
       ProbabilityTheory.gaussianPDFReal (μ₁ z.1) 1 z.2))
      (volume.prod volume) := by
  let g₀ : ℝ → ℝ := fun x ↦ ProbabilityTheory.gaussianPDFReal μ₀ 1 x
  let G : ℝ → ℝ → ℝ := fun x y ↦ ProbabilityTheory.gaussianPDFReal (μ₁ x) 1 y
  have hg₀_m : Measurable g₀ := ProbabilityTheory.measurable_gaussianPDFReal μ₀ 1
  have hG_m : Measurable (Function.uncurry G) :=
    ProbabilityTheory.measurable_uncurry_gaussianPDFReal.comp
      ((hμ₁.comp measurable_fst).prodMk (measurable_const.prodMk measurable_snd))
  have hf_m : Measurable fun z : ℝ × ℝ ↦ (Real.tanh z.1 + Real.tanh z.2) * (g₀ z.1 * G z.1 z.2) :=
    ((Real.continuous_tanh.measurable.comp measurable_fst).add
      (Real.continuous_tanh.measurable.comp measurable_snd)).mul
      ((hg₀_m.comp measurable_fst).mul hG_m)
  refine ⟨hf_m.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have h_enorm_le : ∀ z : ℝ × ℝ,
      ‖(Real.tanh z.1 + Real.tanh z.2) * (g₀ z.1 * G z.1 z.2)‖ₑ ≤
        ENNReal.ofReal (2 * (g₀ z.1 * G z.1 z.2)) := fun z ↦ by
    have hnn : 0 ≤ g₀ z.1 * G z.1 z.2 := mul_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)
      (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)
    rw [← eNorm_norm, Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (mul_nonneg (abs_nonneg _) hnn)]
    have h2 : |Real.tanh z.1 + Real.tanh z.2| ≤ 2 := by
      have h1a : |Real.tanh z.1| < 1 := abs_tanh_lt_one z.1
      have h1b : |Real.tanh z.2| < 1 := abs_tanh_lt_one z.2
      exact (abs_add_le _ _).trans (by linarith)
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h2 hnn)
  refine lt_of_le_of_lt (lintegral_mono h_enorm_le) ?_
  have hdom_m : Measurable fun z : ℝ × ℝ ↦ ENNReal.ofReal (2 * (g₀ z.1 * G z.1 z.2)) :=
    (measurable_const.mul ((hg₀_m.comp measurable_fst).mul hG_m)).ennreal_ofReal
  rw [lintegral_prod _ hdom_m.aemeasurable]
  have hinner : ∀ x : ℝ, (∫⁻ y : ℝ, ENNReal.ofReal (2 * (g₀ x * G x y))) =
      ENNReal.ofReal (2 * g₀ x) := fun x ↦ by
    have heq : (fun y : ℝ ↦ ENNReal.ofReal (2 * (g₀ x * G x y))) =
        fun y ↦ ENNReal.ofReal (2 * g₀ x) * ENNReal.ofReal (G x y) := funext fun y ↦ by
      rw [← ENNReal.ofReal_mul (mul_nonneg zero_le_two
        (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)), mul_assoc]
    rw [heq, lintegral_const_mul _
        (ProbabilityTheory.measurable_gaussianPDFReal (μ₁ x) 1).ennreal_ofReal,
      ProbabilityTheory.lintegral_gaussianPDFReal_eq_one (μ₁ x) one_ne_zero, mul_one]
  simp_rw [hinner]
  have htwo_g : (fun x : ℝ ↦ ENNReal.ofReal (2 * g₀ x)) =
      fun x ↦ ENNReal.ofReal 2 * ENNReal.ofReal (g₀ x) := funext fun x ↦ by
    rw [← ENNReal.ofReal_mul zero_le_two]
  rw [htwo_g, lintegral_const_mul _ hg₀_m.ennreal_ofReal,
    ProbabilityTheory.lintegral_gaussianPDFReal_eq_one μ₀ one_ne_zero, mul_one]
  exact ENNReal.ofReal_lt_top

private lemma continuous_gaussianPDFReal_one (μ : ℝ) :
    Continuous (ProbabilityTheory.gaussianPDFReal μ 1) := by
  have hfn : ProbabilityTheory.gaussianPDFReal μ 1 =
      fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x - μ) ^ 2 / 2) := by
    ext x; simp [ProbabilityTheory.gaussianPDFReal_def]
  rw [hfn]
  exact continuous_const.mul (Real.continuous_exp.comp (by fun_prop))

private lemma integral_tanh_gaussian (m : ℝ) :
    HasDerivAt (fun x : ℝ ↦ ∫ z : ℝ, Real.tanh (z + x) *
        ProbabilityTheory.gaussianPDFReal 0 1 z)
      (∫ z : ℝ, (1 / Real.cosh (z + m) ^ 2) *
        ProbabilityTheory.gaussianPDFReal 0 1 z) m ∧
    ∫ y : ℝ, Real.tanh y * ProbabilityTheory.gaussianPDFReal m 1 y =
      ∫ z : ℝ, Real.tanh (z + m) * ProbabilityTheory.gaussianPDFReal 0 1 z := by
  let F : ℝ → ℝ → ℝ := fun x z ↦
    Real.tanh (z + x) * ProbabilityTheory.gaussianPDFReal 0 1 z
  let F' : ℝ → ℝ → ℝ := fun x z ↦
    (1 / Real.cosh (z + x) ^ 2) * ProbabilityTheory.gaussianPDFReal 0 1 z
  have hF_meas : ∀ x : ℝ, AEStronglyMeasurable (F x) volume := fun x ↦
    ((Real.continuous_tanh.comp (continuous_id.add continuous_const)).mul
      (continuous_gaussianPDFReal_one 0)).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' m) volume :=
    ((continuous_const.div ((Real.continuous_cosh.comp (continuous_id.add continuous_const)).pow 2)
        fun z ↦ (sq_pos_of_pos (Real.cosh_pos _)).ne').mul
      (continuous_gaussianPDFReal_one 0)).aestronglyMeasurable
  have hF_int : Integrable (F m) volume := by
    refine (ProbabilityTheory.integrable_gaussianPDFReal 0 1).mono' (hF_meas m)
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)]
    have ht : |Real.tanh (z + m)| ≤ 1 := (abs_tanh_lt_one _).le
    exact (mul_le_mul_of_nonneg_right ht (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)).trans_eq
      (one_mul _)
  have hdom : ∀ᵐ z ∂volume, ∀ x ∈ Set.univ, ‖F' x z‖ ≤ ProbabilityTheory.gaussianPDFReal 0 1 z :=
    ae_of_all _ fun z x _ ↦ by
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _),
        abs_of_pos (inv_cosh_sq_pos _)]
      exact (mul_le_mul_of_nonneg_right (inv_cosh_sq_le_one _)
        (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)).trans_eq (one_mul _)
  have hdiff : ∀ᵐ z ∂volume, ∀ x ∈ Set.univ, HasDerivAt (fun x ↦ F x z) (F' x z) x :=
    ae_of_all _ fun z x _ ↦ by
      have hin : HasDerivAt (fun t : ℝ ↦ z + t) 1 x := by
        simpa using (hasDerivAt_id x).const_add z
      have ht := (Real.hasDerivAt_tanh (z + x)).comp x hin
      simpa [F, F'] using ht.mul_const (ProbabilityTheory.gaussianPDFReal 0 1 z)
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem
    (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas hdom
    (ProbabilityTheory.integrable_gaussianPDFReal 0 1) hdiff).2
  have hshift : (∫ y : ℝ, Real.tanh y * ProbabilityTheory.gaussianPDFReal m 1 y) =
      ∫ z : ℝ, Real.tanh (z + m) * ProbabilityTheory.gaussianPDFReal 0 1 z := by
    rw [← MeasureTheory.integral_add_right_eq_self
      (fun y : ℝ ↦ Real.tanh y * ProbabilityTheory.gaussianPDFReal m 1 y) m]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    have hpdf : ProbabilityTheory.gaussianPDFReal m 1 (z + m) =
        ProbabilityTheory.gaussianPDFReal 0 1 z := by
      simp [ProbabilityTheory.gaussianPDFReal_def]
    dsimp only
    rw [hpdf]
  exact ⟨hderiv, hshift⟩

private lemma deriv_integral_tanh_gaussian_pos (m : ℝ) :
    0 < deriv (fun x : ℝ ↦ ∫ y : ℝ, Real.tanh y * ProbabilityTheory.gaussianPDFReal x 1 y) m := by
  have heq : (fun x : ℝ ↦ ∫ y : ℝ, Real.tanh y * ProbabilityTheory.gaussianPDFReal x 1 y) =
      fun x : ℝ ↦ ∫ z : ℝ, Real.tanh (z + x) * ProbabilityTheory.gaussianPDFReal 0 1 z :=
    funext fun x ↦ (integral_tanh_gaussian x).2
  rw [heq, (integral_tanh_gaussian m).1.deriv]
  let f : ℝ → ℝ := fun z ↦ (1 / Real.cosh (z + m) ^ 2) * ProbabilityTheory.gaussianPDFReal 0 1 z
  have hf_cont : Continuous f :=
    (continuous_const.div ((Real.continuous_cosh.comp (continuous_id.add continuous_const)).pow 2)
      fun z ↦ (sq_pos_of_pos (Real.cosh_pos _)).ne').mul (continuous_gaussianPDFReal_one 0)
  have hf_pos : ∀ z, 0 < f z := fun z ↦
    mul_pos (inv_cosh_sq_pos _) (ProbabilityTheory.gaussianPDFReal_pos 0 1 z one_ne_zero)
  have hf_int : Integrable f volume := by
    refine (ProbabilityTheory.integrable_gaussianPDFReal 0 1).mono' hf_cont.aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (hf_pos z)]
    exact (mul_le_mul_of_nonneg_right (inv_cosh_sq_le_one _)
      (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)).trans_eq (one_mul _)
  exact MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero hf_cont hf_int
    (fun z ↦ (hf_pos z).le) (hf_pos 0).ne'

/-- **Concrete non-degenerate two-stage Gaussian-observation MDP benchmark** for Section 3.1
(`\eqref{eq: policy gradient}`, `\eqref{eq: MC policy gradient}`, and Algorithm 1 actor gradient
ascent): satisfies all regularity hypotheses of `coordGrad_mdpDensityObjective_unified`,
`integral_mcPolicyGradEstimator_eq_coordGrad`, `integral_norm_sq_mcPolicyGradEstimator_sub_le`, and
`strict_ascent_actorGradientAscentStep`, achieves strictly positive policy gradient
`0 < deriv (fun t ↦ U ![t]) 0` at `w₀ = 0`, yields unbiased `M`-sample MC policy-gradient
estimators with explicit `O(1/M)` MSE bound, and proves local strict ascent along exact
policy gradient updates. -/
theorem benchmark_two_stage_gaussian_dpg :
    let U : (Fin 1 → ℝ) → ℝ := fun w ↦
      mdpDensityObjective volume benchGaussKernel (fun _ _ _ _ ↦ 0) benchGTerm
        (unifiedParamPolicySeq benchPolicyParam w)
    let w₀ : Fin 1 → ℝ := 0
    let π₀ := unifiedParamPolicySeq benchPolicyParam w₀
    DifferentiableAt ℝ U w₀ ∧
    0 < deriv (fun t : ℝ ↦ U ![t]) 0 ∧
    coordGrad U w₀ ≠ 0 ∧
    (∀ M : ℕ, 0 < M →
      ∫ y_batch, mcPolicyGradEstimator volume benchGaussKernel (fun _ _ _ _ ↦ 0)
          benchGTerm benchPolicyParam w₀ y_batch
          ∂(Measure.pi fun _ : Fin M ↦ trajMeasure volume benchGaussKernel π₀) =
        coordGrad U w₀) ∧
    (∃ C_grad : ℝ, 0 ≤ C_grad ∧ ∀ M : ℕ, 0 < M →
      (∫ y_batch, ‖WithLp.toLp 2 (mcPolicyGradEstimator volume benchGaussKernel
            (fun _ _ _ _ ↦ 0) benchGTerm benchPolicyParam w₀ y_batch - coordGrad U w₀)‖ ^ 2
            ∂(Measure.pi fun _ : Fin M ↦ trajMeasure volume benchGaussKernel π₀)) ≤
          C_grad / (M : ℝ)) ∧
    (∃ lr₀ > 0, ∀ lr ∈ Set.Ioo 0 lr₀,
      U w₀ < U (actorGradientAscentStep w₀ (coordGrad U w₀) lr)) := by
  intro U w₀ π₀
  have hp_meas := benchGaussKernel_meas
  have hp_nn : ∀ k x d y, 0 ≤ benchGaussKernel k x d y := fun k x d y ↦
    ProbabilityTheory.gaussianPDFReal_nonneg _ 1 y
  have hp_int : ∀ k x d, Integrable (benchGaussKernel k x d) volume := fun k x d ↦
    ProbabilityTheory.integrable_gaussianPDFReal _ 1
  have hp_norm : ∀ k x d, ∫ y, benchGaussKernel k x d y ∂volume = 1 := fun k x d ↦
    ProbabilityTheory.integral_gaussianPDFReal_eq_one _ one_ne_zero
  have hp_cd := benchGaussKernel_contDiff
  have hp'_meas : ∀ k (u : ExperimentHistory (Fin 1 → ℝ) ℝ k × (Fin 1 → ℝ)),
      AEStronglyMeasurable (fun y ↦ fderiv ℝ (fun z : ExperimentHistory (Fin 1 → ℝ) ℝ k ×
        (Fin 1 → ℝ) ↦ benchGaussKernel k z.1 z.2 y) u) volume := fun k u ↦ by
    have hmean_diff : DifferentiableAt ℝ
        (fun z : ExperimentHistory (Fin 1 → ℝ) ℝ k × (Fin 1 → ℝ) ↦ benchGaussMean k z.1 z.2) u :=
      (benchGaussMean_contDiff k).differentiable one_ne_zero u
    let L : (ExperimentHistory (Fin 1 → ℝ) ℝ k × (Fin 1 → ℝ)) →L[ℝ] ℝ :=
      fderiv ℝ (fun z : ExperimentHistory (Fin 1 → ℝ) ℝ k × (Fin 1 → ℝ) ↦
        benchGaussMean k z.1 z.2) u
    have hfeq : (fun y : ℝ ↦ fderiv ℝ (fun z : ExperimentHistory (Fin 1 → ℝ) ℝ k × (Fin 1 → ℝ) ↦
        benchGaussKernel k z.1 z.2 y) u) =
        fun y ↦ (ContinuousLinearMap.toSpanSingleton ℝ
          ((y - benchGaussMean k u.1 u.2) * benchGaussKernel k u.1 u.2 y)).comp L := by
      refine funext fun y ↦ ContinuousLinearMap.ext fun v ↦ ?_
      have hcomp := (hasDerivAt_gaussianPDFReal_mean (benchGaussMean k u.1 u.2) y).hasFDerivAt.comp
        u hmean_diff.hasFDerivAt
      have hfn : (fun z : ExperimentHistory (Fin 1 → ℝ) ℝ k × (Fin 1 → ℝ) ↦
          benchGaussKernel k z.1 z.2 y) =
          (fun m : ℝ ↦ ProbabilityTheory.gaussianPDFReal m 1 y) ∘
            (fun z : ExperimentHistory (Fin 1 → ℝ) ℝ k × (Fin 1 → ℝ) ↦
              benchGaussMean k z.1 z.2) := rfl
      rw [hfn, hcomp.fderiv]
      rfl
    rw [hfeq]
    have hcont_c : Continuous fun y : ℝ ↦
        (y - benchGaussMean k u.1 u.2) * benchGaussKernel k u.1 u.2 y :=
      (continuous_id.sub continuous_const).mul (continuous_gaussianPDFReal_one _)
    let compL := (ContinuousLinearMap.compL ℝ
        (ExperimentHistory (Fin 1 → ℝ) ℝ k × (Fin 1 → ℝ)) ℝ ℝ).flip L
    have hcont_s : Continuous fun y : ℝ ↦
        ContinuousLinearMap.toSpanSingleton ℝ
          ((y - benchGaussMean k u.1 u.2) * benchGaussKernel k u.1 u.2 y) :=
      (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.comp hcont_c
    exact (compL.continuous.comp hcont_s).aestronglyMeasurable
  have hp_loc : ∀ k (u₀ : ExperimentHistory (Fin 1 → ℝ) ℝ k × (Fin 1 → ℝ)),
      ∃ δ > 0, ∃ Φ : ℝ → ℝ, Integrable Φ volume ∧ ∀ u ∈ Metric.ball u₀ δ, ∀ y,
        ‖fderiv ℝ (fun z : ExperimentHistory (Fin 1 → ℝ) ℝ k × (Fin 1 → ℝ) ↦
          benchGaussKernel k z.1 z.2 y) u‖ ≤ Φ y := fun k u₀ ↦
    ⟨1, zero_lt_one,
      fun y ↦ (20 * Real.exp 1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 8 : ℝ) * y ^ 2),
      integrable_gaussian_deriv_dom, fun u _ y ↦ benchGaussKernel_score_dom k u y⟩
  let M_p : ℝ := (20 * Real.exp 1 / Real.sqrt (2 * Real.pi)) *
    ∫ y : ℝ, Real.exp (-(1 / 8 : ℝ) * y ^ 2) ∂volume
  have hp_score_bdd : ∀ k x d,
      ∫ y, ‖fderiv ℝ (fun z : ExperimentHistory (Fin 1 → ℝ) ℝ k × (Fin 1 → ℝ) ↦
        benchGaussKernel k z.1 z.2 y) (x, d)‖ ∂volume ≤ M_p := fun k x d ↦ by
    have hnorm_int : Integrable (fun y : ℝ ↦
        ‖fderiv ℝ (fun z : ExperimentHistory (Fin 1 → ℝ) ℝ k × (Fin 1 → ℝ) ↦
          benchGaussKernel k z.1 z.2 y) (x, d)‖) volume :=
      integrable_gaussian_deriv_dom.mono' (hp'_meas k (x, d)).norm
        (ae_of_all _ fun y ↦ by
          simpa [Real.norm_eq_abs] using benchGaussKernel_score_dom k (x, d) y)
    refine (integral_mono hnorm_int integrable_gaussian_deriv_dom
      (fun y ↦ benchGaussKernel_score_dom k (x, d) y)).trans_eq ?_
    exact integral_const_mul _ _
  have hg_meas : ∀ k, Measurable fun q : ExperimentHistory (Fin 1 → ℝ) ℝ k ×
      (Fin 1 → ℝ) × ℝ ↦ (0 : ℝ) := fun _ ↦ measurable_const
  have hg_cd : ∀ k (_y : ℝ), ContDiff ℝ 1 (fun _ : ExperimentHistory (Fin 1 → ℝ) ℝ k ×
      (Fin 1 → ℝ) ↦ (0 : ℝ)) := fun _ _ ↦ contDiff_const
  have hg'_meas : ∀ k (_u : ExperimentHistory (Fin 1 → ℝ) ℝ k × (Fin 1 → ℝ)),
      AEStronglyMeasurable (fun _ : ℝ ↦ fderiv ℝ (fun _ : ExperimentHistory (Fin 1 → ℝ) ℝ k ×
        (Fin 1 → ℝ) ↦ (0 : ℝ)) _u) volume := fun _ _ ↦ aestronglyMeasurable_const
  have hg_bdd : ∀ (k : ℕ) (_x : ExperimentHistory (Fin 1 → ℝ) ℝ k) (_d : Fin 1 → ℝ) (_y : ℝ),
      |(0 : ℝ)| ≤ (2 : ℝ) := fun _ _ _ _ ↦ by norm_num
  have hgTerm_bdd : ∀ x₂, |benchGTerm x₂| ≤ (2 : ℝ) := benchGTerm_bound
  have hg'_bdd : ∀ (k : ℕ) (u : ExperimentHistory (Fin 1 → ℝ) ℝ k × (Fin 1 → ℝ)) (_y : ℝ),
      ‖fderiv ℝ (fun _ : ExperimentHistory (Fin 1 → ℝ) ℝ k × (Fin 1 → ℝ) ↦ (0 : ℝ)) u‖ ≤
        (2 : ℝ) := fun _ _ _ ↦ by simp
  have hπ_cd := benchPolicyParam_contDiff
  have hπ'_bdd : ∀ (k : Fin 2), ∀ w ∈ Metric.ball w₀ 1, ∀ x,
      ‖fderiv ℝ (fun q : (Fin 1 → ℝ) × ExperimentHistory (Fin 1 → ℝ) ℝ k.val ↦
        benchPolicyParam k q.1 q.2) (w, x)‖ ≤ (2 : ℝ) := fun k w _ x ↦
    benchPolicyParam_fderiv_norm_le k w x
  obtain ⟨hdiff, _, _⟩ := coordGrad_mdpDensityObjective_unified volume hp_meas hp_nn hp_int hp_norm
    hp_cd hp'_meas hp_loc hp_score_bdd hg_meas hg_cd hg'_meas benchGTerm_contDiff hg_bdd
    hgTerm_bdd hg'_bdd benchGTerm_fderiv_norm_le hπ_cd w₀ hπ'_bdd
  have hderiv_pos : 0 < deriv (fun t : ℝ ↦ U ![t]) 0 := by
    let φ : ℝ → ℝ := ProbabilityTheory.gaussianPDFReal 0 1
    let μ₀ : ℝ → ℝ := fun t ↦ Real.tanh (Real.tanh t)
    let μ₁ : ℝ → ℝ → ℝ := fun t z₀ ↦
      Real.tanh (Real.tanh (t + Real.tanh (z₀ + μ₀ t)) + Real.tanh (z₀ + μ₀ t))
    let F : ℝ → ℝ → ℝ := fun t z₀ ↦
      (Real.tanh (z₀ + μ₀ t) + ∫ z₁ : ℝ, Real.tanh (z₁ + μ₁ t z₀) * φ z₁) * φ z₀
    have hU_eq : ∀ t : ℝ, U ![t] = ∫ z₀ : ℝ, F t z₀ := fun t ↦ by
      dsimp only [U]
      have hU_obj : mdpDensityObjective volume benchGaussKernel (fun _ _ _ _ ↦ 0) benchGTerm
          (unifiedParamPolicySeq benchPolicyParam ![t]) =
          ∫ y : Fin 2 → ℝ, (Real.tanh (y 0) + Real.tanh (y 1)) *
            (ProbabilityTheory.gaussianPDFReal (Real.tanh (Real.tanh t)) 1 (y 0) *
             ProbabilityTheory.gaussianPDFReal
               (Real.tanh (Real.tanh (t + Real.tanh (y 0)) + Real.tanh (y 0))) 1 (y 1)) :=
        bench_two_stage_obj_eq t
      rw [hU_obj]
      let μ₀t := Real.tanh (Real.tanh t)
      let μ₁t : ℝ → ℝ := fun y₀ ↦ Real.tanh (Real.tanh (t + Real.tanh y₀) + Real.tanh y₀)
      have hμ₁t_m : Measurable μ₁t :=
        (Real.continuous_tanh.comp
          ((Real.continuous_tanh.comp (continuous_const.add Real.continuous_tanh)).add
            Real.continuous_tanh)).measurable
      have hint_prod := integrable_tanh_add_tanh_mul_gaussProd μ₀t μ₁t hμ₁t_m
      have hmp := MeasureTheory.measurePreserving_piFinTwo (fun _ : Fin 2 ↦ (volume : Measure ℝ))
      let g : ℝ × ℝ → ℝ := fun z ↦ (Real.tanh z.1 + Real.tanh z.2) *
        (ProbabilityTheory.gaussianPDFReal μ₀t 1 z.1 *
          ProbabilityTheory.gaussianPDFReal (μ₁t z.1) 1 z.2)
      have hrew : (fun y : Fin 2 → ℝ ↦
          (Real.tanh (y 0) + Real.tanh (y 1)) *
            (ProbabilityTheory.gaussianPDFReal μ₀t 1 (y 0) *
             ProbabilityTheory.gaussianPDFReal (μ₁t (y 0)) 1 (y 1))) =
          fun y ↦ g (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ) y) := rfl
      have hvol : ∫ y : Fin 2 → ℝ, g (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ) y) ∂volume =
          ∫ z : ℝ × ℝ, g z ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
        change (∫ y : Fin 2 → ℝ, g (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ) y)
            ∂Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) = _
        exact hmp.integral_comp' g
      rw [hrew, hvol, MeasureTheory.integral_prod g hint_prod]
      have hinner_eq : ∀ y₀ : ℝ,
          (∫ y₁ : ℝ, (Real.tanh y₀ + Real.tanh y₁) *
            (ProbabilityTheory.gaussianPDFReal μ₀t 1 y₀ *
             ProbabilityTheory.gaussianPDFReal (μ₁t y₀) 1 y₁)) =
          (Real.tanh y₀ + ∫ z₁ : ℝ, Real.tanh (z₁ + μ₁t y₀) * φ z₁) *
            ProbabilityTheory.gaussianPDFReal μ₀t 1 y₀ := fun y₀ ↦ by
        have hsplit : (fun y₁ : ℝ ↦ (Real.tanh y₀ + Real.tanh y₁) *
            (ProbabilityTheory.gaussianPDFReal μ₀t 1 y₀ *
             ProbabilityTheory.gaussianPDFReal (μ₁t y₀) 1 y₁)) =
            fun y₁ ↦ (Real.tanh y₀ * ProbabilityTheory.gaussianPDFReal μ₀t 1 y₀) *
              ProbabilityTheory.gaussianPDFReal (μ₁t y₀) 1 y₁ +
              ProbabilityTheory.gaussianPDFReal μ₀t 1 y₀ *
                (Real.tanh y₁ * ProbabilityTheory.gaussianPDFReal (μ₁t y₀) 1 y₁) :=
          funext fun y₁ ↦ by ring
        have hi1 : Integrable (fun y₁ : ℝ ↦
            (Real.tanh y₀ * ProbabilityTheory.gaussianPDFReal μ₀t 1 y₀) *
              ProbabilityTheory.gaussianPDFReal (μ₁t y₀) 1 y₁) volume :=
          (ProbabilityTheory.integrable_gaussianPDFReal (μ₁t y₀) 1).const_mul _
        have hi2 : Integrable (fun y₁ : ℝ ↦
            ProbabilityTheory.gaussianPDFReal μ₀t 1 y₀ *
              (Real.tanh y₁ * ProbabilityTheory.gaussianPDFReal (μ₁t y₀) 1 y₁)) volume := by
          refine ((ProbabilityTheory.integrable_gaussianPDFReal (μ₁t y₀) 1).const_mul
              (ProbabilityTheory.gaussianPDFReal μ₀t 1 y₀)).mono'
            (((Real.continuous_tanh.mul (continuous_gaussianPDFReal_one _)).const_mul
              (ProbabilityTheory.gaussianPDFReal μ₀t 1 y₀)).aestronglyMeasurable)
            (ae_of_all _ fun y₁ ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg μ₀t 1 y₀),
            abs_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg (μ₁t y₀) 1 y₁)]
          exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (abs_tanh_lt_one y₁).le
            (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)).trans_eq (one_mul _))
            (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)
        rw [hsplit, integral_add hi1 hi2, integral_const_mul,
          ProbabilityTheory.integral_gaussianPDFReal_eq_one (μ₁t y₀) one_ne_zero, mul_one,
          integral_const_mul, (integral_tanh_gaussian (μ₁t y₀)).2]
        ring
      have houter : (∫ y₀ : ℝ, ∫ y₁ : ℝ, g (y₀, y₁)) =
          ∫ y₀ : ℝ, (Real.tanh y₀ + ∫ z₁ : ℝ, Real.tanh (z₁ + μ₁t y₀) * φ z₁) *
            ProbabilityTheory.gaussianPDFReal μ₀t 1 y₀ :=
        integral_congr_ae (ae_of_all _ fun y₀ ↦ hinner_eq y₀)
      rw [houter]
      rw [← MeasureTheory.integral_add_right_eq_self (fun y₀ : ℝ ↦
          (Real.tanh y₀ + ∫ z₁ : ℝ, Real.tanh (z₁ + μ₁t y₀) * φ z₁) *
            ProbabilityTheory.gaussianPDFReal μ₀t 1 y₀) μ₀t]
      refine integral_congr_ae (ae_of_all _ fun z₀ ↦ ?_)
      have hpdf : ProbabilityTheory.gaussianPDFReal μ₀t 1 (z₀ + μ₀t) = φ z₀ := by
        simp [φ, ProbabilityTheory.gaussianPDFReal_def]
      dsimp only [F, μ₀, μ₁, μ₀t, μ₁t]
      rw [hpdf]
    let μ₀' : ℝ → ℝ := fun t ↦ (1 / Real.cosh (Real.tanh t) ^ 2) * (1 / Real.cosh t ^ 2)
    have hμ₀_deriv : ∀ t : ℝ, HasDerivAt μ₀ (μ₀' t) t := fun t ↦
      (Real.hasDerivAt_tanh (Real.tanh t)).comp t (Real.hasDerivAt_tanh t)
    have hμ₀'_bdd : ∀ t : ℝ, |μ₀' t| ≤ 1 := fun t ↦ by
      dsimp only [μ₀']
      rw [abs_of_pos (mul_pos (inv_cosh_sq_pos _) (inv_cosh_sq_pos _))]
      exact (mul_le_mul (inv_cosh_sq_le_one _) (inv_cosh_sq_le_one _) (inv_cosh_sq_pos _).le
        zero_le_one).trans_eq (one_mul 1)
    let arg₁ : ℝ → ℝ → ℝ := fun t z₀ ↦
      Real.tanh (t + Real.tanh (z₀ + μ₀ t)) + Real.tanh (z₀ + μ₀ t)
    let darg₁ : ℝ → ℝ → ℝ := fun t z₀ ↦
      (1 / Real.cosh (t + Real.tanh (z₀ + μ₀ t)) ^ 2) *
        (1 + (1 / Real.cosh (z₀ + μ₀ t) ^ 2) * μ₀' t) +
        (1 / Real.cosh (z₀ + μ₀ t) ^ 2) * μ₀' t
    let μ₁' : ℝ → ℝ → ℝ := fun t z₀ ↦
      (1 / Real.cosh (arg₁ t z₀) ^ 2) * darg₁ t z₀
    have hμ₁_deriv : ∀ t z₀ : ℝ, HasDerivAt (fun τ ↦ μ₁ τ z₀) (μ₁' t z₀) t := fun t z₀ ↦ by
      have hin0 : HasDerivAt (fun τ ↦ z₀ + μ₀ τ) (μ₀' t) t := by
        simpa using (hμ₀_deriv t).const_add z₀
      have hin1 : HasDerivAt (fun τ ↦ Real.tanh (z₀ + μ₀ τ))
          ((1 / Real.cosh (z₀ + μ₀ t) ^ 2) * μ₀' t) t := by
        change HasDerivAt (Real.tanh ∘ fun τ ↦ z₀ + μ₀ τ) _ t
        exact HasDerivAt.comp t (Real.hasDerivAt_tanh (z₀ + μ₀ t)) hin0
      have hin2 : HasDerivAt (fun τ ↦ τ + Real.tanh (z₀ + μ₀ τ))
          (1 + (1 / Real.cosh (z₀ + μ₀ t) ^ 2) * μ₀' t) t :=
        (hasDerivAt_id t).add hin1
      have hin2t : HasDerivAt (fun τ ↦ Real.tanh (τ + Real.tanh (z₀ + μ₀ τ)))
          ((1 / Real.cosh (t + Real.tanh (z₀ + μ₀ t)) ^ 2) *
            (1 + (1 / Real.cosh (z₀ + μ₀ t) ^ 2) * μ₀' t)) t := by
        change HasDerivAt (Real.tanh ∘ fun τ ↦ τ + Real.tanh (z₀ + μ₀ τ)) _ t
        exact HasDerivAt.comp t (Real.hasDerivAt_tanh (t + Real.tanh (z₀ + μ₀ t))) hin2
      have hin3 : HasDerivAt (fun τ ↦ arg₁ τ z₀) (darg₁ t z₀) t := hin2t.add hin1
      change HasDerivAt (Real.tanh ∘ fun τ ↦ arg₁ τ z₀) _ t
      exact HasDerivAt.comp t (Real.hasDerivAt_tanh (arg₁ t z₀)) hin3
    have hdarg₁_pos0 : ∀ z₀ : ℝ, 0 < darg₁ 0 z₀ := fun z₀ ↦ by
      have hμ₀0 : μ₀ 0 = 0 := by simp [μ₀]
      have hμ₀'0 : μ₀' 0 = 1 := by simp [μ₀']
      dsimp only [darg₁]
      rw [hμ₀0, hμ₀'0, zero_add, add_zero, mul_one]
      have ha : 0 < 1 / Real.cosh (Real.tanh z₀) ^ 2 := inv_cosh_sq_pos _
      have hb : 0 < 1 / Real.cosh z₀ ^ 2 := inv_cosh_sq_pos _
      nlinarith
    have hdarg₁_bdd : ∀ t z₀ : ℝ, |darg₁ t z₀| ≤ 4 := fun t z₀ ↦ by
      have h1 : |1 / Real.cosh (z₀ + μ₀ t) ^ 2 * μ₀' t| ≤ 1 := by
        rw [abs_mul, abs_of_pos (inv_cosh_sq_pos _)]
        exact (mul_le_mul (inv_cosh_sq_le_one _) (hμ₀'_bdd t) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul 1)
      have h2 : |1 + 1 / Real.cosh (z₀ + μ₀ t) ^ 2 * μ₀' t| ≤ 2 :=
        (abs_add_le _ _).trans (by linarith [abs_nonneg (1 : ℝ), h1])
      have h3 : |1 / Real.cosh (t + Real.tanh (z₀ + μ₀ t)) ^ 2 *
          (1 + 1 / Real.cosh (z₀ + μ₀ t) ^ 2 * μ₀' t)| ≤ 2 := by
        rw [abs_mul, abs_of_pos (inv_cosh_sq_pos _)]
        exact (mul_le_mul (inv_cosh_sq_le_one _) h2 (abs_nonneg _) zero_le_one).trans_eq
          (one_mul 2)
      exact ((abs_add_le _ _).trans (add_le_add h3 h1)).trans (by norm_num)
    have hμ₁'_bdd : ∀ t z₀ : ℝ, |μ₁' t z₀| ≤ 4 := fun t z₀ ↦ by
      dsimp only [μ₁']
      rw [abs_mul, abs_of_pos (inv_cosh_sq_pos _)]
      exact (mul_le_mul (inv_cosh_sq_le_one _) (hdarg₁_bdd t z₀) (abs_nonneg _)
        zero_le_one).trans_eq (one_mul 4)
    let I₁ : ℝ → ℝ → ℝ := fun t z₀ ↦ ∫ z₁ : ℝ, Real.tanh (z₁ + μ₁ t z₀) * φ z₁
    let I₁' : ℝ → ℝ → ℝ := fun t z₀ ↦
      (∫ z₁ : ℝ, (1 / Real.cosh (z₁ + μ₁ t z₀) ^ 2) * φ z₁) * μ₁' t z₀
    have hI₁_deriv : ∀ t z₀ : ℝ, HasDerivAt (fun τ ↦ I₁ τ z₀) (I₁' t z₀) t := fun t z₀ ↦ by
      change HasDerivAt ((fun m : ℝ ↦ ∫ z₁ : ℝ, Real.tanh (z₁ + m) * φ z₁) ∘
        fun τ ↦ μ₁ τ z₀) _ t
      exact HasDerivAt.comp t (integral_tanh_gaussian (μ₁ t z₀)).1 (hμ₁_deriv t z₀)
    have hI₁'_bdd : ∀ t z₀ : ℝ, |I₁' t z₀| ≤ 4 := fun t z₀ ↦ by
      have hle_int : ∫ z₁ : ℝ, |(1 / Real.cosh (z₁ + μ₁ t z₀) ^ 2) * φ z₁| ≤ ∫ z₁ : ℝ, φ z₁ := by
        have hint_lhs : Integrable (fun z₁ : ℝ ↦ |(1 / Real.cosh (z₁ + μ₁ t z₀) ^ 2) * φ z₁|)
            volume := by
          refine (ProbabilityTheory.integrable_gaussianPDFReal 0 1).mono'
            (((continuous_const.div ((Real.continuous_cosh.comp
              (continuous_id.add continuous_const)).pow 2)
              fun z₁ ↦ (sq_pos_of_pos (Real.cosh_pos _)).ne').mul
              (continuous_gaussianPDFReal_one 0)).norm.aestronglyMeasurable)
            (ae_of_all _ fun z₁ ↦ ?_)
          rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_pos (inv_cosh_sq_pos _),
            abs_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)]
          exact (mul_le_mul_of_nonneg_right (inv_cosh_sq_le_one _)
            (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)).trans_eq (one_mul _)
        refine integral_mono hint_lhs (ProbabilityTheory.integrable_gaussianPDFReal 0 1) fun z₁ ↦ ?_
        rw [abs_mul, abs_of_pos (inv_cosh_sq_pos _),
          abs_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)]
        exact (mul_le_mul_of_nonneg_right (inv_cosh_sq_le_one _)
          (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)).trans_eq (one_mul _)
      have hnorm : |∫ z₁ : ℝ, (1 / Real.cosh (z₁ + μ₁ t z₀) ^ 2) * φ z₁| ≤ 1 :=
        (abs_integral_le_integral_abs).trans
          (hle_int.trans_eq (ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero))
      dsimp only [I₁']
      rw [abs_mul]
      exact (mul_le_mul hnorm (hμ₁'_bdd t z₀) (abs_nonneg _) zero_le_one).trans_eq (one_mul 4)
    let F' : ℝ → ℝ → ℝ := fun t z₀ ↦
      ((1 / Real.cosh (z₀ + μ₀ t) ^ 2) * μ₀' t + I₁' t z₀) * φ z₀
    have hF_diff : ∀ᵐ z₀ ∂volume, ∀ t ∈ Set.univ, HasDerivAt (fun τ ↦ F τ z₀) (F' t z₀) t :=
      ae_of_all _ fun z₀ t _ ↦ by
        have hin_tanh : HasDerivAt (fun τ ↦ z₀ + μ₀ τ) (μ₀' t) t := by
          simpa using (hμ₀_deriv t).const_add z₀
        have ht0 : HasDerivAt (fun τ ↦ Real.tanh (z₀ + μ₀ τ))
            ((1 / Real.cosh (z₀ + μ₀ t) ^ 2) * μ₀' t) t := by
          change HasDerivAt (Real.tanh ∘ fun τ ↦ z₀ + μ₀ τ) _ t
          exact HasDerivAt.comp t (Real.hasDerivAt_tanh (z₀ + μ₀ t)) hin_tanh
        exact (ht0.add (hI₁_deriv t z₀)).mul_const (φ z₀)
    have hF_meas : ∀ t : ℝ, AEStronglyMeasurable (F t) volume := fun t ↦ by
      have hcont_tanh : Continuous (fun z₀ : ℝ ↦ Real.tanh (z₀ + μ₀ t)) :=
        Real.continuous_tanh.comp (continuous_id.add continuous_const)
      have hcont_μ₁ : Continuous (fun z₀ : ℝ ↦ μ₁ t z₀) :=
        Real.continuous_tanh.comp
          ((Real.continuous_tanh.comp (continuous_const.add hcont_tanh)).add hcont_tanh)
      have hI₁_meas : StronglyMeasurable (fun z₀ : ℝ ↦ I₁ t z₀) := by
        have hc2 : Continuous (Function.uncurry fun z₀ z₁ : ℝ ↦
            Real.tanh (z₁ + μ₁ t z₀) * φ z₁) :=
          (Real.continuous_tanh.comp
            (continuous_snd.add (hcont_μ₁.comp continuous_fst))).mul
            ((continuous_gaussianPDFReal_one 0).comp continuous_snd)
        exact hc2.stronglyMeasurable.integral_prod_right
      exact ((hcont_tanh.stronglyMeasurable.add hI₁_meas).mul
        (continuous_gaussianPDFReal_one 0).stronglyMeasurable).aestronglyMeasurable
    have hF'_meas : AEStronglyMeasurable (F' 0) volume := by
      have hcont_tanh : Continuous (fun z₀ : ℝ ↦ Real.tanh (z₀ + μ₀ 0)) :=
        Real.continuous_tanh.comp (continuous_id.add continuous_const)
      have hcont_μ₁ : Continuous (fun z₀ : ℝ ↦ μ₁ 0 z₀) :=
        Real.continuous_tanh.comp
          ((Real.continuous_tanh.comp (continuous_const.add hcont_tanh)).add hcont_tanh)
      have hcont_μ₁' : Continuous (fun z₀ : ℝ ↦ μ₁' 0 z₀) := by
        have harg : Continuous (fun z₀ : ℝ ↦ arg₁ 0 z₀) :=
          (Real.continuous_tanh.comp (continuous_const.add hcont_tanh)).add hcont_tanh
        have hdarg : Continuous (fun z₀ : ℝ ↦ darg₁ 0 z₀) :=
          ((continuous_const.div ((Real.continuous_cosh.comp
            (continuous_const.add hcont_tanh)).pow 2)
            fun _ ↦ (sq_pos_of_pos (Real.cosh_pos _)).ne').mul
            (continuous_const.add
              ((continuous_const.div ((Real.continuous_cosh.comp
                (continuous_id.add continuous_const)).pow 2)
                fun _ ↦ (sq_pos_of_pos (Real.cosh_pos _)).ne').mul continuous_const))).add
            ((continuous_const.div ((Real.continuous_cosh.comp
              (continuous_id.add continuous_const)).pow 2)
              fun _ ↦ (sq_pos_of_pos (Real.cosh_pos _)).ne').mul continuous_const)
        exact (continuous_const.div ((Real.continuous_cosh.comp harg).pow 2)
          fun _ ↦ (sq_pos_of_pos (Real.cosh_pos _)).ne').mul hdarg
      have hI₁'_meas : StronglyMeasurable (fun z₀ : ℝ ↦ I₁' 0 z₀) := by
        have hc2 : Continuous (Function.uncurry fun z₀ z₁ : ℝ ↦
            (1 / Real.cosh (z₁ + μ₁ 0 z₀) ^ 2) * φ z₁) :=
          (continuous_const.div
            ((Real.continuous_cosh.comp (continuous_snd.add (hcont_μ₁.comp continuous_fst))).pow 2)
            fun _ ↦ (sq_pos_of_pos (Real.cosh_pos _)).ne').mul
            ((continuous_gaussianPDFReal_one 0).comp continuous_snd)
        exact hc2.stronglyMeasurable.integral_prod_right.mul hcont_μ₁'.stronglyMeasurable
      have hterm1 : StronglyMeasurable (fun z₀ : ℝ ↦ (1 / Real.cosh (z₀ + μ₀ 0) ^ 2) * μ₀' 0) :=
        ((continuous_const.div ((Real.continuous_cosh.comp
          (continuous_id.add continuous_const)).pow 2)
          fun _ ↦ (sq_pos_of_pos (Real.cosh_pos _)).ne').mul continuous_const).stronglyMeasurable
      exact ((hterm1.add hI₁'_meas).mul
        (continuous_gaussianPDFReal_one 0).stronglyMeasurable).aestronglyMeasurable
    have hF_int : Integrable (F 0) volume := by
      refine ((ProbabilityTheory.integrable_gaussianPDFReal 0 1).const_mul (2 : ℝ)).mono'
        (hF_meas 0) (ae_of_all _ fun z₀ ↦ ?_)
      have hI₁_bdd : |I₁ 0 z₀| ≤ 1 := by
        have hle : ∫ z₁ : ℝ, |Real.tanh (z₁ + μ₁ 0 z₀) * φ z₁| ≤ ∫ z₁ : ℝ, φ z₁ := by
          have hi : Integrable (fun z₁ : ℝ ↦ |Real.tanh (z₁ + μ₁ 0 z₀) * φ z₁|) volume := by
            refine (ProbabilityTheory.integrable_gaussianPDFReal 0 1).mono'
              (((Real.continuous_tanh.comp (continuous_id.add continuous_const)).mul
                (continuous_gaussianPDFReal_one 0)).norm.aestronglyMeasurable)
              (ae_of_all _ fun z₁ ↦ ?_)
            rw [Real.norm_eq_abs, abs_abs, abs_mul,
              abs_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)]
            exact (mul_le_mul_of_nonneg_right (abs_tanh_lt_one _).le
              (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)).trans_eq (one_mul _)
          refine integral_mono hi (ProbabilityTheory.integrable_gaussianPDFReal 0 1) fun z₁ ↦ ?_
          rw [abs_mul, abs_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)]
          exact (mul_le_mul_of_nonneg_right (abs_tanh_lt_one _).le
            (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)).trans_eq (one_mul _)
        exact abs_integral_le_integral_abs.trans
          (hle.trans_eq (ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero))
      have h2 : |Real.tanh (z₀ + μ₀ 0) + I₁ 0 z₀| ≤ 2 :=
        ((abs_add_le _ _).trans (add_le_add (abs_tanh_lt_one (z₀ + μ₀ 0)).le hI₁_bdd)).trans
          (by norm_num)
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)]
      exact mul_le_mul_of_nonneg_right h2 (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)
    have hF'_dom : ∀ᵐ z₀ ∂volume, ∀ t ∈ Set.univ, ‖F' t z₀‖ ≤ 5 * φ z₀ :=
      ae_of_all _ fun z₀ t _ ↦ by
        have h1 : |(1 / Real.cosh (z₀ + μ₀ t) ^ 2) * μ₀' t| ≤ 1 := by
          rw [abs_mul, abs_of_pos (inv_cosh_sq_pos _)]
          exact (mul_le_mul (inv_cosh_sq_le_one _) (hμ₀'_bdd t) (abs_nonneg _)
            zero_le_one).trans_eq (one_mul 1)
        have h5 : |(1 / Real.cosh (z₀ + μ₀ t) ^ 2) * μ₀' t + I₁' t z₀| ≤ 5 :=
          ((abs_add_le _ _).trans (add_le_add h1 (hI₁'_bdd t z₀))).trans (by norm_num)
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)]
        exact mul_le_mul_of_nonneg_right h5 (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)
    have h5φ_int : Integrable (fun z₀ : ℝ ↦ 5 * φ z₀) volume :=
      (ProbabilityTheory.integrable_gaussianPDFReal 0 1).const_mul 5
    have hderiv_U := (hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem
      (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas hF'_dom h5φ_int hF_diff).2
    have hfun_U : (fun t : ℝ ↦ U ![t]) = fun t ↦ ∫ z₀ : ℝ, F t z₀ := funext hU_eq
    rw [hfun_U, hderiv_U.deriv]
    have hF'0_pos : ∀ z₀ : ℝ, 0 < F' 0 z₀ := fun z₀ ↦ by
      have hμ₀0 : μ₀ 0 = 0 := by simp [μ₀]
      have hμ₀'0 : μ₀' 0 = 1 := by simp [μ₀']
      have h1 : 0 < (1 / Real.cosh (z₀ + μ₀ 0) ^ 2) * μ₀' 0 := by
        rw [hμ₀0, hμ₀'0, mul_one]; exact inv_cosh_sq_pos _
      have hμ₁'0 : 0 < μ₁' 0 z₀ := mul_pos (inv_cosh_sq_pos _) (hdarg₁_pos0 z₀)
      have hint1_pos : 0 < ∫ z₁ : ℝ, (1 / Real.cosh (z₁ + μ₁ 0 z₀) ^ 2) * φ z₁ := by
        let g : ℝ → ℝ := fun z₁ ↦ (1 / Real.cosh (z₁ + μ₁ 0 z₀) ^ 2) * φ z₁
        have hg_cont : Continuous g :=
          (continuous_const.div ((Real.continuous_cosh.comp
            (continuous_id.add continuous_const)).pow 2)
            fun _ ↦ (sq_pos_of_pos (Real.cosh_pos _)).ne').mul (continuous_gaussianPDFReal_one 0)
        have hg_pos : ∀ z₁, 0 < g z₁ := fun z₁ ↦
          mul_pos (inv_cosh_sq_pos _) (ProbabilityTheory.gaussianPDFReal_pos 0 1 z₁ one_ne_zero)
        have hg_int : Integrable g volume := by
          refine (ProbabilityTheory.integrable_gaussianPDFReal 0 1).mono'
            hg_cont.aestronglyMeasurable (ae_of_all _ fun z₁ ↦ ?_)
          rw [Real.norm_eq_abs, abs_of_pos (hg_pos z₁)]
          exact (mul_le_mul_of_nonneg_right (inv_cosh_sq_le_one _)
            (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)).trans_eq (one_mul _)
        exact MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero hg_cont hg_int
          (fun z₁ ↦ (hg_pos z₁).le) (hg_pos 0).ne'
      have hI₁'0 : 0 < I₁' 0 z₀ := mul_pos hint1_pos hμ₁'0
      exact mul_pos (add_pos h1 hI₁'0) (ProbabilityTheory.gaussianPDFReal_pos 0 1 z₀ one_ne_zero)
    have hF'0_int : Integrable (F' 0) volume :=
      h5φ_int.mono' hF'_meas (ae_of_all _ fun z₀ ↦ by
        have h1 : |(1 / Real.cosh (z₀ + μ₀ 0) ^ 2) * μ₀' 0| ≤ 1 := by
          rw [abs_mul, abs_of_pos (inv_cosh_sq_pos _)]
          exact (mul_le_mul (inv_cosh_sq_le_one _) (hμ₀'_bdd 0) (abs_nonneg _)
            zero_le_one).trans_eq (one_mul 1)
        have h5 : |(1 / Real.cosh (z₀ + μ₀ 0) ^ 2) * μ₀' 0 + I₁' 0 z₀| ≤ 5 :=
          ((abs_add_le _ _).trans (add_le_add h1 (hI₁'_bdd 0 z₀))).trans (by norm_num)
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)]
        exact mul_le_mul_of_nonneg_right h5 (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _))
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun z₀ ↦ (hF'0_pos z₀).le) hF'0_int]
    have hsupp : Function.support (F' 0) = Set.univ :=
      Set.eq_univ_of_forall fun z₀ ↦ (hF'0_pos z₀).ne'
    rw [hsupp]
    simp
  have hgrad_ne : coordGrad U w₀ ≠ 0 := fun hzero ↦ by
    have h0_eq : coordGrad U w₀ 0 = deriv (fun t : ℝ ↦ U ![t]) 0 := by
      have hline : HasDerivAt (fun t : ℝ ↦ (w₀ + t • Pi.single 0 (1 : ℝ) : Fin 1 → ℝ))
          (Pi.single 0 (1 : ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single 0 (1 : ℝ))).const_add w₀
      have hline_eq : (fun t : ℝ ↦ (w₀ + t • Pi.single 0 (1 : ℝ) : Fin 1 → ℝ)) =
          fun t : ℝ ↦ ![t] := funext fun t ↦ by
        ext i; fin_cases i; simp [w₀]
      have hline' : HasDerivAt (fun t : ℝ ↦ ![t]) (Pi.single 0 (1 : ℝ)) 0 := by
        simpa only [hline_eq] using hline
      have hw0 : (![0] : Fin 1 → ℝ) = w₀ := by ext i; fin_cases i; rfl
      have hdiff0 : HasFDerivAt U (fderiv ℝ U w₀) (![0] : Fin 1 → ℝ) := by
        simpa only [hw0] using hdiff.hasFDerivAt
      have hcomp' : HasDerivAt (fun t : ℝ ↦ U ![t]) (fderiv ℝ U w₀ (Pi.single 0 (1 : ℝ))) 0 := by
        change HasDerivAt (U ∘ fun t : ℝ ↦ ![t]) _ 0
        exact hdiff0.comp_hasDerivAt 0 hline'
      rw [coordGrad_apply, hcomp'.deriv]
    have h0_zero : coordGrad U w₀ 0 = 0 := congrFun hzero 0
    linarith [hderiv_pos, h0_eq, h0_zero]
  have hmc_unbiased := fun (M : ℕ) (hM : 0 < M) ↦
    integral_mcPolicyGradEstimator_eq_coordGrad hM volume hp_meas hp_nn
      hp_int hp_norm hp_cd hp'_meas hp_loc hp_score_bdd hg_meas hg_cd hg'_meas benchGTerm_contDiff
      hg_bdd hgTerm_bdd hg'_bdd benchGTerm_fderiv_norm_le hπ_cd w₀ hπ'_bdd
  have hQ_ex := differentiableAt_mdpQFunction_design volume hp_meas hp_nn hp_int hp_norm hp_cd
    hp'_meas hp_loc hp_score_bdd hg_meas hg_cd hg'_meas benchGTerm_contDiff hg_bdd hgTerm_bdd
    hg'_bdd benchGTerm_fderiv_norm_le hπ_cd w₀ hπ'_bdd
  have hmc_mse : ∃ C_grad : ℝ, 0 ≤ C_grad ∧ ∀ M : ℕ, 0 < M →
      (∫ y_batch, ‖WithLp.toLp 2 (mcPolicyGradEstimator volume benchGaussKernel (fun _ _ _ _ ↦ 0)
            benchGTerm benchPolicyParam w₀ y_batch - coordGrad U w₀)‖ ^ 2
            ∂(Measure.pi fun _ : Fin M ↦ trajMeasure volume benchGaussKernel π₀)) ≤
          C_grad / (M : ℝ) := by
    let π₀_m : ∀ k : Fin 2, Measurable (π₀ k) := fun k ↦ by
      have hk : π₀ k = fun x ↦ benchPolicyParam k w₀ x :=
        funext (unifiedParamPolicySeq_apply benchPolicyParam w₀ k)
      rw [hk]
      exact ((hπ_cd k).continuous.comp (continuous_const.prodMk continuous_id)).measurable
    have : IsProbabilityMeasure (trajMeasure volume benchGaussKernel π₀) :=
      isProbabilityMeasure_trajMeasure volume hp_meas hp_nn hp_int hp_norm π₀_m
    have hgrad_reg := coordGrad_mdpDensityObjective_unified volume hp_meas hp_nn hp_int hp_norm
      hp_cd hp'_meas hp_loc hp_score_bdd hg_meas hg_cd hg'_meas benchGTerm_contDiff hg_bdd
      hgTerm_bdd hg'_bdd benchGTerm_fderiv_norm_le hπ_cd w₀ hπ'_bdd
    choose C_fn hC_nn hQ_prop using hQ_ex
    let C_Q : ℝ := Finset.univ.sup' Finset.univ_nonempty C_fn
    have hCQ_nn : 0 ≤ C_Q := (hC_nn 0).trans (Finset.le_sup' C_fn (Finset.mem_univ 0))
    let B_samp : ℝ := 4 * C_Q
    have hBsamp_nn : 0 ≤ B_samp := by positivity
    let X : (Fin 2 → ℝ) → (Fin 1 → ℝ) := trajPolicyGradSample volume benchGaussKernel
      (fun _ _ _ _ ↦ 0) benchGTerm benchPolicyParam w₀
    have hX_coord_bdd : ∀ y_seq (j : Fin 1), |X y_seq j| ≤ B_samp := fun y_seq j ↦ by
      dsimp only [X]
      rw [trajPolicyGradSample_def, Finset.sum_apply, ← Real.norm_eq_abs]
      calc ‖∑ n : Fin 2,
            let x_n := rolloutHistory π₀ y_seq n.val (Nat.le_of_lt n.isLt)
            ((jacobianMatrix (fun w' ↦ benchPolicyParam n w' x_n) w₀)ᵀ *ᵥ
              coordGrad (mdpQFunction volume benchGaussKernel (fun _ _ _ _ ↦ 0) benchGTerm
                π₀ n x_n) (benchPolicyParam n w₀ x_n)) j‖
          ≤ ∑ n : Fin 2,
            ‖let x_n := rolloutHistory π₀ y_seq n.val (Nat.le_of_lt n.isLt)
             ((jacobianMatrix (fun w' ↦ benchPolicyParam n w' x_n) w₀)ᵀ *ᵥ
               coordGrad (mdpQFunction volume benchGaussKernel (fun _ _ _ _ ↦ 0) benchGTerm
                 π₀ n x_n) (benchPolicyParam n w₀ x_n)) j‖ := norm_sum_le _ _
        _ ≤ ∑ _n : Fin 2, 2 * C_Q := by
            refine Finset.sum_le_sum fun n _ ↦ ?_
            let x_n := rolloutHistory π₀ y_seq n.val (Nat.le_of_lt n.isLt)
            have hQ_n := ((hQ_prop n x_n (benchPolicyParam n w₀ x_n)).2.2).trans
              (Finset.le_sup' C_fn (Finset.mem_univ n))
            have hπ_n : ‖fderiv ℝ (fun w' ↦ benchPolicyParam n w' x_n) w₀‖ ≤ 2 := by
              have hfd := (((hπ_cd n).differentiable_one (w₀, x_n)).hasFDerivAt.comp
                (E := Fin 1 → ℝ) w₀ (hasFDerivAt_prodMk_left (𝕜 := ℝ) w₀ x_n)).fderiv
              change fderiv ℝ (fun w' ↦ benchPolicyParam n w' x_n) w₀ = _ at hfd
              rw [hfd]
              exact (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul
                (benchPolicyParam_fderiv_norm_le n w₀ x_n)
                (ContinuousLinearMap.norm_inl_le_one ℝ (Fin 1 → ℝ) _)
                (norm_nonneg _) zero_le_two).trans_eq (mul_one _))
            have hmulvec :
                ((jacobianMatrix (fun w' ↦ benchPolicyParam n w' x_n) w₀)ᵀ *ᵥ
                  coordGrad (mdpQFunction volume benchGaussKernel (fun _ _ _ _ ↦ 0) benchGTerm
                    π₀ n x_n) (benchPolicyParam n w₀ x_n)) j =
                  fderiv ℝ (mdpQFunction volume benchGaussKernel (fun _ _ _ _ ↦ 0) benchGTerm
                    π₀ n x_n) (benchPolicyParam n w₀ x_n)
                    (fderiv ℝ (fun w' ↦ benchPolicyParam n w' x_n) w₀ (Pi.single j 1)) := by
              have hv : fderiv ℝ (fun w' ↦ benchPolicyParam n w' x_n) w₀ (Pi.single j 1) =
                  ∑ i : Fin 1, fderiv ℝ (fun w' ↦ benchPolicyParam n w' x_n) w₀
                    (Pi.single j 1) i • Pi.single i (1 : ℝ) := by
                ext k; fin_cases k; simp [Finset.sum_apply, Pi.single_apply]
              rw [hv, map_sum]
              simp [Matrix.mulVec, dotProduct, jacobianMatrix_apply, coordGrad_apply]
            rw [hmulvec]
            have hnorm1 : ‖(Pi.single j (1 : ℝ) : Fin 1 → ℝ)‖ ≤ 1 := by
              rw [pi_norm_le_iff_of_nonneg zero_le_one]
              intro k; by_cases hk : k = j <;> simp [hk]
            calc ‖fderiv ℝ (mdpQFunction volume benchGaussKernel (fun _ _ _ _ ↦ 0) benchGTerm
                    π₀ n x_n) (benchPolicyParam n w₀ x_n)
                    (fderiv ℝ (fun w' ↦ benchPolicyParam n w' x_n) w₀ (Pi.single j 1))‖
                ≤ ‖fderiv ℝ (mdpQFunction volume benchGaussKernel (fun _ _ _ _ ↦ 0) benchGTerm
                      π₀ n x_n) (benchPolicyParam n w₀ x_n)‖ *
                    ‖fderiv ℝ (fun w' ↦ benchPolicyParam n w' x_n) w₀ (Pi.single j 1)‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ ≤ C_Q * (2 * ‖(Pi.single j (1 : ℝ) : Fin 1 → ℝ)‖) :=
                  mul_le_mul hQ_n (ContinuousLinearMap.le_opNorm _ _ |>.trans
                    (mul_le_mul_of_nonneg_right hπ_n (norm_nonneg _)))
                    (norm_nonneg _) hCQ_nn
              _ ≤ C_Q * (2 * 1) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm1 zero_le_two) hCQ_nn
              _ = 2 * C_Q := by ring
        _ = B_samp := by simp [B_samp]; ring
    have hsamp_int : Integrable X (trajMeasure volume benchGaussKernel π₀) := by
      rw [integrable_trajMeasure_iff volume hp_meas hp_nn π₀_m]
      simpa only [X, trajPolicyGradSample_def] using hgrad_reg.2.1
    have hX_int : ∀ j : Fin 1, Integrable (fun y_seq ↦ X y_seq j)
        (trajMeasure volume benchGaussKernel π₀) := fun j ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) j).integrable_comp hsamp_int
    have hX_l2 : ∀ j : Fin 1, MemLp (fun y_seq ↦ X y_seq j) 2
        (trajMeasure volume benchGaussKernel π₀) := fun j ↦
      MemLp.of_bound (hX_int j).aestronglyMeasurable B_samp
        (ae_of_all _ fun y_seq ↦ by simpa [Real.norm_eq_abs] using hX_coord_bdd y_seq j)
    have hX_norm_bdd : ∀ y_seq, ‖WithLp.toLp 2 (X y_seq)‖ ≤ B_samp := fun y_seq ↦ by
      have hsq : ‖WithLp.toLp 2 (X y_seq)‖ ^ 2 ≤ B_samp ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
        simpa [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
          (hX_coord_bdd y_seq 0) 2
      simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hBsamp_nn] using Real.sqrt_le_sqrt hsq
    have hmean_eq : (fun j : Fin 1 ↦ ∫ y_seq, X y_seq j ∂trajMeasure volume benchGaussKernel π₀) =
        coordGrad U w₀ := by
      ext j
      rw [← MeasureTheory.eval_integral hX_int j,
        integral_trajMeasure volume hp_meas hp_nn π₀_m]
      simp_rw [X, trajPolicyGradSample_def]
      rw [← hgrad_reg.2.2]
    refine ⟨B_samp ^ 2, sq_nonneg B_samp, fun M hM ↦ ?_⟩
    have hmse := integral_norm_sq_mcAvg_sub_le (trajMeasure volume benchGaussKernel π₀) hM hX_int
      hX_l2 hX_norm_bdd
    dsimp only at hmse
    rw [hmean_eq] at hmse
    simp_rw [mcPolicyGradEstimator_def]
    exact hmse
  have hascent := strict_ascent_actorGradientAscentStep hdiff hgrad_ne
  exact ⟨hdiff, hderiv_pos, hgrad_ne, hmc_unbiased, hmc_mse, hascent⟩

end BenchmarkTwoStageGaussianDPG

end Papers.arxiv_2601_05868

end
