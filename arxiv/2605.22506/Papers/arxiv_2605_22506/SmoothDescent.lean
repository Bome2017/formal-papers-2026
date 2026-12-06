module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyun Zhang, Zhen Yang, Haozhao Wang, Ru
   Zhang, Yongfeng Huang, "EnCAgg: Enhanced Clustering Aggregation for Robust Federated Learning
   against Dynamic Model Poisoning", arXiv:2605.22506, https://arxiv.org/abs/2605.22506.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import CslibFrontier.MachineLearning.OnlineLearning.OnlineGradientDescent
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linter.Style

/-!
# Smooth Non-Convex Gradient Descent Analysis for EnCAgg

This module formalizes Section 5.1 ("Convergence Analysis of Generator Model", `main.tex:390-439`)
and Section 5.2 Case 1 ("Convergence Analysis of Global Model — Case 1: High-Intensity Malicious
Gradients", `main.tex:440-487`) of Zhang, Yang, Wang, Zhang, and Huang, *EnCAgg: Enhanced
Clustering Aggregation for Robust Federated Learning against Dynamic Model Poisoning*
(`arXiv:2605.22506`).

All results are proved unconditionally under standard Lean axioms on an arbitrary real Hilbert space
`E` (`[NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]`). The single-step gradient
descent recursion `θ_{t+1} = θ_t - η • ∇ f θ_t` reuses
`Cslib.MachineLearning.OnlineLearning.OCO.ogd` from `CslibFrontier` with identity projection and
constant step size.

## Main definitions

* `Papers.arxiv_2605_22506.IsLSmooth`: global differentiability with `L`-Lipschitz gradient
  (Section 5.1 Assumption 1, `main.tex:394-397`; Section 5.2 Assumption 1, `main.tex:443-447`).
* `Papers.arxiv_2605_22506.gradientDescent`: single-step fixed-learning-rate gradient descent
  iterates (Section 5.1 Assumption 3, `main.tex:401-404`; Section 5.2 Case 1, `main.tex:471`).
* `Papers.arxiv_2605_22506.globalLoss`: unweighted average of benign client losses
  (Section 5.2 Assumption 2, `main.tex:452`).
* `Papers.arxiv_2605_22506.BoundedClientVariance`,
  `Papers.arxiv_2605_22506.BoundedClientGradient`: benign gradient variance and norm bounds
  (Section 5.2 Assumptions 2–3, `main.tex:455-463`).

## Main results

* `Papers.arxiv_2605_22506.IsLSmooth.descent_upper_bound`: quadratic upper bound for `L`-smooth
  objectives (`main.tex:419`).
* `Papers.arxiv_2605_22506.generator_descent_step`,
  `Papers.arxiv_2605_22506.generator_descent_step_half`: Section 5.1 Lemma 1 (`main.tex:406-414`).
* `Papers.arxiv_2605_22506.generator_avg_grad_norm_sq_le`: Cesàro average squared gradient bound
  (`main.tex:429`).
* `Papers.arxiv_2605_22506.generator_convergence_theorem`: Section 5.1 Theorem 1
  (`main.tex:433-438`).
* `Papers.arxiv_2605_22506.gradient_globalLoss`: exact gradient of the benign average loss
  (`main.tex:471`).
* `Papers.arxiv_2605_22506.global_case1_loss_converges`,
  `Papers.arxiv_2605_22506.global_case1_avg_grad_norm_sq_tendsto_zero`,
  `Papers.arxiv_2605_22506.global_case1_min_grad_norm_sq_tendsto_zero`,
  `Papers.arxiv_2605_22506.global_case1_grad_norm_tendsto_zero`: Section 5.2 Case 1 convergence
  (`main.tex:467-487`).
* `Papers.arxiv_2605_22506.smooth_nonconvex_nonvacuity_witness`: non-degenerate non-convex
  witness on `EuclideanSpace ℝ (Fin 2)` jointly inhabiting all Section 5.1 and 5.2 assumptions.
-/

public section

open Filter Finset MeasureTheory NNReal
open scoped Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2605_22506

section SmoothDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A real-valued objective `f : E → ℝ` is `L`-smooth if it is differentiable everywhere and its
gradient `∇ f` is `L`-Lipschitz continuous: `‖∇ f x - ∇ f y‖ ≤ (L : ℝ) * ‖x - y‖` for all
`x, y : E` (Section 5.1 Assumption 1, `main.tex:394-397`; Section 5.2 Assumption 1,
`main.tex:443-447`). -/
def IsLSmooth (f : E → ℝ) (L : ℝ≥0) : Prop :=
  Differentiable ℝ f ∧ LipschitzWith L (∇ f)

/-- Characterization of `IsLSmooth` in terms of global differentiability and the Euclidean norm
Lipschitz inequality `‖∇ f x - ∇ f y‖ ≤ (L : ℝ) * ‖x - y‖`. -/
theorem isLSmooth_iff {f : E → ℝ} {L : ℝ≥0} :
    IsLSmooth f L ↔ Differentiable ℝ f ∧ ∀ x y : E, ‖∇ f x - ∇ f y‖ ≤ (L : ℝ) * ‖x - y‖ := by
  simp only [IsLSmooth, lipschitzWith_iff_norm_sub_le]

/-- Differentiability component of `IsLSmooth`. -/
theorem IsLSmooth.differentiable {f : E → ℝ} {L : ℝ≥0} (hf : IsLSmooth f L) :
    Differentiable ℝ f :=
  hf.1

/-- Lipschitz gradient component of `IsLSmooth`. -/
theorem IsLSmooth.lipschitz {f : E → ℝ} {L : ℝ≥0} (hf : IsLSmooth f L) :
    LipschitzWith L (∇ f) :=
  hf.2

/-- Norm inequality `‖∇ f x - ∇ f y‖ ≤ (L : ℝ) * ‖x - y‖` for an `L`-smooth objective. -/
theorem IsLSmooth.norm_gradient_sub_le {f : E → ℝ} {L : ℝ≥0} (hf : IsLSmooth f L) (x y : E) :
    ‖∇ f x - ∇ f y‖ ≤ (L : ℝ) * ‖x - y‖ :=
  (lipschitzWith_iff_norm_sub_le.mp hf.2) x y

/-- **First-order quadratic upper bound (descent lemma)** (`main.tex:419`):
for an `L`-smooth function `f : E → ℝ` on a real Hilbert space `E`,
`f y ≤ f x + ⟪∇ f x, y - x⟫ + (L : ℝ) / 2 * ‖y - x‖ ^ 2`. -/
theorem IsLSmooth.descent_upper_bound {f : E → ℝ} {L : ℝ≥0} (hf : IsLSmooth f L) (x y : E) :
    f y ≤ f x + ⟪∇ f x, y - x⟫ + (L : ℝ) / 2 * ‖y - x‖ ^ 2 := by
  set d : E := y - x
  set γ : ℝ → E := fun s ↦ x + s • d
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ d s := fun s ↦ by
    simpa [γ, one_smul] using ((hasDerivAt_id s).smul_const d).const_add x
  have hcomp_deriv : ∀ s : ℝ, HasDerivAt (f ∘ γ) ⟪∇ f (γ s), d⟫ s := fun s ↦ by
    have hg : HasFDerivAt f (InnerProductSpace.toDual ℝ E (∇ f (γ s))) (γ s) :=
      (hf.differentiable (γ s)).hasGradientAt
    simpa [InnerProductSpace.toDual_apply_apply] using hg.comp_hasDerivAt s (hγ_deriv s)
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hderiv_cont : Continuous fun s : ℝ ↦ ⟪∇ f (γ s), d⟫ :=
    (hf.lipschitz.continuous.comp hγ_cont).inner continuous_const
  have hftc : ∫ s in (0 : ℝ)..1, ⟪∇ f (γ s), d⟫ = f y - f x := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hcomp_deriv s) (hderiv_cont.intervalIntegrable 0 1)
    simpa [Function.comp_apply, γ, d] using h
  have hconst : ∫ _ in (0 : ℝ)..1, ⟪∇ f x, d⟫ = ⟪∇ f x, d⟫ := by
    simp [intervalIntegral.integral_const]
  have hsub_int :
      f y - f x - ⟪∇ f x, d⟫ = ∫ s in (0 : ℝ)..1, ⟪∇ f (γ s) - ∇ f x, d⟫ := by
    rw [← hftc, ← hconst, ← intervalIntegral.integral_sub (hderiv_cont.intervalIntegrable 0 1)
      intervalIntegrable_const]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [inner_sub_left]
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ⟪∇ f (γ s) - ∇ f x, d⟫ ≤ (L : ℝ) * ‖d‖ ^ 2 * s := by
    intro s hs
    have h1 : ⟪∇ f (γ s) - ∇ f x, d⟫ ≤ ‖∇ f (γ s) - ∇ f x‖ * ‖d‖ :=
      real_inner_le_norm _ _
    have h2 : ‖∇ f (γ s) - ∇ f x‖ ≤ (L : ℝ) * ‖γ s - x‖ :=
      hf.norm_gradient_sub_le (γ s) x
    have h3 : ‖γ s - x‖ = s * ‖d‖ := by
      simp [γ, norm_smul, Real.norm_of_nonneg hs.1]
    have h4 : ‖∇ f (γ s) - ∇ f x‖ * ‖d‖ ≤ ((L : ℝ) * (s * ‖d‖)) * ‖d‖ := by
      rw [h3] at h2
      exact mul_le_mul_of_nonneg_right h2 (norm_nonneg d)
    nlinarith [h1, h4]
  have hrhs_cont : Continuous fun s : ℝ ↦ (L : ℝ) * ‖d‖ ^ 2 * s :=
    continuous_const.mul continuous_id
  have hlhs_cont : Continuous fun s : ℝ ↦ ⟪∇ f (γ s) - ∇ f x, d⟫ :=
    ((hf.lipschitz.continuous.comp hγ_cont).sub continuous_const).inner continuous_const
  have hint_le :
      ∫ s in (0 : ℝ)..1, ⟪∇ f (γ s) - ∇ f x, d⟫ ≤
        ∫ s in (0 : ℝ)..1, (L : ℝ) * ‖d‖ ^ 2 * s :=
    intervalIntegral.integral_mono_on zero_le_one (hlhs_cont.intervalIntegrable 0 1)
      (hrhs_cont.intervalIntegrable 0 1) hpt
  have hrhs_eval : ∫ s in (0 : ℝ)..1, (L : ℝ) * ‖d‖ ^ 2 * s = (L : ℝ) / 2 * ‖d‖ ^ 2 := by
    have hid : ∫ s in (0 : ℝ)..1, s = (1 : ℝ) / 2 := by
      have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) s s := fun s _ ↦ by
        have h := ((hasDerivAt_pow 2 s).div_const (2 : ℝ))
        simpa [pow_one] using h
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (continuous_id.intervalIntegrable 0 1)
      norm_num at h
      exact h
    rw [intervalIntegral.integral_const_mul, hid]
    ring
  linarith [hsub_int, hint_le, hrhs_eval]

/-- Single-step fixed-learning-rate gradient descent iterates `θ_{t+1} = θ_t - η • ∇ f θ_t`
(Section 5.1 Assumption 3, `main.tex:401-404`; Section 5.2 Case 1, `main.tex:471`), defined via
`Cslib.MachineLearning.OnlineLearning.OCO.ogd` with identity projection and constant step size. -/
noncomputable def gradientDescent (f : E → ℝ) (η : ℝ) (θ₀ : E) : ℕ → E :=
  Cslib.MachineLearning.OnlineLearning.OCO.ogd id (fun _ ↦ η) (fun _ x ↦ ∇ f x) θ₀

/-- Initial iterate of `gradientDescent`. -/
@[simp]
theorem gradientDescent_zero (f : E → ℝ) (η : ℝ) (θ₀ : E) :
    gradientDescent f η θ₀ 0 = θ₀ := by
  rw [gradientDescent]
  exact Cslib.MachineLearning.OnlineLearning.OCO.ogd_zero

/-- One-step recursion of `gradientDescent` (`main.tex:403`). -/
@[simp]
theorem gradientDescent_succ (f : E → ℝ) (η : ℝ) (θ₀ : E) (t : ℕ) :
    gradientDescent f η θ₀ (t + 1) =
      gradientDescent f η θ₀ t - η • ∇ f (gradientDescent f η θ₀ t) := by
  rw [gradientDescent]
  exact Cslib.MachineLearning.OnlineLearning.OCO.ogd_succ t

/-- **Section 5.1 Lemma 1 (general step-size form)** (`main.tex:406-410`):
for an `L`-smooth objective `f` and single-step gradient descent `θ_{t+1} = θ_t - η • ∇ f θ_t`,
`f (θ_{t+1}) ≤ f (θ_t) - (η - L * η^2 / 2) * ‖∇ f (θ_t)‖^2`. -/
theorem generator_descent_step {f : E → ℝ} {L : ℝ≥0} (hf : IsLSmooth f L) (η : ℝ) (θ₀ : E)
    (t : ℕ) :
    f (gradientDescent f η θ₀ (t + 1)) ≤
      f (gradientDescent f η θ₀ t) -
        (η - (L : ℝ) * η ^ 2 / 2) * ‖∇ f (gradientDescent f η θ₀ t)‖ ^ 2 := by
  set x := gradientDescent f η θ₀ t
  rw [gradientDescent_succ]
  have h := hf.descent_upper_bound x (x - η • ∇ f x)
  have hsub : (x - η • ∇ f x) - x = -(η • ∇ f x) := by abel
  rw [hsub, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq,
    norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h
  linarith

/-- **Section 5.1 Lemma 1 (step-size specialization `L * η ≤ 1`)** (`main.tex:411-414`):
when `0 ≤ η` and `(L : ℝ) * η ≤ 1` (in particular, `0 < L` and `η ≤ 1 / L`),
`f (θ_{t+1}) ≤ f (θ_t) - (η / 2) * ‖∇ f (θ_t)‖^2`. -/
theorem generator_descent_step_half {f : E → ℝ} {L : ℝ≥0} (hf : IsLSmooth f L) {η : ℝ}
    (hη : 0 ≤ η) (hLη : (L : ℝ) * η ≤ 1) (θ₀ : E) (t : ℕ) :
    f (gradientDescent f η θ₀ (t + 1)) ≤
      f (gradientDescent f η θ₀ t) - (η / 2) * ‖∇ f (gradientDescent f η θ₀ t)‖ ^ 2 := by
  have hstep := generator_descent_step hf η θ₀ t
  have hcoef : η / 2 ≤ η - (L : ℝ) * η ^ 2 / 2 := by nlinarith
  have hgn : 0 ≤ ‖∇ f (gradientDescent f η θ₀ t)‖ ^ 2 := sq_nonneg _
  nlinarith

/-- Telescoping sum bound over `T` steps of gradient descent (`main.tex:427-430`). -/
theorem generator_sum_grad_norm_sq_le {f : E → ℝ} {L : ℝ≥0} (hf : IsLSmooth f L) {fMin : ℝ}
    (hfMin : ∀ θ : E, fMin ≤ f θ) {η : ℝ} (hη : 0 < η) (hLη : (L : ℝ) * η ≤ 1)
    (θ₀ : E) (T : ℕ) :
    ∑ t ∈ Finset.range T, ‖∇ f (gradientDescent f η θ₀ t)‖ ^ 2 ≤
      2 / η * (f θ₀ - fMin) := by
  have htele :
      (η / 2) * ∑ t ∈ Finset.range T, ‖∇ f (gradientDescent f η θ₀ t)‖ ^ 2 ≤
        f θ₀ - f (gradientDescent f η θ₀ T) := by
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hstep := generator_descent_step_half hf hη.le hLη θ₀ T
      linarith
  have hlow : fMin ≤ f (gradientDescent f η θ₀ T) := hfMin _
  have hmul : (η / 2) * ∑ t ∈ Finset.range T, ‖∇ f (gradientDescent f η θ₀ t)‖ ^ 2 ≤ f θ₀ - fMin :=
    by linarith
  have hη2 : 0 < η / 2 := half_pos hη
  rw [div_eq_mul_inv]
  have hdiv := (le_div_iff₀' hη2).mpr hmul
  calc
    ∑ t ∈ Finset.range T, ‖∇ f (gradientDescent f η θ₀ t)‖ ^ 2
        ≤ (f θ₀ - fMin) / (η / 2) := hdiv
    _ = 2 * η⁻¹ * (f θ₀ - fMin) := by field_simp

/-- **Section 5.1 Average Squared Gradient Norm Bound** (`main.tex:429`):
under Assumptions 1–3, for any `T > 0`,
`(1 / T) * ∑_{t=0}^{T-1} ‖∇ f (θ_t)‖^2 ≤ (2 / (η * T)) * (f θ₀ - fMin)`. -/
theorem generator_avg_grad_norm_sq_le {f : E → ℝ} {L : ℝ≥0} (hf : IsLSmooth f L) {fMin : ℝ}
    (hfMin : ∀ θ : E, fMin ≤ f θ) {η : ℝ} (hη : 0 < η) (hLη : (L : ℝ) * η ≤ 1)
    (θ₀ : E) {T : ℕ} (hT : 0 < T) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ‖∇ f (gradientDescent f η θ₀ t)‖ ^ 2 ≤
      2 / (η * (T : ℝ)) * (f θ₀ - fMin) := by
  have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsum := generator_sum_grad_norm_sq_le hf hfMin hη hLη θ₀ T
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (T : ℝ))
  refine hmul.trans_eq ?_
  field_simp

/-- **Section 5.1 Theorem 1** (`main.tex:433-438`):
under Assumptions 1–3, for any `δ > 0` and `T > 0` satisfying
`T ≥ (2 / (η * δ^2)) * (f θ₀ - fMin)`, there exists `t^* < T` such that
`‖∇ f (θ_{t^*})‖ ≤ δ`. -/
theorem generator_convergence_theorem {f : E → ℝ} {L : ℝ≥0} (hf : IsLSmooth f L) {fMin : ℝ}
    (hfMin : ∀ θ : E, fMin ≤ f θ) {η : ℝ} (hη : 0 < η) (hLη : (L : ℝ) * η ≤ 1)
    (θ₀ : E) {δ : ℝ} (hδ : 0 < δ) {T : ℕ} (hT : 0 < T)
    (hT_ge : 2 / (η * δ ^ 2) * (f θ₀ - fMin) ≤ (T : ℝ)) :
    ∃ t < T, ‖∇ f (gradientDescent f η θ₀ t)‖ ≤ δ := by
  have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsum := generator_sum_grad_norm_sq_le hf hfMin hη hLη θ₀ T
  have havg_le_sq :
      ∑ t ∈ Finset.range T, ‖∇ f (gradientDescent f η θ₀ t)‖ ^ 2 ≤ (T : ℝ) * δ ^ 2 := by
    have h1 : 2 / η * (f θ₀ - fMin) ≤ (T : ℝ) * δ ^ 2 := by
      have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
      have hmul := mul_le_mul_of_nonneg_right hT_ge hδ2.le
      refine le_trans ?_ hmul
      have hne : δ ^ 2 ≠ 0 := hδ2.ne'
      have hηne : η ≠ 0 := hη.ne'
      field_simp
      exact le_rfl
    exact hsum.trans h1
  by_contra hcontra
  push Not at hcontra
  have hstrict :
      (T : ℝ) * δ ^ 2 < ∑ t ∈ Finset.range T, ‖∇ f (gradientDescent f η θ₀ t)‖ ^ 2 := by
    have hlt : ∀ t ∈ Finset.range T, δ ^ 2 < ‖∇ f (gradientDescent f η θ₀ t)‖ ^ 2 := by
      intro t ht
      have hgt := hcontra t (Finset.mem_range.mp ht)
      nlinarith [norm_nonneg (∇ f (gradientDescent f η θ₀ t))]
    have hne : (Finset.range T).Nonempty := Finset.nonempty_range_iff.mpr hT.ne'
    have hs := Finset.sum_lt_sum_of_nonempty hne hlt
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hs
  linarith

/-- Specialization of Section 5.1 Theorem 1 with explicit `0 < L` and `η ≤ 1 / L`
matching the exact wording of Assumption 3 (`main.tex:401`). -/
theorem generator_convergence_theorem_inv_L {f : E → ℝ} {L : ℝ≥0} (hL : 0 < L)
    (hf : IsLSmooth f L) {fMin : ℝ} (hfMin : ∀ θ : E, fMin ≤ f θ) {η : ℝ} (hη : 0 < η)
    (hη_le : η ≤ 1 / (L : ℝ)) (θ₀ : E) {δ : ℝ} (hδ : 0 < δ) {T : ℕ} (hT : 0 < T)
    (hT_ge : 2 / (η * δ ^ 2) * (f θ₀ - fMin) ≤ (T : ℝ)) :
    ∃ t < T, ‖∇ f (gradientDescent f η θ₀ t)‖ ≤ δ := by
  have hLpos : (0 : ℝ) < (L : ℝ) := NNReal.coe_pos.mpr hL
  have hLη : (L : ℝ) * η ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hη_le hLpos.le
    simpa [mul_inv_cancel₀ hLpos.ne'] using h
  exact generator_convergence_theorem hf hfMin hη hLη θ₀ hδ hT hT_ge

/-! ### Section 5.2 Global Objective and Case 1 Convergence (`main.tex:440-487`) -/

/-- Global benign loss function `F(w) = (1 / |B|) * ∑_{i ∈ B} f_i(w)`
(Section 5.2 Assumption 2, `main.tex:452`). -/
noncomputable def globalLoss {ι : Type*} (B : Finset ι) (f : ι → E → ℝ) (w : E) : ℝ :=
  (1 / (B.card : ℝ)) * ∑ i ∈ B, f i w

/-- The gradient of `globalLoss B f` equals the unweighted average of the benign client gradients
`(1 / |B|) • ∑_{i ∈ B} ∇ (f i) w` (Section 5.2 Case 1, `main.tex:471`). -/
theorem gradient_globalLoss {ι : Type*} (B : Finset ι) (f : ι → E → ℝ) (w : E)
    (hdiff : ∀ i ∈ B, DifferentiableAt ℝ (f i) w) :
    ∇ (globalLoss B f) w = (1 / (B.card : ℝ)) • ∑ i ∈ B, ∇ (f i) w := by
  have hsum_hasFDeriv : ∀ S : Finset ι, (∀ i ∈ S, DifferentiableAt ℝ (f i) w) →
      HasFDerivAt (fun x ↦ ∑ i ∈ S, f i x)
        (InnerProductSpace.toDual ℝ E (∑ i ∈ S, ∇ (f i) w)) w := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty =>
      intro _
      simpa using (hasFDerivAt_const (0 : ℝ) w)
    | insert a s ha ih =>
      intro hs
      have ha_diff : DifferentiableAt ℝ (f a) w := hs a (Finset.mem_insert_self a s)
      have hs_diff : ∀ i ∈ s, DifferentiableAt ℝ (f i) w :=
        fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)
      have h1 : HasFDerivAt (f a) (InnerProductSpace.toDual ℝ E (∇ (f a) w)) w :=
        ha_diff.hasGradientAt
      have h2 := ih hs_diff
      have hadd := HasFDerivAt.add h1 h2
      have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        ext x
        exact Finset.sum_insert ha
      rw [heq, Finset.sum_insert ha, map_add]
      exact hadd
  have hsum := hsum_hasFDeriv B hdiff
  have hscaled : HasGradientAt (globalLoss B f) ((1 / (B.card : ℝ)) • ∑ i ∈ B, ∇ (f i) w) w := by
    change HasFDerivAt (fun x ↦ (1 / (B.card : ℝ)) * ∑ i ∈ B, f i x)
      (InnerProductSpace.toDual ℝ E ((1 / (B.card : ℝ)) • ∑ i ∈ B, ∇ (f i) w)) w
    rw [map_smul]
    exact HasFDerivAt.const_mul hsum (1 / (B.card : ℝ))
  exact hscaled.gradient

/-- Bounded client gradient variance across benign clients `B`
(Section 5.2 Assumption 2, `main.tex:455-458`):
`(1 / |B|) * ∑_{i ∈ B} ‖∇ f_i(w) - ∇ F(w)‖^2 ≤ σ^2` for all `w`. -/
def BoundedClientVariance {ι : Type*} (B : Finset ι) (f : ι → E → ℝ) (σ : ℝ) : Prop :=
  0 ≤ σ ∧ ∀ w : E,
    (1 / (B.card : ℝ)) * ∑ i ∈ B, ‖∇ (f i) w - ∇ (globalLoss B f) w‖ ^ 2 ≤ σ ^ 2

/-- Uniform gradient norm bound across benign clients `B`
(Section 5.2 Assumption 3, `main.tex:460-463`):
`‖∇ f_i(w)‖ ≤ v` for all `i ∈ B` and all `w`. -/
def BoundedClientGradient {ι : Type*} (B : Finset ι) (f : ι → E → ℝ) (v : ℝ) : Prop :=
  0 < v ∧ ∀ i ∈ B, ∀ w : E, ‖∇ (f i) w‖ ≤ v

/-- Consistency of Section 5.2 Assumptions 2 and 3: uniformly `v`-bounded client gradients
imply that the global gradient has norm at most `v` and the client gradient variance is bounded
by `v^2`. -/
theorem boundedClientVariance_of_boundedClientGradient {ι : Type*} {B : Finset ι}
    (hB : B.Nonempty) {f : ι → E → ℝ} {v : ℝ}
    (hdiff : ∀ i ∈ B, Differentiable ℝ (f i)) (hb : BoundedClientGradient B f v) :
    BoundedClientVariance B f v := by
  refine ⟨hb.1.le, fun w ↦ ?_⟩
  have hcard_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
  set gbar : E := ∇ (globalLoss B f) w
  have hgbar : gbar = (1 / (B.card : ℝ)) • ∑ i ∈ B, ∇ (f i) w :=
    gradient_globalLoss B f w (fun i hi ↦ hdiff i hi w)
  have hsum_eq : ∑ i ∈ B, ∇ (f i) w = (B.card : ℝ) • gbar := by
    rw [hgbar, smul_smul, mul_one_div_cancel hcard_pos.ne', one_smul]
  have hvar_id :
      ∑ i ∈ B, ‖∇ (f i) w - gbar‖ ^ 2 =
        (∑ i ∈ B, ‖∇ (f i) w‖ ^ 2) - (B.card : ℝ) * ‖gbar‖ ^ 2 := by
    have hexp : ∀ i ∈ B,
        ‖∇ (f i) w - gbar‖ ^ 2 =
          ‖∇ (f i) w‖ ^ 2 - 2 * ⟪∇ (f i) w, gbar⟫ + ‖gbar‖ ^ 2 := fun i _ ↦ by
      rw [norm_sub_sq_real]
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← sum_inner, hsum_eq, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, Finset.sum_const, nsmul_eq_mul]
    ring
  have hsum_le : ∑ i ∈ B, ‖∇ (f i) w‖ ^ 2 ≤ (B.card : ℝ) * v ^ 2 := by
    calc
      ∑ i ∈ B, ‖∇ (f i) w‖ ^ 2 ≤ ∑ _i ∈ B, v ^ 2 := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        exact pow_le_pow_left₀ (norm_nonneg _) (hb.2 i hi w) 2
      _ = (B.card : ℝ) * v ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
  have hnonneg : 0 ≤ (B.card : ℝ) * ‖gbar‖ ^ 2 :=
    mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hle : ∑ i ∈ B, ‖∇ (f i) w - gbar‖ ^ 2 ≤ (B.card : ℝ) * v ^ 2 := by linarith
  calc
    (1 / (B.card : ℝ)) * ∑ i ∈ B, ‖∇ (f i) w - gbar‖ ^ 2
        ≤ (1 / (B.card : ℝ)) * ((B.card : ℝ) * v ^ 2) :=
      mul_le_mul_of_nonneg_left hle (div_nonneg zero_le_one (Nat.cast_nonneg _))
    _ = v ^ 2 := by rw [one_div, inv_mul_cancel_left₀ hcard_pos.ne']

/-- **Section 5.2 Case 1 — Monotonicity of Global Loss** (`main.tex:478-480`):
under `L`-smoothness of `F`, `0 ≤ η`, and `L * η ≤ 1`, the benign gradient descent iterates
`w_t` satisfy `Antitone (fun t ↦ F (w_t))`. -/
theorem global_case1_loss_antitone {F : E → ℝ} {L : ℝ≥0} (hF : IsLSmooth F L) {η : ℝ}
    (hη : 0 ≤ η) (hLη : (L : ℝ) * η ≤ 1) (w₀ : E) :
    Antitone (fun t ↦ F (gradientDescent F η w₀ t)) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  have hstep := generator_descent_step_half hF hη hLη w₀ t
  have hgn : 0 ≤ (η / 2) * ‖∇ F (gradientDescent F η w₀ t)‖ ^ 2 := by positivity
  linarith

/-- **Section 5.2 Case 1 — Convergence of Global Loss** (`main.tex:480`):
when `F` is `L`-smooth, bounded below by `FInf`, and `0 ≤ η`, `L * η ≤ 1`, the loss sequence
`F (w_t)` converges to a finite limit `FStar ≥ FInf`. -/
theorem global_case1_loss_converges {F : E → ℝ} {L : ℝ≥0} (hF : IsLSmooth F L) {FInf : ℝ}
    (hFInf : ∀ w : E, FInf ≤ F w) {η : ℝ} (hη : 0 ≤ η) (hLη : (L : ℝ) * η ≤ 1) (w₀ : E) :
    ∃ FStar : ℝ, FInf ≤ FStar ∧
      Tendsto (fun t ↦ F (gradientDescent F η w₀ t)) atTop (𝓝 FStar) := by
  have hanti := global_case1_loss_antitone hF hη hLη w₀
  have hbdd : BddBelow (Set.range fun t ↦ F (gradientDescent F η w₀ t)) :=
    ⟨FInf, by rintro _ ⟨t, rfl⟩; exact hFInf _⟩
  refine ⟨⨅ t, F (gradientDescent F η w₀ t), le_ciInf (fun t ↦ hFInf _),
    tendsto_atTop_ciInf hanti hbdd⟩

/-- **Section 5.2 Case 1 — Cesàro Average Gradient Convergence** (`main.tex:482-485`):
`(1 / T) * ∑_{t=0}^{T-1} ‖∇ F (w_t)‖^2 → 0` as `T → ∞`. -/
theorem global_case1_avg_grad_norm_sq_tendsto_zero {F : E → ℝ} {L : ℝ≥0} (hF : IsLSmooth F L)
    {FInf : ℝ} (hFInf : ∀ w : E, FInf ≤ F w) {η : ℝ} (hη : 0 < η) (hLη : (L : ℝ) * η ≤ 1)
    (w₀ : E) :
    Tendsto
      (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ‖∇ F (gradientDescent F η w₀ t)‖ ^ 2)
      atTop (𝓝 0) := by
  have hupper : Tendsto (fun T : ℕ ↦ (2 / η * (F w₀ - FInf)) / (T : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero' ?_ ?_ hupper
  · exact Eventually.of_forall fun T ↦ by
      positivity
  · filter_upwards [eventually_gt_atTop 0] with T hT
    have havg := generator_avg_grad_norm_sq_le hF hFInf hη hLη w₀ hT
    refine havg.trans_eq ?_
    field_simp

/-- **Section 5.2 Case 1 — Running Minimum Squared Gradient Norm Convergence** (`main.tex:486`):
`min_{0 ≤ t < T} ‖∇ F (w_t)‖^2 → 0` as `T → ∞` (expressed via `Finset.inf'` on `range (T + 1)`). -/
theorem global_case1_min_grad_norm_sq_tendsto_zero {F : E → ℝ} {L : ℝ≥0} (hF : IsLSmooth F L)
    {FInf : ℝ} (hFInf : ∀ w : E, FInf ≤ F w) {η : ℝ} (hη : 0 < η) (hLη : (L : ℝ) * η ≤ 1)
    (w₀ : E) :
    Tendsto
      (fun T : ℕ ↦
        (Finset.range (T + 1)).inf' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero T))
          (fun t ↦ ‖∇ F (gradientDescent F η w₀ t)‖ ^ 2))
      atTop (𝓝 0) := by
  have havg := (global_case1_avg_grad_norm_sq_tendsto_zero hF hFInf hη hLη w₀).comp
    (tendsto_add_atTop_nat 1)
  refine squeeze_zero ?_ ?_ havg
  · intro T
    exact Finset.le_inf' _ _ fun t _ ↦ sq_nonneg _
  · intro T
    have hTpos : (0 : ℝ) < (T + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos T)
    set m : ℝ :=
      (Finset.range (T + 1)).inf' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero T))
        (fun t ↦ ‖∇ F (gradientDescent F η w₀ t)‖ ^ 2)
    have hsum : ((T + 1 : ℕ) : ℝ) * m ≤
        ∑ t ∈ Finset.range (T + 1), ‖∇ F (gradientDescent F η w₀ t)‖ ^ 2 := by
      calc
        ((T + 1 : ℕ) : ℝ) * m = ∑ _t ∈ Finset.range (T + 1), m := by simp
        _ ≤ ∑ t ∈ Finset.range (T + 1), ‖∇ F (gradientDescent F η w₀ t)‖ ^ 2 :=
          Finset.sum_le_sum fun t ht ↦ Finset.inf'_le _ ht
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / ((T + 1 : ℕ) : ℝ))
    have hcancel : (1 / ((T + 1 : ℕ) : ℝ)) * (((T + 1 : ℕ) : ℝ) * m) = m := by
      rw [one_div, inv_mul_cancel_left₀ hTpos.ne']
    rw [hcancel] at hmul
    exact hmul

/-- **Section 5.2 Case 1 — Pointwise Gradient Convergence to Zero** (`main.tex:486`):
because `∑_{t=0}^{∞} ‖∇ F (w_t)‖^2 < ∞`, in fact the full sequence satisfies
`‖∇ F (w_t)‖ → 0` as `t → ∞`. -/
theorem global_case1_grad_norm_tendsto_zero {F : E → ℝ} {L : ℝ≥0} (hF : IsLSmooth F L)
    {FInf : ℝ} (hFInf : ∀ w : E, FInf ≤ F w) {η : ℝ} (hη : 0 < η) (hLη : (L : ℝ) * η ≤ 1)
    (w₀ : E) :
    Tendsto (fun t : ℕ ↦ ‖∇ F (gradientDescent F η w₀ t)‖) atTop (𝓝 0) := by
  have hsum : Summable (fun t : ℕ ↦ ‖∇ F (gradientDescent F η w₀ t)‖ ^ 2) := by
    refine summable_of_sum_range_le (c := 2 / η * (F w₀ - FInf))
      (fun t ↦ sq_nonneg _) (fun T ↦ generator_sum_grad_norm_sq_le hF hFInf hη hLη w₀ T)
  have hsq : Tendsto (fun t : ℕ ↦ ‖∇ F (gradientDescent F η w₀ t)‖ ^ 2) atTop (𝓝 0) :=
    hsum.tendsto_atTop_zero
  have hsqrt :
      Tendsto (fun t : ℕ ↦ Real.sqrt (‖∇ F (gradientDescent F η w₀ t)‖ ^ 2))
        atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

end SmoothDescent

section Witness

/-- Concrete non-convex `1`-smooth objective on `ℝ²` (`EuclideanSpace ℝ (Fin 2)`):
`f(x) = (1 - cos (x 0)) + (1 - cos (x 1))`, used for the joint non-vacuity witness. -/
noncomputable def witnessNonconvexObj (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 - Real.cos (x 0)) + (1 - Real.cos (x 1))

private lemma hasGradientAt_witnessNonconvexObj (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt witnessNonconvexObj
      (WithLp.toLp 2 ![Real.sin (x 0), Real.sin (x 1)]) x := by
  have hproj0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hproj1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - Real.cos (y 0))
      (Real.sin (x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x := by
    have hcos := (Real.hasDerivAt_cos (x 0)).comp_hasFDerivAt x hproj0
    simpa [Function.comp_def, neg_smul] using hcos.const_sub (1 : ℝ)
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - Real.cos (y 1))
      (Real.sin (x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
    have hcos := (Real.hasDerivAt_cos (x 1)).comp_hasFDerivAt x hproj1
    simpa [Function.comp_def, neg_smul] using hcos.const_sub (1 : ℝ)
  have hsum := h0.add h1
  have hdual :
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
          (WithLp.toLp 2 ![Real.sin (x 0), Real.sin (x 1)]) =
        Real.sin (x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          Real.sin (x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by
    ext v
    simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two, mul_comm]
  rw [← hdual] at hsum
  exact hsum

/-- **Joint Non-Vacuity Witness for Sections 5.1 and 5.2**:
the genuinely non-convex objective `f(x) = (1 - cos x₀) + (1 - cos x₁)` on
`EuclideanSpace ℝ (Fin 2)` satisfies `IsLSmooth f 1`, `∀ x, 0 ≤ f x`, `¬ ConvexOn ℝ Set.univ f`,
has nonzero initial gradient at `x₀ = (π/2, 0)`, and satisfies `BoundedClientGradient` and
`BoundedClientVariance` for a two-client benign family. -/
theorem smooth_nonconvex_nonvacuity_witness :
    IsLSmooth witnessNonconvexObj 1 ∧
      (∀ x, 0 ≤ witnessNonconvexObj x) ∧
      ¬ ConvexOn ℝ Set.univ witnessNonconvexObj ∧
      ‖∇ witnessNonconvexObj (WithLp.toLp 2 ![Real.pi / 2, 0])‖ = 1 ∧
      BoundedClientGradient (Finset.univ : Finset (Fin 2))
        (fun _ ↦ witnessNonconvexObj) 2 ∧
      BoundedClientVariance (Finset.univ : Finset (Fin 2))
        (fun _ ↦ witnessNonconvexObj) 2 := by
  have hgrad : ∀ x, ∇ witnessNonconvexObj x =
      WithLp.toLp 2 ![Real.sin (x 0), Real.sin (x 1)] :=
    fun x ↦ (hasGradientAt_witnessNonconvexObj x).gradient
  have hdiff : Differentiable ℝ witnessNonconvexObj :=
    fun x ↦ (hasGradientAt_witnessNonconvexObj x).differentiableAt
  have hsin_lip : ∀ a b : ℝ, |Real.sin a - Real.sin b| ≤ |a - b| := fun a b ↦ by
    have h := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := Real.sin) (C := 1)
      (fun t _ ↦ Real.differentiableAt_sin)
      (fun t _ ↦ by
        rw [Real.deriv_sin, Real.norm_eq_abs]
        exact Real.abs_cos_le_one t)
      (Set.mem_univ b) (Set.mem_univ a)
    simpa [Real.norm_eq_abs] using h
  have hsmooth : IsLSmooth witnessNonconvexObj 1 := by
    rw [isLSmooth_iff]
    refine ⟨hdiff, fun x y ↦ ?_⟩
    rw [hgrad x, hgrad y, NNReal.coe_one, one_mul]
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have h0 : (Real.sin (x 0) - Real.sin (y 0)) ^ 2 ≤ (x 0 - y 0) ^ 2 :=
      sq_le_sq.mpr (hsin_lip (x 0) (y 0))
    have h1 : (Real.sin (x 1) - Real.sin (y 1)) ^ 2 ≤ (x 1 - y 1) ^ 2 :=
      sq_le_sq.mpr (hsin_lip (x 1) (y 1))
    have hnorm_lhs :
        ‖WithLp.toLp 2 ![Real.sin (x 0), Real.sin (x 1)] -
          WithLp.toLp 2 ![Real.sin (y 0), Real.sin (y 1)]‖ ^ 2 =
          (Real.sin (x 0) - Real.sin (y 0)) ^ 2 + (Real.sin (x 1) - Real.sin (y 1)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    have hnorm_rhs : ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    linarith
  have hnonneg : ∀ x, 0 ≤ witnessNonconvexObj x := fun x ↦ by
    unfold witnessNonconvexObj
    linarith [Real.cos_le_one (x 0), Real.cos_le_one (x 1)]
  have hnotconv : ¬ ConvexOn ℝ Set.univ witnessNonconvexObj := by
    intro hconv
    set p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi / 2, 0]
    set q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 * Real.pi / 2, 0]
    have hineq := hconv.2 (Set.mem_univ p) (Set.mem_univ q)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hmid : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q = WithLp.toLp 2 ![Real.pi, 0] := by
      ext i
      fin_cases i
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, p, q, Fin.zero_eta,
          Matrix.cons_val_zero]
        ring
      · simp [p, q]
    rw [hmid] at hineq
    have hfp : witnessNonconvexObj p = 1 := by
      simp [witnessNonconvexObj, p, Real.cos_pi_div_two]
    have hfq : witnessNonconvexObj q = 1 := by
      have hcos : Real.cos (3 * Real.pi / 2) = 0 := by
        rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
          Real.cos_pi_div_two, neg_zero]
      simp [witnessNonconvexObj, q, hcos]
    have hfm : witnessNonconvexObj (WithLp.toLp 2 ![Real.pi, 0]) = 2 := by
      simp only [witnessNonconvexObj, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Real.cos_pi, Real.cos_zero]
      norm_num
    rw [hfp, hfq, hfm] at hineq
    norm_num at hineq
  have hinit : ‖∇ witnessNonconvexObj (WithLp.toLp 2 ![Real.pi / 2, 0])‖ = 1 := by
    rw [hgrad]
    have hsq : ‖(WithLp.toLp 2 ![Real.sin (Real.pi / 2), Real.sin 0] :
        EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, Real.sin_pi_div_two]
    have hv : (WithLp.toLp 2 ![Real.sin ((WithLp.toLp 2 ![Real.pi / 2, 0] :
        EuclideanSpace ℝ (Fin 2)) 0), Real.sin ((WithLp.toLp 2 ![Real.pi / 2, 0] :
        EuclideanSpace ℝ (Fin 2)) 1)] : EuclideanSpace ℝ (Fin 2)) =
        WithLp.toLp 2 ![Real.sin (Real.pi / 2), Real.sin 0] := by
      ext i
      fin_cases i <;> simp
    rw [hv]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.sin (Real.pi / 2), Real.sin 0] :
      EuclideanSpace ℝ (Fin 2))]
  have hbg : BoundedClientGradient (Finset.univ : Finset (Fin 2))
      (fun _ ↦ witnessNonconvexObj) 2 := by
    refine ⟨by norm_num, fun _ _ x ↦ ?_⟩
    rw [hgrad]
    have hsq : ‖(WithLp.toLp 2 ![Real.sin (x 0), Real.sin (x 1)] :
        EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ 4 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      nlinarith [Real.sin_sq_le_one (x 0), Real.sin_sq_le_one (x 1)]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.sin (x 0), Real.sin (x 1)] :
      EuclideanSpace ℝ (Fin 2))]
  have hbv : BoundedClientVariance (Finset.univ : Finset (Fin 2))
      (fun _ ↦ witnessNonconvexObj) 2 :=
    boundedClientVariance_of_boundedClientGradient Finset.univ_nonempty (fun _ _ ↦ hdiff) hbg
  exact ⟨hsmooth, hnonneg, hnotconv, hinit, hbg, hbv⟩

end Witness

attribute [nolint defsWithUnderscore] IsLSmooth gradientDescent globalLoss
  BoundedClientVariance BoundedClientGradient witnessNonconvexObj

end Papers.arxiv_2605_22506
