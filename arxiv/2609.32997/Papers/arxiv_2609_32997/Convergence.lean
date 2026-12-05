/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lateef O. Jolaoso, Professer V. Ndlovu, Maggie Aphane, "A Riemannian Inertial Adaptive Gradient
Method with Momentum Restart", arXiv:2609.32997, https://arxiv.org/abs/2609.32997. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2609_32997/README.md. -/

public import PaperLib.Optimization.RiemannianGradient.Smoothness
public import Papers.arxiv_2609_32997.Algorithm

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Sequences
import Mathlib.Tactic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic

/-!
# Convergence Analysis of RIAG-R

Formalization of Section 3.2 (Convergence Analysis) of Lateef O. Jolaoso, Professer V. Ndlovu,
and Maggie Aphane, *A Riemannian Inertial Adaptive Gradient Method with Momentum Restart*
(`arXiv:2609.32997`):

* **Lemma 3.2 (`\label{lem:descent}`)**: one-step descent inequality for RIAG-R
  (`Papers.arxiv_2609_32997.riagR_one_step_descent`), together with Remark 3.3's non-inertial RGD
  specialization `μ = 0` (`Papers.arxiv_2609_32997.riagR_one_step_descent_zero_momentum`).
* **Lemma 3.4 (`\label{lem:summability}`)**: finite telescoping bound
  (`Papers.arxiv_2609_32997.riagR_telescoping_sum_le`), squared-displacement Young bound
  (`Papers.arxiv_2609_32997.riagR_dist_succ_sq_le`), Lyapunov energy recursion
  (`Papers.arxiv_2609_32997.riagR_lyapunov_step_le`), square-summability of inter-iterate
  displacements and weighted gradient norms (`Papers.arxiv_2609_32997.riagR_summability`),
  vanishing liminf under non-summable step sizes (`riagR_liminf_grad_eq_zero`),
  and full convergence to zero when `inf_n α_n > 0`
  (`Papers.arxiv_2609_32997.riagR_tendsto_grad_zero_of_pos_inf`).
* **AdaGrad positive-infimum bridge**: unconditional square-summability of gradient norms and
  inter-iterate displacements whenever `0 < inf_n α_n`
  (`riagR_summable_of_alpha_pos_inf`), used directly in Theorems 3.5, 3.6, and
  Proposition 3.7 without adding any extra step-size stability hypothesis beyond the paper's
  statements.
* **Theorem 3.5 (`\label{thm:complexity}`)**: `O(ε⁻²)` iteration complexity bound for the best
  squared gradient norm (`Papers.arxiv_2609_32997.riagR_iteration_complexity`).
* **Theorem 3.6 (`\label{thm:cluster}`)**: existence and criticality of every cluster point for
  bounded trajectories (`Papers.arxiv_2609_32997.riagR_cluster_points_critical`).
* **Proposition 3.7 (`\label{cor:linear-rate}`)**: geometric objective-gap decrease up to an
  inertia-dependent residual under the Riemannian Polyak–Łojasiewicz inequality
  (`Papers.arxiv_2609_32997.riagR_linear_rate_pl`), together with Remark 3.8's residual-free `μ = 0`
  specialization (`Papers.arxiv_2609_32997.riagR_linear_rate_pl_zero_momentum`).

## Main declarations

* `Papers.arxiv_2609_32997.riagR_one_step_descent`
* `Papers.arxiv_2609_32997.riagR_one_step_descent_zero_momentum`
* `Papers.arxiv_2609_32997.riagR_telescoping_sum_le`
* `Papers.arxiv_2609_32997.riagR_dist_succ_sq_le`
* `Papers.arxiv_2609_32997.riagR_lyapunov_step_le`
* `Papers.arxiv_2609_32997.riagR_summability`
* `Papers.arxiv_2609_32997.riagR_liminf_grad_eq_zero`
* `Papers.arxiv_2609_32997.riagR_tendsto_grad_zero_of_pos_inf`
* `Papers.arxiv_2609_32997.riagR_summable_of_alpha_pos_inf`
* `Papers.arxiv_2609_32997.riagR_pos_inf_alpha_of_stability`
* `Papers.arxiv_2609_32997.riagR_iteration_complexity`
* `Papers.arxiv_2609_32997.riagR_cluster_points_critical`
* `Papers.arxiv_2609_32997.riagR_linear_rate_pl`
* `Papers.arxiv_2609_32997.riagR_linear_rate_pl_zero_momentum`

## Source correspondence

Anchored to `RIAG-R_Main_paper.tex` (`arXiv:2609.32997`):
* `\label{lem:descent}`: `riagR_one_step_descent`.
* `\label{cor:rgd-special-case}`: `riagR_one_step_descent_zero_momentum`.
* `\label{lem:summability}`: `riagR_telescoping_sum_le`, `riagR_summability`,
  `riagR_liminf_grad_eq_zero`, `riagR_tendsto_grad_zero_of_pos_inf`.
* `\label{thm:complexity}`: `riagR_iteration_complexity`.
* `\label{thm:cluster}`: `riagR_cluster_points_critical`.
* `\label{cor:linear-rate}`: `riagR_linear_rate_pl`, `riagR_linear_rate_pl_zero_momentum`.
-/

@[expose] public section

open Bundle Filter Finset Manifold Metric Optimization Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2609_32997

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

/-! ### 1. One-Step Descent Inequality (Lemma 3.2 and Remark 3.3) -/

/-- One-step descent inequality for RIAG-R.
For any trajectory satisfying `IsRIAGRSeq` on a complete Riemannian manifold with `L`-Lipschitz
Riemannian gradient and `0 ≤ μ`, every iteration `n ≥ 1` satisfies
`f (x (n + 1)) ≤ f (x n) - alpha n * (1 - L * alpha n / 2) * ‖grad f (w n)‖ ^ 2
  + (L * muTilde n ^ 2 / 2) * dist (x n) (x (n - 1)) ^ 2`. -/
theorem riagR_one_step_descent
    {f : M → ℝ} {L η μ ε : ℝ}
    {x w : ℕ → M} {d : ∀ n : ℕ, TangentSpace I (x n)}
    {muBar muTilde G alpha : ℕ → ℝ}
    (hL : HasRiemannianLipschitzGrad I f L)
    (hμ : 0 ≤ μ)
    (hseq : IsRIAGRSeq I f η μ ε x w d muBar muTilde G alpha)
    {n : ℕ} (hn : 1 ≤ n) :
    f (x (n + 1)) ≤
      f (x n) - alpha n * (1 - L * alpha n / 2) * ‖mgradient I f (w n)‖ ^ 2 +
        (L * muTilde n ^ 2 / 2) * dist (x n) (x (n - 1)) ^ 2 := by
  have hstep := hseq.2 n hn
  have hgrad_step :
      f (x (n + 1)) ≤
        f (w n) - alpha n * (1 - L * alpha n / 2) * ‖mgradient I f (w n)‖ ^ 2 := by
    rw [hstep.2.2.2.2.2.2]
    have hdesc := riemannianDescent_le hL (w n) (-alpha n • mgradient I f (w n))
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, neg_sq] at hdesc
    linarith
  have hinertial_step :
      f (w n) ≤ f (x n) + (L * muTilde n ^ 2 / 2) * dist (x n) (x (n - 1)) ^ 2 := by
    rw [hstep.2.2.2.1]
    have hdesc := riemannianDescent_le hL (x n) (muTilde n • d n)
    rw [real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      hseq.norm_d_eq_dist hn] at hdesc
    have hrestart : muTilde n * inner ℝ (mgradient I f (x n)) (d n) ≤ 0 :=
      hseq.muTilde_mul_inner_nonpos hμ hn
    linarith
  linarith

/-- Zero-momentum specialization (`μ = 0`): RIAG-R reduces to AdaGrad Riemannian gradient descent
(`w n = x n` and `muTilde n = 0` for all `n ≥ 1`), and the one-step descent inequality simplifies
to `f (x (n + 1)) ≤ f (x n) - alpha n * (1 - L * alpha n / 2) * ‖grad f (x n)‖ ^ 2`. -/
theorem riagR_one_step_descent_zero_momentum
    {f : M → ℝ} {L η ε : ℝ}
    {x w : ℕ → M} {d : ∀ n : ℕ, TangentSpace I (x n)}
    {muBar muTilde G alpha : ℕ → ℝ}
    (hL : HasRiemannianLipschitzGrad I f L)
    (hseq : IsRIAGRSeq I f η 0 ε x w d muBar muTilde G alpha)
    {n : ℕ} (hn : 1 ≤ n) :
    muTilde n = 0 ∧ w n = x n ∧
      f (x (n + 1)) ≤
        f (x n) - alpha n * (1 - L * alpha n / 2) * ‖mgradient I f (x n)‖ ^ 2 := by
  have hmt : muTilde n = 0 :=
    le_antisymm (hseq.muTilde_le le_rfl hn) (hseq.muTilde_nonneg le_rfl hn)
  have hw : w n = x n := by
    rw [(hseq.2 n hn).2.2.2.1, hmt, zero_smul, riemannianExp_zero]
  refine ⟨hmt, hw, ?_⟩
  have hdesc := riagR_one_step_descent hL le_rfl hseq hn
  rw [hmt, hw] at hdesc
  linarith

/-! ### 2. Telescoping, Displacement Young Bound, and Lyapunov Summability (Lemma 3.4) -/

/-- Finite telescoping descent sum bound for every `N : ℕ` under `HasRiemannianLipschitzGrad I f L`,
`∀ z, fStar ≤ f z`, and `0 ≤ μ`. -/
theorem riagR_telescoping_sum_le
    {f : M → ℝ} {L fStar η μ ε : ℝ}
    {x w : ℕ → M} {d : ∀ n : ℕ, TangentSpace I (x n)}
    {muBar muTilde G alpha : ℕ → ℝ}
    (hL : HasRiemannianLipschitzGrad I f L)
    (hlow : ∀ z : M, fStar ≤ f z)
    (hμ : 0 ≤ μ)
    (hseq : IsRIAGRSeq I f η μ ε x w d muBar muTilde G alpha)
    (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, alpha n * (1 - L * alpha n / 2) * ‖mgradient I f (w n)‖ ^ 2 ≤
      f (x 1) - fStar +
        (L / 2) * ∑ n ∈ Finset.Icc 1 N, muTilde n ^ 2 * dist (x n) (x (n - 1)) ^ 2 := by
  have htel :
      ∑ n ∈ Finset.Icc 1 N, (f (x n) - f (x (n + 1))) = f (x 1) - f (x (N + 1)) := by
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih]
      ring
  have hstep_sum :
      ∑ n ∈ Finset.Icc 1 N, alpha n * (1 - L * alpha n / 2) * ‖mgradient I f (w n)‖ ^ 2 ≤
        ∑ n ∈ Finset.Icc 1 N,
          ((f (x n) - f (x (n + 1))) + (L / 2) * (muTilde n ^ 2 * dist (x n) (x (n - 1)) ^ 2)) := by
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have h1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hdesc := riagR_one_step_descent hL hμ hseq h1
    linarith
  rw [Finset.sum_add_distrib, htel, ← Finset.mul_sum] at hstep_sum
  linarith [hlow (x (N + 1))]

omit [CompleteSpace M] in
/-- Squared displacement Young bound: for `0 ≤ μ < 1`, `0 < η`, `0 < ε`, and every `n ≥ 1`,
`dist (x (n + 1)) (x n) ^ 2 ≤ ((1 + μ ^ 2) / (1 - μ ^ 2)) * alpha n ^ 2 * ‖grad f (w n)‖ ^ 2
  + ((1 + μ ^ 2) / 2) * dist (x n) (x (n - 1)) ^ 2`. -/
theorem riagR_dist_succ_sq_le
    {f : M → ℝ} {η μ ε : ℝ}
    {x w : ℕ → M} {d : ∀ n : ℕ, TangentSpace I (x n)}
    {muBar muTilde G alpha : ℕ → ℝ}
    (hη : 0 < η) (hε : 0 < ε) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hseq : IsRIAGRSeq I f η μ ε x w d muBar muTilde G alpha)
    {n : ℕ} (hn : 1 ≤ n) :
    dist (x (n + 1)) (x n) ^ 2 ≤
      ((1 + μ ^ 2) / (1 - μ ^ 2)) * alpha n ^ 2 * ‖mgradient I f (w n)‖ ^ 2 +
        ((1 + μ ^ 2) / 2) * dist (x n) (x (n - 1)) ^ 2 := by
  have hα_pos : 0 < alpha n := hseq.alpha_pos hη hε hn
  have htri : dist (x (n + 1)) (x n) ≤
      alpha n * ‖mgradient I f (w n)‖ + μ * dist (x n) (x (n - 1)) := by
    calc dist (x (n + 1)) (x n)
        ≤ dist (x (n + 1)) (w n) + dist (w n) (x n) := dist_triangle _ _ _
      _ ≤ alpha n * ‖mgradient I f (w n)‖ + muTilde n * dist (x n) (x (n - 1)) :=
          add_le_add (hseq.dist_succ_w_le hn hα_pos.le) (hseq.dist_w_self_le_muTilde hμ0 hn)
      _ ≤ alpha n * ‖mgradient I f (w n)‖ + μ * dist (x n) (x (n - 1)) := by
          gcongr
          exact hseq.muTilde_le hμ0 hn
  by_cases hμz : μ = 0
  · subst hμz
    simp only [zero_mul, add_zero, sq, mul_zero, sub_zero, div_one] at htri ⊢
    have hsq : dist (x (n + 1)) (x n) ^ 2 ≤ (alpha n * ‖mgradient I f (w n)‖) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg htri 2
    have hnn : 0 ≤ (1 / 2 : ℝ) * (dist (x n) (x (n - 1)) * dist (x n) (x (n - 1))) := by
      positivity
    nlinarith
  · have hμ_pos : 0 < μ := lt_of_le_of_ne hμ0 (Ne.symm hμz)
    have hden : 0 < 1 - μ ^ 2 := by nlinarith
    have hθ : 0 < 2 * μ ^ 2 / (1 - μ ^ 2) := by positivity
    have hsq1 : dist (x (n + 1)) (x n) ^ 2 ≤
        (alpha n * ‖mgradient I f (w n)‖ + μ * dist (x n) (x (n - 1))) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg htri 2
    have hy := young_add_sq_le (alpha n * ‖mgradient I f (w n)‖)
      (μ * dist (x n) (x (n - 1))) hθ
    have h1 : 1 + 2 * μ ^ 2 / (1 - μ ^ 2) = (1 + μ ^ 2) / (1 - μ ^ 2) := by
      field_simp
      ring
    have h2 : (1 + 1 / (2 * μ ^ 2 / (1 - μ ^ 2))) * μ ^ 2 = (1 + μ ^ 2) / 2 := by
      field_simp
      ring
    have hrhs :
        (1 + 2 * μ ^ 2 / (1 - μ ^ 2)) * (alpha n * ‖mgradient I f (w n)‖) ^ 2 +
          (1 + 1 / (2 * μ ^ 2 / (1 - μ ^ 2))) * (μ * dist (x n) (x (n - 1))) ^ 2 =
        ((1 + μ ^ 2) / (1 - μ ^ 2)) * alpha n ^ 2 * ‖mgradient I f (w n)‖ ^ 2 +
          ((1 + μ ^ 2) / 2) * dist (x n) (x (n - 1)) ^ 2 := by
      rw [h1, mul_pow, mul_pow]
      calc ((1 + μ ^ 2) / (1 - μ ^ 2)) * (alpha n ^ 2 * ‖mgradient I f (w n)‖ ^ 2) +
            (1 + 1 / (2 * μ ^ 2 / (1 - μ ^ 2))) * (μ ^ 2 * dist (x n) (x (n - 1)) ^ 2)
          = ((1 + μ ^ 2) / (1 - μ ^ 2)) * alpha n ^ 2 * ‖mgradient I f (w n)‖ ^ 2 +
            ((1 + 1 / (2 * μ ^ 2 / (1 - μ ^ 2))) * μ ^ 2) * dist (x n) (x (n - 1)) ^ 2 := by ring
        _ = _ := by rw [h2]
    linarith

/-- One-step Lyapunov energy recursion:
with `E n = (f (x n) - fStar) + betaConst L μ * dist (x n) (x (n - 1)) ^ 2`, every `n ≥ 1`
satisfies
`E (n + 1) ≤ E n - (L * μ ^ 2 / 2) * dist (x n) (x (n - 1)) ^ 2
  - alpha n * (1 - lyapSmoothConst L μ * alpha n) * ‖grad f (w n)‖ ^ 2`. -/
theorem riagR_lyapunov_step_le
    {f : M → ℝ} {L fStar η μ ε : ℝ}
    {x w : ℕ → M} {d : ∀ n : ℕ, TangentSpace I (x n)}
    {muBar muTilde G alpha : ℕ → ℝ}
    (hL : HasRiemannianLipschitzGrad I f L)
    (hη : 0 < η) (hε : 0 < ε) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hseq : IsRIAGRSeq I f η μ ε x w d muBar muTilde G alpha)
    {n : ℕ} (hn : 1 ≤ n) :
    (f (x (n + 1)) - fStar) + betaConst L μ * dist (x (n + 1)) (x n) ^ 2 ≤
      (f (x n) - fStar) + betaConst L μ * dist (x n) (x (n - 1)) ^ 2 -
        (L * μ ^ 2 / 2) * dist (x n) (x (n - 1)) ^ 2 -
        alpha n * (1 - lyapSmoothConst L μ * alpha n) * ‖mgradient I f (w n)‖ ^ 2 := by
  have hdesc := riagR_one_step_descent hL hμ0 hseq hn
  have hdisp := riagR_dist_succ_sq_le hη hε hμ0 hμ1 hseq hn
  have hβ_nn : 0 ≤ betaConst L μ := betaConst_nonneg hL.nonneg hμ0 hμ1
  have hmt_sq : muTilde n ^ 2 ≤ μ ^ 2 :=
    pow_le_pow_left₀ (hseq.muTilde_nonneg hμ0 hn) (hseq.muTilde_le hμ0 hn) 2
  have hLmt : (L * muTilde n ^ 2 / 2) * dist (x n) (x (n - 1)) ^ 2 ≤
      (L * μ ^ 2 / 2) * dist (x n) (x (n - 1)) ^ 2 := by
    have hLnn : 0 ≤ L := hL.nonneg
    gcongr
  have hβdisp : betaConst L μ * dist (x (n + 1)) (x n) ^ 2 ≤
      kappaMu L μ * alpha n ^ 2 * ‖mgradient I f (w n)‖ ^ 2 +
        betaConst L μ * ((1 + μ ^ 2) / 2) * dist (x n) (x (n - 1)) ^ 2 := by
    calc betaConst L μ * dist (x (n + 1)) (x n) ^ 2
        ≤ betaConst L μ * (((1 + μ ^ 2) / (1 - μ ^ 2)) * alpha n ^ 2 * ‖mgradient I f (w n)‖ ^ 2 +
            ((1 + μ ^ 2) / 2) * dist (x n) (x (n - 1)) ^ 2) :=
          mul_le_mul_of_nonneg_left hdisp hβ_nn
      _ = (betaConst L μ * ((1 + μ ^ 2) / (1 - μ ^ 2))) * alpha n ^ 2 * ‖mgradient I f (w n)‖ ^ 2 +
            betaConst L μ * ((1 + μ ^ 2) / 2) * dist (x n) (x (n - 1)) ^ 2 := by ring
      _ = _ := by rw [← kappaMu_def]
  have hden : 1 - μ ^ 2 ≠ 0 := by nlinarith
  have hcoeff_dist :
      L * μ ^ 2 / 2 + betaConst L μ * ((1 + μ ^ 2) / 2) = betaConst L μ - L * μ ^ 2 / 2 := by
    rw [betaConst_def]
    field_simp [hden]
    ring
  have hcoeff_grad :
      -(alpha n * (1 - L * alpha n / 2)) + kappaMu L μ * alpha n ^ 2 =
        -(alpha n * (1 - lyapSmoothConst L μ * alpha n)) := by
    rw [lyapSmoothConst_def]
    ring
  have hcomb :
      (f (x (n + 1)) - fStar) + betaConst L μ * dist (x (n + 1)) (x n) ^ 2 ≤
        (f (x n) - fStar) +
          (-(alpha n * (1 - L * alpha n / 2)) + kappaMu L μ * alpha n ^ 2) *
            ‖mgradient I f (w n)‖ ^ 2 +
          (L * μ ^ 2 / 2 + betaConst L μ * ((1 + μ ^ 2) / 2)) *
            dist (x n) (x (n - 1)) ^ 2 := by
    linarith
  rw [hcoeff_dist, hcoeff_grad] at hcomb
  linarith

private lemma sum_Icc_eq_sum_range (u : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, u k = ∑ k ∈ Finset.range N, u (k + 1) := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih, Finset.sum_range_succ]

private lemma sum_Icc_succ_sub (v : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (v n - v (n - 1)) = v N - v 0 := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih, Nat.add_sub_cancel]
    ring

private lemma sum_Icc_pred_eq (v : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 (N + 1), v (n - 1) = v 0 + ∑ n ∈ Finset.Icc 1 N, v n := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 2), ih, Nat.add_sub_cancel,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    ring

private lemma sum_Icc_pred_le (v : ℕ → ℝ) (hv : ∀ n, 0 ≤ v n) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, v (n - 1) ≤ v 0 + ∑ n ∈ Finset.Icc 1 N, v n := by
  rcases N with _ | k
  · simp [hv 0]
  · rw [sum_Icc_pred_eq, Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    linarith [hv (k + 1)]

/-- Helper: if a nonnegative sequence `u : ℕ → ℝ` has partial sums `∑ k ∈ Icc 1 N, u k ≤ B`
for all `N`, then `fun k ↦ u (k + 1)` is summable. -/
private lemma summable_shift_of_sum_Icc_le {u : ℕ → ℝ} {B : ℝ}
    (hu : ∀ k : ℕ, 0 ≤ u (k + 1))
    (hsum : ∀ N : ℕ, ∑ k ∈ Finset.Icc 1 N, u k ≤ B) :
    Summable (fun k : ℕ ↦ u (k + 1)) := by
  refine summable_of_sum_range_le (c := B) hu fun N ↦ ?_
  rw [← sum_Icc_eq_sum_range]
  exact hsum N

/-- Helper: if `Summable (fun k ↦ u (k + 1) ^ 2)` with `0 ≤ u`, then `u n → 0`. -/
private lemma tendsto_zero_of_summable_sq {u : ℕ → ℝ}
    (hu : ∀ n : ℕ, 0 ≤ u n)
    (hsum : Summable (fun k : ℕ ↦ u (k + 1) ^ 2)) :
    Tendsto (fun n : ℕ ↦ u n) atTop (𝓝 0) := by
  have hsq : Tendsto (fun k : ℕ ↦ u (k + 1) ^ 2) atTop (𝓝 0) := hsum.tendsto_atTop_zero
  have hsqrt : Tendsto (fun k : ℕ ↦ Real.sqrt (u (k + 1) ^ 2)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using hsq.sqrt
  have hshift : Tendsto (fun k : ℕ ↦ u (k + 1)) atTop (𝓝 0) := by
    refine hsqrt.congr fun k ↦ Real.sqrt_sq (hu (k + 1))
  exact (tendsto_add_atTop_iff_nat 1).mp hshift

/-- Summability and vanishing displacement under step-size stability:
under `HasRiemannianLipschitzGrad I f L`, `∀ z, fStar ≤ f z`, `0 < η`, `0 < ε`, `0 ≤ μ < 1`,
and `η / ε ≤ 1 / (2 * lyapSmoothConst L μ)`, the RIAG-R iterates satisfy:
1. `Summable (fun k : ℕ ↦ dist (x (k + 1)) (x k) ^ 2)`,
2. `Summable (fun k : ℕ ↦ alpha (k + 1) * ‖grad f (w (k + 1))‖ ^ 2)`,
3. `Tendsto (fun n : ℕ ↦ dist (x n) (x (n - 1))) atTop (𝓝 0)`. -/
theorem riagR_summability
    {f : M → ℝ} {L fStar η μ ε : ℝ}
    {x w : ℕ → M} {d : ∀ n : ℕ, TangentSpace I (x n)}
    {muBar muTilde G alpha : ℕ → ℝ}
    (hL : HasRiemannianLipschitzGrad I f L)
    (hlow : ∀ z : M, fStar ≤ f z)
    (hη : 0 < η) (hε : 0 < ε) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hstab : η / ε ≤ 1 / (2 * lyapSmoothConst L μ))
    (hseq : IsRIAGRSeq I f η μ ε x w d muBar muTilde G alpha) :
    Summable (fun k : ℕ ↦ dist (x (k + 1)) (x k) ^ 2) ∧
    Summable (fun k : ℕ ↦ alpha (k + 1) * ‖mgradient I f (w (k + 1))‖ ^ 2) ∧
    Tendsto (fun n : ℕ ↦ dist (x n) (x (n - 1))) atTop (𝓝 0) := by
  have hηε_pos : 0 < η / ε := div_pos hη hε
  have hL'_pos : 0 < lyapSmoothConst L μ := by
    by_contra hle
    push Not at hle
    have hle0 : 1 / (2 * lyapSmoothConst L μ) ≤ 0 := by
      rcases eq_or_lt_of_le hle with h0 | hlt
      · simp [h0]
      · exact div_nonpos_of_nonneg_of_nonpos zero_le_one (by linarith)
    linarith
  have hL_pos : 0 < L := by
    by_contra hle
    have hL0 : L = 0 := le_antisymm (not_lt.mp hle) hL.nonneg
    have hzero : lyapSmoothConst L μ = 0 := by
      simp [lyapSmoothConst_def, kappaMu_def, betaConst_def, hL0]
    linarith
  let E : ℕ → ℝ := fun n ↦ (f (x n) - fStar) + betaConst L μ * dist (x n) (x (n - 1)) ^ 2
  have hE_nn : ∀ n : ℕ, 0 ≤ E n := fun n ↦
    add_nonneg (sub_nonneg.mpr (hlow (x n)))
      (mul_nonneg (betaConst_nonneg hL.nonneg hμ0 hμ1) (sq_nonneg _))
  have hlyap_step : ∀ n : ℕ, 1 ≤ n →
      (L * μ ^ 2 / 2) * dist (x n) (x (n - 1)) ^ 2 +
        (1 / 2 : ℝ) * (alpha n * ‖mgradient I f (w n)‖ ^ 2) ≤ E n - E (n + 1) := by
    intro n hn
    have hstep := riagR_lyapunov_step_le (fStar := fStar) hL hη hε hμ0 hμ1 hseq hn
    have hα_pos : 0 < alpha n := hseq.alpha_pos hη hε hn
    have hα_le : alpha n ≤ 1 / (2 * lyapSmoothConst L μ) :=
      (hseq.alpha_le hη hε hn).trans hstab
    have hcoef : (1 / 2 : ℝ) ≤ 1 - lyapSmoothConst L μ * alpha n := by
      have hmul : lyapSmoothConst L μ * alpha n ≤ 1 / 2 := by
        calc lyapSmoothConst L μ * alpha n
            ≤ lyapSmoothConst L μ * (1 / (2 * lyapSmoothConst L μ)) :=
              mul_le_mul_of_nonneg_left hα_le hL'_pos.le
          _ = 1 / 2 := by field_simp [hL'_pos.ne']
      linarith
    have hgrad_le :
        (1 / 2 : ℝ) * (alpha n * ‖mgradient I f (w n)‖ ^ 2) ≤
          alpha n * (1 - lyapSmoothConst L μ * alpha n) * ‖mgradient I f (w n)‖ ^ 2 := by
      have h1 : alpha n * (1 / 2) ≤ alpha n * (1 - lyapSmoothConst L μ * alpha n) :=
        mul_le_mul_of_nonneg_left hcoef hα_pos.le
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖mgradient I f (w n)‖)
      linarith
    change _ ≤ ((f (x n) - fStar) + betaConst L μ * dist (x n) (x (n - 1)) ^ 2) -
      ((f (x (n + 1)) - fStar) + betaConst L μ * dist (x (n + 1)) (x n) ^ 2)
    linarith
  have htel_E : ∀ N : ℕ,
      (L * μ ^ 2 / 2) * (∑ n ∈ Finset.Icc 1 N, dist (x n) (x (n - 1)) ^ 2) +
        (1 / 2 : ℝ) * (∑ n ∈ Finset.Icc 1 N, alpha n * ‖mgradient I f (w n)‖ ^ 2) ≤ E 1 := by
    intro N
    have htel : ∑ n ∈ Finset.Icc 1 N, (E n - E (n + 1)) = E 1 - E (N + 1) := by
      induction N with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih]
        ring
    have hsum :
        ∑ n ∈ Finset.Icc 1 N,
          ((L * μ ^ 2 / 2) * dist (x n) (x (n - 1)) ^ 2 +
            (1 / 2 : ℝ) * (alpha n * ‖mgradient I f (w n)‖ ^ 2)) ≤
          ∑ n ∈ Finset.Icc 1 N, (E n - E (n + 1)) :=
      Finset.sum_le_sum fun n hn ↦ hlyap_step n (Finset.mem_Icc.mp hn).1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, htel] at hsum
    linarith [hE_nn (N + 1)]
  have hgrad_summable :
      Summable (fun k : ℕ ↦ alpha (k + 1) * ‖mgradient I f (w (k + 1))‖ ^ 2) := by
    refine summable_shift_of_sum_Icc_le
      (u := fun n ↦ alpha n * ‖mgradient I f (w n)‖ ^ 2) (B := 2 * E 1)
      (fun k ↦ mul_nonneg (hseq.alpha_pos hη hε (Nat.succ_pos k)).le (sq_nonneg _)) fun N ↦ ?_
    have hnn : 0 ≤ (L * μ ^ 2 / 2) * (∑ n ∈ Finset.Icc 1 N, dist (x n) (x (n - 1)) ^ 2) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith [htel_E N]
  have hdist_summable : Summable (fun k : ℕ ↦ dist (x (k + 1)) (x k) ^ 2) := by
    by_cases hμz : μ = 0
    · subst hμz
      have hdom : ∀ k : ℕ, dist (x (k + 1)) (x k) ^ 2 ≤
          if k = 0 then dist (x 1) (x 0) ^ 2
          else (η / ε) * (alpha k * ‖mgradient I f (w k)‖ ^ 2) := by
        intro k
        rcases k with _ | j
        · simp
        · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          have hj1 : 1 ≤ j + 1 := Nat.succ_pos j
          have hmt0 : muTilde (j + 1) = 0 :=
            le_antisymm (hseq.muTilde_le le_rfl hj1) (hseq.muTilde_nonneg le_rfl hj1)
          have hw : w (j + 1) = x (j + 1) := by
            rw [(hseq.2 (j + 1) hj1).2.2.2.1, hmt0, zero_smul, riemannianExp_zero]
          have hα_pos := hseq.alpha_pos hη hε hj1
          have hα_le := hseq.alpha_le hη hε hj1
          have hd : dist (x (j + 2)) (x (j + 1)) ≤ alpha (j + 1) * ‖mgradient I f (w (j + 1))‖ := by
            simpa only [hw] using hseq.dist_succ_w_le hj1 hα_pos.le
          calc dist (x (j + 2)) (x (j + 1)) ^ 2
              ≤ (alpha (j + 1) * ‖mgradient I f (w (j + 1))‖) ^ 2 :=
                pow_le_pow_left₀ dist_nonneg hd 2
            _ = alpha (j + 1) * (alpha (j + 1) * ‖mgradient I f (w (j + 1))‖ ^ 2) := by ring
            _ ≤ (η / ε) * (alpha (j + 1) * ‖mgradient I f (w (j + 1))‖ ^ 2) :=
                mul_le_mul_of_nonneg_right hα_le
                  (mul_nonneg hα_pos.le (sq_nonneg _))
      have hshift_sum : Summable (fun k : ℕ ↦
          if k = 0 then dist (x 1) (x 0) ^ 2
          else (η / ε) * (alpha k * ‖mgradient I f (w k)‖ ^ 2)) := by
        rw [← summable_nat_add_iff 1]
        simpa using hgrad_summable.mul_left (η / ε)
      exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hdom hshift_sum
    · have hμ_pos : 0 < μ := lt_of_le_of_ne hμ0 (Ne.symm hμz)
      have hc_pos : 0 < L * μ ^ 2 / 2 := by positivity
      refine summable_shift_of_sum_Icc_le (u := fun n ↦ dist (x n) (x (n - 1)) ^ 2)
        (B := E 1 / (L * μ ^ 2 / 2)) (fun _ ↦ sq_nonneg _) fun N ↦ ?_
      have hnn : 0 ≤ (1 / 2 : ℝ) * (∑ n ∈ Finset.Icc 1 N, alpha n * ‖mgradient I f (w n)‖ ^ 2) :=
        mul_nonneg (by positivity)
          (Finset.sum_nonneg fun n hn ↦
            mul_nonneg (hseq.alpha_pos hη hε (Finset.mem_Icc.mp hn).1).le (sq_nonneg _))
      have hbound : (L * μ ^ 2 / 2) * (∑ n ∈ Finset.Icc 1 N, dist (x n) (x (n - 1)) ^ 2) ≤ E 1 := by
        linarith [htel_E N]
      exact (le_div_iff₀' hc_pos).mpr hbound
  have hdist_zero : Tendsto (fun n : ℕ ↦ dist (x n) (x (n - 1))) atTop (𝓝 0) :=
    tendsto_zero_of_summable_sq (fun _ ↦ dist_nonneg) (by simpa using hdist_summable)
  exact ⟨hdist_summable, hgrad_summable, hdist_zero⟩

omit [I.Boundaryless] [IsRiemannianManifold I M] [CompleteSpace M] in
/-- Subsequential stationarity: if `∑_n α_n ‖grad f (w_n)‖² < ∞` and
`¬ Summable (fun k ↦ alpha (k + 1))`, then `liminf_{n → ∞} ‖grad f (w_n)‖ = 0`. -/
theorem riagR_liminf_grad_eq_zero
    {f : M → ℝ} {η μ ε : ℝ}
    {x w : ℕ → M} {d : ∀ n : ℕ, TangentSpace I (x n)}
    {muBar muTilde G alpha : ℕ → ℝ}
    (hη : 0 < η) (hε : 0 < ε)
    (hseq : IsRIAGRSeq I f η μ ε x w d muBar muTilde G alpha)
    (hgrad_sum : Summable (fun k : ℕ ↦ alpha (k + 1) * ‖mgradient I f (w (k + 1))‖ ^ 2))
    (halpha_div : ¬ Summable (fun k : ℕ ↦ alpha (k + 1))) :
    liminf (fun n : ℕ ↦ ‖mgradient I f (w n)‖) atTop = 0 := by
  have hfreq : ∀ δ : ℝ, 0 < δ → ∃ᶠ n : ℕ in atTop, ‖mgradient I f (w n)‖ < δ := by
    intro δ hδ
    by_contra hnot
    rw [Filter.not_frequently] at hnot
    have hev : ∀ᶠ n : ℕ in atTop, δ ≤ ‖mgradient I f (w n)‖ :=
      hnot.mono fun _ h ↦ le_of_not_gt h
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N₀, hN₀⟩ := hev
    have hdom : ∀ k : ℕ, alpha (k + N₀ + 1) ≤
        (1 / δ ^ 2) * (alpha (k + N₀ + 1) * ‖mgradient I f (w (k + N₀ + 1))‖ ^ 2) := by
      intro k
      have hnorm : δ ≤ ‖mgradient I f (w (k + N₀ + 1))‖ := hN₀ (k + N₀ + 1) (by omega)
      have hsq : δ ^ 2 ≤ ‖mgradient I f (w (k + N₀ + 1))‖ ^ 2 :=
        pow_le_pow_left₀ hδ.le hnorm 2
      have hα : 0 ≤ alpha (k + N₀ + 1) := (hseq.alpha_pos hη hε (by omega)).le
      have hmul : δ ^ 2 * alpha (k + N₀ + 1) ≤
          alpha (k + N₀ + 1) * ‖mgradient I f (w (k + N₀ + 1))‖ ^ 2 := by
        calc δ ^ 2 * alpha (k + N₀ + 1)
            = alpha (k + N₀ + 1) * δ ^ 2 := mul_comm _ _
          _ ≤ alpha (k + N₀ + 1) * ‖mgradient I f (w (k + N₀ + 1))‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hsq hα
      calc alpha (k + N₀ + 1)
          = (1 / δ ^ 2) * (δ ^ 2 * alpha (k + N₀ + 1)) := by field_simp [hδ.ne']
        _ ≤ (1 / δ ^ 2) * (alpha (k + N₀ + 1) * ‖mgradient I f (w (k + N₀ + 1))‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
    have hsum_tail : Summable (fun k : ℕ ↦
        (1 / δ ^ 2) * (alpha (k + N₀ + 1) * ‖mgradient I f (w (k + N₀ + 1))‖ ^ 2)) := by
      have h1 := (summable_nat_add_iff N₀).mpr (hgrad_sum.mul_left (1 / δ ^ 2))
      simpa only [Nat.add_right_comm] using h1
    have halpha_tail : Summable (fun k : ℕ ↦ alpha (k + N₀ + 1)) :=
      Summable.of_nonneg_of_le (fun k ↦ (hseq.alpha_pos hη hε (by omega)).le) hdom hsum_tail
    have halpha_sum : Summable (fun k : ℕ ↦ alpha (k + 1)) := by
      rw [← summable_nat_add_iff N₀]
      simpa only [Nat.add_right_comm] using halpha_tail
    exact halpha_div halpha_sum
  let S : Set ℝ := { a : ℝ | ∀ᶠ n : ℕ in atTop, a ≤ ‖mgradient I f (w n)‖ }
  have hmem0 : (0 : ℝ) ∈ S := Eventually.of_forall fun _ ↦ norm_nonneg _
  have hle_zero : ∀ a ∈ S, a ≤ 0 := by
    intro a ha
    by_contra hpos
    have ha_pos : 0 < a := lt_of_not_ge hpos
    obtain ⟨n, h1, h2⟩ := (ha.and_frequently (hfreq a ha_pos)).exists
    linarith
  have hbdd : BddAbove S := ⟨0, hle_zero⟩
  rw [liminf_eq]
  exact le_antisymm (csSup_le ⟨0, hmem0⟩ hle_zero) (le_csSup hbdd hmem0)

omit [CompleteSpace M] in
/-- **AdaGrad bounded-stepsize bridge**:
whenever `0 < η`, `0 < ε`, `0 ≤ μ < 1`, and the AdaGrad step sizes `alpha n = η / (√(G n) + ε)`
have a positive infimum `0 < sInf (Set.range fun k ↦ alpha (k + 1))`, the partial sums `G n` are
uniformly bounded by `(η / α_min)²`. Hence:
1. `Summable (fun k : ℕ ↦ ‖grad f (w (k + 1))‖ ^ 2)`,
2. `Tendsto (fun n : ℕ ↦ ‖grad f (w n)‖) atTop (𝓝 0)`,
3. `Summable (fun k : ℕ ↦ dist (x (k + 1)) (x k) ^ 2)`,
4. `Tendsto (fun n : ℕ ↦ dist (x n) (x (n - 1))) atTop (𝓝 0)`.

This bridge requires no extra step-size stability condition `η / ε ≤ 1 / (2 L')`. -/
theorem riagR_summable_of_alpha_pos_inf
    {f : M → ℝ} {η μ ε : ℝ}
    {x w : ℕ → M} {d : ∀ n : ℕ, TangentSpace I (x n)}
    {muBar muTilde G alpha : ℕ → ℝ}
    (hη : 0 < η) (hε : 0 < ε) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hseq : IsRIAGRSeq I f η μ ε x w d muBar muTilde G alpha)
    (hAlphaInf : 0 < sInf (Set.range fun k : ℕ ↦ alpha (k + 1))) :
    Summable (fun k : ℕ ↦ ‖mgradient I f (w (k + 1))‖ ^ 2) ∧
    Tendsto (fun n : ℕ ↦ ‖mgradient I f (w n)‖) atTop (𝓝 0) ∧
    Summable (fun k : ℕ ↦ dist (x (k + 1)) (x k) ^ 2) ∧
    Tendsto (fun n : ℕ ↦ dist (x n) (x (n - 1))) atTop (𝓝 0) := by
  set αMin : ℝ := sInf (Set.range fun k : ℕ ↦ alpha (k + 1))
  have hbdd : BddBelow (Set.range fun k : ℕ ↦ alpha (k + 1)) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact (hseq.alpha_pos hη hε (by omega)).le⟩
  have hα_ge : ∀ n : ℕ, 1 ≤ n → αMin ≤ alpha n := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact csInf_le hbdd ⟨k, rfl⟩
  have hG_le : ∀ N : ℕ, G N ≤ (η / αMin) ^ 2 := by
    intro N
    rcases N with _ | k
    · rw [hseq.G_zero]
      positivity
    · have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
      have hα_eq : alpha (k + 1) = η / (Real.sqrt (G (k + 1)) + ε) :=
        (hseq.2 (k + 1) hk1).2.2.2.2.2.1
      have hden_pos : 0 < Real.sqrt (G (k + 1)) + ε :=
        add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hε
      have hle : αMin ≤ η / (Real.sqrt (G (k + 1)) + ε) := hα_eq ▸ hα_ge (k + 1) hk1
      have h1 : Real.sqrt (G (k + 1)) + ε ≤ η / αMin := by
        rw [le_div_iff₀ hAlphaInf]
        rw [le_div_iff₀ hden_pos] at hle
        linarith
      have h2 : Real.sqrt (G (k + 1)) ≤ η / αMin := by linarith
      have h3 : Real.sqrt (G (k + 1)) ^ 2 ≤ (η / αMin) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
      rwa [Real.sq_sqrt (hseq.G_nonneg (k + 1))] at h3
  have hgrad_sum : Summable (fun k : ℕ ↦ ‖mgradient I f (w (k + 1))‖ ^ 2) :=
    summable_shift_of_sum_Icc_le (u := fun n ↦ ‖mgradient I f (w n)‖ ^ 2) (B := (η / αMin) ^ 2)
      (fun _ ↦ sq_nonneg _) (fun N ↦ by rw [← hseq.G_eq_sum]; exact hG_le N)
  have hgrad_zero : Tendsto (fun n : ℕ ↦ ‖mgradient I f (w n)‖) atTop (𝓝 0) :=
    tendsto_zero_of_summable_sq (fun _ ↦ norm_nonneg _) hgrad_sum
  have hdist_sum : Summable (fun k : ℕ ↦ dist (x (k + 1)) (x k) ^ 2) := by
    set q : ℝ := (1 + μ ^ 2) / 2
    set c : ℝ := ((1 + μ ^ 2) / (1 - μ ^ 2)) * (η / ε) ^ 2
    have h1mq : 0 < 1 - q := by
      dsimp only [q]
      nlinarith
    have hc_nn : 0 ≤ c := by
      have hden : 0 < 1 - μ ^ 2 := by nlinarith
      dsimp only [c]
      positivity
    have hrec : ∀ n : ℕ, 1 ≤ n →
        dist (x (n + 1)) (x n) ^ 2 ≤
          c * ‖mgradient I f (w n)‖ ^ 2 + q * dist (x n) (x (n - 1)) ^ 2 := by
      intro n hn
      have hdisp := riagR_dist_succ_sq_le hη hε hμ0 hμ1 hseq hn
      have hα_sq : alpha n ^ 2 ≤ (η / ε) ^ 2 :=
        pow_le_pow_left₀ (hseq.alpha_pos hη hε hn).le (hseq.alpha_le hη hε hn) 2
      have hden : 0 < 1 - μ ^ 2 := by nlinarith
      have hfrac_nn : 0 ≤ (1 + μ ^ 2) / (1 - μ ^ 2) := by positivity
      have h1 : ((1 + μ ^ 2) / (1 - μ ^ 2)) * alpha n ^ 2 * ‖mgradient I f (w n)‖ ^ 2 ≤
          c * ‖mgradient I f (w n)‖ ^ 2 := by
        dsimp only [c]
        gcongr
      dsimp only [q]
      linarith
    refine summable_shift_of_sum_Icc_le (u := fun n ↦ dist (x n) (x (n - 1)) ^ 2)
      (B := (dist (x 1) (x 0) ^ 2 + c * (η / αMin) ^ 2) / (1 - q))
      (fun _ ↦ sq_nonneg _) fun N ↦ ?_
    set Sdist : ℝ := ∑ n ∈ Finset.Icc 1 N, dist (x n) (x (n - 1)) ^ 2
    set Sgrad : ℝ := ∑ n ∈ Finset.Icc 1 N, ‖mgradient I f (w n)‖ ^ 2
    set Snext : ℝ := ∑ n ∈ Finset.Icc 1 N, dist (x (n + 1)) (x n) ^ 2
    have hsum_rec : Snext ≤ c * Sgrad + q * Sdist := by
      have h := Finset.sum_le_sum fun n (hn : n ∈ Finset.Icc 1 N) ↦
        hrec n (Finset.mem_Icc.mp hn).1
      simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using h
    have hshift : Sdist ≤ dist (x 1) (x 0) ^ 2 + Snext := by
      have hcongr : Sdist = ∑ n ∈ Finset.Icc 1 N, dist (x (n - 1 + 1)) (x (n - 1)) ^ 2 :=
        Finset.sum_congr rfl fun n hn ↦ by rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hn).1]
      rw [hcongr]
      simpa only [Snext, zero_add] using
        sum_Icc_pred_le (fun n ↦ dist (x (n + 1)) (x n) ^ 2) (fun _ ↦ sq_nonneg _) N
    have hGN : Sgrad ≤ (η / αMin) ^ 2 := by
      dsimp only [Sgrad]
      rw [← hseq.G_eq_sum]
      exact hG_le N
    have hcS : c * Sgrad ≤ c * (η / αMin) ^ 2 := mul_le_mul_of_nonneg_left hGN hc_nn
    have hbound : (1 - q) * Sdist ≤ dist (x 1) (x 0) ^ 2 + c * (η / αMin) ^ 2 := by
      have h1 : (1 - q) * Sdist = Sdist - q * Sdist := by ring
      linarith
    exact (le_div_iff₀' h1mq).mpr hbound
  have hdist_zero : Tendsto (fun n : ℕ ↦ dist (x n) (x (n - 1))) atTop (𝓝 0) :=
    tendsto_zero_of_summable_sq (fun _ ↦ dist_nonneg) (by simpa using hdist_sum)
  exact ⟨hgrad_sum, hgrad_zero, hdist_sum, hdist_zero⟩

omit [CompleteSpace M] in
/-- Full gradient convergence to zero when `0 < sInf (Set.range fun k ↦ alpha (k + 1))`. -/
theorem riagR_tendsto_grad_zero_of_pos_inf
    {f : M → ℝ} {η μ ε : ℝ}
    {x w : ℕ → M} {d : ∀ n : ℕ, TangentSpace I (x n)}
    {muBar muTilde G alpha : ℕ → ℝ}
    (hη : 0 < η) (hε : 0 < ε) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hseq : IsRIAGRSeq I f η μ ε x w d muBar muTilde G alpha)
    (hAlphaInf : 0 < sInf (Set.range fun k : ℕ ↦ alpha (k + 1))) :
    Tendsto (fun n : ℕ ↦ ‖mgradient I f (w n)‖) atTop (𝓝 0) :=
  (riagR_summable_of_alpha_pos_inf hη hε hμ0 hμ1 hseq hAlphaInf).2.1

/-- Step-size stability implies a strictly positive step-size infimum `0 < inf_n α_n`:
under `η / ε ≤ 1 / (2 L')`, `∑_n α_n ‖grad f (w_n)‖² < ∞` forces `G_n` to stay uniformly
bounded (otherwise `α_n ‖grad f (w_n)‖²` dominates `η (√(G_n + ε²) - √(G_{n-1} + ε²))`, which
diverges as `G_n → ∞`), so `0 < sInf (Set.range fun k ↦ alpha (k + 1))`. -/
theorem riagR_pos_inf_alpha_of_stability
    {f : M → ℝ} {L fStar η μ ε : ℝ}
    {x w : ℕ → M} {d : ∀ n : ℕ, TangentSpace I (x n)}
    {muBar muTilde G alpha : ℕ → ℝ}
    (hL : HasRiemannianLipschitzGrad I f L)
    (hlow : ∀ z : M, fStar ≤ f z)
    (hη : 0 < η) (hε : 0 < ε) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hstab : η / ε ≤ 1 / (2 * lyapSmoothConst L μ))
    (hseq : IsRIAGRSeq I f η μ ε x w d muBar muTilde G alpha) :
    0 < sInf (Set.range fun k : ℕ ↦ alpha (k + 1)) := by
  have hsum := (riagR_summability hL hlow hη hε hμ0 hμ1 hstab hseq).2.1
  set S : ℝ := ∑' k : ℕ, alpha (k + 1) * ‖mgradient I f (w (k + 1))‖ ^ 2
  have hstep : ∀ n : ℕ, 1 ≤ n →
      η * (Real.sqrt (G n + ε ^ 2) - Real.sqrt (G (n - 1) + ε ^ 2)) ≤
        alpha n * ‖mgradient I f (w n)‖ ^ 2 := by
    intro n hn
    have hrec : G n = G (n - 1) + ‖mgradient I f (w n)‖ ^ 2 := (hseq.2 n hn).2.2.2.2.1
    have hα_eq : alpha n = η / (Real.sqrt (G n) + ε) := (hseq.2 n hn).2.2.2.2.2.1
    have hG_nn : 0 ≤ G n := hseq.G_nonneg n
    have hGp_nn : 0 ≤ G (n - 1) := hseq.G_nonneg (n - 1)
    have hGe_nn : 0 ≤ G n + ε ^ 2 := by positivity
    have hGpe_nn : 0 ≤ G (n - 1) + ε ^ 2 := by positivity
    have hdiff_sq :
        (Real.sqrt (G n + ε ^ 2) - Real.sqrt (G (n - 1) + ε ^ 2)) *
          (Real.sqrt (G n + ε ^ 2) + Real.sqrt (G (n - 1) + ε ^ 2)) =
          ‖mgradient I f (w n)‖ ^ 2 := by
      calc (Real.sqrt (G n + ε ^ 2) - Real.sqrt (G (n - 1) + ε ^ 2)) *
            (Real.sqrt (G n + ε ^ 2) + Real.sqrt (G (n - 1) + ε ^ 2))
          = Real.sqrt (G n + ε ^ 2) ^ 2 - Real.sqrt (G (n - 1) + ε ^ 2) ^ 2 := by ring
        _ = (G n + ε ^ 2) - (G (n - 1) + ε ^ 2) := by
            rw [Real.sq_sqrt hGe_nn, Real.sq_sqrt hGpe_nn]
        _ = ‖mgradient I f (w n)‖ ^ 2 := by linarith
    have hdiff_nn : 0 ≤ Real.sqrt (G n + ε ^ 2) - Real.sqrt (G (n - 1) + ε ^ 2) :=
      sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖mgradient I f (w n)‖]))
    have hsqrt_le : Real.sqrt (G n + ε ^ 2) ≤ Real.sqrt (G n) + ε := by
      have hsq : G n + ε ^ 2 ≤ (Real.sqrt (G n) + ε) ^ 2 := by
        have h1 : (Real.sqrt (G n) + ε) ^ 2 = G n + 2 * Real.sqrt (G n) * ε + ε ^ 2 := by
          nlinarith [Real.sq_sqrt hG_nn]
        nlinarith [Real.sqrt_nonneg (G n)]
      have hden_nn : 0 ≤ Real.sqrt (G n) + ε := by positivity
      calc Real.sqrt (G n + ε ^ 2)
          ≤ Real.sqrt ((Real.sqrt (G n) + ε) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt (G n) + ε := Real.sqrt_sq hden_nn
    have hsqrt_gp_ge : ε ≤ Real.sqrt (G (n - 1) + ε ^ 2) := by
      calc ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε.le).symm
        _ ≤ Real.sqrt (G (n - 1) + ε ^ 2) := Real.sqrt_le_sqrt (by linarith)
    have hsqrt_gn_ge : Real.sqrt (G n) ≤ Real.sqrt (G n + ε ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith)
    have hden_pos : 0 < Real.sqrt (G n) + ε :=
      add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hε
    have hsum_ge : Real.sqrt (G n) + ε ≤
        Real.sqrt (G n + ε ^ 2) + Real.sqrt (G (n - 1) + ε ^ 2) := by
      linarith
    rw [hα_eq, div_mul_eq_mul_div, le_div_iff₀ hden_pos]
    calc η * (Real.sqrt (G n + ε ^ 2) - Real.sqrt (G (n - 1) + ε ^ 2)) * (Real.sqrt (G n) + ε)
        ≤ η * (Real.sqrt (G n + ε ^ 2) - Real.sqrt (G (n - 1) + ε ^ 2)) *
            (Real.sqrt (G n + ε ^ 2) + Real.sqrt (G (n - 1) + ε ^ 2)) := by
          have hnn : 0 ≤ η * (Real.sqrt (G n + ε ^ 2) - Real.sqrt (G (n - 1) + ε ^ 2)) :=
            mul_nonneg hη.le hdiff_nn
          exact mul_le_mul_of_nonneg_left hsum_ge hnn
      _ = η * ‖mgradient I f (w n)‖ ^ 2 := by
          rw [mul_assoc, hdiff_sq]
  have hsqrt_bound : ∀ N : ℕ, Real.sqrt (G N) ≤ ε + S / η := by
    intro N
    have htel :
        ∑ n ∈ Finset.Icc 1 N, (Real.sqrt (G n + ε ^ 2) - Real.sqrt (G (n - 1) + ε ^ 2)) =
          Real.sqrt (G N + ε ^ 2) - ε := by
      rw [sum_Icc_succ_sub (fun n ↦ Real.sqrt (G n + ε ^ 2)) N]
      simp [hseq.G_zero, Real.sqrt_sq hε.le]
    have hsum_le :
        η * (Real.sqrt (G N + ε ^ 2) - ε) ≤
          ∑ n ∈ Finset.Icc 1 N, alpha n * ‖mgradient I f (w n)‖ ^ 2 := by
      rw [← htel, Finset.mul_sum]
      exact Finset.sum_le_sum fun n hn ↦ hstep n (Finset.mem_Icc.mp hn).1
    have hpartial_le :
        ∑ n ∈ Finset.Icc 1 N, alpha n * ‖mgradient I f (w n)‖ ^ 2 ≤ S := by
      rw [sum_Icc_eq_sum_range (fun n ↦ alpha n * ‖mgradient I f (w n)‖ ^ 2) N]
      exact hsum.sum_le_tsum (Finset.range N)
        (fun k _ ↦ mul_nonneg (hseq.alpha_pos hη hε (by omega)).le (sq_nonneg _))
    have h1 : Real.sqrt (G N + ε ^ 2) - ε ≤ S / η := by
      rw [le_div_iff₀' hη]
      exact hsum_le.trans hpartial_le
    have h2 : Real.sqrt (G N) ≤ Real.sqrt (G N + ε ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith)
    linarith
  have hS_nn : 0 ≤ S := tsum_nonneg fun k ↦
    mul_nonneg (hseq.alpha_pos hη hε (by omega)).le (sq_nonneg _)
  have hden_pos : 0 < 2 * ε + S / η := by positivity
  refine lt_of_lt_of_le (div_pos hη hden_pos) (le_csInf (Set.range_nonempty _) ?_)
  rintro _ ⟨k, rfl⟩
  dsimp only
  rw [(hseq.2 (k + 1) (Nat.succ_pos k)).2.2.2.2.2.1]
  refine div_le_div_of_nonneg_left hη.le
    (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hε) ?_
  linarith [hsqrt_bound (k + 1)]

/-! ### 3. Iteration Complexity (Theorem 3.5) -/

/-- `O(ε⁻²)` iteration complexity of RIAG-R.
Under `HasRiemannianLipschitzGrad I f L`, `∀ z, fStar ≤ f z`, `0 < η`, `0 < ε`, `0 ≤ μ < 1`,
`0 < α_inf := sInf (Set.range fun k ↦ alpha (k + 1))`, and `∀ n ≥ 1, alpha n ≤ α_bar` with
`α_bar < 1 / L`, let
`C := f (x 1) - fStar + (L / 2) * ∑' k, muTilde (k + 1) ^ 2 * dist (x (k + 1)) (x k) ^ 2`
and `Kα := C / (α_inf * (1 - L * α_bar / 2))`.
Then for every `N ≥ 1`:
1. The average and minimum squared gradient norms satisfy
   `(1 / N) * ∑ k ∈ Icc 1 N, ‖grad f (w k)‖ ^ 2 ≤ C / (α_inf * (1 - L * α_bar / 2) * N)` and
   `Finset.inf' (Icc 1 N) _ (fun k ↦ ‖grad f (w k)‖ ^ 2) ≤ C / (α_inf * (1 - L * α_bar / 2) * N)`.
2. For any target tolerance `tol > 0`, whenever `Kα / tol ^ 2 ≤ N`, there exists `k ∈ Icc 1 N`
   with `‖grad f (w k)‖ ≤ tol`. -/
theorem riagR_iteration_complexity
    {f : M → ℝ} {L fStar η μ ε alphaBar : ℝ}
    {x w : ℕ → M} {d : ∀ n : ℕ, TangentSpace I (x n)}
    {muBar muTilde G alpha : ℕ → ℝ}
    (hL : HasRiemannianLipschitzGrad I f L)
    (hlow : ∀ z : M, fStar ≤ f z)
    (hη : 0 < η) (hε : 0 < ε) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hseq : IsRIAGRSeq I f η μ ε x w d muBar muTilde G alpha)
    (hAlphaInf : 0 < sInf (Set.range fun k : ℕ ↦ alpha (k + 1)))
    (hAlphaBar : ∀ n : ℕ, 1 ≤ n → alpha n ≤ alphaBar)
    (hAlphaBarLt : L * alphaBar < 1) :
    let alphaInf : ℝ := sInf (Set.range fun k : ℕ ↦ alpha (k + 1))
    let cMu : ℝ := (L / 2) * ∑' k : ℕ, muTilde (k + 1) ^ 2 * dist (x (k + 1)) (x k) ^ 2
    let C : ℝ := f (x 1) - fStar + cMu
    let Kα : ℝ := C / (alphaInf * (1 - L * alphaBar / 2))
    (∀ N : ℕ, 1 ≤ N →
      (1 / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 N, ‖mgradient I f (w k)‖ ^ 2 ≤
        C / (alphaInf * (1 - L * alphaBar / 2) * N)) ∧
    (∀ (N : ℕ) (hN : 1 ≤ N),
      (Finset.Icc 1 N).inf' (Finset.nonempty_Icc.mpr hN) (fun k ↦ ‖mgradient I f (w k)‖ ^ 2) ≤
        C / (alphaInf * (1 - L * alphaBar / 2) * N)) ∧
    (∀ (tol : ℝ), 0 < tol → ∀ (N : ℕ), 1 ≤ N → Kα / tol ^ 2 ≤ N →
      ∃ k ∈ Finset.Icc 1 N, ‖mgradient I f (w k)‖ ≤ tol) := by
  intro alphaInf cMu C Kα
  have hbridge := riagR_summable_of_alpha_pos_inf hη hε hμ0 hμ1 hseq hAlphaInf
  have hdist_sum : Summable (fun k : ℕ ↦ dist (x (k + 1)) (x k) ^ 2) := hbridge.2.2.1
  have hmt_dist_sum : Summable (fun k : ℕ ↦ muTilde (k + 1) ^ 2 * dist (x (k + 1)) (x k) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun k ↦ mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hseq.muTilde_nonneg hμ0 (by omega))
          (hseq.muTilde_le hμ0 (by omega)) 2) (sq_nonneg _))
      (hdist_sum.mul_left (μ ^ 2))
  have hbdd : BddBelow (Set.range fun k : ℕ ↦ alpha (k + 1)) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact (hseq.alpha_pos hη hε (by omega)).le⟩
  have hα_ge : ∀ n : ℕ, 1 ≤ n → alphaInf ≤ alpha n := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact csInf_le hbdd ⟨k, rfl⟩
  have h1m_pos : 0 < 1 - L * alphaBar / 2 := by linarith
  have hdenom_pos : 0 < alphaInf * (1 - L * alphaBar / 2) := mul_pos hAlphaInf h1m_pos
  have havg : ∀ N : ℕ, 1 ≤ N →
      (1 / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 N, ‖mgradient I f (w k)‖ ^ 2 ≤
        C / (alphaInf * (1 - L * alphaBar / 2) * N) := by
    intro N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have htel := riagR_telescoping_sum_le hL hlow hμ0 hseq N
    have hpartial_le :
        ∑ k ∈ Finset.Icc 1 N, muTilde k ^ 2 * dist (x k) (x (k - 1)) ^ 2 ≤
          ∑' k : ℕ, muTilde (k + 1) ^ 2 * dist (x (k + 1)) (x k) ^ 2 := by
      rw [sum_Icc_eq_sum_range (fun k ↦ muTilde k ^ 2 * dist (x k) (x (k - 1)) ^ 2) N]
      simpa only [Nat.add_sub_cancel] using
        hmt_dist_sum.sum_le_tsum (Finset.range N) (fun _ _ ↦ by positivity)
    have hC_le :
        ∑ k ∈ Finset.Icc 1 N, alpha k * (1 - L * alpha k / 2) * ‖mgradient I f (w k)‖ ^ 2 ≤ C := by
      dsimp only [C, cMu]
      have hLnn : 0 ≤ L / 2 := by linarith [hL.nonneg]
      linarith [mul_le_mul_of_nonneg_left hpartial_le hLnn]
    have hlow_sum :
        alphaInf * (1 - L * alphaBar / 2) * ∑ k ∈ Finset.Icc 1 N, ‖mgradient I f (w k)‖ ^ 2 ≤
          ∑ k ∈ Finset.Icc 1 N, alpha k * (1 - L * alpha k / 2) * ‖mgradient I f (w k)‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have h1 : alphaInf ≤ alpha k := hα_ge k hk1
      have h2 : 1 - L * alphaBar / 2 ≤ 1 - L * alpha k / 2 := by
        have hLα : L * alpha k ≤ L * alphaBar :=
          mul_le_mul_of_nonneg_left (hAlphaBar k hk1) hL.nonneg
        linarith
      have h3 : alphaInf * (1 - L * alphaBar / 2) ≤ alpha k * (1 - L * alpha k / 2) :=
        mul_le_mul h1 h2 h1m_pos.le (hseq.alpha_pos hη hε hk1).le
      exact mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
    have hchain :
        alphaInf * (1 - L * alphaBar / 2) * ∑ k ∈ Finset.Icc 1 N, ‖mgradient I f (w k)‖ ^ 2 ≤ C :=
      hlow_sum.trans hC_le
    rw [one_div, inv_mul_eq_div, div_le_div_iff₀ hN_pos (mul_pos hdenom_pos hN_pos)]
    nlinarith
  have hmin : ∀ (N : ℕ) (hN : 1 ≤ N),
      (Finset.Icc 1 N).inf' (Finset.nonempty_Icc.mpr hN) (fun k ↦ ‖mgradient I f (w k)‖ ^ 2) ≤
        C / (alphaInf * (1 - L * alphaBar / 2) * N) := by
    intro N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    set mVal := (Finset.Icc 1 N).inf' (Finset.nonempty_Icc.mpr hN)
      (fun k ↦ ‖mgradient I f (w k)‖ ^ 2)
    have hle_sum : (N : ℝ) * mVal ≤ ∑ k ∈ Finset.Icc 1 N, ‖mgradient I f (w k)‖ ^ 2 := by
      have hcard : ((Finset.Icc 1 N).card : ℝ) = N := by
        simp
      calc (N : ℝ) * mVal
          = ∑ _k ∈ Finset.Icc 1 N, mVal := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]
        _ ≤ ∑ k ∈ Finset.Icc 1 N, ‖mgradient I f (w k)‖ ^ 2 :=
            Finset.sum_le_sum fun k hk ↦ Finset.inf'_le _ hk
    have hle_avg : mVal ≤ (1 / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 N, ‖mgradient I f (w k)‖ ^ 2 := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀' hN_pos]
      exact hle_sum
    exact hle_avg.trans (havg N hN)
  refine ⟨havg, hmin, ?_⟩
  intro tol htol N hN hK
  have hne : (Finset.Icc 1 N).Nonempty := Finset.nonempty_Icc.mpr hN
  obtain ⟨k, hk_mem, hk_eq⟩ := Finset.exists_mem_eq_inf' hne (fun k ↦ ‖mgradient I f (w k)‖ ^ 2)
  refine ⟨k, hk_mem, ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hbound : ‖mgradient I f (w k)‖ ^ 2 ≤ C / (alphaInf * (1 - L * alphaBar / 2) * N) := by
    rw [← hk_eq]
    exact hmin N hN
  have htol_sq : C / (alphaInf * (1 - L * alphaBar / 2) * N) ≤ tol ^ 2 := by
    have hK' : C / (alphaInf * (1 - L * alphaBar / 2)) ≤ tol ^ 2 * N := by
      have := (div_le_iff₀ (sq_pos_of_pos htol)).mp hK
      linarith
    rw [div_le_iff₀ (mul_pos hdenom_pos hN_pos)]
    have hC_le : C ≤ (tol ^ 2 * N) * (alphaInf * (1 - L * alphaBar / 2)) :=
      (div_le_iff₀ hdenom_pos).mp hK'
    linarith
  have hsq : ‖mgradient I f (w k)‖ ^ 2 ≤ tol ^ 2 := hbound.trans htol_sq
  nlinarith [norm_nonneg (mgradient I f (w k))]

/-! ### 4. Cluster Points Are Critical (Theorem 3.6) -/

/-- Cluster points of bounded RIAG-R trajectories are critical points.
Under `HasRiemannianLipschitzGrad I f L`, `0 < η`, `0 < ε`, `0 ≤ μ < 1`,
`0 < sInf (Set.range fun k ↦ alpha (k + 1))`, and boundedness of `Set.range x`,
1. the sequence `x` admits at least one cluster point `xStar` (by completeness/Hopf–Rinow
   properness of `M`), and
2. every cluster point `xStar` of `x` is a critical point (`mgradient I f xStar = 0`). -/
theorem riagR_cluster_points_critical
    {f : M → ℝ} {L η μ ε : ℝ}
    {x w : ℕ → M} {d : ∀ n : ℕ, TangentSpace I (x n)}
    {muBar muTilde G alpha : ℕ → ℝ}
    (hL : HasRiemannianLipschitzGrad I f L)
    (hη : 0 < η) (hε : 0 < ε) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hseq : IsRIAGRSeq I f η μ ε x w d muBar muTilde G alpha)
    (hAlphaInf : 0 < sInf (Set.range fun k : ℕ ↦ alpha (k + 1)))
    (hbdd : Bornology.IsBounded (Set.range x)) :
    (∃ xStar : M, MapClusterPt xStar atTop x) ∧
    ∀ xStar : M, MapClusterPt xStar atTop x → mgradient I f xStar = 0 := by
  have hbridge := riagR_summable_of_alpha_pos_inf hη hε hμ0 hμ1 hseq hAlphaInf
  have hgrad_zero : Tendsto (fun n : ℕ ↦ ‖mgradient I f (w n)‖) atTop (𝓝 0) := hbridge.2.1
  have hdist_zero : Tendsto (fun n : ℕ ↦ dist (x n) (x (n - 1))) atTop (𝓝 0) := hbridge.2.2.2
  have hex : ∃ xStar : M, MapClusterPt xStar atTop x := by
    let _ : ProperSpace M := properSpace_of_completeSpace I
    have hcomp : IsCompact (closure (Set.range x)) :=
      isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
    obtain ⟨xStar, _, φ, hφ_mono, hφ_tend⟩ :=
      hcomp.tendsto_subseq (fun n ↦ subset_closure (Set.mem_range_self n))
    exact ⟨xStar, hφ_tend.mapClusterPt.of_comp hφ_mono.tendsto_atTop⟩
  refine ⟨hex, fun xStar hcl ↦ ?_⟩
  obtain ⟨φ, hφ_mono, hφ_tend⟩ := hcl.tendsto_subseq
  have hdw_zero : Tendsto (fun n : ℕ ↦ dist (w n) (x n)) atTop (𝓝 0) := by
    have hupper : Tendsto (fun n : ℕ ↦ μ * dist (x n) (x (n - 1)) ^ 2) atTop (𝓝 0) := by
      have hsq : Tendsto (fun n : ℕ ↦ dist (x n) (x (n - 1)) ^ 2) atTop (𝓝 (0 ^ 2)) :=
        hdist_zero.pow 2
      simpa using hsq.const_mul μ
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hupper
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact hseq.dist_w_self_le hμ0 hn
  have hw_tend : Tendsto (w ∘ φ) atTop (𝓝 xStar) := by
    rw [Metric.tendsto_nhds] at hφ_tend ⊢
    intro δ hδ
    have h1 := (Metric.tendsto_nhds.mp (hdw_zero.comp hφ_mono.tendsto_atTop)) (δ / 2) (half_pos hδ)
    have h2 := hφ_tend (δ / 2) (half_pos hδ)
    filter_upwards [h1, h2] with j hj1 hj2
    have hj1' : dist (w (φ j)) (x (φ j)) < δ / 2 := by
      simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hj1
    calc dist (w (φ j)) xStar
        ≤ dist (w (φ j)) (x (φ j)) + dist (x (φ j)) xStar := dist_triangle _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add hj1' hj2
      _ = δ := add_halves δ
  have _ : IsContinuousRiemannianBundle E (fun z : M ↦ TangentSpace I z) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have hcont_grad : Continuous (fun z : M ↦ ‖mgradient I f z‖) :=
    continuous_norm_mgradient hL.contMDiff
  have hlim1 : Tendsto (fun j : ℕ ↦ ‖mgradient I f (w (φ j))‖) atTop (𝓝 ‖mgradient I f xStar‖) :=
    (hcont_grad.tendsto xStar).comp hw_tend
  have hlim2 : Tendsto (fun j : ℕ ↦ ‖mgradient I f (w (φ j))‖) atTop (𝓝 0) :=
    hgrad_zero.comp hφ_mono.tendsto_atTop
  have hnorm_zero : ‖mgradient I f xStar‖ = 0 := tendsto_nhds_unique hlim1 hlim2
  exact norm_eq_zero.mp hnorm_zero

/-! ### 5. Linear Convergence Under the Riemannian PL Inequality (Proposition 3.7) -/

/-- Geometric decay up to an inertia-dependent residual under the Riemannian Polyak–Łojasiewicz
inequality. Suppose `HasRiemannianLipschitzGrad I f L`, `HasRiemannianPL I f fStar m`,
`0 < η`, `0 < ε`, `0 ≤ μ < 1`,
`0 < alphaEff := sInf (Set.range fun k ↦ alpha (k + 1) * (1 - L * alpha (k + 1) / 2))`, and
`alphaEff * m < 1` (no separate lower bound `fStar ≤ f z` is required once PL holds).
Then `D := ∑' k, dist (x (k + 1)) (x k) ^ 2` is finite (summable), and for all `n ≥ 1`,
`f (x n) - fStar ≤ (1 - alphaEff * m) ^ (n - 1) * (f (x 1) - fStar)
  + L * μ ^ 2 * (alphaEff * L + 1 / 2) * D`. -/
theorem riagR_linear_rate_pl
    {f : M → ℝ} {L fStar m η μ ε : ℝ}
    {x w : ℕ → M} {d : ∀ n : ℕ, TangentSpace I (x n)}
    {muBar muTilde G alpha : ℕ → ℝ}
    (hL : HasRiemannianLipschitzGrad I f L)
    (hPL : HasRiemannianPL I f fStar m)
    (hη : 0 < η) (hε : 0 < ε) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hseq : IsRIAGRSeq I f η μ ε x w d muBar muTilde G alpha)
    (hAlphaEff : 0 < sInf (Set.range fun k : ℕ ↦ alpha (k + 1) * (1 - L * alpha (k + 1) / 2)))
    (hAlphaM :
      sInf (Set.range fun k : ℕ ↦ alpha (k + 1) * (1 - L * alpha (k + 1) / 2)) * m < 1) :
    let alphaEff : ℝ := sInf (Set.range fun k : ℕ ↦ alpha (k + 1) * (1 - L * alpha (k + 1) / 2))
    let D : ℝ := ∑' k : ℕ, dist (x (k + 1)) (x k) ^ 2
    Summable (fun k : ℕ ↦ dist (x (k + 1)) (x k) ^ 2) ∧
    ∀ n : ℕ, 1 ≤ n →
      f (x n) - fStar ≤
        (1 - alphaEff * m) ^ (n - 1) * (f (x 1) - fStar) +
          L * μ ^ 2 * (alphaEff * L + 1 / 2) * D := by
  intro alphaEff D
  have hbdd_eff : BddBelow (Set.range fun k : ℕ ↦ alpha (k + 1) * (1 - L * alpha (k + 1) / 2)) := by
    by_contra hnb
    have hzero : alphaEff = 0 := Real.sInf_of_not_bddBelow hnb
    linarith
  have hα_eff_le : ∀ n : ℕ, 1 ≤ n → alphaEff ≤ alpha n * (1 - L * alpha n / 2) := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact csInf_le hbdd_eff ⟨k, rfl⟩
  have hα_inf_pos : 0 < sInf (Set.range fun k : ℕ ↦ alpha (k + 1)) := by
    refine lt_of_lt_of_le hAlphaEff (le_csInf (Set.range_nonempty _) ?_)
    rintro _ ⟨k, rfl⟩
    have h1 := hα_eff_le (k + 1) (by omega)
    have hα_pos : 0 < alpha (k + 1) := hseq.alpha_pos hη hε (by omega)
    have hLα : 0 ≤ L * alpha (k + 1) / 2 := by
      have := hL.nonneg
      positivity
    nlinarith
  have hdist_sum : Summable (fun k : ℕ ↦ dist (x (k + 1)) (x k) ^ 2) :=
    (riagR_summable_of_alpha_pos_inf hη hε hμ0 hμ1 hseq hα_inf_pos).2.2.1
  refine ⟨hdist_sum, ?_⟩
  let Δ : ℕ → ℝ := fun n ↦ f (x n) - fStar
  set ρ : ℝ := 1 - alphaEff * m
  set γ : ℝ := L * μ ^ 2 * (alphaEff * L + 1 / 2)
  have hρ0 : 0 ≤ ρ := by dsimp only [ρ]; linarith
  have hρ1 : ρ ≤ 1 := by
    dsimp only [ρ]
    nlinarith [hPL.m_pos]
  have hγ_nn : 0 ≤ γ := by
    dsimp only [γ]
    have := hL.nonneg
    positivity
  have hrec : ∀ n : ℕ, 1 ≤ n →
      Δ (n + 1) ≤ ρ * Δ n + γ * dist (x n) (x (n - 1)) ^ 2 := by
    intro n hn
    have hdesc := riagR_one_step_descent hL hμ0 hseq hn
    have hαn := hα_eff_le n hn
    have hstep1 : Δ (n + 1) ≤ Δ n - alphaEff * ‖mgradient I f (w n)‖ ^ 2 +
        (L * muTilde n ^ 2 / 2) * dist (x n) (x (n - 1)) ^ 2 := by
      dsimp only [Δ]
      have hmul : alphaEff * ‖mgradient I f (w n)‖ ^ 2 ≤
          alpha n * (1 - L * alpha n / 2) * ‖mgradient I f (w n)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hαn (sq_nonneg _)
      linarith
    have hw_eq : w n = riemannianExp I M (x n) (muTilde n • d n) := (hseq.2 n hn).2.2.2.1
    have hnorm_v : ‖muTilde n • d n‖ = muTilde n * dist (x n) (x (n - 1)) := by
      rw [norm_smul, Real.norm_of_nonneg (hseq.muTilde_nonneg hμ0 hn), hseq.norm_d_eq_dist hn]
    have hpl_transfer :
        m * Δ n - L ^ 2 * μ ^ 2 * dist (x n) (x (n - 1)) ^ 2 ≤ ‖mgradient I f (w n)‖ ^ 2 := by
      obtain ⟨P, hP⟩ := exists_linearIsometryEquiv_mgradient_sub_le hL (x n) (muTilde n • d n)
      let q := riemannianExp I M (x n) (muTilde n • d n)
      have hP' : ‖P (mgradient I f (x n)) - mgradient I f q‖ ≤
          L * (muTilde n * dist (x n) (x (n - 1))) := by
        dsimp only [q]
        rw [← hnorm_v]
        exact hP
      have hnorm_gx :
          ‖mgradient I f (x n)‖ ≤
            ‖P (mgradient I f (x n)) - mgradient I f q‖ + ‖mgradient I f q‖ := by
        calc ‖mgradient I f (x n)‖
            = ‖P (mgradient I f (x n))‖ := (P.norm_map _).symm
          _ = ‖(P (mgradient I f (x n)) - mgradient I f q) + mgradient I f q‖ := by
              rw [sub_add_cancel]
          _ ≤ ‖P (mgradient I f (x n)) - mgradient I f q‖ + ‖mgradient I f q‖ :=
              norm_add_le _ _
      have hsq_gx :
          ‖mgradient I f (x n)‖ ^ 2 ≤
            2 * ‖P (mgradient I f (x n)) - mgradient I f q‖ ^ 2 + 2 * ‖mgradient I f q‖ ^ 2 := by
        have h1 : ‖mgradient I f (x n)‖ ^ 2 ≤
            (‖P (mgradient I f (x n)) - mgradient I f q‖ + ‖mgradient I f q‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_gx 2
        have h2 := young_add_sq_le ‖P (mgradient I f (x n)) - mgradient I f q‖
          ‖mgradient I f q‖ one_pos
        linarith
      have hdiff_sq :
          ‖P (mgradient I f (x n)) - mgradient I f q‖ ^ 2 ≤
            L ^ 2 * muTilde n ^ 2 * dist (x n) (x (n - 1)) ^ 2 := by
        have h2 : ‖P (mgradient I f (x n)) - mgradient I f q‖ ^ 2 ≤
            (L * (muTilde n * dist (x n) (x (n - 1)))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hP' 2
        linarith [show (L * (muTilde n * dist (x n) (x (n - 1)))) ^ 2 =
          L ^ 2 * muTilde n ^ 2 * dist (x n) (x (n - 1)) ^ 2 by ring]
      have hmt_sq : muTilde n ^ 2 ≤ μ ^ 2 :=
        pow_le_pow_left₀ (hseq.muTilde_nonneg hμ0 hn) (hseq.muTilde_le hμ0 hn) 2
      have hL2mt :
          L ^ 2 * muTilde n ^ 2 * dist (x n) (x (n - 1)) ^ 2 ≤
            L ^ 2 * μ ^ 2 * dist (x n) (x (n - 1)) ^ 2 := by
        gcongr
      have hpl_xn : 2 * m * Δ n ≤ ‖mgradient I f (x n)‖ ^ 2 := hPL.le_norm_sq (x n)
      have hgw_eq : ‖mgradient I f q‖ ^ 2 = ‖mgradient I f (w n)‖ ^ 2 := by
        have h : ∀ (y : M) (hy : y = w n),
            ‖mgradient I f y‖ ^ 2 = ‖mgradient I f (w n)‖ ^ 2 := by
          rintro _ rfl
          rfl
        exact h q hw_eq.symm
      linarith
    have hmt_sq : muTilde n ^ 2 ≤ μ ^ 2 :=
      pow_le_pow_left₀ (hseq.muTilde_nonneg hμ0 hn) (hseq.muTilde_le hμ0 hn) 2
    have hLmt : (L * muTilde n ^ 2 / 2) * dist (x n) (x (n - 1)) ^ 2 ≤
        (L * μ ^ 2 / 2) * dist (x n) (x (n - 1)) ^ 2 := by
      have hLnn : 0 ≤ L := hL.nonneg
      gcongr
    have hα_pl :
        alphaEff * (m * Δ n - L ^ 2 * μ ^ 2 * dist (x n) (x (n - 1)) ^ 2) ≤
          alphaEff * ‖mgradient I f (w n)‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hpl_transfer hAlphaEff.le
    dsimp only [ρ, γ]
    linarith
  have hunroll : ∀ k : ℕ,
      Δ (k + 1) ≤ ρ ^ k * Δ 1 + γ * ∑ j ∈ Finset.range k, dist (x (j + 1)) (x j) ^ 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk1 : 1 ≤ k + 1 := by omega
      have hstep := hrec (k + 1) hk1
      rw [Nat.add_sub_cancel] at hstep
      have hρ_ih :
          ρ * Δ (k + 1) ≤
            ρ ^ (k + 1) * Δ 1 +
              ρ * (γ * ∑ j ∈ Finset.range k, dist (x (j + 1)) (x j) ^ 2) := by
        calc ρ * Δ (k + 1)
            ≤ ρ * (ρ ^ k * Δ 1 + γ * ∑ j ∈ Finset.range k, dist (x (j + 1)) (x j) ^ 2) :=
              mul_le_mul_of_nonneg_left ih hρ0
          _ = ρ ^ (k + 1) * Δ 1 +
                ρ * (γ * ∑ j ∈ Finset.range k, dist (x (j + 1)) (x j) ^ 2) := by
              rw [pow_succ']
              ring
      have hsum_nn : 0 ≤ γ * ∑ j ∈ Finset.range k, dist (x (j + 1)) (x j) ^ 2 :=
        mul_nonneg hγ_nn (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hρ_drop :
          ρ * (γ * ∑ j ∈ Finset.range k, dist (x (j + 1)) (x j) ^ 2) ≤
            γ * ∑ j ∈ Finset.range k, dist (x (j + 1)) (x j) ^ 2 := by
        nlinarith
      rw [Finset.sum_range_succ, mul_add]
      linarith
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hpartial : ∑ j ∈ Finset.range k, dist (x (j + 1)) (x j) ^ 2 ≤ D :=
    hdist_sum.sum_le_tsum (Finset.range k) (fun _ _ ↦ sq_nonneg _)
  have h1 := hunroll k
  have h2 : γ * ∑ j ∈ Finset.range k, dist (x (j + 1)) (x j) ^ 2 ≤ γ * D :=
    mul_le_mul_of_nonneg_left hpartial hγ_nn
  change Δ (k + 1) ≤ ρ ^ (Nat.succ k - 1) * Δ 1 + γ * D
  rw [Nat.succ_sub_one]
  linarith

/-- Zero-momentum specialization (`μ = 0`): the inertial residual vanishes and the PL rate bound
yields pure geometric decay `f (x n) - fStar ≤ (1 - alphaEff * m) ^ (n - 1) * (f (x 1) - fStar)`. -/
theorem riagR_linear_rate_pl_zero_momentum
    {f : M → ℝ} {L fStar m η ε : ℝ}
    {x w : ℕ → M} {d : ∀ n : ℕ, TangentSpace I (x n)}
    {muBar muTilde G alpha : ℕ → ℝ}
    (hL : HasRiemannianLipschitzGrad I f L)
    (hPL : HasRiemannianPL I f fStar m)
    (hη : 0 < η) (hε : 0 < ε)
    (hseq : IsRIAGRSeq I f η 0 ε x w d muBar muTilde G alpha)
    (hAlphaEff : 0 < sInf (Set.range fun k : ℕ ↦ alpha (k + 1) * (1 - L * alpha (k + 1) / 2)))
    (hAlphaM :
      sInf (Set.range fun k : ℕ ↦ alpha (k + 1) * (1 - L * alpha (k + 1) / 2)) * m < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    f (x n) - fStar ≤
      (1 - sInf (Set.range fun k : ℕ ↦ alpha (k + 1) * (1 - L * alpha (k + 1) / 2)) * m) ^
        (n - 1) * (f (x 1) - fStar) := by
  have h := (riagR_linear_rate_pl hL hPL hη hε le_rfl zero_lt_one hseq hAlphaEff hAlphaM).2 n hn
  simpa using h

end Papers.arxiv_2609_32997

end
