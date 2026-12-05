module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad S. Alkousa, Fedor S. Stonyakin,
   "Lipschitz-Free Mirror Descent Methods for Relatively Strongly Convex Functions with/without
   Absolute and Relative Inexactness", arXiv:2603.00014, https://arxiv.org/abs/2603.00014v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00014.Fundamentals

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lipschitz-Free Mirror Descent for Relatively Strongly Convex Functions (Exact Case)

Formalizes Section 3 of Alkousa and Stonyakin
(`arXiv:2603.00014v1`), establishing convergence bounds in function value and iterate distance for
mirror descent with step sizes `γ k = 2 / (μ * (k + 1))` without requiring Lipschitz continuity
of the objective function, and recovering the classical `O(1 / ε)` complexity under bounded
subgradients.

## Main declarations

- `Papers.arxiv_2603_00014.exactStepSize`: diminishing step-size schedule
  `γ k = 2 / (μ * (k + 1))`.
- `Papers.arxiv_2603_00014.eq_mirrorDescentSeq_of_isMirrorDescentStep`: uniqueness of mirror
  descent iterates matching `mirrorDescentSeq` (Algorithm `\ref{alg_mirror_descent}`).
- `Papers.arxiv_2603_00014.exact_mirror_descent_one_step`: single-step mirror descent inequality
  `\eqref{eq_2kjhg}`.
- `Papers.arxiv_2603_00014.mirror_descent_strongly_convex_rate`: Lipschitz-free convergence rate
  `\eqref{extime2_sub_strogly}` for the weighted ergodic average `weightedIterateAverage x N`.
- `Papers.arxiv_2603_00014.mirror_descent_strongly_convex_lipschitz_rate`,
  `Papers.arxiv_2603_00014.mirror_descent_strongly_convex_lipschitz_rate_of_global_lipschitz`,
  `Papers.arxiv_2603_00014.mirror_descent_strongly_convex_lipschitz_rate_of_mem_interior`,
  `Papers.arxiv_2603_00014.mirror_descent_strongly_convex_lipschitz_rate_of_subset_interior`,
  `Papers.arxiv_2603_00014.mirror_descent_strongly_convex_iteration_complexity`,
  `Papers.arxiv_2603_00014.exists_nat_mirror_descent_strongly_convex_iteration_complexity`
  (with global and subset-of-interior Lipschitz specializations
  `exists_nat_mirror_descent_strongly_convex_iteration_complexity_of_global_lipschitz` and
  `exists_nat_mirror_descent_strongly_convex_iteration_complexity_of_subset_interior`):
  classical Lipschitz rate `\eqref{classic_rate_bach}` and `O(M_f^2 / (μ * ε))` iteration
  complexity.
- `Papers.arxiv_2603_00014.mirror_descent_strongly_convex_bregman_bound`,
  `Papers.arxiv_2603_00014.mirror_descent_strongly_convex_iterate_sq_bound`,
  `Papers.arxiv_2603_00014.mirror_descent_strongly_convex_iterate_bound`,
  `Papers.arxiv_2603_00014.mirror_descent_strongly_convex_lipschitz_iterate_sq_bound`,
  `Papers.arxiv_2603_00014.mirror_descent_strongly_convex_lipschitz_iterate_bound` (and its
  global, interior, and subset-of-interior Lipschitz specializations
  `mirror_descent_strongly_convex_lipschitz_iterate_bound_of_global_lipschitz`,
  `mirror_descent_strongly_convex_lipschitz_iterate_bound_of_mem_interior`,
  `mirror_descent_strongly_convex_lipschitz_iterate_bound_of_subset_interior`): Bregman
  divergence and norm distance bounds `\eqref{estimate_variable_new}`,
  `\eqref{estimate_variable_old}`, and `\eqref{estim_subgrad_var}` at any constrained minimizer
  `IsMinOn f Q xStar` from Remark `\ref{remark_cov_variable}`.

## Source correspondence

- `main.tex` (`arXiv:2603.00014v1`):
  - Section 3, Algorithm `\ref{alg_mirror_descent}`:
    `eq_mirrorDescentSeq_of_isMirrorDescentStep`.
  - Section 3, Eq. `\eqref{eq_2kjhg}`: `exact_mirror_descent_one_step`.
  - Section 3, Theorem `\ref{theo2_rate_projsubgrad_strongly}`, Eqs. `\eqref{extime2_sub_strogly}`
    and `\eqref{classic_rate_bach}`: `mirror_descent_strongly_convex_rate`,
    `mirror_descent_strongly_convex_lipschitz_rate`,
    `mirror_descent_strongly_convex_lipschitz_rate_of_global_lipschitz`,
    `mirror_descent_strongly_convex_lipschitz_rate_of_mem_interior`,
    `mirror_descent_strongly_convex_lipschitz_rate_of_subset_interior`,
    `mirror_descent_strongly_convex_iteration_complexity`,
    `exists_nat_mirror_descent_strongly_convex_iteration_complexity`,
    `exists_nat_mirror_descent_strongly_convex_iteration_complexity_of_global_lipschitz`,
    `exists_nat_mirror_descent_strongly_convex_iteration_complexity_of_subset_interior`.
  - Section 3, Remark `\ref{remark_cov_variable}`, Eqs. `\eqref{estimate_variable_new}`,
    `\eqref{estimate_variable_old}`, and `\eqref{estim_subgrad_var}`:
    `mirror_descent_strongly_convex_bregman_bound`,
    `mirror_descent_strongly_convex_iterate_sq_bound`,
    `mirror_descent_strongly_convex_iterate_bound`,
    `mirror_descent_strongly_convex_lipschitz_iterate_sq_bound`,
    `mirror_descent_strongly_convex_lipschitz_iterate_bound`,
    `mirror_descent_strongly_convex_lipschitz_iterate_bound_of_global_lipschitz`,
    `mirror_descent_strongly_convex_lipschitz_iterate_bound_of_mem_interior`,
    `mirror_descent_strongly_convex_lipschitz_iterate_bound_of_subset_interior`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_00014

open Set Finset
open scoped BigOperators

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Step-size schedule `γ k = 2 / (μ * (k + 1))` used in exact Lipschitz-free mirror descent. -/
noncomputable def exactStepSize (μ : ℝ) (k : ℕ) : ℝ :=
  2 / (μ * ((k : ℝ) + 1))

/-- Definitional unfolding of `exactStepSize`. -/
theorem exactStepSize_def (μ : ℝ) (k : ℕ) :
    exactStepSize μ k = 2 / (μ * ((k : ℝ) + 1)) := by
  rfl

/-- Positivity of `exactStepSize μ k` when `0 < μ`. -/
theorem exactStepSize_pos {μ : ℝ} (hμ : 0 < μ) (k : ℕ) :
    0 < exactStepSize μ k := by
  rw [exactStepSize_def]
  positivity

/-- **Uniqueness of mirror descent iterates** (Algorithm `\ref{alg_mirror_descent}`): when `ψ` is
`1`-strongly convex on `Q` and `γ k > 0` for all `k ≥ 1`, any sequence satisfying
`IsMirrorDescentStep Q ψ g γ x` agrees with the constructive sequence
`mirrorDescentSeq Q ψ g γ (x 1)` at every `k ≥ 1`. -/
theorem eq_mirrorDescentSeq_of_isMirrorDescentStep {Q : Set E} {ψ : E → ℝ}
    (hψ_sc : StrongConvexOn Q 1 ψ) {g : E → StrongDual ℝ E} {γ : ℕ → ℝ}
    (hγ : ∀ k : ℕ, 1 ≤ k → 0 < γ k) {x : ℕ → E} (hx : IsMirrorDescentStep Q ψ g γ x) :
    ∀ k : ℕ, 1 ≤ k → x k = mirrorDescentSeq Q ψ g γ (x 1) k := by
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 1 ≤ 1 + m := by omega
    have hx_ih : x (1 + m) = mirrorDescentSeq Q ψ g γ (x 1) (1 + m) := ih h1
    have hinv_pos : 0 < 1 / γ (1 + m) := one_div_pos.mpr (hγ (1 + m) h1)
    have huniq := Optimization.bregmanProx_eq_of_isMinOn hψ_sc zero_lt_one hinv_pos
      (hx.mem_succ h1) (hx.isMinOn h1)
    rw [show 1 + (m + 1) = (1 + m) + 1 by omega,
      mirrorDescentSeq_succ_of_one_le Q ψ g γ (x 1) h1, ← hx_ih, huniq]

/-- One-step mirror descent inequality (`\eqref{eq_2kjhg}`): for a `1`-strongly convex
differentiable prox-function `ψ` on `Q`, step size `γ > 0`, and minimizer `xNext ∈ Q` of
`bregmanProxObj ψ gk (1 / γ) xk`, every `xStar ∈ Q` satisfies
`gk (xk - xStar) ≤ (γ / 2) * ‖gk‖ ^ 2 + (1 / γ) * (V_ψ(xStar, xk) - V_ψ(xStar, xNext))`. -/
theorem exact_mirror_descent_one_step {Q : Set E} {ψ : E → ℝ} (hψ_sc : StrongConvexOn Q 1 ψ)
    {gk : StrongDual ℝ E} {γ : ℝ} (hγ : 0 < γ) {xk xNext xStar : E}
    (hxk : xk ∈ Q) (hxNext : xNext ∈ Q) (hxStar : xStar ∈ Q)
    (hmin : IsMinOn (Optimization.bregmanProxObj ψ gk (1 / γ) xk) Q xNext)
    (hdiff_next : DifferentiableAt ℝ ψ xNext) (hdiff_k : DifferentiableAt ℝ ψ xk) :
    gk (xk - xStar) ≤
      (γ / 2) * ‖gk‖ ^ 2 +
        (1 / γ) * (bregmanDivergence ψ xStar xk - bregmanDivergence ψ xStar xNext) := by
  have hstep := Optimization.bregman_prox_mirror_step_le hψ_sc zero_lt_one
    (one_div_pos.mpr hγ) hxNext hxk hxStar hmin hdiff_next hdiff_k
  have hnorm_term : ‖gk‖ ^ 2 / (2 * 1 * (1 / γ)) = (γ / 2) * ‖gk‖ ^ 2 := by
    field_simp [hγ.ne']
  linarith

/-- Telescoping identity for the weighted Bregman differences in exact mirror descent:
`∑ k ∈ Icc 1 N, k * (k + 1) * (v k - v (k + 1))` equals
`2 * ∑ k ∈ Icc 1 N, k * v k - N * (N + 1) * v (N + 1)`. -/
theorem sum_telescoping_bregman (v : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * ((k : ℝ) + 1) * (v k - v (k + 1)) =
      2 * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * v k -
        (N : ℝ) * ((N : ℝ) + 1) * v (N + 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih]
    push_cast
    ring

/-- **Lipschitz-free mirror descent convergence rate**
(Theorem `\ref{theo2_rate_projsubgrad_strongly}`, Eq. `\eqref{extime2_sub_strogly}`): for a
relatively `μ`-strongly convex function `f` (`0 < μ`) on convex `Q` with `1`-strongly convex
differentiable prox-function `ψ` and step sizes `γ k = 2 / (μ * (k + 1))`, for every `N ≥ 1` and
`xStar ∈ Q`, `f (weightedIterateAverage x N) - f xStar` is at most
`(2 / (μ * N * (N + 1))) * ∑ k ∈ Icc 1 N, k * ‖g (x k)‖ ^ 2 / (k + 1)`. -/
theorem mirror_descent_strongly_convex_rate {Q : Set E} {μ : ℝ} {ψ f : E → ℝ}
    {g : E → StrongDual ℝ E} {x : ℕ → E} {xStar : E} {N : ℕ}
    (hQ : Convex ℝ Q) (hμ : 0 < μ) (hψ_sc : StrongConvexOn Q 1 ψ)
    (hψ_diff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z)
    (hf : IsRelativelyStronglyConvexOn Q μ ψ f g)
    (hxStar : xStar ∈ Q)
    (hx : IsMirrorDescentStep Q ψ g (exactStepSize μ) x)
    (hN : 1 ≤ N) :
    f (weightedIterateAverage x N) - f xStar ≤
      (2 / (μ * (N : ℝ) * ((N : ℝ) + 1))) *
        ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) * ‖g (x k)‖ ^ 2) / ((k : ℝ) + 1) := by
  have hconv : ConvexOn ℝ Q f := hf.convexOn hQ hμ.le hψ_sc hψ_diff
  have hx_mem : ∀ k : ℕ, 1 ≤ k → x k ∈ Q := hx.mem
  have hstep_k : ∀ k ∈ Finset.Icc 1 N,
      2 * (k : ℝ) * (f (x k) - f xStar) +
          2 * μ * ((k : ℝ) * bregmanDivergence ψ xStar (x k)) ≤
        (2 / μ) * (((k : ℝ) * ‖g (x k)‖ ^ 2) / ((k : ℝ) + 1)) +
          μ * ((k : ℝ) * ((k : ℝ) + 1) *
            (bregmanDivergence ψ xStar (x k) - bregmanDivergence ψ xStar (x (k + 1)))) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hxk : x k ∈ Q := hx_mem k hk1
    have hxNext : x (k + 1) ∈ Q := hx.mem_succ hk1
    have hmin := hx.isMinOn hk1
    have hγ := exactStepSize_pos hμ k
    have hone := exact_mirror_descent_one_step hψ_sc hγ hxk hxNext hxStar hmin
      (hψ_diff (x (k + 1)) hxNext) (hψ_diff (x k) hxk)
    have hrel := (isRelativelyStronglyConvexOn_iff.mp hf) (x k) hxk xStar hxStar
    have hneg : g (x k) (xStar - x k) = -g (x k) (x k - xStar) := by
      rw [← map_neg]
      congr 1
      abel
    rw [hneg] at hrel
    have hcomb : f (x k) - f xStar + μ * bregmanDivergence ψ xStar (x k) ≤
        (exactStepSize μ k / 2) * ‖g (x k)‖ ^ 2 +
          (1 / exactStepSize μ k) *
            (bregmanDivergence ψ xStar (x k) - bregmanDivergence ψ xStar (x (k + 1))) := by
      linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 2 * (k : ℝ))
    have hγ_half : 2 * (k : ℝ) * (exactStepSize μ k / 2) =
        (2 / μ) * ((k : ℝ) / ((k : ℝ) + 1)) := by
      rw [exactStepSize_def]
      field_simp [hμ.ne']
    have hγ_inv : 2 * (k : ℝ) * (1 / exactStepSize μ k) =
        μ * ((k : ℝ) * ((k : ℝ) + 1)) := by
      rw [exactStepSize_def]
      field_simp [hμ.ne']
    calc
      2 * (k : ℝ) * (f (x k) - f xStar) +
          2 * μ * ((k : ℝ) * bregmanDivergence ψ xStar (x k))
        = 2 * (k : ℝ) * (f (x k) - f xStar + μ * bregmanDivergence ψ xStar (x k)) := by ring
      _ ≤ 2 * (k : ℝ) * ((exactStepSize μ k / 2) * ‖g (x k)‖ ^ 2 +
          (1 / exactStepSize μ k) *
            (bregmanDivergence ψ xStar (x k) - bregmanDivergence ψ xStar (x (k + 1)))) := hmul
      _ = (2 * (k : ℝ) * (exactStepSize μ k / 2)) * ‖g (x k)‖ ^ 2 +
          (2 * (k : ℝ) * (1 / exactStepSize μ k)) *
            (bregmanDivergence ψ xStar (x k) - bregmanDivergence ψ xStar (x (k + 1))) := by ring
      _ = (2 / μ) * (((k : ℝ) * ‖g (x k)‖ ^ 2) / ((k : ℝ) + 1)) +
          μ * ((k : ℝ) * ((k : ℝ) + 1) *
            (bregmanDivergence ψ xStar (x k) - bregmanDivergence ψ xStar (x (k + 1)))) := by
        rw [hγ_half, hγ_inv]
        ring
  have hsum := Finset.sum_le_sum hstep_k
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, sum_telescoping_bregman (fun k ↦ bregmanDivergence ψ xStar (x k)) N]
    at hsum
  have hxN1 : x (N + 1) ∈ Q := hx_mem (N + 1) (by omega)
  have hbregN1_nn : 0 ≤ bregmanDivergence ψ xStar (x (N + 1)) := by
    have hq := Optimization.bregmanDivergence_ge_half_mul_norm_sq hψ_sc hxStar hxN1
      (hψ_diff (x (N + 1)) hxN1)
    have hnn : 0 ≤ (1 : ℝ) / 2 * ‖xStar - x (N + 1)‖ ^ 2 := by positivity
    exact hnn.trans hq
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdrop : 0 ≤ μ * ((N : ℝ) * ((N : ℝ) + 1) * bregmanDivergence ψ xStar (x (N + 1))) := by
    positivity
  have hsum_f : ∑ k ∈ Finset.Icc 1 N, 2 * (k : ℝ) * (f (x k) - f xStar) ≤
      (2 / μ) * ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) * ‖g (x k)‖ ^ 2) / ((k : ℝ) + 1) := by
    linarith
  have hjensen := ConvexOn.map_weightedIterateAverage_le hconv hN
    (fun k hk ↦ hx_mem k (Finset.mem_Icc.mp hk).1)
  have hsum_split : ∑ k ∈ Finset.Icc 1 N, 2 * (k : ℝ) * (f (x k) - f xStar) =
      2 * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * f (x k) -
        (N : ℝ) * ((N : ℝ) + 1) * f xStar := by
    simp_rw [mul_sub, mul_assoc]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul,
      sum_Icc_nat_cast]
    ring
  rw [hsum_split] at hsum_f
  have hden_pos : (0 : ℝ) < (N : ℝ) * ((N : ℝ) + 1) := by positivity
  have havg_bound : ((2 : ℝ) / ((N : ℝ) * ((N : ℝ) + 1))) *
      ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * f (x k) - f xStar ≤
      (2 / (μ * (N : ℝ) * ((N : ℝ) + 1))) *
        ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) * ‖g (x k)‖ ^ 2) / ((k : ℝ) + 1) := by
    have hmul := mul_le_mul_of_nonneg_left hsum_f
      (by positivity : 0 ≤ (1 : ℝ) / ((N : ℝ) * ((N : ℝ) + 1)))
    have hlhs_eq : (1 / ((N : ℝ) * ((N : ℝ) + 1))) *
        (2 * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * f (x k) -
          (N : ℝ) * ((N : ℝ) + 1) * f xStar) =
        ((2 : ℝ) / ((N : ℝ) * ((N : ℝ) + 1))) *
          ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * f (x k) - f xStar := by
      field_simp [hden_pos.ne']
    have hrhs_eq : (1 / ((N : ℝ) * ((N : ℝ) + 1))) *
        ((2 / μ) * ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) * ‖g (x k)‖ ^ 2) / ((k : ℝ) + 1)) =
        (2 / (μ * (N : ℝ) * ((N : ℝ) + 1))) *
          ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) * ‖g (x k)‖ ^ 2) / ((k : ℝ) + 1) := by
      field_simp [hden_pos.ne', hμ.ne']
    linarith
  linarith

/-- **Classical `O(1 / N)` Lipschitz convergence rate** (`\eqref{classic_rate_bach}`): when the
subgradient norms along the trajectory satisfy `‖g (x k)‖ ≤ M_f` (`0 ≤ M_f`),
`f (weightedIterateAverage x N) - f xStar ≤ (2 * M_f ^ 2) / (μ * (N + 1))`. -/
theorem mirror_descent_strongly_convex_lipschitz_rate {Q : Set E} {μ M_f : ℝ} {ψ f : E → ℝ}
    {g : E → StrongDual ℝ E} {x : ℕ → E} {xStar : E} {N : ℕ}
    (hQ : Convex ℝ Q) (hμ : 0 < μ) (hM : 0 ≤ M_f) (hψ_sc : StrongConvexOn Q 1 ψ)
    (hψ_diff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z)
    (hf : IsRelativelyStronglyConvexOn Q μ ψ f g)
    (hgrad_bd : ∀ k ∈ Finset.Icc 1 N, ‖g (x k)‖ ≤ M_f)
    (hxStar : xStar ∈ Q)
    (hx : IsMirrorDescentStep Q ψ g (exactStepSize μ) x)
    (hN : 1 ≤ N) :
    f (weightedIterateAverage x N) - f xStar ≤ (2 * M_f ^ 2) / (μ * ((N : ℝ) + 1)) := by
  have hrate := mirror_descent_strongly_convex_rate hQ hμ hψ_sc hψ_diff hf hxStar hx hN
  have hterm : ∀ k ∈ Finset.Icc 1 N,
      ((k : ℝ) * ‖g (x k)‖ ^ 2) / ((k : ℝ) + 1) ≤ M_f ^ 2 := by
    intro k hk
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hgn := hgrad_bd k hk
    have hsq : ‖g (x k)‖ ^ 2 ≤ M_f ^ 2 := by nlinarith [norm_nonneg (g (x k))]
    rw [div_le_iff₀ hk1_pos]
    nlinarith
  have hsum_le : ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) * ‖g (x k)‖ ^ 2) / ((k : ℝ) + 1) ≤
      (N : ℝ) * M_f ^ 2 := by
    calc
      ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) * ‖g (x k)‖ ^ 2) / ((k : ℝ) + 1)
        ≤ ∑ _k ∈ Finset.Icc 1 N, M_f ^ 2 := Finset.sum_le_sum hterm
      _ = (N : ℝ) * M_f ^ 2 := by simp
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpref_nn : 0 ≤ 2 / (μ * (N : ℝ) * ((N : ℝ) + 1)) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hsum_le hpref_nn
  have hrhs_eq : (2 / (μ * (N : ℝ) * ((N : ℝ) + 1))) * ((N : ℝ) * M_f ^ 2) =
      (2 * M_f ^ 2) / (μ * ((N : ℝ) + 1)) := by
    field_simp [hμ.ne', hN_pos.ne']
  linarith

/-- Global `M_f`-Lipschitz specialization of `mirror_descent_strongly_convex_lipschitz_rate`. -/
theorem mirror_descent_strongly_convex_lipschitz_rate_of_global_lipschitz
    {Q : Set E} {μ M_f : ℝ} {ψ f : E → ℝ}
    {g : E → StrongDual ℝ E} {x : ℕ → E} {xStar : E} {N : ℕ}
    (hQ : Convex ℝ Q) (hμ : 0 < μ) (hM : 0 ≤ M_f) (hψ_sc : StrongConvexOn Q 1 ψ)
    (hψ_diff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z)
    (hf : IsRelativelyStronglyConvexOn Q μ ψ f g)
    (hsub_univ : IsSubgradientOn univ f g) (hlip_univ : IsLipschitzOn univ M_f f)
    (hxStar : xStar ∈ Q)
    (hx : IsMirrorDescentStep Q ψ g (exactStepSize μ) x)
    (hN : 1 ≤ N) :
    f (weightedIterateAverage x N) - f xStar ≤ (2 * M_f ^ 2) / (μ * ((N : ℝ) + 1)) :=
  mirror_descent_strongly_convex_lipschitz_rate hQ hμ hM hψ_sc hψ_diff hf
    (fun k _ ↦ norm_subgradient_le_of_lipschitz hM hsub_univ hlip_univ (x k))
    hxStar hx hN

/-- Interior-point `M_f`-Lipschitz specialization of
`mirror_descent_strongly_convex_lipschitz_rate` (`\eqref{classic_rate_bach}`). -/
theorem mirror_descent_strongly_convex_lipschitz_rate_of_mem_interior
    {Q : Set E} {μ M_f : ℝ} {ψ f : E → ℝ}
    {g : E → StrongDual ℝ E} {x : ℕ → E} {xStar : E} {N : ℕ}
    (hQ : Convex ℝ Q) (hμ : 0 < μ) (hM : 0 ≤ M_f) (hψ_sc : StrongConvexOn Q 1 ψ)
    (hψ_diff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z)
    (hf : IsRelativelyStronglyConvexOn Q μ ψ f g)
    (hlip : IsLipschitzOn Q M_f f)
    (hx_int : ∀ k ∈ Finset.Icc 1 N, x k ∈ interior Q)
    (hxStar : xStar ∈ Q)
    (hx : IsMirrorDescentStep Q ψ g (exactStepSize μ) x)
    (hN : 1 ≤ N) :
    f (weightedIterateAverage x N) - f xStar ≤ (2 * M_f ^ 2) / (μ * ((N : ℝ) + 1)) :=
  mirror_descent_strongly_convex_lipschitz_rate hQ hμ hM hψ_sc hψ_diff hf
    (fun k hk ↦ norm_subgradient_le_of_lipschitz_of_mem_interior hM
      (hf.isSubgradientOn hμ.le hψ_sc hψ_diff) hlip (hx_int k hk))
    hxStar hx hN

/-- Subset-of-interior `M_f`-Lipschitz specialization of
`mirror_descent_strongly_convex_lipschitz_rate` (`\eqref{classic_rate_bach}`). -/
theorem mirror_descent_strongly_convex_lipschitz_rate_of_subset_interior
    {Q U : Set E} {μ M_f : ℝ} {ψ f : E → ℝ}
    {g : E → StrongDual ℝ E} {x : ℕ → E} {xStar : E} {N : ℕ}
    (hQ : Convex ℝ Q) (hμ : 0 < μ) (hM : 0 ≤ M_f) (hψ_sc : StrongConvexOn Q 1 ψ)
    (hψ_diff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z)
    (hf : IsRelativelyStronglyConvexOn Q μ ψ f g)
    (hQU : Q ⊆ interior U) (hsub_U : IsSubgradientOn U f g) (hlip_U : IsLipschitzOn U M_f f)
    (hxStar : xStar ∈ Q)
    (hx : IsMirrorDescentStep Q ψ g (exactStepSize μ) x)
    (hN : 1 ≤ N) :
    f (weightedIterateAverage x N) - f xStar ≤ (2 * M_f ^ 2) / (μ * ((N : ℝ) + 1)) :=
  mirror_descent_strongly_convex_lipschitz_rate hQ hμ hM hψ_sc hψ_diff hf
    (fun k hk ↦ norm_subgradient_le_of_lipschitzOn_of_subset_interior hM hQU hsub_U hlip_U
      (hx.mem k (Finset.mem_Icc.mp hk).1))
    hxStar hx hN

/-- **Iteration complexity bound** (Theorem `\ref{theo2_rate_projsubgrad_strongly}`, second part):
for any target accuracy `ε > 0`, if `(2 * M_f ^ 2) / (μ * ε) - 1 ≤ N` (`1 ≤ N`), then
`f (weightedIterateAverage x N) - f xStar ≤ ε`. -/
theorem mirror_descent_strongly_convex_iteration_complexity
    {Q : Set E} {μ M_f ε : ℝ} {ψ f : E → ℝ}
    {g : E → StrongDual ℝ E} {x : ℕ → E} {xStar : E} {N : ℕ}
    (hQ : Convex ℝ Q) (hμ : 0 < μ) (hM : 0 ≤ M_f) (hε : 0 < ε)
    (hψ_sc : StrongConvexOn Q 1 ψ)
    (hψ_diff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z)
    (hf : IsRelativelyStronglyConvexOn Q μ ψ f g)
    (hgrad_bd : ∀ k ∈ Finset.Icc 1 N, ‖g (x k)‖ ≤ M_f)
    (hxStar : xStar ∈ Q)
    (hx : IsMirrorDescentStep Q ψ g (exactStepSize μ) x)
    (hN : 1 ≤ N) (hiter : (2 * M_f ^ 2) / (μ * ε) - 1 ≤ (N : ℝ)) :
    f (weightedIterateAverage x N) - f xStar ≤ ε := by
  have hrate := mirror_descent_strongly_convex_lipschitz_rate hQ hμ hM hψ_sc hψ_diff hf
    hgrad_bd hxStar hx hN
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hstep1 : 2 * M_f ^ 2 ≤ (μ * ε) * ((N : ℝ) + 1) := by
    rw [div_sub_one (by positivity : μ * ε ≠ 0), div_le_iff₀ (by positivity)] at hiter
    linarith
  have hstep2 : (2 * M_f ^ 2) / (μ * ((N : ℝ) + 1)) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  exact hrate.trans hstep2

/-- **Existential `O(M_f^2 / (μ * ε))` iteration complexity**
(Theorem `\ref{theo2_rate_projsubgrad_strongly}`, `main.tex:176, 280`): for any target accuracy
`ε > 0`, there exists `N ≥ 1` with `(N : ℝ) ≤ max 1 ((2 * M_f ^ 2) / (μ * ε))` such that
`f (weightedIterateAverage x N) - f xStar ≤ ε`. -/
theorem exists_nat_mirror_descent_strongly_convex_iteration_complexity
    {Q : Set E} {μ M_f ε : ℝ} {ψ f : E → ℝ}
    {g : E → StrongDual ℝ E} {x : ℕ → E} {xStar : E}
    (hQ : Convex ℝ Q) (hμ : 0 < μ) (hM : 0 ≤ M_f) (hε : 0 < ε)
    (hψ_sc : StrongConvexOn Q 1 ψ)
    (hψ_diff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z)
    (hf : IsRelativelyStronglyConvexOn Q μ ψ f g)
    (hgrad_bd : ∀ k : ℕ, 1 ≤ k → ‖g (x k)‖ ≤ M_f)
    (hxStar : xStar ∈ Q)
    (hx : IsMirrorDescentStep Q ψ g (exactStepSize μ) x) :
    ∃ N : ℕ, 1 ≤ N ∧ (N : ℝ) ≤ max 1 ((2 * M_f ^ 2) / (μ * ε)) ∧
      f (weightedIterateAverage x N) - f xStar ≤ ε := by
  set r : ℝ := (2 * M_f ^ 2) / (μ * ε)
  by_cases hr : r ≤ 1
  · refine ⟨1, le_rfl, ?_, ?_⟩
    · simp
    · exact mirror_descent_strongly_convex_iteration_complexity hQ hμ hM hε hψ_sc hψ_diff hf
        (fun k hk ↦ hgrad_bd k (Finset.mem_Icc.mp hk).1) hxStar hx le_rfl (by linarith)
  · push Not at hr
    set N : ℕ := Nat.ceil (r - 1)
    have hN_ge : r - 1 ≤ (N : ℝ) := Nat.le_ceil (r - 1)
    have hN_pos_real : (0 : ℝ) < (N : ℝ) := by linarith
    have hN_one : 1 ≤ N := Nat.cast_pos.mp hN_pos_real
    have hN_lt : (N : ℝ) < (r - 1) + 1 := Nat.ceil_lt_add_one (by linarith)
    refine ⟨N, hN_one, ?_, ?_⟩
    · exact (by linarith : (N : ℝ) ≤ r).trans (le_max_right 1 r)
    · exact mirror_descent_strongly_convex_iteration_complexity hQ hμ hM hε hψ_sc hψ_diff hf
        (fun k hk ↦ hgrad_bd k (Finset.mem_Icc.mp hk).1) hxStar hx hN_one hN_ge

/-- Global `M_f`-Lipschitz specialization of
`exists_nat_mirror_descent_strongly_convex_iteration_complexity`. -/
theorem exists_nat_mirror_descent_strongly_convex_iteration_complexity_of_global_lipschitz
    {Q : Set E} {μ M_f ε : ℝ} {ψ f : E → ℝ}
    {g : E → StrongDual ℝ E} {x : ℕ → E} {xStar : E}
    (hQ : Convex ℝ Q) (hμ : 0 < μ) (hM : 0 ≤ M_f) (hε : 0 < ε)
    (hψ_sc : StrongConvexOn Q 1 ψ)
    (hψ_diff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z)
    (hf : IsRelativelyStronglyConvexOn Q μ ψ f g)
    (hsub_univ : IsSubgradientOn univ f g) (hlip_univ : IsLipschitzOn univ M_f f)
    (hxStar : xStar ∈ Q)
    (hx : IsMirrorDescentStep Q ψ g (exactStepSize μ) x) :
    ∃ N : ℕ, 1 ≤ N ∧ (N : ℝ) ≤ max 1 ((2 * M_f ^ 2) / (μ * ε)) ∧
      f (weightedIterateAverage x N) - f xStar ≤ ε :=
  exists_nat_mirror_descent_strongly_convex_iteration_complexity hQ hμ hM hε hψ_sc hψ_diff hf
    (fun k _ ↦ norm_subgradient_le_of_lipschitz hM hsub_univ hlip_univ (x k))
    hxStar hx

/-- Subset-of-interior `M_f`-Lipschitz specialization of
`exists_nat_mirror_descent_strongly_convex_iteration_complexity`. -/
theorem exists_nat_mirror_descent_strongly_convex_iteration_complexity_of_subset_interior
    {Q U : Set E} {μ M_f ε : ℝ} {ψ f : E → ℝ}
    {g : E → StrongDual ℝ E} {x : ℕ → E} {xStar : E}
    (hQ : Convex ℝ Q) (hμ : 0 < μ) (hM : 0 ≤ M_f) (hε : 0 < ε)
    (hψ_sc : StrongConvexOn Q 1 ψ)
    (hψ_diff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z)
    (hf : IsRelativelyStronglyConvexOn Q μ ψ f g)
    (hQU : Q ⊆ interior U) (hsub_U : IsSubgradientOn U f g) (hlip_U : IsLipschitzOn U M_f f)
    (hxStar : xStar ∈ Q)
    (hx : IsMirrorDescentStep Q ψ g (exactStepSize μ) x) :
    ∃ N : ℕ, 1 ≤ N ∧ (N : ℝ) ≤ max 1 ((2 * M_f ^ 2) / (μ * ε)) ∧
      f (weightedIterateAverage x N) - f xStar ≤ ε :=
  exists_nat_mirror_descent_strongly_convex_iteration_complexity hQ hμ hM hε hψ_sc hψ_diff hf
    (fun k hk ↦ norm_subgradient_le_of_lipschitzOn_of_subset_interior hM hQU hsub_U hlip_U
      (hx.mem k hk))
    hxStar hx

/-- **Bregman divergence bound at the averaged iterate** (Remark `\ref{remark_cov_variable}`):
for any constrained minimizer `xStar ∈ Q` (`IsMinOn f Q xStar`),
`V_ψ(xHat_N, xStar) ≤ (2 / (μ ^ 2 * N * (N + 1))) * ∑ k ∈ Icc 1 N, k * ‖g (x k)‖ ^ 2 / (k + 1)`. -/
theorem mirror_descent_strongly_convex_bregman_bound {Q : Set E} {μ : ℝ} {ψ f : E → ℝ}
    {g : E → StrongDual ℝ E} {x : ℕ → E} {xStar : E} {N : ℕ}
    (hQ : Convex ℝ Q) (hμ : 0 < μ) (hψ_sc : StrongConvexOn Q 1 ψ)
    (hψ_diff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z)
    (hf : IsRelativelyStronglyConvexOn Q μ ψ f g)
    (hxStar : xStar ∈ Q)
    (hx : IsMirrorDescentStep Q ψ g (exactStepSize μ) x)
    (hN : 1 ≤ N)
    (hmin : IsMinOn f Q xStar) :
    bregmanDivergence ψ (weightedIterateAverage x N) xStar ≤
      (2 / (μ ^ 2 * (N : ℝ) * ((N : ℝ) + 1))) *
        ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) * ‖g (x k)‖ ^ 2) / ((k : ℝ) + 1) := by
  have hxHat_mem : weightedIterateAverage x N ∈ Q :=
    weightedIterateAverage_mem hQ hN (fun k hk ↦ hx.mem k (Finset.mem_Icc.mp hk).1)
  have hgap := mul_bregmanDivergence_le_sub_of_isMinOn hQ hf hxStar hmin
    (hψ_diff xStar hxStar) hxHat_mem
  have hrate := mirror_descent_strongly_convex_rate hQ hμ hψ_sc hψ_diff hf hxStar hx hN
  have hmul : μ * bregmanDivergence ψ (weightedIterateAverage x N) xStar ≤
      (2 / (μ * (N : ℝ) * ((N : ℝ) + 1))) *
        ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) * ‖g (x k)‖ ^ 2) / ((k : ℝ) + 1) := hgap.trans hrate
  have hdiv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hμ.le)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have h_eq : μ⁻¹ * ((2 / (μ * (N : ℝ) * ((N : ℝ) + 1))) *
      ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) * ‖g (x k)‖ ^ 2) / ((k : ℝ) + 1)) =
      (2 / (μ ^ 2 * (N : ℝ) * ((N : ℝ) + 1))) *
        ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) * ‖g (x k)‖ ^ 2) / ((k : ℝ) + 1) := by
    field_simp [hμ.ne', hN_pos.ne']
  rw [inv_mul_cancel_left₀ hμ.ne', h_eq] at hdiv
  exact hdiv

/-- **Squared iterate distance bound** (Remark `\ref{remark_cov_variable}`, line 299) for any
constrained minimizer `xStar ∈ Q` (`IsMinOn f Q xStar`): `‖xHat_N - xStar‖ ^ 2` is bounded by
`(4 / (μ ^ 2 * N * (N + 1))) * ∑ k ∈ Icc 1 N, k * ‖g (x k)‖ ^ 2 / (k + 1)`. -/
theorem mirror_descent_strongly_convex_iterate_sq_bound {Q : Set E} {μ : ℝ} {ψ f : E → ℝ}
    {g : E → StrongDual ℝ E} {x : ℕ → E} {xStar : E} {N : ℕ}
    (hQ : Convex ℝ Q) (hμ : 0 < μ) (hψ_sc : StrongConvexOn Q 1 ψ)
    (hψ_diff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z)
    (hf : IsRelativelyStronglyConvexOn Q μ ψ f g)
    (hxStar : xStar ∈ Q)
    (hx : IsMirrorDescentStep Q ψ g (exactStepSize μ) x)
    (hN : 1 ≤ N)
    (hmin : IsMinOn f Q xStar) :
    ‖weightedIterateAverage x N - xStar‖ ^ 2 ≤
      (4 / (μ ^ 2 * (N : ℝ) * ((N : ℝ) + 1))) *
        ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) * ‖g (x k)‖ ^ 2) / ((k : ℝ) + 1) := by
  have hxHat_mem : weightedIterateAverage x N ∈ Q :=
    weightedIterateAverage_mem hQ hN (fun k hk ↦ hx.mem k (Finset.mem_Icc.mp hk).1)
  have hquad := Optimization.bregmanDivergence_ge_half_mul_norm_sq hψ_sc hxHat_mem hxStar
    (hψ_diff xStar hxStar)
  have hbreg := mirror_descent_strongly_convex_bregman_bound hQ hμ hψ_sc hψ_diff hf hxStar hx hN
    hmin
  have hdouble : 2 * ((2 / (μ ^ 2 * (N : ℝ) * ((N : ℝ) + 1))) *
      ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) * ‖g (x k)‖ ^ 2) / ((k : ℝ) + 1)) =
      (4 / (μ ^ 2 * (N : ℝ) * ((N : ℝ) + 1))) *
        ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) * ‖g (x k)‖ ^ 2) / ((k : ℝ) + 1) := by
    ring
  linarith

/-- **Lipschitz-free iterate distance bound** (Remark `\ref{remark_cov_variable}`,
Eq. `\eqref{estimate_variable_new}`) for any constrained minimizer `xStar ∈ Q`
(`IsMinOn f Q xStar`): `‖xHat_N - xStar‖` is bounded by
`(2 / (μ * sqrt (N * (N + 1)))) * sqrt (∑ k ∈ Icc 1 N, k * ‖g (x k)‖ ^ 2 / (k + 1))`. -/
theorem mirror_descent_strongly_convex_iterate_bound {Q : Set E} {μ : ℝ} {ψ f : E → ℝ}
    {g : E → StrongDual ℝ E} {x : ℕ → E} {xStar : E} {N : ℕ}
    (hQ : Convex ℝ Q) (hμ : 0 < μ) (hψ_sc : StrongConvexOn Q 1 ψ)
    (hψ_diff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z)
    (hf : IsRelativelyStronglyConvexOn Q μ ψ f g)
    (hxStar : xStar ∈ Q)
    (hx : IsMirrorDescentStep Q ψ g (exactStepSize μ) x)
    (hN : 1 ≤ N)
    (hmin : IsMinOn f Q xStar) :
    ‖weightedIterateAverage x N - xStar‖ ≤
      (2 / (μ * Real.sqrt ((N : ℝ) * ((N : ℝ) + 1)))) *
        Real.sqrt (∑ k ∈ Finset.Icc 1 N, ((k : ℝ) * ‖g (x k)‖ ^ 2) / ((k : ℝ) + 1)) := by
  have hsq := mirror_descent_strongly_convex_iterate_sq_bound hQ hμ hψ_sc hψ_diff hf hxStar hx hN
    hmin
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _)] at hsqrt
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) * ‖g (x k)‖ ^ 2) / ((k : ℝ) + 1) :=
    Finset.sum_nonneg fun k _ ↦ by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_nn : 0 ≤ (N : ℝ) * ((N : ℝ) + 1) := by positivity
  have hpref_nn : 0 ≤ 4 / (μ ^ 2 * (N : ℝ) * ((N : ℝ) + 1)) := by positivity
  rw [Real.sqrt_mul hpref_nn, Real.sqrt_div (by positivity : (0 : ℝ) ≤ 4),
    mul_assoc (μ ^ 2), Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq hμ.le] at hsqrt
  have hfour : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  rw [hfour] at hsqrt
  refine hsqrt.trans_eq ?_
  ring

/-- **Classical `O(1 / (N + 1))` Lipschitz squared iterate distance bound**
(Remark `\ref{remark_cov_variable}`, Eq. `\eqref{estim_subgrad_var}`) for any constrained
minimizer `xStar ∈ Q` (`IsMinOn f Q xStar`):
`‖xHat_N - xStar‖ ^ 2 ≤ (4 * M_f ^ 2) / (μ ^ 2 * (N + 1))`. -/
theorem mirror_descent_strongly_convex_lipschitz_iterate_sq_bound
    {Q : Set E} {μ M_f : ℝ} {ψ f : E → ℝ}
    {g : E → StrongDual ℝ E} {x : ℕ → E} {xStar : E} {N : ℕ}
    (hQ : Convex ℝ Q) (hμ : 0 < μ) (hM : 0 ≤ M_f) (hψ_sc : StrongConvexOn Q 1 ψ)
    (hψ_diff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z)
    (hf : IsRelativelyStronglyConvexOn Q μ ψ f g)
    (hgrad_bd : ∀ k ∈ Finset.Icc 1 N, ‖g (x k)‖ ≤ M_f)
    (hxStar : xStar ∈ Q)
    (hx : IsMirrorDescentStep Q ψ g (exactStepSize μ) x)
    (hN : 1 ≤ N)
    (hmin : IsMinOn f Q xStar) :
    ‖weightedIterateAverage x N - xStar‖ ^ 2 ≤
      (4 * M_f ^ 2) / (μ ^ 2 * ((N : ℝ) + 1)) := by
  have hxHat_mem : weightedIterateAverage x N ∈ Q :=
    weightedIterateAverage_mem hQ hN (fun k hk ↦ hx.mem k (Finset.mem_Icc.mp hk).1)
  have hquad := half_mul_norm_sq_le_sub_of_isMinOn hQ hf hμ.le hψ_sc
    (hψ_diff xStar hxStar) hxStar hmin hxHat_mem
  have hrate := mirror_descent_strongly_convex_lipschitz_rate hQ hμ hM hψ_sc hψ_diff hf
    hgrad_bd hxStar hx hN
  have hmul : (μ / 2) * ‖weightedIterateAverage x N - xStar‖ ^ 2 ≤
      (2 * M_f ^ 2) / (μ * ((N : ℝ) + 1)) :=
    hquad.trans hrate
  have hdiv := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 2 / μ)
  have hlhs_eq : (2 / μ) * ((μ / 2) * ‖weightedIterateAverage x N - xStar‖ ^ 2) =
      ‖weightedIterateAverage x N - xStar‖ ^ 2 := by
    field_simp [hμ.ne']
  have hrhs_eq : (2 / μ) * ((2 * M_f ^ 2) / (μ * ((N : ℝ) + 1))) =
      (4 * M_f ^ 2) / (μ ^ 2 * ((N : ℝ) + 1)) := by
    field_simp [hμ.ne']
    ring
  linarith

/-- **Classical `O(1 / sqrt (N + 1))` Lipschitz iterate distance bound**
(Remark `\ref{remark_cov_variable}`, Eq. `\eqref{estimate_variable_old}`) for any constrained
minimizer `xStar ∈ Q` (`IsMinOn f Q xStar`):
`‖xHat_N - xStar‖ ≤ (2 * M_f) / (μ * sqrt (N + 1))`. -/
theorem mirror_descent_strongly_convex_lipschitz_iterate_bound
    {Q : Set E} {μ M_f : ℝ} {ψ f : E → ℝ}
    {g : E → StrongDual ℝ E} {x : ℕ → E} {xStar : E} {N : ℕ}
    (hQ : Convex ℝ Q) (hμ : 0 < μ) (hM : 0 ≤ M_f) (hψ_sc : StrongConvexOn Q 1 ψ)
    (hψ_diff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z)
    (hf : IsRelativelyStronglyConvexOn Q μ ψ f g)
    (hgrad_bd : ∀ k ∈ Finset.Icc 1 N, ‖g (x k)‖ ≤ M_f)
    (hxStar : xStar ∈ Q)
    (hx : IsMirrorDescentStep Q ψ g (exactStepSize μ) x)
    (hN : 1 ≤ N)
    (hmin : IsMinOn f Q xStar) :
    ‖weightedIterateAverage x N - xStar‖ ≤
      (2 * M_f) / (μ * Real.sqrt ((N : ℝ) + 1)) := by
  have hsq := mirror_descent_strongly_convex_lipschitz_iterate_sq_bound hQ hμ hM hψ_sc hψ_diff hf
    hgrad_bd hxStar hx hN hmin
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _)] at hsqrt
  have hrhs_eq : Real.sqrt ((4 * M_f ^ 2) / (μ ^ 2 * ((N : ℝ) + 1))) =
      (2 * M_f) / (μ * Real.sqrt ((N : ℝ) + 1)) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 4),
      Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq hM, Real.sqrt_sq hμ.le]
    have hfour : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
    rw [hfour]
  rwa [hrhs_eq] at hsqrt

/-- Global `M_f`-Lipschitz specialization of
`mirror_descent_strongly_convex_lipschitz_iterate_bound`. -/
theorem mirror_descent_strongly_convex_lipschitz_iterate_bound_of_global_lipschitz
    {Q : Set E} {μ M_f : ℝ} {ψ f : E → ℝ}
    {g : E → StrongDual ℝ E} {x : ℕ → E} {xStar : E} {N : ℕ}
    (hQ : Convex ℝ Q) (hμ : 0 < μ) (hM : 0 ≤ M_f) (hψ_sc : StrongConvexOn Q 1 ψ)
    (hψ_diff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z)
    (hf : IsRelativelyStronglyConvexOn Q μ ψ f g)
    (hsub_univ : IsSubgradientOn univ f g) (hlip_univ : IsLipschitzOn univ M_f f)
    (hxStar : xStar ∈ Q)
    (hx : IsMirrorDescentStep Q ψ g (exactStepSize μ) x)
    (hN : 1 ≤ N)
    (hmin : IsMinOn f Q xStar) :
    ‖weightedIterateAverage x N - xStar‖ ≤
      (2 * M_f) / (μ * Real.sqrt ((N : ℝ) + 1)) :=
  mirror_descent_strongly_convex_lipschitz_iterate_bound hQ hμ hM hψ_sc hψ_diff hf
    (fun k _ ↦ norm_subgradient_le_of_lipschitz hM hsub_univ hlip_univ (x k))
    hxStar hx hN hmin

/-- Interior-point `M_f`-Lipschitz specialization of
`mirror_descent_strongly_convex_lipschitz_iterate_bound` (`\eqref{estimate_variable_old}`). -/
theorem mirror_descent_strongly_convex_lipschitz_iterate_bound_of_mem_interior
    {Q : Set E} {μ M_f : ℝ} {ψ f : E → ℝ}
    {g : E → StrongDual ℝ E} {x : ℕ → E} {xStar : E} {N : ℕ}
    (hQ : Convex ℝ Q) (hμ : 0 < μ) (hM : 0 ≤ M_f) (hψ_sc : StrongConvexOn Q 1 ψ)
    (hψ_diff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z)
    (hf : IsRelativelyStronglyConvexOn Q μ ψ f g)
    (hlip : IsLipschitzOn Q M_f f)
    (hx_int : ∀ k ∈ Finset.Icc 1 N, x k ∈ interior Q)
    (hxStar : xStar ∈ Q)
    (hx : IsMirrorDescentStep Q ψ g (exactStepSize μ) x)
    (hN : 1 ≤ N)
    (hmin : IsMinOn f Q xStar) :
    ‖weightedIterateAverage x N - xStar‖ ≤
      (2 * M_f) / (μ * Real.sqrt ((N : ℝ) + 1)) :=
  mirror_descent_strongly_convex_lipschitz_iterate_bound hQ hμ hM hψ_sc hψ_diff hf
    (fun k hk ↦ norm_subgradient_le_of_lipschitz_of_mem_interior hM
      (hf.isSubgradientOn hμ.le hψ_sc hψ_diff) hlip (hx_int k hk))
    hxStar hx hN hmin

/-- Subset-of-interior `M_f`-Lipschitz specialization of
`mirror_descent_strongly_convex_lipschitz_iterate_bound` (`\eqref{estimate_variable_old}`). -/
theorem mirror_descent_strongly_convex_lipschitz_iterate_bound_of_subset_interior
    {Q U : Set E} {μ M_f : ℝ} {ψ f : E → ℝ}
    {g : E → StrongDual ℝ E} {x : ℕ → E} {xStar : E} {N : ℕ}
    (hQ : Convex ℝ Q) (hμ : 0 < μ) (hM : 0 ≤ M_f) (hψ_sc : StrongConvexOn Q 1 ψ)
    (hψ_diff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z)
    (hf : IsRelativelyStronglyConvexOn Q μ ψ f g)
    (hQU : Q ⊆ interior U) (hsub_U : IsSubgradientOn U f g) (hlip_U : IsLipschitzOn U M_f f)
    (hxStar : xStar ∈ Q)
    (hx : IsMirrorDescentStep Q ψ g (exactStepSize μ) x)
    (hN : 1 ≤ N)
    (hmin : IsMinOn f Q xStar) :
    ‖weightedIterateAverage x N - xStar‖ ≤
      (2 * M_f) / (μ * Real.sqrt ((N : ℝ) + 1)) :=
  mirror_descent_strongly_convex_lipschitz_iterate_bound hQ hμ hM hψ_sc hψ_diff hf
    (fun k hk ↦ norm_subgradient_le_of_lipschitzOn_of_subset_interior hM hQU hsub_U hlip_U
      (hx.mem k (Finset.mem_Icc.mp hk).1))
    hxStar hx hN hmin

end NormedSpace

end Papers.arxiv_2603_00014
