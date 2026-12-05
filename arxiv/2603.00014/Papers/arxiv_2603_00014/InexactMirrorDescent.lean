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

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lipschitz-Free Mirror Descent with Relative and Absolute Subgradient Inexactness

Formalizes Section 4 of Alkousa and Stonyakin (`arXiv:2603.00014v1`),
establishing convergence rates in function value and iterate distance for mirror descent with
step sizes `γ k = 4 / (μ * (k + 1))` under relative (`‖gtilde x - g x‖ ≤ α * ‖g x‖`, `α ∈ [0, 1)`)
and absolute (`‖gtilde x - g x‖ ≤ Δ`, `Δ ≥ 0`) subgradient inexactness without Lipschitz
continuity assumptions.

## Main declarations

- `Papers.arxiv_2603_00014.inexactStepSize`: diminishing step-size schedule
  `γ k = 4 / (μ * (k + 1))`.
- `Papers.arxiv_2603_00014.inexact_mirror_descent_one_step`,
  `Papers.arxiv_2603_00014.inexact_mirror_descent_general_rate`: one-step and weighted-average
  bounds under subgradient inexactness.
- `Papers.arxiv_2603_00014.mirror_descent_relative_inexact_rate`: convergence rate
  `\eqref{extime_relative_mirror_free}` under relative subgradient inexactness (Theorem 4.1(1)).
- `Papers.arxiv_2603_00014.mirror_descent_absolute_inexact_rate`: convergence rate
  `\eqref{extime_absol_mirror_free}` under absolute subgradient inexactness (Theorem 4.1(2)).
- `Papers.arxiv_2603_00014.mirror_descent_relative_inexact_iterate_sq_bound`,
  `Papers.arxiv_2603_00014.mirror_descent_relative_inexact_iterate_bound`: iterate distance
  bounds `\eqref{extime_var_relative}` under relative inexactness (Remark 4.2).
- `Papers.arxiv_2603_00014.mirror_descent_absolute_inexact_iterate_sq_bound`,
  `Papers.arxiv_2603_00014.mirror_descent_absolute_inexact_iterate_bound`: iterate distance
  bounds `\eqref{extime_var_absol}` under absolute inexactness (Remark 4.2).

## Source correspondence

- `main.tex` (`arXiv:2603.00014v1`):
  - Section 4, Eq. `\eqref{eq_squareww}` and proof lines 360–388:
    `inexact_mirror_descent_one_step`, `inexact_mirror_descent_general_rate`.
  - Section 4, Theorem `\ref{theo_free_mirror_strongly_inexact}` (1), Eq.
    `\eqref{extime_relative_mirror_free}`: `mirror_descent_relative_inexact_rate`.
  - Section 4, Theorem `\ref{theo_free_mirror_strongly_inexact}` (2), Eq.
    `\eqref{extime_absol_mirror_free}`: `mirror_descent_absolute_inexact_rate`.
  - Section 4, Remark (lines 409–430), Eqs. `\eqref{extime_var_relative}` and
    `\eqref{extime_var_absol}`: `mirror_descent_relative_inexact_iterate_sq_bound`,
    `mirror_descent_relative_inexact_iterate_bound`,
    `mirror_descent_absolute_inexact_iterate_sq_bound`,
    `mirror_descent_absolute_inexact_iterate_bound`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_00014

open Set Finset
open scoped BigOperators

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Step-size schedule `γ k = 4 / (μ * (k + 1))` used in inexact Lipschitz-free mirror descent. -/
noncomputable def inexactStepSize (μ : ℝ) (k : ℕ) : ℝ :=
  4 / (μ * ((k : ℝ) + 1))

/-- Definitional unfolding of `inexactStepSize`. -/
theorem inexactStepSize_def (μ : ℝ) (k : ℕ) :
    inexactStepSize μ k = 4 / (μ * ((k : ℝ) + 1)) := by
  rfl

/-- Positivity of `inexactStepSize μ k` when `0 < μ`. -/
theorem inexactStepSize_pos {μ : ℝ} (hμ : 0 < μ) (k : ℕ) :
    0 < inexactStepSize μ k := by
  rw [inexactStepSize_def]
  positivity

private lemma sqrt_add_le_sqrt_add_sqrt {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Real.sqrt (u + v) ≤ Real.sqrt u + Real.sqrt v := by
  have hsq : u + v ≤ (Real.sqrt u + Real.sqrt v) ^ 2 := by
    rw [add_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]
    have hnn : 0 ≤ 2 * Real.sqrt u * Real.sqrt v := by positivity
    linarith
  have hle := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (by positivity)] at hle

/-- One-step inequality for inexact mirror descent (proof of Theorem 4.1, line 368):
if `xNext ∈ Q` minimizes `bregmanProxObj ψ (gtilde xk) (1 / γ) xk` on `Q`, then
`f xk - f xStar` is at most `(γ / 2) * ‖gtilde xk‖ ^ 2 + (1 / γ - μ / 2) * V_ψ(xStar, xk)`
minus `(1 / γ) * V_ψ(xStar, xNext)` plus `‖gtilde xk - g xk‖ ^ 2 / μ`. -/
theorem inexact_mirror_descent_one_step {Q : Set E} {μ : ℝ} {ψ f : E → ℝ}
    {g gtilde : E → StrongDual ℝ E} (hμ : 0 < μ) (hψ_sc : StrongConvexOn Q 1 ψ)
    (hf : IsRelativelyStronglyConvexOn Q μ ψ f g)
    {γ : ℝ} (hγ : 0 < γ) {xk xNext xStar : E}
    (hxk : xk ∈ Q) (hxNext : xNext ∈ Q) (hxStar : xStar ∈ Q)
    (hmin : IsMinOn (Optimization.bregmanProxObj ψ (gtilde xk) (1 / γ) xk) Q xNext)
    (hdiff_next : DifferentiableAt ℝ ψ xNext) (hdiff_k : DifferentiableAt ℝ ψ xk) :
    f xk - f xStar ≤
      (γ / 2) * ‖gtilde xk‖ ^ 2 +
        (1 / γ - μ / 2) * bregmanDivergence ψ xStar xk -
        (1 / γ) * bregmanDivergence ψ xStar xNext +
        ‖gtilde xk - g xk‖ ^ 2 / μ := by
  have hstep := Optimization.bregman_prox_mirror_step_le hψ_sc zero_lt_one
    (one_div_pos.mpr hγ) hxNext hxk hxStar hmin hdiff_next hdiff_k
  have hnorm_term : ‖gtilde xk‖ ^ 2 / (2 * 1 * (1 / γ)) = (γ / 2) * ‖gtilde xk‖ ^ 2 := by
    field_simp [hγ.ne']
  have hone : gtilde xk (xk - xStar) ≤
      (γ / 2) * ‖gtilde xk‖ ^ 2 +
        (1 / γ) * (bregmanDivergence ψ xStar xk - bregmanDivergence ψ xStar xNext) := by
    linarith
  have hrel := (isRelativelyStronglyConvexOn_iff.mp hf) xk hxk xStar hxStar
  have hneg : g xk (xStar - xk) = -g xk (xk - xStar) := by
    rw [← map_neg]
    congr 1
    abel
  rw [hneg] at hrel
  have hsplit : g xk (xk - xStar) =
      gtilde xk (xk - xStar) + (g xk - gtilde xk) (xk - xStar) := by
    simp only [sub_apply]
    ring
  have hop : (g xk - gtilde xk) (xk - xStar) ≤ ‖gtilde xk - g xk‖ * ‖xk - xStar‖ := by
    calc
      (g xk - gtilde xk) (xk - xStar)
        ≤ |(g xk - gtilde xk) (xk - xStar)| := le_abs_self _
      _ = ‖(g xk - gtilde xk) (xk - xStar)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖g xk - gtilde xk‖ * ‖xk - xStar‖ := (g xk - gtilde xk).le_opNorm (xk - xStar)
      _ = ‖gtilde xk - g xk‖ * ‖xk - xStar‖ := by rw [norm_sub_rev]
  have hyoung : ‖gtilde xk - g xk‖ * ‖xk - xStar‖ ≤
      ‖gtilde xk - g xk‖ ^ 2 / μ + (μ / 4) * ‖xk - xStar‖ ^ 2 := by
    have hsq : 0 ≤ (2 * ‖gtilde xk - g xk‖ - μ * ‖xk - xStar‖) ^ 2 := sq_nonneg _
    rw [← mul_div_right_comm, div_add_div _ _ hμ.ne' (by norm_num : (4 : ℝ) ≠ 0),
      le_div_iff₀ (by positivity)]
    nlinarith
  have hbreg_quad := bregmanDivergence_ge_half_norm_sq hψ_sc hxStar hxk hdiff_k
  have hbreg_mul : (μ / 4) * ‖xk - xStar‖ ^ 2 ≤ (μ / 2) * bregmanDivergence ψ xStar xk := by
    have hm := mul_le_mul_of_nonneg_left hbreg_quad (by positivity : 0 ≤ μ / 2)
    linarith
  linarith

/-- Telescoping identity for the weighted Bregman differences in inexact mirror descent:
`∑ k ∈ Icc 1 N, (k * (k - 1) * v k - k * (k + 1) * v (k + 1)) = -N * (N + 1) * v (N + 1)`. -/
theorem sum_telescoping_bregman_inexact (v : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N,
        ((k : ℝ) * ((k : ℝ) - 1) * v k - (k : ℝ) * ((k : ℝ) + 1) * v (k + 1)) =
      -(N : ℝ) * ((N : ℝ) + 1) * v (N + 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih]
    push_cast
    ring

/-- **General inexact mirror descent rate** (proof of Theorem 4.1, line 387): for step sizes
`γ k = 4 / (μ * (k + 1))` and per-step dual-norm error bounds `‖gtilde (x k) - g (x k)‖ ≤ A k`,
`f (weightedIterateAverage x N) - f xStar` is at most
`(4 / (μ * N * (N + 1))) * ∑ k ∈ Icc 1 N, k * ‖gtilde (x k)‖ ^ 2 / (k + 1)` plus
`(2 / (μ * N * (N + 1))) * ∑ k ∈ Icc 1 N, k * (A k) ^ 2`. -/
theorem inexact_mirror_descent_general_rate {Q : Set E} {μ : ℝ} {ψ f : E → ℝ}
    {g gtilde : E → StrongDual ℝ E} {A : ℕ → ℝ} {x : ℕ → E} {xStar : E} {N : ℕ}
    (hQ : Convex ℝ Q) (hμ : 0 < μ) (hψ_sc : StrongConvexOn Q 1 ψ)
    (hψ_diff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z)
    (hf : IsRelativelyStronglyConvexOn Q μ ψ f g)
    (hxStar : xStar ∈ Q)
    (hx : IsMirrorDescentStep Q ψ gtilde (inexactStepSize μ) x)
    (herr : ∀ k ∈ Finset.Icc 1 N, ‖gtilde (x k) - g (x k)‖ ≤ A k)
    (hN : 1 ≤ N) :
    f (weightedIterateAverage x N) - f xStar ≤
      (4 / (μ * (N : ℝ) * ((N : ℝ) + 1))) *
        ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) * ‖gtilde (x k)‖ ^ 2) / ((k : ℝ) + 1) +
      (2 / (μ * (N : ℝ) * ((N : ℝ) + 1))) *
        ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * (A k) ^ 2 := by
  have hconv : ConvexOn ℝ Q f := hf.convexOn hQ hμ.le hψ_sc hψ_diff
  have hx_mem : ∀ k : ℕ, 1 ≤ k → x k ∈ Q := hx.mem
  have hstep_k : ∀ k ∈ Finset.Icc 1 N,
      2 * (k : ℝ) * (f (x k) - f xStar) ≤
        (4 / μ) * (((k : ℝ) * ‖gtilde (x k)‖ ^ 2) / ((k : ℝ) + 1)) +
        (μ / 2) * ((k : ℝ) * ((k : ℝ) - 1) * bregmanDivergence ψ xStar (x k) -
          (k : ℝ) * ((k : ℝ) + 1) * bregmanDivergence ψ xStar (x (k + 1))) +
        (2 / μ) * ((k : ℝ) * (A k) ^ 2) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hxk : x k ∈ Q := hx_mem k hk1
    have hxNext : x (k + 1) ∈ Q := hx.mem_succ hk1
    have hmin := hx.isMinOn hk1
    have hγ := inexactStepSize_pos hμ k
    have hone_raw := inexact_mirror_descent_one_step hμ hψ_sc hf hγ hxk hxNext hxStar hmin
      (hψ_diff (x (k + 1)) hxNext) (hψ_diff (x k) hxk)
    have herr_sq : ‖gtilde (x k) - g (x k)‖ ^ 2 / μ ≤ (A k) ^ 2 / μ := by
      have hsq : ‖gtilde (x k) - g (x k)‖ ^ 2 ≤ (A k) ^ 2 := by
        nlinarith [norm_nonneg (gtilde (x k) - g (x k)), herr k hk]
      exact div_le_div_of_nonneg_right hsq hμ.le
    have hone : f (x k) - f xStar ≤
        (inexactStepSize μ k / 2) * ‖gtilde (x k)‖ ^ 2 +
          (1 / inexactStepSize μ k - μ / 2) * bregmanDivergence ψ xStar (x k) -
          (1 / inexactStepSize μ k) * bregmanDivergence ψ xStar (x (k + 1)) +
          (A k) ^ 2 / μ := by
      linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmul := mul_le_mul_of_nonneg_left hone (by positivity : 0 ≤ 2 * (k : ℝ))
    have hγ_half : 2 * (k : ℝ) * (inexactStepSize μ k / 2) =
        (4 / μ) * ((k : ℝ) / ((k : ℝ) + 1)) := by
      rw [inexactStepSize_def]
      field_simp [hμ.ne']
    have hγ_sub : 2 * (k : ℝ) * (1 / inexactStepSize μ k - μ / 2) =
        (μ / 2) * ((k : ℝ) * ((k : ℝ) - 1)) := by
      rw [inexactStepSize_def]
      field_simp [hμ.ne']
      ring
    have hγ_inv : 2 * (k : ℝ) * (1 / inexactStepSize μ k) =
        (μ / 2) * ((k : ℝ) * ((k : ℝ) + 1)) := by
      rw [inexactStepSize_def]
      field_simp [hμ.ne']
      ring
    have hA_term : 2 * (k : ℝ) * ((A k) ^ 2 / μ) = (2 / μ) * ((k : ℝ) * (A k) ^ 2) := by
      ring
    calc
      2 * (k : ℝ) * (f (x k) - f xStar)
        ≤ 2 * (k : ℝ) * ((inexactStepSize μ k / 2) * ‖gtilde (x k)‖ ^ 2 +
            (1 / inexactStepSize μ k - μ / 2) * bregmanDivergence ψ xStar (x k) -
            (1 / inexactStepSize μ k) * bregmanDivergence ψ xStar (x (k + 1)) +
            (A k) ^ 2 / μ) := hmul
      _ = (2 * (k : ℝ) * (inexactStepSize μ k / 2)) * ‖gtilde (x k)‖ ^ 2 +
            ((2 * (k : ℝ) * (1 / inexactStepSize μ k - μ / 2)) *
              bregmanDivergence ψ xStar (x k) -
              (2 * (k : ℝ) * (1 / inexactStepSize μ k)) *
                bregmanDivergence ψ xStar (x (k + 1))) +
            2 * (k : ℝ) * ((A k) ^ 2 / μ) := by ring
      _ = (4 / μ) * (((k : ℝ) * ‖gtilde (x k)‖ ^ 2) / ((k : ℝ) + 1)) +
            (μ / 2) * ((k : ℝ) * ((k : ℝ) - 1) * bregmanDivergence ψ xStar (x k) -
              (k : ℝ) * ((k : ℝ) + 1) * bregmanDivergence ψ xStar (x (k + 1))) +
            (2 / μ) * ((k : ℝ) * (A k) ^ 2) := by
          rw [hγ_half, hγ_sub, hγ_inv, hA_term]
          ring
  have hsum := Finset.sum_le_sum hstep_k
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum,
    sum_telescoping_bregman_inexact (fun k ↦ bregmanDivergence ψ xStar (x k)) N] at hsum
  have hxN1 : x (N + 1) ∈ Q := hx_mem (N + 1) (by omega)
  have hbregN1_nn : 0 ≤ bregmanDivergence ψ xStar (x (N + 1)) := by
    have hq := Optimization.bregmanDivergence_ge_half_mul_norm_sq hψ_sc hxStar hxN1
      (hψ_diff (x (N + 1)) hxN1)
    have hnn : 0 ≤ (1 : ℝ) / 2 * ‖xStar - x (N + 1)‖ ^ 2 := by positivity
    exact hnn.trans hq
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdrop : (μ / 2) * (-(N : ℝ) * ((N : ℝ) + 1) * bregmanDivergence ψ xStar (x (N + 1))) ≤
      0 := by
    have hpos_part : 0 ≤ (μ / 2) * ((N : ℝ) * ((N : ℝ) + 1) *
        bregmanDivergence ψ xStar (x (N + 1))) := by
      positivity
    linarith
  have hsum_f : ∑ k ∈ Finset.Icc 1 N, 2 * (k : ℝ) * (f (x k) - f xStar) ≤
      (4 / μ) * ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) * ‖gtilde (x k)‖ ^ 2) / ((k : ℝ) + 1) +
      (2 / μ) * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * (A k) ^ 2 := by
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
  have hmul := mul_le_mul_of_nonneg_left hsum_f
    (by positivity : 0 ≤ (1 : ℝ) / ((N : ℝ) * ((N : ℝ) + 1)))
  have hlhs_eq : (1 / ((N : ℝ) * ((N : ℝ) + 1))) *
      (2 * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * f (x k) -
        (N : ℝ) * ((N : ℝ) + 1) * f xStar) =
      ((2 : ℝ) / ((N : ℝ) * ((N : ℝ) + 1))) *
        ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * f (x k) - f xStar := by
    field_simp [hden_pos.ne']
  have hrhs_eq : (1 / ((N : ℝ) * ((N : ℝ) + 1))) *
      ((4 / μ) * ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) * ‖gtilde (x k)‖ ^ 2) / ((k : ℝ) + 1) +
        (2 / μ) * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * (A k) ^ 2) =
      (4 / (μ * (N : ℝ) * ((N : ℝ) + 1))) *
        ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) * ‖gtilde (x k)‖ ^ 2) / ((k : ℝ) + 1) +
      (2 / (μ * (N : ℝ) * ((N : ℝ) + 1))) *
        ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * (A k) ^ 2 := by
    field_simp [hden_pos.ne', hμ.ne']
  linarith

/-- **Relative inexactness convergence rate** (Theorem `\ref{theo_free_mirror_strongly_inexact}`
(1), Eq. `\eqref{extime_relative_mirror_free}`): under relative subgradient inexactness with
parameter `α ∈ [0, 1)` and step sizes `γ k = 4 / (μ * (k + 1))`,
`f (weightedIterateAverage x N) - f xStar` is at most
`((4 * (1 + α) ^ 2) / (μ * N * (N + 1))) * ∑ k ∈ Icc 1 N, ‖g (x k)‖ ^ 2` plus
`((2 * α ^ 2) / (μ * N * (N + 1))) * ∑ k ∈ Icc 1 N, k * ‖g (x k)‖ ^ 2`. -/
theorem mirror_descent_relative_inexact_rate {Q : Set E} {μ α : ℝ} {ψ f : E → ℝ}
    {g gtilde : E → StrongDual ℝ E} {x : ℕ → E} {xStar : E} {N : ℕ}
    (hQ : Convex ℝ Q) (hμ : 0 < μ) (hψ_sc : StrongConvexOn Q 1 ψ)
    (hψ_diff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z)
    (hf : IsRelativelyStronglyConvexOn Q μ ψ f g)
    (hinexact : IsRelativelyInexactSubgradOn Q α g gtilde)
    (hxStar : xStar ∈ Q)
    (hx : IsMirrorDescentStep Q ψ gtilde (inexactStepSize μ) x)
    (hN : 1 ≤ N) :
    f (weightedIterateAverage x N) - f xStar ≤
      ((4 * (1 + α) ^ 2) / (μ * (N : ℝ) * ((N : ℝ) + 1))) *
        ∑ k ∈ Finset.Icc 1 N, ‖g (x k)‖ ^ 2 +
      ((2 * α ^ 2) / (μ * (N : ℝ) * ((N : ℝ) + 1))) *
        ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * ‖g (x k)‖ ^ 2 := by
  obtain ⟨hα, _, herr_rel⟩ := isRelativelyInexactSubgradOn_iff.mp hinexact
  have hgen := inexact_mirror_descent_general_rate hQ hμ hψ_sc hψ_diff hf hxStar hx
    (fun k hk ↦ herr_rel (x k) (hx.mem k (Finset.mem_Icc.mp hk).1)) hN
  have hterm1 : ∀ k ∈ Finset.Icc 1 N,
      ((k : ℝ) * ‖gtilde (x k)‖ ^ 2) / ((k : ℝ) + 1) ≤ (1 + α) ^ 2 * ‖g (x k)‖ ^ 2 := by
    intro k hk
    have hxk : x k ∈ Q := hx.mem k (Finset.mem_Icc.mp hk).1
    have hgn : ‖gtilde (x k)‖ ≤ (1 + α) * ‖g (x k)‖ := hinexact.norm_le hxk
    have hsq : ‖gtilde (x k)‖ ^ 2 ≤ (1 + α) ^ 2 * ‖g (x k)‖ ^ 2 := by
      nlinarith [norm_nonneg (gtilde (x k)), norm_nonneg (g (x k))]
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [div_le_iff₀ hk1_pos]
    nlinarith
  have hsum1 : ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) * ‖gtilde (x k)‖ ^ 2) / ((k : ℝ) + 1) ≤
      (1 + α) ^ 2 * ∑ k ∈ Finset.Icc 1 N, ‖g (x k)‖ ^ 2 := by
    calc
      ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) * ‖gtilde (x k)‖ ^ 2) / ((k : ℝ) + 1)
        ≤ ∑ k ∈ Finset.Icc 1 N, (1 + α) ^ 2 * ‖g (x k)‖ ^ 2 := Finset.sum_le_sum hterm1
      _ = (1 + α) ^ 2 * ∑ k ∈ Finset.Icc 1 N, ‖g (x k)‖ ^ 2 := by rw [← Finset.mul_sum]
  have hsum2 : ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * (α * ‖g (x k)‖) ^ 2 =
      α ^ 2 * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * ‖g (x k)‖ ^ 2 := by
    have hcongr : ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * (α * ‖g (x k)‖) ^ 2 =
        ∑ k ∈ Finset.Icc 1 N, α ^ 2 * ((k : ℝ) * ‖g (x k)‖ ^ 2) :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hcongr, ← Finset.mul_sum]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp4_nn : 0 ≤ 4 / (μ * (N : ℝ) * ((N : ℝ) + 1)) := by positivity
  have hm1 := mul_le_mul_of_nonneg_left hsum1 hp4_nn
  rw [hsum2] at hgen
  have heq1 : (4 / (μ * (N : ℝ) * ((N : ℝ) + 1))) *
      ((1 + α) ^ 2 * ∑ k ∈ Finset.Icc 1 N, ‖g (x k)‖ ^ 2) =
      ((4 * (1 + α) ^ 2) / (μ * (N : ℝ) * ((N : ℝ) + 1))) *
        ∑ k ∈ Finset.Icc 1 N, ‖g (x k)‖ ^ 2 := by
    ring
  have heq2 : (2 / (μ * (N : ℝ) * ((N : ℝ) + 1))) *
      (α ^ 2 * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * ‖g (x k)‖ ^ 2) =
      ((2 * α ^ 2) / (μ * (N : ℝ) * ((N : ℝ) + 1))) *
        ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * ‖g (x k)‖ ^ 2 := by
    ring
  linarith

/-- **Absolute inexactness convergence rate** (Theorem `\ref{theo_free_mirror_strongly_inexact}`
(2), Eq. `\eqref{extime_absol_mirror_free}`): under absolute subgradient inexactness with
parameter `Δ ≥ 0` and step sizes `γ k = 4 / (μ * (k + 1))`,
`f (weightedIterateAverage x N) - f xStar` is at most
`(4 / (μ * N * (N + 1))) * ∑ k ∈ Icc 1 N, (Δ + ‖g (x k)‖) ^ 2 + Δ ^ 2 / μ`. -/
theorem mirror_descent_absolute_inexact_rate {Q : Set E} {μ Δ : ℝ} {ψ f : E → ℝ}
    {g gtilde : E → StrongDual ℝ E} {x : ℕ → E} {xStar : E} {N : ℕ}
    (hQ : Convex ℝ Q) (hμ : 0 < μ) (hψ_sc : StrongConvexOn Q 1 ψ)
    (hψ_diff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z)
    (hf : IsRelativelyStronglyConvexOn Q μ ψ f g)
    (hinexact : IsAbsolutelyInexactSubgradOn Q Δ g gtilde)
    (hxStar : xStar ∈ Q)
    (hx : IsMirrorDescentStep Q ψ gtilde (inexactStepSize μ) x)
    (hN : 1 ≤ N) :
    f (weightedIterateAverage x N) - f xStar ≤
      (4 / (μ * (N : ℝ) * ((N : ℝ) + 1))) *
        ∑ k ∈ Finset.Icc 1 N, (Δ + ‖g (x k)‖) ^ 2 +
      Δ ^ 2 / μ := by
  obtain ⟨hΔ, herr_abs⟩ := isAbsolutelyInexactSubgradOn_iff.mp hinexact
  have hgen := inexact_mirror_descent_general_rate hQ hμ hψ_sc hψ_diff hf hxStar hx
    (fun k hk ↦ herr_abs (x k) (hx.mem k (Finset.mem_Icc.mp hk).1)) hN
  have hterm1 : ∀ k ∈ Finset.Icc 1 N,
      ((k : ℝ) * ‖gtilde (x k)‖ ^ 2) / ((k : ℝ) + 1) ≤ (Δ + ‖g (x k)‖) ^ 2 := by
    intro k hk
    have hxk : x k ∈ Q := hx.mem k (Finset.mem_Icc.mp hk).1
    have hgn : ‖gtilde (x k)‖ ≤ Δ + ‖g (x k)‖ := hinexact.norm_le hxk
    have hsq : ‖gtilde (x k)‖ ^ 2 ≤ (Δ + ‖g (x k)‖) ^ 2 := by
      nlinarith [norm_nonneg (gtilde (x k)), norm_nonneg (g (x k))]
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [div_le_iff₀ hk1_pos]
    nlinarith
  have hsum1 : ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) * ‖gtilde (x k)‖ ^ 2) / ((k : ℝ) + 1) ≤
      ∑ k ∈ Finset.Icc 1 N, (Δ + ‖g (x k)‖) ^ 2 :=
    Finset.sum_le_sum hterm1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : (0 : ℝ) < (N : ℝ) * ((N : ℝ) + 1) := by positivity
  have hsum2 : (2 / (μ * (N : ℝ) * ((N : ℝ) + 1))) *
      ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * Δ ^ 2 = Δ ^ 2 / μ := by
    rw [← Finset.sum_mul, sum_Icc_nat_cast]
    field_simp [hμ.ne', hden_pos.ne']
  have hp4_nn : 0 ≤ 4 / (μ * (N : ℝ) * ((N : ℝ) + 1)) := by positivity
  have hm1 := mul_le_mul_of_nonneg_left hsum1 hp4_nn
  linarith

/-- **Squared iterate distance bound under relative inexactness** for any constrained
minimizer `xStar ∈ Q` (`IsMinOn f Q xStar`) (Remark, line 412). -/
theorem mirror_descent_relative_inexact_iterate_sq_bound {Q : Set E} {μ α : ℝ} {ψ f : E → ℝ}
    {g gtilde : E → StrongDual ℝ E} {x : ℕ → E} {xStar : E} {N : ℕ}
    (hQ : Convex ℝ Q) (hμ : 0 < μ) (hψ_sc : StrongConvexOn Q 1 ψ)
    (hψ_diff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z)
    (hf : IsRelativelyStronglyConvexOn Q μ ψ f g)
    (hinexact : IsRelativelyInexactSubgradOn Q α g gtilde)
    (hxStar : xStar ∈ Q)
    (hx : IsMirrorDescentStep Q ψ gtilde (inexactStepSize μ) x)
    (hN : 1 ≤ N)
    (hmin : IsMinOn f Q xStar) :
    ‖weightedIterateAverage x N - xStar‖ ^ 2 ≤
      ((8 * (1 + α) ^ 2) / (μ ^ 2 * (N : ℝ) * ((N : ℝ) + 1))) *
        ∑ k ∈ Finset.Icc 1 N, ‖g (x k)‖ ^ 2 +
      ((4 * α ^ 2) / (μ ^ 2 * (N : ℝ) * ((N : ℝ) + 1))) *
        ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * ‖g (x k)‖ ^ 2 := by
  have hxHat_mem : weightedIterateAverage x N ∈ Q :=
    weightedIterateAverage_mem hQ hN (fun k hk ↦ hx.mem k (Finset.mem_Icc.mp hk).1)
  have hquad := half_mul_norm_sq_le_sub_of_isMinOn hQ hf hμ.le hψ_sc
    (hψ_diff xStar hxStar) hxStar hmin hxHat_mem
  have hrate := mirror_descent_relative_inexact_rate hQ hμ hψ_sc hψ_diff hf hinexact
    hxStar hx hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmul := mul_le_mul_of_nonneg_left (hquad.trans hrate) (by positivity : 0 ≤ 2 / μ)
  have hlhs_eq : (2 / μ) * ((μ / 2) * ‖weightedIterateAverage x N - xStar‖ ^ 2) =
      ‖weightedIterateAverage x N - xStar‖ ^ 2 := by
    field_simp [hμ.ne']
  have hrhs_eq : (2 / μ) *
      (((4 * (1 + α) ^ 2) / (μ * (N : ℝ) * ((N : ℝ) + 1))) *
        ∑ k ∈ Finset.Icc 1 N, ‖g (x k)‖ ^ 2 +
      ((2 * α ^ 2) / (μ * (N : ℝ) * ((N : ℝ) + 1))) *
        ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * ‖g (x k)‖ ^ 2) =
      ((8 * (1 + α) ^ 2) / (μ ^ 2 * (N : ℝ) * ((N : ℝ) + 1))) *
        ∑ k ∈ Finset.Icc 1 N, ‖g (x k)‖ ^ 2 +
      ((4 * α ^ 2) / (μ ^ 2 * (N : ℝ) * ((N : ℝ) + 1))) *
        ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * ‖g (x k)‖ ^ 2 := by
    field_simp [hμ.ne', hN_pos.ne']
    ring
  linarith

/-- **Iterate distance bound under relative inexactness** for any constrained minimizer
`xStar ∈ Q` (`IsMinOn f Q xStar`) (Remark, Eq. `\eqref{extime_var_relative}`, line 416). -/
theorem mirror_descent_relative_inexact_iterate_bound {Q : Set E} {μ α : ℝ} {ψ f : E → ℝ}
    {g gtilde : E → StrongDual ℝ E} {x : ℕ → E} {xStar : E} {N : ℕ}
    (hQ : Convex ℝ Q) (hμ : 0 < μ) (hψ_sc : StrongConvexOn Q 1 ψ)
    (hψ_diff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z)
    (hf : IsRelativelyStronglyConvexOn Q μ ψ f g)
    (hinexact : IsRelativelyInexactSubgradOn Q α g gtilde)
    (hxStar : xStar ∈ Q)
    (hx : IsMirrorDescentStep Q ψ gtilde (inexactStepSize μ) x)
    (hN : 1 ≤ N)
    (hmin : IsMinOn f Q xStar) :
    ‖weightedIterateAverage x N - xStar‖ ≤
      ((2 * Real.sqrt 2 * (1 + α)) / (μ * Real.sqrt ((N : ℝ) * ((N : ℝ) + 1)))) *
        Real.sqrt (∑ k ∈ Finset.Icc 1 N, ‖g (x k)‖ ^ 2) +
      ((2 * α) / (μ * Real.sqrt ((N : ℝ) * ((N : ℝ) + 1)))) *
        Real.sqrt (∑ k ∈ Finset.Icc 1 N, (k : ℝ) * ‖g (x k)‖ ^ 2) := by
  have hsq := mirror_descent_relative_inexact_iterate_sq_bound hQ hμ hψ_sc hψ_diff hf hinexact
    hxStar hx hN hmin
  have hα : 0 ≤ α := (isRelativelyInexactSubgradOn_iff.mp hinexact).1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_nn : 0 ≤ (N : ℝ) * ((N : ℝ) + 1) := by positivity
  have hs1_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 N, ‖g (x k)‖ ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  have hs2_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * ‖g (x k)‖ ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ by positivity
  have hterm1_nn : 0 ≤ ((8 * (1 + α) ^ 2) / (μ ^ 2 * (N : ℝ) * ((N : ℝ) + 1))) *
      ∑ k ∈ Finset.Icc 1 N, ‖g (x k)‖ ^ 2 := by positivity
  have hterm2_nn : 0 ≤ ((4 * α ^ 2) / (μ ^ 2 * (N : ℝ) * ((N : ℝ) + 1))) *
      ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * ‖g (x k)‖ ^ 2 := by positivity
  have hsqrt := (Real.sqrt_le_sqrt hsq).trans (sqrt_add_le_sqrt_add_sqrt hterm1_nn hterm2_nn)
  rw [Real.sqrt_sq (norm_nonneg _)] at hsqrt
  have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  have hs_t1 : Real.sqrt (((8 * (1 + α) ^ 2) / (μ ^ 2 * (N : ℝ) * ((N : ℝ) + 1))) *
      ∑ k ∈ Finset.Icc 1 N, ‖g (x k)‖ ^ 2) =
      ((2 * Real.sqrt 2 * (1 + α)) / (μ * Real.sqrt ((N : ℝ) * ((N : ℝ) + 1)))) *
        Real.sqrt (∑ k ∈ Finset.Icc 1 N, ‖g (x k)‖ ^ 2) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith), h8,
      mul_assoc (μ ^ 2), Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq hμ.le]
  have hs_t2 : Real.sqrt (((4 * α ^ 2) / (μ ^ 2 * (N : ℝ) * ((N : ℝ) + 1))) *
      ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * ‖g (x k)‖ ^ 2) =
      ((2 * α) / (μ * Real.sqrt ((N : ℝ) * ((N : ℝ) + 1)))) *
        Real.sqrt (∑ k ∈ Finset.Icc 1 N, (k : ℝ) * ‖g (x k)‖ ^ 2) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_sq hα, h4,
      mul_assoc (μ ^ 2), Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq hμ.le]
  rwa [hs_t1, hs_t2] at hsqrt

/-- **Squared iterate distance bound under absolute inexactness** for any constrained
minimizer `xStar ∈ Q` (`IsMinOn f Q xStar`) (Remark, line 424). -/
theorem mirror_descent_absolute_inexact_iterate_sq_bound {Q : Set E} {μ Δ : ℝ} {ψ f : E → ℝ}
    {g gtilde : E → StrongDual ℝ E} {x : ℕ → E} {xStar : E} {N : ℕ}
    (hQ : Convex ℝ Q) (hμ : 0 < μ) (hψ_sc : StrongConvexOn Q 1 ψ)
    (hψ_diff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z)
    (hf : IsRelativelyStronglyConvexOn Q μ ψ f g)
    (hinexact : IsAbsolutelyInexactSubgradOn Q Δ g gtilde)
    (hxStar : xStar ∈ Q)
    (hx : IsMirrorDescentStep Q ψ gtilde (inexactStepSize μ) x)
    (hN : 1 ≤ N)
    (hmin : IsMinOn f Q xStar) :
    ‖weightedIterateAverage x N - xStar‖ ^ 2 ≤
      (8 / (μ ^ 2 * (N : ℝ) * ((N : ℝ) + 1))) *
        ∑ k ∈ Finset.Icc 1 N, (Δ + ‖g (x k)‖) ^ 2 +
      (2 * Δ ^ 2) / μ ^ 2 := by
  have hxHat_mem : weightedIterateAverage x N ∈ Q :=
    weightedIterateAverage_mem hQ hN (fun k hk ↦ hx.mem k (Finset.mem_Icc.mp hk).1)
  have hquad := half_mul_norm_sq_le_sub_of_isMinOn hQ hf hμ.le hψ_sc
    (hψ_diff xStar hxStar) hxStar hmin hxHat_mem
  have hrate := mirror_descent_absolute_inexact_rate hQ hμ hψ_sc hψ_diff hf hinexact
    hxStar hx hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmul := mul_le_mul_of_nonneg_left (hquad.trans hrate) (by positivity : 0 ≤ 2 / μ)
  have hlhs_eq : (2 / μ) * ((μ / 2) * ‖weightedIterateAverage x N - xStar‖ ^ 2) =
      ‖weightedIterateAverage x N - xStar‖ ^ 2 := by
    field_simp [hμ.ne']
  have hrhs_eq : (2 / μ) *
      ((4 / (μ * (N : ℝ) * ((N : ℝ) + 1))) *
        ∑ k ∈ Finset.Icc 1 N, (Δ + ‖g (x k)‖) ^ 2 +
      Δ ^ 2 / μ) =
      (8 / (μ ^ 2 * (N : ℝ) * ((N : ℝ) + 1))) *
        ∑ k ∈ Finset.Icc 1 N, (Δ + ‖g (x k)‖) ^ 2 +
      (2 * Δ ^ 2) / μ ^ 2 := by
    field_simp [hμ.ne', hN_pos.ne']
    ring
  linarith

/-- **Iterate distance bound under absolute inexactness** for any constrained minimizer
`xStar ∈ Q` (`IsMinOn f Q xStar`) (Remark, Eq. `\eqref{extime_var_absol}`, line 428). -/
theorem mirror_descent_absolute_inexact_iterate_bound {Q : Set E} {μ Δ : ℝ} {ψ f : E → ℝ}
    {g gtilde : E → StrongDual ℝ E} {x : ℕ → E} {xStar : E} {N : ℕ}
    (hQ : Convex ℝ Q) (hμ : 0 < μ) (hψ_sc : StrongConvexOn Q 1 ψ)
    (hψ_diff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z)
    (hf : IsRelativelyStronglyConvexOn Q μ ψ f g)
    (hinexact : IsAbsolutelyInexactSubgradOn Q Δ g gtilde)
    (hxStar : xStar ∈ Q)
    (hx : IsMirrorDescentStep Q ψ gtilde (inexactStepSize μ) x)
    (hN : 1 ≤ N)
    (hmin : IsMinOn f Q xStar) :
    ‖weightedIterateAverage x N - xStar‖ ≤
      ((2 * Real.sqrt 2) / (μ * Real.sqrt ((N : ℝ) * ((N : ℝ) + 1)))) *
        Real.sqrt (∑ k ∈ Finset.Icc 1 N, (Δ + ‖g (x k)‖) ^ 2) +
      (Real.sqrt 2 * Δ) / μ := by
  have hsq := mirror_descent_absolute_inexact_iterate_sq_bound hQ hμ hψ_sc hψ_diff hf hinexact
    hxStar hx hN hmin
  have hΔ : 0 ≤ Δ := (isAbsolutelyInexactSubgradOn_iff.mp hinexact).1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_nn : 0 ≤ (N : ℝ) * ((N : ℝ) + 1) := by positivity
  have hs_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 N, (Δ + ‖g (x k)‖) ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  have hterm1_nn : 0 ≤ (8 / (μ ^ 2 * (N : ℝ) * ((N : ℝ) + 1))) *
      ∑ k ∈ Finset.Icc 1 N, (Δ + ‖g (x k)‖) ^ 2 := by positivity
  have hterm2_nn : 0 ≤ (2 * Δ ^ 2) / μ ^ 2 := by positivity
  have hsqrt := (Real.sqrt_le_sqrt hsq).trans (sqrt_add_le_sqrt_add_sqrt hterm1_nn hterm2_nn)
  rw [Real.sqrt_sq (norm_nonneg _)] at hsqrt
  have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
  have hs_t1 : Real.sqrt ((8 / (μ ^ 2 * (N : ℝ) * ((N : ℝ) + 1))) *
      ∑ k ∈ Finset.Icc 1 N, (Δ + ‖g (x k)‖) ^ 2) =
      ((2 * Real.sqrt 2) / (μ * Real.sqrt ((N : ℝ) * ((N : ℝ) + 1)))) *
        Real.sqrt (∑ k ∈ Finset.Icc 1 N, (Δ + ‖g (x k)‖) ^ 2) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity),
      h8, mul_assoc (μ ^ 2), Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq hμ.le]
  have hs_t2 : Real.sqrt ((2 * Δ ^ 2) / μ ^ 2) = (Real.sqrt 2 * Δ) / μ := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq hΔ, Real.sqrt_sq hμ.le]
  rwa [hs_t1, hs_t2] at hsqrt

end NormedSpace

end Papers.arxiv_2603_00014
