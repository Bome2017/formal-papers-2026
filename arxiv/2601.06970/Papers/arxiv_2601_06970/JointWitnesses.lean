/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose de Brito, Felipe Lara, Tran Van Thang,
   "Splitting Proximal Point Algorithms for the Sum of Prox-Convex Functions", arXiv:2601.06970,
   https://arxiv.org/abs/2601.06970. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2601_06970/README.md.
-/

public import Papers.arxiv_2601_06970.StochasticMethod

import PaperLib.Optimization.VariationalAnalysis.ProxConvex.Criteria
import PaperLib.Probability.StochasticApproximation.StepSize
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Joint Nonconvex Annulus Convergence Witnesses (`arXiv:2601.06970`)

This module provides a joint intended-domain non-vacuity witness for the deterministic
permuted-order splitting method (Theorem 3.1) and the stochastic random-order splitting method
(Theorem 3.3) of José de Brito, Felipe Lara, and Tran Van Thang, *Splitting Proximal Point
Algorithms for the Sum of Prox-Convex Functions* (`arXiv:2601.06970`), on the genuinely nonconvex
closed annulus `K := {x : EuclideanSpace ℝ (Fin 2) | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2}` with Robbins–Monro
step sizes `β k = 1 / (k + 1)`, witnessing global minimality for both `sumObj` and `realSumObj`.

## Main declarations

- `Papers.arxiv_2601_06970.annulus_permuted_and_stochastic_converge`
-/

public section

namespace Papers.arxiv_2601_06970

open Filter Finset MeasureTheory Metric Set Topology VariationalAnalysis
  PaperLib.VariationalAnalysis
open scoped ENNReal NNReal InnerProductSpace

/-- **Joint intended-domain non-vacuity witness for Theorems 3.1 and 3.3**:
on the genuinely nonconvex closed annulus `K := {x : EuclideanSpace ℝ (Fin 2) | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2}`,
with `N = 2` components `f₀(x) = ‖x‖^2` and `f₁(x) = 2 * ‖x‖^2`, stepsizes `β_k = 1 / (k + 1)`,
and initial point `x₀ = (2, 0) ∈ K`, all hypotheses of Theorem 3.1 and Theorem 3.3 hold
simultaneously, yielding convergence of any permuted-order Method 1 sequence and almost-sure
convergence of Method 2 iterates to a global minimizer of both `sumObj f` and `realSumObj f`
on `K`. -/
theorem annulus_permuted_and_stochastic_converge (π : ℕ → Equiv.Perm (Fin 2)) :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := {x | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2}
    let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → EReal :=
      ![fun x ↦ ((‖x‖ ^ 2 : ℝ) : EReal), fun x ↦ ((2 * ‖x‖ ^ 2 : ℝ) : EReal)]
    let β : ℕ → ℝ≥0 := fun k ↦ ⟨1 / ((k : ℝ) + 1), by positivity⟩
    let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 2
    ¬ Convex ℝ K ∧
      (∃ x_star ∈ K, IsMinOn (sumObj f) K x_star ∧ IsMinOn (realSumObj f) K x_star ∧
        Tendsto (permutedOrbit f K β π x₀) atTop (𝓝 x_star)) ∧
      (∀ᵐ ω ∂bernoulliSeqMeasure 2,
        ∃ x_star ∈ K, IsMinOn (sumObj f) K x_star ∧ IsMinOn (realSumObj f) K x_star ∧
          Tendsto (fun k ↦ stochasticOrbit f K β x₀ k ω) atTop (𝓝 x_star)) := by
  let K : Set (EuclideanSpace ℝ (Fin 2)) := {x | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2}
  let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → EReal :=
    ![fun x ↦ ((‖x‖ ^ 2 : ℝ) : EReal), fun x ↦ ((2 * ‖x‖ ^ 2 : ℝ) : EReal)]
  let β : ℕ → ℝ≥0 := fun k ↦ ⟨1 / ((k : ℝ) + 1), by positivity⟩
  let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 2
  have hnot_conv : ¬ Convex ℝ K :=
    not_convex_annulus (H := EuclideanSpace ℝ (Fin 2)) one_pos (by norm_num : (1 : ℝ) ≤ 2)
  have hx₀K : x₀ ∈ K := by
    have hn : ‖x₀‖ = 2 := by simp [x₀]
    exact ⟨by linarith, by linarith⟩
  have hK_closed : IsClosed K :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hβ_pos : ∀ k, 0 < β k := fun k ↦
    NNReal.coe_pos.mp (by change (0 : ℝ) < 1 / ((k : ℝ) + 1); positivity)
  have hpc : ∀ k : ℕ, ∀ i : Fin 2, IsProxConvexAtOn 1 (β k) (f i) K K := fun k i ↦ by
    fin_cases i
    · simpa [f, K] using isProxConvexAtOn_one_norm_sq_annulus (H := EuclideanSpace ℝ (Fin 2))
        (r₁ := 1) (r₂ := 2) zero_le_one (hβ_pos k) ⟨x₀, hx₀K⟩
    · simpa [f, K] using isProxConvexAtOn_one_norm_sq_annulus (H := EuclideanSpace ℝ (Fin 2))
        (r₁ := 1) (r₂ := 2) (by norm_num : (0 : ℝ) ≤ 2) (hβ_pos k) ⟨x₀, hx₀K⟩
  have hbot : ∀ i y, f i y ≠ ⊥ := fun i y ↦ by fin_cases i <;> exact EReal.coe_ne_bot _
  have htop : ∀ i, ∀ y ∈ K, f i y ≠ ⊤ := fun i y _ ↦ by fin_cases i <;> exact EReal.coe_ne_top _
  have hlip : ∀ i : Fin 2, ∀ u ∈ K, ∀ v ∈ K,
      |(f i u).toReal - (f i v).toReal| ≤ 8 * ‖u - v‖ := fun i u hu v hv ↦ by
    have hnorm_diff : |‖u‖ ^ 2 - ‖v‖ ^ 2| ≤ 4 * ‖u - v‖ := by
      have hid : ‖u‖ ^ 2 - ‖v‖ ^ 2 = (‖u‖ - ‖v‖) * (‖u‖ + ‖v‖) := by ring
      rw [hid, abs_mul]
      have h1 : |‖u‖ - ‖v‖| ≤ ‖u - v‖ := abs_norm_sub_norm_le u v
      have h2 : |‖u‖ + ‖v‖| ≤ 4 := by
        rw [abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        linarith [hu.2, hv.2]
      exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _) |>.trans (by linarith)
    fin_cases i
    · change |((‖u‖ ^ 2 : ℝ) : EReal).toReal - ((‖v‖ ^ 2 : ℝ) : EReal).toReal| ≤ 8 * ‖u - v‖
      rw [EReal.toReal_coe, EReal.toReal_coe]
      linarith [norm_nonneg (u - v)]
    · change |((2 * ‖u‖ ^ 2 : ℝ) : EReal).toReal - ((2 * ‖v‖ ^ 2 : ℝ) : EReal).toReal| ≤
        8 * ‖u - v‖
      rw [EReal.toReal_coe, EReal.toReal_coe, ← mul_sub, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
  have hrm := ProbabilityTheory.isRobbinsMonroStepSize_one_div_succ
  have hβ_pt : ∀ k : ℕ, (β k : ℝ) = 1 / ((k : ℝ) + 1) := fun _ ↦ rfl
  have hβ_nsum : ¬ Summable (fun k ↦ (β k : ℝ)) := by
    simp_rw [hβ_pt]
    exact hrm.not_summable
  have hβ_sq : Summable (fun k ↦ (β k : ℝ) ^ 2) := by
    simp_rw [hβ_pt]
    exact hrm.summable_sq
  have hmin : ∃ x_star ∈ K, IsMinOn (realSumObj f) K x_star := by
    let x_star : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have hns : ‖x_star‖ = 1 := by simp [x_star]
    refine ⟨x_star, ⟨by linarith, by linarith⟩, ?_⟩
    rw [isMinOn_iff]
    intro y hyK
    simp only [realSumObj_apply, Fin.sum_univ_two, f, Matrix.cons_val_zero, Matrix.cons_val_one,
      EReal.toReal_coe, hns, one_pow, mul_one]
    nlinarith [hyK.1]
  have hdom : ∀ i, ∃ y₀ ∈ K, f i y₀ ≠ ⊤ := fun i ↦ ⟨x₀, hx₀K, htop i x₀ hx₀K⟩
  obtain ⟨x_perm, hx_permK, hx_perm_min, hx_perm_conv⟩ :=
    (permutedOrbit_isPermutedOrbit π hx₀K hpc hbot hdom).tendsto_isMinOn
      hK_closed hpc hbot htop (by norm_num) hlip hβ_nsum hβ_sq hmin
  have hx_perm_sum : IsMinOn (sumObj f) K x_perm :=
    (isMinOn_sumObj_iff_isMinOn_realSumObj (fun i y _ ↦ hbot i y) htop hx_permK).mpr hx_perm_min
  have hstoch_raw := stochasticOrbit_ae_tendsto_isMinOn hx₀K hK_closed hpc hbot htop
    (by norm_num) hlip hβ_nsum hβ_sq hmin
  have hstoch : ∀ᵐ ω ∂bernoulliSeqMeasure 2,
      ∃ x_star ∈ K, IsMinOn (sumObj f) K x_star ∧ IsMinOn (realSumObj f) K x_star ∧
        Tendsto (fun k ↦ stochasticOrbit f K β x₀ k ω) atTop (𝓝 x_star) := by
    filter_upwards [hstoch_raw] with ω ⟨x_s, hx_sK, hx_s_min, hx_s_conv⟩
    have hx_s_sum : IsMinOn (sumObj f) K x_s :=
      (isMinOn_sumObj_iff_isMinOn_realSumObj (fun i y _ ↦ hbot i y) htop hx_sK).mpr hx_s_min
    exact ⟨x_s, hx_sK, hx_s_sum, hx_s_min, hx_s_conv⟩
  exact ⟨hnot_conv, ⟨x_perm, hx_permK, hx_perm_sum, hx_perm_min, hx_perm_conv⟩, hstoch⟩

end Papers.arxiv_2601_06970
