module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Sirotenko, "On the Universality of
   Simple Trust-Region Algorithms", arXiv:2607.19647, https://arxiv.org/abs/2607.19647. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.ConvergenceRate
public import Papers.arxiv_2607_19647.AbstractConvex

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Analysis of the Basic Inexact Trust-Region Method (`arXiv:2607.19647`, Section 4)

Global nonconvex first-order complexity, universal convex function-gap complexity, and fast local
Newton-rate convergence for the classical ratio-test trust-region method (`ϑ = 0`) with fractional
optimal-model decrease subproblem solves.

## Main declarations

- **Nonconvex complexity**: `kTRNcvx`, `kTRNcvx_def`, `norm_gradient_kTRNcvx_le`,
  `tr_nonconvex_complexity`.
- **Universal convex complexity**: `constBetaTau`, `constBetaTau_def`, `constBetaTau_pos`,
  `constBetaTau_le_constBeta`, `small_radi_accepted_ver1`, `tr_convex_complexity_explicit`,
  `tr_convex_complexity`, `tendsto_functionGap_zero_basic`.
- **Fast local convergence**: `tr_local_fast_convergence_merely_c2`, `tr_local_fast_convergence`,
  `tr_local_fast_convergence_nonterminating`, `tr_fast_convergence_strong_convex`.

## Source correspondence

Clemens Sirotenko, *"On the Universality of Simple Trust-Region Algorithms"*, `arXiv:2607.19647`
(`arxiv_submission1.tex`, Section 4, lines 1452–1780):
- `\label{sec:tr_complexity}`,
  `\label{thm:tr-nonconvex-complexity}`: `kTRNcvx`, `norm_gradient_kTRNcvx_le`,
  `tr_nonconvex_complexity`.
- `\label{sec:tr_convex_complexity_basic}`,
  `\label{lem:small_radi_accepted_ver1}`: `constBetaTau`, `small_radi_accepted_ver1`.
- `\label{thm:tr_convex_complexity}`: `tr_convex_complexity_explicit`, `tr_convex_complexity`,
  `tendsto_functionGap_zero_basic`.
- `\label{thm:tr_local_fast_convergence}` and merely-`C^2` remark (L1751–1753):
  `tr_local_fast_convergence_merely_c2`, `tr_local_fast_convergence`,
  `tr_local_fast_convergence_nonterminating`.
- Strong-convexity fast convergence corollary (L1755–1765):
  `tr_fast_convergence_strong_convex`.

## Formalization Notes

None.
-/

public section

open Filter Optimization PaperLib.Optimization.FirstOrder Set
open scoped Gradient InnerProductSpace Topology

namespace Papers.arxiv_2607_19647

section NonconvexComplexity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- First iteration index `sInf { k : ℕ | ‖gradient f (x k)‖ ≤ ε }` at which the gradient norm
along `x` reaches tolerance `ε`. -/
noncomputable def kTRNcvx (f : H → ℝ) (x : ℕ → H) (ε : ℝ) : ℕ :=
  sInf { k : ℕ | ‖gradient f (x k)‖ ≤ ε }

theorem kTRNcvx_def (f : H → ℝ) (x : ℕ → H) (ε : ℝ) :
    kTRNcvx f x ε = sInf { k : ℕ | ‖gradient f (x k)‖ ≤ ε } := by rfl

/-- When `{ k : ℕ | ‖gradient f (x k)‖ ≤ ε }` is nonempty, `kTRNcvx f x ε` attains
`‖gradient f (x k)‖ ≤ ε`. -/
theorem norm_gradient_kTRNcvx_le (f : H → ℝ) (x : ℕ → H) {ε : ℝ}
    (hne : { k : ℕ | ‖gradient f (x k)‖ ≤ ε }.Nonempty) :
    ‖gradient f (x (kTRNcvx f x ε))‖ ≤ ε :=
  Nat.sInf_mem hne

private lemma abs_sub_trModel_le_of_boundedHessian {f : H → ℝ}
    (hC2 : ContDiff ℝ 2 f) (hbdd : BoundedHessian f) (y p : H) :
    |f (y + p) - trModel f y p| ≤ (hessianSupBound f + 1) * ‖p‖ ^ 2 := by
  set M := hessianSupBound f
  have hlin := (hasLipschitzGrad_of_boundedHessian hC2 hbdd).abs_sub_sub_inner_le y (y + p)
  rw [add_sub_cancel_left] at hlin
  have hH_le := norm_gradHessian_le_hessianSupBound hbdd y
  have hquad : |⟪p, gradHessian f y p⟫_ℝ| ≤ M * ‖p‖ ^ 2 :=
    ((abs_real_inner_le_norm p _).trans
      (mul_le_mul_of_nonneg_left ((gradHessian f y).le_opNorm p) (norm_nonneg p))).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hH_le (norm_nonneg p))
        (norm_nonneg p)).trans_eq (by ring))
  rw [show f (y + p) - trModel f y p =
      (f (y + p) - f y - ⟪gradient f y, p⟫_ℝ) - (1 / 2 : ℝ) * ⟪p, gradHessian f y p⟫_ℝ by
    rw [trModel_eq]; ring]
  have htr := abs_sub (f (y + p) - f y - ⟪gradient f y, p⟫_ℝ)
    ((1 / 2 : ℝ) * ⟪p, gradHessian f y p⟫_ℝ)
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at htr
  nlinarith [sq_nonneg ‖p‖]

private lemma basic_predDecrease_ge {f : H → ℝ} {η₁ η₂ γ₁ γ₂ γ₃ τBar M : ℝ}
    {x s : ℕ → H} {Δ τ : ℕ → ℝ}
    (htraj : IsBasicTRTrajectory f η₁ η₂ γ₁ γ₂ γ₃ τBar x s Δ τ) {k : ℕ}
    (hM_nn : 0 ≤ M) (hHk : ‖gradHessian f (x k)‖ ≤ M) (hg : gradient f (x k) ≠ 0) :
    (1 / (2 * (1 + τBar))) * ‖gradient f (x k)‖ *
        min (‖gradient f (x k)‖ / (1 + M)) (Δ k) ≤
      predDecrease f (x k) (s k) := by
  have hτBar_pos : 0 < 1 + τBar := by linarith [htraj.τBar_pos]
  obtain ⟨sStar, hmin, hfrac⟩ := htraj.subproblem_inexact k hg
  have hmin_le : min (‖gradient f (x k)‖ / (1 + M)) (Δ k) ≤
      min (‖gradient f (x k)‖ / (1 + ‖gradHessian f (x k)‖)) (Δ k) :=
    min_le_min_right _ (div_le_div_of_nonneg_left (norm_nonneg _)
      (by linarith [norm_nonneg (gradHessian f (x k))]) (by linarith))
  have hpStar_ge : (1 / 2 : ℝ) * ‖gradient f (x k)‖ *
      min (‖gradient f (x k)‖ / (1 + M)) (Δ k) ≤ predDecrease f (x k) sStar :=
    (mul_le_mul_of_nonneg_left hmin_le (by positivity)).trans
      (predDecrease_min_ge_cauchy (htraj.framework.delta_pos k).le hmin)
  have hpStar_nn : 0 ≤ predDecrease f (x k) sStar :=
    (mul_nonneg (by positivity)
      (le_min (by positivity) (htraj.framework.delta_pos k).le)).trans hpStar_ge
  have hfac_le : 1 / (1 + τBar) ≤ 1 / (1 + τ k) :=
    one_div_le_one_div_of_le (by linarith [htraj.tau_nonneg k hg])
      (by linarith [htraj.tau_lt k hg])
  have heq : (1 / (2 * (1 + τBar))) * ‖gradient f (x k)‖ *
      min (‖gradient f (x k)‖ / (1 + M)) (Δ k) =
      (1 / (1 + τBar)) * ((1 / 2 : ℝ) * ‖gradient f (x k)‖ *
        min (‖gradient f (x k)‖ / (1 + M)) (Δ k)) := by field_simp [hτBar_pos.ne']
  exact (heq.trans_le (mul_le_mul_of_nonneg_left hpStar_ge (by positivity))).trans
    ((mul_le_mul_of_nonneg_right hfac_le hpStar_nn).trans hfrac)

private lemma basic_very_succ_of_le_grad {f : H → ℝ}
    {η₁ η₂ γ₁ γ₂ γ₃ τBar : ℝ} {x s : ℕ → H} {Δ τ : ℕ → ℝ}
    (hC2 : ContDiff ℝ 2 f) (hbdd : BoundedHessian f)
    (htraj : IsBasicTRTrajectory f η₁ η₂ γ₁ γ₂ γ₃ τBar x s Δ τ) {k : ℕ}
    (hg : gradient f (x k) ≠ 0)
    (hΔ_le : Δ k ≤ min (1 / (1 + hessianSupBound f))
      ((1 - η₂) / (2 * (1 + τBar) * (hessianSupBound f + 1))) * ‖gradient f (x k)‖) :
    η₂ ≤ acceptRatio f 0 (x k) (s k) := by
  set M := hessianSupBound f
  have hM_nn : 0 ≤ M := hessianSupBound_nonneg hbdd
  have hτBar_pos : 0 < 1 + τBar := by linarith [htraj.τBar_pos]
  have hg_pos : 0 < ‖gradient f (x k)‖ := norm_pos_iff.mpr hg
  have hΔ_pos : 0 < Δ k := htraj.framework.delta_pos k
  have hΔ_div : Δ k ≤ ‖gradient f (x k)‖ / (1 + M) :=
    (hΔ_le.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hg_pos.le)).trans_eq
      (one_div_mul_eq_div _ _)
  have hp_ge := basic_predDecrease_ge htraj hM_nn
    (norm_gradHessian_le_hessianSupBound hbdd (x k)) hg
  rw [min_eq_right hΔ_div] at hp_ge
  have hp_pos : 0 < predDecrease f (x k) (s k) := lt_of_lt_of_le (by positivity) hp_ge
  have hrem : |f (x k + s k) - trModel f (x k) (s k)| ≤ (M + 1) * (Δ k) ^ 2 :=
    (abs_sub_trModel_le_of_boundedHessian hC2 hbdd (x k) (s k)).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (htraj.framework.step_feasible k) 2) (by linarith))
  have hsub_eq : |1 - acceptRatio f 0 (x k) (s k)| =
      |f (x k + s k) - trModel f (x k) (s k)| / predDecrease f (x k) (s k) := by
    rw [acceptRatio_zero_theta, one_sub_div hp_pos.ne', abs_div, abs_of_pos hp_pos,
      predDecrease_def, actualDecrease_def, trModel_zero]
    congr 2; ring
  have hΔ_r : Δ k / ‖gradient f (x k)‖ ≤ (1 - η₂) / (2 * (1 + τBar) * (M + 1)) :=
    (div_le_iff₀ hg_pos).mpr
      (hΔ_le.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hg_pos.le))
  have hden : 2 * (1 + τBar) * (M + 1) ≠ 0 := by positivity
  have herr_le : |1 - acceptRatio f 0 (x k) (s k)| ≤ 1 - η₂ := by
    rw [hsub_eq]
    calc |f (x k + s k) - trModel f (x k) (s k)| / predDecrease f (x k) (s k)
        ≤ ((M + 1) * (Δ k) ^ 2) / ((1 / (2 * (1 + τBar))) * ‖gradient f (x k)‖ * Δ k) :=
          div_le_div₀ (by positivity) hrem (by positivity) hp_ge
      _ = 2 * (1 + τBar) * (M + 1) * (Δ k / ‖gradient f (x k)‖) := by
          field_simp [hg_pos.ne', hΔ_pos.ne']
      _ ≤ 2 * (1 + τBar) * (M + 1) * ((1 - η₂) / (2 * (1 + τBar) * (M + 1))) :=
          mul_le_mul_of_nonneg_left hΔ_r (by positivity)
      _ = 1 - η₂ := by field_simp [hden]
  linarith [(abs_le.mp herr_le).2]

private lemma sum_succ_le_gap {f : H → ℝ} {η₁ η₂ γ₁ γ₂ γ₃ τBar : ℝ}
    {x s : ℕ → H} {Δ τ : ℕ → ℝ} (hbdd_f : BddBelow (Set.range f))
    (htraj : IsBasicTRTrajectory f η₁ η₂ γ₁ γ₂ γ₃ τBar x s Δ τ) (K : ℕ) (δ : ℝ)
    (hstep : ∀ n < K, isSuccessful f 0 η₁ x s n → δ ≤ f (x n) - f (x (n + 1))) :
    ((succFinset f 0 η₁ x s K).card : ℝ) * δ ≤ f (x 0) - infValue f := by
  classical
  have htel : ∑ n ∈ Finset.range K, (f (x n) - f (x (n + 1))) = f (x 0) - f (x K) := by
    have := Finset.sum_range_sub (fun n ↦ -f (x n)) K
    linarith [show ∑ n ∈ Finset.range K, (-f (x (n + 1)) - -f (x n)) =
        ∑ n ∈ Finset.range K, (f (x n) - f (x (n + 1))) from
      Finset.sum_congr rfl fun n _ ↦ by ring]
  have hite : (∑ n ∈ Finset.range K, if isSuccessful f 0 η₁ x s n then δ else 0) =
      ((succFinset f 0 η₁ x s K).card : ℝ) * δ := by
    rw [← Finset.sum_filter]
    have heq : (Finset.range K).filter (fun n ↦ isSuccessful f 0 η₁ x s n) =
        succFinset f 0 η₁ x s K := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, mem_succFinset_iff]
    rw [heq, Finset.sum_const, nsmul_eq_mul]
  have hle : (∑ n ∈ Finset.range K, if isSuccessful f 0 η₁ x s n then δ else 0) ≤
      ∑ n ∈ Finset.range K, (f (x n) - f (x (n + 1))) := by
    refine Finset.sum_le_sum fun n hn ↦ ?_
    split_ifs with hsn
    · exact hstep n (Finset.mem_range.mp hn) hsn
    · exact sub_nonneg.mpr (well_definedness_basic htraj n).2.1
  rw [hite, htel] at hle
  linarith [infValue_le hbdd_f (x K)]

/-- First-order iteration complexity of the basic inexact trust-region method in the nonconvex
regime under `NonconvexAssumptions` and `BoundedHessian`: for every `ε > 0`, a gradient norm at
most `ε` is attained in finitely many iterations with explicit
`O((f (x 0) - infValue f) / ε ^ 2 + |log ε| + 1) = O(ε ^ (-2))` complexity. -/
theorem tr_nonconvex_complexity {f : H → ℝ} {ν Lν η₁ η₂ γ₁ γ₂ γ₃ τBar : ℝ}
    {x s : ℕ → H} {Δ τ : ℕ → ℝ}
    (h : NonconvexAssumptions f ν Lν) (hbdd : BoundedHessian f)
    (htraj : IsBasicTRTrajectory f η₁ η₂ γ₁ γ₂ γ₃ τBar x s Δ τ) :
    (∃ κ₁ > 0, ∃ κ₂ > 0, ∃ κ₃ > 0, ∀ ε > 0,
      { k : ℕ | ‖gradient f (x k)‖ ≤ ε }.Nonempty ∧
      (kTRNcvx f x ε : ℝ) ≤
        κ₁ * ((f (x 0) - infValue f) / ε ^ 2) + κ₂ * |Real.log ε| + κ₃) ∧
    (∃ C > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      (kTRNcvx f x ε : ℝ) ≤ C * ε ^ (-2 : ℝ)) := by
  set M := hessianSupBound f
  have hM_nn : 0 ≤ M := hessianSupBound_nonneg hbdd
  have hp := htraj.framework.params
  have hη₁_pos : 0 < η₁ := hp.2.1
  have hγ₁_pos : 0 < γ₁ := hp.2.2.2.2.1
  have hγ₂_pos : 0 < γ₂ := lt_of_lt_of_le hγ₁_pos hp.2.2.2.2.2.1
  have hτBar_pos : 0 < 1 + τBar := by linarith [htraj.τBar_pos]
  set cRad := min (1 / (1 + M)) ((1 - η₂) / (2 * (1 + τBar) * (M + 1)))
  have hcRad_pos : 0 < cRad :=
    lt_min (div_pos zero_lt_one (by linarith)) (div_pos (sub_pos.mpr hp.2.2.2.1) (by positivity))
  have hrad_lb : ∀ {ε : ℝ} {K : ℕ}, 0 < ε → (∀ n < K, ε < ‖gradient f (x n)‖) →
      ∀ n ≤ K, min (Δ 0) (γ₁ * cRad * ε) ≤ Δ n := by
    intro ε K _ hgt n hn
    induction n with
    | zero => exact min_le_left _ _
    | succ n ih =>
      have hgn_gt : ε < ‖gradient f (x n)‖ := hgt n hn
      have hgn_ne : gradient f (x n) ≠ 0 := fun hz ↦ by rw [hz, norm_zero] at hgn_gt; linarith
      rcases lt_or_ge (acceptRatio f 0 (x n) (s n)) η₂ with hlt | hge
      · have hΔn_gt : cRad * ‖gradient f (x n)‖ < Δ n := by
          by_contra hle; push Not at hle
          exact hlt.not_ge (basic_very_succ_of_le_grad h.contDiff hbdd htraj hgn_ne hle)
        have hnext : γ₁ * Δ n ≤ Δ (n + 1) := by
          rcases lt_or_ge (acceptRatio f 0 (x n) (s n)) η₁ with h1 | h1
          · exact (htraj.framework.radius_unsucc n hgn_ne h1).1
          · exact (mul_le_mul_of_nonneg_right hp.2.2.2.2.2.1
              (htraj.framework.delta_pos n).le).trans
              (htraj.framework.radius_succ_not_very n hgn_ne h1 hlt).1
        have hγ_le : γ₁ * cRad * ε ≤ γ₁ * Δ n := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_left hgn_gt.le hcRad_pos.le).trans hΔn_gt.le) hγ₁_pos.le
        exact (min_le_right _ _).trans (hγ_le.trans hnext)
      · exact (ih (Nat.le_of_succ_le hn)).trans
          (htraj.framework.radius_very_succ n hgn_ne hge).1
  have hdrop : ∀ {n : ℕ} {ε r : ℝ}, 0 < ε → 0 < r → ε < ‖gradient f (x n)‖ →
      r ≤ ε / (1 + M) → r ≤ Δ n → isSuccessful f 0 η₁ x s n →
      (η₁ / (2 * (1 + τBar))) * ε * r ≤ f (x n) - f (x (n + 1)) := by
    intro n ε r hε hr hgn_gt hr_div hr_Δ hsn
    have hp_ge := basic_predDecrease_ge htraj hM_nn
      (norm_gradHessian_le_hessianSupBound hbdd (x n)) hsn.1
    have hr_min : r ≤ min (‖gradient f (x n)‖ / (1 + M)) (Δ n) :=
      le_min (hr_div.trans (div_le_div_of_nonneg_right hgn_gt.le (by linarith))) hr_Δ
    have hp_er : (1 / (2 * (1 + τBar))) * ε * r ≤ predDecrease f (x n) (s n) :=
      (mul_le_mul (mul_le_mul_of_nonneg_left hgn_gt.le (by positivity)) hr_min
        hr.le (by positivity)).trans hp_ge
    have hp_pos : 0 < predDecrease f (x n) (s n) := lt_of_lt_of_le (by positivity) hp_er
    have hact : η₁ * predDecrease f (x n) (s n) ≤ actualDecrease f (x n) (s n) :=
      (le_div_iff₀ hp_pos).mp (acceptRatio_zero_theta f (x n) (s n) ▸ hsn.2)
    have hupd : x (n + 1) = x n + s n := by
      rw [htraj.framework.iterate_update n hsn.1]
      split_ifs with hc
      · rfl
      · exact absurd hsn.2 hc
    rw [hupd, ← actualDecrease_def]
    exact (by ring : (η₁ / (2 * (1 + τBar))) * ε * r =
      η₁ * ((1 / (2 * (1 + τBar))) * ε * r)).trans_le
      ((mul_le_mul_of_nonneg_left hp_er hη₁_pos.le).trans hact)
  have hne_all : ∀ ε > 0, { k : ℕ | ‖gradient f (x k)‖ ≤ ε }.Nonempty := by
    intro ε hε
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hgt : ∀ k : ℕ, ε < ‖gradient f (x k)‖ := fun k ↦ by
      by_contra hle; push Not at hle; exact (hempty ▸ hle : k ∈ (∅ : Set ℕ))
    rcases infinite_successful_set_basic h htraj with ⟨k, hk0⟩ | hinf
    · have := hgt k; rw [hk0, norm_zero] at this; linarith
    · set r := min (ε / (1 + M)) (min (Δ 0) (γ₁ * cRad * ε))
      have hr_pos : 0 < r :=
        lt_min (div_pos hε (by linarith)) (lt_min htraj.framework.delta_zero_pos (by positivity))
      set δ := (η₁ / (2 * (1 + τBar))) * ε * r
      have hδ_pos : 0 < δ := by positivity
      obtain ⟨N, hN⟩ := exists_nat_gt ((f (x 0) - infValue f) / δ)
      obtain ⟨t, ht_sub, ht_card⟩ := hinf.exists_subset_card_eq N
      set K := t.sup id + 1
      have ht_sub_s : t ⊆ succFinset f 0 η₁ x s K := fun j hj ↦
        mem_succFinset_iff.mpr ⟨Nat.lt_succ_of_le (Finset.le_sup (f := id) hj), ht_sub hj⟩
      have hcard_ge : (N : ℝ) ≤ (succFinset f 0 η₁ x s K).card := by
        exact_mod_cast (ht_card ▸ Finset.card_le_card ht_sub_s)
      have hsum := sum_succ_le_gap h.bddBelow htraj K δ fun n hnK hsn ↦
        hdrop hε hr_pos (hgt n) (min_le_left _ _)
          ((min_le_right _ _).trans (hrad_lb hε (fun m _ ↦ hgt m) n hnK.le)) hsn
      linarith [(div_lt_iff₀ hδ_pos).mp hN, mul_le_mul_of_nonneg_right hcard_ge hδ_pos.le]
  have hfirst : ∃ κ₁ > 0, ∃ κ₂ > 0, ∃ κ₃ > 0, ∀ ε > 0,
      { k : ℕ | ‖gradient f (x k)‖ ≤ ε }.Nonempty ∧
      (kTRNcvx f x ε : ℝ) ≤
        κ₁ * ((f (x 0) - infValue f) / ε ^ 2) + κ₂ * |Real.log ε| + κ₃ := by
    have hF0_nn : 0 ≤ f (x 0) - infValue f := sub_nonneg.mpr (infValue_le h.bddBelow (x 0))
    by_cases hg0 : gradient f (x 0) = 0
    · refine ⟨1, zero_lt_one, 1, zero_lt_one, 1, zero_lt_one, fun ε hε ↦ ⟨hne_all ε hε, ?_⟩⟩
      have h0_mem : 0 ∈ { k : ℕ | ‖gradient f (x k)‖ ≤ ε } := by simp [hg0, hε.le]
      rw [kTRNcvx_def, Nat.eq_zero_of_le_zero (Nat.sInf_le h0_mem), Nat.cast_zero]
      linarith [div_nonneg hF0_nn (sq_nonneg ε), abs_nonneg (Real.log ε)]
    · set G₀ := ‖gradient f (x 0)‖
      have hG₀_pos : 0 < G₀ := norm_pos_iff.mpr hg0
      set c₀ := min (1 / (1 + M)) (min (γ₁ * cRad) (Δ 0 / G₀))
      have hc₀_pos : 0 < c₀ :=
        lt_min (div_pos zero_lt_one (by linarith))
          (lt_min (mul_pos hγ₁_pos hcRad_pos) (div_pos htraj.framework.delta_zero_pos hG₀_pos))
      set cDrop := η₁ * c₀ / (2 * (1 + τBar))
      have hcDrop_pos : 0 < cDrop := div_pos (mul_pos hη₁_pos hc₀_pos) (by linarith)
      have hlogγ₂_pos : 0 < |Real.log γ₂| :=
        abs_pos.mpr (Real.log_neg hγ₂_pos hp.2.2.2.2.2.2.1).ne
      have hfac_pos : 0 < 1 + Real.log γ₃ / |Real.log γ₂| := by
        linarith [div_nonneg (Real.log_nonneg hp.2.2.2.2.2.2.2) hlogγ₂_pos.le]
      set κ₁ := (1 + Real.log γ₃ / |Real.log γ₂|) / cDrop
      set κ₂ := 1 / |Real.log γ₂|
      set κ₃ := (1 / |Real.log γ₂|) * |Real.log (Δ 0 / c₀)| + 1
      refine ⟨κ₁, div_pos hfac_pos hcDrop_pos, κ₂, div_pos zero_lt_one hlogγ₂_pos,
        κ₃, by positivity, fun ε hε ↦ ⟨hne_all ε hε, ?_⟩⟩
      set K := kTRNcvx f x ε
      by_cases hK0 : K = 0
      · rw [hK0, Nat.cast_zero]
        linarith [mul_nonneg (div_pos hfac_pos hcDrop_pos).le (div_nonneg hF0_nn (sq_nonneg ε)),
          mul_nonneg (div_pos zero_lt_one hlogγ₂_pos).le (abs_nonneg (Real.log ε)),
          (by positivity : 0 < κ₃)]
      · have hgt_K : ∀ n < K, ε < ‖gradient f (x n)‖ := fun n hn ↦
          lt_of_not_ge (Nat.notMem_of_lt_sInf (by simpa [K, kTRNcvx_def] using hn))
        have hactive_K : ∀ n < K, gradient f (x n) ≠ 0 := fun n hn hz ↦ by
          have := hgt_K n hn; rw [hz, norm_zero] at this; linarith
        have hε_lt_G₀ : ε < G₀ := hgt_K 0 (Nat.pos_of_ne_zero hK0)
        have hc₀ε_le_min : c₀ * ε ≤ min (Δ 0) (γ₁ * cRad * ε) := by
          refine le_min ?_ (mul_le_mul_of_nonneg_right
            ((min_le_right _ _).trans (min_le_left _ _)) hε.le)
          exact (mul_le_mul ((min_le_right _ _).trans (min_le_right _ _)) hε_lt_G₀.le hε.le
            (div_pos htraj.framework.delta_zero_pos hG₀_pos).le).trans_eq
            (div_mul_cancel₀ _ hG₀_pos.ne')
        have hΔn_lb : ∀ n ≤ K, c₀ * ε ≤ Δ n :=
          fun n hn ↦ hc₀ε_le_min.trans (hrad_lb hε hgt_K n hn)
        have hrel := relation_successful_unsuccessful htraj.framework
          (mul_pos hc₀_pos hε) (hΔn_lb K le_rfl) hactive_K
        have hc₀ε_div : c₀ * ε ≤ ε / (1 + M) :=
          (mul_le_mul_of_nonneg_right (min_le_left _ _) hε.le).trans_eq (one_div_mul_eq_div _ _)
        have hS_bound := sum_succ_le_gap h.bddBelow htraj K (cDrop * ε ^ 2) fun n hnK hsn ↦ by
          have hd := hdrop hε (mul_pos hc₀_pos hε) (hgt_K n hnK) hc₀ε_div (hΔn_lb n hnK.le) hsn
          rwa [show (η₁ / (2 * (1 + τBar))) * ε * (c₀ * ε) = cDrop * ε ^ 2 by
            simp only [cDrop]; ring] at hd
        have hS_div : ((succFinset f 0 η₁ x s K).card : ℝ) ≤
            (1 / cDrop) * ((f (x 0) - infValue f) / ε ^ 2) :=
          ((le_div_iff₀ (mul_pos hcDrop_pos (sq_pos_of_pos hε))).mpr hS_bound).trans_eq (by ring)
        have hlogPos_le : logPos (Δ 0 / (c₀ * ε)) ≤ |Real.log (Δ 0 / c₀)| + |Real.log ε| := by
          rw [logPos_def]
          refine max_le (by positivity) ?_
          rw [show Δ 0 / (c₀ * ε) = (Δ 0 / c₀) / ε by ring,
            Real.log_div (div_pos htraj.framework.delta_zero_pos hc₀_pos).ne' hε.ne']
          linarith [le_abs_self (Real.log (Δ 0 / c₀)), neg_abs_le (Real.log ε)]
        have hm1 : (1 + Real.log γ₃ / |Real.log γ₂|) * ((succFinset f 0 η₁ x s K).card : ℝ) ≤
            κ₁ * ((f (x 0) - infValue f) / ε ^ 2) :=
          (mul_le_mul_of_nonneg_left hS_div hfac_pos.le).trans_eq (by simp only [κ₁]; ring)
        have hm2 : (1 / |Real.log γ₂|) * logPos (Δ 0 / (c₀ * ε)) ≤ κ₂ * |Real.log ε| + κ₃ :=
          (mul_le_mul_of_nonneg_left hlogPos_le (div_pos zero_lt_one hlogγ₂_pos).le).trans
            (by simp only [κ₂, κ₃]; linarith)
        linarith
  refine ⟨hfirst, ?_⟩
  obtain ⟨κ₁, hκ₁, κ₂, hκ₂, κ₃, hκ₃, hbound⟩ := hfirst
  have hF0_nn : 0 ≤ f (x 0) - infValue f := sub_nonneg.mpr (infValue_le h.bddBelow (x 0))
  set C := κ₁ * (f (x 0) - infValue f) + κ₂ + κ₃
  refine ⟨C, by positivity, 1, zero_lt_one, fun ε hε hε1 ↦ ?_⟩
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hrpow_eq : ε ^ (-2 : ℝ) = 1 / ε ^ 2 := by
    rw [Real.rpow_neg hε.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
  have h1_le : 1 ≤ 1 / ε ^ 2 := (one_le_div hε2_pos).mpr (by nlinarith)
  have hlog_le : |Real.log ε| ≤ 1 / ε ^ 2 := by
    rw [abs_of_nonpos (Real.log_nonpos hε.le hε1), ← Real.log_inv]
    exact ((Real.log_le_sub_one_of_pos (inv_pos.mpr hε)).trans (sub_le_self _ zero_le_one)).trans
      (by rw [inv_eq_one_div, div_le_div_iff₀ hε hε2_pos]; nlinarith)
  calc (kTRNcvx f x ε : ℝ)
      ≤ κ₁ * ((f (x 0) - infValue f) / ε ^ 2) + κ₂ * |Real.log ε| + κ₃ := (hbound ε hε).2
    _ ≤ κ₁ * ((f (x 0) - infValue f) * (1 / ε ^ 2)) + κ₂ * (1 / ε ^ 2) + κ₃ * (1 / ε ^ 2) := by
        rw [← div_eq_mul_one_div]
        exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog_le hκ₂.le))
          (le_mul_of_one_le_right hκ₃.le h1_le)
    _ = C * ε ^ (-2 : ℝ) := by rw [hrpow_eq]; simp only [C]; ring

end NonconvexComplexity

section ConvexConst

/-- Inexact small-radius acceptance threshold
`min (D / F₀ ^ constAlpha ν) (((1 - η₂) / ((1 + τ) * 2 * constCf ν Lν * D)) ^ constAlpha ν)`. -/
noncomputable def constBetaTau (ν Lν η₂ τ D F₀ : ℝ) : ℝ :=
  min (D / F₀ ^ constAlpha ν) (((1 - η₂) / ((1 + τ) * 2 * constCf ν Lν * D)) ^ constAlpha ν)

theorem constBetaTau_def (ν Lν η₂ τ D F₀ : ℝ) :
    constBetaTau ν Lν η₂ τ D F₀ =
      min (D / F₀ ^ constAlpha ν)
        (((1 - η₂) / ((1 + τ) * 2 * constCf ν Lν * D)) ^ constAlpha ν) := by rfl

/-- Strict positivity of `constBetaTau` for admissible parameters and positive `D, F₀`. -/
theorem constBetaTau_pos {ν Lν η₂ τ D F₀ : ℝ} (hLν : 0 < Lν) (hν : 0 ≤ ν) (hη₂ : η₂ < 1)
    (hτ : 0 ≤ τ) (hD : 0 < D) (hF₀ : 0 < F₀) :
    0 < constBetaTau ν Lν η₂ τ D F₀ := by
  rw [constBetaTau_def]
  have hCf : 0 < constCf ν Lν := by
    rw [constCf_def]; exact div_pos hLν (mul_pos (by linarith) (by linarith))
  have h1τ : 0 < 1 + τ := by linarith
  exact lt_min (div_pos hD (Real.rpow_pos_of_pos hF₀ _))
    (Real.rpow_pos_of_pos (div_pos (sub_pos.mpr hη₂) (by positivity)) _)

/-- Monotonicity bound `constBetaTau ν Lν η₂ τ D F₀ ≤ constBeta ν Lν η₂ D F₀` for `0 ≤ τ`. -/
theorem constBetaTau_le_constBeta {ν Lν η₂ τ D F₀ : ℝ} (hLν : 0 < Lν) (hν : 0 ≤ ν)
    (hη₂ : η₂ < 1) (hτ : 0 ≤ τ) (hD : 0 < D) :
    constBetaTau ν Lν η₂ τ D F₀ ≤ constBeta ν Lν η₂ D F₀ := by
  rw [constBetaTau_def, constBeta_def]
  have h1ν : 0 < 1 + ν := by linarith
  have hCf : 0 < constCf ν Lν := by
    rw [constCf_def]; exact div_pos hLν (mul_pos h1ν (by linarith))
  have hα : 0 ≤ constAlpha ν := by rw [constAlpha_def]; positivity
  have h1τ : 0 < 1 + τ := by linarith
  have hCD : 0 < 2 * constCf ν Lν * D := by positivity
  exact min_le_min_left _ (Real.rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_left (sub_pos.mpr hη₂).le hCD (by nlinarith)) hα)

end ConvexConst

section ConvexComplexity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Under `ConvexAssumptions`, any feasible trial step `s` (`‖s‖ ≤ Δ`) achieving at least fraction
`1 / (1 + τ)` (`τ ≥ 0`) of the optimal trust-region model reduction at radius
`0 < Δ ≤ constBetaTau ... * (f x - infValue f) ^ constAlpha ν` is automatically very successful
(`η₂ ≤ acceptRatio f 0 x s`). -/
theorem small_radi_accepted_ver1 {f : H → ℝ} {x₀ x s sStar : H} {ν Lν η₂ Δ τ : ℝ}
    (hcvx : ConvexAssumptions f x₀ ν Lν) (hη₂_pos : 0 < η₂) (hη₂_lt : η₂ < 1)
    (hx : f x ≤ f x₀) (hΔ : 0 < Δ) (hτ : 0 ≤ τ)
    (hsStar : IsMinOn (trModel f x) (Metric.closedBall 0 Δ) sStar) (hs_norm : ‖s‖ ≤ Δ)
    (hs_frac : predDecrease f x s ≥ (1 / (1 + τ)) * predDecrease f x sStar)
    (hΔ_le : Δ ≤ constBetaTau ν Lν η₂ τ (levelSetDistBound f x₀) (f x₀ - infValue f) *
      (f x - infValue f) ^ constAlpha ν) :
    η₂ ≤ acceptRatio f 0 x s := by
  set D := levelSetDistBound f x₀
  set F₀ := f x₀ - infValue f
  set Fk := f x - infValue f
  set α := constAlpha ν
  set βτ := constBetaTau ν Lν η₂ τ D F₀
  have hFk_nn : 0 ≤ Fk := sub_nonneg.mpr (infValue_le hcvx.nonconvex.bddBelow x)
  have hFk_pos : 0 < Fk := by
    rcases eq_or_lt_of_le hFk_nn with h0 | hpos
    · exfalso
      have hr0 : Fk ^ α = 0 := by rw [← h0, Real.zero_rpow hcvx.nonconvex.constAlpha_pos.ne']
      linarith [show Δ ≤ 0 by simpa [hr0] using hΔ_le]
    · exact hpos
  have hF₀_lt : infValue f < f x₀ := by linarith [sub_le_sub_right hx (infValue f)]
  have hD_pos : 0 < D := levelSetDistBound_pos hcvx hF₀_lt
  have hβτ_pos : 0 < βτ := constBetaTau_pos hcvx.nonconvex.Lν_pos hcvx.nonconvex.ν_nonneg
    hη₂_lt hτ hD_pos (sub_pos.mpr hF₀_lt)
  have hβτ_le : βτ ≤ constBeta ν Lν η₂ D F₀ := constBetaTau_le_constBeta
    hcvx.nonconvex.Lν_pos hcvx.nonconvex.ν_nonneg hη₂_lt hτ hD_pos
  have hmd := convex_model_decrease_alpha hcvx hF₀_lt hη₂_lt hx hΔ hsStar
  rw [min_eq_right (hΔ_le.trans (mul_le_mul_of_nonneg_right hβτ_le
    (Real.rpow_nonneg hFk_pos.le _)))] at hmd
  have hpStar_ge : Fk * Δ / (2 * D) ≤ predDecrease f x sStar :=
    ((one_mul (Fk * Δ / (2 * D))).symm.trans_le
      ((mul_le_mul_of_nonneg_right (by linarith [hη₂_pos] : 1 ≤ 1 + η₂) (by positivity)).trans_eq
        (by ring))).trans hmd
  have h1τ_pos : 0 < 1 + τ := by linarith
  have hp_ge : Fk * Δ / ((1 + τ) * 2 * D) ≤ predDecrease f x s :=
    ((by field_simp [h1τ_pos.ne', hD_pos.ne'] :
        Fk * Δ / ((1 + τ) * 2 * D) = (1 / (1 + τ)) * (Fk * Δ / (2 * D))).trans_le
      (mul_le_mul_of_nonneg_left hpStar_ge (one_div_nonneg.mpr h1τ_pos.le))).trans hs_frac
  have hp_pos : 0 < predDecrease f x s := lt_of_lt_of_le (by positivity) hp_ge
  have hrem : |f (x + s) - trModel f x s| ≤ constCf ν Lν * Δ ^ (2 + ν) :=
    (model_approximation_func hcvx.nonconvex x s).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) hs_norm hcvx.nonconvex.two_add_nu_pos.le)
      hcvx.nonconvex.constCf_pos.le)
  have hsub_eq : |1 - acceptRatio f 0 x s| =
      |f (x + s) - trModel f x s| / predDecrease f x s := by
    rw [acceptRatio_zero_theta, one_sub_div hp_pos.ne', abs_div, abs_of_pos hp_pos,
      predDecrease_def, actualDecrease_def, trModel_zero]
    congr 2; ring
  have hCf_pos := hcvx.nonconvex.constCf_pos
  have hΔ_pow_le : Δ ^ (1 + ν) / Fk ≤ (1 - η₂) / ((1 + τ) * 2 * constCf ν Lν * D) := by
    have h1 := Real.rpow_le_rpow hΔ.le hΔ_le hcvx.nonconvex.one_add_nu_pos.le
    have h2 : (βτ * Fk ^ α) ^ (1 + ν) = βτ ^ (1 + ν) * Fk := by
      rw [Real.mul_rpow hβτ_pos.le (Real.rpow_nonneg hFk_pos.le _),
        ← Real.rpow_mul hFk_pos.le, hcvx.nonconvex.constAlpha_mul_one_add, Real.rpow_one]
    have hbase_pos : 0 < (1 - η₂) / ((1 + τ) * 2 * constCf ν Lν * D) :=
      div_pos (sub_pos.mpr hη₂_lt) (by positivity)
    have h3 : βτ ^ (1 + ν) ≤ (1 - η₂) / ((1 + τ) * 2 * constCf ν Lν * D) :=
      (Real.rpow_le_rpow hβτ_pos.le (min_le_right _ _) hcvx.nonconvex.one_add_nu_pos.le).trans_eq
        (by
          rw [← Real.rpow_mul hbase_pos.le, hcvx.nonconvex.constAlpha_mul_one_add, Real.rpow_one])
    exact ((div_le_iff₀ hFk_pos).mpr (h1.trans_eq h2)).trans h3
  have hden : (1 + τ) * 2 * constCf ν Lν * D ≠ 0 := by positivity
  have herr_le : |1 - acceptRatio f 0 x s| ≤ 1 - η₂ := by
    rw [hsub_eq]
    calc |f (x + s) - trModel f x s| / predDecrease f x s
        ≤ (constCf ν Lν * Δ ^ (2 + ν)) / (Fk * Δ / ((1 + τ) * 2 * D)) :=
          div_le_div₀ (by positivity) hrem (by positivity) hp_ge
      _ = ((1 + τ) * 2 * constCf ν Lν * D) * (Δ ^ (1 + ν) / Fk) := by
          rw [show (2 : ℝ) + ν = (1 + ν) + 1 by ring, Real.rpow_add hΔ, Real.rpow_one]
          field_simp [hFk_pos.ne', hΔ.ne', h1τ_pos.ne', hD_pos.ne']
      _ ≤ ((1 + τ) * 2 * constCf ν Lν * D) *
            ((1 - η₂) / ((1 + τ) * 2 * constCf ν Lν * D)) :=
          mul_le_mul_of_nonneg_left hΔ_pow_le (by positivity)
      _ = 1 - η₂ := by field_simp [hden]
  linarith [(abs_le.mp herr_le).2]

private lemma basic_convex_hypotheses {f : H → ℝ} {ν Lν η₁ η₂ γ₁ γ₂ γ₃ τBar : ℝ}
    {x s : ℕ → H} {Δ τ : ℕ → ℝ} (hcvx : ConvexAssumptions f (x 0) ν Lν)
    (htraj : IsBasicTRTrajectory f η₁ η₂ γ₁ γ₂ γ₃ τBar x s Δ τ) :
    (∀ k : ℕ, gradient f (x k) ≠ 0 →
      ∃ sStar : H, IsMinOn (trModel f (x k)) (Metric.closedBall 0 (Δ k)) sStar ∧
        predDecrease f (x k) (s k) ≥ (1 / (1 + τBar)) * predDecrease f (x k) sStar) ∧
    (∀ k : ℕ,
      Δ k ≤ constBetaTau ν Lν η₂ τBar (levelSetDistBound f (x 0)) (f (x 0) - infValue f) *
          (f (x k) - infValue f) ^ constAlpha ν →
        η₂ ≤ acceptRatio f 0 (x k) (s k)) := by
  have hp := htraj.framework.params
  have hfrac : ∀ k : ℕ, gradient f (x k) ≠ 0 →
      ∃ sStar : H, IsMinOn (trModel f (x k)) (Metric.closedBall 0 (Δ k)) sStar ∧
        predDecrease f (x k) (s k) ≥ (1 / (1 + τBar)) * predDecrease f (x k) sStar := by
    intro k hg
    obtain ⟨sStar, hmin, hsk⟩ := htraj.subproblem_inexact k hg
    have hle : trModel f (x k) sStar ≤ trModel f (x k) 0 :=
      hmin (Metric.mem_closedBall_self (htraj.framework.delta_pos k).le)
    have hpStar_nn : 0 ≤ predDecrease f (x k) sStar := by rw [predDecrease_def]; linarith
    have hfac : 1 / (1 + τBar) ≤ 1 / (1 + τ k) :=
      one_div_le_one_div_of_le (by linarith [htraj.tau_nonneg k hg])
        (by linarith [htraj.tau_lt k hg])
    exact ⟨sStar, hmin, (mul_le_mul_of_nonneg_right hfac hpStar_nn).trans hsk⟩
  refine ⟨hfrac, fun k hΔk_le ↦ ?_⟩
  have hΔk_pos : 0 < Δ k := htraj.framework.delta_pos k
  have hFk_nn : 0 ≤ f (x k) - infValue f :=
    sub_nonneg.mpr (infValue_le hcvx.nonconvex.bddBelow (x k))
  have hFk_pos : 0 < f (x k) - infValue f := by
    rcases eq_or_lt_of_le hFk_nn with h0 | hpos
    · exfalso
      have hr0 : (f (x k) - infValue f) ^ constAlpha ν = 0 := by
        rw [← h0, Real.zero_rpow hcvx.nonconvex.constAlpha_pos.ne']
      linarith [show Δ k ≤ 0 by simpa [hr0] using hΔk_le]
    · exact hpos
  have hg : gradient f (x k) ≠ 0 := fun hz ↦ by
    have hmin := (isMinOn_iff_gradient_eq_zero_of_convexOn hcvx.convex
      (fun z ↦ hcvx.nonconvex.hasGradientAt z) (x k)).mpr hz
    linarith [infValue_eq_of_mem_minimizerSet hmin]
  obtain ⟨sStar, hmin, hsk⟩ := hfrac k hg
  exact small_radi_accepted_ver1 hcvx (lt_of_lt_of_le hp.2.1 hp.2.2.1) hp.2.2.2.1
    (htraj.antitone (Nat.zero_le k)) hΔk_pos htraj.τBar_pos.le hmin
    (htraj.framework.step_feasible k) hsk hΔk_le

/-- Explicit universal convex iteration-complexity bound for the basic inexact trust-region method
when `infValue f < f (x 0)`. -/
theorem tr_convex_complexity_explicit {f : H → ℝ} {ν Lν η₁ η₂ γ₁ γ₂ γ₃ τBar : ℝ}
    {x s : ℕ → H} {Δ τ : ℕ → ℝ}
    (hcvx : ConvexAssumptions f (x 0) ν Lν) (hF₀ : infValue f < f (x 0))
    (htraj : IsBasicTRTrajectory f η₁ η₂ γ₁ γ₂ γ₃ τBar x s Δ τ) :
    ∀ ε > 0,
      { k : ℕ | f (x k) - infValue f ≤ ε }.Nonempty ∧
      (kCvx f x ε : ℝ) ≤
        (1 + Real.log γ₃ / |Real.log γ₂|) *
            (1 / (constAlpha ν *
              constCCvx η₁ η₂ (1 / (1 + τBar))
                (constMuCvx ν γ₁
                  (constBetaTau ν Lν η₂ τBar (levelSetDistBound f (x 0))
                    (f (x 0) - infValue f))
                  (Δ 0) (f (x 0) - infValue f))
                (levelSetDistBound f (x 0)) *
              ε ^ constAlpha ν)) +
          (1 / |Real.log γ₂|) *
            logPos (Δ 0 /
              (constMuCvx ν γ₁
                  (constBetaTau ν Lν η₂ τBar (levelSetDistBound f (x 0))
                    (f (x 0) - infValue f))
                  (Δ 0) (f (x 0) - infValue f) *
                ε ^ constAlpha ν)) +
          1 := by
  obtain ⟨hfrac, hsmall⟩ := basic_convex_hypotheses hcvx htraj
  have hD_pos := levelSetDistBound_pos hcvx hF₀
  have hη₂_lt := htraj.framework.params.2.2.2.1
  exact (main_abstract_convex_result hcvx hF₀ htraj.framework
    (div_pos zero_lt_one (by linarith [htraj.τBar_pos])) hfrac
    (constBetaTau_pos hcvx.nonconvex.Lν_pos hcvx.nonconvex.ν_nonneg hη₂_lt
      htraj.τBar_pos.le hD_pos (sub_pos.mpr hF₀))
    (constBetaTau_le_constBeta hcvx.nonconvex.Lν_pos hcvx.nonconvex.ν_nonneg hη₂_lt
      htraj.τBar_pos.le hD_pos)
    hsmall).1

/-- Universal convex iteration complexity of the basic inexact trust-region method: without
requiring `ν` or `Lν` as algorithmic inputs, `kCvx f x ε` is finite for every `ε > 0` and
satisfies `kCvx f x ε = O(ε ^ (-1 / (1 + ν)))` as `ε ↓ 0`. -/
theorem tr_convex_complexity {f : H → ℝ} {ν Lν η₁ η₂ γ₁ γ₂ γ₃ τBar : ℝ}
    {x s : ℕ → H} {Δ τ : ℕ → ℝ}
    (hcvx : ConvexAssumptions f (x 0) ν Lν)
    (htraj : IsBasicTRTrajectory f η₁ η₂ γ₁ γ₂ γ₃ τBar x s Δ τ) :
    (∀ ε > 0, { k : ℕ | f (x k) - infValue f ≤ ε }.Nonempty) ∧
    (∃ C > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      (kCvx f x ε : ℝ) ≤ C * ε ^ (-constAlpha ν)) := by
  rcases lt_or_ge (infValue f) (f (x 0)) with hF₀ | hF₀_le
  · obtain ⟨hfrac, hsmall⟩ := basic_convex_hypotheses hcvx htraj
    have hD_pos := levelSetDistBound_pos hcvx hF₀
    have hη₂_lt := htraj.framework.params.2.2.2.1
    have hmain := main_abstract_convex_result hcvx hF₀ htraj.framework
      (div_pos zero_lt_one (by linarith [htraj.τBar_pos])) hfrac
      (constBetaTau_pos hcvx.nonconvex.Lν_pos hcvx.nonconvex.ν_nonneg hη₂_lt
        htraj.τBar_pos.le hD_pos (sub_pos.mpr hF₀))
      (constBetaTau_le_constBeta hcvx.nonconvex.Lν_pos hcvx.nonconvex.ν_nonneg hη₂_lt
        htraj.τBar_pos.le hD_pos)
      hsmall
    exact ⟨fun ε hε ↦ (hmain.1 ε hε).1, hmain.2⟩
  · refine ⟨fun ε hε ↦ ⟨0, show f (x 0) - infValue f ≤ ε by linarith⟩,
      1, zero_lt_one, 1, zero_lt_one, fun ε hε _ ↦ ?_⟩
    have h0_mem : 0 ∈ { k : ℕ | f (x k) - infValue f ≤ ε } :=
      show f (x 0) - infValue f ≤ ε by linarith
    rw [kCvx_def, Nat.eq_zero_of_le_zero (Nat.sInf_le h0_mem), Nat.cast_zero, one_mul]
    exact Real.rpow_nonneg hε.le _

/-- Convergence of the objective gap `f (x k) - infValue f → 0` along any basic inexact
trust-region trajectory under `ConvexAssumptions`. -/
theorem tendsto_functionGap_zero_basic {f : H → ℝ} {ν Lν η₁ η₂ γ₁ γ₂ γ₃ τBar : ℝ}
    {x s : ℕ → H} {Δ τ : ℕ → ℝ}
    (hcvx : ConvexAssumptions f (x 0) ν Lν)
    (htraj : IsBasicTRTrajectory f η₁ η₂ γ₁ γ₂ γ₃ τBar x s Δ τ) :
    Tendsto (fun k ↦ f (x k) - infValue f) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := (tr_convex_complexity hcvx htraj).1 (ε / 2) (half_pos hε)
  refine ⟨K, fun n hn ↦ ?_⟩
  have hnn : 0 ≤ f (x n) - infValue f :=
    sub_nonneg.mpr (infValue_le hcvx.nonconvex.bddBelow (x n))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith [sub_le_sub_right (htraj.antitone hn) (infValue f),
    show f (x K) - infValue f ≤ ε / 2 from hK]

end ConvexComplexity

section LocalFastConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

private lemma contDiff_gradient_of_c2 {f : H → ℝ} (hC2 : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (gradient f) := by
  let e : StrongDual ℝ H →L[ℝ] H :=
    (InnerProductSpace.toDual ℝ H).symm.toLinearIsometry.toContinuousLinearMap
  have heq : gradient f = e ∘ fderiv ℝ f := funext fun _ ↦ rfl
  rw [heq]
  exact e.contDiff.comp (ContDiff.fderiv_right hC2 (m := 1) (by decide))

private lemma exists_coercive_of_posDef {B : H →L[ℝ] H}
    (hpos : ∀ v : H, v ≠ 0 → 0 < ⟪v, B v⟫_ℝ) :
    ∃ μ₀ > 0, ∀ v : H, μ₀ * ‖v‖ ^ 2 ≤ ⟪v, B v⟫_ℝ := by
  rcases subsingleton_or_nontrivial H with hsub | hnt
  · refine ⟨1, zero_lt_one, fun v ↦ ?_⟩; rw [Subsingleton.elim v 0]; simp
  · obtain ⟨w, hw⟩ := exists_ne (0 : H)
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hS_ne : (Metric.sphere (0 : H) 1).Nonempty :=
      ⟨‖w‖⁻¹ • w, by rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']⟩
    have hφ : Continuous fun v : H ↦ ⟪v, B v⟫_ℝ := continuous_id.inner B.continuous
    obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := (isCompact_sphere (0 : H) 1).exists_isMinOn hS_ne
      hφ.continuousOn
    have hv₀_norm : ‖v₀‖ = 1 := by simpa [Metric.mem_sphere] using hv₀_mem
    have hv₀_ne : v₀ ≠ 0 := fun hz ↦ by rw [hz, norm_zero] at hv₀_norm; norm_num at hv₀_norm
    refine ⟨⟪v₀, B v₀⟫_ℝ, hpos v₀ hv₀_ne, fun v ↦ ?_⟩
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hu_mem : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : H) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
      have hle : ⟪v₀, B v₀⟫_ℝ ≤ ⟪‖v‖⁻¹ • v, B (‖v‖⁻¹ • v)⟫_ℝ := hv₀_min hu_mem
      rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at hle
      exact (mul_le_mul_of_nonneg_right hle (sq_nonneg _)).trans_eq (by field_simp [hv_pos.ne'])

private lemma newton_quadraticModel_excess (f₀ : ℝ) (g : H) {B : H →L[ℝ] H} {μ : ℝ}
    (hB : (B : H →ₗ[ℝ] H).IsSymmetric) (hμ : 0 < μ)
    (hcoerc : ∀ v : H, μ * ‖v‖ ^ 2 ≤ ⟪v, B v⟫_ℝ) (w : H) :
    quadraticModel f₀ g B 0 w - quadraticModel f₀ g B 0 (-B.inverse g) =
      (1 / 2 : ℝ) * ⟪w - (-B.inverse g), B (w - (-B.inverse g))⟫_ℝ := by
  have hdiff := quadraticModel_diff_eq f₀ g hB 0 w (-B.inverse g)
  rwa [sub_zero, map_neg, apply_inverse_of_coercive hμ hcoerc g, add_neg_cancel, inner_zero_left,
    zero_add] at hdiff

private lemma local_inexact_step_bounds {f : H → ℝ} {η₁ η₂ γ₁ γ₂ γ₃ τBar μ : ℝ}
    {x s : ℕ → H} {Δ τ : ℕ → ℝ}
    (hC2 : ContDiff ℝ 2 f) (htraj : IsBasicTRTrajectory f η₁ η₂ γ₁ γ₂ γ₃ τBar x s Δ τ)
    (hμ_pos : 0 < μ) {k : ℕ}
    (hB_coerc : ∀ v : H, μ * ‖v‖ ^ 2 ≤ ⟪v, gradHessian f (x k) v⟫_ℝ)
    (hg : gradient f (x k) ≠ 0) :
    ‖s k‖ ≤ ((1 + Real.sqrt τBar) / μ) * ‖gradient f (x k)‖ ∧
      (‖-(gradHessian f (x k)).inverse (gradient f (x k))‖ < Δ k →
        ‖s k - (-(gradHessian f (x k)).inverse (gradient f (x k)))‖ ≤
          (Real.sqrt (τ k) / μ) * ‖gradient f (x k)‖) := by
  set B := gradHessian f (x k)
  set gk := gradient f (x k)
  set sN := -B.inverse gk
  have hB_symm : (B : H →ₗ[ℝ] H).IsSymmetric := isSymmetric_gradHessian hC2.contDiffAt le_rfl
  have hΔk_pos : 0 < Δ k := htraj.framework.delta_pos k
  obtain ⟨sStar, hsStar_mem, hsStar_min⟩ :=
    exists_isMinOn_closedBall_quadraticModel (f (x k)) gk B hΔk_pos.le
  obtain ⟨sStar₀, hmin₀, hfrac₀⟩ := htraj.subproblem_inexact k hg
  have hτk_nn : 0 ≤ τ k := htraj.tau_nonneg k hg
  have h1τk_pos : 0 < 1 + τ k := by linarith
  have hsStar_frac :
      predDecrease f (x k) (s k) ≥ (1 / (1 + τ k)) * predDecrease f (x k) sStar := by
    have hle_m : trModel f (x k) sStar₀ ≤ trModel f (x k) sStar := hmin₀ hsStar_mem
    have hle_p : predDecrease f (x k) sStar ≤ predDecrease f (x k) sStar₀ := by
      rw [predDecrease_def, predDecrease_def]; linarith
    exact (mul_le_mul_of_nonneg_left hle_p (one_div_nonneg.mpr h1τk_pos.le)).trans hfrac₀
  obtain ⟨lam, hKKT⟩ :=
    (isMinOn_closedBall_quadraticModel_iff_exists_isSymmBallKKT (f (x k)) hB_symm gk hΔk_pos
      sStar).mp ⟨hsStar_mem, hsStar_min⟩
  have hsStar_norm : ‖sStar‖ ≤ (1 / μ) * ‖gk‖ := by
    rcases eq_or_ne sStar 0 with rfl | hs_ne
    · rw [norm_zero]; positivity
    · have hstat := congr_arg (fun w ↦ ⟪sStar, w⟫_ℝ) hKKT.stationarity
      simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_right,
        inner_smul_right, inner_neg_right, real_inner_self_eq_norm_sq] at hstat
      have hlam_sq : 0 ≤ lam * ‖sStar‖ ^ 2 := mul_nonneg hKKT.lam_nonneg (sq_nonneg _)
      have hcs : -⟪sStar, gk⟫_ℝ ≤ ‖sStar‖ * ‖gk‖ :=
        (neg_le_abs _).trans (abs_real_inner_le_norm sStar gk)
      have hμ_le : μ * ‖sStar‖ ≤ ‖gk‖ := by nlinarith [hB_coerc sStar, norm_pos_iff.mpr hs_ne]
      rwa [one_div_mul_eq_div, le_div_iff₀ hμ_pos, mul_comm]
  have hint : ‖sStar‖ < Δ k → sStar = sN ∧ ‖s k - sStar‖ ≤ (Real.sqrt (τ k) / μ) * ‖gk‖ := by
    intro hlt
    have hBs : B sStar = -gk := by simpa [hKKT.lam_eq_zero_of_lt hlt] using hKKT.stationarity
    have hs_eq : sStar = sN :=
      (inverse_apply_of_coercive hμ_pos hB_coerc sStar).symm.trans (by rw [hBs, map_neg])
    refine ⟨hs_eq, ?_⟩
    have hex : quadraticModel (f (x k)) gk B 0 (s k) - quadraticModel (f (x k)) gk B 0 sN =
        (1 / 2 : ℝ) * ⟪s k - sN, B (s k - sN)⟫_ℝ :=
      newton_quadraticModel_excess (f (x k)) gk hB_symm hμ_pos hB_coerc (s k)
    rw [← hs_eq, ← trModel_def, ← trModel_def] at hex
    have hdiff_ge : (μ / 2) * ‖s k - sStar‖ ^ 2 ≤ trModel f (x k) (s k) - trModel f (x k) sStar :=
      by linarith [hB_coerc (s k - sStar)]
    have hex0 : quadraticModel (f (x k)) gk B 0 0 - quadraticModel (f (x k)) gk B 0 sN =
        (1 / 2 : ℝ) * ⟪0 - sN, B (0 - sN)⟫_ℝ :=
      newton_quadraticModel_excess (f (x k)) gk hB_symm hμ_pos hB_coerc 0
    rw [← hs_eq, ← trModel_def, ← trModel_def, zero_sub, map_neg, inner_neg_left, inner_neg_right,
      neg_neg] at hex0
    have hpStar_le : predDecrease f (x k) sStar ≤ (1 / (2 * μ)) * ‖gk‖ ^ 2 := by
      calc predDecrease f (x k) sStar = (1 / 2 : ℝ) * (-⟪sStar, gk⟫_ℝ) := by
            rw [predDecrease_def, hex0, hBs, inner_neg_right]
        _ ≤ (1 / 2 : ℝ) * (‖sStar‖ * ‖gk‖) := mul_le_mul_of_nonneg_left
            ((neg_le_abs _).trans (abs_real_inner_le_norm sStar gk)) (by norm_num)
        _ ≤ (1 / 2 : ℝ) * ((1 / μ) * ‖gk‖ * ‖gk‖) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hsStar_norm (norm_nonneg gk)) (by norm_num)
        _ = (1 / (2 * μ)) * ‖gk‖ ^ 2 := by field_simp [hμ_pos.ne']
    have hle0 : trModel f (x k) sStar ≤ trModel f (x k) 0 :=
      hsStar_min (Metric.mem_closedBall_self hΔk_pos.le)
    have hpStar_nn : 0 ≤ predDecrease f (x k) sStar := by rw [predDecrease_def]; linarith
    have hid : 1 - 1 / (1 + τ k) = τ k / (1 + τ k) := by field_simp [h1τk_pos.ne']; ring
    have hdiff_le : trModel f (x k) (s k) - trModel f (x k) sStar ≤
        τ k * predDecrease f (x k) sStar := by
      have h2 : predDecrease f (x k) sStar - predDecrease f (x k) (s k) ≤
          (τ k / (1 + τ k)) * predDecrease f (x k) sStar := by
        linarith [hsStar_frac,
          show predDecrease f (x k) sStar - (1 / (1 + τ k)) * predDecrease f (x k) sStar =
            (τ k / (1 + τ k)) * predDecrease f (x k) sStar by
            linear_combination predDecrease f (x k) sStar * hid]
      exact ((by rw [predDecrease_def, predDecrease_def]; ring :
        trModel f (x k) (s k) - trModel f (x k) sStar =
          predDecrease f (x k) sStar - predDecrease f (x k) (s k)).trans_le h2).trans
        (mul_le_mul_of_nonneg_right (div_le_self hτk_nn (by linarith)) hpStar_nn)
    have hcomb : ‖s k - sStar‖ ^ 2 * (μ / 2) ≤ (τ k / (2 * μ)) * ‖gk‖ ^ 2 :=
      ((mul_comm _ _).trans_le (hdiff_ge.trans hdiff_le)).trans
        ((mul_le_mul_of_nonneg_left hpStar_le hτk_nn).trans_eq (by ring))
    have hsq : ‖s k - sStar‖ ^ 2 ≤ ((Real.sqrt (τ k) / μ) * ‖gk‖) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt hτk_nn]
      exact ((le_div_iff₀ (half_pos hμ_pos)).mpr hcomb).trans_eq (by field_simp [hμ_pos.ne'])
    exact le_of_sq_le_sq hsq (by positivity)
  constructor
  · rcases lt_or_eq_of_le (by simpa [Metric.mem_closedBall] using hsStar_mem : ‖sStar‖ ≤ Δ k) with
      hlt | heq_Δ
    · have hsqrt_le : Real.sqrt (τ k) ≤ Real.sqrt τBar := Real.sqrt_le_sqrt (htraj.tau_lt k hg).le
      calc ‖s k‖ ≤ ‖s k - sStar‖ + ‖sStar‖ := norm_le_norm_sub_add (s k) sStar
        _ ≤ (Real.sqrt (τ k) / μ) * ‖gk‖ + (1 / μ) * ‖gk‖ := add_le_add (hint hlt).2 hsStar_norm
        _ ≤ (Real.sqrt τBar / μ) * ‖gk‖ + (1 / μ) * ‖gk‖ := by gcongr
        _ = ((1 + Real.sqrt τBar) / μ) * ‖gk‖ := by ring
    · exact (htraj.framework.step_feasible k).trans ((heq_Δ.symm.trans_le hsStar_norm).trans
        (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg τBar]) hμ_pos.le)
          (norm_nonneg gk)))
  · intro hsN_lt
    have hsN_mem : sN ∈ Metric.closedBall (0 : H) (Δ k) := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hsN_lt.le
    have hle_m : trModel f (x k) sStar ≤ trModel f (x k) sN := hsStar_min hsN_mem
    have hex : quadraticModel (f (x k)) gk B 0 sStar - quadraticModel (f (x k)) gk B 0 sN =
        (1 / 2 : ℝ) * ⟪sStar - sN, B (sStar - sN)⟫_ℝ :=
      newton_quadraticModel_excess (f (x k)) gk hB_symm hμ_pos hB_coerc sStar
    rw [← trModel_def, ← trModel_def] at hex
    have hco : μ * ‖sStar - sN‖ ^ 2 ≤ ⟪sStar - sN, B (sStar - sN)⟫_ℝ := hB_coerc (sStar - sN)
    have hsq0 : ‖sStar - sN‖ ^ 2 ≤ 0 ^ 2 := by
      have : μ * ‖sStar - sN‖ ^ 2 ≤ 0 := by linarith
      nlinarith
    have hs_eq : sStar = sN := sub_eq_zero.mp (norm_eq_zero.mp
      (le_antisymm (le_of_sq_le_sq hsq0 le_rfl) (norm_nonneg _)))
    rw [← hs_eq]
    exact (hint (hs_eq ▸ hsN_lt)).2

private lemma local_fast_master {f : H → ℝ} {η₁ η₂ γ₁ γ₂ γ₃ τBar : ℝ}
    {x s : ℕ → H} {Δ τ : ℕ → ℝ} {xStar : H}
    (hC2 : ContDiff ℝ 2 f) (htraj : IsBasicTRTrajectory f η₁ η₂ γ₁ γ₂ γ₃ τBar x s Δ τ)
    (hmin : IsLocalMin f xStar) (hpos : ∀ v : H, v ≠ 0 → 0 < ⟪v, gradHessian f xStar v⟫_ℝ)
    (hlim : Tendsto x atTop (𝓝 xStar)) :
    ∃ K₀ : ℕ, ∃ Δlow > 0, ∃ μ > 0, ∃ M > 0,
      (∀ k ≥ K₀, gradient f (x k) ≠ 0 → η₂ ≤ acceptRatio f 0 (x k) (s k)) ∧
      (∀ k ≥ K₀, Δlow ≤ Δ k) ∧
      (∀ k ≥ K₀,
        (gradHessian f (x k)).IsInvertible ∧
        (∀ sStar : H,
          IsMinOn (trModel f (x k)) (Metric.closedBall 0 (Δ k)) sStar ↔
            sStar = -(gradHessian f (x k)).inverse (gradient f (x k))) ∧
        max ‖s k‖ ‖-(gradHessian f (x k)).inverse (gradient f (x k))‖ < Δ k) ∧
      ((∀ᶠ k in atTop, τ k ≤ ‖gradient f (x k)‖ ^ 2) →
        ∀ᶠ k in atTop, ‖x k - xStar‖ ≤ 1 ∧
          ‖x (k + 1) - xStar‖ ≤ (M ^ 2 / μ) * ‖x k - xStar‖ ^ 2 +
            (1 / μ) * ‖gradient f (x k + (xStar - x k)) - gradient f (x k) -
              gradHessian f (x k) (xStar - x k)‖) := by
  have hgrad_C1 := contDiff_gradient_of_c2 hC2
  have hgrad_diff : Differentiable ℝ (gradient f) := hgrad_C1.differentiable one_ne_zero
  have hH_cont : Continuous (gradHessian f) := by
    rw [show gradHessian f = fderiv ℝ (gradient f) from funext (gradHessian_def f)]
    exact (ContDiff.fderiv_right hgrad_C1 (m := 0) (by decide)).continuous
  have hgrad_xStar : gradient f xStar = 0 :=
    (InnerProductSpace.toDual ℝ H).injective
      (by rw [toDual_gradient, hmin.fderiv_eq_zero, map_zero])
  obtain ⟨μ₀, hμ₀_pos, hcoerc_star⟩ := exists_coercive_of_posDef hpos
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ :=
    Metric.continuousAt_iff.mp hH_cont.continuousAt (μ₀ / 2) (half_pos hμ₀_pos)
  set r := min (r₀ / 2) 1
  have hr_pos : 0 < r := lt_min (half_pos hr₀_pos) zero_lt_one
  set μ := μ₀ / 2
  have hμ_pos : 0 < μ := half_pos hμ₀_pos
  set M := ‖gradHessian f xStar‖ + μ₀ / 2 + 1
  have hM_pos : 0 < M := by positivity
  have hball : ∀ y ∈ Metric.closedBall xStar r,
      (∀ v : H, μ * ‖v‖ ^ 2 ≤ ⟪v, gradHessian f y v⟫_ℝ) ∧ ‖gradHessian f y‖ ≤ M := by
    intro y hy
    have hdist : dist y xStar < r₀ := by
      linarith [(Metric.mem_closedBall.mp hy).trans (min_le_left _ _)]
    have hnd : ‖gradHessian f y - gradHessian f xStar‖ < μ₀ / 2 := by
      simpa [dist_eq_norm] using hr₀_ball hdist
    refine ⟨fun v ↦ ?_, by
      dsimp only [M]; linarith [norm_le_norm_sub_add (gradHessian f y) (gradHessian f xStar)]⟩
    have hdiff_in : |⟪v, (gradHessian f y - gradHessian f xStar) v⟫_ℝ| ≤ (μ₀ / 2) * ‖v‖ ^ 2 :=
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        ((gradHessian f y - gradHessian f xStar).le_opNorm v) (norm_nonneg v))).trans
        ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnd.le (norm_nonneg v))
          (norm_nonneg v)).trans_eq (by ring))
    have heq_in : ⟪v, gradHessian f y v⟫_ℝ =
        ⟪v, gradHessian f xStar v⟫_ℝ + ⟪v, (gradHessian f y - gradHessian f xStar) v⟫_ℝ := by
      rw [sub_apply, inner_sub_right]; ring
    dsimp only [μ]
    linarith [hcoerc_star v, (abs_le.mp hdiff_in).1]
  have hball_lip : ∀ y ∈ Metric.closedBall xStar r, ‖gradient f y‖ ≤ M * ‖y - xStar‖ := by
    intro y hy
    have h1 := (convex_closedBall xStar r).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ ↦ hgrad_diff w) (fun w hw ↦ (hball w hw).2)
      (Metric.mem_closedBall_self hr_pos.le) hy
    rwa [hgrad_xStar, sub_zero] at h1
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hlim r hr_pos
  have hx_in_ball : ∀ k ≥ K₁, x k ∈ Metric.closedBall xStar r :=
    fun k hk ↦ Metric.mem_closedBall.mpr (hK₁ k hk).le
  set cStep := (1 + Real.sqrt τBar) / μ
  have hcStep_pos : 0 < cStep := div_pos (by positivity) hμ_pos
  have hsk_le_all : ∀ k ≥ K₁, ‖s k‖ ≤ cStep * ‖gradient f (x k)‖ := by
    intro k hk
    by_cases hg : gradient f (x k) = 0
    · rw [(htraj.framework.terminated_branch k hg).1, hg, norm_zero, mul_zero]
    · exact (local_inexact_step_bounds hC2 htraj hμ_pos (hball (x k) (hx_in_ball k hk)).1 hg).1
  have hgrad_tendsto : Tendsto (fun k ↦ ‖gradient f (x k)‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ gradient f (x k)) atTop (𝓝 0) := by
      rw [← hgrad_xStar]; exact hgrad_C1.continuous.continuousAt.tendsto.comp hlim
    simpa using h1.norm
  have hs_tendsto : Tendsto s atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun k ↦ norm_nonneg (s k))
      ((eventually_ge_atTop K₁).mono hsk_le_all) (by simpa using hgrad_tendsto.const_mul cStep))
  have hosc_s := tendsto_segmentOscillation_zero hH_cont.continuousAt hlim hs_tendsto
  have hτBar1_pos : 0 < 1 + τBar := by linarith [htraj.τBar_pos]
  set cPred := (1 / (2 * (1 + τBar) * cStep)) * min (1 / (cStep * (1 + M))) 1
  have hcPred_pos : 0 < cPred :=
    mul_pos (div_pos zero_lt_one (by positivity))
      (lt_min (div_pos zero_lt_one (by positivity)) zero_lt_one)
  obtain ⟨K₂_raw, hK₂_raw⟩ := Metric.tendsto_atTop.mp hosc_s (2 * cPred * (1 - η₂))
    (mul_pos (mul_pos two_pos hcPred_pos) (sub_pos.mpr htraj.framework.params.2.2.2.1))
  set K₂ := max K₁ K₂_raw
  have hvery_succ_K₂ : ∀ k ≥ K₂, gradient f (x k) ≠ 0 → η₂ ≤ acceptRatio f 0 (x k) (s k) := by
    intro k hk hg
    have hk₁ : K₁ ≤ k := (le_max_left _ _).trans hk
    have hsk_le := hsk_le_all k hk₁
    have hg_ge : ‖s k‖ / cStep ≤ ‖gradient f (x k)‖ :=
      (div_le_iff₀ hcStep_pos).mpr (by linarith [hsk_le])
    have hp_raw := basic_predDecrease_ge htraj hM_pos.le (hball (x k) (hx_in_ball k hk₁)).2 hg
    have h1M_ne : 1 + M ≠ 0 := by positivity
    have hmin_ge : min (1 / (cStep * (1 + M))) 1 * ‖s k‖ ≤
        min (‖gradient f (x k)‖ / (1 + M)) (Δ k) := by
      refine le_min ?_ ((mul_le_of_le_one_left (norm_nonneg (s k)) (min_le_right _ _)).trans
        (htraj.framework.step_feasible k))
      exact ((mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg (s k))).trans_eq
        (by field_simp [hcStep_pos.ne', h1M_ne])).trans
        (div_le_div_of_nonneg_right hg_ge (by linarith))
    have hp_ge : cPred * ‖s k‖ ^ 2 ≤ predDecrease f (x k) (s k) := by
      calc cPred * ‖s k‖ ^ 2
          = ((1 / (2 * (1 + τBar))) * (‖s k‖ / cStep)) *
              (min (1 / (cStep * (1 + M))) 1 * ‖s k‖) := by
                simp only [cPred]; field_simp [hcStep_pos.ne', hτBar1_pos.ne']
        _ ≤ ((1 / (2 * (1 + τBar))) * ‖gradient f (x k)‖) *
              min (‖gradient f (x k)‖ / (1 + M)) (Δ k) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hg_ge (by positivity)) hmin_ge
              (by positivity) (by positivity)
        _ ≤ predDecrease f (x k) (s k) := hp_raw
    have hp_pos : 0 < predDecrease f (x k) (s k) := (well_definedness_basic htraj k).1 hg
    have hsk_ne : ‖s k‖ ≠ 0 := norm_ne_zero_iff.mpr fun hz ↦ by
      rw [hz, predDecrease_zero] at hp_pos; exact lt_irrefl 0 hp_pos
    have hsk_sq_pos : 0 < ‖s k‖ ^ 2 := sq_pos_of_ne_zero hsk_ne
    have hrem := abs_sub_quadraticModel_gradHessian_le_half_segmentOscillation
      convex_univ (mem_univ (x k)) (mem_univ (x k + s k)) hH_cont.continuousOn
      (fun _ _ ↦ hC2.differentiable (by decide) _) (fun _ _ ↦ hgrad_diff _)
    rw [show quadraticModel (f (x k)) (gradient f (x k)) (gradHessian f (x k)) (x k) (x k + s k) =
        trModel f (x k) (s k) by
      rw [trModel_def, quadraticModel_def, quadraticModel_def, add_sub_cancel_left, sub_zero]]
      at hrem
    have hsub_eq : |1 - acceptRatio f 0 (x k) (s k)| =
        |f (x k + s k) - trModel f (x k) (s k)| / predDecrease f (x k) (s k) := by
      rw [acceptRatio_zero_theta, one_sub_div hp_pos.ne', abs_div, abs_of_pos hp_pos,
        predDecrease_def, actualDecrease_def, trModel_zero]
      congr 2; ring
    have hosc_lt : segmentOscillation (gradHessian f) (x k) (s k) < 2 * cPred * (1 - η₂) := by
      simpa [Real.dist_eq, abs_of_nonneg (segmentOscillation_nonneg _ _ _)] using
        hK₂_raw k ((le_max_right _ _).trans hk)
    have h2c : 2 * cPred ≠ 0 := by positivity
    have herr_le : |1 - acceptRatio f 0 (x k) (s k)| ≤ 1 - η₂ := by
      rw [hsub_eq]
      calc |f (x k + s k) - trModel f (x k) (s k)| / predDecrease f (x k) (s k)
          ≤ ((1 / 2 : ℝ) * segmentOscillation (gradHessian f) (x k) (s k) * ‖s k‖ ^ 2) /
              (cPred * ‖s k‖ ^ 2) :=
            div_le_div₀ (mul_nonneg (mul_nonneg (by norm_num) (segmentOscillation_nonneg _ _ _))
              (sq_nonneg _)) hrem (mul_pos hcPred_pos hsk_sq_pos) hp_ge
        _ = segmentOscillation (gradHessian f) (x k) (s k) / (2 * cPred) := by
            field_simp [hcPred_pos.ne', hsk_ne]
        _ ≤ (2 * cPred * (1 - η₂)) / (2 * cPred) :=
            div_le_div_of_nonneg_right hosc_lt.le (by positivity)
        _ = 1 - η₂ := by field_simp [h2c]
    linarith [(abs_le.mp herr_le).2]
  set Δlow := Δ K₂
  have hΔlow_pos : 0 < Δlow := htraj.framework.delta_pos K₂
  have hΔ_ge_K₂ : ∀ k ≥ K₂, Δlow ≤ Δ k := by
    intro k hk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      have hn_ge : K₂ ≤ K₂ + n := Nat.le_add_right K₂ n
      rw [show K₂ + (n + 1) = (K₂ + n) + 1 by ring]
      by_cases hg : gradient f (x (K₂ + n)) = 0
      · rw [(htraj.framework.terminated_branch (K₂ + n) hg).2.2]; exact ih hn_ge
      · exact (ih hn_ge).trans
          (htraj.framework.radius_very_succ (K₂ + n) hg (hvery_succ_K₂ (K₂ + n) hn_ge hg)).1
  obtain ⟨K₃, hK₃⟩ := Metric.tendsto_atTop.mp (hgrad_tendsto.const_mul cStep) Δlow hΔlow_pos
  have hcStep_g_lt : ∀ k ≥ K₃, cStep * ‖gradient f (x k)‖ < Δlow := by
    intro k hk
    have hd := hK₃ k hk
    rwa [mul_zero, Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg hcStep_pos.le (norm_nonneg _))] at hd
  set K₀ := max K₂ K₃
  have hiii : ∀ k ≥ K₀,
      (gradHessian f (x k)).IsInvertible ∧
      (∀ sStar : H, IsMinOn (trModel f (x k)) (Metric.closedBall 0 (Δ k)) sStar ↔
        sStar = -(gradHessian f (x k)).inverse (gradient f (x k))) ∧
      max ‖s k‖ ‖-(gradHessian f (x k)).inverse (gradient f (x k))‖ < Δ k := by
    intro k hk
    have hk₁ : K₁ ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans hk)
    have hB_symm : (gradHessian f (x k) : H →ₗ[ℝ] H).IsSymmetric :=
      isSymmetric_gradHessian hC2.contDiffAt le_rfl
    have hB_coerc := (hball (x k) (hx_in_ball k hk₁)).1
    set sN := -(gradHessian f (x k)).inverse (gradient f (x k))
    have hsN_le : ‖sN‖ ≤ cStep * ‖gradient f (x k)‖ := by
      rw [norm_neg]
      exact (norm_inverse_apply_le_of_coercive hμ_pos hB_coerc _).trans
        (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg τBar]) hμ_pos.le)
          (norm_nonneg _))
    have hmax_lt : max ‖s k‖ ‖sN‖ < Δ k :=
      (max_le (hsk_le_all k hk₁) hsN_le).trans_lt
        ((hcStep_g_lt k ((le_max_right _ _).trans hk)).trans_le
          (hΔ_ge_K₂ k ((le_max_left _ _).trans hk)))
    refine ⟨isInvertible_of_coercive hμ_pos hB_coerc, fun sStar ↦ ⟨fun hmin_s ↦ ?_, ?_⟩, hmax_lt⟩
    · have hsN_mem : sN ∈ Metric.closedBall (0 : H) (Δ k) := by
        rw [Metric.mem_closedBall, dist_zero_right]; exact (le_max_right _ _).trans hmax_lt.le
      have hle_m : trModel f (x k) sStar ≤ trModel f (x k) sN := hmin_s hsN_mem
      have hex : quadraticModel (f (x k)) (gradient f (x k)) (gradHessian f (x k)) 0 sStar -
          quadraticModel (f (x k)) (gradient f (x k)) (gradHessian f (x k)) 0 sN =
          (1 / 2 : ℝ) * ⟪sStar - sN, gradHessian f (x k) (sStar - sN)⟫_ℝ :=
        newton_quadraticModel_excess (f (x k)) (gradient f (x k)) hB_symm hμ_pos hB_coerc sStar
      rw [← trModel_def, ← trModel_def] at hex
      have hco : μ * ‖sStar - sN‖ ^ 2 ≤ ⟪sStar - sN, gradHessian f (x k) (sStar - sN)⟫_ℝ :=
        hB_coerc (sStar - sN)
      have hsq_le : ‖sStar - sN‖ ^ 2 ≤ 0 ^ 2 := by
        have : μ * ‖sStar - sN‖ ^ 2 ≤ 0 := by linarith
        nlinarith
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
        (le_of_sq_le_sq hsq_le le_rfl) (norm_nonneg _)))
    · rintro rfl w _
      change trModel f (x k) sN ≤ trModel f (x k) w
      have hex : quadraticModel (f (x k)) (gradient f (x k)) (gradHessian f (x k)) 0 w -
          quadraticModel (f (x k)) (gradient f (x k)) (gradHessian f (x k)) 0 sN =
          (1 / 2 : ℝ) * ⟪w - sN, gradHessian f (x k) (w - sN)⟫_ℝ :=
        newton_quadraticModel_excess (f (x k)) (gradient f (x k)) hB_symm hμ_pos hB_coerc w
      rw [← trModel_def, ← trModel_def] at hex
      have hco : μ * ‖w - sN‖ ^ 2 ≤ ⟪w - sN, gradHessian f (x k) (w - sN)⟫_ℝ :=
        hB_coerc (w - sN)
      nlinarith [sq_nonneg ‖w - sN‖]
  refine ⟨K₀, Δlow, hΔlow_pos, μ, hμ_pos, M, hM_pos,
    fun k hk hg ↦ hvery_succ_K₂ k ((le_max_left _ _).trans hk) hg,
    fun k hk ↦ hΔ_ge_K₂ k ((le_max_left _ _).trans hk), hiii, fun hτ_ev ↦ ?_⟩
  refine ((eventually_ge_atTop K₀).and hτ_ev).mono fun k ⟨hk, hτk⟩ ↦ ?_
  have hk₁ : K₁ ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans hk)
  have hk₂ : K₂ ≤ k := (le_max_left _ _).trans hk
  have hxk_le1 : ‖x k - xStar‖ ≤ 1 := by
    have : dist (x k) xStar ≤ r := Metric.mem_closedBall.mp (hx_in_ball k hk₁)
    exact (dist_eq_norm (x k) xStar ▸ this).trans (min_le_right _ _)
  refine ⟨hxk_le1, ?_⟩
  by_cases hg : gradient f (x k) = 0
  · have hx_const : ∀ n : ℕ, x (n + k) = x k := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [show n + 1 + k = n + k + 1 by ring,
          (htraj.framework.terminated_branch (n + k) (ih ▸ hg)).2.1, ih]
    have hxk_eq : x k = xStar := tendsto_nhds_unique
      (tendsto_const_nhds.congr fun n ↦ (hx_const n).symm)
      ((tendsto_add_atTop_iff_nat k).mpr hlim)
    rw [(htraj.framework.terminated_branch k hg).2.1.trans hxk_eq, sub_self, norm_zero]
    positivity
  · have hρ_ge1 := htraj.framework.params.2.2.1.trans (hvery_succ_K₂ k hk₂ hg)
    have hupd : x (k + 1) = x k + s k := by
      rw [htraj.framework.iterate_update k hg]
      split_ifs with hc
      · rfl
      · exact absurd hρ_ge1 hc
    have hB_coerc := (hball (x k) (hx_in_ball k hk₁)).1
    set sN := -(gradHessian f (x k)).inverse (gradient f (x k))
    have hs_diff := (local_inexact_step_bounds hC2 htraj hμ_pos hB_coerc hg).2
      ((le_max_right _ _).trans_lt (hiii k hk).2.2)
    have hg_lip := hball_lip (x k) (hx_in_ball k hk₁)
    have hinexact_err : ‖s k - sN‖ ≤ (M ^ 2 / μ) * ‖x k - xStar‖ ^ 2 := by
      have hsqrt_le : Real.sqrt (τ k) ≤ ‖gradient f (x k)‖ :=
        (Real.sqrt_le_sqrt hτk).trans_eq (Real.sqrt_sq (norm_nonneg _))
      calc ‖s k - sN‖ ≤ (Real.sqrt (τ k) / μ) * ‖gradient f (x k)‖ := hs_diff
        _ ≤ (‖gradient f (x k)‖ / μ) * ‖gradient f (x k)‖ := by gcongr
        _ = (1 / μ) * ‖gradient f (x k)‖ ^ 2 := by ring
        _ ≤ (1 / μ) * (M * ‖x k - xStar‖) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hg_lip 2)
              (one_div_nonneg.mpr hμ_pos.le)
        _ = (M ^ 2 / μ) * ‖x k - xStar‖ ^ 2 := by ring
    have hnewton_id : x k + sN - xStar =
        (gradHessian f (x k)).inverse
          (gradient f (x k + (xStar - x k)) - gradient f (x k) -
            gradHessian f (x k) (xStar - x k)) := by
      rw [add_sub_cancel, hgrad_xStar, zero_sub]
      have h1 : x k + sN - xStar =
          (x k - xStar) - (gradHessian f (x k)).inverse (gradient f (x k)) := by
        simp only [sN]; abel
      have h2 := (inverse_apply_of_coercive hμ_pos hB_coerc (x k - xStar)).symm
      have h3 : -gradient f (x k) - gradHessian f (x k) (xStar - x k) =
          gradHessian f (x k) (x k - xStar) - gradient f (x k) := by
        rw [show xStar - x k = -(x k - xStar) by abel, map_neg]; abel
      rw [h1, h3, map_sub, ← h2]
    have hnewton_err : ‖x k + sN - xStar‖ ≤
        (1 / μ) * ‖gradient f (x k + (xStar - x k)) - gradient f (x k) -
          gradHessian f (x k) (xStar - x k)‖ := by
      rw [hnewton_id]; exact norm_inverse_apply_le_of_coercive hμ_pos hB_coerc _
    rw [hupd, show x k + s k - xStar = (s k - sN) + (x k + sN - xStar) by abel]
    exact (norm_add_le _ _).trans (add_le_add hinexact_err hnewton_err)

/-- Local fast convergence of the basic inexact trust-region method for merely `C^2` objectives
near a local minimizer `xStar` with positive-definite Hessian `gradHessian f xStar`: eventually
active steps are very successful, radii stay bounded below, Hessians are invertible and exact
subproblem minimizers coincide with unconstrained Newton steps strictly inside the trust region,
and under `τ k ≤ ‖gradient f (x k)‖ ^ 2` the iterates converge Q-superlinearly to `xStar`. -/
theorem tr_local_fast_convergence_merely_c2 {f : H → ℝ}
    {η₁ η₂ γ₁ γ₂ γ₃ τBar : ℝ} {x s : ℕ → H} {Δ τ : ℕ → ℝ} {xStar : H}
    (hC2 : ContDiff ℝ 2 f) (htraj : IsBasicTRTrajectory f η₁ η₂ γ₁ γ₂ γ₃ τBar x s Δ τ)
    (hmin : IsLocalMin f xStar) (hpos : ∀ v : H, v ≠ 0 → 0 < ⟪v, gradHessian f xStar v⟫_ℝ)
    (hlim : Tendsto x atTop (𝓝 xStar)) :
    ∃ K₀ : ℕ, ∃ Δlow > 0,
      (∀ k ≥ K₀, gradient f (x k) ≠ 0 → η₂ ≤ acceptRatio f 0 (x k) (s k)) ∧
      (∀ k ≥ K₀, Δlow ≤ Δ k) ∧
      (∀ k ≥ K₀,
        (gradHessian f (x k)).IsInvertible ∧
        (∀ sStar : H,
          IsMinOn (trModel f (x k)) (Metric.closedBall 0 (Δ k)) sStar ↔
            sStar = -(gradHessian f (x k)).inverse (gradient f (x k))) ∧
        max ‖s k‖ ‖-(gradHessian f (x k)).inverse (gradient f (x k))‖ < Δ k) ∧
      ((∀ᶠ k in atTop, τ k ≤ ‖gradient f (x k)‖ ^ 2) →
        ConvergesQSuperlinearlyTo x xStar) := by
  obtain ⟨K₀, Δlow, hΔlow, μ, hμ_pos, M, _, hi, hii, hiii, herr⟩ :=
    local_fast_master hC2 htraj hmin hpos hlim
  refine ⟨K₀, Δlow, hΔlow, hi, hii, hiii, fun hτ_ev ↦ ?_⟩
  have hgrad_C1 := contDiff_gradient_of_c2 hC2
  have hgrad_diff : Differentiable ℝ (gradient f) := hgrad_C1.differentiable one_ne_zero
  have hH_cont : Continuous (gradHessian f) := by
    rw [show gradHessian f = fderiv ℝ (gradient f) from funext (gradHessian_def f)]
    exact (ContDiff.fderiv_right hgrad_C1 (m := 0) (by decide)).continuous
  let εSeq : ℕ → ℝ := fun k ↦
    (M ^ 2 / μ) * ‖x k - xStar‖ +
      (1 / μ) * segmentOscillation (gradHessian f) (x k) (xStar - x k)
  have hsub_lim : Tendsto (fun k ↦ xStar - x k) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := xStar)).sub hlim
  have hosc := tendsto_segmentOscillation_zero hH_cont.continuousAt hlim hsub_lim
  have hε_lim : Tendsto εSeq atTop (𝓝 0) := by
    have h0 : (M ^ 2 / μ) * (0 : ℝ) + (1 / μ) * (0 : ℝ) = 0 := by ring
    rw [← h0]
    exact ((tendsto_iff_norm_sub_tendsto_zero.mp hlim).const_mul _).add (hosc.const_mul _)
  refine convergesQSuperlinearlyTo_of_eventually_le_mul hε_lim ((herr hτ_ev).mono fun k hk ↦ ?_)
  rw [dist_eq_norm, dist_eq_norm]
  have hosc_bd := norm_grad_sub_gradHessian_le_segmentOscillation
    convex_univ (mem_univ (x k)) (mem_univ (x k + (xStar - x k))) hH_cont.continuousOn
    (fun _ _ ↦ hgrad_diff _)
  calc ‖x (k + 1) - xStar‖
      ≤ (M ^ 2 / μ) * ‖x k - xStar‖ ^ 2 +
          (1 / μ) * (segmentOscillation (gradHessian f) (x k) (xStar - x k) * ‖xStar - x k‖) :=
        hk.2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hosc_bd (by positivity)))
    _ = εSeq k * ‖x k - xStar‖ := by rw [norm_sub_rev xStar (x k)]; simp only [εSeq]; ring

/-- Universal local fast convergence of the basic inexact trust-region method under
`NonconvexAssumptions` near a local minimizer `xStar` with positive-definite Hessian: eventually
active steps are very successful, radii stay bounded below, Hessians are invertible and exact
subproblem minimizers coincide with unconstrained Newton steps strictly inside the trust region,
and under `τ k ≤ ‖gradient f (x k)‖ ^ 2` the iterates converge Q-superlinearly and at order `1 + ν`
whenever `0 < ν`. -/
theorem tr_local_fast_convergence {f : H → ℝ} {ν Lν η₁ η₂ γ₁ γ₂ γ₃ τBar : ℝ}
    {x s : ℕ → H} {Δ τ : ℕ → ℝ} {xStar : H}
    (h : NonconvexAssumptions f ν Lν)
    (htraj : IsBasicTRTrajectory f η₁ η₂ γ₁ γ₂ γ₃ τBar x s Δ τ)
    (hmin : IsLocalMin f xStar) (hpos : ∀ v : H, v ≠ 0 → 0 < ⟪v, gradHessian f xStar v⟫_ℝ)
    (hlim : Tendsto x atTop (𝓝 xStar)) :
    ∃ K₀ : ℕ, ∃ Δlow > 0,
      (∀ k ≥ K₀, gradient f (x k) ≠ 0 → η₂ ≤ acceptRatio f 0 (x k) (s k)) ∧
      (∀ k ≥ K₀, Δlow ≤ Δ k) ∧
      (∀ k ≥ K₀,
        (gradHessian f (x k)).IsInvertible ∧
        (∀ sStar : H,
          IsMinOn (trModel f (x k)) (Metric.closedBall 0 (Δ k)) sStar ↔
            sStar = -(gradHessian f (x k)).inverse (gradient f (x k))) ∧
        max ‖s k‖ ‖-(gradHessian f (x k)).inverse (gradient f (x k))‖ < Δ k) ∧
      ((∀ᶠ k in atTop, τ k ≤ ‖gradient f (x k)‖ ^ 2) →
        ConvergesQSuperlinearlyTo x xStar) ∧
      (0 < ν → (∀ᶠ k in atTop, τ k ≤ ‖gradient f (x k)‖ ^ 2) →
        ∃ C > 0, ∀ᶠ k in atTop, ‖x (k + 1) - xStar‖ ≤ C * ‖x k - xStar‖ ^ (1 + ν)) := by
  obtain ⟨K₀, Δlow, hΔlow, μ, hμ_pos, M, hM_pos, hi, hii, hiii, herr⟩ :=
    local_fast_master h.contDiff htraj hmin hpos hlim
  obtain ⟨_, _, _, _, _, _, hiv⟩ :=
    tr_local_fast_convergence_merely_c2 h.contDiff htraj hmin hpos hlim
  refine ⟨K₀, Δlow, hΔlow, hi, hii, hiii, hiv, fun hν_pos hτ_ev ↦ ?_⟩
  have h1ν_pos : 0 < 1 + ν := by linarith [hν_pos]
  set C := M ^ 2 / μ + constCg ν Lν / μ
  refine ⟨C, add_pos (by positivity) (div_pos h.constCg_pos hμ_pos),
    (herr hτ_ev).mono fun k ⟨hxk_le1, hstep⟩ ↦ ?_⟩
  have hsq_rpow : ‖x k - xStar‖ ^ 2 ≤ ‖x k - xStar‖ ^ (1 + ν) := by
    rw [show ‖x k - xStar‖ ^ 2 = ‖x k - xStar‖ ^ (2 : ℝ) by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
    exact Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hxk_le1 h1ν_pos.le
      (by linarith [h.ν_le_one])
  have hrem_g := model_approximation_grad h (x k) (xStar - x k)
  rw [norm_sub_rev xStar (x k)] at hrem_g
  calc ‖x (k + 1) - xStar‖
      ≤ (M ^ 2 / μ) * ‖x k - xStar‖ ^ (1 + ν) +
          (1 / μ) * (constCg ν Lν * ‖x k - xStar‖ ^ (1 + ν)) :=
        hstep.trans (add_le_add (mul_le_mul_of_nonneg_left hsq_rpow (by positivity))
          (mul_le_mul_of_nonneg_left hrem_g (by positivity)))
    _ = C * ‖x k - xStar‖ ^ (1 + ν) := by simp only [C]; ring

/-- Nonterminating specialization of `tr_local_fast_convergence`: when `gradient f (x k) ≠ 0` at
every iteration, `η₂ ≤ acceptRatio f 0 (x k) (s k)` holds unconditionally for all `k ≥ K₀`. -/
theorem tr_local_fast_convergence_nonterminating {f : H → ℝ}
    {ν Lν η₁ η₂ γ₁ γ₂ γ₃ τBar : ℝ} {x s : ℕ → H} {Δ τ : ℕ → ℝ} {xStar : H}
    (h : NonconvexAssumptions f ν Lν)
    (htraj : IsBasicTRTrajectory f η₁ η₂ γ₁ γ₂ γ₃ τBar x s Δ τ)
    (hactive : ∀ k : ℕ, gradient f (x k) ≠ 0)
    (hmin : IsLocalMin f xStar) (hpos : ∀ v : H, v ≠ 0 → 0 < ⟪v, gradHessian f xStar v⟫_ℝ)
    (hlim : Tendsto x atTop (𝓝 xStar)) :
    ∃ K₀ : ℕ, ∃ Δlow > 0,
      (∀ k ≥ K₀, η₂ ≤ acceptRatio f 0 (x k) (s k)) ∧
      (∀ k ≥ K₀, Δlow ≤ Δ k) ∧
      (∀ k ≥ K₀,
        (gradHessian f (x k)).IsInvertible ∧
        (∀ sStar : H,
          IsMinOn (trModel f (x k)) (Metric.closedBall 0 (Δ k)) sStar ↔
            sStar = -(gradHessian f (x k)).inverse (gradient f (x k))) ∧
        max ‖s k‖ ‖-(gradHessian f (x k)).inverse (gradient f (x k))‖ < Δ k) ∧
      ((∀ᶠ k in atTop, τ k ≤ ‖gradient f (x k)‖ ^ 2) →
        ConvergesQSuperlinearlyTo x xStar) ∧
      (0 < ν → (∀ᶠ k in atTop, τ k ≤ ‖gradient f (x k)‖ ^ 2) →
        ∃ C > 0, ∀ᶠ k in atTop, ‖x (k + 1) - xStar‖ ≤ C * ‖x k - xStar‖ ^ (1 + ν)) := by
  obtain ⟨K₀, Δlow, hΔlow, hi, hii, hiii, hiv, hv⟩ :=
    tr_local_fast_convergence h htraj hmin hpos hlim
  exact ⟨K₀, Δlow, hΔlow, fun k hk ↦ hi k hk (hactive k), hii, hiii, hiv, hv⟩

/-- Global-to-local fast convergence of the basic inexact trust-region method under
`ConvexAssumptions` and global `μ`-strong convexity (`μ > 0`): `xStar` is the unique global
minimizer of `f`, the iterates converge to `xStar` without assuming `x k → xStar` a priori, and all
five local fast convergence properties hold. -/
theorem tr_fast_convergence_strong_convex {f : H → ℝ}
    {ν Lν μ η₁ η₂ γ₁ γ₂ γ₃ τBar : ℝ} {x s : ℕ → H} {Δ τ : ℕ → ℝ} {xStar : H}
    (hcvx : ConvexAssumptions f (x 0) ν Lν) (hμ : 0 < μ) (hstrong : StrongConvexOn univ μ f)
    (htraj : IsBasicTRTrajectory f η₁ η₂ γ₁ γ₂ γ₃ τBar x s Δ τ)
    (hxStar : IsMinOn f univ xStar) :
    minimizerSet f = {xStar} ∧
    Tendsto x atTop (𝓝 xStar) ∧
    ∃ K₀ : ℕ, ∃ Δlow > 0,
      (∀ k ≥ K₀, gradient f (x k) ≠ 0 → η₂ ≤ acceptRatio f 0 (x k) (s k)) ∧
      (∀ k ≥ K₀, Δlow ≤ Δ k) ∧
      (∀ k ≥ K₀,
        (gradHessian f (x k)).IsInvertible ∧
        (∀ sStar : H,
          IsMinOn (trModel f (x k)) (Metric.closedBall 0 (Δ k)) sStar ↔
            sStar = -(gradHessian f (x k)).inverse (gradient f (x k))) ∧
        max ‖s k‖ ‖-(gradHessian f (x k)).inverse (gradient f (x k))‖ < Δ k) ∧
      ((∀ᶠ k in atTop, τ k ≤ ‖gradient f (x k)‖ ^ 2) →
        ConvergesQSuperlinearlyTo x xStar) ∧
      (0 < ν → (∀ᶠ k in atTop, τ k ≤ ‖gradient f (x k)‖ ^ 2) →
        ∃ C > 0, ∀ᶠ k in atTop, ‖x (k + 1) - xStar‖ ≤ C * ‖x k - xStar‖ ^ (1 + ν)) := by
  have huniq : minimizerSet f = {xStar} := by
    ext y
    rw [mem_minimizerSet_iff, mem_singleton_iff]
    refine ⟨fun hy ↦ ?_, fun h ↦ h ▸ hxStar⟩
    have hqg := hstrong.half_mul_norm_sub_sq_le_of_isMin hxStar y
    have hle : f y ≤ f xStar := hy (mem_univ xStar)
    by_contra hne
    have hpos_sq : 0 < (μ / 2) * ‖y - xStar‖ ^ 2 :=
      mul_pos (half_pos hμ) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
    linarith
  have hlim : Tendsto x atTop (𝓝 xStar) := by
    have hgap := tendsto_functionGap_zero_basic hcvx htraj
    have hinf_eq : infValue f = f xStar := infValue_eq_of_mem_minimizerSet hxStar
    have hsq_tendsto : Tendsto (fun k ↦ ‖x k - xStar‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
        (by simpa using hgap.const_mul (2 / μ))
      have hqg := hstrong.half_mul_norm_sub_sq_le_of_isMin hxStar (x k)
      rw [← hinf_eq, mul_comm] at hqg
      exact ((le_div_iff₀ (half_pos hμ)).mpr hqg).trans_eq (by field_simp [hμ.ne'])
    have hcont := Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tendsto
    rw [Real.sqrt_zero] at hcont
    exact tendsto_iff_norm_sub_tendsto_zero.mpr
      (hcont.congr fun k ↦ Real.sqrt_sq (norm_nonneg _))
  have hpos : ∀ v : H, v ≠ 0 → 0 < ⟪v, gradHessian f xStar v⟫_ℝ := by
    have hmono := (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
      (fun z _ ↦ hcvx.nonconvex.hasGradientAt z)).mp hstrong
    intro v hv
    let φ : ℝ → ℝ := fun t ↦ ⟪v, gradient f (xStar + t • v)⟫_ℝ
    have hφ_deriv : HasDerivAt φ ⟪v, gradHessian f xStar v⟫_ℝ 0 := by
      have hline : HasDerivAt (fun t : ℝ ↦ xStar + t • v) v 0 := by
        simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add xStar
      have hg0 : HasFDerivAt (gradient f) (gradHessian f xStar) (xStar + (0 : ℝ) • v) := by
        simpa using hcvx.nonconvex.hasFDerivAt_gradient xStar
      exact (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt 0
        (by simpa only [Function.comp_def] using hg0.comp_hasDerivAt 0 hline)
    have hlb : ∀ᶠ t in 𝓝[>] (0 : ℝ), μ * ‖v‖ ^ 2 ≤ t⁻¹ • (φ (0 + t) - φ 0) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_pos : 0 < t := ht
      have hm := hmono xStar (mem_univ _) (xStar + t • v) (mem_univ _)
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow,
        inner_smul_right] at hm
      have h1 : μ * (t * ‖v‖ ^ 2) ≤ ⟪gradient f (xStar + t • v) - gradient f xStar, v⟫_ℝ :=
        by nlinarith
      have hsub : φ (0 + t) - φ 0 = ⟪gradient f (xStar + t • v) - gradient f xStar, v⟫_ℝ := by
        simp only [φ, zero_add, zero_smul, add_zero, ← inner_sub_right]
        exact real_inner_comm _ v
      rw [hsub, smul_eq_mul]
      exact ((by field_simp [ht_pos.ne'] : μ * ‖v‖ ^ 2 = t⁻¹ * (μ * (t * ‖v‖ ^ 2))).trans_le
        (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr ht_pos.le)))
    exact lt_of_lt_of_le (mul_pos hμ (sq_pos_of_pos (norm_pos_iff.mpr hv)))
      (ge_of_tendsto hφ_deriv.tendsto_slope_zero_right hlb)
  exact ⟨huniq, hlim,
    tr_local_fast_convergence hcvx.nonconvex htraj (hxStar.isLocalMin univ_mem) hpos hlim⟩

end LocalFastConvergence

end Papers.arxiv_2607_19647
