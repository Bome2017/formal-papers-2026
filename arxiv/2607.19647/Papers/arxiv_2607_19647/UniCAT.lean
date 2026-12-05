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
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Analysis of the Exact UniCAT Method (`arXiv:2607.19647`, Section 5)

Universal complexity and local fast convergence analysis of the exact universal consistently
adaptive trust-region (UniCAT) method across nonconvex, convex, and locally strongly convex
regimes without uniform Hessian boundedness.

## Main declarations

- **Nonconvex regime**: `constATheta`, `constKTheta`, `constDEps`, `constDeltaEps`, `constCCAT`,
  `kCATNcvx`, `cat_gradient_control`, `cat_nonconvex_radius_lower_bound`,
  `cat_nonconvex_complexity`, `norm_gradient_le_at_kCATNcvx`.
- **Convex regime**: `constRTheta`, `constBetaCAT`, `cat_small_radii_accepted`,
  `cat_convex_complexity_explicit`, `cat_convex_complexity`, `tendsto_functionGap_zero_cat`.
- **Local fast convergence**: `tr_local_fast_convergence_cat_merely_c2`,
  `tr_local_fast_convergence_cat`, `tr_local_fast_convergence_cat_nonterminating`,
  `cat_fast_convergence_strong_convex`.

## Source correspondence

Clemens Sirotenko, *"On the Universality of Simple Trust-Region Algorithms"*, `arXiv:2607.19647`
(`arxiv_submission1.tex`):
- `\label{lem:cat_gradient_control}`: `constATheta`, `constKTheta`, `cat_gradient_control`.
- `\label{lem:cat_nonconvex_radius_lower_bound}`: `constDEps`, `constDeltaEps`,
  `cat_nonconvex_radius_lower_bound`.
- `\label{thm:cat_nonconvex_complexity}`: `constCCAT`, `kCATNcvx`, `cat_nonconvex_complexity`,
  `norm_gradient_le_at_kCATNcvx`.
- `\label{lem:cat_small_radii_accepted}`: `constRTheta`, `constBetaCAT`,
  `cat_small_radii_accepted`.
- `\label{thm:cat_convex_complexity}`: `cat_convex_complexity_explicit`, `cat_convex_complexity`,
  `tendsto_functionGap_zero_cat`.
- `\label{thm:tr_local_fast_convergence_cat}` (and `C^2` remark):
  `tr_local_fast_convergence_cat_merely_c2`, `tr_local_fast_convergence_cat`,
  `tr_local_fast_convergence_cat_nonterminating`, `cat_fast_convergence_strong_convex`.

## Formalization Notes

None.
-/

public section

open Filter Optimization PaperLib.Optimization.FirstOrder Set
open scoped Gradient InnerProductSpace Topology

namespace Papers.arxiv_2607_19647

section NonconvexConstants

/-- Gradient-regularized ratio contraction factor `a_ϑ = η₂ * ϑ / (1 - η₂)`. -/
noncomputable def constATheta (ϑ η₂ : ℝ) : ℝ := η₂ * ϑ / (1 - η₂)

theorem constATheta_def (ϑ η₂ : ℝ) : constATheta ϑ η₂ = η₂ * ϑ / (1 - η₂) := by rfl

theorem constATheta_lt_one {ϑ η₂ : ℝ} (hϑ : 0 ≤ ϑ) (hη₂ : η₂ < 1 / (1 + ϑ)) :
    constATheta ϑ η₂ < 1 := by
  have h1ϑ : 0 < 1 + ϑ := by linarith
  have hmul : η₂ * (1 + ϑ) < 1 := (lt_div_iff₀ h1ϑ).mp hη₂
  have hη₂_lt : η₂ < 1 := hη₂.trans_le ((div_le_one h1ϑ).mpr (by linarith))
  rw [constATheta_def, div_lt_one (sub_pos.mpr hη₂_lt)]; linarith

/-- Trial-gradient Hölder bound constant `K_ϑ = (C_g + 2 * C_f / (1 - η₂)) / (1 - a_ϑ)`. -/
noncomputable def constKTheta (ν Lν ϑ η₂ : ℝ) : ℝ :=
  (constCg ν Lν + 2 * constCf ν Lν / (1 - η₂)) / (1 - constATheta ϑ η₂)

theorem constKTheta_def (ν Lν ϑ η₂ : ℝ) :
    constKTheta ν Lν ϑ η₂ =
      (constCg ν Lν + 2 * constCf ν Lν / (1 - η₂)) / (1 - constATheta ϑ η₂) := by rfl

theorem constKTheta_pos {ν Lν ϑ η₂ : ℝ} (hLν : 0 < Lν) (hν : 0 ≤ ν)
    (hϑ : 0 ≤ ϑ) (hη₂ : η₂ < 1 / (1 + ϑ)) : 0 < constKTheta ν Lν ϑ η₂ := by
  have hCg : 0 < constCg ν Lν := div_pos hLν (by linarith)
  have hCf : 0 < constCf ν Lν := div_pos hLν (mul_pos (by linarith) (by linarith))
  have hη₂_lt : η₂ < 1 := hη₂.trans_le ((div_le_one (by linarith)).mpr (by linarith))
  rw [constKTheta_def]
  exact div_pos (add_pos hCg (div_pos (mul_pos two_pos hCf) (sub_pos.mpr hη₂_lt)))
    (sub_pos.mpr (constATheta_lt_one hϑ hη₂))

/-- Step-length scale `d_ε = (ε / K_ϑ) ^ (1 / (1 + ν))` for stationarity tolerance `ε`. -/
noncomputable def constDEps (ν Lν ϑ η₂ ε : ℝ) : ℝ :=
  (ε / constKTheta ν Lν ϑ η₂) ^ (1 / (1 + ν))

theorem constDEps_def (ν Lν ϑ η₂ ε : ℝ) :
    constDEps ν Lν ϑ η₂ ε = (ε / constKTheta ν Lν ϑ η₂) ^ (1 / (1 + ν)) := by rfl

/-- Nonconvex trust-region radius lower bound `δ_ε = min Δ₀ (γ₁ * d_ε)`. -/
noncomputable def constDeltaEps (ν Lν ϑ η₂ γ₁ Δ₀ ε : ℝ) : ℝ :=
  min Δ₀ (γ₁ * constDEps ν Lν ϑ η₂ ε)

theorem constDeltaEps_def (ν Lν ϑ η₂ γ₁ Δ₀ ε : ℝ) :
    constDeltaEps ν Lν ϑ η₂ γ₁ Δ₀ ε = min Δ₀ (γ₁ * constDEps ν Lν ϑ η₂ ε) := by rfl

/-- Nonconvex complexity constant `C_CAT = 2 * F₀ * K_ϑ ^ α / (η₁ * γ₁ * ϑ)`. -/
noncomputable def constCCAT (ν Lν ϑ η₁ η₂ γ₁ F₀ : ℝ) : ℝ :=
  2 * F₀ * (constKTheta ν Lν ϑ η₂) ^ constAlpha ν / (η₁ * γ₁ * ϑ)

theorem constCCAT_def (ν Lν ϑ η₁ η₂ γ₁ F₀ : ℝ) :
    constCCAT ν Lν ϑ η₁ η₂ γ₁ F₀ =
      2 * F₀ * (constKTheta ν Lν ϑ η₂) ^ constAlpha ν / (η₁ * γ₁ * ϑ) := by rfl

/-- First iteration index `k = sInf { k : ℕ | ψ_k ≤ ε }` at which `psiGrad f (x k) (s k) ≤ ε`. -/
noncomputable def kCATNcvx {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (f : H → ℝ) (x s : ℕ → H) (ε : ℝ) : ℕ :=
  sInf { k : ℕ | psiGrad f (x k) (s k) ≤ ε }

theorem kCATNcvx_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (f : H → ℝ) (x s : ℕ → H) (ε : ℝ) :
    kCATNcvx f x s ε = sInf { k : ℕ | psiGrad f (x k) (s k) ≤ ε } := by rfl

end NonconvexConstants

section NonconvexComplexity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma norm_grad_add_le_of_kkt {f : H → ℝ} {x s : H} {Δ lam rem : ℝ}
    (hKKT : IsSymmBallKKT (gradHessian f x) (gradient f x) Δ s lam)
    (hrem : ‖gradient f (x + s) - gradient f x - gradHessian f x s‖ ≤ rem) :
    ‖gradient f (x + s)‖ ≤ lam * ‖s‖ + rem := by
  have hsplit : gradient f (x + s) = (gradient f (x + s) - gradient f x - gradHessian f x s) +
      (gradient f x + gradHessian f x s) := by abel
  have htri := norm_add_le (gradient f (x + s) - gradient f x - gradHessian f x s)
    (gradient f x + gradHessian f x s)
  rw [← hsplit, hKKT.norm_grad_add_apply_eq] at htri; linarith

private lemma exists_kkt_of_unicat {f : H → ℝ} {ϑ η₁ η₂ γ₁ γ₂ γ₃ : ℝ} {x s : ℕ → H} {Δ : ℕ → ℝ}
    (hsymm : ∀ z, (gradHessian f z : H →ₗ[ℝ] H).IsSymmetric)
    (htraj : IsUniCATTrajectory f ϑ η₁ η₂ γ₁ γ₂ γ₃ x s Δ) (k : ℕ) (hg : gradient f (x k) ≠ 0) :
    ∃ lam : ℝ, IsSymmBallKKT (gradHessian f (x k)) (gradient f (x k)) (Δ k) (s k) lam ∧
      predDecrease f (x k) (s k) =
        (1 / 2 : ℝ) * ⟪s k, gradHessian f (x k) (s k)⟫_ℝ + lam * ‖s k‖ ^ 2 := by
  have hs_mem : s k ∈ Metric.closedBall (0 : H) (Δ k) := by
    rw [Metric.mem_closedBall, dist_zero_right]; exact htraj.framework.step_feasible k
  obtain ⟨lam, hKKT⟩ := (isMinOn_closedBall_quadraticModel_iff_exists_isSymmBallKKT (f (x k))
    (hsymm (x k)) (gradient f (x k)) (htraj.framework.delta_pos k) (s k)).mp
    ⟨hs_mem, htraj.subproblem_exact k hg⟩
  refine ⟨lam, hKKT, ?_⟩
  have hex := quadraticModel_self_sub_eq_of_isSymmBallKKT (f (x k)) hKKT
  have hsh : ⟪s k, (gradHessian f (x k) + lam • ContinuousLinearMap.id ℝ H) (s k)⟫_ℝ =
      ⟪s k, gradHessian f (x k) (s k)⟫_ℝ + lam * ‖s k‖ ^ 2 := by
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_right,
      inner_smul_right, real_inner_self_eq_norm_sq]
  rw [predDecrease_def, trModel_zero, trModel_def]; linarith

/-- Trial-point gradient control for exact subproblem solves with regularized acceptance ratio:
if `η₂ < 1 / (1 + ϑ)` and either `‖s k‖ < Δ k` or `acceptRatio f ϑ (x k) (s k) < η₂`, then
`‖∇ f (x k + s k)‖ ≤ constKTheta ν Lν ϑ η₂ * ‖s k‖ ^ (1 + ν)`. -/
theorem cat_gradient_control {f : H → ℝ} {ν Lν ϑ η₁ η₂ γ₁ γ₂ γ₃ : ℝ} {x s : ℕ → H} {Δ : ℕ → ℝ}
    (h : NonconvexAssumptions f ν Lν) (htraj : IsUniCATTrajectory f ϑ η₁ η₂ γ₁ γ₂ γ₃ x s Δ)
    (hη₂ : η₂ < 1 / (1 + ϑ)) (k : ℕ)
    (hcond : ‖s k‖ < Δ k ∨ acceptRatio f ϑ (x k) (s k) < η₂) :
    ‖gradient f (x k + s k)‖ ≤ constKTheta ν Lν ϑ η₂ * ‖s k‖ ^ (1 + ν) := by
  have hp := htraj.framework.params
  have hη₂_pos : 0 < η₂ := lt_of_lt_of_le hp.2.1 hp.2.2.1
  have h1_sub_η₂ : 0 < 1 - η₂ := sub_pos.mpr hp.2.2.2.1
  have h1_sub_a : 0 < 1 - constATheta ϑ η₂ := sub_pos.mpr (constATheta_lt_one htraj.ϑ_pos.le hη₂)
  by_cases hg : gradient f (x k) = 0
  · rw [(htraj.framework.terminated_branch k hg).1, add_zero, hg, norm_zero,
      Real.zero_rpow h.one_add_nu_pos.ne', mul_zero]
  · obtain ⟨lam, hKKT, _⟩ := exists_kkt_of_unicat h.isSymmetric_gradHessian htraj k hg
    have hpred_lam : (1 / 2 : ℝ) * lam * ‖s k‖ ^ 2 ≤ predDecrease f (x k) (s k) := by
      rw [predDecrease_def, trModel_zero, trModel_def]
      exact half_lam_mul_norm_sq_le_sub_quadraticModel_of_isSymmBallKKT (f (x k)) hKKT
    have hgrad_tri := norm_grad_add_le_of_kkt hKKT (model_approximation_grad h (x k) (s k))
    rcases hcond with hlt | hrho
    · rw [hKKT.lam_eq_zero_of_lt hlt, zero_mul, zero_add] at hgrad_tri
      have ha_nn : 0 ≤ constATheta ϑ η₂ :=
        div_nonneg (mul_nonneg hη₂_pos.le htraj.ϑ_pos.le) h1_sub_η₂.le
      have hCg_le : constCg ν Lν ≤ constKTheta ν Lν ϑ η₂ := by
        rw [constKTheta_def, le_div_iff₀ h1_sub_a]
        have hcf_nn := div_nonneg (mul_nonneg zero_le_two h.constCf_pos.le) h1_sub_η₂.le
        nlinarith [h.constCg_pos]
      exact hgrad_tri.trans
        (mul_le_mul_of_nonneg_right hCg_le (Real.rpow_nonneg (norm_nonneg _) _))
    · have hs_pos : 0 < ‖s k‖ := by
        by_contra hle
        have hs0 : s k = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hle) (norm_nonneg _))
        have hp_pos := predDecrease_pos_of_inexact (s := s k) (sStar := s k)
          (htraj.framework.delta_pos k) hg le_rfl (htraj.subproblem_exact k hg) (by simp)
        rw [hs0, predDecrease_zero] at hp_pos; exact lt_irrefl 0 hp_pos
      rw [acceptRatio_def] at hrho
      have hact_lt := (div_lt_iff₀ ((well_definedness_unicat htraj k).1 hg)).mp hrho
      have hact_ge : predDecrease f (x k) (s k) - constCf ν Lν * ‖s k‖ ^ (2 + ν) ≤
          actualDecrease f (x k) (s k) := by
        linarith [actualDecrease_sub_predDecrease f (x k) (s k),
          (abs_le.mp (model_approximation_func h (x k) (s k))).2]
      have hrpow_split : ‖s k‖ ^ (2 + ν) = ‖s k‖ ^ (1 + ν) * ‖s k‖ := by
        rw [show (2 : ℝ) + ν = (1 + ν) + 1 by ring, Real.rpow_add hs_pos (1 + ν) 1, Real.rpow_one]
      have hterm : η₂ * ((ϑ / 2) * psiGrad f (x k) (s k) * ‖s k‖) ≤
          (η₂ * ϑ / 2) * ‖gradient f (x k + s k)‖ * ‖s k‖ := by
        have hm := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (psiGrad_le_right f (x k) (s k))
            (mul_nonneg hη₂_pos.le (div_nonneg htraj.ϑ_pos.le zero_le_two))) hs_pos.le
        linarith
      have hcomb : ((lam * ‖s k‖) * ((1 - η₂) / 2)) * ‖s k‖ ≤
          (constCf ν Lν * ‖s k‖ ^ (1 + ν) + (η₂ * ϑ / 2) * ‖gradient f (x k + s k)‖) * ‖s k‖ := by
        have hpm := mul_le_mul_of_nonneg_left hpred_lam h1_sub_η₂.le
        have hl : ((lam * ‖s k‖) * ((1 - η₂) / 2)) * ‖s k‖ =
            (1 - η₂) * ((1 / 2 : ℝ) * lam * ‖s k‖ ^ 2) := by ring
        rw [hl, add_mul, mul_assoc (constCf ν Lν), ← hrpow_split]; linarith
      have hlam_s : lam * ‖s k‖ ≤ (2 * constCf ν Lν / (1 - η₂)) * ‖s k‖ ^ (1 + ν) +
          constATheta ϑ η₂ * ‖gradient f (x k + s k)‖ := by
        rw [constATheta_def]
        refine ((le_div_iff₀ (half_pos h1_sub_η₂)).mpr
          (le_of_mul_le_mul_right hcomb hs_pos)).trans_eq ?_
        field_simp [h1_sub_η₂.ne']
      rw [constKTheta_def, div_mul_eq_mul_div, le_div_iff₀ h1_sub_a]
      linarith [hgrad_tri, hlam_s]

/-- Lower bounds on trust-region radii and step norms while `ψ_n ≥ ε`: if `ε > 0` and
`ε ≤ psiGrad f (x n) (s n)` for all `n ≤ k`, then `constDeltaEps ≤ Δ n` for all `n ≤ k + 1` and
`constDeltaEps ≤ ‖s n‖` for all `n ≤ k`. -/
theorem cat_nonconvex_radius_lower_bound {f : H → ℝ} {ν Lν ϑ η₁ η₂ γ₁ γ₂ γ₃ : ℝ}
    {x s : ℕ → H} {Δ : ℕ → ℝ} (h : NonconvexAssumptions f ν Lν)
    (htraj : IsUniCATTrajectory f ϑ η₁ η₂ γ₁ γ₂ γ₃ x s Δ) (hη₂ : η₂ < 1 / (1 + ϑ))
    {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hpsi : ∀ n ≤ k, ε ≤ psiGrad f (x n) (s n)) :
    (∀ n ≤ k + 1, constDeltaEps ν Lν ϑ η₂ γ₁ (Δ 0) ε ≤ Δ n) ∧
      (∀ n ≤ k, constDeltaEps ν Lν ϑ η₂ γ₁ (Δ 0) ε ≤ ‖s n‖) := by
  have hp := htraj.framework.params
  have hK_pos := constKTheta_pos h.Lν_pos h.ν_nonneg htraj.ϑ_pos.le hη₂
  have hd_pos : 0 < constDEps ν Lν ϑ η₂ ε := Real.rpow_pos_of_pos (div_pos hε hK_pos) _
  have hδ_le_d : constDeltaEps ν Lν ϑ η₂ γ₁ (Δ 0) ε ≤ constDEps ν Lν ϑ η₂ ε :=
    (min_le_right _ _).trans
      (mul_le_of_le_one_left hd_pos.le (hp.2.2.2.2.2.1.trans hp.2.2.2.2.2.2.1.le))
  have hstep_ge_d : ∀ n ≤ k, (‖s n‖ < Δ n ∨ acceptRatio f ϑ (x n) (s n) < η₂) →
      constDEps ν Lν ϑ η₂ ε ≤ ‖s n‖ := fun n hn hcond ↦ by
    have hε_le := (hpsi n hn).trans ((psiGrad_le_right f (x n) (s n)).trans
      (cat_gradient_control h htraj hη₂ n hcond))
    have hrp := Real.rpow_le_rpow (div_pos hε hK_pos).le
      ((div_le_iff₀ hK_pos).mpr (by linarith)) (one_div_nonneg.mpr h.one_add_nu_pos.le)
    rwa [← constDEps_def, ← Real.rpow_mul (norm_nonneg _),
      mul_one_div_cancel h.one_add_nu_pos.ne', Real.rpow_one] at hrp
  have hΔ_lb : ∀ n ≤ k + 1, constDeltaEps ν Lν ϑ η₂ γ₁ (Δ 0) ε ≤ Δ n := by
    intro n hn; induction n with
    | zero => exact min_le_left _ _
    | succ n ih =>
      have hn_le : n ≤ k := Nat.le_of_succ_le_succ hn
      have hg_ne : gradient f (x n) ≠ 0 := fun hg0 ↦ by
        have h0 := psiGrad_le_left f (x n) (s n); rw [hg0, norm_zero] at h0; linarith [hpsi n hn_le]
      rcases lt_or_ge (acceptRatio f ϑ (x n) (s n)) η₂ with hrho | hrho
      · have hΔn_ge := (hstep_ge_d n hn_le (Or.inr hrho)).trans (htraj.framework.step_feasible n)
        have hnext : γ₁ * Δ n ≤ Δ (n + 1) := by
          rcases lt_or_ge (acceptRatio f ϑ (x n) (s n)) η₁ with h1 | h1
          · exact (htraj.framework.radius_unsucc n hg_ne h1).1
          · exact (mul_le_mul_of_nonneg_right hp.2.2.2.2.2.1
              (htraj.framework.delta_pos n).le).trans
              (htraj.framework.radius_succ_not_very n hg_ne h1 hrho).1
        exact (min_le_right _ _).trans
          ((mul_le_mul_of_nonneg_left hΔn_ge hp.2.2.2.2.1.le).trans hnext)
      · exact (ih (Nat.le_succ_of_le hn_le)).trans
          (htraj.framework.radius_very_succ n hg_ne hrho).1
  refine ⟨hΔ_lb, fun n hn ↦ ?_⟩
  rcases (htraj.framework.step_feasible n).lt_or_eq with hlt | heq
  · exact hδ_le_d.trans (hstep_ge_d n hn (Or.inl hlt))
  · exact heq.symm ▸ hΔ_lb n (Nat.le_succ_of_le hn)

private lemma succFinset_drop_sum_le {f : H → ℝ} {ν Lν ϑ η₁ η₂ γ₁ γ₂ γ₃ ε : ℝ}
    {x s : ℕ → H} {Δ : ℕ → ℝ} (h : NonconvexAssumptions f ν Lν)
    (htraj : IsUniCATTrajectory f ϑ η₁ η₂ γ₁ γ₂ γ₃ x s Δ)
    (hη₂ : η₂ < 1 / (1 + ϑ)) (hε : 0 < ε) (K : ℕ) (hpsi : ∀ n < K, ε ≤ psiGrad f (x n) (s n)) :
    ((succFinset f ϑ η₁ x s K).card : ℝ) *
        ((η₁ * ϑ / 2) * ε * constDeltaEps ν Lν ϑ η₂ γ₁ (Δ 0) ε) ≤ f (x 0) - infValue f := by
  classical
  let δ := constDeltaEps ν Lν ϑ η₂ γ₁ (Δ 0) ε
  let c := (η₁ * ϑ / 2) * ε * δ
  rcases Nat.eq_zero_or_pos K with rfl | hK_pos
  · simp only [succFinset_def, Finset.range_zero, Finset.filter_empty, Finset.card_empty,
      Nat.cast_zero, zero_mul]
    exact sub_nonneg.mpr (infValue_le h.bddBelow (x 0))
  · have hlb := cat_nonconvex_radius_lower_bound h htraj hη₂ hε (k := K - 1)
      (fun n hn ↦ hpsi n (by omega))
    have hδ_pos : 0 < δ := lt_min htraj.framework.delta_zero_pos
      (mul_pos htraj.framework.params.2.2.2.2.1 (Real.rpow_pos_of_pos (div_pos hε
        (constKTheta_pos h.Lν_pos h.ν_nonneg htraj.ϑ_pos.le hη₂)) _))
    have hstep : ∀ n < K,
        (if isSuccessful f ϑ η₁ x s n then c else 0) ≤ f (x n) - f (x (n + 1)) := by
      intro n hn; split_ifs with hsn
      · have hr := hsn.2; rw [acceptRatio_def] at hr
        have hact := (le_div_iff₀ ((well_definedness_unicat htraj n).1 hsn.1)).mp hr
        have hp_pos := predDecrease_pos_of_inexact (s := s n) (sStar := s n)
          (htraj.framework.delta_pos n) hsn.1 le_rfl (htraj.subproblem_exact n hsn.1) (by simp)
        have hupd : x (n + 1) = x n + s n := by
          rw [htraj.framework.iterate_update n hsn.1]; split_ifs with hc
          · rfl
          · exact absurd hsn.2 hc
        have hprod : ε * δ ≤ psiGrad f (x n) (s n) * ‖s n‖ :=
          mul_le_mul (hpsi n hn) (hlb.2 n (by omega)) hδ_pos.le (psiGrad_nonneg f (x n) (s n))
        have hη₁_nn : 0 ≤ η₁ := htraj.framework.params.2.1.le
        have hc_le : c ≤ η₁ * ((ϑ / 2) * psiGrad f (x n) (s n) * ‖s n‖) := by
          have hm := mul_le_mul_of_nonneg_left hprod
            (mul_nonneg hη₁_nn (div_nonneg htraj.ϑ_pos.le zero_le_two))
          dsimp only [c]; linarith
        have hp_mul_nn : 0 ≤ η₁ * predDecrease f (x n) (s n) := mul_nonneg hη₁_nn hp_pos.le
        rw [actualDecrease_def, ← hupd, mul_add] at hact; linarith
      · linarith [(well_definedness_unicat htraj n).2.1]
    have htel : ∑ n ∈ Finset.range K, (f (x n) - f (x (n + 1))) = f (x 0) - f (x K) := by
      simpa only [neg_sub_neg] using Finset.sum_range_sub (fun n ↦ -f (x n)) K
    have hite : (∑ n ∈ Finset.range K, if isSuccessful f ϑ η₁ x s n then c else 0) =
        ((succFinset f ϑ η₁ x s K).card : ℝ) * c := by
      rw [← Finset.sum_filter]
      have heq : (Finset.range K).filter (fun n ↦ isSuccessful f ϑ η₁ x s n) =
          succFinset f ϑ η₁ x s K := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range, mem_succFinset_iff]
      rw [heq, Finset.sum_const, nsmul_eq_mul]
    have hsum : ((succFinset f ϑ η₁ x s K).card : ℝ) * c ≤ f (x 0) - f (x K) := by
      rw [← hite, ← htel]
      exact Finset.sum_le_sum fun n hn ↦ hstep n (Finset.mem_range.mp hn)
    dsimp only [c, δ] at hsum; linarith [infValue_le h.bddBelow (x K)]

/-- Universal first-order iteration complexity in the nonconvex regime: for every `ε > 0`, the
stationarity threshold `ψ_k ≤ ε` is attained in finitely many iterations, and for
`0 < ε ≤ (Δ 0 / γ₁) ^ (1 + ν) * constKTheta ν Lν ϑ η₂` the hitting index `kCATNcvx f x s ε`
satisfies the explicit `O(ε^{-(2+ν)/(1+ν)})` complexity bound. -/
theorem cat_nonconvex_complexity {f : H → ℝ} {ν Lν ϑ η₁ η₂ γ₁ γ₂ γ₃ : ℝ}
    {x s : ℕ → H} {Δ : ℕ → ℝ} (h : NonconvexAssumptions f ν Lν)
    (htraj : IsUniCATTrajectory f ϑ η₁ η₂ γ₁ γ₂ γ₃ x s Δ) (hη₂ : η₂ < 1 / (1 + ϑ)) :
    (∀ ε > 0, { k : ℕ | psiGrad f (x k) (s k) ≤ ε }.Nonempty) ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ (Δ 0 / γ₁) ^ (1 + ν) * constKTheta ν Lν ϑ η₂ →
      (kCATNcvx f x s ε : ℝ) ≤
        (1 + Real.log γ₃ / |Real.log γ₂|) *
            (constCCAT ν Lν ϑ η₁ η₂ γ₁ (f (x 0) - infValue f) /
              ε ^ ((2 + ν) / (1 + ν))) +
          (1 / |Real.log γ₂|) *
            logPos (Δ 0 * (constKTheta ν Lν ϑ η₂) ^ constAlpha ν /
              (γ₁ * ε ^ constAlpha ν))) ∧
    (∃ C > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      (kCATNcvx f x s ε : ℝ) ≤ C * ε ^ (-((2 + ν) / (1 + ν)))) := by
  have hp := htraj.framework.params
  have hη₁_pos : 0 < η₁ := hp.2.1
  have hγ₁_pos : 0 < γ₁ := hp.2.2.2.2.1
  have hlogγ₂_pos : 0 < |Real.log γ₂| :=
    abs_pos.mpr (Real.log_neg (lt_of_lt_of_le hγ₁_pos hp.2.2.2.2.2.1) hp.2.2.2.2.2.2.1).ne
  have hfac_nn : 0 ≤ 1 + Real.log γ₃ / |Real.log γ₂| := by
    linarith [div_nonneg (Real.log_nonneg hp.2.2.2.2.2.2.2) hlogγ₂_pos.le]
  let Kϑ := constKTheta ν Lν ϑ η₂
  let α := constAlpha ν
  let F₀ := f (x 0) - infValue f
  have hKϑ_pos : 0 < Kϑ := constKTheta_pos h.Lν_pos h.ν_nonneg htraj.ϑ_pos.le hη₂
  have hCCAT_nn : 0 ≤ constCCAT ν Lν ϑ η₁ η₂ γ₁ F₀ := by
    rw [constCCAT_def]
    exact div_nonneg (mul_nonneg (mul_nonneg zero_le_two
      (sub_nonneg.mpr (infValue_le h.bddBelow (x 0)))) (Real.rpow_nonneg hKϑ_pos.le _))
      (mul_pos (mul_pos hη₁_pos hγ₁_pos) htraj.ϑ_pos).le
  have hne_all : ∀ ε > 0, { k : ℕ | psiGrad f (x k) (s k) ≤ ε }.Nonempty := by
    intro ε hε; by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hgt : ∀ n : ℕ, ε < psiGrad f (x n) (s n) := fun n ↦ by
      by_contra hle; have hm : n ∈ { k : ℕ | psiGrad f (x k) (s k) ≤ ε } := not_lt.mp hle
      rw [hempty] at hm; exact hm
    have hactive : ∀ n : ℕ, gradient f (x n) ≠ 0 := fun n hg0 ↦ by
      have h0 := psiGrad_le_left f (x n) (s n); rw [hg0, norm_zero] at h0; linarith [hgt n]
    have hη₁_upper : η₁ < 1 / (1 + ϑ / 2) := (hp.2.2.1.trans_lt hη₂).trans
      (one_div_lt_one_div_of_lt (by linarith [htraj.ϑ_pos]) (by linarith [htraj.ϑ_pos]))
    have hinf := (infinite_successful_set_unicat h htraj hη₁_upper).resolve_left
      (not_exists.mpr hactive)
    let δ := constDeltaEps ν Lν ϑ η₂ γ₁ (Δ 0) ε
    have hδ_pos : 0 < δ := lt_min htraj.framework.delta_zero_pos
      (mul_pos hγ₁_pos (Real.rpow_pos_of_pos (div_pos hε hKϑ_pos) _))
    let c := (η₁ * ϑ / 2) * ε * δ
    have hc_pos : 0 < c :=
      mul_pos (mul_pos (div_pos (mul_pos hη₁_pos htraj.ϑ_pos) two_pos) hε) hδ_pos
    obtain ⟨N, hN⟩ := exists_nat_gt (F₀ / c)
    obtain ⟨t, ht_sub, ht_card⟩ := hinf.exists_subset_card_eq N
    let M := t.sup id + 1
    have ht_s : t ⊆ succFinset f ϑ η₁ x s M := fun j hj ↦
      mem_succFinset_iff.mpr ⟨Nat.lt_succ_of_le (Finset.le_sup (f := id) hj), ht_sub hj⟩
    have hcard_ge : (N : ℝ) ≤ (succFinset f ϑ η₁ x s M).card := by
      exact_mod_cast (ht_card ▸ Finset.card_le_card ht_s)
    have hsum := succFinset_drop_sum_le h htraj hη₂ hε M (fun n _ ↦ (hgt n).le)
    change ((succFinset f ϑ η₁ x s M).card : ℝ) * c ≤ F₀ at hsum
    linarith [(div_lt_iff₀ hc_pos).mp hN, mul_le_mul_of_nonneg_right hcard_ge hc_pos.le]
  have hexplicit : ∀ ε : ℝ, 0 < ε → ε ≤ (Δ 0 / γ₁) ^ (1 + ν) * Kϑ →
      (kCATNcvx f x s ε : ℝ) ≤
        (1 + Real.log γ₃ / |Real.log γ₂|) *
            (constCCAT ν Lν ϑ η₁ η₂ γ₁ F₀ / ε ^ ((2 + ν) / (1 + ν))) +
          (1 / |Real.log γ₂|) * logPos (Δ 0 * Kϑ ^ α / (γ₁ * ε ^ α)) := by
    intro ε hε hε_le; let K := kCATNcvx f x s ε
    rcases Nat.eq_zero_or_pos K with hK0 | hK_pos
    · change (K : ℝ) ≤ _; rw [hK0, Nat.cast_zero]
      exact add_nonneg (mul_nonneg hfac_nn (div_nonneg hCCAT_nn (Real.rpow_nonneg hε.le _)))
        (mul_nonneg (one_div_nonneg.mpr hlogγ₂_pos.le) (logPos_nonneg _))
    · have hpsi_lt : ∀ n < K, ε < psiGrad f (x n) (s n) := fun n hn ↦ by
        by_contra hle; exact Nat.notMem_of_lt_sInf hn (not_lt.mp hle)
      have hactive : ∀ i < K, gradient f (x i) ≠ 0 := fun i hi hg0 ↦ by
        have h0 := psiGrad_le_left f (x i) (s i); rw [hg0, norm_zero] at h0
        linarith [hpsi_lt i hi]
      have hd_eq : constDEps ν Lν ϑ η₂ ε = ε ^ α / Kϑ ^ α := by
        dsimp only [α, Kϑ]; rw [constDEps_def, ← constAlpha_def, Real.div_rpow hε.le hKϑ_pos.le]
      have hγd_le : γ₁ * constDEps ν Lν ϑ η₂ ε ≤ Δ 0 := by
        have hrp := Real.rpow_le_rpow (div_pos hε hKϑ_pos).le
          ((div_le_iff₀ hKϑ_pos).mpr hε_le) h.constAlpha_pos.le
        have hΔγ_pos : 0 < Δ 0 / γ₁ := div_pos htraj.framework.delta_zero_pos hγ₁_pos
        rw [← Real.rpow_mul hΔγ_pos.le, mul_comm (1 + ν), h.constAlpha_mul_one_add,
          Real.rpow_one] at hrp
        have hd_le : constDEps ν Lν ϑ η₂ ε ≤ Δ 0 / γ₁ := by
          simpa only [constDEps_def, constAlpha_def, Kϑ] using hrp
        exact (mul_le_mul_of_nonneg_left hd_le hγ₁_pos.le).trans_eq
          (mul_div_cancel₀ _ hγ₁_pos.ne')
      let δ := constDeltaEps ν Lν ϑ η₂ γ₁ (Δ 0) ε
      have hδ_eq : δ = γ₁ * (ε ^ α / Kϑ ^ α) := by
        change constDeltaEps ν Lν ϑ η₂ γ₁ (Δ 0) ε = _
        rw [constDeltaEps_def, min_eq_right hγd_le, hd_eq]
      have hεα_pos : 0 < ε ^ α := Real.rpow_pos_of_pos hε _
      have hKα_pos : 0 < Kϑ ^ α := Real.rpow_pos_of_pos hKϑ_pos _
      have hδ_pos : 0 < δ := hδ_eq ▸ mul_pos hγ₁_pos (div_pos hεα_pos hKα_pos)
      have hlb := cat_nonconvex_radius_lower_bound h htraj hη₂ hε (k := K - 1)
        (fun n hn ↦ (hpsi_lt n (by omega)).le)
      have hδ_le_ΔK : δ ≤ Δ K := by
        have hk1 : K - 1 + 1 = K := by omega
        simpa only [hk1] using hlb.1 K (by omega)
      have hrel := relation_successful_unsuccessful htraj.framework hδ_pos hδ_le_ΔK hactive
      have hsum : ((succFinset f ϑ η₁ x s K).card : ℝ) * ((η₁ * ϑ / 2) * ε * δ) ≤ F₀ :=
        succFinset_drop_sum_le h htraj hη₂ hε K (fun n hn ↦ (hpsi_lt n hn).le)
      have hexp_eq : ε * ε ^ α = ε ^ ((2 + ν) / (1 + ν)) := by
        have h1α : 1 + α = (2 + ν) / (1 + ν) := by
          dsimp only [α]; rw [constAlpha_def]; field_simp [h.one_add_nu_pos.ne']; ring
        rw [← h1α, Real.rpow_add hε, Real.rpow_one]
      have hεp_pos : 0 < ε ^ ((2 + ν) / (1 + ν)) := Real.rpow_pos_of_pos hε _
      have hS_le : ((succFinset f ϑ η₁ x s K).card : ℝ) ≤
          constCCAT ν Lν ϑ η₁ η₂ γ₁ F₀ / ε ^ ((2 + ν) / (1 + ν)) := by
        have hc_eq : (η₁ * ϑ / 2) * ε * δ =
            (η₁ * γ₁ * ϑ * ε ^ ((2 + ν) / (1 + ν))) / (2 * Kϑ ^ α) := by
          rw [hδ_eq, ← hexp_eq]; field_simp [hKα_pos.ne']
        have hc_pos : 0 < (η₁ * ϑ / 2) * ε * δ :=
          mul_pos (mul_pos (div_pos (mul_pos hη₁_pos htraj.ϑ_pos) two_pos) hε) hδ_pos
        refine ((le_div_iff₀ hc_pos).mpr hsum).trans_eq ?_
        rw [hc_eq, constCCAT_def]; dsimp only [Kϑ, α]
        field_simp [hη₁_pos.ne', hγ₁_pos.ne', htraj.ϑ_pos.ne', hεp_pos.ne', hKα_pos.ne']
      have hratio_eq : Δ 0 / δ = Δ 0 * Kϑ ^ α / (γ₁ * ε ^ α) := by
        rw [hδ_eq]; field_simp [hγ₁_pos.ne', hεα_pos.ne', hKα_pos.ne']
      rw [hratio_eq] at hrel
      exact hrel.trans (add_le_add_left (mul_le_mul_of_nonneg_left hS_le hfac_nn) _)
  refine ⟨hne_all, hexplicit, ?_⟩
  let p := (2 + ν) / (1 + ν)
  let C1 := (1 + Real.log γ₃ / |Real.log γ₂|) * constCCAT ν Lν ϑ η₁ η₂ γ₁ F₀
  let C2 := 1 / |Real.log γ₂|
  let M0 := Δ 0 * Kϑ ^ α / γ₁
  let ε₀ := min 1 ((Δ 0 / γ₁) ^ (1 + ν) * Kϑ)
  have hε₀_pos : 0 < ε₀ := lt_min zero_lt_one
    (mul_pos (Real.rpow_pos_of_pos (div_pos htraj.framework.delta_zero_pos hγ₁_pos) _) hKϑ_pos)
  have hC2_pos : 0 < C2 := one_div_pos.mpr hlogγ₂_pos
  refine ⟨C1 + C2 * max M0 1, add_pos_of_nonneg_of_pos (mul_nonneg hfac_nn hCCAT_nn)
    (mul_pos hC2_pos (lt_of_lt_of_le zero_lt_one (le_max_right M0 1))), ε₀, hε₀_pos,
    fun ε hε hε_le ↦ ?_⟩
  have hkb := hexplicit ε hε (hε_le.trans (min_le_right _ _))
  have hεα_pos : 0 < ε ^ α := Real.rpow_pos_of_pos hε _
  have hinv_le : (ε ^ α)⁻¹ ≤ ε ^ (-p) := by
    rw [← Real.rpow_neg hε.le]
    exact Real.rpow_le_rpow_of_exponent_ge hε (hε_le.trans (min_le_left _ _))
      (neg_le_neg (div_le_div_of_nonneg_right (by linarith [h.ν_nonneg]) h.one_add_nu_pos.le))
  have hlog_le : logPos (Δ 0 * Kϑ ^ α / (γ₁ * ε ^ α)) ≤ max M0 1 * ε ^ (-p) := by
    have harg_pos : 0 < Δ 0 * Kϑ ^ α / (γ₁ * ε ^ α) :=
      div_pos (mul_pos htraj.framework.delta_zero_pos (Real.rpow_pos_of_pos hKϑ_pos _))
        (mul_pos hγ₁_pos hεα_pos)
    have hlog_up := (Real.log_le_sub_one_of_pos harg_pos).trans (sub_le_self _ zero_le_one)
    have harg_le : Δ 0 * Kϑ ^ α / (γ₁ * ε ^ α) ≤ max M0 1 * ε ^ (-p) := by
      rw [show Δ 0 * Kϑ ^ α / (γ₁ * ε ^ α) = M0 * (ε ^ α)⁻¹ by dsimp only [M0]; ring]
      exact mul_le_mul (le_max_left M0 1) hinv_le (inv_nonneg.mpr hεα_pos.le)
        (le_max_of_le_right zero_le_one)
    exact max_le (mul_nonneg (le_max_of_le_right zero_le_one) (Real.rpow_nonneg hε.le _))
      (hlog_up.trans harg_le)
  have ht1_eq : (1 + Real.log γ₃ / |Real.log γ₂|) * (constCCAT ν Lν ϑ η₁ η₂ γ₁ F₀ / ε ^ p) =
      C1 * ε ^ (-p) := by rw [Real.rpow_neg hε.le]; dsimp only [C1]; ring
  calc (kCATNcvx f x s ε : ℝ)
      ≤ C1 * ε ^ (-p) + C2 * logPos (Δ 0 * Kϑ ^ α / (γ₁ * ε ^ α)) := by
          dsimp only [C2]; rw [← ht1_eq]; exact hkb
    _ ≤ C1 * ε ^ (-p) + C2 * (max M0 1 * ε ^ (-p)) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hlog_le hC2_pos.le) _
    _ = (C1 + C2 * max M0 1) * ε ^ (-p) := by ring

/-- At the hitting index `k = kCATNcvx f x s ε` (`ε > 0`), at least one of the two computed
points `x k` and `x k + s k` is an `ε`-first-order stationary point of `f`. -/
theorem norm_gradient_le_at_kCATNcvx {f : H → ℝ} {ν Lν ϑ η₁ η₂ γ₁ γ₂ γ₃ : ℝ}
    {x s : ℕ → H} {Δ : ℕ → ℝ} (h : NonconvexAssumptions f ν Lν)
    (htraj : IsUniCATTrajectory f ϑ η₁ η₂ γ₁ γ₂ γ₃ x s Δ)
    (hη₂ : η₂ < 1 / (1 + ϑ)) {ε : ℝ} (hε : 0 < ε) :
    let k := kCATNcvx f x s ε
    ‖gradient f (x k)‖ ≤ ε ∨ ‖gradient f (x k + s k)‖ ≤ ε := by
  have hmem : psiGrad f (x (kCATNcvx f x s ε)) (s (kCATNcvx f x s ε)) ≤ ε :=
    Nat.sInf_mem ((cat_nonconvex_complexity h htraj hη₂).1 ε hε)
  rwa [psiGrad_def, min_le_iff] at hmem

end NonconvexComplexity

section ConvexConstants

/-- Convex acceptance-ratio margin constant
`R_ϑ = (1 - η₂ * (1 + ϑ / 2)) / (C_f + η₂ * ϑ * C_g / 2)`. -/
noncomputable def constRTheta (ν Lν ϑ η₂ : ℝ) : ℝ :=
  (1 - η₂ * (1 + ϑ / 2)) / (constCf ν Lν + η₂ * ϑ * constCg ν Lν / 2)

theorem constRTheta_def (ν Lν ϑ η₂ : ℝ) :
    constRTheta ν Lν ϑ η₂ =
      (1 - η₂ * (1 + ϑ / 2)) / (constCf ν Lν + η₂ * ϑ * constCg ν Lν / 2) := by rfl

theorem constRTheta_pos {ν Lν ϑ η₂ : ℝ} (hLν : 0 < Lν) (hν : 0 ≤ ν)
    (hϑ : 0 < ϑ) (hη₂_pos : 0 < η₂) (hη₂_lt : η₂ < 1 / (1 + ϑ / 2)) :
    0 < constRTheta ν Lν ϑ η₂ := by
  have hCf : 0 < constCf ν Lν := div_pos hLν (mul_pos (by linarith) (by linarith))
  have hCg : 0 < constCg ν Lν := div_pos hLν (by linarith)
  rw [constRTheta_def]
  exact div_pos (sub_pos.mpr ((lt_div_iff₀ (by linarith)).mp hη₂_lt))
    (add_pos hCf (div_pos (mul_pos (mul_pos hη₂_pos hϑ) hCg) two_pos))

/-- Convex small-radius threshold constant `β_CAT = min β ((R_ϑ / (2 * D)) ^ (1 / (1 + ν)))`. -/
noncomputable def constBetaCAT (ν Lν ϑ η₂ D F₀ : ℝ) : ℝ :=
  min (constBeta ν Lν η₂ D F₀) ((constRTheta ν Lν ϑ η₂ / (2 * D)) ^ (1 / (1 + ν)))

theorem constBetaCAT_def (ν Lν ϑ η₂ D F₀ : ℝ) :
    constBetaCAT ν Lν ϑ η₂ D F₀ =
      min (constBeta ν Lν η₂ D F₀) ((constRTheta ν Lν ϑ η₂ / (2 * D)) ^ (1 / (1 + ν))) := by rfl

theorem constBetaCAT_le_constBeta (ν Lν ϑ η₂ D F₀ : ℝ) :
    constBetaCAT ν Lν ϑ η₂ D F₀ ≤ constBeta ν Lν η₂ D F₀ := min_le_left _ _

theorem constBetaCAT_pos {ν Lν ϑ η₂ D F₀ : ℝ} (hLν : 0 < Lν) (hν : 0 ≤ ν)
    (hϑ : 0 < ϑ) (hη₂_pos : 0 < η₂) (hη₂_lt : η₂ < 1 / (1 + ϑ / 2))
    (hD : 0 < D) (hF₀ : 0 < F₀) : 0 < constBetaCAT ν Lν ϑ η₂ D F₀ := by
  have hη₂_lt_one : η₂ < 1 := hη₂_lt.trans_le ((div_le_one (by linarith)).mpr (by linarith))
  rw [constBetaCAT_def]
  exact lt_min (constBeta_pos hLν hν hη₂_lt_one hD hF₀)
    (Real.rpow_pos_of_pos (div_pos (constRTheta_pos hLν hν hϑ hη₂_pos hη₂_lt)
      (mul_pos two_pos hD)) _)

end ConvexConstants

section ConvexComplexity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma acceptRatio_ge_of_kkt {f : H → ℝ} {x s : H} {Δ lam ϑ η₂ ef eg : ℝ}
    (hϑ : 0 ≤ ϑ) (hη₂ : 0 ≤ η₂) (hKKT : IsSymmBallKKT (gradHessian f x) (gradient f x) Δ s lam)
    (hlam_sq : lam * ‖s‖ ^ 2 ≤ predDecrease f x s) (hp_pos : 0 < predDecrease f x s)
    (hf_rem : f (x + s) - trModel f x s ≤ ef)
    (hg_rem : ‖gradient f (x + s) - gradient f x - gradHessian f x s‖ * ‖s‖ ≤ eg)
    (hmargin : η₂ * ((1 + ϑ / 2) * predDecrease f x s + (ϑ / 2) * eg) ≤
      predDecrease f x s - ef) :
    η₂ ≤ acceptRatio f ϑ x s := by
  have hm := mul_le_mul_of_nonneg_right
    ((psiGrad_le_right f x s).trans (norm_grad_add_le_of_kkt hKKT le_rfl)) (norm_nonneg s)
  rw [add_mul, mul_assoc, ← sq] at hm
  have hpsi_s : psiGrad f x s * ‖s‖ ≤ predDecrease f x s + eg := by linarith
  have hden_le : predDecrease f x s + (ϑ / 2) * psiGrad f x s * ‖s‖ ≤
      (1 + ϑ / 2) * predDecrease f x s + (ϑ / 2) * eg := by
    linarith [mul_le_mul_of_nonneg_left hpsi_s (div_nonneg hϑ zero_le_two)]
  have hden_pos : 0 < predDecrease f x s + (ϑ / 2) * psiGrad f x s * ‖s‖ := by
    linarith [mul_nonneg (mul_nonneg (div_nonneg hϑ zero_le_two) (psiGrad_nonneg f x s))
      (norm_nonneg s)]
  have hact_ge : predDecrease f x s - ef ≤ actualDecrease f x s := by
    linarith [actualDecrease_sub_predDecrease f x s]
  rw [acceptRatio_def, le_div_iff₀ hden_pos]
  exact (mul_le_mul_of_nonneg_left hden_le hη₂).trans (hmargin.trans hact_ge)

private lemma hessian_inner_nonneg_of_convexOn {f : H → ℝ} {ν Lν : ℝ}
    (h : NonconvexAssumptions f ν Lν) (hf : ConvexOn ℝ univ f) (x v : H) :
    0 ≤ ⟪v, gradHessian f x v⟫_ℝ := by
  have hmon := (convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ
    (fun z _ ↦ h.hasGradientAt z)).mp hf
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hfd0 : HasFDerivAt (gradient f) (gradHessian f x) (x + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using h.hasFDerivAt_gradient x
  have hψ : HasDerivAt (fun t : ℝ ↦ ⟪v, gradient f (x + t • v)⟫_ℝ) ⟪v, gradHessian f x v⟫_ℝ 0 :=
    (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt 0
      (by simpa only [Function.comp_def] using hfd0.comp_hasDerivAt 0 hline)
  have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ * (⟪v, gradient f (x + t • v)⟫_ℝ - ⟪v, gradient f x⟫_ℝ))
      (𝓝[>] 0) (𝓝 ⟪v, gradHessian f x v⟫_ℝ) := by
    simpa only [zero_add, zero_smul, add_zero, smul_eq_mul] using
      (hasDerivAt_iff_tendsto_slope_zero.mp hψ).mono_left (nhdsGT_le_nhdsNE (0 : ℝ))
  refine ge_of_tendsto hlim (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun t ht ↦ ?_))
  rw [mem_Ioi] at ht; have hm := hmon x trivial (x + t • v) trivial
  rw [add_sub_cancel_left, inner_smul_right, real_inner_comm, inner_sub_right] at hm
  exact mul_nonneg (inv_nonneg.mpr ht.le) (nonneg_of_mul_nonneg_right (by linarith) ht)

/-- For convex objectives with `ν`-Hölder continuous Hessian, any exact trust-region subproblem
minimizer `s` on `closedBall 0 Δ` with `0 < Δ ≤ β_CAT * (f x - infValue f) ^ α` achieves a very
successful regularized acceptance ratio `η₂ ≤ acceptRatio f ϑ x s`. -/
theorem cat_small_radii_accepted {f : H → ℝ} {x₀ x s : H} {ν Lν ϑ η₂ Δ : ℝ}
    (hcvx : ConvexAssumptions f x₀ ν Lν) (hϑ : 0 < ϑ) (hη₂_pos : 0 < η₂)
    (hη₂_lt : η₂ < 1 / (1 + ϑ / 2)) (hx : f x ≤ f x₀) (hΔ : 0 < Δ)
    (hs : IsMinOn (trModel f x) (Metric.closedBall 0 Δ) s) (hs_mem : ‖s‖ ≤ Δ)
    (hΔ_le : Δ ≤ constBetaCAT ν Lν ϑ η₂ (levelSetDistBound f x₀) (f x₀ - infValue f) *
      (f x - infValue f) ^ constAlpha ν) :
    η₂ ≤ acceptRatio f ϑ x s := by
  let D := levelSetDistBound f x₀
  let F₀ := f x₀ - infValue f
  let Fk := f x - infValue f
  let α := constAlpha ν
  let Rϑ := constRTheta ν Lν ϑ η₂
  let βCAT := constBetaCAT ν Lν ϑ η₂ D F₀
  have hFk_pos : 0 < Fk := by
    rcases (sub_nonneg.mpr (infValue_le hcvx.nonconvex.bddBelow x)).eq_or_lt with h0 | hpos
    · exfalso; rw [← h0, Real.zero_rpow hcvx.nonconvex.constAlpha_pos.ne', mul_zero] at hΔ_le
      linarith
    · exact hpos
  have hF₀_lt : infValue f < f x₀ := lt_of_lt_of_le (sub_pos.mp hFk_pos) hx
  have hD_pos : 0 < D := levelSetDistBound_pos hcvx hF₀_lt
  have hη₂_lt_one : η₂ < 1 := hη₂_lt.trans_le ((div_le_one (by linarith)).mpr (by linarith))
  have hR_pos : 0 < Rϑ :=
    constRTheta_pos hcvx.nonconvex.Lν_pos hcvx.nonconvex.ν_nonneg hϑ hη₂_pos hη₂_lt
  have hβCAT_pos : 0 < βCAT := constBetaCAT_pos hcvx.nonconvex.Lν_pos hcvx.nonconvex.ν_nonneg
    hϑ hη₂_pos hη₂_lt hD_pos (sub_pos.mpr hF₀_lt)
  obtain ⟨lam, hKKT⟩ := (isMinOn_closedBall_quadraticModel_iff_exists_isSymmBallKKT (f x)
    (hcvx.nonconvex.isSymmetric_gradHessian x) (gradient f x) hΔ s).mp
    ⟨by rwa [Metric.mem_closedBall, dist_zero_right], hs⟩
  have hlam_sq_le : lam * ‖s‖ ^ 2 ≤ predDecrease f x s := by
    have hex := quadraticModel_self_sub_eq_of_isSymmBallKKT (f x) hKKT
    have hpsd_H := hessian_inner_nonneg_of_convexOn hcvx.nonconvex hcvx.convex x s
    have hsh : ⟪s, (gradHessian f x + lam • ContinuousLinearMap.id ℝ H) s⟫_ℝ =
        ⟪s, gradHessian f x s⟫_ℝ + lam * ‖s‖ ^ 2 := by
      simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_right,
        inner_smul_right, real_inner_self_eq_norm_sq]
    rw [predDecrease_def, trModel_zero, trModel_def]; linarith
  have hs_pow : ‖s‖ ^ (2 + ν) ≤ Δ ^ (2 + ν) :=
    Real.rpow_le_rpow (norm_nonneg s) hs_mem hcvx.nonconvex.two_add_nu_pos.le
  have hs_rpow_mul : ‖s‖ ^ (1 + ν) * ‖s‖ ≤ Δ ^ (2 + ν) := by
    rcases (norm_nonneg s).eq_or_lt with hs0 | hs_pos
    · rw [← hs0, mul_zero]; exact Real.rpow_nonneg hΔ.le _
    · calc ‖s‖ ^ (1 + ν) * ‖s‖ = ‖s‖ ^ (2 + ν) := by
            rw [show (2 : ℝ) + ν = (1 + ν) + 1 by ring, Real.rpow_add hs_pos (1 + ν) 1,
              Real.rpow_one]
        _ ≤ Δ ^ (2 + ν) := hs_pow
  have hmd := convex_model_decrease_alpha hcvx hF₀_lt hη₂_lt_one hx hΔ hs
  have hΔ_le_β : Δ ≤ constBeta ν Lν η₂ D F₀ * Fk ^ α :=
    hΔ_le.trans (mul_le_mul_of_nonneg_right (constBetaCAT_le_constBeta _ _ _ _ _ _)
      (Real.rpow_nonneg hFk_pos.le _))
  change ((1 + η₂) * Fk / (2 * D)) * min (constBeta ν Lν η₂ D F₀ * Fk ^ α) Δ ≤
    predDecrease f x s at hmd
  rw [min_eq_right hΔ_le_β] at hmd
  have hp_ge : Fk * Δ / (2 * D) ≤ predDecrease f x s := by
    have h1 : Fk * Δ / (2 * D) ≤ (1 + η₂) * (Fk * Δ / (2 * D)) :=
      le_mul_of_one_le_left (div_nonneg (mul_nonneg hFk_pos.le hΔ.le) (by linarith)) (by linarith)
    have h2 : (1 + η₂) * (Fk * Δ / (2 * D)) = ((1 + η₂) * Fk / (2 * D)) * Δ := by ring
    exact (h1.trans_eq h2).trans hmd
  have hΔ2_le : Δ ^ (2 + ν) ≤ Rϑ * predDecrease f x s := by
    have hrp := Real.rpow_le_rpow hβCAT_pos.le (min_le_right _ _)
      hcvx.nonconvex.one_add_nu_pos.le
    rw [← Real.rpow_mul (div_pos hR_pos (mul_pos two_pos hD_pos)).le,
      one_div_mul_cancel hcvx.nonconvex.one_add_nu_pos.ne', Real.rpow_one] at hrp
    have hΔ1_le : Δ ^ (1 + ν) ≤ (Rϑ / (2 * D)) * Fk := by
      calc Δ ^ (1 + ν) ≤ (βCAT * Fk ^ α) ^ (1 + ν) :=
            Real.rpow_le_rpow hΔ.le hΔ_le hcvx.nonconvex.one_add_nu_pos.le
        _ = βCAT ^ (1 + ν) * Fk := by
            rw [Real.mul_rpow hβCAT_pos.le (Real.rpow_nonneg hFk_pos.le _),
              ← Real.rpow_mul hFk_pos.le]
            dsimp only [α]; rw [hcvx.nonconvex.constAlpha_mul_one_add, Real.rpow_one]
        _ ≤ (Rϑ / (2 * D)) * Fk := mul_le_mul_of_nonneg_right hrp hFk_pos.le
    calc Δ ^ (2 + ν) = Δ ^ (1 + ν) * Δ := by
            rw [show (2 : ℝ) + ν = (1 + ν) + 1 by ring, Real.rpow_add hΔ (1 + ν) 1, Real.rpow_one]
      _ ≤ ((Rϑ / (2 * D)) * Fk) * Δ := mul_le_mul_of_nonneg_right hΔ1_le hΔ.le
      _ = Rϑ * (Fk * Δ / (2 * D)) := by ring
      _ ≤ Rϑ * predDecrease f x s := mul_le_mul_of_nonneg_left hp_ge hR_pos.le
  have hp_pos := lt_of_lt_of_le (div_pos (mul_pos hFk_pos hΔ) (mul_pos two_pos hD_pos)) hp_ge
  have hg_rem : ‖gradient f (x + s) - gradient f x - gradHessian f x s‖ * ‖s‖ ≤
      constCg ν Lν * Δ ^ (2 + ν) := by
    calc ‖gradient f (x + s) - gradient f x - gradHessian f x s‖ * ‖s‖
        ≤ (constCg ν Lν * ‖s‖ ^ (1 + ν)) * ‖s‖ :=
          mul_le_mul_of_nonneg_right (model_approximation_grad hcvx.nonconvex x s) (norm_nonneg s)
      _ = constCg ν Lν * (‖s‖ ^ (1 + ν) * ‖s‖) := by ring
      _ ≤ constCg ν Lν * Δ ^ (2 + ν) :=
          mul_le_mul_of_nonneg_left hs_rpow_mul hcvx.nonconvex.constCg_pos.le
  refine acceptRatio_ge_of_kkt (ef := constCf ν Lν * Δ ^ (2 + ν))
    (eg := constCg ν Lν * Δ ^ (2 + ν)) hϑ.le hη₂_pos.le hKKT hlam_sq_le hp_pos
    ((abs_le.mp (model_approximation_func hcvx.nonconvex x s)).2.trans
      (mul_le_mul_of_nonneg_left hs_pow hcvx.nonconvex.constCf_pos.le))
    hg_rem ?_
  have hid : η₂ * (1 + ϑ / 2 + (ϑ * constCg ν Lν / 2) * Rϑ) = 1 - constCf ν Lν * Rϑ := by
    have hden_R : 0 < constCf ν Lν + η₂ * ϑ * constCg ν Lν / 2 :=
      add_pos hcvx.nonconvex.constCf_pos
        (div_pos (mul_pos (mul_pos hη₂_pos hϑ) hcvx.nonconvex.constCg_pos) two_pos)
    have hR_mul : (constCf ν Lν + η₂ * ϑ * constCg ν Lν / 2) * Rϑ = 1 - η₂ * (1 + ϑ / 2) := by
      dsimp only [Rϑ]; rw [constRTheta_def]; exact mul_div_cancel₀ _ hden_R.ne'
    linear_combination hR_mul
  have hm_f := mul_le_mul_of_nonneg_left hΔ2_le hcvx.nonconvex.constCf_pos.le
  have hm_g := mul_le_mul_of_nonneg_left hΔ2_le
    (mul_nonneg hη₂_pos.le (div_nonneg (mul_nonneg hϑ.le hcvx.nonconvex.constCg_pos.le)
      zero_le_two))
  have hid_p := congrArg (· * predDecrease f x s) hid
  calc η₂ * ((1 + ϑ / 2) * predDecrease f x s + (ϑ / 2) * (constCg ν Lν * Δ ^ (2 + ν)))
      = η₂ * ((1 + ϑ / 2) * predDecrease f x s) +
          (η₂ * (ϑ * constCg ν Lν / 2)) * Δ ^ (2 + ν) := by ring
    _ ≤ η₂ * ((1 + ϑ / 2) * predDecrease f x s) +
          (η₂ * (ϑ * constCg ν Lν / 2)) * (Rϑ * predDecrease f x s) :=
        add_le_add le_rfl hm_g
    _ = predDecrease f x s - constCf ν Lν * (Rϑ * predDecrease f x s) := by
        linear_combination hid_p
    _ ≤ predDecrease f x s - constCf ν Lν * Δ ^ (2 + ν) :=
        sub_le_sub_left hm_f _

/-- Explicit universal convex iteration complexity of exact UniCAT when `infValue f < f (x 0)`,
specializing the abstract convex complexity bound with `κ_cvx = 1` and `β_cvx = constBetaCAT`. -/
theorem cat_convex_complexity_explicit {f : H → ℝ} {ν Lν ϑ η₁ η₂ γ₁ γ₂ γ₃ : ℝ}
    {x s : ℕ → H} {Δ : ℕ → ℝ} (hcvx : ConvexAssumptions f (x 0) ν Lν)
    (hF₀ : infValue f < f (x 0)) (htraj : IsUniCATTrajectory f ϑ η₁ η₂ γ₁ γ₂ γ₃ x s Δ)
    (hη₂ : η₂ < 1 / (1 + ϑ / 2)) :
    let D := levelSetDistBound f (x 0)
    let F₀ := f (x 0) - infValue f
    let βCAT := constBetaCAT ν Lν ϑ η₂ D F₀
    let μCAT := constMuCvx ν γ₁ βCAT (Δ 0) F₀
    (∀ ε > 0, { k : ℕ | f (x k) - infValue f ≤ ε }.Nonempty ∧
      (kCvx f x ε : ℝ) ≤
        (1 + Real.log γ₃ / |Real.log γ₂|) *
            (1 / (constAlpha ν * constCCvx η₁ η₂ 1 μCAT D * ε ^ constAlpha ν)) +
          (1 / |Real.log γ₂|) * logPos (Δ 0 / (μCAT * ε ^ constAlpha ν)) + 1) ∧
    ∃ C > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      (kCvx f x ε : ℝ) ≤ C * ε ^ (-constAlpha ν) := by
  intro D F₀ βCAT μCAT
  have hη₂_pos : 0 < η₂ := lt_of_lt_of_le htraj.framework.params.2.1 htraj.framework.params.2.2.1
  have hβ_pos := constBetaCAT_pos hcvx.nonconvex.Lν_pos hcvx.nonconvex.ν_nonneg
    htraj.ϑ_pos hη₂_pos hη₂ (levelSetDistBound_pos hcvx hF₀) (sub_pos.mpr hF₀)
  refine main_abstract_convex_result hcvx hF₀ htraj.framework zero_lt_one
    (fun k hg ↦ ⟨s k, htraj.subproblem_exact k hg, by simp⟩) hβ_pos
    (constBetaCAT_le_constBeta _ _ _ _ _ _) (fun k hΔ_le ↦ ?_)
  have hg_ne : gradient f (x k) ≠ 0 := fun hg0 ↦ by
    have hmin := (isMinOn_iff_gradient_eq_zero_of_convexOn hcvx.convex
      (fun z ↦ hcvx.nonconvex.hasGradientAt z) (x k)).mpr hg0
    rw [← infValue_eq_of_mem_minimizerSet hmin, sub_self,
      Real.zero_rpow hcvx.nonconvex.constAlpha_pos.ne', mul_zero] at hΔ_le
    linarith [htraj.framework.delta_pos k]
  exact cat_small_radii_accepted hcvx htraj.ϑ_pos hη₂_pos hη₂ (htraj.antitone (Nat.zero_le k))
    (htraj.framework.delta_pos k) (htraj.subproblem_exact k hg_ne)
    (htraj.framework.step_feasible k) hΔ_le

/-- Universal convex iteration complexity of exact UniCAT: for convex objectives with `ν`-Hölder
continuous Hessian and `η₂ < 1 / (1 + ϑ / 2)`, every `ε > 0` suboptimality tolerance is reached
in `O(ε^{-1/(1+ν)})` iterations. -/
theorem cat_convex_complexity {f : H → ℝ} {ν Lν ϑ η₁ η₂ γ₁ γ₂ γ₃ : ℝ} {x s : ℕ → H} {Δ : ℕ → ℝ}
    (hcvx : ConvexAssumptions f (x 0) ν Lν)
    (htraj : IsUniCATTrajectory f ϑ η₁ η₂ γ₁ γ₂ γ₃ x s Δ) (hη₂ : η₂ < 1 / (1 + ϑ / 2)) :
    (∀ ε > 0, { k : ℕ | f (x k) - infValue f ≤ ε }.Nonempty) ∧
    (∃ C > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      (kCvx f x ε : ℝ) ≤ C * ε ^ (-constAlpha ν)) := by
  rcases (infValue_le hcvx.nonconvex.bddBelow (x 0)).eq_or_lt with hF0_eq | hF0_lt
  · have h0_mem : ∀ ε > 0, 0 ∈ { k : ℕ | f (x k) - infValue f ≤ ε } := fun ε hε ↦ by
      change f (x 0) - infValue f ≤ ε; linarith
    refine ⟨fun ε hε ↦ ⟨0, h0_mem ε hε⟩, 1, zero_lt_one, 1, zero_lt_one, fun ε hε _ ↦ ?_⟩
    rw [kCvx_def, Nat.sInf_eq_zero.mpr (Or.inl (h0_mem ε hε)), Nat.cast_zero, one_mul]
    exact Real.rpow_nonneg hε.le _
  · obtain ⟨hb, hO⟩ := cat_convex_complexity_explicit hcvx hF0_lt htraj hη₂
    exact ⟨fun ε hε ↦ (hb ε hε).1, hO⟩

/-- Convergence of the objective gap `f (x k) - infValue f → 0` along any exact UniCAT trajectory
under `ConvexAssumptions` and `η₂ < 1 / (1 + ϑ / 2)`. -/
theorem tendsto_functionGap_zero_cat {f : H → ℝ} {ν Lν ϑ η₁ η₂ γ₁ γ₂ γ₃ : ℝ}
    {x s : ℕ → H} {Δ : ℕ → ℝ} (hcvx : ConvexAssumptions f (x 0) ν Lν)
    (htraj : IsUniCATTrajectory f ϑ η₁ η₂ γ₁ γ₂ γ₃ x s Δ) (hη₂ : η₂ < 1 / (1 + ϑ / 2)) :
    Tendsto (fun k ↦ f (x k) - infValue f) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := (cat_convex_complexity hcvx htraj hη₂).1 (ε / 2) (half_pos hε)
  refine ⟨K, fun n hn ↦ ?_⟩
  have hnn : 0 ≤ f (x n) - infValue f :=
    sub_nonneg.mpr (infValue_le hcvx.nonconvex.bddBelow (x n))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith [sub_le_sub_right (htraj.antitone hn) (infValue f),
    show f (x K) - infValue f ≤ ε / 2 from hK]

end ConvexComplexity

section LocalFastConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

private lemma exists_coercive_of_pos_definite {A : H →L[ℝ] H}
    (hpos : ∀ v : H, v ≠ 0 → 0 < ⟪v, A v⟫_ℝ) :
    ∃ κ > 0, ∀ v : H, κ * ‖v‖ ^ 2 ≤ ⟪v, A v⟫_ℝ := by
  rcases subsingleton_or_nontrivial H with hsub | hnt
  · exact ⟨1, zero_lt_one, fun v ↦ by rw [Subsingleton.elim v 0]; simp⟩
  · obtain ⟨v₀, hv₀⟩ := exists_ne (0 : H)
    have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
    have hne_sph : (Metric.sphere (0 : H) 1).Nonempty :=
      ⟨‖v₀‖⁻¹ • v₀, by simp [norm_smul, inv_mul_cancel₀ hv₀_pos.ne']⟩
    have hcont : Continuous (fun u : H ↦ ⟪u, A u⟫_ℝ) := continuous_id.inner A.continuous
    obtain ⟨u₀, hu₀_sph, hu₀_min⟩ :=
      (isCompact_sphere (0 : H) 1).exists_isMinOn hne_sph hcont.continuousOn
    have hu₀_norm : ‖u₀‖ = 1 := by
      have hm := Metric.mem_sphere.mp hu₀_sph; rwa [dist_zero_right] at hm
    refine ⟨⟪u₀, A u₀⟫_ℝ, hpos u₀ (fun h0 ↦ by simp [h0] at hu₀_norm), fun v ↦ ?_⟩
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hle : ⟪u₀, A u₀⟫_ℝ ≤ ⟪‖v‖⁻¹ • v, A (‖v‖⁻¹ • v)⟫_ℝ :=
        hu₀_min (by simp [norm_smul, inv_mul_cancel₀ hv_pos.ne'] :
          ‖v‖⁻¹ • v ∈ Metric.sphere (0 : H) 1)
      rw [map_smul, real_inner_smul_left, real_inner_smul_right] at hle
      exact (mul_le_mul_of_nonneg_right hle (sq_nonneg ‖v‖)).trans_eq (by field_simp [hv_pos.ne'])

private lemma local_fast_newton_core {f : H → ℝ} {ϑ η₁ η₂ γ₁ γ₂ γ₃ : ℝ}
    {x s : ℕ → H} {Δ : ℕ → ℝ} {xStar : H} (hC2 : ContDiff ℝ 2 f)
    (htraj : IsUniCATTrajectory f ϑ η₁ η₂ γ₁ γ₂ γ₃ x s Δ) (hη₂ : η₂ < 1 / (1 + ϑ / 2))
    (hmin : IsLocalMin f xStar) (hpos : ∀ v : H, v ≠ 0 → 0 < ⟪v, gradHessian f xStar v⟫_ℝ)
    (hlim : Tendsto x atTop (𝓝 xStar)) :
    ∃ K₀ : ℕ, ∃ Δlow > 0, ∃ μ > 0,
      Continuous (gradHessian f) ∧ Differentiable ℝ (gradient f) ∧
      (∀ k ≥ K₀, gradient f (x k) ≠ 0 → η₂ ≤ acceptRatio f ϑ (x k) (s k)) ∧
      (∀ k ≥ K₀, Δlow ≤ Δ k) ∧
      (∀ k ≥ K₀, (gradHessian f (x k)).IsInvertible ∧ ‖s k‖ < Δ k ∧
        s k = -(gradHessian f (x k)).inverse (gradient f (x k))) ∧
      (∀ k ≥ K₀, ‖x (k + 1) - xStar‖ ≤ (1 / μ) *
        ‖gradient f (x k + (xStar - x k)) - gradient f (x k) -
          gradHessian f (x k) (xStar - x k)‖) := by
  have hp := htraj.framework.params
  have hη₂_pos : 0 < η₂ := lt_of_lt_of_le hp.2.1 hp.2.2.1
  have hf_diff : Differentiable ℝ f := hC2.differentiable (by decide)
  let e : StrongDual ℝ H →L[ℝ] H :=
    (InnerProductSpace.toDual ℝ H).symm.toLinearIsometry.toContinuousLinearMap
  have hg_cd : ContDiff ℝ 1 (gradient f) :=
    e.contDiff.comp (ContDiff.fderiv_right hC2 (m := 1) (by decide))
  have hg_diff : Differentiable ℝ (gradient f) := hg_cd.differentiable one_ne_zero
  have hH_cont : Continuous (gradHessian f) := by
    have hfd_cont := (ContDiff.fderiv_right hg_cd (m := 0) (by decide)).continuous
    rwa [show gradHessian f = fderiv ℝ (gradient f) from funext fun z ↦ gradHessian_def f z]
  have hg_star : gradient f xStar = 0 := (InnerProductSpace.toDual ℝ H).injective
    (by rw [toDual_gradient, hmin.fderiv_eq_zero, map_zero])
  have hg_lim : Tendsto (fun k ↦ gradient f (x k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hg_star] using hg_cd.continuous.continuousAt.tendsto.comp hlim
  obtain ⟨κ, hκ_pos, hκ_coerc⟩ := exists_coercive_of_pos_definite hpos
  let μ : ℝ := κ / 2
  have hμ_pos : 0 < μ := half_pos hκ_pos
  have hev_coerc : ∀ᶠ k in atTop, ∀ v : H, μ * ‖v‖ ^ 2 ≤ ⟪v, gradHessian f (x k) v⟫_ℝ := by
    refine ((Metric.tendsto_nhds.mp (hH_cont.continuousAt.tendsto.comp hlim)) μ hμ_pos).mono
      fun k hk v ↦ ?_
    rw [dist_eq_norm] at hk
    have hdiff : |⟪v, (gradHessian f (x k) - gradHessian f xStar) v⟫_ℝ| ≤ μ * ‖v‖ ^ 2 :=
      (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ v) (norm_nonneg v)).trans
          ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk.le (norm_nonneg v))
            (norm_nonneg v)).trans_eq (by ring)))
    have heq : ⟪v, gradHessian f (x k) v⟫_ℝ =
        ⟪v, gradHessian f xStar v⟫_ℝ + ⟪v, (gradHessian f (x k) - gradHessian f xStar) v⟫_ℝ := by
      simp only [sub_apply, inner_sub_right]; ring
    have hκμ : κ * ‖v‖ ^ 2 = 2 * (μ * ‖v‖ ^ 2) := by dsimp only [μ]; ring
    linarith [hκ_coerc v, (abs_le.mp hdiff).1, hκμ]
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp hev_coerc
  have hsymm : ∀ z, (gradHessian f z : H →ₗ[ℝ] H).IsSymmetric :=
    fun _ ↦ Optimization.isSymmetric_gradHessian hC2.contDiffAt le_rfl
  have hs_bound : ∀ k ≥ K₁, ‖s k‖ ≤ (1 / μ) * ‖gradient f (x k)‖ := by
    intro k hk; by_cases hg : gradient f (x k) = 0
    · rw [(htraj.framework.terminated_branch k hg).1, hg, norm_zero, mul_zero]
    · obtain ⟨lam, hKKT, _⟩ := exists_kkt_of_unicat hsymm htraj k hg
      have hsh_coerc : ∀ v : H,
          μ * ‖v‖ ^ 2 ≤ ⟪v, (gradHessian f (x k) + lam • ContinuousLinearMap.id ℝ H) v⟫_ℝ := by
        intro v; simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_right,
          inner_smul_right, real_inner_self_eq_norm_sq]
        nlinarith [hK₁ k hk v, hKKT.lam_nonneg, sq_nonneg ‖v‖]
      have hnm := norm_mul_le_norm_apply_of_coercive hsh_coerc (s k)
      rw [hKKT.stationarity, norm_neg] at hnm
      exact ((le_div_iff₀ hμ_pos).mpr (by linarith)).trans_eq (by ring)
  have hs_lim : Tendsto s atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by simp [norm_nonneg])
      (eventually_atTop.mpr ⟨K₁, fun k hk ↦ by simpa using hs_bound k hk⟩) ?_
    simpa using hg_lim.norm.const_mul (1 / μ)
  let osc : ℕ → ℝ := fun k ↦ segmentOscillation (gradHessian f) (x k) (s k)
  have hosc_lim : Tendsto osc atTop (𝓝 0) :=
    tendsto_segmentOscillation_zero hH_cont.continuousAt hlim hs_lim
  have hev_margin : ∀ᶠ k in atTop, η₂ * (1 + ϑ / 2 + (ϑ / μ) * osc k) ≤ 1 - osc k / μ := by
    have hgap : 0 < (1 - 0 / μ) - η₂ * (1 + ϑ / 2 + (ϑ / μ) * 0) := by
      have hm := (lt_div_iff₀ (by linarith [htraj.ϑ_pos] : 0 < 1 + ϑ / 2)).mp hη₂
      simp only [zero_div, mul_zero, add_zero, sub_zero]; linarith
    have ht : Tendsto (fun k ↦ (1 - osc k / μ) - η₂ * (1 + ϑ / 2 + (ϑ / μ) * osc k))
        atTop (𝓝 ((1 - 0 / μ) - η₂ * (1 + ϑ / 2 + (ϑ / μ) * 0))) :=
      (tendsto_const_nhds.sub (hosc_lim.div_const μ)).sub
        ((tendsto_const_nhds.add (hosc_lim.const_mul (ϑ / μ))).const_mul η₂)
    exact (ht.eventually (eventually_gt_nhds hgap)).mono fun k hk ↦ by linarith
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp ((eventually_ge_atTop K₁).and hev_margin)
  have hK₂_ge : K₁ ≤ K₂ := (hK₂ K₂ le_rfl).1
  have hvery : ∀ k ≥ K₂, gradient f (x k) ≠ 0 → η₂ ≤ acceptRatio f ϑ (x k) (s k) := by
    intro k hk hg; have hk₁ : K₁ ≤ k := le_trans hK₂_ge hk
    obtain ⟨lam, hKKT, hp_eq⟩ := exists_kkt_of_unicat hsymm htraj k hg
    have hp_ge : (μ / 2) * ‖s k‖ ^ 2 + lam * ‖s k‖ ^ 2 ≤ predDecrease f (x k) (s k) := by
      linarith [hp_eq, hK₁ k hk₁ (s k)]
    have hs_sq_le : ‖s k‖ ^ 2 ≤ (2 / μ) * predDecrease f (x k) (s k) := by
      have h1 : ‖s k‖ ^ 2 * (μ / 2) ≤ predDecrease f (x k) (s k) := by
        nlinarith [hp_ge, hKKT.lam_nonneg, sq_nonneg ‖s k‖]
      exact ((le_div_iff₀ (half_pos hμ_pos)).mpr h1).trans_eq (by field_simp [hμ_pos.ne'])
    have hrem_f := abs_sub_quadraticModel_gradHessian_le_half_segmentOscillation
      convex_univ (mem_univ (x k)) (mem_univ (x k + s k)) hH_cont.continuousOn
      (fun _ _ ↦ hf_diff _) (fun _ _ ↦ hg_diff _)
    rw [quadraticModel_add, ← trModel_eq] at hrem_f
    have hrem_g := norm_grad_sub_gradHessian_le_segmentOscillation
      convex_univ (mem_univ (x k)) (mem_univ (x k + s k)) hH_cont.continuousOn
      (fun _ _ ↦ hg_diff _)
    have hosc_nn : 0 ≤ osc k := segmentOscillation_nonneg _ _ _
    have hp_pos := predDecrease_pos_of_inexact (s := s k) (sStar := s k)
      (htraj.framework.delta_pos k) hg le_rfl (htraj.subproblem_exact k hg) (by simp)
    refine acceptRatio_ge_of_kkt (ef := (osc k / μ) * predDecrease f (x k) (s k))
      (eg := osc k * ((2 / μ) * predDecrease f (x k) (s k)))
      htraj.ϑ_pos.le hη₂_pos.le hKKT
      (by nlinarith [hp_ge, hμ_pos, sq_nonneg ‖s k‖]) hp_pos
      ((abs_le.mp hrem_f).2.trans ((mul_le_mul_of_nonneg_left hs_sq_le
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hosc_nn)).trans_eq
        (by field_simp [hμ_pos.ne'])))
      ((mul_le_mul_of_nonneg_right hrem_g (norm_nonneg (s k))).trans
        (by rw [mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_left hs_sq_le hosc_nn)) ?_
    have hm := mul_le_mul_of_nonneg_right (hK₂ k hk).2 hp_pos.le
    have hsimp : η₂ * ((1 + ϑ / 2) * predDecrease f (x k) (s k) +
        (ϑ / 2) * (osc k * ((2 / μ) * predDecrease f (x k) (s k)))) =
        (η₂ * (1 + ϑ / 2 + (ϑ / μ) * osc k)) * predDecrease f (x k) (s k) := by
      field_simp [hμ_pos.ne']
    linarith
  have hΔ_mono : ∀ k ≥ K₂, Δ K₂ ≤ Δ k := by
    intro k hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; induction m with
    | zero => exact le_rfl
    | succ m ih =>
      have hm_ge : K₂ ≤ K₂ + m := Nat.le_add_right K₂ m
      rw [show K₂ + (m + 1) = (K₂ + m) + 1 by ring]
      by_cases hg : gradient f (x (K₂ + m)) = 0
      · rw [(htraj.framework.terminated_branch _ hg).2.2]; exact ih hm_ge
      · exact (ih hm_ge).trans (htraj.framework.radius_very_succ _ hg (hvery _ hm_ge hg)).1
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp ((eventually_ge_atTop K₂).and
    ((tendsto_zero_iff_norm_tendsto_zero.mp hs_lim).eventually
      (eventually_lt_nhds (htraj.framework.delta_pos K₂))))
  have hK₀_ge2 : K₂ ≤ K₀ := (hK₀ K₀ le_rfl).1
  have hK₀_ge1 : K₁ ≤ K₀ := le_trans hK₂_ge hK₀_ge2
  have hnewton : ∀ k ≥ K₀, (gradHessian f (x k)).IsInvertible ∧ ‖s k‖ < Δ k ∧
      s k = -(gradHessian f (x k)).inverse (gradient f (x k)) := by
    intro k hk
    have hinv_k : (gradHessian f (x k)).IsInvertible :=
      isInvertible_of_coercive hμ_pos (hK₁ k (le_trans hK₀_ge1 hk))
    have hlt : ‖s k‖ < Δ k := lt_of_lt_of_le (hK₀ k hk).2 (hΔ_mono k (le_trans hK₀_ge2 hk))
    refine ⟨hinv_k, hlt, ?_⟩; by_cases hg : gradient f (x k) = 0
    · rw [(htraj.framework.terminated_branch k hg).1, hg, map_zero, neg_zero]
    · obtain ⟨lam, hKKT, _⟩ := exists_kkt_of_unicat hsymm htraj k hg
      have hst := hKKT.stationarity; rw [hKKT.lam_eq_zero_of_lt hlt, zero_smul, add_zero] at hst
      have hinv := inverse_apply_of_coercive hμ_pos (hK₁ k (le_trans hK₀_ge1 hk)) (s k)
      rw [hst, map_neg] at hinv; exact hinv.symm
  refine ⟨K₀, Δ K₂, htraj.framework.delta_pos K₂, μ, hμ_pos, hH_cont, hg_diff,
    fun k hk ↦ hvery k (le_trans hK₀_ge2 hk),
    fun k hk ↦ hΔ_mono k (le_trans hK₀_ge2 hk), hnewton, fun k hk ↦ ?_⟩
  have hk1 : K₁ ≤ k := le_trans hK₀_ge1 hk
  have hupd : x (k + 1) = x k + s k := by
    by_cases hg : gradient f (x k) = 0
    · rw [(htraj.framework.terminated_branch k hg).2.1,
        (htraj.framework.terminated_branch k hg).1, add_zero]
    · have hr := hp.2.2.1.trans (hvery k (le_trans hK₀_ge2 hk) hg)
      rw [htraj.framework.iterate_update k hg]; split_ifs with hc
      · rfl
      · exact absurd hr hc
  let p : H := xStar - x k
  have hnewt_err : x (k + 1) - xStar = (gradHessian f (x k)).inverse
      (gradient f (x k + p) - gradient f (x k) - gradHessian f (x k) p) := by
    have hx_inv := (inverse_apply_of_coercive hμ_pos (hK₁ k hk1) (x k - xStar)).symm
    have hp_neg : gradHessian f (x k) p = -gradHessian f (x k) (x k - xStar) := by
      rw [show p = -(x k - xStar) by simp [p], map_neg]
    rw [hupd, (hnewton k hk).2.2, add_sub_cancel (x k) xStar, hg_star, zero_sub, hp_neg,
      sub_neg_eq_add, map_add, map_neg, ← hx_inv]; abel
  rw [hnewt_err]; exact norm_inverse_apply_le_of_coercive hμ_pos (hK₁ k hk1) _

/-- Local fast convergence of exact UniCAT for merely `C^2` objectives on a finite-dimensional
space: near a local minimizer `xStar` with positive definite Hessian `∇² f xStar ≻ 0`, if
`x k → xStar` and `η₂ < 1 / (1 + ϑ / 2)`, then eventually all active steps are very successful,
`Δ k` is bounded below away from zero, `gradHessian f (x k)` is invertible and `‖s k‖ < Δ k` with
`s k` equal to the exact Newton step `-(∇² f (x k))⁻¹ ∇ f (x k)`, and `x` converges
Q-superlinearly to `xStar`. -/
theorem tr_local_fast_convergence_cat_merely_c2 {f : H → ℝ} {ϑ η₁ η₂ γ₁ γ₂ γ₃ : ℝ}
    {x s : ℕ → H} {Δ : ℕ → ℝ} {xStar : H} (hC2 : ContDiff ℝ 2 f)
    (htraj : IsUniCATTrajectory f ϑ η₁ η₂ γ₁ γ₂ γ₃ x s Δ) (hη₂ : η₂ < 1 / (1 + ϑ / 2))
    (hmin : IsLocalMin f xStar) (hpos : ∀ v : H, v ≠ 0 → 0 < ⟪v, gradHessian f xStar v⟫_ℝ)
    (hlim : Tendsto x atTop (𝓝 xStar)) :
    ∃ K₀ : ℕ, ∃ Δlow > 0,
      (∀ k ≥ K₀, gradient f (x k) ≠ 0 → η₂ ≤ acceptRatio f ϑ (x k) (s k)) ∧
      (∀ k ≥ K₀, Δlow ≤ Δ k) ∧
      (∀ k ≥ K₀, (gradHessian f (x k)).IsInvertible ∧ ‖s k‖ < Δ k ∧
        s k = -(gradHessian f (x k)).inverse (gradient f (x k))) ∧
      ConvergesQSuperlinearlyTo x xStar := by
  obtain ⟨K₀, Δlow, hΔlow, μ, hμ, hH_cont, hg_diff, hvery, hΔ_lb, hnewton, herr⟩ :=
    local_fast_newton_core hC2 htraj hη₂ hmin hpos hlim
  refine ⟨K₀, Δlow, hΔlow, hvery, hΔ_lb, hnewton, ?_⟩
  let p : ℕ → H := fun k ↦ xStar - x k
  have hp_lim : Tendsto p atTop (𝓝 0) := by
    simpa only [p, sub_self] using (tendsto_const_nhds (x := xStar)).sub hlim
  let oscStar : ℕ → ℝ := fun k ↦ (1 / μ) * segmentOscillation (gradHessian f) (x k) (p k)
  have hoscStar_lim : Tendsto oscStar atTop (𝓝 0) := by
    simpa [oscStar] using
      (tendsto_segmentOscillation_zero hH_cont.continuousAt hlim hp_lim).const_mul (1 / μ)
  refine convergesQSuperlinearlyTo_of_eventually_le_mul hoscStar_lim
    (eventually_atTop.mpr ⟨K₀, fun k hk ↦ ?_⟩)
  have hrem_p := norm_grad_sub_gradHessian_le_segmentOscillation
    convex_univ (mem_univ (x k)) (mem_univ (x k + p k)) hH_cont.continuousOn
    (fun _ _ ↦ hg_diff _)
  rw [dist_eq_norm, dist_eq_norm]
  calc ‖x (k + 1) - xStar‖
      ≤ (1 / μ) * ‖gradient f (x k + p k) - gradient f (x k) - gradHessian f (x k) (p k)‖ :=
        herr k hk
    _ ≤ (1 / μ) * (segmentOscillation (gradHessian f) (x k) (p k) * ‖p k‖) :=
        mul_le_mul_of_nonneg_left hrem_p (one_div_nonneg.mpr hμ.le)
    _ = oscStar k * ‖x k - xStar‖ := by simp only [oscStar, p, norm_sub_rev xStar (x k)]; ring

/-- Local fast convergence of exact UniCAT for objectives with `ν`-Hölder continuous Hessian: near
a local minimizer `xStar` with `∇² f xStar ≻ 0`, if `x k → xStar` and `η₂ < 1 / (1 + ϑ / 2)`, then
eventually active steps are very successful, `Δ k ≥ Δlow > 0`, `gradHessian f (x k)` is invertible
and `‖s k‖ < Δ k` with `s k` equal to the exact Newton step, `x` converges Q-superlinearly when
`ν = 0`, and `‖x (k + 1) - xStar‖ ≤ C * ‖x k - xStar‖ ^ (1 + ν)` eventually when `0 < ν`. -/
theorem tr_local_fast_convergence_cat {f : H → ℝ} {ν Lν ϑ η₁ η₂ γ₁ γ₂ γ₃ : ℝ}
    {x s : ℕ → H} {Δ : ℕ → ℝ} {xStar : H} (h : NonconvexAssumptions f ν Lν)
    (htraj : IsUniCATTrajectory f ϑ η₁ η₂ γ₁ γ₂ γ₃ x s Δ) (hη₂ : η₂ < 1 / (1 + ϑ / 2))
    (hmin : IsLocalMin f xStar) (hpos : ∀ v : H, v ≠ 0 → 0 < ⟪v, gradHessian f xStar v⟫_ℝ)
    (hlim : Tendsto x atTop (𝓝 xStar)) :
    ∃ K₀ : ℕ, ∃ Δlow > 0,
      (∀ k ≥ K₀, gradient f (x k) ≠ 0 → η₂ ≤ acceptRatio f ϑ (x k) (s k)) ∧
      (∀ k ≥ K₀, Δlow ≤ Δ k) ∧
      (∀ k ≥ K₀, (gradHessian f (x k)).IsInvertible ∧ ‖s k‖ < Δ k ∧
        s k = -(gradHessian f (x k)).inverse (gradient f (x k))) ∧
      (ν = 0 → ConvergesQSuperlinearlyTo x xStar) ∧
      (0 < ν → ∃ C > 0, ∀ᶠ k in atTop, ‖x (k + 1) - xStar‖ ≤ C * ‖x k - xStar‖ ^ (1 + ν)) := by
  obtain ⟨K₀, Δlow, hΔlow, μ, hμ, _, _, hvery, hΔ_lb, hnewton, herr⟩ :=
    local_fast_newton_core h.contDiff htraj hη₂ hmin hpos hlim
  obtain ⟨_, _, _, _, _, _, hsuper⟩ :=
    tr_local_fast_convergence_cat_merely_c2 h.contDiff htraj hη₂ hmin hpos hlim
  refine ⟨K₀, Δlow, hΔlow, hvery, hΔ_lb, hnewton, fun _ ↦ hsuper, fun hν_pos ↦ ?_⟩
  have hCg_pos : 0 < constCg ν Lν := div_pos h.Lν_pos (by linarith [hν_pos])
  refine ⟨(1 / μ) * constCg ν Lν, mul_pos (one_div_pos.mpr hμ) hCg_pos,
    eventually_atTop.mpr ⟨K₀, fun k hk ↦ ?_⟩⟩
  calc ‖x (k + 1) - xStar‖
      ≤ (1 / μ) * ‖gradient f (x k + (xStar - x k)) - gradient f (x k) -
          gradHessian f (x k) (xStar - x k)‖ := herr k hk
    _ ≤ (1 / μ) * (constCg ν Lν * ‖xStar - x k‖ ^ (1 + ν)) :=
        mul_le_mul_of_nonneg_left (model_approximation_grad h (x k) (xStar - x k))
          (one_div_nonneg.mpr hμ.le)
    _ = ((1 / μ) * constCg ν Lν) * ‖x k - xStar‖ ^ (1 + ν) := by
        rw [norm_sub_rev xStar (x k)]; ring

/-- Nonterminating specialization of `tr_local_fast_convergence_cat`: when `∇ f (x k) ≠ 0` for
all `k : ℕ`, every step for `k ≥ K₀` satisfies `η₂ ≤ acceptRatio f ϑ (x k) (s k)`
unconditionally. -/
theorem tr_local_fast_convergence_cat_nonterminating {f : H → ℝ} {ν Lν ϑ η₁ η₂ γ₁ γ₂ γ₃ : ℝ}
    {x s : ℕ → H} {Δ : ℕ → ℝ} {xStar : H} (h : NonconvexAssumptions f ν Lν)
    (htraj : IsUniCATTrajectory f ϑ η₁ η₂ γ₁ γ₂ γ₃ x s Δ) (hη₂ : η₂ < 1 / (1 + ϑ / 2))
    (hmin : IsLocalMin f xStar) (hpos : ∀ v : H, v ≠ 0 → 0 < ⟪v, gradHessian f xStar v⟫_ℝ)
    (hlim : Tendsto x atTop (𝓝 xStar)) (hactive : ∀ k : ℕ, gradient f (x k) ≠ 0) :
    ∃ K₀ : ℕ, ∃ Δlow > 0,
      (∀ k ≥ K₀, η₂ ≤ acceptRatio f ϑ (x k) (s k)) ∧
      (∀ k ≥ K₀, Δlow ≤ Δ k) ∧
      (∀ k ≥ K₀, (gradHessian f (x k)).IsInvertible ∧ ‖s k‖ < Δ k ∧
        s k = -(gradHessian f (x k)).inverse (gradient f (x k))) ∧
      (ν = 0 → ConvergesQSuperlinearlyTo x xStar) ∧
      (0 < ν → ∃ C > 0, ∀ᶠ k in atTop, ‖x (k + 1) - xStar‖ ≤ C * ‖x k - xStar‖ ^ (1 + ν)) := by
  obtain ⟨K₀, Δlow, hΔlow_pos, hvery, hΔ_lb, hnewton, hsuper, hord⟩ :=
    tr_local_fast_convergence_cat h htraj hη₂ hmin hpos hlim
  exact ⟨K₀, Δlow, hΔlow_pos, fun k hk ↦ hvery k hk (hactive k), hΔ_lb, hnewton, hsuper, hord⟩

/-- Global-to-local fast convergence of exact UniCAT under `ConvexAssumptions` and global
`μ`-strong convexity (`μ > 0`): `xStar` is the unique global minimizer of `f`, the iterates
converge to `xStar` without assuming `x k → xStar` a priori, and all five local fast convergence
properties hold. -/
theorem cat_fast_convergence_strong_convex {f : H → ℝ} {ν Lν μ ϑ η₁ η₂ γ₁ γ₂ γ₃ : ℝ}
    {x s : ℕ → H} {Δ : ℕ → ℝ} {xStar : H}
    (hcvx : ConvexAssumptions f (x 0) ν Lν) (hμ : 0 < μ) (hstrong : StrongConvexOn univ μ f)
    (htraj : IsUniCATTrajectory f ϑ η₁ η₂ γ₁ γ₂ γ₃ x s Δ) (hη₂ : η₂ < 1 / (1 + ϑ / 2))
    (hxStar : IsMinOn f univ xStar) :
    minimizerSet f = {xStar} ∧
    Tendsto x atTop (𝓝 xStar) ∧
    ∃ K₀ : ℕ, ∃ Δlow > 0,
      (∀ k ≥ K₀, gradient f (x k) ≠ 0 → η₂ ≤ acceptRatio f ϑ (x k) (s k)) ∧
      (∀ k ≥ K₀, Δlow ≤ Δ k) ∧
      (∀ k ≥ K₀, (gradHessian f (x k)).IsInvertible ∧ ‖s k‖ < Δ k ∧
        s k = -(gradHessian f (x k)).inverse (gradient f (x k))) ∧
      (ν = 0 → ConvergesQSuperlinearlyTo x xStar) ∧
      (0 < ν → ∃ C > 0, ∀ᶠ k in atTop, ‖x (k + 1) - xStar‖ ≤ C * ‖x k - xStar‖ ^ (1 + ν)) := by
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
    have hgap := tendsto_functionGap_zero_cat hcvx htraj hη₂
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
    tr_local_fast_convergence_cat hcvx.nonconvex htraj hη₂ (hxStar.isLocalMin univ_mem) hpos hlim⟩

end LocalFastConvergence

end Papers.arxiv_2607_19647
