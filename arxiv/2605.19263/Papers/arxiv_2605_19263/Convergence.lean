module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianan Yang, Yiran Wang, Shuai Li, Fujun
   Cao, Xuefei Yan, Junmin Liu, "From Simple to Complex: Curriculum-Guided Physics-Informed
   Neural Networks via Gaussian Mixture Models", arXiv:2605.19263 (v1),
   https://arxiv.org/abs/2605.19263. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2605_19263.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Convergence Analysis for Time-Varying CGMPINN Objectives

Formalizes the nonconvex and Polyak--Łojasiewicz (PL) convergence theory for gradient descent on
time-varying total losses.

## Main declarations

- `Papers.arxiv_2605_19263.descent_with_drift_step`, `sum_grad_norm_sq_le`,
  `summable_grad_norm_sq`, `tsum_grad_norm_sq_le`, `min_grad_norm_sq_le`,
  `min_grad_norm_sq_isBigO`, `tendsto_grad_norm_zero`, `exists_sublinear_convergence_rate`:
  sublinear $O(K^{-1})$ convergence and gradient vanishing under summable objective drift.
- `Papers.arxiv_2605_19263.gradient_eq_zero_of_mapClusterPt`,
  `gradient_eq_zero_of_subseq`, `exists_mapClusterPt_and_gradient_eq_zero`:
  stationarity of accumulation points of bounded GD trajectories under compact-uniform gradient
  convergence to a limit objective.
- `Papers.arxiv_2605_19263.plGap`, `plGap_succ_le`, `pl_le_smooth_of_exists_gt`,
  `plGap_le_unrolled_max_zero`, `plGap_le_unrolled_of_le`, `plGap_le_unrolled_of_exists_gt`,
  `plGap_le_neighborhood_of_le`, `plGap_le_neighborhood_of_exists_gt`, `plGap_limsup_le`,
  `plGap_tendsto_zero_of_summable_drift`, `plGap_zero_drift_linear`:
  uniform PL convergence bounds, including the exact condition $\mu \le L$ for the unrolled
  signed-factor inequalities and unconditional neighborhood/limsup/exact-convergence theorems.
- `Papers.arxiv_2605_19263.exists_nonconvex_timeVarying_pl_witness`:
  concrete nonconvex time-varying PL objective on `EuclideanSpace ℝ (Fin 2)` jointly satisfying all
  optimization assumptions.

## Source correspondence

Formalizes `thm:main_nonconvex`, `rem:main_PL`, `thm:nonconvex_convergence`,
`cor:stationary_points`, `thm:PL_neighborhood`, `cor:PL_exact_conv`, and `cor:zero_drift_linear`
of `main.tex` (`arXiv:2605.19263v1`).

## Formalization Notes

In `thm:PL_neighborhood` (`eq:app_PL_unrolled` and `eq:app_PL_neighborhood`), the unrolled bound
and geometric-series upper bound implicitly assume `0 ≤ 1 - η * μ`, which holds whenever `μ ≤ L`
(automatic once `∃ k θ₀, LStar < LTotal k θ₀` by `pl_le_smooth_of_exists_gt`), whereas constant
objectives `∀ k θ, LTotal k θ = LStar` permit `μ > L` and `1 - η * μ < 0`. See
`README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2605_19263

/-! ### 1. Nonconvex Time-Varying Convergence -/

section NonconvexConvergence

/-- Single-step descent inequality with inter-iteration objective drift for `L`-smooth
time-varying objectives along gradient descent iterates with step size `0 < η ≤ 1 / L`. -/
theorem descent_with_drift_step {p : ℕ} {L LInf η : ℝ}
    {LTotal : ℕ → EuclideanSpace ℝ (Fin p) → ℝ} {θ : ℕ → EuclideanSpace ℝ (Fin p)}
    {ξ : ℕ → ℝ} (hsmooth : IsSmoothTotalLoss L LInf LTotal) (hgd : IsGDSequence LTotal η θ)
    {k : ℕ} (hdrift : LTotal (k + 1) (θ (k + 1)) - LTotal k (θ (k + 1)) ≤ ξ k)
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / L) :
    LTotal (k + 1) (θ (k + 1)) ≤
      LTotal k (θ k) - (η / 2) * ‖gradient (LTotal k) (θ k)‖ ^ 2 + ξ k := by
  obtain ⟨hL_pos, _, hLip, _⟩ := isSmoothTotalLoss_iff.mp hsmooth
  have hstep : θ (k + 1) = θ k - η • gradient (LTotal k) (θ k) := isGDSequence_iff.mp hgd k
  have hdesc := (hLip k).apply_le_add_inner_add_div_norm_sq (θ k) (θ (k + 1))
  have hdiff : θ (k + 1) - θ k = -(η • gradient (LTotal k) (θ k)) := by
    rw [hstep, sub_sub_cancel_left]
  rw [hdiff, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_neg, norm_smul, Real.norm_of_nonneg hη_pos.le, mul_pow] at hdesc
  have hLη : L * η ≤ 1 := (le_div_iff₀' hL_pos).mp hη_le
  have hquad : L / 2 * (η ^ 2 * ‖gradient (LTotal k) (θ k)‖ ^ 2) ≤
      (η / 2) * ‖gradient (LTotal k) (θ k)‖ ^ 2 := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  linarith

/-- Telescoping upper bound on the finite sum of squared gradient norms under summable drift. -/
theorem sum_grad_norm_sq_le {p : ℕ} {L LInf η : ℝ}
    {LTotal : ℕ → EuclideanSpace ℝ (Fin p) → ℝ} {θ : ℕ → EuclideanSpace ℝ (Fin p)}
    {ξ : ℕ → ℝ} (hsmooth : IsSmoothTotalLoss L LInf LTotal)
    (hdrift : HasSummableDrift LTotal η θ ξ) (hη_pos : 0 < η) (hη_le : η ≤ 1 / L)
    (K : ℕ) :
    (η / 2) * ∑ k ∈ Finset.range (K + 1), ‖gradient (LTotal k) (θ k)‖ ^ 2 ≤
      LTotal 0 (θ 0) - LInf + ∑' k, ξ k := by
  obtain ⟨_, _, _, hInf⟩ := isSmoothTotalLoss_iff.mp hsmooth
  obtain ⟨hgd, hξ_nonneg, hξ_sum, hξ_le⟩ := hasSummableDrift_iff.mp hdrift
  have hsum :
      ∑ k ∈ Finset.range (K + 1), (η / 2) * ‖gradient (LTotal k) (θ k)‖ ^ 2 ≤
        ∑ k ∈ Finset.range (K + 1),
          ((LTotal k (θ k) - LTotal (k + 1) (θ (k + 1))) + ξ k) :=
    Finset.sum_le_sum fun k _ ↦ by
      linarith [descent_with_drift_step hsmooth hgd (hξ_le k) hη_pos hη_le]
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  have htel :
      ∑ k ∈ Finset.range (K + 1), (LTotal k (θ k) - LTotal (k + 1) (θ (k + 1))) =
        LTotal 0 (θ 0) - LTotal (K + 1) (θ (K + 1)) := by
    simpa using Finset.sum_range_sub' (fun k ↦ LTotal k (θ k)) (K + 1)
  have hξ_tsum : ∑ k ∈ Finset.range (K + 1), ξ k ≤ ∑' k, ξ k :=
    hξ_sum.sum_le_tsum (Finset.range (K + 1)) fun k _ ↦ hξ_nonneg k
  linarith [hInf (K + 1) (θ (K + 1))]

/-- Square-summability of the gradient norms along gradient descent under summable drift. -/
theorem summable_grad_norm_sq {p : ℕ} {L LInf η : ℝ}
    {LTotal : ℕ → EuclideanSpace ℝ (Fin p) → ℝ} {θ : ℕ → EuclideanSpace ℝ (Fin p)}
    {ξ : ℕ → ℝ} (hsmooth : IsSmoothTotalLoss L LInf LTotal)
    (hdrift : HasSummableDrift LTotal η θ ξ) (hη_pos : 0 < η) (hη_le : η ≤ 1 / L) :
    Summable fun k ↦ ‖gradient (LTotal k) (θ k)‖ ^ 2 := by
  refine summable_of_sum_range_le (fun k ↦ sq_nonneg _)
    (c := (2 / η) * (LTotal 0 (θ 0) - LInf + ∑' k, ξ k)) fun n ↦ ?_
  have hsub : ∑ k ∈ Finset.range n, ‖gradient (LTotal k) (θ k)‖ ^ 2 ≤
      ∑ k ∈ Finset.range (n + 1), ‖gradient (LTotal k) (θ k)‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ n))
      fun _ _ _ ↦ sq_nonneg _
  have hmul : (η / 2) * ∑ k ∈ Finset.range n, ‖gradient (LTotal k) (θ k)‖ ^ 2 ≤
      LTotal 0 (θ 0) - LInf + ∑' k, ξ k :=
    (mul_le_mul_of_nonneg_left hsub (half_pos hη_pos).le).trans
      (sum_grad_norm_sq_le hsmooth hdrift hη_pos hη_le n)
  simpa [div_div_eq_mul_div, mul_comm, div_eq_mul_inv] using
    (le_div_iff₀' (half_pos hη_pos)).mpr hmul

/-- Explicit upper bound on the infinite series of squared gradient norms under summable drift. -/
theorem tsum_grad_norm_sq_le {p : ℕ} {L LInf η : ℝ}
    {LTotal : ℕ → EuclideanSpace ℝ (Fin p) → ℝ} {θ : ℕ → EuclideanSpace ℝ (Fin p)}
    {ξ : ℕ → ℝ} (hsmooth : IsSmoothTotalLoss L LInf LTotal)
    (hdrift : HasSummableDrift LTotal η θ ξ) (hη_pos : 0 < η) (hη_le : η ≤ 1 / L) :
    (η / 2) * ∑' k, ‖gradient (LTotal k) (θ k)‖ ^ 2 ≤
      LTotal 0 (θ 0) - LInf + ∑' k, ξ k := by
  have hsum := summable_grad_norm_sq hsmooth hdrift hη_pos hη_le
  have htend : Tendsto
      (fun n : ℕ ↦ (η / 2) * ∑ k ∈ Finset.range (n + 1), ‖gradient (LTotal k) (θ k)‖ ^ 2)
      atTop (𝓝 ((η / 2) * ∑' k, ‖gradient (LTotal k) (θ k)‖ ^ 2)) :=
    (hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul (η / 2)
  exact le_of_tendsto htend
    (Eventually.of_forall fun n ↦ sum_grad_norm_sq_le hsmooth hdrift hη_pos hη_le n)

/-- Sublinear $O(K^{-1})$ upper bound on the minimum squared gradient norm over steps `0..K`. -/
theorem min_grad_norm_sq_le {p : ℕ} {L LInf η : ℝ}
    {LTotal : ℕ → EuclideanSpace ℝ (Fin p) → ℝ} {θ : ℕ → EuclideanSpace ℝ (Fin p)}
    {ξ : ℕ → ℝ} (hsmooth : IsSmoothTotalLoss L LInf LTotal)
    (hdrift : HasSummableDrift LTotal η θ ξ) (hη_pos : 0 < η) (hη_le : η ≤ 1 / L)
    (K : ℕ) :
    (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one
        (fun t ↦ ‖gradient (LTotal t) (θ t)‖ ^ 2) ≤
      (2 / (η * ((K : ℝ) + 1))) * (LTotal 0 (θ 0) - LInf + ∑' k, ξ k) := by
  set m := (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one
    (fun t ↦ ‖gradient (LTotal t) (θ t)‖ ^ 2)
  have hm_le : ((K : ℝ) + 1) * m ≤
      ∑ k ∈ Finset.range (K + 1), ‖gradient (LTotal k) (θ k)‖ ^ 2 := by
    have hsum : ∑ _k ∈ Finset.range (K + 1), m ≤
        ∑ k ∈ Finset.range (K + 1), ‖gradient (LTotal k) (θ k)‖ ^ 2 :=
      Finset.sum_le_sum fun k hk ↦ Finset.inf'_le (fun t ↦ ‖gradient (LTotal t) (θ t)‖ ^ 2) hk
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      using hsum
  have hden_pos : 0 < η * ((K : ℝ) + 1) := mul_pos hη_pos (by positivity)
  have hmul : (η * ((K : ℝ) + 1) / 2) * m ≤ LTotal 0 (θ 0) - LInf + ∑' k, ξ k := by
    calc (η * ((K : ℝ) + 1) / 2) * m
        = (η / 2) * (((K : ℝ) + 1) * m) := by ring
      _ ≤ (η / 2) * ∑ k ∈ Finset.range (K + 1), ‖gradient (LTotal k) (θ k)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hm_le (half_pos hη_pos).le
      _ ≤ LTotal 0 (θ 0) - LInf + ∑' k, ξ k :=
          sum_grad_norm_sq_le hsmooth hdrift hη_pos hη_le K
  simpa [div_div_eq_mul_div, mul_comm, div_eq_mul_inv] using
    (le_div_iff₀' (half_pos hden_pos)).mpr hmul

/-- Asymptotic $O((K + 1)^{-1})$ rate for the running minimum squared gradient norm. -/
theorem min_grad_norm_sq_isBigO {p : ℕ} {L LInf η : ℝ}
    {LTotal : ℕ → EuclideanSpace ℝ (Fin p) → ℝ} {θ : ℕ → EuclideanSpace ℝ (Fin p)}
    {ξ : ℕ → ℝ} (hsmooth : IsSmoothTotalLoss L LInf LTotal)
    (hdrift : HasSummableDrift LTotal η θ ξ) (hη_pos : 0 < η) (hη_le : η ≤ 1 / L) :
    (fun K : ℕ ↦ (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one
        (fun t ↦ ‖gradient (LTotal t) (θ t)‖ ^ 2)) =O[atTop]
      (fun K : ℕ ↦ ((K : ℝ) + 1)⁻¹) := by
  let C : ℝ := (2 / η) * (LTotal 0 (θ 0) - LInf + ∑' k, ξ k)
  refine Asymptotics.IsBigO.of_bound C (Eventually.of_forall fun K ↦ ?_)
  have hmin_nn : 0 ≤ (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one
      (fun t ↦ ‖gradient (LTotal t) (θ t)‖ ^ 2) :=
    (Finset.le_inf'_iff Finset.nonempty_range_add_one _).mpr fun t _ ↦ sq_nonneg _
  rw [Real.norm_of_nonneg hmin_nn, Real.norm_of_nonneg (by positivity)]
  have hη_ne : η ≠ 0 := hη_pos.ne'
  have hK1_ne : (K : ℝ) + 1 ≠ 0 := by positivity
  refine (min_grad_norm_sq_le hsmooth hdrift hη_pos hη_le K).trans_eq ?_
  simp only [C]; field_simp

/-- Vanishing of the gradient norms along gradient descent iterates under summable drift. -/
theorem tendsto_grad_norm_zero {p : ℕ} {L LInf η : ℝ}
    {LTotal : ℕ → EuclideanSpace ℝ (Fin p) → ℝ} {θ : ℕ → EuclideanSpace ℝ (Fin p)}
    {ξ : ℕ → ℝ} (hsmooth : IsSmoothTotalLoss L LInf LTotal)
    (hdrift : HasSummableDrift LTotal η θ ξ) (hη_pos : 0 < η) (hη_le : η ≤ 1 / L) :
    Tendsto (fun k ↦ ‖gradient (LTotal k) (θ k)‖) atTop (𝓝 0) := by
  have hsq := (summable_grad_norm_sq hsmooth hdrift hη_pos hη_le).tendsto_atTop_zero
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)

/-- Existence of a uniform constant `C > 0` witnessing the $C / (K + 1)$ sublinear rate and
asymptotic stationarity for time-varying gradient descent. -/
theorem exists_sublinear_convergence_rate {p : ℕ} {L LInf η : ℝ}
    {LTotal : ℕ → EuclideanSpace ℝ (Fin p) → ℝ} {θ : ℕ → EuclideanSpace ℝ (Fin p)}
    {ξ : ℕ → ℝ} (hsmooth : IsSmoothTotalLoss L LInf LTotal)
    (hdrift : HasSummableDrift LTotal η θ ξ) (hη_pos : 0 < η) (hη_le : η ≤ 1 / L) :
    ∃ C : ℝ, 0 < C ∧
      (∀ K : ℕ, (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one
        (fun t ↦ ‖gradient (LTotal t) (θ t)‖ ^ 2) ≤ C / ((K : ℝ) + 1)) ∧
      Tendsto (fun k ↦ ‖gradient (LTotal k) (θ k)‖) atTop (𝓝 0) := by
  let C₀ : ℝ := (2 / η) * (LTotal 0 (θ 0) - LInf + ∑' k, ξ k)
  refine ⟨max 1 C₀, lt_of_lt_of_le zero_lt_one (le_max_left 1 C₀), fun K ↦ ?_,
    tendsto_grad_norm_zero hsmooth hdrift hη_pos hη_le⟩
  have hη_ne : η ≠ 0 := hη_pos.ne'
  have hK1_ne : (K : ℝ) + 1 ≠ 0 := by positivity
  have hrew : (2 / (η * ((K : ℝ) + 1))) * (LTotal 0 (θ 0) - LInf + ∑' k, ξ k) =
      C₀ / ((K : ℝ) + 1) := by simp only [C₀]; field_simp
  exact (min_grad_norm_sq_le hsmooth hdrift hη_pos hη_le K).trans
    (hrew.le.trans (div_le_div_of_nonneg_right (le_max_right 1 C₀) (by positivity)))

end NonconvexConvergence

/-! ### 2. Stationarity of Accumulation Points -/

section StationaryAccumulation

private lemma gradient_eq_zero_of_compact_near {p : ℕ} {L LInf η : ℝ}
    {LTotal : ℕ → EuclideanSpace ℝ (Fin p) → ℝ} {θ : ℕ → EuclideanSpace ℝ (Fin p)}
    {ξ : ℕ → ℝ} (hsmooth : IsSmoothTotalLoss L LInf LTotal)
    (hdrift : HasSummableDrift LTotal η θ ξ) (hη_pos : 0 < η) (hη_le : η ≤ 1 / L)
    (LInfObj : EuclideanSpace ℝ (Fin p) → ℝ)
    (huni : ∀ K : Set (EuclideanSpace ℝ (Fin p)), IsCompact K →
      TendstoUniformlyOn (fun k x ↦ gradient (LTotal k) x) (gradient LInfObj) atTop K)
    {K : Set (EuclideanSpace ℝ (Fin p))} (hK : IsCompact K)
    {θBar : EuclideanSpace ℝ (Fin p)} (hθBar : θBar ∈ K)
    (hnear : ∀ δ > 0, ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ dist (θ k) θBar < δ) :
    gradient LInfObj θBar = 0 := by
  obtain ⟨hL_pos, _, hLip, _⟩ := isSmoothTotalLoss_iff.mp hsmooth
  have hvanish := tendsto_grad_norm_zero hsmooth hdrift hη_pos hη_le
  rw [← norm_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
  rw [zero_add]
  have hunif_K := huni K hK
  rw [Metric.tendstoUniformlyOn_iff] at hunif_K
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hunif_K (ε / 3) (by positivity))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp hvanish (ε / 3) (by positivity))
  obtain ⟨k, hk_ge, hk_ball⟩ := hnear (ε / (3 * L)) (by positivity) (max N₁ N₂)
  have ht1 : ‖gradient LInfObj θBar - gradient (LTotal k) θBar‖ < ε / 3 := by
    simpa [dist_eq_norm] using hN₁ k (le_trans (le_max_left N₁ N₂) hk_ge) θBar hθBar
  have ht2_lt : ‖gradient (LTotal k) θBar - gradient (LTotal k) (θ k)‖ < ε / 3 := by
    have hL_ne : L ≠ 0 := hL_pos.ne'
    have hlt : L * ‖θBar - θ k‖ < ε / 3 := by
      rw [norm_sub_rev, ← dist_eq_norm]
      have := mul_lt_mul_of_pos_left hk_ball hL_pos
      rwa [show L * (ε / (3 * L)) = ε / 3 by field_simp] at this
    exact ((hLip k).lipschitz θBar (θ k)).trans_lt hlt
  have ht3 : ‖gradient (LTotal k) (θ k)‖ < ε / 3 := by
    simpa [dist_zero_right] using hN₂ k (le_trans (le_max_right N₁ N₂) hk_ge)
  have htri : ‖gradient LInfObj θBar‖ ≤
      ‖gradient LInfObj θBar - gradient (LTotal k) θBar‖ +
        ‖gradient (LTotal k) θBar - gradient (LTotal k) (θ k)‖ +
        ‖gradient (LTotal k) (θ k)‖ := by
    calc ‖gradient LInfObj θBar‖
        = ‖(gradient LInfObj θBar - gradient (LTotal k) θBar) +
            (gradient (LTotal k) θBar - gradient (LTotal k) (θ k)) +
            gradient (LTotal k) (θ k)‖ := by abel_nf
      _ ≤ ‖(gradient LInfObj θBar - gradient (LTotal k) θBar) +
            (gradient (LTotal k) θBar - gradient (LTotal k) (θ k))‖ +
            ‖gradient (LTotal k) (θ k)‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (norm_add_le _ _) le_rfl
  linarith

/-- Every accumulation point of a bounded gradient descent trajectory is a stationary point of
the limit objective `LInfObj` when gradients converge uniformly on compact sets. -/
theorem gradient_eq_zero_of_mapClusterPt {p : ℕ} {L LInf η : ℝ}
    {LTotal : ℕ → EuclideanSpace ℝ (Fin p) → ℝ} {θ : ℕ → EuclideanSpace ℝ (Fin p)}
    {ξ : ℕ → ℝ} (hsmooth : IsSmoothTotalLoss L LInf LTotal)
    (hdrift : HasSummableDrift LTotal η θ ξ) (hη_pos : 0 < η) (hη_le : η ≤ 1 / L)
    (hbounded : Bornology.IsBounded (Set.range θ))
    (LInfObj : EuclideanSpace ℝ (Fin p) → ℝ) (hC1 : ContDiff ℝ 1 LInfObj)
    (huni : ∀ K : Set (EuclideanSpace ℝ (Fin p)), IsCompact K →
      TendstoUniformlyOn (fun k x ↦ gradient (LTotal k) x) (gradient LInfObj) atTop K)
    {θBar : EuclideanSpace ℝ (Fin p)} (hcluster : MapClusterPt θBar atTop θ) :
    HasGradientAt LInfObj 0 θBar ∧ gradient LInfObj θBar = 0 := by
  have hθBar_mem : θBar ∈ closure (Set.range θ) := by
    rw [mem_closure_iff_clusterPt]
    have hcl : ClusterPt θBar (map θ atTop) := hcluster
    exact hcl.mono (Filter.le_principal_iff.mpr (Filter.mem_map.mpr
      (Eventually.of_forall Set.mem_range_self)))
  have hgrad0 : gradient LInfObj θBar = 0 := by
    refine gradient_eq_zero_of_compact_near hsmooth hdrift hη_pos hη_le LInfObj huni
      hbounded.isCompact_closure hθBar_mem fun δ hδ N ↦ ?_
    have hfreq : ∃ᶠ k in atTop, dist (θ k) θBar < δ :=
      Filter.Frequently.mono (hcluster.frequently (Metric.ball_mem_nhds θBar hδ)) fun _ h ↦ h
    exact (hfreq.and_eventually (eventually_ge_atTop N)).exists.imp fun k ⟨h1, h2⟩ ↦ ⟨h2, h1⟩
  have hhas : HasGradientAt LInfObj 0 θBar := by
    have hdiff := (hC1.differentiable one_ne_zero θBar).hasGradientAt
    rwa [hgrad0] at hdiff
  exact ⟨hhas, hgrad0⟩

/-- Any convergent subsequence limit of a gradient descent trajectory is a stationary point of
`LInfObj` when gradients converge uniformly on compact sets. -/
theorem gradient_eq_zero_of_subseq {p : ℕ} {L LInf η : ℝ}
    {LTotal : ℕ → EuclideanSpace ℝ (Fin p) → ℝ} {θ : ℕ → EuclideanSpace ℝ (Fin p)}
    {ξ : ℕ → ℝ} (hsmooth : IsSmoothTotalLoss L LInf LTotal)
    (hdrift : HasSummableDrift LTotal η θ ξ) (hη_pos : 0 < η) (hη_le : η ≤ 1 / L)
    (LInfObj : EuclideanSpace ℝ (Fin p) → ℝ) (hC1 : ContDiff ℝ 1 LInfObj)
    (huni : ∀ K : Set (EuclideanSpace ℝ (Fin p)), IsCompact K →
      TendstoUniformlyOn (fun k x ↦ gradient (LTotal k) x) (gradient LInfObj) atTop K)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {θBar : EuclideanSpace ℝ (Fin p)}
    (hconv : Tendsto (θ ∘ φ) atTop (𝓝 θBar)) :
    HasGradientAt LInfObj 0 θBar ∧ gradient LInfObj θBar = 0 := by
  have hgrad0 : gradient LInfObj θBar = 0 := by
    refine gradient_eq_zero_of_compact_near hsmooth hdrift hη_pos hη_le LInfObj huni
      hconv.isCompact_insert_range (Set.mem_insert θBar _) fun δ hδ N ↦ ?_
    obtain ⟨M, hM⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hconv δ hδ)
    exact ⟨φ (max N M), le_trans (le_max_left N M) (hφ.id_le _), hM _ (le_max_right N M)⟩
  have hhas : HasGradientAt LInfObj 0 θBar := by
    have hdiff := (hC1.differentiable one_ne_zero θBar).hasGradientAt
    rwa [hgrad0] at hdiff
  exact ⟨hhas, hgrad0⟩

/-- Any bounded gradient descent trajectory admits at least one accumulation point, and every
such accumulation point is stationary for `LInfObj`. -/
theorem exists_mapClusterPt_and_gradient_eq_zero {p : ℕ} {L LInf η : ℝ}
    {LTotal : ℕ → EuclideanSpace ℝ (Fin p) → ℝ} {θ : ℕ → EuclideanSpace ℝ (Fin p)}
    {ξ : ℕ → ℝ} (hsmooth : IsSmoothTotalLoss L LInf LTotal)
    (hdrift : HasSummableDrift LTotal η θ ξ) (hη_pos : 0 < η) (hη_le : η ≤ 1 / L)
    (hbounded : Bornology.IsBounded (Set.range θ))
    (LInfObj : EuclideanSpace ℝ (Fin p) → ℝ) (hC1 : ContDiff ℝ 1 LInfObj)
    (huni : ∀ K : Set (EuclideanSpace ℝ (Fin p)), IsCompact K →
      TendstoUniformlyOn (fun k x ↦ gradient (LTotal k) x) (gradient LInfObj) atTop K) :
    ∃ θBar : EuclideanSpace ℝ (Fin p),
      MapClusterPt θBar atTop θ ∧ HasGradientAt LInfObj 0 θBar ∧ gradient LInfObj θBar = 0 := by
  have hle : map θ atTop ≤ 𝓟 (closure (Set.range θ)) :=
    Filter.le_principal_iff.mpr (Filter.mem_map.mpr
      (Eventually.of_forall fun k ↦ subset_closure (Set.mem_range_self k)))
  obtain ⟨θBar, _, hcluster⟩ := hbounded.isCompact_closure.exists_clusterPt hle
  exact ⟨θBar, hcluster,
    gradient_eq_zero_of_mapClusterPt hsmooth hdrift hη_pos hη_le hbounded LInfObj hC1 huni hcluster⟩

end StationaryAccumulation

/-! ### 3. Polyak--Łojasiewicz Convergence Analysis -/

section PLConvergence

/-- Objective gap `LTotal k (θ k) - LStar` at iteration `k`. -/
@[expose] def plGap {p : ℕ} (LTotal : ℕ → EuclideanSpace ℝ (Fin p) → ℝ)
    (θ : ℕ → EuclideanSpace ℝ (Fin p)) (LStar : ℝ) (k : ℕ) : ℝ :=
  LTotal k (θ k) - LStar

/-- Defining formula for `plGap`. -/
lemma plGap_def {p : ℕ} (LTotal : ℕ → EuclideanSpace ℝ (Fin p) → ℝ)
    (θ : ℕ → EuclideanSpace ℝ (Fin p)) (LStar : ℝ) (k : ℕ) :
    plGap LTotal θ LStar k = LTotal k (θ k) - LStar := rfl

/-- Pointwise evaluation rule for `plGap`. -/
@[simp]
lemma plGap_apply {p : ℕ} (LTotal : ℕ → EuclideanSpace ℝ (Fin p) → ℝ)
    (θ : ℕ → EuclideanSpace ℝ (Fin p)) (LStar : ℝ) (k : ℕ) :
    plGap LTotal θ LStar k = LTotal k (θ k) - LStar := rfl

/-- Under a uniform PL condition, `plGap` is nonnegative at every iteration. -/
theorem plGap_nonneg {p : ℕ} {μ LStar : ℝ} {LTotal : ℕ → EuclideanSpace ℝ (Fin p) → ℝ}
    (hpl : IsUniformPL μ LStar LTotal) (θ : ℕ → EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    0 ≤ plGap LTotal θ LStar k := by
  rw [plGap_def]
  exact (isUniformPL_iff.mp hpl k).sub_nonneg (θ k)

/-- One-step PL recursion `E_{k+1} ≤ (1 - η μ) E_k + ξ_k` (unconditional on `μ ≤ L`). -/
theorem plGap_succ_le {p : ℕ} {L LInf μ LStar η : ℝ}
    {LTotal : ℕ → EuclideanSpace ℝ (Fin p) → ℝ} {θ : ℕ → EuclideanSpace ℝ (Fin p)}
    {ξ : ℕ → ℝ} (hsmooth : IsSmoothTotalLoss L LInf LTotal)
    (hpl : IsUniformPL μ LStar LTotal) (hgd : IsGDSequence LTotal η θ)
    {k : ℕ} (hdrift : LTotal (k + 1) (θ (k + 1)) - LTotal k (θ (k + 1)) ≤ ξ k)
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / L) :
    plGap LTotal θ LStar (k + 1) ≤ (1 - η * μ) * plGap LTotal θ LStar k + ξ k := by
  have hstep := descent_with_drift_step hsmooth hgd hdrift hη_pos hη_le
  have hpl_k := (isUniformPL_iff.mp hpl k).two_mul_sub_le_norm_sq (θ k)
  have hmul : η * μ * (LTotal k (θ k) - LStar) ≤ (η / 2) * ‖gradient (LTotal k) (θ k)‖ ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left hpl_k (half_pos hη_pos).le]
  rw [plGap_def, plGap_def]
  linarith

/-- Whenever `LTotal` takes at least one value strictly above `LStar`, any uniform PL constant `μ`
cannot exceed the smoothness constant `L`. -/
theorem pl_le_smooth_of_exists_gt {p : ℕ} {L LInf μ LStar : ℝ}
    {LTotal : ℕ → EuclideanSpace ℝ (Fin p) → ℝ}
    (hsmooth : IsSmoothTotalLoss L LInf LTotal) (hpl : IsUniformPL μ LStar LTotal)
    (hgt : ∃ k : ℕ, ∃ θ₀ : EuclideanSpace ℝ (Fin p), LStar < LTotal k θ₀) :
    μ ≤ L := by
  obtain ⟨hL_pos, _, hLip, _⟩ := isSmoothTotalLoss_iff.mp hsmooth
  obtain ⟨k, θ₀, hθ₀⟩ := hgt
  have hpl_k := isUniformPL_iff.mp hpl k
  let θ₁ : EuclideanSpace ℝ (Fin p) := θ₀ - (1 / L) • gradient (LTotal k) θ₀
  have hdesc := (hLip k).apply_le_add_inner_add_div_norm_sq θ₀ θ₁
  have hdiff : θ₁ - θ₀ = -((1 / L) • gradient (LTotal k) θ₀) := by
    simp only [θ₁, sub_sub_cancel_left]
  rw [hdiff, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_neg, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / L), mul_pow] at hdesc
  have hL_ne : L ≠ 0 := hL_pos.ne'
  have hsimp : -(1 / L * ‖gradient (LTotal k) θ₀‖ ^ 2) +
      L / 2 * ((1 / L) ^ 2 * ‖gradient (LTotal k) θ₀‖ ^ 2) =
      -(1 / (2 * L)) * ‖gradient (LTotal k) θ₀‖ ^ 2 := by field_simp; ring
  have hmul : (1 / (2 * L)) * (2 * μ * (LTotal k θ₀ - LStar)) ≤
      (1 / (2 * L)) * ‖gradient (LTotal k) θ₀‖ ^ 2 :=
    mul_le_mul_of_nonneg_left (hpl_k.two_mul_sub_le_norm_sq θ₀) (by positivity)
  have hrewrite : (1 / (2 * L)) * (2 * μ * (LTotal k θ₀ - LStar)) =
      (μ / L) * (LTotal k θ₀ - LStar) := by field_simp
  have hgap_pos : 0 < LTotal k θ₀ - LStar := sub_pos.mpr hθ₀
  have hineq : (μ / L) * (LTotal k θ₀ - LStar) ≤ LTotal k θ₀ - LStar := by
    linarith [hpl_k.le_apply θ₁]
  exact (div_le_one hL_pos).mp (by nlinarith)

private lemma mul_pl_le_one {L μ η : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hη : η ≤ 1 / L) (hμL : μ ≤ L) :
    η * μ ≤ 1 := by
  have hL_ne : L ≠ 0 := hL.ne'
  simpa [hL_ne] using mul_le_mul hη hμL hμ.le (by positivity)

private lemma plGap_eq_zero_of_not_exists_gt {p : ℕ} {μ LStar : ℝ}
    {LTotal : ℕ → EuclideanSpace ℝ (Fin p) → ℝ} (hpl : IsUniformPL μ LStar LTotal)
    (hnot : ¬ ∃ k₀ : ℕ, ∃ θ₀ : EuclideanSpace ℝ (Fin p), LStar < LTotal k₀ θ₀)
    (θ : ℕ → EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    plGap LTotal θ LStar k = 0 := by
  rw [plGap_def]
  have hle : LTotal k (θ k) ≤ LStar := by
    by_contra hlt; exact hnot ⟨k, θ k, lt_of_not_ge hlt⟩
  exact sub_eq_zero.mpr (le_antisymm hle ((isUniformPL_iff.mp hpl k).le_apply (θ k)))

/-- Unconditional unrolled PL recurrence bound using the clamped contraction factor
`max 0 (1 - η * μ)`. -/
theorem plGap_le_unrolled_max_zero {p : ℕ} {L LInf μ LStar η : ℝ}
    {LTotal : ℕ → EuclideanSpace ℝ (Fin p) → ℝ} {θ : ℕ → EuclideanSpace ℝ (Fin p)}
    {ξ : ℕ → ℝ} (hsmooth : IsSmoothTotalLoss L LInf LTotal)
    (hpl : IsUniformPL μ LStar LTotal) (hgd : IsGDSequence LTotal η θ)
    (hdrift : ∀ k : ℕ, LTotal (k + 1) (θ (k + 1)) - LTotal k (θ (k + 1)) ≤ ξ k)
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / L) (k : ℕ) :
    plGap LTotal θ LStar k ≤
      (max 0 (1 - η * μ)) ^ k * plGap LTotal θ LStar 0 +
        ∑ t ∈ Finset.range k, (max 0 (1 - η * μ)) ^ (k - 1 - t) * ξ t := by
  let q : ℝ := max 0 (1 - η * μ)
  have hq_nn : 0 ≤ q := le_max_left 0 _
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : plGap LTotal θ LStar (k + 1) ≤ q * plGap LTotal θ LStar k + ξ k := by
      have h2 : (1 - η * μ) * plGap LTotal θ LStar k ≤ q * plGap LTotal θ LStar k :=
        mul_le_mul_of_nonneg_right (le_max_right 0 _) (plGap_nonneg hpl θ k)
      linarith [plGap_succ_le hsmooth hpl hgd (hdrift k) hη_pos hη_le]
    have hmul := mul_le_mul_of_nonneg_left ih hq_nn
    have hrhs : q * (q ^ k * plGap LTotal θ LStar 0 +
          ∑ t ∈ Finset.range k, q ^ (k - 1 - t) * ξ t) + ξ k =
        q ^ (k + 1) * plGap LTotal θ LStar 0 +
          ∑ t ∈ Finset.range (k + 1), q ^ (k + 1 - 1 - t) * ξ t := by
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul,
        mul_add, Finset.mul_sum]
      have hsum_eq : ∑ t ∈ Finset.range k, q * (q ^ (k - 1 - t) * ξ t) =
          ∑ t ∈ Finset.range k, q ^ (k - t) * ξ t := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have htk : t < k := Finset.mem_range.mp ht
        rw [show k - t = (k - 1 - t) + 1 by omega, pow_succ']; ring
      rw [hsum_eq]; ring
    exact hstep.trans (by linarith)

/-- Unrolled PL inequality under the sharp condition `μ ≤ L` ensuring `0 ≤ 1 - η * μ`. -/
theorem plGap_le_unrolled_of_le {p : ℕ} {L LInf μ LStar η : ℝ}
    {LTotal : ℕ → EuclideanSpace ℝ (Fin p) → ℝ} {θ : ℕ → EuclideanSpace ℝ (Fin p)}
    {ξ : ℕ → ℝ} (hsmooth : IsSmoothTotalLoss L LInf LTotal)
    (hpl : IsUniformPL μ LStar LTotal) (hgd : IsGDSequence LTotal η θ)
    (hdrift : ∀ k : ℕ, LTotal (k + 1) (θ (k + 1)) - LTotal k (θ (k + 1)) ≤ ξ k)
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / L) (hμ_le : μ ≤ L) (k : ℕ) :
    plGap LTotal θ LStar k ≤
      (1 - η * μ) ^ k * plGap LTotal θ LStar 0 +
        ∑ t ∈ Finset.range k, (1 - η * μ) ^ (k - 1 - t) * ξ t := by
  obtain ⟨hL_pos, _, _, _⟩ := isSmoothTotalLoss_iff.mp hsmooth
  have hημ_le := mul_pl_le_one hL_pos (isUniformPL_iff.mp hpl 0).pos hη_le hμ_le
  have hmax : max 0 (1 - η * μ) = 1 - η * μ := max_eq_right (sub_nonneg.mpr hημ_le)
  simpa [hmax] using plGap_le_unrolled_max_zero hsmooth hpl hgd hdrift hη_pos hη_le k

/-- Unrolled PL inequality whenever `LTotal` achieves at least one value strictly above `LStar`. -/
theorem plGap_le_unrolled_of_exists_gt {p : ℕ} {L LInf μ LStar η : ℝ}
    {LTotal : ℕ → EuclideanSpace ℝ (Fin p) → ℝ} {θ : ℕ → EuclideanSpace ℝ (Fin p)}
    {ξ : ℕ → ℝ} (hsmooth : IsSmoothTotalLoss L LInf LTotal)
    (hpl : IsUniformPL μ LStar LTotal) (hgd : IsGDSequence LTotal η θ)
    (hdrift : ∀ k : ℕ, LTotal (k + 1) (θ (k + 1)) - LTotal k (θ (k + 1)) ≤ ξ k)
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / L)
    (hgt : ∃ k₀ : ℕ, ∃ θ₀ : EuclideanSpace ℝ (Fin p), LStar < LTotal k₀ θ₀) (k : ℕ) :
    plGap LTotal θ LStar k ≤
      (1 - η * μ) ^ k * plGap LTotal θ LStar 0 +
        ∑ t ∈ Finset.range k, (1 - η * μ) ^ (k - 1 - t) * ξ t :=
  plGap_le_unrolled_of_le hsmooth hpl hgd hdrift hη_pos hη_le
    (pl_le_smooth_of_exists_gt hsmooth hpl hgt) k

private lemma sum_pow_sub_eq_div {q : ℝ} (hq_lt : q < 1) (k : ℕ) :
    ∑ t ∈ Finset.range k, q ^ (k - 1 - t) = (1 - q ^ k) / (1 - q) := by
  refine (eq_div_iff (sub_ne_zero.mpr hq_lt.ne')).mpr ?_
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero]
    have hsum_eq : ∑ t ∈ Finset.range k, q ^ (k - t) =
        q * ∑ t ∈ Finset.range k, q ^ (k - 1 - t) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have htk : t < k := Finset.mem_range.mp ht
      rw [show k - t = (k - 1 - t) + 1 by omega, pow_succ']
    rw [hsum_eq, add_mul, mul_assoc, ih]; ring

/-- Geometric-series neighborhood bound for PL gradient descent under `μ ≤ L` and uniformly
bounded drift. -/
theorem plGap_le_neighborhood_of_le {p : ℕ} {L LInf μ LStar η ξBar : ℝ}
    {LTotal : ℕ → EuclideanSpace ℝ (Fin p) → ℝ} {θ : ℕ → EuclideanSpace ℝ (Fin p)}
    {ξ : ℕ → ℝ} (hsmooth : IsSmoothTotalLoss L LInf LTotal)
    (hpl : IsUniformPL μ LStar LTotal) (hgd : IsGDSequence LTotal η θ)
    (hbounded_drift : HasBoundedDrift ξ ξBar)
    (hdrift : ∀ k : ℕ, LTotal (k + 1) (θ (k + 1)) - LTotal k (θ (k + 1)) ≤ ξ k)
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / L) (hμ_le : μ ≤ L) (k : ℕ) :
    plGap LTotal θ LStar k ≤
        (1 - η * μ) ^ k * plGap LTotal θ LStar 0 +
          (ξBar / (η * μ)) * (1 - (1 - η * μ) ^ k) ∧
      (1 - η * μ) ^ k * plGap LTotal θ LStar 0 +
          (ξBar / (η * μ)) * (1 - (1 - η * μ) ^ k) ≤
        (1 - η * μ) ^ k * plGap LTotal θ LStar 0 + ξBar / (η * μ) := by
  obtain ⟨hL_pos, _, _, _⟩ := isSmoothTotalLoss_iff.mp hsmooth
  obtain ⟨hξBar_nn, hξ_le⟩ := hasBoundedDrift_iff.mp hbounded_drift
  have hμ_pos : 0 < μ := (isUniformPL_iff.mp hpl 0).pos
  have hημ_pos : 0 < η * μ := mul_pos hη_pos hμ_pos
  have hq_nn : 0 ≤ 1 - η * μ := sub_nonneg.mpr (mul_pl_le_one hL_pos hμ_pos hη_le hμ_le)
  have hq_lt : 1 - η * μ < 1 := sub_lt_self 1 hημ_pos
  have hunroll := plGap_le_unrolled_of_le hsmooth hpl hgd hdrift hη_pos hη_le hμ_le k
  have hsum_le : ∑ t ∈ Finset.range k, (1 - η * μ) ^ (k - 1 - t) * ξ t ≤
      (ξBar / (η * μ)) * (1 - (1 - η * μ) ^ k) := by
    calc ∑ t ∈ Finset.range k, (1 - η * μ) ^ (k - 1 - t) * ξ t
        ≤ ∑ t ∈ Finset.range k, (1 - η * μ) ^ (k - 1 - t) * ξBar :=
          Finset.sum_le_sum fun t _ ↦
            mul_le_mul_of_nonneg_left (hξ_le t) (pow_nonneg hq_nn _)
      _ = ξBar * ∑ t ∈ Finset.range k, (1 - η * μ) ^ (k - 1 - t) := by
          rw [← Finset.sum_mul, mul_comm]
      _ = ξBar * ((1 - (1 - η * μ) ^ k) / (1 - (1 - η * μ))) := by
          rw [sum_pow_sub_eq_div hq_lt k]
      _ = (ξBar / (η * μ)) * (1 - (1 - η * μ) ^ k) := by
          rw [show 1 - (1 - η * μ) = η * μ by ring, mul_div_assoc', div_mul_eq_mul_div]
  refine ⟨hunroll.trans (add_le_add_right hsum_le _), ?_⟩
  have hmul_le : (ξBar / (η * μ)) * (1 - (1 - η * μ) ^ k) ≤ ξBar / (η * μ) := by
    simpa using mul_le_mul_of_nonneg_left (sub_le_self 1 (pow_nonneg hq_nn k))
      (div_nonneg hξBar_nn hημ_pos.le)
  linarith

/-- Geometric-series neighborhood bound whenever `LTotal` exceeds `LStar` at some point. -/
theorem plGap_le_neighborhood_of_exists_gt {p : ℕ} {L LInf μ LStar η ξBar : ℝ}
    {LTotal : ℕ → EuclideanSpace ℝ (Fin p) → ℝ} {θ : ℕ → EuclideanSpace ℝ (Fin p)}
    {ξ : ℕ → ℝ} (hsmooth : IsSmoothTotalLoss L LInf LTotal)
    (hpl : IsUniformPL μ LStar LTotal) (hgd : IsGDSequence LTotal η θ)
    (hbounded_drift : HasBoundedDrift ξ ξBar)
    (hdrift : ∀ k : ℕ, LTotal (k + 1) (θ (k + 1)) - LTotal k (θ (k + 1)) ≤ ξ k)
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / L)
    (hgt : ∃ k₀ : ℕ, ∃ θ₀ : EuclideanSpace ℝ (Fin p), LStar < LTotal k₀ θ₀) (k : ℕ) :
    plGap LTotal θ LStar k ≤
        (1 - η * μ) ^ k * plGap LTotal θ LStar 0 +
          (ξBar / (η * μ)) * (1 - (1 - η * μ) ^ k) ∧
      (1 - η * μ) ^ k * plGap LTotal θ LStar 0 +
          (ξBar / (η * μ)) * (1 - (1 - η * μ) ^ k) ≤
        (1 - η * μ) ^ k * plGap LTotal θ LStar 0 + ξBar / (η * μ) :=
  plGap_le_neighborhood_of_le hsmooth hpl hgd hbounded_drift hdrift hη_pos hη_le
    (pl_le_smooth_of_exists_gt hsmooth hpl hgt) k

/-- Asymptotic neighborhood bound `limsup_{k→∞} E_k ≤ ξBar / (η * μ)` (unconditional on `μ ≤ L`). -/
theorem plGap_limsup_le {p : ℕ} {L LInf μ LStar η ξBar : ℝ}
    {LTotal : ℕ → EuclideanSpace ℝ (Fin p) → ℝ} {θ : ℕ → EuclideanSpace ℝ (Fin p)}
    {ξ : ℕ → ℝ} (hsmooth : IsSmoothTotalLoss L LInf LTotal)
    (hpl : IsUniformPL μ LStar LTotal) (hgd : IsGDSequence LTotal η θ)
    (hbounded_drift : HasBoundedDrift ξ ξBar)
    (hdrift : ∀ k : ℕ, LTotal (k + 1) (θ (k + 1)) - LTotal k (θ (k + 1)) ≤ ξ k)
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / L) :
    Filter.limsup (plGap LTotal θ LStar) atTop ≤ ξBar / (η * μ) := by
  obtain ⟨hL_pos, _, _, _⟩ := isSmoothTotalLoss_iff.mp hsmooth
  obtain ⟨hξBar_nn, _⟩ := hasBoundedDrift_iff.mp hbounded_drift
  have hμ_pos : 0 < μ := (isUniformPL_iff.mp hpl 0).pos
  have hημ_pos : 0 < η * μ := mul_pos hη_pos hμ_pos
  by_cases hgt : ∃ k₀ : ℕ, ∃ θ₀ : EuclideanSpace ℝ (Fin p), LStar < LTotal k₀ θ₀
  · have hμ_le := pl_le_smooth_of_exists_gt hsmooth hpl hgt
    let g : ℕ → ℝ := fun k ↦ (1 - η * μ) ^ k * plGap LTotal θ LStar 0 + ξBar / (η * μ)
    have hle : ∀ k : ℕ, plGap LTotal θ LStar k ≤ g k := fun k ↦ by
      have h := plGap_le_neighborhood_of_le hsmooth hpl hgd hbounded_drift hdrift
        hη_pos hη_le hμ_le k
      exact h.1.trans h.2
    have hq_nn : 0 ≤ 1 - η * μ := sub_nonneg.mpr (mul_pl_le_one hL_pos hμ_pos hη_le hμ_le)
    have hg_lim : Tendsto g atTop (𝓝 (ξBar / (η * μ))) := by
      have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn (sub_lt_self 1 hημ_pos)
      simpa [g] using (hpow.mul_const (plGap LTotal θ LStar 0)).add_const (ξBar / (η * μ))
    have hcob : Filter.IsCoboundedUnder (· ≤ ·) atTop (plGap LTotal θ LStar) :=
      isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall (plGap_nonneg hpl θ))
    calc Filter.limsup (plGap LTotal θ LStar) atTop
        ≤ Filter.limsup g atTop :=
          Filter.limsup_le_limsup (Eventually.of_forall hle) hcob hg_lim.isBoundedUnder_le
      _ = ξBar / (η * μ) := hg_lim.limsup_eq
  · have hlim : Tendsto (plGap LTotal θ LStar) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun k ↦ (plGap_eq_zero_of_not_exists_gt hpl hgt θ k).symm
    rw [hlim.limsup_eq]
    exact div_nonneg hξBar_nn hημ_pos.le

/-- Exact convergence `plGap → 0` and `LTotal k (θ k) → LStar` under uniform PL and summable
drift (unconditional on `μ ≤ L`). -/
theorem plGap_tendsto_zero_of_summable_drift {p : ℕ} {L LInf μ LStar η : ℝ}
    {LTotal : ℕ → EuclideanSpace ℝ (Fin p) → ℝ} {θ : ℕ → EuclideanSpace ℝ (Fin p)}
    {ξ : ℕ → ℝ} (hsmooth : IsSmoothTotalLoss L LInf LTotal)
    (hpl : IsUniformPL μ LStar LTotal) (hdrift : HasSummableDrift LTotal η θ ξ)
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / L) :
    Tendsto (plGap LTotal θ LStar) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ LTotal k (θ k)) atTop (𝓝 LStar) := by
  obtain ⟨hL_pos, _, _, _⟩ := isSmoothTotalLoss_iff.mp hsmooth
  obtain ⟨hgd, hξ_nn, hξ_sum, hξ_le⟩ := hasSummableDrift_iff.mp hdrift
  have hμ_pos : 0 < μ := (isUniformPL_iff.mp hpl 0).pos
  have hημ_pos : 0 < η * μ := mul_pos hη_pos hμ_pos
  suffices hgap : Tendsto (plGap LTotal θ LStar) atTop (𝓝 0) by
    exact ⟨hgap, by simpa [plGap_def] using hgap.add_const LStar⟩
  by_cases hgt : ∃ k₀ : ℕ, ∃ θ₀ : EuclideanSpace ℝ (Fin p), LStar < LTotal k₀ θ₀
  · have hμ_le := pl_le_smooth_of_exists_gt hsmooth hpl hgt
    let q : ℝ := 1 - η * μ
    have hq_nn : 0 ≤ q := sub_nonneg.mpr (mul_pl_le_one hL_pos hμ_pos hη_le hμ_le)
    have hq_lt : q < 1 := sub_lt_self 1 hημ_pos
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (plGap_nonneg hpl θ) (plGap_le_unrolled_of_le hsmooth hpl hgd hξ_le hη_pos hη_le hμ_le)
    have hpow : Tendsto (fun k : ℕ ↦ q ^ k * plGap LTotal θ LStar 0) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).mul_const
        (plGap LTotal θ LStar 0)
    have hconv_sum : Tendsto (fun k ↦ ∑ t ∈ Finset.range k, q ^ (k - 1 - t) * ξ t)
        atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
        (Metric.tendsto_nhds.mp hξ_sum.hasSum.tendsto_sum_nat (ε / 2) (by positivity))
      have htail : ∀ k : ℕ, T₀ ≤ k → ∑ t ∈ Finset.Ico T₀ k, ξ t < ε / 2 := fun k hk ↦ by
        have hsum_split := (Finset.sum_range_add_sum_Ico ξ hk).symm
        have hle_tsum := hξ_sum.sum_le_tsum (Finset.range k) fun t _ ↦ hξ_nn t
        have hdist : |∑ t ∈ Finset.range T₀, ξ t - ∑' t, ξ t| < ε / 2 := by
          simpa [Real.dist_eq] using hT₀ T₀ le_rfl
        linarith [(abs_lt.mp hdist).1]
      let S₀ : ℝ := ∑ t ∈ Finset.range T₀, ξ t
      have hhead : Tendsto (fun k : ℕ ↦ q ^ (k - T₀) * S₀) atTop (𝓝 0) := by
        have hshift : Tendsto (fun k : ℕ ↦ k - T₀) atTop atTop :=
          tendsto_atTop_atTop.mpr fun n ↦ ⟨n + T₀, fun k hk ↦ Nat.le_sub_of_add_le hk⟩
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).comp hshift).mul_const S₀
      obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hhead (ε / 2) (by positivity))
      refine eventually_atTop.mpr ⟨max N (T₀ + 1), fun k hk ↦ ?_⟩
      have hk_N : N ≤ k := le_trans (le_max_left N (T₀ + 1)) hk
      have hk_ge_T₀ : T₀ ≤ k := Nat.le_trans (Nat.le_succ T₀) (le_trans (le_max_right _ _) hk)
      have hsplit := (Finset.sum_range_add_sum_Ico (fun t ↦ q ^ (k - 1 - t) * ξ t) hk_ge_T₀).symm
      have hhead_le : ∑ t ∈ Finset.range T₀, q ^ (k - 1 - t) * ξ t ≤ q ^ (k - T₀) * S₀ := by
        calc ∑ t ∈ Finset.range T₀, q ^ (k - 1 - t) * ξ t
            ≤ ∑ t ∈ Finset.range T₀, q ^ (k - T₀) * ξ t := Finset.sum_le_sum fun t ht ↦ by
              have ht_lt : t < T₀ := Finset.mem_range.mp ht
              exact mul_le_mul_of_nonneg_right
                (pow_le_pow_of_le_one hq_nn hq_lt.le (by omega)) (hξ_nn t)
          _ = q ^ (k - T₀) * S₀ := by rw [← Finset.mul_sum]
      have htail_le : ∑ t ∈ Finset.Ico T₀ k, q ^ (k - 1 - t) * ξ t ≤
          ∑ t ∈ Finset.Ico T₀ k, ξ t := Finset.sum_le_sum fun t _ ↦ by
        simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ hq_nn hq_lt.le) (hξ_nn t)
      have hhead_lt : q ^ (k - T₀) * S₀ < ε / 2 := by
        have hnn : 0 ≤ q ^ (k - T₀) * S₀ :=
          mul_nonneg (pow_nonneg hq_nn _) (Finset.sum_nonneg fun t _ ↦ hξ_nn t)
        have hdist : dist (q ^ (k - T₀) * S₀) 0 < ε / 2 := hN k hk_N
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hdist
      have hsum_nn : 0 ≤ ∑ t ∈ Finset.range k, q ^ (k - 1 - t) * ξ t :=
        Finset.sum_nonneg fun t _ ↦ mul_nonneg (pow_nonneg hq_nn _) (hξ_nn t)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hsum_nn]
      linarith [htail k hk_ge_T₀]
    simpa using hpow.add hconv_sum
  · exact tendsto_const_nhds.congr fun k ↦ (plGap_eq_zero_of_not_exists_gt hpl hgt θ k).symm

/-- Exact linear convergence under zero objective drift (`LTotal (k + 1) (θ (k + 1)) ≤ LTotal k
(θ (k + 1))`), unconditional on `μ ≤ L`. -/
theorem plGap_zero_drift_linear {p : ℕ} {L LInf μ LStar η : ℝ}
    {LTotal : ℕ → EuclideanSpace ℝ (Fin p) → ℝ} {θ : ℕ → EuclideanSpace ℝ (Fin p)}
    (hsmooth : IsSmoothTotalLoss L LInf LTotal) (hpl : IsUniformPL μ LStar LTotal)
    (hgd : IsGDSequence LTotal η θ)
    (hno_drift : ∀ k : ℕ, LTotal (k + 1) (θ (k + 1)) ≤ LTotal k (θ (k + 1)))
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / L) :
    (∀ k : ℕ, plGap LTotal θ LStar k ≤ (1 - η * μ) ^ k * plGap LTotal θ LStar 0) ∧
      Tendsto (fun k ↦ LTotal k (θ k)) atTop (𝓝 LStar) := by
  have hdrift : HasSummableDrift LTotal η θ (fun _ ↦ 0) :=
    hasSummableDrift_iff.mpr ⟨hgd, fun _ ↦ le_rfl, summable_zero,
      fun k ↦ sub_nonpos.mpr (hno_drift k)⟩
  refine ⟨fun k ↦ ?_, (plGap_tendsto_zero_of_summable_drift hsmooth hpl hdrift hη_pos hη_le).2⟩
  by_cases hgt : ∃ k₀ : ℕ, ∃ θ₀ : EuclideanSpace ℝ (Fin p), LStar < LTotal k₀ θ₀
  · simpa using plGap_le_unrolled_of_exists_gt hsmooth hpl hgd
      (fun m ↦ sub_nonpos.mpr (hno_drift m)) hη_pos hη_le hgt k
  · rw [plGap_eq_zero_of_not_exists_gt hpl hgt θ k,
      plGap_eq_zero_of_not_exists_gt hpl hgt θ 0, mul_zero]

end PLConvergence

/-! ### 4. Concrete Non-Vacuity Witness -/

section NonVacuityWitness

private lemma plNonconvex_grad_lip (x y : ℝ) :
    |(2 * x + 3 * Real.sin (2 * x)) - (2 * y + 3 * Real.sin (2 * y))| ≤ 8 * |x - y| := by
  have hsin := Real.abs_sin_sub_sin_le (2 * x) (2 * y)
  have hrew : (2 * x + 3 * Real.sin (2 * x)) - (2 * y + 3 * Real.sin (2 * y)) =
      2 * (x - y) + 3 * (Real.sin (2 * x) - Real.sin (2 * y)) := by ring
  rw [hrew]
  calc |2 * (x - y) + 3 * (Real.sin (2 * x) - Real.sin (2 * y))|
      ≤ |2 * (x - y)| + |3 * (Real.sin (2 * x) - Real.sin (2 * y))| := abs_add_le _ _
    _ = 2 * |x - y| + 3 * |Real.sin (2 * x) - Real.sin (2 * y)| := by
        rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    _ ≤ 2 * |x - y| + 3 * |2 * x - 2 * y| := by linarith
    _ = 8 * |x - y| := by
        have h2 : |2 * x - 2 * y| = 2 * |x - y| := by
          rw [show 2 * x - 2 * y = 2 * (x - y) by ring, abs_mul, abs_of_pos two_pos]
        linarith

private lemma euclidean2_sq_norm_eq (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma euclidean2_inner_eq (v w : EuclideanSpace ℝ (Fin 2)) :
    ⟪v, w⟫ = v 0 * w 0 + v 1 * w 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

/-- Joint non-vacuity witness showing that all optimization assumptions (`IsSmoothTotalLoss`,
`HasSummableDrift`, `IsUniformPL`, `HasBoundedDrift`, strict nonconvexity, and `∃ k θ₀,
LStar < LTotal k θ₀`) hold simultaneously on a concrete time-varying nonconvex objective in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_nonconvex_timeVarying_pl_witness :
    ∃ (L LInf μ LStar η ξBar : ℝ)
      (LTotal : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ)
      (θ : ℕ → EuclideanSpace ℝ (Fin 2)) (ξ : ℕ → ℝ),
      0 < η ∧ η ≤ 1 / L ∧
      IsSmoothTotalLoss L LInf LTotal ∧
      HasSummableDrift LTotal η θ ξ ∧
      IsUniformPL μ LStar LTotal ∧
      HasBoundedDrift ξ ξBar ∧
      (∀ k : ℕ, ¬ ConvexOn ℝ Set.univ (LTotal k)) ∧
      (∃ k : ℕ, ∃ θ₀ : EuclideanSpace ℝ (Fin 2), LStar < LTotal k θ₀) := by
  let LTotal : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun k x ↦ (1 + (1 / 2 : ℝ) ^ k) * (TauCeti.plNonconvexWitness (x 0) + (x 1) ^ 2)
  let gBase : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 ![2 * x 0 + 3 * Real.sin (2 * x 0), 2 * x 1]
  let η : ℝ := 1 / 16
  let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let θ : ℕ → EuclideanSpace ℝ (Fin 2) :=
    Nat.rec θ₀ (fun k prev ↦ prev - η • gradient (LTotal k) prev)
  let ξ : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
  have hcoeff_ge : ∀ k : ℕ, (1 : ℝ) ≤ 1 + (1 / 2 : ℝ) ^ k := fun k ↦
    le_add_of_nonneg_right (by positivity)
  have hcoeff_le : ∀ k : ℕ, 1 + (1 / 2 : ℝ) ^ k ≤ 2 := fun k ↦ by
    linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := k)]
  have hderiv : ∀ k : ℕ, ∀ x : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (LTotal k) (innerSL ℝ ((1 + (1 / 2 : ℝ) ^ k) • gBase x)) x := by
    intro k x
    have hp0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
        (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    have hp1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1)
        (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    have hd0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ TauCeti.plNonconvexWitness (y 0))
        ((2 * x 0 + 3 * Real.sin (2 * x 0)) •
          (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x := by
      refine ((TauCeti.hasDerivAt_plNonconvexWitness (x 0)).hasFDerivAt.comp x hp0).congr_fderiv ?_
      ext w; simp [smul_eq_mul, mul_comm]
    have hd1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 1) ^ 2)
        ((2 * x 1) • (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x := by
      refine (hp1.pow 2).congr_fderiv ?_
      ext w; simp [pow_one]
    refine ((hd0.add hd1).const_mul (1 + (1 / 2 : ℝ) ^ k)).congr_fderiv ?_
    ext w; simp [smul_eq_mul, gBase, euclidean2_inner_eq]; ring
  have hgrad_eq : ∀ k : ℕ, ∀ x : EuclideanSpace ℝ (Fin 2),
      gradient (LTotal k) x = (1 + (1 / 2 : ℝ) ^ k) • gBase x := fun k x ↦
    (hasGradientAt_iff_hasFDerivAt.mpr (hderiv k x)).gradient
  have hC1 : ∀ k : ℕ, ContDiff ℝ 1 (LTotal k) := fun k ↦ by
    have hrew : LTotal k = fun x : EuclideanSpace ℝ (Fin 2) ↦
        (1 + (1 / 2 : ℝ) ^ k) * ((x 0) ^ 2 + 3 * Real.sin (x 0) ^ 2 + (x 1) ^ 2) := by
      ext x; simp [LTotal, TauCeti.plNonconvexWitness_def]
    rw [hrew]
    have hp0 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
    have hp1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
    exact contDiff_const.mul
      (((hp0.pow 2).add (contDiff_const.mul ((Real.contDiff_sin.comp hp0).pow 2))).add
        (hp1.pow 2))
  have hLip : ∀ k : ℕ, TauCeti.HasLipschitzGrad 16 (LTotal k) (gradient (LTotal k)) := fun k ↦ by
    refine TauCeti.hasLipschitzGrad_iff.mpr ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · rw [hgrad_eq]; exact hderiv k x
    · rw [hgrad_eq, hgrad_eq, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + (1 / 2 : ℝ) ^ k)]
      have hg_lip : ‖gBase x - gBase y‖ ≤ 8 * ‖x - y‖ := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [euclidean2_sq_norm_eq, mul_pow, euclidean2_sq_norm_eq]
        have hd0 := plNonconvex_grad_lip (x 0) (y 0)
        have hd1 : |(2 * x 1) - (2 * y 1)| ≤ 8 * |x 1 - y 1| := by
          rw [show 2 * x 1 - 2 * y 1 = 2 * (x 1 - y 1) by ring, abs_mul, abs_of_pos two_pos]
          linarith [abs_nonneg (x 1 - y 1)]
        have hs0 : (gBase x 0 - gBase y 0) ^ 2 ≤ (8 * (x 0 - y 0)) ^ 2 :=
          sq_le_sq.mpr (by simpa [gBase, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)] using hd0)
        have hs1 : (gBase x 1 - gBase y 1) ^ 2 ≤ (8 * (x 1 - y 1)) ^ 2 :=
          sq_le_sq.mpr (by simpa [gBase, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)] using hd1)
        simp only [gBase, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hs0 hs1 ⊢
        nlinarith
      calc (1 + (1 / 2 : ℝ) ^ k) * ‖gBase x - gBase y‖
          ≤ 2 * (8 * ‖x - y‖) := mul_le_mul (hcoeff_le k) hg_lip (norm_nonneg _) (by norm_num)
        _ = 16 * ‖x - y‖ := by ring
  have hsmooth : IsSmoothTotalLoss 16 0 LTotal :=
    isSmoothTotalLoss_iff.mpr ⟨by norm_num, hC1, hLip, fun k x ↦
      mul_nonneg (by positivity)
        (add_nonneg (TauCeti.plNonconvexWitness_nonneg (x 0)) (sq_nonneg (x 1)))⟩
  have hdrift_le : ∀ k : ℕ, LTotal (k + 1) (θ (k + 1)) - LTotal k (θ (k + 1)) ≤ ξ k := fun k ↦ by
    have hpow : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)
    have hbase_nn : 0 ≤ TauCeti.plNonconvexWitness (θ (k + 1) 0) + (θ (k + 1) 1) ^ 2 :=
      add_nonneg (TauCeti.plNonconvexWitness_nonneg _) (sq_nonneg _)
    have hnonpos : LTotal (k + 1) (θ (k + 1)) - LTotal k (θ (k + 1)) ≤ 0 := by
      rw [show LTotal (k + 1) (θ (k + 1)) - LTotal k (θ (k + 1)) =
        ((1 / 2 : ℝ) ^ (k + 1) - (1 / 2 : ℝ) ^ k) *
          (TauCeti.plNonconvexWitness (θ (k + 1) 0) + (θ (k + 1) 1) ^ 2) by
            simp only [LTotal]; ring]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hpow) hbase_nn
    exact hnonpos.trans (by positivity)
  have hdrift : HasSummableDrift LTotal η θ ξ :=
    hasSummableDrift_iff.mpr ⟨isGDSequence_iff.mpr fun _ ↦ rfl, fun _ ↦ by positivity,
      summable_geometric_of_lt_one (by norm_num) (by norm_num), hdrift_le⟩
  have hpl : IsUniformPL (1 / 32) 0 LTotal := by
    rw [isUniformPL_iff]
    intro k
    refine TauCeti.isPolyakLojasiewicz_iff.mpr ⟨by norm_num, fun x ↦ ⟨?_, ?_⟩⟩
    · exact mul_nonneg (by positivity)
        (add_nonneg (TauCeti.plNonconvexWitness_nonneg (x 0)) (sq_nonneg (x 1)))
    · have hpl0 := TauCeti.isPolyakLojasiewicz_plNonconvexWitness.two_mul_sub_le_norm_sq (x 0)
      rw [sub_zero, Real.norm_eq_abs, sq_abs] at hpl0
      have hbase : 2 * (1 / 32 : ℝ) * (TauCeti.plNonconvexWitness (x 0) + (x 1) ^ 2) ≤
          ‖gBase x‖ ^ 2 := by
        rw [euclidean2_sq_norm_eq]
        simp only [gBase, Matrix.cons_val_zero, Matrix.cons_val_one]
        nlinarith [sq_nonneg (x 1)]
      rw [hgrad_eq, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + (1 / 2 : ℝ) ^ k),
        mul_pow, sub_zero]
      have hbase_nn : 0 ≤ 2 * (1 / 32 : ℝ) * (TauCeti.plNonconvexWitness (x 0) + (x 1) ^ 2) :=
        mul_nonneg (by positivity)
          (add_nonneg (TauCeti.plNonconvexWitness_nonneg (x 0)) (sq_nonneg (x 1)))
      calc 2 * (1 / 32 : ℝ) * LTotal k x
          = (1 + (1 / 2 : ℝ) ^ k) *
              (2 * (1 / 32 : ℝ) * (TauCeti.plNonconvexWitness (x 0) + (x 1) ^ 2)) := by
            simp only [LTotal]; ring
        _ ≤ (1 + (1 / 2 : ℝ) ^ k) ^ 2 * ‖gBase x‖ ^ 2 :=
            mul_le_mul (le_self_pow₀ (hcoeff_ge k) two_ne_zero) hbase hbase_nn (sq_nonneg _)
  have hnonconv : ∀ k : ℕ, ¬ ConvexOn ℝ Set.univ (LTotal k) := fun k hconv ↦ by
    apply TauCeti.not_convexOn_plNonconvexWitness
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    let vx : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, 0]
    let vy : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![y, 0]
    have hmid := hconv.2 (Set.mem_univ vx) (Set.mem_univ vy) ha hb hab
    have hvx : LTotal k vx = (1 + (1 / 2 : ℝ) ^ k) * TauCeti.plNonconvexWitness x := by
      simp [LTotal, vx]
    have hvy : LTotal k vy = (1 + (1 / 2 : ℝ) ^ k) * TauCeti.plNonconvexWitness y := by
      simp [LTotal, vy]
    have hcomb : LTotal k (a • vx + b • vy) =
        (1 + (1 / 2 : ℝ) ^ k) * TauCeti.plNonconvexWitness (a * x + b * y) := by
      simp [LTotal, vx, vy]
    rw [hvx, hvy, hcomb, smul_eq_mul, smul_eq_mul] at hmid
    exact le_of_mul_le_mul_left (by linarith :
      (1 + (1 / 2 : ℝ) ^ k) * TauCeti.plNonconvexWitness (a * x + b * y) ≤
        (1 + (1 / 2 : ℝ) ^ k) *
          (a * TauCeti.plNonconvexWitness x + b * TauCeti.plNonconvexWitness y)) (by positivity)
  have hgt : ∃ k : ℕ, ∃ θ₀ : EuclideanSpace ℝ (Fin 2), (0 : ℝ) < LTotal k θ₀ :=
    ⟨0, θ₀, by simp [LTotal, θ₀, TauCeti.plNonconvexWitness_zero]⟩
  exact ⟨16, 0, 1 / 32, 0, η, 1, LTotal, θ, ξ, by norm_num, by norm_num, hsmooth, hdrift, hpl,
    hasBoundedDrift_iff.mpr ⟨zero_le_one, fun _ ↦ pow_le_one₀ (by norm_num) (by norm_num)⟩,
    hnonconv, hgt⟩

end NonVacuityWitness

end Papers.arxiv_2605_19263

end
end
