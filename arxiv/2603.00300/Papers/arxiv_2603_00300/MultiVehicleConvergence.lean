module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fei Cao, Xiaoqian Gong, Alexander Keimer,
   "Analysis of the long-term behavior of the "Bando--follow-the-leader'' car-following model",
   arXiv:2603.00300, https://arxiv.org/abs/2603.00300. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00300.Model
public import Papers.arxiv_2603_00300.WellPosedness
public import Papers.arxiv_2603_00300.PhasePlane
public import Papers.arxiv_2603_00300.Convergence

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Multi-Vehicle and Infinite-Vehicle Long-Term Convergence to Equilibrium

This module formalizes Section 4.3 of `arXiv:2603.00300v1`: inductive long-term asymptotic
convergence of all followers to the common equilibrium $(v^*, V^{-1}(v^*))$ for $N + 1$
vehicles (Theorem 4.9, `thm:generalization`) and for infinitely many vehicles (Remark 4.10,
`rem:generalization`).

## Main declarations

* `bandoFtL_tendsto_equilibrium`: long-term convergence of velocities and headways for
  $N + 1$ vehicles (Theorem 4.9, `thm:generalization`).
* `infiniteVehicles_tendsto_equilibrium`: extension to infinitely many vehicles (Remark 4.10,
  `rem:generalization`).

## Source correspondence

* `ex_article.tex`, `thm:generalization`, `eq:F3`, `eq:evolution_F3`, `eq:F3_estimate`,
  `rem:generalization` (Section 4.3).

## Formalization notes

* In Theorem 4.9 (`bandoFtL_tendsto_equilibrium`), `ex_article.tex:1780` leaves the uniform
  multi-vehicle upper headway bound $h_{\max,\mathrm{all}}$ implicit; we pass `hh_le_all`
  explicitly while deriving the lower bound $h_{N+1,\min} \le h_k(t)$ directly from
  `bandoFtL_headway_ge_inductiveMinHeadway` (with the chain condition repaired from
  Corollary 3.7).
* In Remark 4.10 (`infiniteVehicles_tendsto_equilibrium`), `ex_article.tex:1833-1836` cites
  Remark 3.8 (`rem_well_posed_inifitely_cars`, `ex_article.tex:591-602`) for a uniform positive
  headway lower bound over $k \in \mathbb{N}$. However, over $k \in \mathbb{N}$ the initial-data
  bound $h_{k,0} \ge \underline{h}_0 > 0$ and the inductive chain condition of Corollary 3.7
  are mutually contradictory (`infiniteVehicles_hBar_chain_contradiction`), and Remark 3.8's
  dynamical lower bound Eq. (3.16) fails dynamically (`infiniteVehicles_hMin_counterexample` in
  `InfiniteCounterexamples.lean`). Thus `infiniteVehicles_tendsto_equilibrium` passes both uniform
  trajectory bounds `hh_ge_all` and `hh_le_all` explicitly (non-vacuously witnessed in
  `JointWitness.lean`).
-/

public section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2603_00300

/-! ### Auxiliary calculus and Grönwall helpers -/

private lemma scalar_gronwall_exp {f f' : ℝ → ℝ} {a K : ℝ}
    (hf_cont : ∀ t : ℝ, a ≤ t → ContinuousAt f t)
    (hf_deriv : ∀ t : ℝ, a ≤ t → HasDerivAt f (f' t) t)
    (hineq : ∀ t : ℝ, a ≤ t → f' t ≤ -K * f t) {t : ℝ} (ht : a ≤ t) :
    f t ≤ f a * Real.exp (-K * (t - a)) := by
  let g : ℝ → ℝ := fun s ↦ f s * Real.exp (K * (s - a))
  have hg_cont : ContinuousOn g (Ici a) := fun s hs ↦
    ((hf_cont s hs).mul
      ((Real.continuous_exp.comp
        (continuous_const.mul
          (continuous_id.sub continuous_const))).continuousAt)).continuousWithinAt
  have hg_deriv : ∀ s : ℝ, a ≤ s →
      HasDerivAt g ((f' s + K * f s) * Real.exp (K * (s - a))) s := by
    intro s hs_ge
    have hd1 : HasDerivAt (fun u ↦ K * (u - a)) K s := by
      simpa using ((hasDerivAt_id s).sub_const a).const_mul K
    have hd2 : HasDerivAt (fun u ↦ Real.exp (K * (u - a))) (Real.exp (K * (s - a)) * K) s :=
      (Real.hasDerivAt_exp _).comp s hd1
    have hd3 := (hf_deriv s hs_ge).mul hd2
    have h_eq : f' s * Real.exp (K * (s - a)) + f s * (Real.exp (K * (s - a)) * K) =
        (f' s + K * f s) * Real.exp (K * (s - a)) := by ring
    rw [h_eq] at hd3
    exact hd3
  have hg_anti : AntitoneOn g (Ici a) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici a) hg_cont
      (fun s hs ↦ (hg_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    have hs_ge : a ≤ s := interior_subset hs
    rw [(hg_deriv s hs_ge).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hineq s hs_ge]) (Real.exp_pos _).le
  have hga : g t ≤ g a := hg_anti le_rfl ht ht
  dsimp [g] at hga
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at hga
  have hexp_pos : 0 < Real.exp (-K * (t - a)) := Real.exp_pos _
  calc f t = f t * Real.exp (K * (t - a)) * Real.exp (-K * (t - a)) := by
        rw [mul_assoc, ← Real.exp_add]
        have : K * (t - a) + -K * (t - a) = 0 := by ring
        rw [this, Real.exp_zero, mul_one]
    _ ≤ f a * Real.exp (-K * (t - a)) := mul_le_mul_of_nonneg_right hga hexp_pos.le

private lemma hasDerivAt_OV_headway
    {α β l : ℝ} {V : OptimalVelocityFn} {vLead : ℝ → ℝ} {xLead₀ x₀ v₀ : ℝ}
    {xLead x v : ℝ → ℝ} (hsol : IsTwoVehicleSol α β l V vLead xLead₀ x₀ v₀ xLead x v)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ V (headway l xLead x s))
      (V.derivFun (headway l xLead x t) * (vLead t - v t)) t := by
  have hh0 : 0 ≤ headway l xLead x t := by
    simpa [headway_apply] using (hsol.headway_pos ht).le
  exact (V.hasDerivAt_of_nonneg hh0).comp t (hsol.hasDerivAt_headway ht)


/-! ### Long-term behavior for $N + 1$ and infinitely many vehicles (Section 4.3) -/

private lemma forcedFollower_tendsto_equilibrium
    {α β l vStar dMin dMax xLead₀ x₀ v₀ : ℝ} {V : OptimalVelocityFn} {vLead xLead x v : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β)
    (hdMin : 0 < dMin)
    (hvStar_ioo : vStar ∈ Ioo (V 0) V.vMax)
    (hv₀_icc : v₀ ∈ Icc 0 V.vMax)
    (hvLead_bound : ∀ t : ℝ, 0 ≤ t → vLead t ∈ Icc 0 V.vMax)
    (hvLead_lim : Tendsto vLead atTop (𝓝 vStar))
    (hh_ge : ∀ t : ℝ, 0 ≤ t → dMin ≤ headway l xLead x t)
    (hh_le : ∀ t : ℝ, 0 ≤ t → headway l xLead x t ≤ dMax)
    (hsol : IsTwoVehicleSol α β l V vLead xLead₀ x₀ v₀ xLead x v)
    (halpha : SatisfiesAlphaAssump V α β dMin dMax) :
    Tendsto v atTop (𝓝 vStar) ∧
    Tendsto (headway l xLead x) atTop (𝓝 (V.invVel vStar)) := by
  have hdMin_le_dMax : dMin ≤ dMax := le_trans (hh_ge 0 le_rfl) (hh_le 0 le_rfl)
  have hrate_pos : 0 < α - β / dMin ^ 2 :=
    sub_pos.mpr (lt_of_le_of_lt (le_max_right _ _)
      (halpha dMin ⟨le_rfl, hdMin_le_dMax⟩).1)
  let pMin := α - β / dMin ^ 2
  let Mq := 2 * V.vMax * V.lipBound + (β / dMin ^ 2) * (2 * V.vMax)
  have hMq_pos : 0 < Mq := add_pos
    (mul_pos (mul_pos zero_lt_two V.vMax_pos) V.lipBound_pos)
    (mul_pos (div_pos hβ (sq_pos_of_pos hdMin)) (mul_pos zero_lt_two V.vMax_pos))
  have hvb := twoVehicle_vel_acc_bounds hα hβ hdMin hvLead_bound hv₀_icc
    (lt_of_lt_of_le hdMin
      (by simpa [headway_apply, hsol.xLead_zero, hsol.x_zero] using hh_ge 0 le_rfl))
    hh_ge hsol
  have hF_lim : Tendsto (lyapunovF V vStar l xLead x v) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let δ := ε * pMin / (4 * Mq + 1)
    have hδ_pos : 0 < δ := div_pos (mul_pos hε hrate_pos) (by positivity)
    rw [Metric.tendsto_atTop] at hvLead_lim
    obtain ⟨T₀, hT₀⟩ := hvLead_lim δ hδ_pos
    let T₁ := max 0 T₀
    have hT₁_nn : 0 ≤ T₁ := le_max_left _ _
    let C₁ := max 0 (lyapunovF V vStar l xLead x v T₁ - ε / 2)
    have hC₁_nn : 0 ≤ C₁ := le_max_left _ _
    have hexp_tendsto : Tendsto (fun t ↦ C₁ * Real.exp (-pMin * (t - T₁))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t ↦ -pMin * (t - T₁)) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hrate_pos)
          (tendsto_id.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp h1)
    rw [Metric.tendsto_atTop] at hexp_tendsto
    obtain ⟨T₂, hT₂⟩ := hexp_tendsto (ε / 2) (half_pos hε)
    refine ⟨max T₁ T₂, fun t ht ↦ ?_⟩
    have ht_T₁ : T₁ ≤ t := le_trans (le_max_left _ _) ht
    have ht_T₂ : T₂ ≤ t := le_trans (le_max_right _ _) ht
    have hgr := scalar_gronwall_exp
      (f := fun s ↦ lyapunovF V vStar l xLead x v s - ε / 2)
      (a := T₁) (K := pMin)
      (fun s hs ↦ (lyapunovF_hasDerivAt_forced hsol (le_trans hT₁_nn hs)).continuousAt.sub
        continuousAt_const)
      (fun s hs ↦ (lyapunovF_hasDerivAt_forced hsol (le_trans hT₁_nn hs)).sub_const (ε / 2))
      (fun s hs ↦ ?_) ht_T₁
    · have hexp_lt := hT₂ t ht_T₂
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC₁_nn (Real.exp_pos _).le)] at hexp_lt
      have hF_nn : 0 ≤ lyapunovF V vStar l xLead x v t := by
        rw [lyapunovF_def]
        positivity
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hF_nn]
      have hstart : lyapunovF V vStar l xLead x v T₁ - ε / 2 ≤ C₁ := le_max_right _ _
      have hexp_pos : 0 < Real.exp (-pMin * (t - T₁)) := Real.exp_pos _
      calc lyapunovF V vStar l xLead x v t
          ≤ ε / 2 + C₁ * Real.exp (-pMin * (t - T₁)) := by
            linarith [mul_le_mul_of_nonneg_right hstart hexp_pos.le]
        _ < ε := by linarith
    have hs0 : 0 ≤ s := le_trans hT₁_nn hs
    have hhs_mem : headway l xLead x s ∈ Icc dMin dMax := ⟨hh_ge s hs0, hh_le s hs0⟩
    have hhs_pos : 0 < headway l xLead x s := lt_of_lt_of_le hdMin (hh_ge s hs0)
    have hq := lyapunovF_quad_bound (vStar := vStar) (Vh := V (headway l xLead x s)) (vVal := v s)
      hβ hhs_pos (halpha _ hhs_mem)
    have hF_nn : 0 ≤ lyapunovF V vStar l xLead x v s := by
      rw [lyapunovF_def]
      positivity
    have hden_ge : dMin ^ 2 ≤ headway l xLead x s ^ 2 := by
      have := hh_ge s hs0
      nlinarith
    have hdiv_le : β / headway l xLead x s ^ 2 ≤ β / dMin ^ 2 :=
      div_le_div_of_nonneg_left hβ.le (sq_pos_of_pos hdMin) hden_ge
    have hrate_le : -(α - β / headway l xLead x s ^ 2) ≤ -pMin :=
      neg_le_neg (sub_le_sub_left hdiv_le α)
    have hquad_pMin : -(α - β / headway l xLead x s ^ 2) * lyapunovF V vStar l xLead x v s ≤
        -pMin * lyapunovF V vStar l xLead x v s :=
      mul_le_mul_of_nonneg_right hrate_le hF_nn
    have hvStar_mem : vStar ∈ Icc 0 V.vMax :=
      ⟨le_trans (V.nonneg le_rfl) hvStar_ioo.1.le, hvStar_ioo.2.le⟩
    have hV_mem : V (headway l xLead x s) ∈ Icc 0 V.vMax :=
      ⟨V.nonneg hhs_pos.le, V.le_vMax hhs_pos.le⟩
    have hvs_mem := (hvb s hs0).1
    have hc1 : |2 * V (headway l xLead x s) - vStar - v s| ≤ 2 * V.vMax :=
      abs_le.mpr ⟨by linarith [hV_mem.1, hvStar_mem.2, hvs_mem.2],
        by linarith [hV_mem.2, hvStar_mem.1, hvs_mem.1]⟩
    have hc2 : |2 * v s - vStar - V (headway l xLead x s)| ≤ 2 * V.vMax :=
      abs_le.mpr ⟨by linarith [hvs_mem.1, hvStar_mem.2, hV_mem.2],
        by linarith [hvs_mem.2, hvStar_mem.1, hV_mem.1]⟩
    have hdV_le : |V.derivFun (headway l xLead x s)| ≤ V.lipBound := by
      rw [abs_of_pos (V.deriv_pos hhs_pos.le)]
      exact V.deriv_le hhs_pos.le
    have hr_le : |β / headway l xLead x s ^ 2| ≤ β / dMin ^ 2 := by
      rw [abs_of_pos (div_pos hβ (sq_pos_of_pos hhs_pos))]
      exact hdiv_le
    have hvMax2 : 0 ≤ 2 * V.vMax := by linarith [V.vMax_pos]
    have hq_coeff : |(2 * V (headway l xLead x s) - vStar - v s) *
        V.derivFun (headway l xLead x s) +
        (β / headway l xLead x s ^ 2) * (2 * v s - vStar - V (headway l xLead x s))| ≤ Mq := by
      calc _ ≤ |(2 * V (headway l xLead x s) - vStar - v s) *
              V.derivFun (headway l xLead x s)| +
            |(β / headway l xLead x s ^ 2) *
              (2 * v s - vStar - V (headway l xLead x s))| := abs_add_le _ _
        _ = |2 * V (headway l xLead x s) - vStar - v s| *
              |V.derivFun (headway l xLead x s)| +
            |β / headway l xLead x s ^ 2| *
              |2 * v s - vStar - V (headway l xLead x s)| := by rw [abs_mul, abs_mul]
        _ ≤ (2 * V.vMax) * V.lipBound + (β / dMin ^ 2) * (2 * V.vMax) := by
            gcongr
    have hσ_lt := hT₀ s (le_trans (le_max_right _ _) hs)
    rw [Real.dist_eq] at hσ_lt
    have hq_prod : ((2 * V (headway l xLead x s) - vStar - v s) *
        V.derivFun (headway l xLead x s) +
        (β / headway l xLead x s ^ 2) * (2 * v s - vStar - V (headway l xLead x s))) *
        (vLead s - vStar) ≤ pMin * (ε / 2) := by
      have h1 := le_abs_self (((2 * V (headway l xLead x s) - vStar - v s) *
        V.derivFun (headway l xLead x s) +
        (β / headway l xLead x s ^ 2) * (2 * v s - vStar - V (headway l xLead x s))) *
        (vLead s - vStar))
      rw [abs_mul] at h1
      have h2 : Mq * δ ≤ pMin * (ε / 2) := by
        dsimp [δ]
        have hden_ne : 4 * Mq + 1 ≠ 0 := by positivity
        calc Mq * (ε * pMin / (4 * Mq + 1))
            = (Mq / (4 * Mq + 1)) * (ε * pMin) := by ring
          _ ≤ (1 / 2 : ℝ) * (ε * pMin) := by
              refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hε.le hrate_pos.le)
              rw [div_le_div_iff₀ (by positivity) zero_lt_two]
              linarith
          _ = pMin * (ε / 2) := by ring
      calc _ ≤ Mq * |vLead s - vStar| :=
            le_trans h1 (mul_le_mul_of_nonneg_right hq_coeff (abs_nonneg _))
        _ ≤ Mq * δ := mul_le_mul_of_nonneg_left hσ_lt.le hMq_pos.le
        _ ≤ pMin * (ε / 2) := h2
    have hexpand : -pMin * (lyapunovF V vStar l xLead x v s - ε / 2) =
        -pMin * lyapunovF V vStar l xLead x v s + pMin * (ε / 2) := by ring
    rw [lyapunovF_def] at hquad_pMin hexpand ⊢
    simp only [headway_apply] at hq hquad_pMin hexpand hq_prod ⊢
    linarith
  have hv_lim : Tendsto v atTop (𝓝 vStar) := by
    rw [Metric.tendsto_atTop] at hF_lim ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hF_lim (ε ^ 2 / 2) (by positivity)
    refine ⟨N₁, fun t ht ↦ ?_⟩
    have h1 := hN₁ t ht
    have hF_nn : 0 ≤ lyapunovF V vStar l xLead x v t := by
      rw [lyapunovF_def]
      positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hF_nn] at h1
    have h2 : (1 / 2 : ℝ) * (v t - vStar) ^ 2 ≤ lyapunovF V vStar l xLead x v t := by
      rw [lyapunovF_def]
      nlinarith [sq_nonneg (V (headway l xLead x t) - vStar),
        sq_nonneg (V (headway l xLead x t) - v t)]
    rw [Real.dist_eq]
    nlinarith [sq_abs (v t - vStar), abs_nonneg (v t - vStar)]
  have hV_lim : Tendsto (fun t ↦ V (headway l xLead x t)) atTop (𝓝 vStar) := by
    rw [Metric.tendsto_atTop] at hF_lim ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hF_lim (ε ^ 2 / 2) (by positivity)
    refine ⟨N₁, fun t ht ↦ ?_⟩
    have h1 := hN₁ t ht
    have hF_nn : 0 ≤ lyapunovF V vStar l xLead x v t := by
      rw [lyapunovF_def]
      positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hF_nn] at h1
    have h2 : (1 / 2 : ℝ) * (V (headway l xLead x t) - vStar) ^ 2 ≤
        lyapunovF V vStar l xLead x v t := by
      rw [lyapunovF_def]
      nlinarith [sq_nonneg (v t - vStar), sq_nonneg (V (headway l xLead x t) - v t)]
    rw [Real.dist_eq]
    nlinarith [sq_abs (V (headway l xLead x t) - vStar),
      abs_nonneg (V (headway l xLead x t) - vStar)]
  exact ⟨hv_lim, tendsto_headway_of_tendsto_OV hdMin hvStar_ioo hh_ge hV_lim⟩

private noncomputable def rayExt (f : ℝ → ℝ) (y₀ dy₀ t : ℝ) : ℝ :=
  if t < 0 then y₀ + dy₀ * t else f t

private lemma rayExt_eq_of_nonneg {f : ℝ → ℝ} {y₀ dy₀ t : ℝ} (ht : 0 ≤ t) :
    rayExt f y₀ dy₀ t = f t := by
  dsimp [rayExt]
  split_ifs with hlt
  · linarith
  · rfl

private lemma rayExt_hasDerivAt {f f' : ℝ → ℝ} {y₀ dy₀ : ℝ}
    (hf₀ : f 0 = y₀) (hf'₀ : f' 0 = dy₀)
    (hf_deriv : ∀ {t : ℝ}, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (rayExt f y₀ dy₀) (f' t) t := by
  have h_right : HasDerivWithinAt (rayExt f y₀ dy₀) (f' t) (Ici t) t :=
    ((hf_deriv ht).mono (Ici_subset_Ici.mpr ht)).congr
      (fun s hs ↦ rayExt_eq_of_nonneg (le_trans ht hs)) (rayExt_eq_of_nonneg ht)
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have h_left : HasDerivWithinAt (rayExt f y₀ dy₀) (f' 0) (Iic 0) 0 := by
      have hd1 : HasDerivAt (fun s : ℝ ↦ y₀ + dy₀ * s) dy₀ 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul dy₀).const_add y₀
      rw [hf'₀]
      refine hd1.hasDerivWithinAt.congr (fun s hs ↦ ?_) ?_
      · rcases eq_or_lt_of_le hs with rfl | hs_neg
        · rw [rayExt_eq_of_nonneg le_rfl, hf₀]; ring
        · dsimp [rayExt]
          split_ifs with h_not
          · rfl
          · exact (h_not hs_neg).elim
      · rw [rayExt_eq_of_nonneg le_rfl, hf₀]; ring
    have hunion := h_left.union h_right
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
  · have h_nhds : Ici 0 ∈ 𝓝 t := mem_nhds_iff.mpr ⟨Ioi 0, Ioi_subset_Ici_self, isOpen_Ioi, ht_pos⟩
    exact ((hf_deriv ht).hasDerivAt h_nhds).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem h_nhds fun s hs ↦ rayExt_eq_of_nonneg hs)

private lemma bandoFtLSol_pair_to_twoVehicleSol
    {N : ℕ} {α β l vStar : ℝ} {V : OptimalVelocityFn}
    {x₀ v₀ : Fin (N + 1) → ℝ} {x v : Fin (N + 1) → ℝ → ℝ}
    (hsol_all : ∀ T : ℝ, 0 < T → IsBandoFtLSol α β l V T (fun _ ↦ vStar) x₀ v₀ x v)
    (k : ℕ) (hk : k < N) :
    let i : Fin (N + 1) := ⟨k, Nat.lt_succ_of_lt hk⟩
    let j : Fin (N + 1) := ⟨k + 1, Nat.succ_lt_succ hk⟩
    IsTwoVehicleSol α β l V
      (rayExt (v i) (v i 0) (if k = 0 then 0 else
        bandoAcc α β V (x₀ ⟨k - 1, by omega⟩ - x₀ i - l) (v₀ i) (v i 0)))
      (x₀ i) (x₀ j) (v₀ j)
      (rayExt (x i) (x₀ i) (v i 0))
      (rayExt (x j) (x₀ j) (v₀ j))
      (rayExt (v j) (v₀ j) (bandoAcc α β V (x₀ i - x₀ j - l) (v₀ j) (v i 0))) := by
  intro i j
  have hv_cont_all : ∀ (m : Fin (N + 1)) (T : ℝ), 0 < T → ContinuousOn (v m) (Icc 0 T) := by
    intro m T hT
    have hsol := hsol_all T hT
    refine Fin.cases ?_ (fun r ↦ ?_) m
    · exact continuousOn_const.congr fun s hs ↦ hsol.leader_vel s hs
    · have hprim := intervalIntegral.continuousOn_primitive_interval'
        (a := (0 : ℝ)) (b₁ := 0) (b₂ := T) (hsol.acc_integrable r.1 r.2) left_mem_uIcc
      rw [uIcc_of_le hT.le] at hprim
      exact ((continuousOn_const (c := v₀ r.succ)).add hprim).congr fun s hs ↦
        hsol.vel_eq r.1 r.2 s hs
  have hx_zero : ∀ m : Fin (N + 1), x m 0 = x₀ m := by
    intro m
    simpa using (hsol_all 1 zero_lt_one).pos_eq m 0 ⟨le_rfl, zero_le_one⟩
  have hv_zero_follower : ∀ (r : ℕ) (hr : r < N),
      v ⟨r + 1, Nat.succ_lt_succ hr⟩ 0 = v₀ ⟨r + 1, Nat.succ_lt_succ hr⟩ := by
    intro r hr
    simpa using (hsol_all 1 zero_lt_one).vel_eq r hr 0 ⟨le_rfl, zero_le_one⟩
  have hx_within : ∀ (m : Fin (N + 1)) {t : ℝ}, 0 ≤ t →
      HasDerivWithinAt (x m) (v m t) (Ici 0) t := by
    intro m t ht
    have hT : 0 < t + 2 := by linarith
    have hsol := hsol_all (t + 2) hT
    have hcont := hv_cont_all m (t + 2) hT
    let vExt : ℝ → ℝ := fun s ↦ v m (max 0 (min (t + 2) s))
    have hvExt_cont : Continuous vExt :=
      hcont.comp_continuous (continuous_const.sup (continuous_const.inf continuous_id))
        fun s ↦ ⟨le_max_left _ _, max_le hT.le (min_le_left _ _)⟩
    have hvExt_eq : ∀ s ∈ Icc (0 : ℝ) (t + 2), vExt s = v m s := by
      intro s hs; dsimp [vExt]; rw [min_eq_right hs.2, max_eq_right hs.1]
    have hftc := intervalIntegral.integral_hasDerivAt_right
      (hvExt_cont.intervalIntegrable 0 t)
      (hvExt_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hvExt_cont.continuousAt
    have hcongr : EqOn (x m) (fun u ↦ x₀ m + ∫ s in (0 : ℝ)..u, vExt s) (Icc 0 (t + 2)) := by
      intro u hu
      rw [hsol.pos_eq m u hu]
      congr 1
      exact intervalIntegral.integral_congr fun s hs ↦
        (hvExt_eq s (uIcc_subset_Icc ⟨le_rfl, hT.le⟩ hu hs)).symm
    have hwd := ((hftc.const_add (x₀ m)).hasDerivWithinAt (s := Icc 0 (t + 2))).congr
      hcongr (hcongr ⟨ht, by linarith⟩)
    rw [hvExt_eq t ⟨ht, by linarith⟩] at hwd
    have hmem_nhds : Icc (0 : ℝ) (t + 2) ∈ 𝓝[Ici (0 : ℝ)] t :=
      mem_nhdsWithin.mpr ⟨Iio (t + 2), isOpen_Iio, lt_add_of_pos_right t zero_lt_two,
        fun z hz ↦ ⟨hz.2, hz.1.le⟩⟩
    exact hwd.mono_of_mem_nhdsWithin hmem_nhds
  have hv_within : ∀ (r : ℕ) (hr : r < N) {t : ℝ}, 0 ≤ t →
      HasDerivWithinAt (v ⟨r + 1, Nat.succ_lt_succ hr⟩)
        (bandoAcc α β V (x ⟨r, Nat.lt_succ_of_lt hr⟩ t - x ⟨r + 1, Nat.succ_lt_succ hr⟩ t - l)
          (v ⟨r + 1, Nat.succ_lt_succ hr⟩ t) (v ⟨r, Nat.lt_succ_of_lt hr⟩ t)) (Ici 0) t := by
    intro r hr t ht
    have hT : 0 < t + 2 := by linarith
    have hsol := hsol_all (t + 2) hT
    let accFn : ℝ → ℝ := fun s ↦ bandoAcc α β V
      (x ⟨r, Nat.lt_succ_of_lt hr⟩ s - x ⟨r + 1, Nat.succ_lt_succ hr⟩ s - l)
      (v ⟨r + 1, Nat.succ_lt_succ hr⟩ s) (v ⟨r, Nat.lt_succ_of_lt hr⟩ s)
    have hacc_cont : ContinuousOn accFn (Icc 0 (t + 2)) := by
      intro s hs
      have hc1 : ContinuousWithinAt (x ⟨r, Nat.lt_succ_of_lt hr⟩) (Icc 0 (t + 2)) s :=
        (hx_within _ hs.1).continuousWithinAt.mono Icc_subset_Ici_self
      have hc2 : ContinuousWithinAt (x ⟨r + 1, Nat.succ_lt_succ hr⟩) (Icc 0 (t + 2)) s :=
        (hx_within _ hs.1).continuousWithinAt.mono Icc_subset_Ici_self
      have hc3 := hv_cont_all ⟨r + 1, Nat.succ_lt_succ hr⟩ (t + 2) hT s hs
      have hc4 := hv_cont_all ⟨r, Nat.lt_succ_of_lt hr⟩ (t + 2) hT s hs
      have hpos := hsol.headway_pos r hr s hs
      have hh_contOn : ContinuousOn
          (fun u ↦ x ⟨r, Nat.lt_succ_of_lt hr⟩ u - x ⟨r + 1, Nat.succ_lt_succ hr⟩ u - l)
          (Icc 0 (t + 2)) :=
        fun u hu ↦ (((hx_within _ hu.1).continuousWithinAt.mono Icc_subset_Ici_self).sub
          ((hx_within _ hu.1).continuousWithinAt.mono Icc_subset_Ici_self)).sub
          continuousWithinAt_const
      have hV_cont : ContinuousWithinAt
          (fun u ↦ V (x ⟨r, Nat.lt_succ_of_lt hr⟩ u - x ⟨r + 1, Nat.succ_lt_succ hr⟩ u - l))
          (Icc 0 (t + 2)) s :=
        (V.continuousOn.comp hh_contOn
          fun u hu ↦ (hsol.headway_pos r hr u hu).le).continuousWithinAt hs
      have hden_ne :
          (x ⟨r, Nat.lt_succ_of_lt hr⟩ s - x ⟨r + 1, Nat.succ_lt_succ hr⟩ s - l) ^ 2 ≠ 0 :=
        (sq_pos_of_pos hpos).ne'
      dsimp [accFn]
      exact (continuousWithinAt_const.mul (hV_cont.sub hc3)).add
        (continuousWithinAt_const.mul ((hc4.sub hc3).div
          (((hc1.sub hc2).sub continuousWithinAt_const).pow 2) hden_ne))
    let accExt : ℝ → ℝ := fun s ↦ accFn (max 0 (min (t + 2) s))
    have haccExt_cont : Continuous accExt :=
      hacc_cont.comp_continuous (continuous_const.sup (continuous_const.inf continuous_id))
        fun s ↦ ⟨le_max_left _ _, max_le hT.le (min_le_left _ _)⟩
    have haccExt_eq : ∀ s ∈ Icc (0 : ℝ) (t + 2), accExt s = accFn s := by
      intro s hs; dsimp [accExt]; rw [min_eq_right hs.2, max_eq_right hs.1]
    have hftc := intervalIntegral.integral_hasDerivAt_right
      (haccExt_cont.intervalIntegrable 0 t)
      (haccExt_cont.stronglyMeasurableAtFilter volume (𝓝 t)) haccExt_cont.continuousAt
    have hcongr : EqOn (v ⟨r + 1, Nat.succ_lt_succ hr⟩)
        (fun u ↦ v₀ ⟨r + 1, Nat.succ_lt_succ hr⟩ + ∫ s in (0 : ℝ)..u, accExt s)
        (Icc 0 (t + 2)) := by
      intro u hu
      rw [hsol.vel_eq r hr u hu]
      congr 1
      exact intervalIntegral.integral_congr fun s hs ↦
        (haccExt_eq s (uIcc_subset_Icc ⟨le_rfl, hT.le⟩ hu hs)).symm
    have hwd := ((hftc.const_add (v₀ ⟨r + 1, Nat.succ_lt_succ hr⟩)).hasDerivWithinAt
      (s := Icc 0 (t + 2))).congr hcongr (hcongr ⟨ht, by linarith⟩)
    rw [haccExt_eq t ⟨ht, by linarith⟩] at hwd
    have hmem_nhds : Icc (0 : ℝ) (t + 2) ∈ 𝓝[Ici (0 : ℝ)] t :=
      mem_nhdsWithin.mpr ⟨Iio (t + 2), isOpen_Iio, lt_add_of_pos_right t zero_lt_two,
        fun z hz ↦ ⟨hz.2, hz.1.le⟩⟩
    exact hwd.mono_of_mem_nhdsWithin hmem_nhds
  refine
    { xLead_zero := by rw [rayExt_eq_of_nonneg le_rfl, hx_zero i]
      hasDerivAt_xLead := fun {t} ht ↦ by
        have hda := rayExt_hasDerivAt (hx_zero i) rfl (fun {s} hs ↦ hx_within i hs) ht
        rwa [rayExt_eq_of_nonneg ht]
      x_zero := by rw [rayExt_eq_of_nonneg le_rfl, hx_zero j]
      v_zero := by rw [rayExt_eq_of_nonneg le_rfl, hv_zero_follower k hk]
      vel_nonneg := fun {t} ht ↦ by
        rw [rayExt_eq_of_nonneg ht]
        exact (hsol_all (t + 1) (by linarith)).vel_nonneg j t ⟨ht, by linarith⟩
      headway_pos := fun {t} ht ↦ by
        rw [rayExt_eq_of_nonneg ht, rayExt_eq_of_nonneg ht]
        exact (hsol_all (t + 1) (by linarith)).headway_pos k hk t ⟨ht, by linarith⟩
      hasDerivAt_x := fun {t} ht ↦ by
        have hda := rayExt_hasDerivAt (hx_zero j) (hv_zero_follower k hk)
          (fun {s} hs ↦ hx_within j hs) ht
        rwa [rayExt_eq_of_nonneg ht]
      hasDerivAt_v := fun {t} ht ↦ by
        have h0 : bandoAcc α β V (x i 0 - x j 0 - l) (v j 0) (v i 0) =
            bandoAcc α β V (x₀ i - x₀ j - l) (v₀ j) (v i 0) := by
          rw [hx_zero i, hx_zero j, hv_zero_follower k hk]
        have hda := rayExt_hasDerivAt (hv_zero_follower k hk) h0
          (fun {s} hs ↦ hv_within k hk hs) ht
        simp only [rayExt_eq_of_nonneg ht]
        exact hda }

private lemma bandoFtL_tendsto_equilibrium_of_bounds
    {N : ℕ} {α β l vStar hMinAll hMaxAll : ℝ} {V : OptimalVelocityFn}
    {x₀ v₀ : Fin (N + 1) → ℝ} {x v : Fin (N + 1) → ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β)
    (hhMinAll : 0 < hMinAll)
    (hvStar_ioo : vStar ∈ Ioo (V 0) V.vMax)
    (hv₀_icc : ∀ (k : ℕ) (hk : k < N), v₀ ⟨k + 1, Nat.succ_lt_succ hk⟩ ∈ Icc 0 V.vMax)
    (hh_ge_all : ∀ (k : ℕ) (hk : k < N) (t : ℝ), 0 ≤ t →
      hMinAll ≤ x ⟨k, Nat.lt_succ_of_lt hk⟩ t - x ⟨k + 1, Nat.succ_lt_succ hk⟩ t - l)
    (hh_le_all : ∀ (k : ℕ) (hk : k < N) (t : ℝ), 0 ≤ t →
      x ⟨k, Nat.lt_succ_of_lt hk⟩ t - x ⟨k + 1, Nat.succ_lt_succ hk⟩ t - l ≤ hMaxAll)
    (hsol_all : ∀ T : ℝ, 0 < T → IsBandoFtLSol α β l V T (fun _ ↦ vStar) x₀ v₀ x v)
    (halpha : SatisfiesAlphaAssump V α β hMinAll hMaxAll) :
    ∀ (k : ℕ) (hk : k < N),
      Tendsto (v ⟨k + 1, Nat.succ_lt_succ hk⟩) atTop (𝓝 vStar) ∧
      Tendsto (fun t ↦ x ⟨k, Nat.lt_succ_of_lt hk⟩ t - x ⟨k + 1, Nat.succ_lt_succ hk⟩ t - l)
        atTop (𝓝 (V.invVel vStar)) := by
  have hvStar_nonneg : 0 ≤ vStar := le_trans (V.nonneg le_rfl) hvStar_ioo.1.le
  have hvStar_le_vMax : vStar ≤ V.vMax := hvStar_ioo.2.le
  have h_ray_tendsto : ∀ {f : ℝ → ℝ} {y₀ dy₀ L : ℝ},
      Tendsto f atTop (𝓝 L) → Tendsto (rayExt f y₀ dy₀) atTop (𝓝 L) := by
    intro f y₀ dy₀ L hf
    refine hf.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (rayExt_eq_of_nonneg ht).symm
  have h_ind : ∀ (k : ℕ) (hk : k < N),
      (∀ t : ℝ, 0 ≤ t → v ⟨k + 1, Nat.succ_lt_succ hk⟩ t ∈ Icc 0 V.vMax) ∧
      Tendsto (v ⟨k + 1, Nat.succ_lt_succ hk⟩) atTop (𝓝 vStar) ∧
      Tendsto (fun t ↦ x ⟨k, Nat.lt_succ_of_lt hk⟩ t - x ⟨k + 1, Nat.succ_lt_succ hk⟩ t - l)
        atTop (𝓝 (V.invVel vStar)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      let i : Fin (N + 1) := ⟨0, Nat.lt_succ_of_lt hk⟩
      let j : Fin (N + 1) := ⟨1, Nat.succ_lt_succ hk⟩
      have htw := bandoFtLSol_pair_to_twoVehicleSol hsol_all 0 hk
      have hv0_const : ∀ t : ℝ, 0 ≤ t → v i t = vStar :=
        fun t ht ↦ (hsol_all (t + 1) (by linarith)).leader_vel t ⟨ht, by linarith⟩
      have hvLead_bound : ∀ t : ℝ, 0 ≤ t →
          rayExt (v i) (v i 0) (if (0 : ℕ) = 0 then 0 else
            bandoAcc α β V (x₀ ⟨0 - 1, by omega⟩ - x₀ i - l) (v₀ i) (v i 0)) t ∈ Icc 0 V.vMax := by
        intro t ht
        rw [rayExt_eq_of_nonneg ht, hv0_const t ht]
        exact ⟨hvStar_nonneg, hvStar_le_vMax⟩
      have hvLead_lim : Tendsto
          (rayExt (v i) (v i 0) (if (0 : ℕ) = 0 then 0 else
            bandoAcc α β V (x₀ ⟨0 - 1, by omega⟩ - x₀ i - l) (v₀ i) (v i 0))) atTop (𝓝 vStar) :=
        h_ray_tendsto (tendsto_const_nhds.congr' (by
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          exact (hv0_const t ht).symm))
      have hh_ge' : ∀ t : ℝ, 0 ≤ t →
          hMinAll ≤ headway l (rayExt (x i) (x₀ i) (v i 0)) (rayExt (x j) (x₀ j) (v₀ j)) t := by
        intro t ht
        rw [headway_apply, rayExt_eq_of_nonneg ht, rayExt_eq_of_nonneg ht]
        exact hh_ge_all 0 hk t ht
      have hh_le' : ∀ t : ℝ, 0 ≤ t →
          headway l (rayExt (x i) (x₀ i) (v i 0)) (rayExt (x j) (x₀ j) (v₀ j)) t ≤ hMaxAll := by
        intro t ht
        rw [headway_apply, rayExt_eq_of_nonneg ht, rayExt_eq_of_nonneg ht]
        exact hh_le_all 0 hk t ht
      obtain ⟨hv1_lim, hh1_lim⟩ := forcedFollower_tendsto_equilibrium hα hβ hhMinAll
        hvStar_ioo (hv₀_icc 0 hk) hvLead_bound hvLead_lim hh_ge' hh_le' htw halpha
      have hh0_gt1 : 0 < x₀ i - x₀ j - l := by
        have h1 := hh_ge' 0 le_rfl
        rw [headway_apply, htw.xLead_zero, htw.x_zero] at h1
        exact lt_of_lt_of_le hhMinAll h1
      have hvb1 := twoVehicle_vel_acc_bounds hα hβ hhMinAll hvLead_bound (hv₀_icc 0 hk)
        hh0_gt1 hh_ge' htw
      refine ⟨?_, ?_, ?_⟩
      · intro t ht
        have := (hvb1 t ht).1
        rwa [rayExt_eq_of_nonneg ht] at this
      · refine hv1_lim.congr' ?_
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact rayExt_eq_of_nonneg ht
      · refine hh1_lim.congr' ?_
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        rw [headway_apply, rayExt_eq_of_nonneg ht, rayExt_eq_of_nonneg ht]
    | succ k ih =>
      intro hk
      have hk_prev : k < N := Nat.lt_of_succ_lt hk
      obtain ⟨hv_prev_bound, hv_prev_lim, _⟩ := ih hk_prev
      let i : Fin (N + 1) := ⟨k + 1, Nat.lt_succ_of_lt hk⟩
      let j : Fin (N + 1) := ⟨k + 2, Nat.succ_lt_succ hk⟩
      have htw := bandoFtLSol_pair_to_twoVehicleSol hsol_all (k + 1) hk
      have hvLead_bound : ∀ t : ℝ, 0 ≤ t →
          rayExt (v i) (v i 0) (if k + 1 = 0 then 0 else
            bandoAcc α β V (x₀ ⟨k + 1 - 1, by omega⟩ - x₀ i - l) (v₀ i) (v i 0)) t ∈
            Icc 0 V.vMax := by
        intro t ht
        rw [rayExt_eq_of_nonneg ht]
        exact hv_prev_bound t ht
      have hvLead_lim : Tendsto
          (rayExt (v i) (v i 0) (if k + 1 = 0 then 0 else
            bandoAcc α β V (x₀ ⟨k + 1 - 1, by omega⟩ - x₀ i - l) (v₀ i) (v i 0))) atTop (𝓝 vStar) :=
        h_ray_tendsto hv_prev_lim
      have hh_ge' : ∀ t : ℝ, 0 ≤ t →
          hMinAll ≤ headway l (rayExt (x i) (x₀ i) (v i 0)) (rayExt (x j) (x₀ j) (v₀ j)) t := by
        intro t ht
        rw [headway_apply, rayExt_eq_of_nonneg ht, rayExt_eq_of_nonneg ht]
        exact hh_ge_all (k + 1) hk t ht
      have hh_le' : ∀ t : ℝ, 0 ≤ t →
          headway l (rayExt (x i) (x₀ i) (v i 0)) (rayExt (x j) (x₀ j) (v₀ j)) t ≤ hMaxAll := by
        intro t ht
        rw [headway_apply, rayExt_eq_of_nonneg ht, rayExt_eq_of_nonneg ht]
        exact hh_le_all (k + 1) hk t ht
      obtain ⟨hv2_lim, hh2_lim⟩ := forcedFollower_tendsto_equilibrium hα hβ hhMinAll
        hvStar_ioo (hv₀_icc (k + 1) hk) hvLead_bound hvLead_lim hh_ge' hh_le' htw halpha
      have hh0_gt2 : 0 < x₀ i - x₀ j - l := by
        have h1 := hh_ge' 0 le_rfl
        rw [headway_apply, htw.xLead_zero, htw.x_zero] at h1
        exact lt_of_lt_of_le hhMinAll h1
      have hvb2 := twoVehicle_vel_acc_bounds hα hβ hhMinAll hvLead_bound (hv₀_icc (k + 1) hk)
        hh0_gt2 hh_ge' htw
      refine ⟨?_, ?_, ?_⟩
      · intro t ht
        have := (hvb2 t ht).1
        rwa [rayExt_eq_of_nonneg ht] at this
      · refine hv2_lim.congr' ?_
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact rayExt_eq_of_nonneg ht
      · refine hh2_lim.congr' ?_
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        rw [headway_apply, rayExt_eq_of_nonneg ht, rayExt_eq_of_nonneg ht]
  exact fun k hk ↦ (h_ind k hk).2

/-- Long-term convergence to equilibrium of all $N$ followers in the $N + 1$-vehicle Bando-FtL
system when the leader moves with constant velocity $v^* \in (V(0), v_{\max})$ under the
conditions of Corollary 3.7 (`bandoFtL_headway_ge_inductiveMinHeadway`), Assumption 6
(`assump_2`) on $[h_{N+1,\min}, h_{\max,\mathrm{all}}]$, and uniform upper headway bound
$h_{\max,\mathrm{all}}$ (Theorem 4.9, `thm:generalization`). -/
theorem bandoFtL_tendsto_equilibrium
    {N : ℕ} {α β l vStar hMaxAll : ℝ} {V : OptimalVelocityFn}
    {x₀ v₀ : Fin (N + 1) → ℝ} {x v : Fin (N + 1) → ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β)
    (hvStar_ioo : vStar ∈ Ioo (V 0) V.vMax)
    (hh₀_pos : ∀ (k : ℕ) (hk : k < N),
      0 < x₀ ⟨k, Nat.lt_succ_of_lt hk⟩ - x₀ ⟨k + 1, Nat.succ_lt_succ hk⟩ - l)
    (hsol_all : ∀ T : ℝ, 0 < T → IsBandoFtLSol α β l V T (fun _ ↦ vStar) x₀ v₀ x v)
    (hInit : ∀ (k : ℕ) (hk : k < N),
      let hSeq : ℕ → ℝ := fun j ↦
        if hj : j < N then x₀ ⟨j, Nat.lt_succ_of_lt hj⟩ - x₀ ⟨j + 1, Nat.succ_lt_succ hj⟩ - l
        else 1
      v₀ ⟨k + 1, Nat.succ_lt_succ hk⟩ ∈
        Icc (V (inductiveMinHeadway α β V.vMax (V.invVel vStar) hSeq k)) V.vMax)
    (hChain :
      let hSeq : ℕ → ℝ := fun j ↦
        if hj : j < N then x₀ ⟨j, Nat.lt_succ_of_lt hj⟩ - x₀ ⟨j + 1, Nat.succ_lt_succ hj⟩ - l
        else 1
      ∀ k : ℕ, k < N →
        hSeq k ≤ Nat.rec (V.invVel vStar)
          (fun j _ ↦ inductiveMinHeadway α β V.vMax (V.invVel vStar) hSeq j) k)
    (hh_le_all : ∀ (k : ℕ) (hk : k < N) (t : ℝ), 0 ≤ t →
      x ⟨k, Nat.lt_succ_of_lt hk⟩ t - x ⟨k + 1, Nat.succ_lt_succ hk⟩ t - l ≤ hMaxAll)
    (halpha :
      let hSeq : ℕ → ℝ := fun j ↦
        if hj : j < N then x₀ ⟨j, Nat.lt_succ_of_lt hj⟩ - x₀ ⟨j + 1, Nat.succ_lt_succ hj⟩ - l
        else 1
      SatisfiesAlphaAssump V α β
        (inductiveMinHeadway α β V.vMax (V.invVel vStar) hSeq (N - 1)) hMaxAll) :
    ∀ (k : ℕ) (hk : k < N),
      Tendsto (v ⟨k + 1, Nat.succ_lt_succ hk⟩) atTop (𝓝 vStar) ∧
      Tendsto (fun t ↦ x ⟨k, Nat.lt_succ_of_lt hk⟩ t - x ⟨k + 1, Nat.succ_lt_succ hk⟩ t - l)
        atTop (𝓝 (V.invVel vStar)) := by
  let hSeq : ℕ → ℝ := fun j ↦
    if hj : j < N then x₀ ⟨j, Nat.lt_succ_of_lt hj⟩ - x₀ ⟨j + 1, Nat.succ_lt_succ hj⟩ - l
    else 1
  have hhStar_pos : 0 < V.invVel vStar := V.invVel_pos hvStar_ioo
  have hSeq_pos : ∀ j : ℕ, 0 < hSeq j := fun j ↦ by
    dsimp [hSeq]; split_ifs with hj
    · exact hh₀_pos j hj
    · exact zero_lt_one
  let hMinAll := inductiveMinHeadway α β V.vMax (V.invVel vStar) hSeq (N - 1)
  have hhMinAll : 0 < hMinAll := inductiveMinHeadway_pos hα hβ hhStar_pos hSeq_pos (N - 1)
  have h_lower := (bandoFtL_headway_ge_inductiveMinHeadway hα hβ hvStar_ioo.1 hvStar_ioo.2
    continuousOn_const (fun _ _ ↦ ⟨le_rfl, hvStar_ioo.2.le⟩) hh₀_pos hsol_all hInit).2 hChain
  have hh_ge_all : ∀ (k : ℕ) (hk : k < N) (t : ℝ), 0 ≤ t →
      hMinAll ≤ x ⟨k, Nat.lt_succ_of_lt hk⟩ t - x ⟨k + 1, Nat.succ_lt_succ hk⟩ t - l := by
    intro k hk t ht
    have hle : hMinAll ≤ inductiveMinHeadway α β V.vMax (V.invVel vStar) hSeq k :=
      inductiveMinHeadway_antitone (by omega)
    exact le_trans hle (h_lower k hk t ht).1
  have hv₀_icc : ∀ (k : ℕ) (hk : k < N), v₀ ⟨k + 1, Nat.succ_lt_succ hk⟩ ∈ Icc 0 V.vMax := by
    intro k hk
    have hk_mem := hInit k hk
    have hV0 : 0 ≤ V (inductiveMinHeadway α β V.vMax (V.invVel vStar) hSeq k) :=
      V.nonneg (inductiveMinHeadway_pos hα hβ hhStar_pos hSeq_pos k).le
    exact ⟨le_trans hV0 hk_mem.1, hk_mem.2⟩
  exact bandoFtL_tendsto_equilibrium_of_bounds hα hβ hhMinAll hvStar_ioo hv₀_icc
    hh_ge_all hh_le_all hsol_all halpha

/-- Extension of Theorem 4.9 to infinitely many vehicles (Remark 4.10, `rem:generalization`):
under explicit uniform positive headway bounds $[h_{\min,\mathrm{all}}, h_{\max,\mathrm{all}}]$
and Assumption 6 on $[h_{\min,\mathrm{all}}, h_{\max,\mathrm{all}}]$, every follower $k + 1$
($k \in \mathbb{N}$) converges to the common equilibrium $(v^*, V^{-1}(v^*))$ as $t \to \infty$.
(Because `hhBar₀ + hh₀_ge + hChain` over $\mathbb{N}$ is contradictory and Remark 3.8's dynamical
bound fails over $\mathbb{N}$—see `infiniteVehicles_hBar_chain_contradiction` and
`infiniteVehicles_hMin_counterexample`—both uniform trajectory bounds are stated explicitly.) -/
theorem infiniteVehicles_tendsto_equilibrium
    {α β l vStar hMinAll hMaxAll : ℝ} {V : OptimalVelocityFn}
    {x₀ v₀ : ℕ → ℝ} {x v : ℕ → ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β)
    (hhMinAll : 0 < hMinAll)
    (hvStar_ioo : vStar ∈ Ioo (V 0) V.vMax)
    (hv₀_icc : ∀ k : ℕ, v₀ (k + 1) ∈ Icc 0 V.vMax)
    (hh_ge_all : ∀ (k : ℕ) (t : ℝ), 0 ≤ t → hMinAll ≤ x k t - x (k + 1) t - l)
    (hh_le_all : ∀ (k : ℕ) (t : ℝ), 0 ≤ t → x k t - x (k + 1) t - l ≤ hMaxAll)
    (hsol_prefix : ∀ (N : ℕ) (T : ℝ), 0 < T →
      IsBandoFtLSol α β l V T (fun _ ↦ vStar)
        (fun i : Fin (N + 1) ↦ x₀ i.1) (fun i : Fin (N + 1) ↦ v₀ i.1)
        (fun i : Fin (N + 1) ↦ x i.1) (fun i : Fin (N + 1) ↦ v i.1))
    (halpha : SatisfiesAlphaAssump V α β hMinAll hMaxAll)
    (k : ℕ) :
    Tendsto (v (k + 1)) atTop (𝓝 vStar) ∧
    Tendsto (fun t ↦ x k t - x (k + 1) t - l) atTop (𝓝 (V.invVel vStar)) :=
  bandoFtL_tendsto_equilibrium_of_bounds (N := k + 1) hα hβ hhMinAll hvStar_ioo
    (fun j _ ↦ hv₀_icc j) (fun j _ t ht ↦ hh_ge_all j t ht)
    (fun j _ t ht ↦ hh_le_all j t ht) (hsol_prefix (k + 1)) halpha k (Nat.lt_succ_self k)

end Papers.arxiv_2603_00300
