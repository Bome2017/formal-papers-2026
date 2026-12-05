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

import Papers.arxiv_2603_00300.PhasePlaneInvariance
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Long-Term Convergence to Equilibrium of the Bando--Follow-the-Leader Model

This module formalizes Sections 4.1 (Part 2) and 4.2 of `arXiv:2603.00300v1`:
* Energy functional $\mathcal{E}(t) = \frac{1}{2}(V(h(t)) - v^*)^2$ and qualitative global
  asymptotic convergence $\lim_{t \to \infty} v(t) = v^*$, $\lim_{t \to \infty} h(t) = h^*$,
  $\lim_{t \to \infty} \mathcal{E}(t) = 0$ under Assumption 4.2 (Theorem 4.6).
* Combined energy functional $\mathcal{F}(t) = \frac{1}{2}(V(h(t)) - v^*)^2 +
  \frac{1}{2}(v(t) - v^*)^2 + \frac{1}{2}(V(h(t)) - v(t))^2$, Assumption 4.7 on $\alpha$,
  Remark 4.8 on interval nonemptiness, and quantitative exponential decay rates for
  $|v(t) - v^*|$ and $|h(t) - h^*|$ (Theorem 4.9, Remark 4.10).

Section 4.3 ($N + 1$ and infinitely many vehicles) is formalized in
`MultiVehicleConvergence.lean`.

## Main declarations

* `lyapunovE`: energy function $\mathcal{E}(t)$ (Eq. 4.17).
* `twoVehicle_tendsto_equilibrium_of_lyapunovE`: qualitative convergence to equilibrium
  (Theorem 4.6, `thm_E_equilibrium`).
* `lyapunovF`: combined energy function $\mathcal{F}(t)$ (Eq. 4.21).
* `SatisfiesAlphaAssump`: parameter condition on $\alpha$ (Assumption 4.7, Eq. 4.22).
* `alphaInterval_length_pos`: nonemptiness and positive length $V'(h)/2$ of the admissible
  $\alpha$-interval (Remark 4.8).
* `twoVehicle_quantitative_exp_decay`: quantitative exponential decay bounds on $|v(t) - v^*|$
  and $|h(t) - h^*|$ (Theorem 4.9, `thm: main2`, Eqs. 4.23–4.24).

## Source correspondence

* `ex_article.tex`, `eqn: Energy_1`, `thm_E_equilibrium` (Section 4.1).
* `ex_article.tex`, `eq:F`, `assump_2`, `assump:alpha`, `assump:combined`, `thm: main2`,
  `eq:v_decay`, `eq:h_decay` (Section 4.2).

## Formalization notes

* In Theorems 4.6 (`twoVehicle_tendsto_equilibrium_of_lyapunovE`) and 4.9
  (`twoVehicle_quantitative_exp_decay`), `SatisfiesBetaAssump` and `SatisfiesAlphaAssump` are
  stated on the global invariant interval
  $[\min\{h_{\min}, \underline{h}(h^*)\}, \max\{h_{\max}, \overline{h}(h^*)\}]$ obtained from
  `twoVehicle_headway_ge_hMin` and `twoVehicle_headway_le_hMax` (coinciding with
  $[h_{\min}, h_{\max}]$ when $h_0 = h^*$).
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

private lemma exists_pos_lower_bound_deriv_on_Icc
    (V : OptimalVelocityFn) {a b : ℝ} (hab : a ≤ b) (ha : 0 ≤ a) :
    ∃ mV : ℝ, 0 < mV ∧ ∀ h ∈ Icc a b, mV ≤ V.derivFun h := by
  have hcomp : IsCompact (Icc a b) := isCompact_Icc
  have hne : (Icc a b).Nonempty := ⟨a, left_mem_Icc.mpr hab⟩
  have hcont : ContinuousOn V.derivFun (Icc a b) :=
    V.continuousOn_deriv.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha))
  obtain ⟨hMin, hhMin_mem, hhMin_min⟩ := hcomp.exists_isMinOn hne hcont
  refine ⟨V.derivFun hMin, V.deriv_pos (le_trans ha hhMin_mem.1), fun h hh ↦ hhMin_min hh⟩

/-! ### Energy function $\mathcal{E}$ and qualitative convergence (Theorem 4.6) -/

/-- Energy functional $\mathcal{E}(t) = \frac{1}{2}(V(h(t)) - v^*)^2$ associated with the
two-vehicle Bando-FtL system (Eq. 4.17, `eqn: Energy_1`). -/
noncomputable def lyapunovE (V : OptimalVelocityFn) (vStar l : ℝ) (xLead x : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (V (headway l xLead x t) - vStar) ^ 2

private lemma lyapunovE_hasDerivAt
    {α β l vStar xLead₀ x₀ v₀ : ℝ} {V : OptimalVelocityFn} {xLead x v : ℝ → ℝ}
    (hsol : IsTwoVehicleSol α β l V (fun _ ↦ vStar) xLead₀ x₀ v₀ xLead x v)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (lyapunovE V vStar l xLead x)
      (V.derivFun (headway l xLead x t) * (v t - V (headway l xLead x t)) * (v t - vStar) -
        V.derivFun (headway l xLead x t) * (v t - vStar) ^ 2) t := by
  have hd1 : HasDerivAt (fun s ↦ V (headway l xLead x s) - vStar)
      (V.derivFun (headway l xLead x t) * (vStar - v t)) t :=
    (hasDerivAt_OV_headway hsol ht).sub_const vStar
  have hd2 := hd1.pow 2
  have hd3 := hd2.const_mul (1 / 2 : ℝ)
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at hd3
  have h_eq : (1 / 2 : ℝ) * (2 * (V (headway l xLead x t) - vStar) *
      (V.derivFun (headway l xLead x t) * (vStar - v t))) =
      V.derivFun (headway l xLead x t) * (v t - V (headway l xLead x t)) * (v t - vStar) -
        V.derivFun (headway l xLead x t) * (v t - vStar) ^ 2 := by ring
  rw [h_eq] at hd3
  exact hd3

private lemma barbalat_sq_tendsto_zero {g g' : ℝ → ℝ} {tTilde L B : ℝ}
    (hL : 0 < L)
    (hg_deriv : ∀ t : ℝ, tTilde ≤ t → HasDerivAt g (g' t) t)
    (hg'_bound : ∀ t : ℝ, tTilde ≤ t → |g' t| ≤ L)
    (hg_nonneg : ∀ t : ℝ, tTilde ≤ t → 0 ≤ g t)
    (hint_bound : ∀ T : ℝ, tTilde ≤ T → ∫ s in tTilde..T, g s ≤ B) :
    Tendsto g atTop (𝓝 0) := by
  have hg_cont : ∀ t : ℝ, tTilde ≤ t → ContinuousAt g t :=
    fun t ht ↦ (hg_deriv t ht).continuousAt
  have hg_lip : ∀ s t : ℝ, tTilde ≤ s → tTilde ≤ t → |g t - g s| ≤ L * |t - s| := by
    intro s t hs ht
    wlog hst : s ≤ t generalizing s t
    · rw [abs_sub_comm, abs_sub_comm t s]
      exact this t s ht hs (le_of_not_ge hst)
    rcases eq_or_lt_of_le hst with rfl | hlt
    · simp
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hlt
        (fun u hu ↦ (hg_cont u (le_trans hs hu.1)).continuousWithinAt)
        (fun u hu ↦ hg_deriv u (le_trans hs hu.1.le))
      have hdiff : g t - g s = g' c * (t - s) :=
        (div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hslope.symm
      rw [hdiff, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
      exact mul_le_mul_of_nonneg_right (hg'_bound c (le_trans hs hc.1.le)) (sub_nonneg.mpr hlt.le)
  let I : ℝ → ℝ := fun T ↦ ∫ s in tTilde..T, g s
  have hI_mono : MonotoneOn I (Ici tTilde) := by
    intro a ha b hb hab
    dsimp [I]
    have hint_ta : IntervalIntegrable g volume tTilde a := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le ha]
      exact fun u hu ↦ (hg_cont u hu.1).continuousWithinAt
    have hint_ab : IntervalIntegrable g volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hab]
      exact fun u hu ↦ (hg_cont u (le_trans ha hu.1)).continuousWithinAt
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_ta hint_ab]
    have hnonneg : 0 ≤ ∫ s in a..b, g s :=
      intervalIntegral.integral_nonneg hab fun u hu ↦ hg_nonneg u (le_trans ha hu.1)
    linarith
  have hI_ne : (I '' Ici tTilde).Nonempty := ⟨I tTilde, mem_image_of_mem I le_rfl⟩
  have hI_bdd : BddAbove (I '' Ici tTilde) := ⟨B, by rintro _ ⟨T, hT, rfl⟩; exact hint_bound T hT⟩
  let ISup := sSup (I '' Ici tTilde)
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ := min 1 (ε / (2 * L))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  have hδ_le : δ ≤ ε / (2 * L) := min_le_right _ _
  have hhalf_pos : 0 < δ * (ε / 2) := mul_pos hδ_pos (half_pos hε)
  obtain ⟨_, ⟨t₀, ht₀, rfl⟩, ht₀_gt⟩ :=
    exists_lt_of_lt_csSup hI_ne (sub_lt_self ISup hhalf_pos)
  refine ⟨t₀, fun t ht ↦ ?_⟩
  have ht_ge_tTilde : tTilde ≤ t := le_trans ht₀ ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg_nonneg t ht_ge_tTilde)]
  by_contra hge
  push Not at hge
  let a := t
  let b := t + δ
  have hab : a ≤ b := le_add_of_nonneg_right hδ_pos.le
  have hb_sub_a : b - a = δ := by dsimp [a, b]; ring
  have hg_on_ab : ∀ s ∈ Icc a b, ε / 2 ≤ g s := by
    intro s hs
    have hs_ge : tTilde ≤ s := le_trans ht_ge_tTilde hs.1
    have hdist : |s - t| ≤ δ := by
      rw [abs_le]
      constructor <;> linarith [hs.1, hs.2]
    have hlip := hg_lip t s ht_ge_tTilde hs_ge
    have hLmul : L * |s - t| ≤ ε / 2 := by
      calc L * |s - t| ≤ L * δ := mul_le_mul_of_nonneg_left hdist hL.le
        _ ≤ L * (ε / (2 * L)) := mul_le_mul_of_nonneg_left hδ_le hL.le
        _ = ε / 2 := by field_simp
    have habs_diff : |g s - g t| ≤ ε / 2 := le_trans hlip hLmul
    linarith [(abs_le.mp habs_diff).1]
  have hint_ab : IntervalIntegrable g volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    exact fun u hu ↦ (hg_cont u (le_trans ht_ge_tTilde hu.1)).continuousWithinAt
  have hint_ta : IntervalIntegrable g volume tTilde a := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht_ge_tTilde]
    exact fun u hu ↦ (hg_cont u hu.1).continuousWithinAt
  have hint_ab_ge : δ * (ε / 2) ≤ ∫ s in a..b, g s := by
    have h1 := intervalIntegral.integral_mono_on hab intervalIntegrable_const hint_ab hg_on_ab
    rw [intervalIntegral.integral_const, smul_eq_mul, hb_sub_a] at h1
    exact h1
  have hIb_sub_Ia : I b - I a = ∫ s in a..b, g s := by
    dsimp [I]
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_ta hint_ab]
    ring
  have hIa_ge : I t₀ ≤ I a := hI_mono ht₀ ht_ge_tTilde ht
  have hIb_le : I b ≤ ISup := le_csSup hI_bdd (mem_image_of_mem I (le_trans ht_ge_tTilde hab))
  linarith

/-- Qualitative long-term convergence to equilibrium for the two-vehicle Bando-FtL system
under Assumption 4.2 via the Lyapunov energy $\mathcal{E}(t)$ (Theorem 4.6,
`thm_E_equilibrium`). -/
theorem twoVehicle_tendsto_equilibrium_of_lyapunovE
    {α β l vStar xLead₀ x₀ v₀ : ℝ} {V : OptimalVelocityFn} {xLead x v : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β)
    (hvStar_ioo : vStar ∈ Ioo (V 0) V.vMax)
    (hv₀_icc : v₀ ∈ Icc 0 V.vMax)
    (hh₀_pos : 0 < xLead₀ - x₀ - l)
    (hsol : IsTwoVehicleSol α β l V (fun _ ↦ vStar) xLead₀ x₀ v₀ xLead x v)
    (hbeta : SatisfiesBetaAssump V β
      (min (hMin α β V.vMax (xLead₀ - x₀ - l) (V.invVel vStar))
        (quadMinHeadway α β V.vMax (V.invVel vStar)))
      (max (hMax α β vStar (xLead₀ - x₀ - l) (V.invVel vStar))
        (quadMaxHeadway α β vStar (V.invVel vStar)))) :
    Tendsto v atTop (𝓝 vStar) ∧
    Tendsto (headway l xLead x) atTop (𝓝 (V.invVel vStar)) ∧
    Tendsto (lyapunovE V vStar l xLead x) atTop (𝓝 0) := by
  have hvStar_nonneg : 0 ≤ vStar := le_trans (V.nonneg le_rfl) hvStar_ioo.1.le
  have hvStar_le_vMax : vStar ≤ V.vMax := hvStar_ioo.2.le
  have hvLead_icc : ∀ t : ℝ, 0 ≤ t → (fun _ : ℝ ↦ vStar) t ∈ Icc vStar V.vMax :=
    fun _ _ ↦ ⟨le_rfl, hvStar_le_vMax⟩
  obtain ⟨dMin, hdMin_pos, hdMin_eq, _, hh_ge⟩ :=
    twoVehicle_headway_ge_hMin hα hβ hvStar_ioo.1 hvStar_ioo.2 hvLead_icc hv₀_icc hh₀_pos hsol
  obtain ⟨dMax, hdMax_pos, hdMax_eq, _, hh_le⟩ :=
    twoVehicle_headway_le_hMax hα hβ hvStar_ioo.1 le_rfl hvStar_ioo.2
      (fun _ _ ↦ ⟨le_rfl, le_rfl⟩) hh₀_pos hsol
  have hdMin_le_dMax : dMin ≤ dMax := le_trans (hh_ge 0 le_rfl) (hh_le 0 le_rfl)
  set hMaxVal := max (hMax α β vStar (xLead₀ - x₀ - l) (V.invVel vStar))
    (quadMaxHeadway α β vStar (V.invVel vStar))
  rw [hdMax_eq] at hh_le hdMin_le_dMax
  have hbeta_d : SatisfiesBetaAssump V β dMin hMaxVal := by
    rw [hdMin_eq]
    exact hbeta
  have hvLead_0_vMax : ∀ t : ℝ, 0 ≤ t → (fun _ : ℝ ↦ vStar) t ∈ Icc 0 V.vMax :=
    fun _ _ ↦ ⟨hvStar_nonneg, hvStar_le_vMax⟩
  have hvb := twoVehicle_vel_acc_bounds hα hβ hdMin_pos hvLead_0_vMax hv₀_icc hh₀_pos hh_ge hsol
  by_cases hstayB : ∀ t : ℝ, 0 ≤ t → InRegionB vStar (v t) (V (headway l xLead x t))
  · obtain ⟨_, _, _, _, hv_lim, hV_lim, hh_lim⟩ :=
      twoVehicle_regionB_exp_decay hα hβ hvStar_ioo hsol hstayB
    have hE_lim : Tendsto (lyapunovE V vStar l xLead x) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t ↦ (1 / 2 : ℝ) * (V (headway l xLead x t) - vStar) ^ 2)
          atTop (𝓝 ((1 / 2 : ℝ) * (vStar - vStar) ^ 2)) :=
        tendsto_const_nhds.mul ((hV_lim.sub tendsto_const_nhds).pow 2)
      have h0_eq : (1 / 2 : ℝ) * (vStar - vStar) ^ 2 = 0 := by ring
      rw [h0_eq] at h1
      exact h1
    exact ⟨hv_lim, hh_lim, hE_lim⟩
  by_cases hstayE : ∀ t : ℝ, 0 ≤ t → InRegionE vStar (v t) (V (headway l xLead x t))
  · obtain ⟨_, _, _, _, _, hv_lim, hV_lim, hh_lim, _⟩ :=
      twoVehicle_regionE_exp_decay hα hβ hvStar_ioo hsol hstayE
    have hE_lim : Tendsto (lyapunovE V vStar l xLead x) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t ↦ (1 / 2 : ℝ) * (V (headway l xLead x t) - vStar) ^ 2)
          atTop (𝓝 ((1 / 2 : ℝ) * (vStar - vStar) ^ 2)) :=
        tendsto_const_nhds.mul ((hV_lim.sub tendsto_const_nhds).pow 2)
      have h0_eq : (1 / 2 : ℝ) * (vStar - vStar) ^ 2 = 0 := by ring
      rw [h0_eq] at h1
      exact h1
    exact ⟨hv_lim, hh_lim, hE_lim⟩
  obtain ⟨tTilde, htTilde, h_in_AD⟩ :=
    twoVehicle_enters_and_stays_in_closure_AD hα hβ hdMin_pos hvStar_ioo
      hh_ge hh_le hbeta_d hsol hstayB hstayE
  obtain ⟨mV, hmV_pos, hmV_le⟩ :=
    exists_pos_lower_bound_deriv_on_Icc V hdMin_le_dMax hdMin_pos.le
  let E : ℝ → ℝ := lyapunovE V vStar l xLead x
  let E' : ℝ → ℝ := fun t ↦
    V.derivFun (headway l xLead x t) * (v t - V (headway l xLead x t)) * (v t - vStar) -
      V.derivFun (headway l xLead x t) * (v t - vStar) ^ 2
  have hE'_le : ∀ t : ℝ, tTilde ≤ t → E' t ≤ -mV * (v t - vStar) ^ 2 := by
    intro t ht
    have ht0 : 0 ≤ t := le_trans htTilde ht
    have hh_mem : headway l xLead x t ∈ Icc dMin hMaxVal := ⟨hh_ge t ht0, hh_le t ht0⟩
    have hdV_ge : mV ≤ V.derivFun (headway l xLead x t) := hmV_le _ hh_mem
    have hdV_pos : 0 < V.derivFun (headway l xLead x t) := lt_of_lt_of_le hmV_pos hdV_ge
    have hprod_nonpos : (v t - V (headway l xLead x t)) * (v t - vStar) ≤ 0 := by
      rcases h_in_AD t ht with hA | hD
      · have hAb := inClosureA_bounds hA
        exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hAb.1) (sub_nonpos.mpr hAb.2)
      · have hDb := inClosureD_bounds hD
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hDb.2) (sub_nonneg.mpr hDb.1)
    have hterm1 : V.derivFun (headway l xLead x t) *
        (v t - V (headway l xLead x t)) * (v t - vStar) ≤ 0 := by
      have : V.derivFun (headway l xLead x t) *
          ((v t - V (headway l xLead x t)) * (v t - vStar)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hdV_pos.le hprod_nonpos
      linarith
    have hterm2 : mV * (v t - vStar) ^ 2 ≤ V.derivFun (headway l xLead x t) * (v t - vStar) ^ 2 :=
      mul_le_mul_of_nonneg_right hdV_ge (sq_nonneg _)
    simp only [headway_apply] at hterm1 hterm2
    dsimp [E']
    linarith
  have hE_anti : AntitoneOn E (Ici tTilde) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici tTilde)
      (fun t ht ↦ (lyapunovE_hasDerivAt hsol (le_trans htTilde ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ (lyapunovE_hasDerivAt hsol
        (le_trans htTilde (interior_subset ht))).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    have hs_ge : tTilde ≤ t := interior_subset ht
    rw [(lyapunovE_hasDerivAt hsol (le_trans htTilde hs_ge)).deriv]
    exact le_trans (hE'_le t hs_ge) (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hmV_pos.le)
      (sq_nonneg _))
  have hint_sq_bound : ∀ T : ℝ, tTilde ≤ T →
      ∫ s in tTilde..T, (v s - vStar) ^ 2 ≤ E tTilde / mV := by
    intro T hT
    have hh_contOn : ContinuousOn (headway l xLead x) (Icc tTilde T) :=
      fun s hs ↦ (hsol.hasDerivAt_headway (le_trans htTilde hs.1)).continuousAt.continuousWithinAt
    have hv_contOn : ContinuousOn v (Icc tTilde T) :=
      fun s hs ↦ (hsol.hasDerivAt_v (le_trans htTilde hs.1)).continuousAt.continuousWithinAt
    have hV_contOn : ContinuousOn (fun u ↦ V (headway l xLead x u)) (Icc tTilde T) :=
      V.continuousOn.comp hh_contOn fun s hs ↦
        (lt_of_lt_of_le hdMin_pos (hh_ge s (le_trans htTilde hs.1))).le
    have hdV_contOn : ContinuousOn (fun u ↦ V.derivFun (headway l xLead x u)) (Icc tTilde T) :=
      V.continuousOn_deriv.comp hh_contOn fun s hs ↦
        (lt_of_lt_of_le hdMin_pos (hh_ge s (le_trans htTilde hs.1))).le
    have hcontE' : ContinuousOn E' (Icc tTilde T) :=
      ((hdV_contOn.mul (hv_contOn.sub hV_contOn)).mul
        (hv_contOn.sub continuousOn_const)).sub
        (hdV_contOn.mul ((hv_contOn.sub continuousOn_const).pow 2))
    have hintE' : IntervalIntegrable E' volume tTilde T := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
      exact hcontE'.integrableOn_Icc
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ lyapunovE_hasDerivAt hsol
        (le_trans htTilde (by rw [uIcc_of_le hT] at hs; exact hs.1))) hintE'
    have hcont_sq : ContinuousOn (fun s ↦ -mV * (v s - vStar) ^ 2) (Icc tTilde T) :=
      continuousOn_const.mul ((hv_contOn.sub continuousOn_const).pow 2)
    have hint_sq : IntervalIntegrable (fun s ↦ -mV * (v s - vStar) ^ 2) volume tTilde T := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
      exact hcont_sq.integrableOn_Icc
    have hmono_int := intervalIntegral.integral_mono_on hT hintE' hint_sq
      (fun s hs ↦ hE'_le s hs.1)
    rw [hftc, intervalIntegral.integral_const_mul] at hmono_int
    have hET_nn : 0 ≤ E T := by
      dsimp [E, lyapunovE]
      positivity
    rw [le_div_iff₀ hmV_pos]
    nlinarith
  let M_a := α * V.vMax + β * V.vMax / dMin ^ 2
  let L_g := 2 * V.vMax * M_a + 1
  have hLg_pos : 0 < L_g := by
    have hMa_nn : 0 ≤ α * V.vMax + β * V.vMax / dMin ^ 2 :=
      add_nonneg (mul_nonneg hα.le V.vMax_pos.le)
        (div_nonneg (mul_nonneg hβ.le V.vMax_pos.le) (sq_nonneg _))
    dsimp [L_g, M_a]
    nlinarith [V.vMax_pos]
  have hv_sq_lim : Tendsto (fun t ↦ (v t - vStar) ^ 2) atTop (𝓝 0) := by
    refine barbalat_sq_tendsto_zero (L := L_g) hLg_pos
      (fun t ht ↦ by
        have hd := ((hsol.hasDerivAt_v (le_trans htTilde ht)).sub_const vStar).pow 2
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at hd
        exact hd)
      (fun t ht ↦ ?_) (fun _ _ ↦ sq_nonneg _) hint_sq_bound
    have ht0 : 0 ≤ t := le_trans htTilde ht
    have hv_mem := (hvb t ht0).1
    have ha_mem := (hvb t ht0).2
    simp only [headway_apply] at ha_mem
    have hv_diff_le : |v t - vStar| ≤ V.vMax :=
      abs_le.mpr ⟨by linarith [hv_mem.1, hvStar_le_vMax], by linarith [hv_mem.2, hvStar_nonneg]⟩
    have h_eq : (2 : ℝ) * (v t - vStar) *
        bandoAcc α β V (xLead t - x t - l) (v t) ((fun _ : ℝ ↦ vStar) t) =
        2 * (v t - vStar) * bandoAcc α β V (xLead t - x t - l) (v t) vStar := by ring
    rw [h_eq, abs_mul, abs_mul, abs_of_pos zero_lt_two]
    have hprod_le : |v t - vStar| * |bandoAcc α β V (xLead t - x t - l) (v t) vStar| ≤
        V.vMax * M_a :=
      mul_le_mul hv_diff_le ha_mem (abs_nonneg _) V.vMax_pos.le
    dsimp [L_g, M_a] at hprod_le ⊢
    linarith
  have hv_lim : Tendsto v atTop (𝓝 vStar) := by
    rw [Metric.tendsto_atTop] at hv_sq_lim ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hv_sq_lim (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N₁, fun t ht ↦ ?_⟩
    have h1 := hN₁ t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
    rw [Real.dist_eq]
    nlinarith [sq_abs (v t - vStar), abs_nonneg (v t - vStar)]
  let EInf := sInf (E '' Ici tTilde)
  have hE_ne : (E '' Ici tTilde).Nonempty := ⟨E tTilde, mem_image_of_mem E le_rfl⟩
  have hE_bdd : BddBelow (E '' Ici tTilde) := ⟨0, by
    rintro _ ⟨t, _, rfl⟩
    dsimp [E, lyapunovE]
    positivity⟩
  have hEInf_nonneg : 0 ≤ EInf := le_csInf hE_ne fun _ hy ↦ by
    rcases hy with ⟨t, _, rfl⟩
    dsimp [E, lyapunovE]
    positivity
  have hE_lim_inf : Tendsto E atTop (𝓝 EInf) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨_, ⟨t₀, ht₀, rfl⟩, ht₀_lt⟩ := exists_lt_of_csInf_lt hE_ne (lt_add_of_pos_right EInf hε)
    refine ⟨t₀, fun t ht ↦ ?_⟩
    have ht_ge : tTilde ≤ t := le_trans ht₀ ht
    have hlo : EInf ≤ E t := csInf_le hE_bdd (mem_image_of_mem E ht_ge)
    have hhi : E t ≤ E t₀ := hE_anti ht₀ ht_ge ht
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo)]
    linarith
  have hEInf_eq_zero : EInf = 0 := by
    by_contra hEInf_ne
    have hEInf_pos : 0 < EInf := lt_of_le_of_ne hEInf_nonneg (Ne.symm hEInf_ne)
    set r := Real.sqrt EInf
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hEInf_pos
    have hr_sq : r ^ 2 = EInf := Real.sq_sqrt hEInf_nonneg
    rw [Metric.tendsto_atTop] at hE_lim_inf hv_lim
    obtain ⟨T₁, hT₁⟩ := hE_lim_inf (EInf / 2) (half_pos hEInf_pos)
    let η := min (r / 4) (α * r * dMin ^ 2 / (4 * β))
    have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
    obtain ⟨T₂, hT₂⟩ := hv_lim η hη_pos
    let T₀ := max tTilde (max T₁ T₂)
    have hacc_lower : ∀ t : ℝ, T₀ ≤ t →
        α * r / 2 ≤ |bandoAcc α β V (xLead t - x t - l) (v t) vStar| := by
      intro t ht
      have ht0 : 0 ≤ t := le_trans htTilde (le_trans (le_max_left _ _) ht)
      have hEt := hT₁ t (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht)
      rw [Real.dist_eq] at hEt
      have hEt_ge : EInf / 2 ≤ E t := by linarith [(abs_le.mp hEt.le).1]
      have hV_sq : r ^ 2 ≤ (V (headway l xLead x t) - vStar) ^ 2 := by
        dsimp [E, lyapunovE] at hEt_ge
        simp only [headway_apply]
        linarith
      have hV_abs : r ≤ |V (headway l xLead x t) - vStar| := by
        nlinarith [sq_abs (V (headway l xLead x t) - vStar),
          abs_nonneg (V (headway l xLead x t) - vStar)]
      have hvt := hT₂ t (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht)
      rw [Real.dist_eq] at hvt
      have hv_lt1 : |v t - vStar| ≤ r / 4 := le_trans hvt.le (min_le_left _ _)
      have hv_lt2 : |v t - vStar| ≤ α * r * dMin ^ 2 / (4 * β) :=
        le_trans hvt.le (min_le_right _ _)
      have hVv_abs : 3 * r / 4 ≤ |V (headway l xLead x t) - v t| := by
        have htri : |V (headway l xLead x t) - vStar| ≤
            |V (headway l xLead x t) - v t| + |v t - vStar| := by
          simpa [sub_add_sub_cancel] using
            abs_add_le (V (headway l xLead x t) - v t) (v t - vStar)
        linarith
      have hht_ge : dMin ≤ xLead t - x t - l := by
        simpa [headway_apply] using hh_ge t ht0
      have hht_pos : 0 < xLead t - x t - l := lt_of_lt_of_le hdMin_pos hht_ge
      have hden_ge : dMin ^ 2 ≤ (xLead t - x t - l) ^ 2 := by nlinarith
      have hβ_term : |β * ((vStar - v t) / (xLead t - x t - l) ^ 2)| ≤ α * r / 4 := by
        rw [abs_mul, abs_of_pos hβ, abs_div, abs_of_pos (sq_pos_of_pos hht_pos), abs_sub_comm]
        have hdiv : |v t - vStar| / (xLead t - x t - l) ^ 2 ≤ |v t - vStar| / dMin ^ 2 :=
          div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hdMin_pos) hden_ge
        calc β * (|v t - vStar| / (xLead t - x t - l) ^ 2)
            ≤ β * (|v t - vStar| / dMin ^ 2) := mul_le_mul_of_nonneg_left hdiv hβ.le
          _ ≤ β * ((α * r * dMin ^ 2 / (4 * β)) / dMin ^ 2) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right hv_lt2 (sq_nonneg _)) hβ.le
          _ = α * r / 4 := by
              have hβ_ne : β ≠ 0 := hβ.ne'
              have hh_ne : dMin ^ 2 ≠ 0 := (sq_pos_of_pos hdMin_pos).ne'
              field_simp
      have hα_term : 3 * α * r / 4 ≤ |α * (V (xLead t - x t - l) - v t)| := by
        rw [abs_mul, abs_of_pos hα, ← headway_apply]
        calc 3 * α * r / 4 = α * (3 * r / 4) := by ring
          _ ≤ α * |V (headway l xLead x t) - v t| := mul_le_mul_of_nonneg_left hVv_abs hα.le
      simp only [bandoAcc_apply]
      have htri2 := abs_add_le
        (α * (V (xLead t - x t - l) - v t) + β * ((vStar - v t) / (xLead t - x t - l) ^ 2))
        (-(β * ((vStar - v t) / (xLead t - x t - l) ^ 2)))
      rw [add_neg_cancel_right, abs_neg] at htri2
      linarith
    let fAcc : ℝ → ℝ := fun t ↦ bandoAcc α β V (xLead t - x t - l) (v t) vStar
    have hfAcc_cont : ContinuousOn fAcc (Ici T₀) := by
      intro t ht
      have ht0 : 0 ≤ t := le_trans htTilde (le_trans (le_max_left _ _) ht)
      have hc_h : ContinuousAt (headway l xLead x) t := (hsol.hasDerivAt_headway ht0).continuousAt
      have hc_v : ContinuousAt v t := (hsol.hasDerivAt_v ht0).continuousAt
      have hc_V : ContinuousAt (fun u ↦ V (headway l xLead x u)) t :=
        (hasDerivAt_OV_headway hsol ht0).continuousAt
      dsimp [fAcc]
      simp only [← headway_apply]
      have hden_ne : headway l xLead x t ^ 2 ≠ 0 :=
        (sq_pos_of_pos (lt_of_lt_of_le hdMin_pos (hh_ge t ht0))).ne'
      fun_prop (disch := assumption)
    have hsame_sign : (∀ t : ℝ, T₀ ≤ t → α * r / 2 ≤ fAcc t) ∨
        (∀ t : ℝ, T₀ ≤ t → fAcc t ≤ -(α * r / 2)) := by
      rcases le_or_gt 0 (fAcc T₀) with h0_nn | h0_neg
      · left
        intro t ht
        by_contra hlt
        push Not at hlt
        have hT0_ge : α * r / 2 ≤ fAcc T₀ := by
          have := hacc_lower T₀ le_rfl
          rw [abs_of_nonneg h0_nn] at this
          exact this
        have ht_le_neg : fAcc t ≤ -(α * r / 2) := by
          have := hacc_lower t ht
          rcases abs_cases (fAcc t) with ⟨hpos, _⟩ | ⟨_, hneg⟩
          · linarith
          · linarith
        have hzero_mem : (0 : ℝ) ∈ Icc (fAcc t) (fAcc T₀) := ⟨by linarith, h0_nn⟩
        obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' ht
          (hfAcc_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr le_rfl))) hzero_mem
        have hc_ge := hacc_lower c hc.1
        dsimp [fAcc] at hfc
        rw [bandoAcc_apply, hfc, abs_zero] at hc_ge
        have hhar_pos : 0 < α * r := mul_pos hα hr_pos
        linarith
      · right
        intro t ht
        by_contra hgt
        push Not at hgt
        have hT0_le : fAcc T₀ ≤ -(α * r / 2) := by
          have := hacc_lower T₀ le_rfl
          rw [abs_of_neg h0_neg] at this
          linarith
        have ht_ge_pos : α * r / 2 ≤ fAcc t := by
          have := hacc_lower t ht
          rcases abs_cases (fAcc t) with ⟨_, hpos⟩ | ⟨hneg, _⟩
          · linarith
          · linarith
        have hzero_mem : (0 : ℝ) ∈ Icc (fAcc T₀) (fAcc t) := ⟨h0_neg.le, by linarith⟩
        obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc ht
          (hfAcc_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr le_rfl))) hzero_mem
        have hc_ge := hacc_lower c hc.1
        dsimp [fAcc] at hfc
        rw [bandoAcc_apply, hfc, abs_zero] at hc_ge
        have hhar_pos : 0 < α * r := mul_pos hα hr_pos
        linarith
    have hT₀0 : 0 ≤ T₀ := le_trans htTilde (le_max_left _ _)
    have hnum_pos : 0 < 4 * V.vMax + 2 := by linarith [V.vMax_pos]
    let tFar := T₀ + (4 * V.vMax + 2) / (α * r)
    have htFar_ge : T₀ ≤ tFar := le_add_of_nonneg_right (div_pos hnum_pos (mul_pos hα hr_pos)).le
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope v fAcc
      (lt_add_of_pos_right T₀ (div_pos hnum_pos (mul_pos hα hr_pos)))
      (fun s hs ↦ (hsol.hasDerivAt_v (le_trans hT₀0 hs.1)).continuousAt.continuousWithinAt)
      (fun s hs ↦ hsol.hasDerivAt_v (le_trans hT₀0 hs.1.le))
    have hdiff : v tFar - v T₀ = fAcc c * (tFar - T₀) :=
      (div_eq_iff (sub_ne_zero.mpr (ne_of_gt
        (lt_add_of_pos_right T₀ (div_pos hnum_pos (mul_pos hα hr_pos)))))).mp hslope.symm
    have hbound_v : |v tFar - v T₀| ≤ 2 * V.vMax := by
      have hv1 := (hvb tFar (le_trans hT₀0 htFar_ge)).1
      have hv2 := (hvb T₀ hT₀0).1
      exact abs_le.mpr ⟨by linarith [hv1.1, hv2.2], by linarith [hv1.2, hv2.1]⟩
    have hstep : tFar - T₀ = (4 * V.vMax + 2) / (α * r) := by dsimp [tFar]; ring
    rcases hsame_sign with hpos | hneg
    · have h1 := hpos c hc.1.le
      have h2 : (α * r / 2) * ((4 * V.vMax + 2) / (α * r)) ≤ v tFar - v T₀ := by
        rw [hdiff, hstep]
        exact mul_le_mul_of_nonneg_right h1 (div_pos hnum_pos (mul_pos hα hr_pos)).le
      have h3 : (α * r / 2) * ((4 * V.vMax + 2) / (α * r)) = 2 * V.vMax + 1 := by
        have hα_ne : α ≠ 0 := hα.ne'
        have hr_ne : r ≠ 0 := hr_pos.ne'
        field_simp
        ring
      linarith [(abs_le.mp hbound_v).2]
    · have h1 := hneg c hc.1.le
      have h2 : v tFar - v T₀ ≤ -(α * r / 2) * ((4 * V.vMax + 2) / (α * r)) := by
        rw [hdiff, hstep]
        exact mul_le_mul_of_nonneg_right h1 (div_pos hnum_pos (mul_pos hα hr_pos)).le
      have h3 : -(α * r / 2) * ((4 * V.vMax + 2) / (α * r)) = -(2 * V.vMax + 1) := by
        have hα_ne : α ≠ 0 := hα.ne'
        have hr_ne : r ≠ 0 := hr_pos.ne'
        field_simp
        ring
      linarith [(abs_le.mp hbound_v).1]
  rw [hEInf_eq_zero] at hE_lim_inf
  have hV_lim : Tendsto (fun t ↦ V (headway l xLead x t)) atTop (𝓝 vStar) := by
    rw [Metric.tendsto_atTop] at hE_lim_inf ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hE_lim_inf (ε ^ 2 / 2) (by positivity)
    refine ⟨N₁, fun t ht ↦ ?_⟩
    have h1 := hN₁ t ht
    dsimp [E, lyapunovE] at h1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    rw [Real.dist_eq]
    simp only [headway_apply]
    nlinarith [sq_abs (V (xLead t - x t - l) - vStar), abs_nonneg (V (xLead t - x t - l) - vStar)]
  exact ⟨hv_lim, tendsto_headway_of_tendsto_OV hdMin_pos hvStar_ioo hh_ge hV_lim, hE_lim_inf⟩

/-! ### Energy function $\mathcal{F}$, Assumption 4.7, and quantitative decay (Theorem 4.9) -/

/-- Combined energy functional $\mathcal{F}(t) = \frac{1}{2}(V(h(t)) - v^*)^2 +
\frac{1}{2}(v(t) - v^*)^2 + \frac{1}{2}(V(h(t)) - v(t))^2$ (Eq. 4.21, `eq:F`). -/
@[expose] noncomputable def lyapunovF (V : OptimalVelocityFn) (vStar l : ℝ)
    (xLead x v : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (V (headway l xLead x t) - vStar) ^ 2 +
  (1 / 2 : ℝ) * (v t - vStar) ^ 2 +
  (1 / 2 : ℝ) * (V (headway l xLead x t) - v t) ^ 2

lemma lyapunovF_def (V : OptimalVelocityFn) (vStar l : ℝ)
    (xLead x v : ℝ → ℝ) (t : ℝ) :
    lyapunovF V vStar l xLead x v t =
      (1 / 2 : ℝ) * (V (headway l xLead x t) - vStar) ^ 2 +
      (1 / 2 : ℝ) * (v t - vStar) ^ 2 +
      (1 / 2 : ℝ) * (V (headway l xLead x t) - v t) ^ 2 := rfl

/-- Assumption 4.7 (`assump_2`, Eq. 4.22):
$\max\{V'(h), \beta / h^2\} < \alpha < \frac{1}{2} V'(h) + \frac{\beta}{h^2}$
for all $h \in [h_{\min}, h_{\max}]$. -/
@[expose] def SatisfiesAlphaAssump (V : OptimalVelocityFn) (α β hMinVal hMaxVal : ℝ) : Prop :=
  ∀ h ∈ Icc hMinVal hMaxVal,
    max (V.derivFun h) (β / h ^ 2) < α ∧ α < V.derivFun h / 2 + β / h ^ 2

/-- Nonemptiness and positive length $\frac{1}{2} V'(h) > 0$ of the admissible $\alpha$-interval
$(\beta / h^2, \frac{1}{2} V'(h) + \frac{\beta}{h^2})$ at every $h \ge 0$ (Remark 4.8). -/
lemma alphaInterval_length_pos (V : OptimalVelocityFn) (β : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    0 < (V.derivFun h / 2 + β / h ^ 2) - β / h ^ 2 ∧
    (Ioo (β / h ^ 2) (V.derivFun h / 2 + β / h ^ 2)).Nonempty := by
  have hlen : (V.derivFun h / 2 + β / h ^ 2) - β / h ^ 2 = V.derivFun h / 2 := by ring
  have hpos : 0 < V.derivFun h / 2 := half_pos (V.deriv_pos hh)
  refine ⟨by linarith, ⟨β / h ^ 2 + V.derivFun h / 4, ?_, ?_⟩⟩ <;> linarith

lemma lyapunovF_hasDerivAt_forced
    {α β l vStar xLead₀ x₀ v₀ : ℝ} {V : OptimalVelocityFn} {vLead xLead x v : ℝ → ℝ}
    (hsol : IsTwoVehicleSol α β l V vLead xLead₀ x₀ v₀ xLead x v)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (lyapunovF V vStar l xLead x v)
      (-V.derivFun (headway l xLead x t) * (V (headway l xLead x t) - vStar) ^ 2 -
        (β / headway l xLead x t ^ 2) * (vStar - v t) ^ 2 -
        α * (V (headway l xLead x t) - v t) ^ 2 +
        V.derivFun (headway l xLead x t) *
          (V (headway l xLead x t) - vStar) * (V (headway l xLead x t) - v t) +
        (α - V.derivFun (headway l xLead x t) + β / headway l xLead x t ^ 2) *
          (V (headway l xLead x t) - v t) * (v t - vStar) +
        ((2 * V (headway l xLead x t) - vStar - v t) * V.derivFun (headway l xLead x t) +
          (β / headway l xLead x t ^ 2) * (2 * v t - vStar - V (headway l xLead x t))) *
          (vLead t - vStar)) t := by
  have hd_OV := hasDerivAt_OV_headway hsol ht
  have hd_v := hsol.hasDerivAt_v ht
  have hd1 := ((hd_OV.sub_const vStar).pow 2).const_mul (1 / 2 : ℝ)
  have hd2 := ((hd_v.sub_const vStar).pow 2).const_mul (1 / 2 : ℝ)
  have hd3 := ((hd_OV.sub hd_v).pow 2).const_mul (1 / 2 : ℝ)
  have hsum := (hd1.add hd2).add hd3
  simp only [bandoAcc_apply, ← headway_apply, Pi.sub_apply,
    Nat.cast_ofNat, Nat.reduceSub, pow_one] at hsum
  have h_alg :
      (1 / 2 : ℝ) * (2 * (V (headway l xLead x t) - vStar) *
        (V.derivFun (headway l xLead x t) * (vLead t - v t))) +
      (1 / 2 : ℝ) * (2 * (v t - vStar) *
        (α * (V (headway l xLead x t) - v t) +
          β * ((vLead t - v t) / headway l xLead x t ^ 2))) +
      (1 / 2 : ℝ) * (2 * (V (headway l xLead x t) - v t) *
        (V.derivFun (headway l xLead x t) * (vLead t - v t) -
          (α * (V (headway l xLead x t) - v t) +
            β * ((vLead t - v t) / headway l xLead x t ^ 2)))) =
      -V.derivFun (headway l xLead x t) * (V (headway l xLead x t) - vStar) ^ 2 -
        (β / headway l xLead x t ^ 2) * (vStar - v t) ^ 2 -
        α * (V (headway l xLead x t) - v t) ^ 2 +
        V.derivFun (headway l xLead x t) *
          (V (headway l xLead x t) - vStar) * (V (headway l xLead x t) - v t) +
        (α - V.derivFun (headway l xLead x t) + β / headway l xLead x t ^ 2) *
          (V (headway l xLead x t) - v t) * (v t - vStar) +
        ((2 * V (headway l xLead x t) - vStar - v t) * V.derivFun (headway l xLead x t) +
          (β / headway l xLead x t ^ 2) * (2 * v t - vStar - V (headway l xLead x t))) *
          (vLead t - vStar) := by ring
  rw [h_alg] at hsum
  exact hsum

lemma lyapunovF_quad_bound
    {α β vStar h Vh vVal dV : ℝ}
    (hβ : 0 < β) (hh : 0 < h)
    (halpha : max dV (β / h ^ 2) < α ∧ α < dV / 2 + β / h ^ 2) :
    -dV * (Vh - vStar) ^ 2 - (β / h ^ 2) * (vStar - vVal) ^ 2 - α * (Vh - vVal) ^ 2 +
      dV * (Vh - vStar) * (Vh - vVal) +
      (α - dV + β / h ^ 2) * (Vh - vVal) * (vVal - vStar) ≤
    -(α - β / h ^ 2) *
      ((1 / 2 : ℝ) * (Vh - vStar) ^ 2 + (1 / 2 : ℝ) * (vVal - vStar) ^ 2 +
        (1 / 2 : ℝ) * (Vh - vVal) ^ 2) := by
  have hdV_lt_α : dV < α := lt_of_le_of_lt (le_max_left _ _) halpha.1
  have hr_lt_α : β / h ^ 2 < α := lt_of_le_of_lt (le_max_right _ _) halpha.1
  have hr_pos : 0 < β / h ^ 2 := div_pos hβ (sq_pos_of_pos hh)
  have hdV_pos : 0 < dV := by linarith [halpha.2]
  have hmid_pos : 0 < α - dV + β / h ^ 2 := by linarith
  have ham1 : dV * (Vh - vStar) * (Vh - vVal) ≤
      dV * ((Vh - vStar) ^ 2 / 2) + dV * ((Vh - vVal) ^ 2 / 2) := by
    have hsq : 0 ≤ dV * ((Vh - vStar) - (Vh - vVal)) ^ 2 :=
      mul_nonneg hdV_pos.le (sq_nonneg _)
    linarith
  have ham2 : (α - dV + β / h ^ 2) * (Vh - vVal) * (vVal - vStar) ≤
      (α - dV + β / h ^ 2) * ((Vh - vVal) ^ 2 / 2) +
      (α - dV + β / h ^ 2) * ((vVal - vStar) ^ 2 / 2) := by
    have hsq : 0 ≤ (α - dV + β / h ^ 2) * ((Vh - vVal) - (vVal - vStar)) ^ 2 :=
      mul_nonneg hmid_pos.le (sq_nonneg _)
    linarith
  have hc1 : -dV ≤ -(α - β / h ^ 2) := by linarith [halpha.2]
  have hc2 : -(2 * (β / h ^ 2)) + (α - dV + β / h ^ 2) ≤ -(α - β / h ^ 2) := by linarith [halpha.2]
  have hc3 : -2 * α + dV + (α - dV + β / h ^ 2) ≤ -(α - β / h ^ 2) := by linarith
  nlinarith [sq_nonneg (Vh - vStar), sq_nonneg (vVal - vStar), sq_nonneg (Vh - vVal)]

/-- Quantitative exponential convergence of the follower's velocity and space headway to
equilibrium under Assumptions 4.2 and 4.7 via the energy functional $\mathcal{F}(t)$
(Theorem 4.9, `thm: main2`, Eqs. 4.23–4.24). -/
theorem twoVehicle_quantitative_exp_decay
    {α β l vStar xLead₀ x₀ v₀ : ℝ} {V : OptimalVelocityFn} {xLead x v : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β)
    (hvStar_ioo : vStar ∈ Ioo (V 0) V.vMax)
    (hv₀_icc : v₀ ∈ Icc 0 V.vMax)
    (hh₀_pos : 0 < xLead₀ - x₀ - l)
    (hsol : IsTwoVehicleSol α β l V (fun _ ↦ vStar) xLead₀ x₀ v₀ xLead x v)
    (hbeta : SatisfiesBetaAssump V β
      (min (hMin α β V.vMax (xLead₀ - x₀ - l) (V.invVel vStar))
        (quadMinHeadway α β V.vMax (V.invVel vStar)))
      (max (hMax α β vStar (xLead₀ - x₀ - l) (V.invVel vStar))
        (quadMaxHeadway α β vStar (V.invVel vStar))))
    (halpha : SatisfiesAlphaAssump V α β
      (min (hMin α β V.vMax (xLead₀ - x₀ - l) (V.invVel vStar))
        (quadMinHeadway α β V.vMax (V.invVel vStar)))
      (max (hMax α β vStar (xLead₀ - x₀ - l) (V.invVel vStar))
        (quadMaxHeadway α β vStar (V.invVel vStar)))) :
    let dMinVal := min (hMin α β V.vMax (xLead₀ - x₀ - l) (V.invVel vStar))
      (quadMinHeadway α β V.vMax (V.invVel vStar))
    0 < α - β / dMinVal ^ 2 ∧
    (∀ t : ℝ, 0 ≤ t →
      lyapunovF V vStar l xLead x v t ≤
        lyapunovF V vStar l xLead x v 0 * Real.exp (-(α - β / dMinVal ^ 2) * t)) ∧
    (∀ t : ℝ, 0 ≤ t →
      |v t - vStar| ≤
        (|V (xLead₀ - x₀ - l) - vStar| + |v₀ - vStar| + |V (xLead₀ - x₀ - l) - v₀|) *
          Real.exp (-((1 / 2 : ℝ) * (α - β / dMinVal ^ 2)) * t)) ∧
    (∀ t : ℝ, 0 ≤ t →
      |headway l xLead x t - V.invVel vStar| ≤
        2 * (|V (xLead₀ - x₀ - l) - vStar| + |v₀ - vStar| + |V (xLead₀ - x₀ - l) - v₀|) /
          (α - β / dMinVal ^ 2) *
          Real.exp (-((1 / 2 : ℝ) * (α - β / dMinVal ^ 2)) * t)) := by
  intro dMinVal
  have hvLead_icc : ∀ t : ℝ, 0 ≤ t → (fun _ : ℝ ↦ vStar) t ∈ Icc vStar V.vMax :=
    fun _ _ ↦ ⟨le_rfl, hvStar_ioo.2.le⟩
  obtain ⟨dMin, hdMin_pos, hdMin_eq, _, hh_ge⟩ :=
    twoVehicle_headway_ge_hMin hα hβ hvStar_ioo.1 hvStar_ioo.2 hvLead_icc hv₀_icc hh₀_pos hsol
  obtain ⟨dMax, hdMax_pos, hdMax_eq, _, hh_le⟩ :=
    twoVehicle_headway_le_hMax hα hβ hvStar_ioo.1 le_rfl hvStar_ioo.2
      (fun _ _ ↦ ⟨le_rfl, le_rfl⟩) hh₀_pos hsol
  have hdMin_le_dMax : dMin ≤ dMax := le_trans (hh_ge 0 le_rfl) (hh_le 0 le_rfl)
  set hMaxVal := max (hMax α β vStar (xLead₀ - x₀ - l) (V.invVel vStar))
    (quadMaxHeadway α β vStar (V.invVel vStar))
  rw [hdMax_eq] at hh_le hdMin_le_dMax
  have halpha_d : SatisfiesAlphaAssump V α β dMin hMaxVal := by
    rw [hdMin_eq]
    exact halpha
  have hdMinVal_le_hMax : dMinVal ≤ hMaxVal := by
    dsimp [dMinVal]
    rw [← hdMin_eq]
    exact hdMin_le_dMax
  have hdMinVal_pos : 0 < dMinVal := by
    dsimp [dMinVal]
    rw [← hdMin_eq]
    exact hdMin_pos
  have hdMinVal_mem : dMinVal ∈ Icc dMinVal hMaxVal := ⟨le_rfl, hdMinVal_le_hMax⟩
  have hrate_pos : 0 < α - β / dMinVal ^ 2 :=
    sub_pos.mpr (lt_of_le_of_lt (le_max_right _ _) (halpha dMinVal hdMinVal_mem).1)
  have hF_decay : ∀ t : ℝ, 0 ≤ t →
      lyapunovF V vStar l xLead x v t ≤
        lyapunovF V vStar l xLead x v 0 * Real.exp (-(α - β / dMinVal ^ 2) * t) := by
    intro t ht
    have hgr := scalar_gronwall_exp (K := α - β / dMinVal ^ 2)
      (fun s hs ↦ (lyapunovF_hasDerivAt_forced (vStar := vStar) hsol hs).continuousAt)
      (fun s hs ↦ lyapunovF_hasDerivAt_forced (vStar := vStar) hsol hs)
      (fun s hs ↦ ?_) ht
    · simpa [sub_zero] using hgr
    have hhs_mem : headway l xLead x s ∈ Icc dMin hMaxVal := ⟨hh_ge s hs, hh_le s hs⟩
    have hhs_pos : 0 < headway l xLead x s := lt_of_lt_of_le hdMin_pos (hh_ge s hs)
    have hq := lyapunovF_quad_bound (vStar := vStar) (Vh := V (headway l xLead x s)) (vVal := v s)
      hβ hhs_pos (halpha_d _ hhs_mem)
    have hF_nn : 0 ≤ lyapunovF V vStar l xLead x v s := by
      dsimp [lyapunovF]
      positivity
    have hden_ge : dMinVal ^ 2 ≤ headway l xLead x s ^ 2 := by
      dsimp [dMinVal]
      rw [← hdMin_eq]
      have h1 : dMin ≤ headway l xLead x s := hh_ge s hs
      simp only [headway_apply] at h1
      nlinarith [hdMin_pos]
    have hdiv_le : β / headway l xLead x s ^ 2 ≤ β / dMinVal ^ 2 :=
      div_le_div_of_nonneg_left hβ.le (sq_pos_of_pos hdMinVal_pos) hden_ge
    have hrate_le : -(α - β / headway l xLead x s ^ 2) ≤ -(α - β / dMinVal ^ 2) := by linarith
    have hlast : -(α - β / headway l xLead x s ^ 2) * lyapunovF V vStar l xLead x v s ≤
        -(α - β / dMinVal ^ 2) * lyapunovF V vStar l xLead x v s :=
      mul_le_mul_of_nonneg_right hrate_le hF_nn
    simp only [headway_apply] at hq hlast
    dsimp [lyapunovF] at hq hlast ⊢
    linarith
  let C₀ := |V (xLead₀ - x₀ - l) - vStar| + |v₀ - vStar| + |V (xLead₀ - x₀ - l) - v₀|
  have hC₀_nonneg : 0 ≤ C₀ := by positivity
  have hF0_le : lyapunovF V vStar l xLead x v 0 ≤ (1 / 2 : ℝ) * C₀ ^ 2 := by
    have hh0_eq : xLead 0 - x 0 - l = xLead₀ - x₀ - l := by
      rw [hsol.xLead_zero, hsol.x_zero]
    dsimp [lyapunovF, C₀]
    rw [hh0_eq, hsol.v_zero]
    nlinarith [sq_abs (V (xLead₀ - x₀ - l) - vStar), sq_abs (v₀ - vStar),
      sq_abs (V (xLead₀ - x₀ - l) - v₀), abs_nonneg (V (xLead₀ - x₀ - l) - vStar),
      abs_nonneg (v₀ - vStar), abs_nonneg (V (xLead₀ - x₀ - l) - v₀)]
  set γ := (1 / 2 : ℝ) * (α - β / dMinVal ^ 2)
  have hγ_pos : 0 < γ := mul_pos (by norm_num) hrate_pos
  have hv_decay : ∀ t : ℝ, 0 ≤ t → |v t - vStar| ≤ C₀ * Real.exp (-γ * t) := by
    intro t ht
    have h1 : (1 / 2 : ℝ) * (v t - vStar) ^ 2 ≤ lyapunovF V vStar l xLead x v t := by
      dsimp [lyapunovF]
      nlinarith [sq_nonneg (V (headway l xLead x t) - vStar),
        sq_nonneg (V (headway l xLead x t) - v t)]
    have hexp_sq : Real.exp (-(α - β / dMinVal ^ 2) * t) = Real.exp (-γ * t) ^ 2 := by
      rw [sq (Real.exp (-γ * t)), ← Real.exp_add]
      congr 1
      dsimp [γ]
      ring
    have h2 : (v t - vStar) ^ 2 ≤ (C₀ * Real.exp (-γ * t)) ^ 2 := by
      have hF := hF_decay t ht
      rw [hexp_sq] at hF
      have hexp_nn : 0 ≤ Real.exp (-γ * t) ^ 2 := sq_nonneg _
      nlinarith
    have hrhs_nn : 0 ≤ C₀ * Real.exp (-γ * t) := mul_nonneg hC₀_nonneg (Real.exp_pos _).le
    nlinarith [sq_abs (v t - vStar), abs_nonneg (v t - vStar)]
  obtain ⟨_, hh_lim, _⟩ :=
    twoVehicle_tendsto_equilibrium_of_lyapunovE hα hβ hvStar_ioo hv₀_icc hh₀_pos hsol hbeta
  have hh_decay : ∀ t : ℝ, 0 ≤ t →
      |headway l xLead x t - V.invVel vStar| ≤
        2 * C₀ / (α - β / dMinVal ^ 2) * Real.exp (-γ * t) := by
    intro t ht
    have h_int_bound : ∀ T : ℝ, t ≤ T →
        |headway l xLead x T - headway l xLead x t| ≤
          2 * C₀ / (α - β / dMinVal ^ 2) * Real.exp (-γ * t) := by
      intro T htT
      have hcont_h' : ContinuousOn (fun s ↦ vStar - v s) (Icc t T) :=
        fun s hs ↦ (continuousAt_const.sub
          (hsol.hasDerivAt_v (le_trans ht hs.1)).continuousAt).continuousWithinAt
      have hint_h' : IntervalIntegrable (fun s ↦ vStar - v s) volume t T := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le htT]
        exact hcont_h'.integrableOn_Icc
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ hsol.hasDerivAt_headway
          (le_trans ht (by rw [uIcc_of_le htT] at hs; exact hs.1))) hint_h'
      have habs_int : |∫ s in t..T, (vStar - v s)| ≤ ∫ s in t..T, |v s - vStar| := by
        simpa [abs_sub_comm] using
          intervalIntegral.abs_integral_le_integral_abs (f := fun s ↦ vStar - v s) htT
      have hexp_deriv : ∀ s ∈ uIcc t T,
          HasDerivAt (fun u ↦ -(C₀ / γ) * Real.exp (-γ * u)) (C₀ * Real.exp (-γ * s)) s := by
        intro s _
        have hd1 : HasDerivAt (fun u ↦ -γ * u) (-γ) s := by
          simpa using (hasDerivAt_id s).const_mul (-γ)
        have hd2 := ((Real.hasDerivAt_exp _).comp s hd1).const_mul (-(C₀ / γ))
        have hγ_ne : γ ≠ 0 := hγ_pos.ne'
        have h_eq : -(C₀ / γ) * (Real.exp (-γ * s) * -γ) = C₀ * Real.exp (-γ * s) := by field_simp
        rw [h_eq] at hd2
        exact hd2
      have hexp_cont : ContinuousOn (fun s ↦ C₀ * Real.exp (-γ * s)) (Icc t T) := by fun_prop
      have hint_exp : IntervalIntegrable (fun s ↦ C₀ * Real.exp (-γ * s)) volume t T := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le htT]
        exact hexp_cont.integrableOn_Icc
      have hint_mono := intervalIntegral.integral_mono_on htT
        (ContinuousOn.intervalIntegrable fun s hs ↦
          ((hsol.hasDerivAt_v
            (le_trans ht (by rw [uIcc_of_le htT] at hs; exact hs.1))).continuousAt.sub
            continuousAt_const).abs.continuousWithinAt)
        hint_exp
        (fun s hs ↦ hv_decay s (le_trans ht hs.1))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hexp_deriv hint_exp] at hint_mono
      have hexpT_nn : 0 ≤ (C₀ / γ) * Real.exp (-γ * T) :=
        mul_nonneg (div_nonneg hC₀_nonneg hγ_pos.le) (Real.exp_pos _).le
      have hcoeff : C₀ / γ = 2 * C₀ / (α - β / dMinVal ^ 2) := by
        dsimp [γ]
        have hne : α - β / dMinVal ^ 2 ≠ 0 := hrate_pos.ne'
        field_simp
      dsimp only [Pi.sub_apply] at hint_mono
      rw [← hftc, ← hcoeff]
      linarith
    have htend : Tendsto (fun T ↦ |headway l xLead x T - headway l xLead x t|)
        atTop (𝓝 |V.invVel vStar - headway l xLead x t|) :=
      (hh_lim.sub tendsto_const_nhds).abs
    have hle_lim : |V.invVel vStar - headway l xLead x t| ≤
        2 * C₀ / (α - β / dMinVal ^ 2) * Real.exp (-γ * t) :=
      le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨t, fun T htT ↦ h_int_bound T htT⟩)
    rwa [abs_sub_comm] at hle_lim
  exact ⟨hrate_pos, hF_decay, hv_decay, hh_decay⟩


end Papers.arxiv_2603_00300
