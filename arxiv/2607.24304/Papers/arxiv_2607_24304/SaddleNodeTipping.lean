module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayantari Ghosh, Saumik Bhattacharya,
   Partha Pratim Chakrabarti, "Teacher Knows It Best: Spontaneous Symmetry Breaking and Tipping
   Points in Networked Langevin Dynamics AI Sycophancy", arXiv:2607.24304 (v1),
   https://arxiv.org/abs/2607.24304v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Bifurcation.Basic
public import Papers.arxiv_2607_24304.SaddleNodeCritical
import PaperLib.Analysis.SpecialFunctions.Arcosh

/-!
# Closed-Form Critical Tipping Time and Universal Resilience Collapse

This module formalizes Section 2.4 (*Analytical Derivation of the Critical Tipping Point (`t_c`)*)
and the baseline trapping, driving-velocity scaling, and universal resilience-constant collapse of
Section 3 in Sayantari Ghosh, Saumik Bhattacharya, and Partha Pratim Chakrabarti, *"Teacher Knows
It Best: Spontaneous Symmetry Breaking and Tipping Points in Networked Langevin Dynamics AI
Sycophancy"* (`arXiv:2607.24304v1`).

## Main declarations

* `Papers.arxiv_2607_24304.criticalTippingTime`, `saddleNode_iff_criticalState_and_time`:
  closed-form deterministic critical tipping time `t_c(ω, v)` and exact characterization of the
  upper-branch saddle-node bifurcation `(m_R*(ω), t_c(ω, v))`.
* `Papers.arxiv_2607_24304.exists_unstable_and_stable_equilibria_before_tipping`,
  `unique_equilibrium_at_criticalTippingTime`,
  `macroscopicDrift_neg_after_criticalTippingTime`,
  `baseline_zero_weight_equilibrium`, `isBifurcationPoint_centered_macroscopicDrift`: pre-, at-,
  and post-tipping equilibrium collision and annihilation, baseline `ω = 0` delusional trapping,
  and bridge to `Bifurcation.IsBifurcationPoint`.
* `Papers.arxiv_2607_24304.strictAntiOn_criticalTippingTime_velocity`,
  `criticalTippingTime_strictAnti_bias`, `masterTippingCurve`,
  `criticalTippingTime_eq_masterTippingCurve`: velocity and intrinsic-bias monotonicity of `t_c`
  and universal master-curve collapse in terms of `C`.

## Source correspondence

* Nonlinear hyperbolic bracket simplification and
  closed-form critical tipping time: `main.tex` L576–608.
* Baseline `ω = 0` delusional trapping vs. hub-driven tipping and velocity dependence:
  `main.tex` L46, L507–509, L707.
* Universal master-curve collapse in terms of `C`: `main.tex` L541, L709, L715.

## Formalization Notes

None in the sections formalized by this module.
-/

public section

namespace Papers.arxiv_2607_24304

open Real Set Filter
open scoped Topology

/-! ### Closed-Form Critical Tipping Time and Saddle-Node Bifurcation Regimes -/

section CriticalTippingTime

/-- Evaluation of the nonlinear hyperbolic drift bracket at `m_R*(ω)` for `1 ≤ C(ω)`:
`(r₂ + r₁) sinh(m_R*) + (r₂ - r₁) cosh(m_R*) = 2 √(r₁ r₂) √(C(ω)² - 1)`. -/
theorem nonlinear_bracket_at_criticalState {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {a J kAvg ω : ℝ} (hC : 1 ≤ resilienceConst a J kAvg r₁ r₂ ω) :
    (r₂ + r₁) * Real.sinh (criticalState a J kAvg r₁ r₂ ω) +
      (r₂ - r₁) * Real.cosh (criticalState a J kAvg r₁ r₂ ω) =
      2 * √(r₁ * r₂) * √(resilienceConst a J kAvg r₁ r₂ ω ^ 2 - 1) := by
  rw [phase_shift_sinh_identity hr₁ hr₂, criticalState_def, sub_add_cancel,
    Real.sinh_arcosh hC]

/-- Exact closed-form deterministic critical tipping time:
`t_c(ω, v) = (2 √(r₁ r₂) / (J ⟨k⟩ ω v)) [C arcosh(C) - C ln(√(r₂ / r₁)) - √(C² - 1)]`
`- (k_s μ + (r₂ - r₁)) / (J ⟨k⟩ ω v) + H_A(0) / v`. -/
noncomputable def criticalTippingTime
    (a k_s μ r₁ r₂ J kAvg H_A0 ω v : ℝ) : ℝ :=
  let C := resilienceConst a J kAvg r₁ r₂ ω
  (2 * √(r₁ * r₂)) / (J * kAvg * ω * v) *
    (C * Real.arcosh C - C * Real.log (√(r₂ / r₁)) - √(C ^ 2 - 1)) -
    (k_s * μ + (r₂ - r₁)) / (J * kAvg * ω * v) + H_A0 / v

lemma criticalTippingTime_def (a k_s μ r₁ r₂ J kAvg H_A0 ω v : ℝ) :
    criticalTippingTime a k_s μ r₁ r₂ J kAvg H_A0 ω v =
      (2 * √(r₁ * r₂)) / (J * kAvg * ω * v) *
        (resilienceConst a J kAvg r₁ r₂ ω * Real.arcosh (resilienceConst a J kAvg r₁ r₂ ω) -
          resilienceConst a J kAvg r₁ r₂ ω * Real.log (√(r₂ / r₁)) -
          √(resilienceConst a J kAvg r₁ r₂ ω ^ 2 - 1)) -
        (k_s * μ + (r₂ - r₁)) / (J * kAvg * ω * v) + H_A0 / v := by rfl

/-- Symmetric-rate specialization `r₁ = r₂ = r > 0` of `criticalTippingTime`, eliminating the
asymmetry terms `ln(√(r₂ / r₁))` and `r₂ - r₁`. -/
theorem criticalTippingTime_same_rates {r : ℝ} (hr : 0 < r)
    (a k_s μ J kAvg H_A0 ω v : ℝ) :
    criticalTippingTime a k_s μ r r J kAvg H_A0 ω v =
      (2 * r) / (J * kAvg * ω * v) *
        (resilienceConst a J kAvg r r ω * Real.arcosh (resilienceConst a J kAvg r r ω) -
          √(resilienceConst a J kAvg r r ω ^ 2 - 1)) -
        (k_s * μ) / (J * kAvg * ω * v) + H_A0 / v := by
  rw [criticalTippingTime_def, Real.sqrt_mul_self hr.le, div_self hr.ne', Real.sqrt_one,
    Real.log_one]
  ring

/-- Value of `macroscopicDrift` at `criticalState` at any time `t`:
`F(m_R*(ω), t) = J ⟨k⟩ ω v (t_c(ω, v) - t)`. -/
theorem macroscopicDrift_at_criticalState {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {a J kAvg ω v : ℝ} (hJω : J * kAvg * ω ≠ 0) (hv : v ≠ 0)
    (hC : 1 ≤ resilienceConst a J kAvg r₁ r₂ ω) (k_s μ H_A0 t : ℝ) :
    macroscopicDrift a k_s μ r₁ r₂ J kAvg ω H_A0 v
      (criticalState a J kAvg r₁ r₂ ω) t =
      J * kAvg * ω * v * (criticalTippingTime a k_s μ r₁ r₂ J kAvg H_A0 ω v - t) := by
  rw [macroscopicDrift_def, criticalTippingTime_def]
  have hbr := nonlinear_bracket_at_criticalState hr₁ hr₂ hC
  have hbr' : (r₂ - r₁) * Real.cosh (criticalState a J kAvg r₁ r₂ ω) +
      (r₁ + r₂) * Real.sinh (criticalState a J kAvg r₁ r₂ ω) =
      2 * √(r₁ * r₂) * √(resilienceConst a J kAvg r₁ r₂ ω ^ 2 - 1) := by linarith
  have ha : a - J * kAvg * ω = 2 * √(r₁ * r₂) * resilienceConst a J kAvg r₁ r₂ ω := by
    rw [resilienceConst_def]
    have hden : 2 * √(r₁ * r₂) ≠ 0 := by positivity
    field_simp [hden]
  have hm : criticalState a J kAvg r₁ r₂ ω =
      Real.arcosh (resilienceConst a J kAvg r₁ r₂ ω) - Real.log (√(r₂ / r₁)) := by
    rw [criticalState_def, phaseShift_eq_log_sqrt hr₁ hr₂]
  rw [hbr', ha, hm]
  rcases mul_ne_zero_iff.mp hJω with ⟨hJk_ne, hω_ne⟩
  rcases mul_ne_zero_iff.mp hJk_ne with ⟨hJ_ne, hk_ne⟩
  field_simp [hJ_ne, hk_ne, hω_ne, hv]
  ring

/-- Exact closed-form saddle-node characterization: for `r₁, r₂ > 0`, `J ⟨k⟩ ω ≠ 0`, `v ≠ 0`,
and `1 ≤ C(ω)`, a state-time pair `(m, t)` satisfies the equilibrium condition `F(m, t) = 0`, the
loss-of-stability condition `∂F / ∂m_R(m, t) = 0`, and the upper-branch concavity condition
`∂²F / ∂m_R²(m, t) ≤ 0` if and only if `(m, t) = (m_R*(ω), t_c(ω, v))`. -/
theorem saddleNode_iff_criticalState_and_time {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {a J kAvg ω v : ℝ} (hJω : J * kAvg * ω ≠ 0) (hv : v ≠ 0)
    (hC : 1 ≤ resilienceConst a J kAvg r₁ r₂ ω) (k_s μ H_A0 m t : ℝ) :
    (macroscopicDrift a k_s μ r₁ r₂ J kAvg ω H_A0 v m t = 0 ∧
      deriv (fun x ↦ macroscopicDrift a k_s μ r₁ r₂ J kAvg ω H_A0 v x t) m = 0 ∧
      deriv (deriv (fun x ↦ macroscopicDrift a k_s μ r₁ r₂ J kAvg ω H_A0 v x t)) m ≤ 0) ↔
      m = criticalState a J kAvg r₁ r₂ ω ∧
        t = criticalTippingTime a k_s μ r₁ r₂ J kAvg H_A0 ω v := by
  constructor
  · rintro ⟨hF, hd1, hd2⟩
    have hm : m = criticalState a J kAvg r₁ r₂ ω :=
      (deriv_eq_zero_and_second_deriv_nonpos_iff hr₁ hr₂ hC k_s μ H_A0 v m t).mp ⟨hd1, hd2⟩
    subst hm
    rw [macroscopicDrift_at_criticalState hr₁ hr₂ hJω hv hC] at hF
    have hsub : criticalTippingTime a k_s μ r₁ r₂ J kAvg H_A0 ω v - t = 0 :=
      (mul_eq_zero.mp hF).resolve_left (mul_ne_zero hJω hv)
    exact ⟨rfl, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, (deriv_eq_zero_and_second_deriv_nonpos_iff hr₁ hr₂ hC k_s μ H_A0 v _ _).mpr rfl⟩
    rw [macroscopicDrift_at_criticalState hr₁ hr₂ hJω hv hC, sub_self, mul_zero]

/-- On `[conjugateCriticalState, criticalState]`, `F(·, t)` strictly increases when `1 < C(ω)`. -/
theorem strictMonoOn_macroscopicDrift_between_criticals {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {a J kAvg ω : ℝ} (hC : 1 < resilienceConst a J kAvg r₁ r₂ ω)
    (k_s μ H_A0 v t : ℝ) :
    StrictMonoOn (fun x ↦ macroscopicDrift a k_s μ r₁ r₂ J kAvg ω H_A0 v x t)
      (Icc (conjugateCriticalState a J kAvg r₁ r₂ ω) (criticalState a J kAvg r₁ r₂ ω)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (continuous_macroscopicDrift_state a k_s μ r₁ r₂ J kAvg ω H_A0 v t).continuousOn
  intro x hx
  rw [interior_Icc, mem_Ioo] at hx
  rw [deriv_macroscopicDrift_state_eq_phase_shifted hr₁ hr₂]
  have hpos : 0 < 2 * √(r₁ * r₂) := by positivity
  have habs : |x + phaseShift r₁ r₂| < Real.arcosh (resilienceConst a J kAvg r₁ r₂ ω) := by
    rw [abs_lt]
    exact ⟨by linarith [hx.1, conjugateCriticalState_def a J kAvg r₁ r₂ ω],
      by linarith [hx.2, criticalState_def a J kAvg r₁ r₂ ω]⟩
  have hcosh_lt : Real.cosh (x + phaseShift r₁ r₂) < resilienceConst a J kAvg r₁ r₂ ω := by
    have hmono := Real.strictMonoOn_cosh_Ici (a := |x + phaseShift r₁ r₂|)
      (b := Real.arcosh (resilienceConst a J kAvg r₁ r₂ ω))
      (abs_nonneg _) (Real.arcosh_nonneg hC.le) habs
    simpa [Real.cosh_abs, Real.cosh_arcosh hC.le] using hmono
  exact mul_pos hpos (sub_pos.mpr hcosh_lt)

/-- On `[criticalState, ∞)`, `F(·, t)` is strictly decreasing when `1 ≤ C(ω)`. -/
theorem strictAntiOn_macroscopicDrift_Ici_criticalState {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {a J kAvg ω : ℝ} (hC : 1 ≤ resilienceConst a J kAvg r₁ r₂ ω)
    (k_s μ H_A0 v t : ℝ) :
    StrictAntiOn (fun x ↦ macroscopicDrift a k_s μ r₁ r₂ J kAvg ω H_A0 v x t)
      (Ici (criticalState a J kAvg r₁ r₂ ω)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
    (continuous_macroscopicDrift_state a k_s μ r₁ r₂ J kAvg ω H_A0 v t).continuousOn
  intro x hx
  rw [interior_Ici, mem_Ioi, criticalState_def] at hx
  rw [deriv_macroscopicDrift_state_eq_phase_shifted hr₁ hr₂]
  have hpos : 0 < 2 * √(r₁ * r₂) := by positivity
  have hlt : Real.arcosh (resilienceConst a J kAvg r₁ r₂ ω) < x + phaseShift r₁ r₂ := by linarith
  have hcosh_gt : resilienceConst a J kAvg r₁ r₂ ω < Real.cosh (x + phaseShift r₁ r₂) := by
    have hmono := Real.strictMonoOn_cosh_Ici
      (a := Real.arcosh (resilienceConst a J kAvg r₁ r₂ ω))
      (b := x + phaseShift r₁ r₂)
      (Real.arcosh_nonneg hC)
      (lt_of_le_of_lt (Real.arcosh_nonneg hC) hlt).le hlt
    simpa [Real.cosh_arcosh hC] using hmono
  exact mul_neg_of_pos_of_neg hpos (sub_neg.mpr hcosh_gt)

/-- At `t = t_c(ω, v)`, `criticalState` is the global maximum of `F(·, t_c)` on
`[conjugateCriticalState, ∞)` and its unique equilibrium in that region. -/
theorem unique_equilibrium_at_criticalTippingTime {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {a J kAvg ω v : ℝ} (hJω : J * kAvg * ω ≠ 0) (hv : v ≠ 0)
    (hC : 1 < resilienceConst a J kAvg r₁ r₂ ω) (k_s μ H_A0 : ℝ)
    {m : ℝ} (hm : conjugateCriticalState a J kAvg r₁ r₂ ω ≤ m) :
    macroscopicDrift a k_s μ r₁ r₂ J kAvg ω H_A0 v m
      (criticalTippingTime a k_s μ r₁ r₂ J kAvg H_A0 ω v) = 0 ↔
      m = criticalState a J kAvg r₁ r₂ ω := by
  set t_c := criticalTippingTime a k_s μ r₁ r₂ J kAvg H_A0 ω v
  set m_star := criticalState a J kAvg r₁ r₂ ω
  have hF0 : macroscopicDrift a k_s μ r₁ r₂ J kAvg ω H_A0 v m_star t_c = 0 := by
    rw [macroscopicDrift_at_criticalState hr₁ hr₂ hJω hv hC.le, sub_self, mul_zero]
  constructor
  · intro hFm
    rcases lt_trichotomy m m_star with hlt | rfl | hgt
    · have hltF := strictMonoOn_macroscopicDrift_between_criticals hr₁ hr₂ hC k_s μ H_A0 v t_c
        ⟨hm, hlt.le⟩ ⟨le_trans hm hlt.le, le_rfl⟩ hlt
      linarith
    · rfl
    · have hgtF := strictAntiOn_macroscopicDrift_Ici_criticalState hr₁ hr₂ hC.le k_s μ H_A0 v t_c
        le_rfl hgt.le hgt
      linarith
  · rintro rfl
    exact hF0

/-- Post-tipping annihilation: for every `t > t_c(ω, v)` under positive driving `J ⟨k⟩ ω v > 0`
and `1 < C(ω)`, `F(m, t) < 0` holds across the entire region `[conjugateCriticalState, ∞)`, so no
upper equilibrium survives past `t_c`. -/
theorem macroscopicDrift_neg_after_criticalTippingTime {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {a J kAvg ω v : ℝ} (hdrive : 0 < J * kAvg * ω * v)
    (hC : 1 < resilienceConst a J kAvg r₁ r₂ ω) (k_s μ H_A0 : ℝ)
    {t m : ℝ} (ht : criticalTippingTime a k_s μ r₁ r₂ J kAvg H_A0 ω v < t)
    (hm : conjugateCriticalState a J kAvg r₁ r₂ ω ≤ m) :
    macroscopicDrift a k_s μ r₁ r₂ J kAvg ω H_A0 v m t < 0 := by
  have hJω : J * kAvg * ω ≠ 0 := fun h0 ↦ by simp [h0] at hdrive
  have hv : v ≠ 0 := fun h0 ↦ by simp [h0] at hdrive
  set m_star := criticalState a J kAvg r₁ r₂ ω
  have hF_star : macroscopicDrift a k_s μ r₁ r₂ J kAvg ω H_A0 v m_star t < 0 := by
    rw [macroscopicDrift_at_criticalState hr₁ hr₂ hJω hv hC.le]
    exact mul_neg_of_pos_of_neg hdrive (sub_neg.mpr ht)
  have hle_star : macroscopicDrift a k_s μ r₁ r₂ J kAvg ω H_A0 v m t ≤
      macroscopicDrift a k_s μ r₁ r₂ J kAvg ω H_A0 v m_star t := by
    rcases le_or_gt m m_star with hle | hgt
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · exact (strictMonoOn_macroscopicDrift_between_criticals hr₁ hr₂ hC k_s μ H_A0 v t
          ⟨hm, hlt.le⟩ ⟨le_trans hm hlt.le, le_rfl⟩ hlt).le
    · exact (strictAntiOn_macroscopicDrift_Ici_criticalState hr₁ hr₂ hC.le k_s μ H_A0 v t
        le_rfl hgt.le hgt).le
  exact lt_of_le_of_lt hle_star hF_star

private lemma exists_upper_stable_root_of_pos {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {a k_s μ J kAvg ω H_A0 v t : ℝ} (hC : 1 < resilienceConst a J kAvg r₁ r₂ ω)
    (hf_pos : 0 < macroscopicDrift a k_s μ r₁ r₂ J kAvg ω H_A0 v
      (criticalState a J kAvg r₁ r₂ ω) t) :
    ∃ m_s > criticalState a J kAvg r₁ r₂ ω,
      macroscopicDrift a k_s μ r₁ r₂ J kAvg ω H_A0 v m_s t = 0 ∧
      deriv (fun x ↦ macroscopicDrift a k_s μ r₁ r₂ J kAvg ω H_A0 v x t) m_s < 0 := by
  set C := resilienceConst a J kAvg r₁ r₂ ω
  set m_star := criticalState a J kAvg r₁ r₂ ω
  set f := fun x ↦ macroscopicDrift a k_s μ r₁ r₂ J kAvg ω H_A0 v x t
  have hf_cont : Continuous f :=
    continuous_macroscopicDrift_state a k_s μ r₁ r₂ J kAvg ω H_A0 v t
  set u₁ := Real.arcosh (C + 1)
  have hC_ge1 : (1 : ℝ) ≤ C := hC.le
  have hC1_ge1 : (1 : ℝ) ≤ C + 1 := by linarith
  have hu₁_gt : Real.arcosh C < u₁ :=
    Real.strictMonoOn_arcosh_Ici hC_ge1 hC1_ge1 (by linarith)
  set M₁ := u₁ - phaseShift r₁ r₂
  have hM₁_gt : m_star < M₁ := by
    dsimp [m_star, M₁]; rw [criticalState_def]; linarith
  set M₂ := M₁ + |f M₁| / (2 * √(r₁ * r₂)) + 1
  have hM₂_gt_M₁ : M₁ < M₂ := by
    have : 0 ≤ |f M₁| / (2 * √(r₁ * r₂)) := by positivity
    linarith
  have hM₂_gt : m_star < M₂ := lt_trans hM₁_gt hM₂_gt_M₁
  have hf_M₂_neg : f M₂ < 0 := by
    have hderiv_ub : ∀ x ∈ Icc M₁ M₂, deriv f x ≤ -(2 * √(r₁ * r₂)) := by
      intro x hx
      dsimp [f]
      rw [deriv_macroscopicDrift_state_eq_phase_shifted hr₁ hr₂]
      have hx_ge : u₁ ≤ x + phaseShift r₁ r₂ := by
        have := hx.1; dsimp [M₁] at this; linarith
      have hcosh_ge : C + 1 ≤ Real.cosh (x + phaseShift r₁ r₂) := by
        have h1 : 0 ≤ u₁ := Real.arcosh_nonneg hC1_ge1
        calc C + 1 = Real.cosh u₁ := (Real.cosh_arcosh hC1_ge1).symm
          _ ≤ Real.cosh (x + phaseShift r₁ r₂) := by
              rcases eq_or_lt_of_le hx_ge with heq | hlt
              · rw [heq]
              · exact (Real.strictMonoOn_cosh_Ici h1 (le_trans h1 hx_ge) hlt).le
      have hpos : 0 ≤ 2 * √(r₁ * r₂) := by positivity
      nlinarith
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope f hM₂_gt_M₁
      hf_cont.continuousOn (by
        intro x _
        exact (hasDerivAt_macroscopicDrift_state a k_s μ r₁ r₂ J kAvg ω H_A0 v x t
          ).differentiableAt.differentiableWithinAt)
    have hc_le : deriv f c ≤ -(2 * √(r₁ * r₂)) :=
      hderiv_ub c (Ioo_subset_Icc_self hc_mem)
    have hdiff_pos : 0 < M₂ - M₁ := sub_pos.mpr hM₂_gt_M₁
    have hpos_r : 0 < 2 * √(r₁ * r₂) := by positivity
    have hsub_le : f M₂ - f M₁ ≤ -(2 * √(r₁ * r₂)) * (M₂ - M₁) := by
      have hslope : f M₂ - f M₁ = deriv f c * (M₂ - M₁) :=
        (eq_div_iff hdiff_pos.ne').mp hc_eq |>.symm
      nlinarith
    have hprod_eq : (2 * √(r₁ * r₂)) * (M₂ - M₁) = |f M₁| + 2 * √(r₁ * r₂) := by
      dsimp [M₂]; field_simp [hpos_r.ne']; ring
    have habs_le : f M₁ ≤ |f M₁| := le_abs_self (f M₁)
    nlinarith
  obtain ⟨m_s, hm_s_mem, hm_s_eq⟩ :=
    intermediate_value_Ioo' hM₂_gt.le hf_cont.continuousOn ⟨hf_M₂_neg, hf_pos⟩
  refine ⟨m_s, hm_s_mem.1, hm_s_eq, ?_⟩
  dsimp [f]
  rw [deriv_macroscopicDrift_state_eq_phase_shifted hr₁ hr₂]
  have hpos : 0 < 2 * √(r₁ * r₂) := by positivity
  have hlt : Real.arcosh C < m_s + phaseShift r₁ r₂ := by
    have := hm_s_mem.1; dsimp [m_star] at this; rw [criticalState_def] at this; linarith
  have hcosh_gt : C < Real.cosh (m_s + phaseShift r₁ r₂) := by
    have hmono := Real.strictMonoOn_cosh_Ici (a := Real.arcosh C) (b := m_s + phaseShift r₁ r₂)
      (Real.arcosh_nonneg hC.le) (lt_of_le_of_lt (Real.arcosh_nonneg hC.le) hlt).le hlt
    simpa [Real.cosh_arcosh hC.le] using hmono
  exact mul_neg_of_pos_of_neg hpos (sub_neg.mpr hcosh_gt)

/-- Pre-tipping bistability on the upper branch: for every `t < t_c(ω, v)` within the saddle-node
barrier height `J ⟨k⟩ ω v (t_c - t) < 4 √(r₁ r₂) (C arcosh(C) - √(C² - 1))`, `F(·, t)` possesses
both a linearly unstable equilibrium `m_unstab ∈ (conjugateCriticalState, m_R*)` and a linearly
stable upper equilibrium `m_stab > m_R*`. -/
theorem exists_unstable_and_stable_equilibria_before_tipping {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) {a J kAvg ω v : ℝ} (hdrive : 0 < J * kAvg * ω * v)
    (hC : 1 < resilienceConst a J kAvg r₁ r₂ ω) (k_s μ H_A0 : ℝ) {t : ℝ}
    (ht_lt : t < criticalTippingTime a k_s μ r₁ r₂ J kAvg H_A0 ω v)
    (hbarrier : J * kAvg * ω * v * (criticalTippingTime a k_s μ r₁ r₂ J kAvg H_A0 ω v - t) <
      4 * √(r₁ * r₂) * (resilienceConst a J kAvg r₁ r₂ ω *
        Real.arcosh (resilienceConst a J kAvg r₁ r₂ ω) -
        √(resilienceConst a J kAvg r₁ r₂ ω ^ 2 - 1))) :
    (∃ m_u ∈ Ioo (conjugateCriticalState a J kAvg r₁ r₂ ω) (criticalState a J kAvg r₁ r₂ ω),
      macroscopicDrift a k_s μ r₁ r₂ J kAvg ω H_A0 v m_u t = 0 ∧
      0 < deriv (fun x ↦ macroscopicDrift a k_s μ r₁ r₂ J kAvg ω H_A0 v x t) m_u) ∧
    (∃ m_s > criticalState a J kAvg r₁ r₂ ω,
      macroscopicDrift a k_s μ r₁ r₂ J kAvg ω H_A0 v m_s t = 0 ∧
      deriv (fun x ↦ macroscopicDrift a k_s μ r₁ r₂ J kAvg ω H_A0 v x t) m_s < 0) := by
  have hJω : J * kAvg * ω ≠ 0 := fun h0 ↦ by simp [h0] at hdrive
  have hv : v ≠ 0 := fun h0 ↦ by simp [h0] at hdrive
  set C := resilienceConst a J kAvg r₁ r₂ ω
  set m_star := criticalState a J kAvg r₁ r₂ ω
  set m_conj := conjugateCriticalState a J kAvg r₁ r₂ ω
  set f := fun x ↦ macroscopicDrift a k_s μ r₁ r₂ J kAvg ω H_A0 v x t
  have hf_cont : Continuous f :=
    continuous_macroscopicDrift_state a k_s μ r₁ r₂ J kAvg ω H_A0 v t
  have hf_star_pos : 0 < f m_star := by
    change 0 < macroscopicDrift a k_s μ r₁ r₂ J kAvg ω H_A0 v m_star t
    rw [macroscopicDrift_at_criticalState hr₁ hr₂ hJω hv hC.le]
    exact mul_pos hdrive (sub_pos.mpr ht_lt)
  have hm_lt : m_conj < m_star := by
    have harc : 0 < Real.arcosh C := Real.arcosh_pos hC
    linarith [criticalState_def a J kAvg r₁ r₂ ω, conjugateCriticalState_def a J kAvg r₁ r₂ ω]
  have hf_diff : f m_star - f m_conj =
      4 * √(r₁ * r₂) * (C * Real.arcosh C - √(C ^ 2 - 1)) := by
    dsimp [f, m_star, m_conj]
    rw [macroscopicDrift_eq_phase_shifted hr₁ hr₂, macroscopicDrift_eq_phase_shifted hr₁ hr₂,
      criticalState_def, conjugateCriticalState_def, sub_add_cancel, sub_add_cancel,
      Real.sinh_neg, Real.sinh_arcosh hC.le]
    ring
  have hf_conj_neg : f m_conj < 0 := by
    have hval : f m_star =
        J * kAvg * ω * v * (criticalTippingTime a k_s μ r₁ r₂ J kAvg H_A0 ω v - t) :=
      macroscopicDrift_at_criticalState hr₁ hr₂ hJω hv hC.le k_s μ H_A0 t
    linarith
  refine ⟨?_, exists_upper_stable_root_of_pos hr₁ hr₂ hC hf_star_pos⟩
  obtain ⟨m_u, hm_u_mem, hm_u_eq⟩ := intermediate_value_Ioo hm_lt.le hf_cont.continuousOn
    ⟨hf_conj_neg, hf_star_pos⟩
  refine ⟨m_u, hm_u_mem, hm_u_eq, ?_⟩
  rw [deriv_macroscopicDrift_state_eq_phase_shifted hr₁ hr₂]
  have hpos : 0 < 2 * √(r₁ * r₂) := by positivity
  have habs : |m_u + phaseShift r₁ r₂| < Real.arcosh C := by
    rw [abs_lt]
    exact ⟨by linarith [hm_u_mem.1, conjugateCriticalState_def a J kAvg r₁ r₂ ω],
      by linarith [hm_u_mem.2, criticalState_def a J kAvg r₁ r₂ ω]⟩
  have hcosh_lt : Real.cosh (m_u + phaseShift r₁ r₂) < C := by
    have hmono := Real.strictMonoOn_cosh_Ici (a := |m_u + phaseShift r₁ r₂|)
      (b := Real.arcosh C) (abs_nonneg _) (Real.arcosh_nonneg hC.le) habs
    simpa [Real.cosh_abs, Real.cosh_arcosh hC.le] using hmono
  exact mul_pos hpos (sub_pos.mpr hcosh_lt)

/-- Baseline trapping without aware hubs (`ω = 0`): the macroscopic drift reduces identically to
`intrinsicDrift` for all `t`, so whenever `1 < C(0)` and `h(m_R*(0)) > 0`, a linearly stable upper
delusional equilibrium `m_del > m_R*(0)` persists stationarily for all times `t : ℝ`. -/
theorem baseline_zero_weight_equilibrium {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {a k_s μ J kAvg : ℝ} (hC0 : 1 < resilienceConst a J kAvg r₁ r₂ 0)
    (hpos0 : 0 < intrinsicDrift a k_s μ r₁ r₂ (criticalState a J kAvg r₁ r₂ 0))
    (H_A0 v : ℝ) :
    (∀ m t, macroscopicDrift a k_s μ r₁ r₂ J kAvg 0 H_A0 v m t =
      intrinsicDrift a k_s μ r₁ r₂ m) ∧
    ∃ m_del > criticalState a J kAvg r₁ r₂ 0, ∀ t : ℝ,
      macroscopicDrift a k_s μ r₁ r₂ J kAvg 0 H_A0 v m_del t = 0 ∧
      deriv (fun x ↦ macroscopicDrift a k_s μ r₁ r₂ J kAvg 0 H_A0 v x t) m_del < 0 := by
  have heq : ∀ m t, macroscopicDrift a k_s μ r₁ r₂ J kAvg 0 H_A0 v m t =
      intrinsicDrift a k_s μ r₁ r₂ m := fun m t ↦ by
    rw [macroscopicDrift_def, intrinsicDrift_def]
    ring
  refine ⟨heq, ?_⟩
  have hf_pos : 0 < macroscopicDrift a k_s μ r₁ r₂ J kAvg 0 H_A0 v
      (criticalState a J kAvg r₁ r₂ 0) 0 := by
    rwa [heq]
  obtain ⟨m_del, hm_gt, hm_eq0, hm_deriv0⟩ :=
    exists_upper_stable_root_of_pos hr₁ hr₂ hC0 hf_pos
  refine ⟨m_del, hm_gt, fun t ↦ ?_⟩
  have hfun : (fun x ↦ macroscopicDrift a k_s μ r₁ r₂ J kAvg 0 H_A0 v x t) =
      fun x ↦ macroscopicDrift a k_s μ r₁ r₂ J kAvg 0 H_A0 v x 0 :=
    funext fun x ↦ (heq x t).trans (heq x 0).symm
  rw [hfun, heq m_del t, ← heq m_del 0]
  exact ⟨hm_eq0, hm_deriv0⟩

/-- Bridge to `Bifurcation.IsBifurcationPoint`: centered at `criticalState`, the time-parametrized
macroscopic drift `(t, x) ↦ F(m_R*(ω) + x, t)` has a topological bifurcation point at
`t = criticalTippingTime`. -/
theorem isBifurcationPoint_centered_macroscopicDrift {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {a J kAvg ω v : ℝ} (hJω : J * kAvg * ω ≠ 0) (hv : v ≠ 0)
    (hC : 1 ≤ resilienceConst a J kAvg r₁ r₂ ω) (k_s μ H_A0 : ℝ) :
    Bifurcation.IsBifurcationPoint
      (fun p : ℝ × ℝ ↦ macroscopicDrift a k_s μ r₁ r₂ J kAvg ω H_A0 v
        (criticalState a J kAvg r₁ r₂ ω + p.2) p.1)
      (criticalTippingTime a k_s μ r₁ r₂ J kAvg H_A0 ω v) := by
  set m_star := criticalState a J kAvg r₁ r₂ ω
  set t_c := criticalTippingTime a k_s μ r₁ r₂ J kAvg H_A0 ω v
  set G0 := fun x : ℝ ↦ macroscopicDrift a k_s μ r₁ r₂ J kAvg ω H_A0 v (m_star + x) 0
  set τ : ℝ → ℝ := fun s ↦ G0 s / (J * kAvg * ω * v)
  have hprod : J * kAvg * ω * v ≠ 0 := mul_ne_zero hJω hv
  have hF0 : macroscopicDrift a k_s μ r₁ r₂ J kAvg ω H_A0 v (m_star + 0) t_c = 0 := by
    rw [add_zero, macroscopicDrift_at_criticalState hr₁ hr₂ hJω hv hC, sub_self, mul_zero]
  have hτ0 : τ 0 = t_c := by
    dsimp [τ, G0]
    rw [add_zero, macroscopicDrift_at_criticalState hr₁ hr₂ hJω hv hC, sub_zero,
      mul_div_cancel_left₀ _ hprod]
  have hτ_cont : ContinuousAt τ 0 := by
    have hG0_cont : Continuous G0 :=
      (continuous_macroscopicDrift_state a k_s μ r₁ r₂ J kAvg ω H_A0 v 0).comp
        (continuous_const.add continuous_id)
    exact (hG0_cont.div_const _).continuousAt
  refine Bifurcation.IsBifurcationPoint.of_real_curve hF0 hτ_cont continuousAt_id hτ0 rfl ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  refine ⟨?_, hs⟩
  dsimp [τ, G0]
  rw [macroscopicDrift_def, macroscopicDrift_def]
  rcases mul_ne_zero_iff.mp hJω with ⟨hJk_ne, hω_ne⟩
  rcases mul_ne_zero_iff.mp hJk_ne with ⟨hJ_ne, hk_ne⟩
  field_simp [hJ_ne, hk_ne, hω_ne, hv]
  ring

/-- Inverse proportionality of `criticalTippingTime` to driving velocity `v ≠ 0` (`J ⟨k⟩ ω ≠ 0`):
`t_c(ω, v) = t_c(ω, 1) / v`. -/
theorem criticalTippingTime_eq_div_velocity {J kAvg ω v : ℝ}
    (hJω : J * kAvg * ω ≠ 0) (hv : v ≠ 0) (a k_s μ r₁ r₂ H_A0 : ℝ) :
    criticalTippingTime a k_s μ r₁ r₂ J kAvg H_A0 ω v =
      criticalTippingTime a k_s μ r₁ r₂ J kAvg H_A0 ω 1 / v := by
  rw [criticalTippingTime_def, criticalTippingTime_def]
  rcases mul_ne_zero_iff.mp hJω with ⟨hJk_ne, hω_ne⟩
  rcases mul_ne_zero_iff.mp hJk_ne with ⟨hJ_ne, hk_ne⟩
  field_simp [hJ_ne, hk_ne, hω_ne, hv]

/-- Whenever the upper delusional basin is initially active (`F(m_R*(ω), 0) > 0`) under positive
hub coupling `J ⟨k⟩ ω > 0` and `1 ≤ C(ω)`, increasing the aware-node driving velocity `v > 0`
strictly decreases `criticalTippingTime`. -/
theorem strictAntiOn_criticalTippingTime_velocity {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {a k_s μ J kAvg H_A0 ω : ℝ} (hJω : 0 < J * kAvg * ω)
    (hC : 1 ≤ resilienceConst a J kAvg r₁ r₂ ω)
    (hinit : 0 < macroscopicDrift a k_s μ r₁ r₂ J kAvg ω H_A0 0
      (criticalState a J kAvg r₁ r₂ ω) 0) :
    StrictAntiOn (fun v ↦ criticalTippingTime a k_s μ r₁ r₂ J kAvg H_A0 ω v) (Ioi 0) := by
  have hF0_eq : macroscopicDrift a k_s μ r₁ r₂ J kAvg ω H_A0 0
      (criticalState a J kAvg r₁ r₂ ω) 0 =
      J * kAvg * ω * criticalTippingTime a k_s μ r₁ r₂ J kAvg H_A0 ω 1 := by
    have h1 := macroscopicDrift_at_criticalState hr₁ hr₂ hJω.ne' one_ne_zero hC k_s μ H_A0 0
    have hsame : macroscopicDrift a k_s μ r₁ r₂ J kAvg ω H_A0 0
        (criticalState a J kAvg r₁ r₂ ω) 0 =
        macroscopicDrift a k_s μ r₁ r₂ J kAvg ω H_A0 1
          (criticalState a J kAvg r₁ r₂ ω) 0 := by
      rw [macroscopicDrift_def, macroscopicDrift_def]; ring
    linarith
  have htc1_pos : 0 < criticalTippingTime a k_s μ r₁ r₂ J kAvg H_A0 ω 1 := by
    nlinarith
  intro v₁ hv₁ v₂ hv₂ hlt
  rw [mem_Ioi] at hv₁ hv₂
  dsimp only
  rw [criticalTippingTime_eq_div_velocity hJω.ne' hv₁.ne',
    criticalTippingTime_eq_div_velocity hJω.ne' hv₂.ne']
  exact div_lt_div_of_pos_left htc1_pos hv₁ hlt

/-- Increasing the positive intrinsic delusion bias `μ` strictly reduces `criticalTippingTime`
under positive coupling/driving (`J * kAvg * ω * v > 0`, `k_s > 0`). -/
theorem criticalTippingTime_strictAnti_bias {a k_s r₁ r₂ J kAvg H_A0 ω v : ℝ}
    (hk_s : 0 < k_s) (hdrive : 0 < J * kAvg * ω * v) :
    StrictAnti (fun μ ↦ criticalTippingTime a k_s μ r₁ r₂ J kAvg H_A0 ω v) := by
  intro μ₁ μ₂ hlt
  dsimp only
  rw [criticalTippingTime_def, criticalTippingTime_def]
  have hsub : (k_s * μ₁ + (r₂ - r₁)) / (J * kAvg * ω * v) <
      (k_s * μ₂ + (r₂ - r₁)) / (J * kAvg * ω * v) := by
    apply div_lt_div_of_pos_right _ hdrive
    nlinarith
  linarith

/-- Master curve expressing `t_c` purely as a function of the resilience constant `C` for fixed
intrinsic and driving parameters `(a, k_s, μ, r₁, r₂, H_A(0), v)`. -/
noncomputable def masterTippingCurve (a k_s μ r₁ r₂ H_A0 v C : ℝ) : ℝ :=
  (2 * √(r₁ * r₂)) / ((a - 2 * √(r₁ * r₂) * C) * v) *
    (C * Real.arcosh C - C * Real.log (√(r₂ / r₁)) - √(C ^ 2 - 1)) -
    (k_s * μ + (r₂ - r₁)) / ((a - 2 * √(r₁ * r₂) * C) * v) + H_A0 / v

lemma masterTippingCurve_def (a k_s μ r₁ r₂ H_A0 v C : ℝ) :
    masterTippingCurve a k_s μ r₁ r₂ H_A0 v C =
      (2 * √(r₁ * r₂)) / ((a - 2 * √(r₁ * r₂) * C) * v) *
        (C * Real.arcosh C - C * Real.log (√(r₂ / r₁)) - √(C ^ 2 - 1)) -
        (k_s * μ + (r₂ - r₁)) / ((a - 2 * √(r₁ * r₂) * C) * v) + H_A0 / v := by rfl

/-- Universal data collapse across network topologies: for `r₁, r₂ > 0`, any conformity strength
`J`, mean degree `⟨k⟩`, and topological weight `ω` (e.g. Erdős–Rényi, Barabási–Albert, or regular
networks) enter `criticalTippingTime` exclusively through `resilienceConst`. -/
theorem criticalTippingTime_eq_masterTippingCurve {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (a k_s μ J kAvg H_A0 ω v : ℝ) :
    criticalTippingTime a k_s μ r₁ r₂ J kAvg H_A0 ω v =
      masterTippingCurve a k_s μ r₁ r₂ H_A0 v (resilienceConst a J kAvg r₁ r₂ ω) := by
  rw [criticalTippingTime_def, masterTippingCurve_def]
  have hJω_eq : a - 2 * √(r₁ * r₂) * resilienceConst a J kAvg r₁ r₂ ω = J * kAvg * ω := by
    rw [resilienceConst_def]
    have hden : 2 * √(r₁ * r₂) ≠ 0 := by positivity
    field_simp [hden]
    ring
  rw [hJω_eq]

/-- Two networks `(J₁, ⟨k⟩₁, ω₁)` and `(J₂, ⟨k⟩₂, ω₂)` sharing the same resilience constant `C`
have identical deterministic critical tipping times `t_c`. -/
theorem criticalTippingTime_congr_of_resilienceConst_eq {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {a k_s μ H_A0 v J₁ kAvg₁ ω₁ J₂ kAvg₂ ω₂ : ℝ}
    (hC : resilienceConst a J₁ kAvg₁ r₁ r₂ ω₁ = resilienceConst a J₂ kAvg₂ r₁ r₂ ω₂) :
    criticalTippingTime a k_s μ r₁ r₂ J₁ kAvg₁ H_A0 ω₁ v =
      criticalTippingTime a k_s μ r₁ r₂ J₂ kAvg₂ H_A0 ω₂ v := by
  rw [criticalTippingTime_eq_masterTippingCurve hr₁ hr₂,
    criticalTippingTime_eq_masterTippingCurve hr₁ hr₂, hC]

end CriticalTippingTime

end Papers.arxiv_2607_24304
