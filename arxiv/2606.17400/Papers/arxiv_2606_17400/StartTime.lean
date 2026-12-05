module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takara Sakai, Riki Kawase, "Coarse
   Preference Reporting in the Bottleneck Model: Approximate Strategyproofness and Efficiency",
   arXiv:2606.17400v1, https://arxiv.org/abs/2606.17400v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_17400.DecisionCost

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Active-Window Start-Time Optimization and Perturbation Bound

This module formalizes strategyproofness in the large (`dfn:SP`), the continuous-vs-coarse
active-window start-time theory of Appendix B.6.1 (`app:DSO_start_time`: `eq:a_opt`, `eq:a_FOC`,
`eq:a_Lip`), and right-endpoint vanishing of the slot-based managed lane toll at the optimal
active-period start time (`paper.tex:1025-1026`, `fig:toll_pattern`).

## Main declarations

- `SlotGrid.IsStrategyproof`: strategyproofness in the large (`dfn:SP`).
- `profileStartObj`, `profileStartFoc`, `contOptStart`: continuous-DSO start-time objective
  (`eq:a_opt`), first-order condition (`eq:a_FOC`), and unique optimal start time $a_0$
  (`contOptStart_foc`, `contOptStart_unique`, `contOptStart_le`, `contOptStart_mem_Icc`).
- `SlotGrid.slotStartFoc`, `SlotGrid.slotOptStart`, `SlotGrid.slotOptStart_foc`,
  `SlotGrid.slotOptStart_le`: coarse-report start-time first-order condition and global
  optimality of $\tilde{a}$.
- `SlotGrid.toll_slotOptStart_end`: right-endpoint toll vanishing $p^*_\Delta(\tilde{a} + T) = 0$.
- `SlotGrid.abs_slotOptStart_sub_contOptStart_le`: Lipschitz start-time perturbation bound
  $|\tilde{a} - a_0| \le \Delta / 2$ (`eq:a_Lip`).

## Source correspondence

- `arXiv:2606.17400v1`, Section 3.3 (`paper.tex:1025-1026`, `fig:toll_pattern`), Section 4.1
  (`dfn:SP`, `eq:SP`), and Appendix B.6.1 (`app:DSO_start_time`, `eq:a_opt`, `eq:a_FOC`,
  `eq:a_Lip`).

## Formalization Notes

None in this module.
-/

namespace Papers.arxiv_2606_17400

open Set MeasureTheory Filter
open scoped BigOperators

@[expose] public section

namespace SlotGrid

/-- Strategyproofness in the large (`dfn:SP`, `eq:SP`): no vehicle with true preferred arrival time
$\theta \in [\theta^-, \theta^+]$ can strictly reduce its continuum decision cost by reporting a
slot $s_j \in \mathcal{S}_\Delta$ other than $r_\Delta(\theta)$. -/
def IsStrategyproof {T : ℝ} (g : SlotGrid T) (d : DemandDensity T) (c : ScheduleCostBase)
    (t₀ : ℝ) : Prop :=
  ∀ θ ∈ Icc d.thetaMin d.thetaMax, ∀ j < g.M,
    g.decisionCost d c t₀ (g.roundIdx θ).1 θ ≤ g.decisionCost d c t₀ j θ

end SlotGrid

/-! ### Continuous-DSO Start Time, First-Order Condition, and Perturbation Bound -/

/-- Sorted schedule delay objective $\int_{\theta^-}^{\theta^+} \nu(\theta)\,
c(\tilde{\theta}(\theta), a + F(\theta))\,d\theta$ for a continuous target profile $\tilde{\theta}$
as a function of the active-window start time $a \in \mathbb{R}$ (`eq:a_opt`). -/
noncomputable def profileStartObj {T : ℝ} (d : DemandDensity T) (c : ScheduleCostBase)
    (θtilde : ℝ → ℝ) (a : ℝ) : ℝ :=
  ∫ θ in d.thetaMin..d.thetaMax, d.nu θ * c.cost (θtilde θ) (a + d.cumArrivalOffset θ)

/-- First-order residual $\Phi_{\tilde{\theta}}(a) = -\int_{\theta^-}^{\theta^+} \nu(\theta)\,
f'(\tilde{\theta}(\theta) - (a + F(\theta)))\,d\theta = \sum c_t(\tilde{\theta}, \tau^*(a))$
(`eq:a_FOC`). -/
noncomputable def profileStartFoc {T : ℝ} (d : DemandDensity T) (c : ScheduleCostBase)
    (θtilde : ℝ → ℝ) (a : ℝ) : ℝ :=
  ∫ θ in d.thetaMin..d.thetaMax,
    d.nu θ * (-c.profileDeriv (θtilde θ - (a + d.cumArrivalOffset θ)))

private lemma intervalIntegrable_nu_mul_of_continuousOn {T : ℝ} (d : DemandDensity T)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Icc d.thetaMin d.thetaMax)) :
    IntervalIntegrable (fun θ ↦ d.nu θ * h θ) volume d.thetaMin d.thetaMax :=
  (d.continuousOn_nu.mul hh).intervalIntegrable_of_Icc (le_of_lt d.thetaMin_lt_thetaMax)

/-- Strong monotonicity and global Lipschitz continuity of `profileStartFoc`: for any continuous
target profile $\tilde{\theta}$, the FOC map $a \mapsto \Phi_{\tilde{\theta}}(a)$ satisfies
$N \ddot{c}_{\min} (b - a) \le \Phi(b) - \Phi(a) \le N \ddot{c}_{\max} (b - a)$ for $a \le b$. -/
theorem profileStartFoc_sub_bounds {T : ℝ} (d : DemandDensity T) (c : ScheduleDelayCost T)
    {θtilde : ℝ → ℝ} (hcont : ContinuousOn θtilde (Icc d.thetaMin d.thetaMax))
    {a b : ℝ} (hab : a ≤ b) :
    d.totalMass * c.ddotMin * (b - a) ≤
        profileStartFoc d c.toScheduleCostBase θtilde b -
          profileStartFoc d c.toScheduleCostBase θtilde a ∧
      profileStartFoc d c.toScheduleCostBase θtilde b -
          profileStartFoc d c.toScheduleCostBase θtilde a ≤
        d.totalMass * c.ddotMax * (b - a) := by
  have hle : d.thetaMin ≤ d.thetaMax := le_of_lt d.thetaMin_lt_thetaMax
  have hint_a : IntervalIntegrable
      (fun θ ↦ d.nu θ * (-c.profileDeriv (θtilde θ - (a + d.cumArrivalOffset θ))))
      volume d.thetaMin d.thetaMax := by
    refine intervalIntegrable_nu_mul_of_continuousOn d ?_
    exact (c.continuous_profileDeriv.comp_continuousOn
      (hcont.sub (continuousOn_const.add d.continuous_cumArrivalOffset.continuousOn))).neg
  have hint_b : IntervalIntegrable
      (fun θ ↦ d.nu θ * (-c.profileDeriv (θtilde θ - (b + d.cumArrivalOffset θ))))
      volume d.thetaMin d.thetaMax := by
    refine intervalIntegrable_nu_mul_of_continuousOn d ?_
    exact (c.continuous_profileDeriv.comp_continuousOn
      (hcont.sub (continuousOn_const.add d.continuous_cumArrivalOffset.continuousOn))).neg
  have hdiff : profileStartFoc d c.toScheduleCostBase θtilde b -
      profileStartFoc d c.toScheduleCostBase θtilde a =
      ∫ θ in d.thetaMin..d.thetaMax, d.nu θ *
        (c.profileDeriv (θtilde θ - (a + d.cumArrivalOffset θ)) -
          c.profileDeriv (θtilde θ - (b + d.cumArrivalOffset θ))) := by
    rw [profileStartFoc, profileStartFoc, ← intervalIntegral.integral_sub hint_b hint_a]
    congr 1; ext θ; ring
  rw [hdiff]
  have hint_mid : IntervalIntegrable
      (fun θ ↦ d.nu θ * (c.profileDeriv (θtilde θ - (a + d.cumArrivalOffset θ)) -
        c.profileDeriv (θtilde θ - (b + d.cumArrivalOffset θ))))
      volume d.thetaMin d.thetaMax := by
    refine intervalIntegrable_nu_mul_of_continuousOn d ?_
    exact (c.continuous_profileDeriv.comp_continuousOn
      (hcont.sub (continuousOn_const.add d.continuous_cumArrivalOffset.continuousOn))).sub
      (c.continuous_profileDeriv.comp_continuousOn
        (hcont.sub (continuousOn_const.add d.continuous_cumArrivalOffset.continuousOn)))
  constructor
  · have hlow : (∫ θ in d.thetaMin..d.thetaMax, d.nu θ * (c.ddotMin * (b - a))) ≤
        ∫ θ in d.thetaMin..d.thetaMax, d.nu θ *
          (c.profileDeriv (θtilde θ - (a + d.cumArrivalOffset θ)) -
            c.profileDeriv (θtilde θ - (b + d.cumArrivalOffset θ))) := by
      refine intervalIntegral.integral_mono_on hle
        ((d.intervalIntegrable_nu _ _).mul_const _) hint_mid fun θ _ ↦ ?_
      have h1 : θtilde θ - (b + d.cumArrivalOffset θ) ≤ θtilde θ - (a + d.cumArrivalOffset θ) := by
        linarith
      have hbnd := (c.profileDeriv_sub_bounds h1).1
      rw [show (θtilde θ - (a + d.cumArrivalOffset θ)) -
        (θtilde θ - (b + d.cumArrivalOffset θ)) = b - a by ring] at hbnd
      exact mul_le_mul_of_nonneg_left hbnd (d.nu_nonneg θ)
    have hconst : (∫ θ in d.thetaMin..d.thetaMax, d.nu θ * (c.ddotMin * (b - a))) =
        d.totalMass * c.ddotMin * (b - a) := by
      rw [intervalIntegral.integral_mul_const, d.totalMass_def]
      ring
    linarith
  · have hhigh : (∫ θ in d.thetaMin..d.thetaMax, d.nu θ *
          (c.profileDeriv (θtilde θ - (a + d.cumArrivalOffset θ)) -
            c.profileDeriv (θtilde θ - (b + d.cumArrivalOffset θ)))) ≤
        ∫ θ in d.thetaMin..d.thetaMax, d.nu θ * (c.ddotMax * (b - a)) := by
      refine intervalIntegral.integral_mono_on hle hint_mid
        ((d.intervalIntegrable_nu _ _).mul_const _) fun θ _ ↦ ?_
      have h1 : θtilde θ - (b + d.cumArrivalOffset θ) ≤ θtilde θ - (a + d.cumArrivalOffset θ) := by
        linarith
      have hbnd := (c.profileDeriv_sub_bounds h1).2
      rw [show (θtilde θ - (a + d.cumArrivalOffset θ)) -
        (θtilde θ - (b + d.cumArrivalOffset θ)) = b - a by ring] at hbnd
      exact mul_le_mul_of_nonneg_left hbnd (d.nu_nonneg θ)
    have hconst : (∫ θ in d.thetaMin..d.thetaMax, d.nu θ * (c.ddotMax * (b - a))) =
        d.totalMass * c.ddotMax * (b - a) := by
      rw [intervalIntegral.integral_mul_const, d.totalMass_def]
      ring
    linarith

theorem continuous_profileStartFoc {T : ℝ} (d : DemandDensity T) (c : ScheduleDelayCost T)
    {θtilde : ℝ → ℝ} (hcont : ContinuousOn θtilde (Icc d.thetaMin d.thetaMax)) :
    Continuous (profileStartFoc d c.toScheduleCostBase θtilde) := by
  rw [Metric.continuous_iff]
  intro a ε hε
  set L := d.totalMass * c.ddotMax + 1
  have hL : 0 < L := by
    have := mul_pos d.totalMass_pos c.ddotMax_pos
    dsimp [L]; linarith
  refine ⟨ε / L, div_pos hε hL, fun b hba ↦ ?_⟩
  rw [Real.dist_eq] at hba ⊢
  have habs : |profileStartFoc d c.toScheduleCostBase θtilde b -
      profileStartFoc d c.toScheduleCostBase θtilde a| ≤
      d.totalMass * c.ddotMax * |b - a| := by
    rcases le_total a b with hab | hba'
    · have hbnd := profileStartFoc_sub_bounds d c hcont hab
      have hnn : 0 ≤ d.totalMass * c.ddotMin * (b - a) :=
        mul_nonneg (mul_nonneg (le_of_lt d.totalMass_pos) (le_of_lt c.ddotMin_pos))
          (sub_nonneg.mpr hab)
      rw [abs_of_nonneg (le_trans hnn hbnd.1), abs_of_nonneg (sub_nonneg.mpr hab)]
      exact hbnd.2
    · have hbnd := profileStartFoc_sub_bounds d c hcont hba'
      have hnn : 0 ≤ d.totalMass * c.ddotMin * (a - b) :=
        mul_nonneg (mul_nonneg (le_of_lt d.totalMass_pos) (le_of_lt c.ddotMin_pos))
          (sub_nonneg.mpr hba')
      rw [abs_sub_comm, abs_sub_comm b a, abs_of_nonneg (le_trans hnn hbnd.1),
        abs_of_nonneg (sub_nonneg.mpr hba')]
      exact hbnd.2
  calc |profileStartFoc d c.toScheduleCostBase θtilde b -
        profileStartFoc d c.toScheduleCostBase θtilde a|
      ≤ d.totalMass * c.ddotMax * |b - a| := habs
    _ ≤ L * |b - a| := mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (abs_nonneg _)
    _ < L * (ε / L) := mul_lt_mul_of_pos_left hba hL
    _ = ε := mul_div_cancel₀ ε (ne_of_gt hL)

theorem exists_unique_profileStartRoot {T : ℝ} (d : DemandDensity T) (c : ScheduleDelayCost T)
    {θtilde : ℝ → ℝ} (hcont : ContinuousOn θtilde (Icc d.thetaMin d.thetaMax)) :
    ∃! a : ℝ, profileStartFoc d c.toScheduleCostBase θtilde a = 0 := by
  set Φ := profileStartFoc d c.toScheduleCostBase θtilde
  have hΦ_cont : Continuous Φ := continuous_profileStartFoc d c hcont
  have hpos_slope : 0 < d.totalMass * c.ddotMin := mul_pos d.totalMass_pos c.ddotMin_pos
  set R := |Φ 0| / (d.totalMass * c.ddotMin) + 1 with hR_def
  have hR_pos : 0 < R := by
    have : 0 ≤ |Φ 0| / (d.totalMass * c.ddotMin) := div_nonneg (abs_nonneg _) (le_of_lt hpos_slope)
    linarith
  have hmul : d.totalMass * c.ddotMin * R = |Φ 0| + d.totalMass * c.ddotMin := by
    rw [hR_def, mul_add, mul_div_cancel₀ _ (ne_of_gt hpos_slope), mul_one]
  have hlow : Φ (-R) ≤ 0 := by
    have hb := (profileStartFoc_sub_bounds d c hcont (a := -R) (b := 0) (by linarith)).1
    have habs : Φ 0 ≤ |Φ 0| := le_abs_self (Φ 0)
    change Φ 0 - Φ (-R) ≥ _ at hb
    rw [sub_neg_eq_add, zero_add, hmul] at hb
    linarith
  have hhigh : 0 ≤ Φ R := by
    have hb := (profileStartFoc_sub_bounds d c hcont (a := 0) (b := R) (le_of_lt hR_pos)).1
    have habs : -|Φ 0| ≤ Φ 0 := neg_abs_le (Φ 0)
    change Φ R - Φ 0 ≥ _ at hb
    rw [sub_zero, hmul] at hb
    linarith
  have hmem : (0 : ℝ) ∈ Icc (Φ (-R)) (Φ R) := ⟨hlow, hhigh⟩
  obtain ⟨a₀, _, ha₀⟩ := intermediate_value_Icc (by linarith : -R ≤ R) hΦ_cont.continuousOn hmem
  refine ⟨a₀, ha₀, fun b hb ↦ ?_⟩
  rcases lt_trichotomy b a₀ with hlt | rfl | hgt
  · have hbnd := (profileStartFoc_sub_bounds d c hcont (le_of_lt hlt)).1
    change Φ a₀ - Φ b ≥ _ at hbnd
    rw [ha₀, hb, sub_zero] at hbnd
    exfalso; nlinarith
  · rfl
  · have hbnd := (profileStartFoc_sub_bounds d c hcont (le_of_lt hgt)).1
    change Φ b - Φ a₀ ≥ _ at hbnd
    rw [ha₀, hb, sub_zero] at hbnd
    exfalso; nlinarith

/-- Any root of `profileStartFoc` globally minimizes `profileStartObj` over all $a \in
\mathbb{R}$. -/
theorem profileStartObj_ge_of_foc_eq_zero {T : ℝ} (d : DemandDensity T) (c : ScheduleDelayCost T)
    {θtilde : ℝ → ℝ} (hcont : ContinuousOn θtilde (Icc d.thetaMin d.thetaMax))
    {a₀ : ℝ} (hfoc : profileStartFoc d c.toScheduleCostBase θtilde a₀ = 0) (a : ℝ) :
    profileStartObj d c.toScheduleCostBase θtilde a₀ ≤
      profileStartObj d c.toScheduleCostBase θtilde a := by
  have hle : d.thetaMin ≤ d.thetaMax := le_of_lt d.thetaMin_lt_thetaMax
  have hint0 : IntervalIntegrable
      (fun θ ↦ d.nu θ * c.cost (θtilde θ) (a₀ + d.cumArrivalOffset θ))
      volume d.thetaMin d.thetaMax := by
    refine intervalIntegrable_nu_mul_of_continuousOn d ?_
    exact c.continuous_profile.comp_continuousOn
      (hcont.sub (continuousOn_const.add d.continuous_cumArrivalOffset.continuousOn))
  have hint1 : IntervalIntegrable
      (fun θ ↦ d.nu θ * c.cost (θtilde θ) (a + d.cumArrivalOffset θ))
      volume d.thetaMin d.thetaMax := by
    refine intervalIntegrable_nu_mul_of_continuousOn d ?_
    exact c.continuous_profile.comp_continuousOn
      (hcont.sub (continuousOn_const.add d.continuous_cumArrivalOffset.continuousOn))
  have hsub : profileStartObj d c.toScheduleCostBase θtilde a -
      profileStartObj d c.toScheduleCostBase θtilde a₀ =
      ∫ θ in d.thetaMin..d.thetaMax, d.nu θ *
        (c.cost (θtilde θ) (a + d.cumArrivalOffset θ) -
          c.cost (θtilde θ) (a₀ + d.cumArrivalOffset θ)) := by
    rw [profileStartObj, profileStartObj, ← intervalIntegral.integral_sub hint1 hint0]
    congr 1; ext θ; ring
  suffices h : 0 ≤ profileStartObj d c.toScheduleCostBase θtilde a -
      profileStartObj d c.toScheduleCostBase θtilde a₀ by linarith
  rw [hsub]
  have hlin_zero : (∫ θ in d.thetaMin..d.thetaMax,
      d.nu θ * (-c.profileDeriv (θtilde θ - (a₀ + d.cumArrivalOffset θ)) * (a - a₀))) = 0 := by
    have heq : (fun θ ↦
        d.nu θ * (-c.profileDeriv (θtilde θ - (a₀ + d.cumArrivalOffset θ)) * (a - a₀))) =
        fun θ ↦ (d.nu θ * (-c.profileDeriv (θtilde θ - (a₀ + d.cumArrivalOffset θ)))) *
          (a - a₀) := by
      ext θ; ring
    rw [heq, intervalIntegral.integral_mul_const, ← profileStartFoc, hfoc, zero_mul]
  rw [← hlin_zero]
  refine intervalIntegral.integral_mono_on hle ?_ ?_ fun θ _ ↦ ?_
  · refine intervalIntegrable_nu_mul_of_continuousOn d ?_
    exact ((c.continuous_profileDeriv.comp_continuousOn
      (hcont.sub (continuousOn_const.add d.continuous_cumArrivalOffset.continuousOn))).neg).mul
      continuousOn_const
  · refine intervalIntegrable_nu_mul_of_continuousOn d ?_
    exact (c.continuous_profile.comp_continuousOn
      (hcont.sub (continuousOn_const.add d.continuous_cumArrivalOffset.continuousOn))).sub
      (c.continuous_profile.comp_continuousOn
        (hcont.sub (continuousOn_const.add d.continuous_cumArrivalOffset.continuousOn)))
  · refine mul_le_mul_of_nonneg_left ?_ (d.nu_nonneg θ)
    have htay := (c.profile_taylor_bounds (θtilde θ - (a₀ + d.cumArrivalOffset θ))
      (θtilde θ - (a + d.cumArrivalOffset θ))).1
    have hdiff_z : (θtilde θ - (a + d.cumArrivalOffset θ)) -
        (θtilde θ - (a₀ + d.cumArrivalOffset θ)) = -(a - a₀) := by ring
    rw [hdiff_z] at htay
    have hnn : 0 ≤ c.ddotMin / 2 * (-(a - a₀)) ^ 2 :=
      mul_nonneg (div_nonneg (le_of_lt c.ddotMin_pos) (by norm_num)) (sq_nonneg _)
    simp only [ScheduleCostBase.cost_def]
    linarith

/-- Continuous-DSO optimal start time $a_0$ (`eq:a_opt`, `eq:a_FOC`). -/
noncomputable def contOptStart {T : ℝ} (d : DemandDensity T) (c : ScheduleDelayCost T) : ℝ :=
  (exists_unique_profileStartRoot d c continuousOn_id).choose

theorem contOptStart_foc {T : ℝ} (d : DemandDensity T) (c : ScheduleDelayCost T) :
    profileStartFoc d c.toScheduleCostBase id (contOptStart d c) = 0 :=
  (exists_unique_profileStartRoot d c continuousOn_id).choose_spec.1

theorem contOptStart_unique {T : ℝ} (d : DemandDensity T) (c : ScheduleDelayCost T) {a : ℝ}
    (ha : profileStartFoc d c.toScheduleCostBase id a = 0) :
    a = contOptStart d c :=
  (exists_unique_profileStartRoot d c continuousOn_id).choose_spec.2 a ha

theorem contOptStart_le {T : ℝ} (d : DemandDensity T) (c : ScheduleDelayCost T) (a : ℝ) :
    profileStartObj d c.toScheduleCostBase id (contOptStart d c) ≤
      profileStartObj d c.toScheduleCostBase id a :=
  profileStartObj_ge_of_foc_eq_zero d c continuousOn_id (contOptStart_foc d c) a

/-- Continuous-DSO optimal start time lies in $[-T, T]$ because $\theta \in [0, T]$ and
$F(\theta) \in [0, T]$ on the support. -/
theorem contOptStart_mem_Icc {T : ℝ} (d : DemandDensity T) (c : ScheduleDelayCost T) :
    contOptStart d c ∈ Icc (-T) T := by
  have hle : d.thetaMin ≤ d.thetaMax := le_of_lt d.thetaMin_lt_thetaMax
  refine ⟨?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    have hneg : profileStartFoc d c.toScheduleCostBase id (-T) ≤ 0 := by
      rw [profileStartFoc, ← neg_nonneg, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_nonneg hle fun θ hθ ↦ ?_
      have hdev : 0 ≤ θ - (-T + d.cumArrivalOffset θ) := by
        have h1 : 0 ≤ θ := le_trans d.thetaMin_nonneg hθ.1
        have h2 : d.cumArrivalOffset θ ≤ T := d.cumArrivalOffset_le_T θ
        linarith
      have hfp : 0 ≤ c.profileDeriv (θ - (-T + d.cumArrivalOffset θ)) := by
        simpa [c.profileDeriv_zero] using c.monotone_profileDeriv hdev
      have hprod : d.nu θ * (-c.profileDeriv (θ - (-T + d.cumArrivalOffset θ))) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (d.nu_nonneg θ) (neg_nonpos.mpr hfp)
      dsimp only [id]
      linarith
    have hbnd := (profileStartFoc_sub_bounds d c continuousOn_id (le_of_lt hlt)).1
    rw [contOptStart_foc] at hbnd
    have hpos : 0 < d.totalMass * c.ddotMin * (-T - contOptStart d c) :=
      mul_pos (mul_pos d.totalMass_pos c.ddotMin_pos) (by linarith)
    linarith
  · by_contra hgt
    push Not at hgt
    have hpos_T : 0 ≤ profileStartFoc d c.toScheduleCostBase id T := by
      rw [profileStartFoc]
      refine intervalIntegral.integral_nonneg hle fun θ hθ ↦ ?_
      have hdev : θ - (T + d.cumArrivalOffset θ) ≤ 0 := by
        have h1 : θ ≤ T := le_trans hθ.2 d.thetaMax_le_T
        have h2 : 0 ≤ d.cumArrivalOffset θ := d.cumArrivalOffset_nonneg θ
        linarith
      have hfp : c.profileDeriv (θ - (T + d.cumArrivalOffset θ)) ≤ 0 := by
        simpa [c.profileDeriv_zero] using c.monotone_profileDeriv hdev
      exact mul_nonneg (d.nu_nonneg θ) (neg_nonneg.mpr hfp)
    have hbnd := (profileStartFoc_sub_bounds d c continuousOn_id (le_of_lt hgt)).1
    rw [contOptStart_foc] at hbnd
    have hpos : 0 < d.totalMass * c.ddotMin * (contOptStart d c - T) :=
      mul_pos (mul_pos d.totalMass_pos c.ddotMin_pos) (by linarith)
    linarith

/-- Slot-based DSO start-time first-order residual
$\sum_{i=0}^{M-1} \int_{\Gamma^*_\Delta(s_i)} \mu\,c_t(s_i, t)\,dt$, which coincides with
$-\int_{\theta^-}^{\theta^+} \nu(\theta) f'(r_\Delta(\theta) - (a + F(\theta)))\,d\theta$ via the
flow change-of-variables identity. -/
noncomputable def SlotGrid.slotStartFoc {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (a : ℝ) : ℝ :=
  ∑ i ∈ Finset.range g.M,
    d.mu * ∫ t in (g.slotStart d a i)..(g.slotEnd d a i), (-c.profileDeriv (g.slotCenter i - t))

theorem SlotGrid.slotStartFoc_sub_bounds {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleDelayCost T) {a b : ℝ} (hab : a ≤ b) :
    d.totalMass * c.ddotMin * (b - a) ≤
        g.slotStartFoc d c.toScheduleCostBase b - g.slotStartFoc d c.toScheduleCostBase a ∧
      g.slotStartFoc d c.toScheduleCostBase b - g.slotStartFoc d c.toScheduleCostBase a ≤
        d.totalMass * c.ddotMax * (b - a) := by
  have hterm : ∀ i : ℕ, d.mu *
      ((∫ t in (g.slotStart d b i)..(g.slotEnd d b i), (-c.profileDeriv (g.slotCenter i - t))) -
        (∫ t in (g.slotStart d a i)..(g.slotEnd d a i), (-c.profileDeriv (g.slotCenter i - t)))) =
      d.mu * ∫ u in (0 : ℝ)..(g.slotWidth d i),
        (c.profileDeriv (g.slotCenter i - (g.slotStart d a i + u)) -
          c.profileDeriv (g.slotCenter i - (g.slotStart d b i + u))) := by
    intro i
    have hcb : (∫ t in (g.slotStart d b i)..(g.slotEnd d b i),
        (-c.profileDeriv (g.slotCenter i - t))) =
        ∫ u in (0 : ℝ)..(g.slotWidth d i),
          (-c.profileDeriv (g.slotCenter i - (g.slotStart d b i + u))) := by
      have hc := intervalIntegral.integral_comp_add_left
        (fun t ↦ -c.profileDeriv (g.slotCenter i - t)) (g.slotStart d b i)
        (a := (0 : ℝ)) (b := g.slotWidth d i)
      rw [add_zero, ← g.slotEnd_eq_slotStart_add] at hc
      exact hc.symm
    have hca : (∫ t in (g.slotStart d a i)..(g.slotEnd d a i),
        (-c.profileDeriv (g.slotCenter i - t))) =
        ∫ u in (0 : ℝ)..(g.slotWidth d i),
          (-c.profileDeriv (g.slotCenter i - (g.slotStart d a i + u))) := by
      have hc := intervalIntegral.integral_comp_add_left
        (fun t ↦ -c.profileDeriv (g.slotCenter i - t)) (g.slotStart d a i)
        (a := (0 : ℝ)) (b := g.slotWidth d i)
      rw [add_zero, ← g.slotEnd_eq_slotStart_add] at hc
      exact hc.symm
    have hint1 : IntervalIntegrable
        (fun u ↦ -c.profileDeriv (g.slotCenter i - (g.slotStart d b i + u)))
        volume 0 (g.slotWidth d i) :=
      ((c.continuous_profileDeriv.comp
        (continuous_const.sub (continuous_const.add continuous_id))).neg).intervalIntegrable _ _
    have hint2 : IntervalIntegrable
        (fun u ↦ -c.profileDeriv (g.slotCenter i - (g.slotStart d a i + u)))
        volume 0 (g.slotWidth d i) :=
      ((c.continuous_profileDeriv.comp
        (continuous_const.sub (continuous_const.add continuous_id))).neg).intervalIntegrable _ _
    rw [hcb, hca, ← intervalIntegral.integral_sub hint1 hint2]
    congr 1; congr 1; ext u; ring
  have hsum_diff : g.slotStartFoc d c.toScheduleCostBase b -
      g.slotStartFoc d c.toScheduleCostBase a =
      ∑ i ∈ Finset.range g.M, d.mu * ∫ u in (0 : ℝ)..(g.slotWidth d i),
        (c.profileDeriv (g.slotCenter i - (g.slotStart d a i + u)) -
          c.profileDeriv (g.slotCenter i - (g.slotStart d b i + u))) := by
    rw [SlotGrid.slotStartFoc, SlotGrid.slotStartFoc, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_sub, hterm i]
  rw [hsum_diff]
  have htot : (∑ i ∈ Finset.range g.M, g.slotDemand d i) = d.totalMass := by
    rw [g.sum_slotDemand, d.totalMass_def, d.binding_capacity]
  constructor
  · calc d.totalMass * c.ddotMin * (b - a)
        = ∑ i ∈ Finset.range g.M, g.slotDemand d i * (c.ddotMin * (b - a)) := by
            rw [← Finset.sum_mul, htot]; ring
      _ ≤ ∑ i ∈ Finset.range g.M, d.mu * ∫ u in (0 : ℝ)..(g.slotWidth d i),
            (c.profileDeriv (g.slotCenter i - (g.slotStart d a i + u)) -
              c.profileDeriv (g.slotCenter i - (g.slotStart d b i + u))) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hw := g.slotWidth_nonneg d i
          have hint_mid : IntervalIntegrable
              (fun u ↦ c.profileDeriv (g.slotCenter i - (g.slotStart d a i + u)) -
                c.profileDeriv (g.slotCenter i - (g.slotStart d b i + u)))
              volume 0 (g.slotWidth d i) :=
            ((c.continuous_profileDeriv.comp
              (continuous_const.sub (continuous_const.add continuous_id))).sub
              (c.continuous_profileDeriv.comp
                (continuous_const.sub (continuous_const.add continuous_id)))).intervalIntegrable _ _
          have hmono : (∫ _u in (0 : ℝ)..(g.slotWidth d i), c.ddotMin * (b - a)) ≤
              ∫ u in (0 : ℝ)..(g.slotWidth d i),
                (c.profileDeriv (g.slotCenter i - (g.slotStart d a i + u)) -
                  c.profileDeriv (g.slotCenter i - (g.slotStart d b i + u))) := by
            refine intervalIntegral.integral_mono_on hw intervalIntegrable_const hint_mid
              fun u _ ↦ ?_
            have hle_u : g.slotCenter i - (g.slotStart d b i + u) ≤
                g.slotCenter i - (g.slotStart d a i + u) := by
              simp only [SlotGrid.slotStart_def]; linarith
            have hbnd := (c.profileDeriv_sub_bounds hle_u).1
            have hdiff_u : (g.slotCenter i - (g.slotStart d a i + u)) -
                (g.slotCenter i - (g.slotStart d b i + u)) = b - a := by
              simp only [SlotGrid.slotStart_def]; ring
            rwa [hdiff_u] at hbnd
          have hconst : d.mu * (∫ _u in (0 : ℝ)..(g.slotWidth d i), c.ddotMin * (b - a)) =
              g.slotDemand d i * (c.ddotMin * (b - a)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, SlotGrid.slotWidth_def]
            field_simp [ne_of_gt d.mu_pos]
          linarith [mul_le_mul_of_nonneg_left hmono (le_of_lt d.mu_pos)]
  · calc (∑ i ∈ Finset.range g.M, d.mu * ∫ u in (0 : ℝ)..(g.slotWidth d i),
          (c.profileDeriv (g.slotCenter i - (g.slotStart d a i + u)) -
            c.profileDeriv (g.slotCenter i - (g.slotStart d b i + u))))
        ≤ ∑ i ∈ Finset.range g.M, g.slotDemand d i * (c.ddotMax * (b - a)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hw := g.slotWidth_nonneg d i
          have hint_mid : IntervalIntegrable
              (fun u ↦ c.profileDeriv (g.slotCenter i - (g.slotStart d a i + u)) -
                c.profileDeriv (g.slotCenter i - (g.slotStart d b i + u)))
              volume 0 (g.slotWidth d i) :=
            ((c.continuous_profileDeriv.comp
              (continuous_const.sub (continuous_const.add continuous_id))).sub
              (c.continuous_profileDeriv.comp
                (continuous_const.sub (continuous_const.add continuous_id)))).intervalIntegrable _ _
          have hmono : (∫ u in (0 : ℝ)..(g.slotWidth d i),
                (c.profileDeriv (g.slotCenter i - (g.slotStart d a i + u)) -
                  c.profileDeriv (g.slotCenter i - (g.slotStart d b i + u)))) ≤
              ∫ _u in (0 : ℝ)..(g.slotWidth d i), c.ddotMax * (b - a) := by
            refine intervalIntegral.integral_mono_on hw hint_mid intervalIntegrable_const
              fun u _ ↦ ?_
            have hle_u : g.slotCenter i - (g.slotStart d b i + u) ≤
                g.slotCenter i - (g.slotStart d a i + u) := by
              simp only [SlotGrid.slotStart_def]; linarith
            have hbnd := (c.profileDeriv_sub_bounds hle_u).2
            have hdiff_u : (g.slotCenter i - (g.slotStart d a i + u)) -
                (g.slotCenter i - (g.slotStart d b i + u)) = b - a := by
              simp only [SlotGrid.slotStart_def]; ring
            rwa [hdiff_u] at hbnd
          have hconst : d.mu * (∫ _u in (0 : ℝ)..(g.slotWidth d i), c.ddotMax * (b - a)) =
              g.slotDemand d i * (c.ddotMax * (b - a)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, SlotGrid.slotWidth_def]
            field_simp [ne_of_gt d.mu_pos]
          linarith [mul_le_mul_of_nonneg_left hmono (le_of_lt d.mu_pos)]
      _ = d.totalMass * c.ddotMax * (b - a) := by
          rw [← Finset.sum_mul, htot]; ring

theorem SlotGrid.exists_unique_slotOptStart {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleDelayCost T) :
    ∃! a : ℝ, g.slotStartFoc d c.toScheduleCostBase a = 0 := by
  set Φ := g.slotStartFoc d c.toScheduleCostBase
  have hΦ_cont : Continuous Φ := by
    rw [Metric.continuous_iff]
    intro a ε hε
    set L := d.totalMass * c.ddotMax + 1
    have hL : 0 < L := by
      have := mul_pos d.totalMass_pos c.ddotMax_pos
      dsimp [L]; linarith
    refine ⟨ε / L, div_pos hε hL, fun b hba ↦ ?_⟩
    rw [Real.dist_eq] at hba ⊢
    have habs : |Φ b - Φ a| ≤ d.totalMass * c.ddotMax * |b - a| := by
      rcases le_total a b with hab | hba'
      · have hbnd := g.slotStartFoc_sub_bounds d c hab
        have hnn : 0 ≤ d.totalMass * c.ddotMin * (b - a) :=
          mul_nonneg (mul_nonneg (le_of_lt d.totalMass_pos) (le_of_lt c.ddotMin_pos))
            (sub_nonneg.mpr hab)
        rw [abs_of_nonneg (le_trans hnn hbnd.1), abs_of_nonneg (sub_nonneg.mpr hab)]
        exact hbnd.2
      · have hbnd := g.slotStartFoc_sub_bounds d c hba'
        have hnn : 0 ≤ d.totalMass * c.ddotMin * (a - b) :=
          mul_nonneg (mul_nonneg (le_of_lt d.totalMass_pos) (le_of_lt c.ddotMin_pos))
            (sub_nonneg.mpr hba')
        rw [abs_sub_comm, abs_sub_comm b a, abs_of_nonneg (le_trans hnn hbnd.1),
          abs_of_nonneg (sub_nonneg.mpr hba')]
        exact hbnd.2
    calc |Φ b - Φ a| ≤ d.totalMass * c.ddotMax * |b - a| := habs
      _ ≤ L * |b - a| := mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (abs_nonneg _)
      _ < L * (ε / L) := mul_lt_mul_of_pos_left hba hL
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hL)
  have hpos_slope : 0 < d.totalMass * c.ddotMin := mul_pos d.totalMass_pos c.ddotMin_pos
  set R := |Φ 0| / (d.totalMass * c.ddotMin) + 1 with hR_def
  have hR_pos : 0 < R := by
    have : 0 ≤ |Φ 0| / (d.totalMass * c.ddotMin) := div_nonneg (abs_nonneg _) (le_of_lt hpos_slope)
    linarith
  have hmul : d.totalMass * c.ddotMin * R = |Φ 0| + d.totalMass * c.ddotMin := by
    rw [hR_def, mul_add, mul_div_cancel₀ _ (ne_of_gt hpos_slope), mul_one]
  have hlow : Φ (-R) ≤ 0 := by
    have hb := (g.slotStartFoc_sub_bounds d c (a := -R) (b := 0) (by linarith)).1
    have habs : Φ 0 ≤ |Φ 0| := le_abs_self (Φ 0)
    change Φ 0 - Φ (-R) ≥ _ at hb
    rw [sub_neg_eq_add, zero_add, hmul] at hb
    linarith
  have hhigh : 0 ≤ Φ R := by
    have hb := (g.slotStartFoc_sub_bounds d c (a := 0) (b := R) (le_of_lt hR_pos)).1
    have habs : -|Φ 0| ≤ Φ 0 := neg_abs_le (Φ 0)
    change Φ R - Φ 0 ≥ _ at hb
    rw [sub_zero, hmul] at hb
    linarith
  obtain ⟨a₀, _, ha₀⟩ := intermediate_value_Icc (by linarith : -R ≤ R) hΦ_cont.continuousOn
    ⟨hlow, hhigh⟩
  refine ⟨a₀, ha₀, fun b hb ↦ ?_⟩
  rcases lt_trichotomy b a₀ with hlt | rfl | hgt
  · have hbnd := (g.slotStartFoc_sub_bounds d c (le_of_lt hlt)).1
    change Φ a₀ - Φ b ≥ _ at hbnd
    rw [ha₀, hb, sub_zero] at hbnd
    exfalso; nlinarith
  · rfl
  · have hbnd := (g.slotStartFoc_sub_bounds d c (le_of_lt hgt)).1
    change Φ b - Φ a₀ ≥ _ at hbnd
    rw [ha₀, hb, sub_zero] at hbnd
    exfalso; nlinarith

/-- Optimal active-period start time $\tilde{a}$ for the slot-based $\Delta$-DSO problem. -/
noncomputable def SlotGrid.slotOptStart {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleDelayCost T) : ℝ :=
  (g.exists_unique_slotOptStart d c).choose

theorem SlotGrid.slotOptStart_foc {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleDelayCost T) :
    g.slotStartFoc d c.toScheduleCostBase (g.slotOptStart d c) = 0 :=
  (g.exists_unique_slotOptStart d c).choose_spec.1

/-- Global start-time optimality of `slotOptStart` for the sorted $\Delta$-DSO objective
(`eq:a_opt`, `paper.tex:1849`): $\tilde{a} = \mathrm{slotOptStart}$ minimizes
$a \mapsto \mathrm{dsoObjective}(c, a, \mathrm{sortedFlow}(d, a))$ over all $a \in \mathbb{R}$. -/
theorem SlotGrid.slotOptStart_le {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleDelayCost T) (a : ℝ) :
    g.dsoObjective c.toScheduleCostBase (g.slotOptStart d c)
        (g.sortedFlow d (g.slotOptStart d c)) ≤
      g.dsoObjective c.toScheduleCostBase a (g.sortedFlow d a) := by
  set a₀ := g.slotOptStart d c
  have hobj_eq : ∀ b : ℝ, g.dsoObjective c.toScheduleCostBase b (g.sortedFlow d b) =
      ∑ i ∈ Finset.range g.M, d.mu * ∫ u in (0 : ℝ)..(g.slotWidth d i),
        c.cost (g.slotCenter i) (g.slotStart d b i + u) := by
    intro b
    rw [dsoObjective]
    have hfin : (∑ i : Fin g.M,
        ∫ t in b..(b + T), c.cost (g.slotCenter i.1) t * g.sortedFlow d b i t) =
        ∑ i : Fin g.M, d.mu * ∫ u in (0 : ℝ)..(g.slotWidth d i.1),
          c.cost (g.slotCenter i.1) (g.slotStart d b i.1 + u) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h0 : b ≤ g.slotStart d b i.1 := by
        simpa using g.monotone_slotStart d b (Nat.zero_le i.1)
      have h1 : g.slotStart d b i.1 ≤ g.slotEnd d b i.1 := g.slotStart_le_slotEnd d b i.1
      have h2 : g.slotEnd d b i.1 ≤ b + T := by
        rw [← g.slotStart_M d b, g.slotEnd_def]
        exact g.monotone_slotStart d b (Nat.succ_le_of_lt i.2)
      have hint_prod : ∀ x y,
          IntervalIntegrable (fun t ↦ c.cost (g.slotCenter i.1) t * g.sortedFlow d b i t)
            volume x y := fun x y ↦
        (((integrableOn_const (hs := measure_Ico_lt_top.ne)).integrable_indicator
          measurableSet_Ico).intervalIntegrable).continuousOn_mul
          (c.continuous_cost_snd _).continuousOn
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint_prod b (g.slotStart d b i.1))
          (hint_prod (g.slotStart d b i.1) (b + T)),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hint_prod (g.slotStart d b i.1) (g.slotEnd d b i.1))
          (hint_prod (g.slotEnd d b i.1) (b + T))]
      have hL : (∫ t in b..(g.slotStart d b i.1),
          c.cost (g.slotCenter i.1) t * g.sortedFlow d b i t) = 0 := by
        rw [intervalIntegral.integral_of_le h0, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
        refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
        rw [SlotGrid.sortedFlow_def,
          Set.indicator_of_notMem
            (fun (hm : t ∈ Ico (g.slotStart d b i.1) (g.slotEnd d b i.1)) ↦
              not_le_of_gt ht.2 hm.1),
          mul_zero]
      have hR : (∫ t in (g.slotEnd d b i.1)..(b + T),
          c.cost (g.slotCenter i.1) t * g.sortedFlow d b i t) = 0 := by
        rw [intervalIntegral.integral_of_le h2]
        refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
        rw [SlotGrid.sortedFlow_def,
          Set.indicator_of_notMem
            (fun (hm : t ∈ Ico (g.slotStart d b i.1) (g.slotEnd d b i.1)) ↦
              not_lt_of_ge (le_of_lt ht.1) hm.2),
          mul_zero]
      have hM : (∫ t in (g.slotStart d b i.1)..(g.slotEnd d b i.1),
          c.cost (g.slotCenter i.1) t * g.sortedFlow d b i t) =
          d.mu * ∫ t in (g.slotStart d b i.1)..(g.slotEnd d b i.1),
            c.cost (g.slotCenter i.1) t := by
        rw [intervalIntegral.integral_of_le h1, intervalIntegral.integral_of_le h1,
          ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
          ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        rw [SlotGrid.sortedFlow_def,
          Set.indicator_of_mem (s := Ico (g.slotStart d b i.1) (g.slotEnd d b i.1))
            ⟨le_of_lt ht.1, ht.2⟩,
          mul_comm]
      have hshift := intervalIntegral.integral_comp_add_left
        (fun t ↦ c.cost (g.slotCenter i.1) t) (g.slotStart d b i.1)
        (a := (0 : ℝ)) (b := g.slotWidth d i.1)
      rw [add_zero, ← g.slotEnd_eq_slotStart_add] at hshift
      rw [hL, hM, hR, zero_add, add_zero, hshift]
    rw [hfin]
    exact Fin.sum_univ_eq_sum_range
      (fun i ↦ d.mu * ∫ u in (0 : ℝ)..(g.slotWidth d i),
        c.cost (g.slotCenter i) (g.slotStart d b i + u)) g.M
  have hfoc_eq : g.slotStartFoc d c.toScheduleCostBase a₀ =
      ∑ i ∈ Finset.range g.M, d.mu * ∫ u in (0 : ℝ)..(g.slotWidth d i),
        (-c.profileDeriv (g.slotCenter i - (g.slotStart d a₀ i + u))) := by
    rw [SlotGrid.slotStartFoc]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hc := intervalIntegral.integral_comp_add_left
      (fun t ↦ -c.profileDeriv (g.slotCenter i - t)) (g.slotStart d a₀ i)
      (a := (0 : ℝ)) (b := g.slotWidth d i)
    rw [add_zero, ← g.slotEnd_eq_slotStart_add] at hc
    rw [hc]
  suffices h : 0 ≤ g.dsoObjective c.toScheduleCostBase a (g.sortedFlow d a) -
      g.dsoObjective c.toScheduleCostBase a₀ (g.sortedFlow d a₀) by linarith
  rw [hobj_eq a, hobj_eq a₀, ← Finset.sum_sub_distrib]
  have hlin_zero :
      ∑ i ∈ Finset.range g.M, (a - a₀) * (d.mu * ∫ u in (0 : ℝ)..(g.slotWidth d i),
        (-c.profileDeriv (g.slotCenter i - (g.slotStart d a₀ i + u)))) = 0 := by
    rw [← Finset.mul_sum, ← hfoc_eq, g.slotOptStart_foc d c, mul_zero]
  refine hlin_zero.ge.trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hw := g.slotWidth_nonneg d i
  have hint_a : IntervalIntegrable (fun u ↦ c.cost (g.slotCenter i) (g.slotStart d a i + u))
      volume 0 (g.slotWidth d i) :=
    ((c.continuous_cost_snd _).comp (continuous_const.add continuous_id)).intervalIntegrable _ _
  have hint_a0 : IntervalIntegrable (fun u ↦ c.cost (g.slotCenter i) (g.slotStart d a₀ i + u))
      volume 0 (g.slotWidth d i) :=
    ((c.continuous_cost_snd _).comp (continuous_const.add continuous_id)).intervalIntegrable _ _
  have hint_fp : IntervalIntegrable
      (fun u ↦ -c.profileDeriv (g.slotCenter i - (g.slotStart d a₀ i + u)))
      volume 0 (g.slotWidth d i) :=
    ((c.continuous_profileDeriv.comp
      (continuous_const.sub (continuous_const.add continuous_id))).neg).intervalIntegrable _ _
  have hsub_int :
      (∫ u in (0 : ℝ)..(g.slotWidth d i), c.cost (g.slotCenter i) (g.slotStart d a i + u)) -
      (∫ u in (0 : ℝ)..(g.slotWidth d i), c.cost (g.slotCenter i) (g.slotStart d a₀ i + u)) =
      ∫ u in (0 : ℝ)..(g.slotWidth d i),
        (c.cost (g.slotCenter i) (g.slotStart d a i + u) -
          c.cost (g.slotCenter i) (g.slotStart d a₀ i + u)) :=
    (intervalIntegral.integral_sub hint_a hint_a0).symm
  rw [← mul_sub d.mu, hsub_int, mul_left_comm, ← intervalIntegral.integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (le_of_lt d.mu_pos)
  refine intervalIntegral.integral_mono_on hw (hint_fp.const_mul _) (hint_a.sub hint_a0)
    fun u _ ↦ ?_
  have htay := (c.profile_taylor_bounds
    (g.slotCenter i - (g.slotStart d a₀ i + u))
    (g.slotCenter i - (g.slotStart d a i + u))).1
  have hdiff_z : (g.slotCenter i - (g.slotStart d a i + u)) -
      (g.slotCenter i - (g.slotStart d a₀ i + u)) = -(a - a₀) := by
    simp only [SlotGrid.slotStart_def]; ring
  rw [hdiff_z] at htay
  have hnn : 0 ≤ c.ddotMin / 2 * (-(a - a₀)) ^ 2 :=
    mul_nonneg (div_nonneg (le_of_lt c.ddotMin_pos) (by norm_num)) (sq_nonneg _)
  simp only [ScheduleCostBase.cost_def]
  linarith

/-- Right-endpoint vanishing of the slot-based managed lane toll at the optimal active-period
start time $\tilde{a}$ (`paper.tex:1025-1026`, `fig:toll_pattern`):
$p^*_\Delta(\tilde{a} + T) = 0$. -/
theorem SlotGrid.toll_slotOptStart_end {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleDelayCost T) :
    g.toll d c.toScheduleCostBase (g.slotOptStart d c) (g.slotOptStart d c + T) = 0 := by
  set a := g.slotOptStart d c
  have hfoc := g.slotOptStart_foc d c
  rw [SlotGrid.slotStartFoc, ← Finset.mul_sum, mul_eq_zero] at hfoc
  have hsum : (∑ i ∈ Finset.range g.M,
      ∫ t in (g.slotStart d a i)..(g.slotEnd d a i), (-c.profileDeriv (g.slotCenter i - t))) = 0 :=
    hfoc.resolve_left (ne_of_gt d.mu_pos)
  have hpref : ∀ n : ℕ, n ≤ g.M →
      (∑ i ∈ Finset.range n,
        ∫ t in (g.slotStart d a i)..(g.slotEnd d a i), (-c.profileDeriv (g.slotCenter i - t))) =
      -(g.toll d c.toScheduleCostBase a (g.slotStart d a n)) := by
    intro n
    induction n with
    | zero =>
      intro _
      simp
    | succ n ih =>
      intro hn
      have hn_lt : n < g.M := Nat.lt_of_succ_le hn
      have hint : IntervalIntegrable (fun t ↦ -c.profileDeriv (g.slotCenter n - t))
          volume (g.slotStart d a n) (g.slotEnd d a n) :=
        ((c.continuous_profileDeriv.comp
          (continuous_const.sub continuous_id)).neg).intervalIntegrable _ _
      have hftc : (∫ t in (g.slotStart d a n)..(g.slotEnd d a n),
          (-c.profileDeriv (g.slotCenter n - t))) =
          c.cost (g.slotCenter n) (g.slotEnd d a n) -
            c.cost (g.slotCenter n) (g.slotStart d a n) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ ↦ c.hasDerivAt_cost_snd (g.slotCenter n) t) hint
      have hle_slot := g.slotStart_le_slotEnd d a n
      have htoll_l := g.toll_eq_on_slot d c.toScheduleCostBase a hn_lt ⟨le_rfl, hle_slot⟩
      have htoll_r := g.toll_eq_on_slot d c.toScheduleCostBase a hn_lt ⟨hle_slot, le_rfl⟩
      rw [Finset.sum_range_succ, ih (le_of_lt hn_lt), hftc, htoll_l, ← g.slotEnd_def, htoll_r]
      ring
  have hM := hpref g.M le_rfl
  rw [hsum, g.slotStart_M] at hM
  linarith

/-- Lipschitz start-time shift (`eq:a_Lip`, `paper.tex:3154-3160`): the optimal slot-DSO start time
$\tilde{a}$ and the continuous-DSO start time $a_0$ differ by at most $\Delta / 2$. -/
theorem SlotGrid.abs_slotOptStart_sub_contOptStart_le {T : ℝ} (g : SlotGrid T)
    (d : DemandDensity T) (c : ScheduleDelayCost T) :
    |g.slotOptStart d c - contOptStart d c| ≤ g.delta / 2 := by
  set a₀ := contOptStart d c
  set atilde := g.slotOptStart d c
  have hcont_sum : (∑ i ∈ Finset.range g.M,
      ∫ θ in g.slotLeft i..g.slotRight i,
        d.nu θ * (-c.profileDeriv (θ - (a₀ + d.cumArrivalOffset θ)))) = 0 := by
    let ψ : ℝ → ℝ := fun θ ↦ d.nu θ * (-c.profileDeriv (θ - (a₀ + d.cumArrivalOffset θ)))
    have hψ_int : ∀ x y, IntervalIntegrable ψ volume x y := by
      intro x y
      have hcont_f : Continuous (fun θ ↦ -c.profileDeriv (θ - (a₀ + d.cumArrivalOffset θ))) :=
        (c.continuous_profileDeriv.comp
          (continuous_id.sub (continuous_const.add d.continuous_cumArrivalOffset))).neg
      obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn
        (s := uIcc x y) hcont_f.continuousOn
      rw [intervalIntegrable_iff]
      refine ((d.integrable_nu.const_mul C).integrableOn).mono'
        (d.integrable_nu.aestronglyMeasurable.restrict.mul hcont_f.aestronglyMeasurable.restrict) ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with θ hθ
      dsimp [ψ]
      have hCθ := hC θ (uIoc_subset_uIcc hθ)
      rw [Real.norm_eq_abs] at hCθ
      rw [abs_mul, abs_of_nonneg (d.nu_nonneg θ), mul_comm]
      exact mul_le_mul_of_nonneg_right hCθ (d.nu_nonneg θ)
    have hsplit : ∀ k : ℕ, (∑ i ∈ Finset.range k, ∫ θ in g.slotLeft i..g.slotRight i, ψ θ) =
        ∫ θ in (0 : ℝ)..g.slotLeft k, ψ θ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih, g.slotRight_eq_slotLeft_succ,
          intervalIntegral.integral_add_adjacent_intervals (hψ_int 0 _) (hψ_int _ _)]
    have h0T : (∫ θ in (0 : ℝ)..T, ψ θ) = ∫ θ in d.thetaMin..d.thetaMax, ψ θ := by
      have hL : (∫ θ in (0 : ℝ)..d.thetaMin, ψ θ) = 0 := by
        rw [intervalIntegral.integral_of_le d.thetaMin_nonneg,
          ← setIntegral_congr_set Ioo_ae_eq_Ioc]
        refine setIntegral_eq_zero_of_forall_eq_zero fun θ hθ ↦ ?_
        dsimp [ψ]
        rw [d.nu_support θ (fun hm ↦ not_le_of_gt hθ.2 hm.1), zero_mul]
      have hR : (∫ θ in d.thetaMax..T, ψ θ) = 0 := by
        rw [intervalIntegral.integral_of_le d.thetaMax_le_T]
        refine setIntegral_eq_zero_of_forall_eq_zero fun θ hθ ↦ ?_
        dsimp [ψ]
        rw [d.nu_support θ (fun hm ↦ not_le_of_gt hθ.1 hm.2), zero_mul]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hψ_int 0 d.thetaMin)
          (hψ_int d.thetaMin T),
        ← intervalIntegral.integral_add_adjacent_intervals (hψ_int d.thetaMin d.thetaMax)
          (hψ_int d.thetaMax T),
        hL, hR, zero_add, add_zero]
    calc (∑ i ∈ Finset.range g.M, ∫ θ in g.slotLeft i..g.slotRight i, ψ θ)
        = ∫ θ in (0 : ℝ)..g.slotLeft g.M, ψ θ := hsplit g.M
      _ = ∫ θ in (0 : ℝ)..T, ψ θ := by rw [g.slotLeft_M]
      _ = ∫ θ in d.thetaMin..d.thetaMax, ψ θ := h0T
      _ = profileStartFoc d c.toScheduleCostBase id a₀ := rfl
      _ = 0 := contOptStart_foc d c
  have hslot_eq : ∀ a : ℝ, ∀ i : ℕ,
      d.mu * (∫ t in (g.slotStart d a i)..(g.slotEnd d a i),
        (-c.profileDeriv (g.slotCenter i - t))) =
      ∫ θ in g.slotLeft i..g.slotRight i,
        d.nu θ * (-c.profileDeriv (g.slotCenter i - (a + d.cumArrivalOffset θ))) := by
    intro a i
    have hg_cont : Continuous (fun u ↦ -c.profileDeriv (g.slotCenter i - (a + u))) :=
      (c.continuous_profileDeriv.comp
        (continuous_const.sub (continuous_const.add continuous_id))).neg
    rw [d.integral_nu_comp_cumArrivalOffset hg_cont (g.slotLeft_le_slotRight i),
      g.slotRight_eq_slotLeft_succ, ← g.cumSlotWidth_eq_cumArrivalOffset,
      ← g.cumSlotWidth_eq_cumArrivalOffset]
    congr 1
    have hc := intervalIntegral.integral_comp_add_left
      (fun t ↦ -c.profileDeriv (g.slotCenter i - t)) a
      (a := g.cumSlotWidth d i) (b := g.cumSlotWidth d (i + 1))
    rw [SlotGrid.slotStart_def, SlotGrid.slotEnd_def]
    exact hc.symm
  have hint_nu_cont : ∀ f : ℝ → ℝ, Continuous f → ∀ i : ℕ,
      IntervalIntegrable (fun θ ↦ d.nu θ * f θ) volume (g.slotLeft i) (g.slotRight i) := by
    intro f hf i
    obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn
      (s := uIcc (g.slotLeft i) (g.slotRight i)) hf.continuousOn
    rw [intervalIntegrable_iff]
    refine ((d.integrable_nu.const_mul C).integrableOn).mono'
      (d.integrable_nu.aestronglyMeasurable.restrict.mul hf.aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with θ hθ
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (d.nu_nonneg θ), mul_comm]
    exact mul_le_mul_of_nonneg_right (hC θ (uIoc_subset_uIcc hθ)) (d.nu_nonneg θ)
  have hlow : g.slotStartFoc d c.toScheduleCostBase (a₀ - g.delta / 2) ≤ 0 := by
    rw [SlotGrid.slotStartFoc, ← hcont_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hslot_eq]
    refine intervalIntegral.integral_mono_on (g.slotLeft_le_slotRight i)
      (hint_nu_cont _ ((c.continuous_profileDeriv.comp
        (continuous_const.sub (continuous_const.add d.continuous_cumArrivalOffset))).neg) i)
      (hint_nu_cont _ ((c.continuous_profileDeriv.comp
        (continuous_id.sub (continuous_const.add d.continuous_cumArrivalOffset))).neg) i)
      fun θ hθ ↦ ?_
    rw [g.slotRight_eq_slotCenter_add] at hθ
    have harg : θ - (a₀ + d.cumArrivalOffset θ) ≤
        g.slotCenter i - (a₀ - g.delta / 2 + d.cumArrivalOffset θ) := by linarith [hθ.2]
    exact mul_le_mul_of_nonneg_left (neg_le_neg (c.monotone_profileDeriv harg)) (d.nu_nonneg θ)
  have hhigh : 0 ≤ g.slotStartFoc d c.toScheduleCostBase (a₀ + g.delta / 2) := by
    rw [SlotGrid.slotStartFoc, ← hcont_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hslot_eq]
    refine intervalIntegral.integral_mono_on (g.slotLeft_le_slotRight i)
      (hint_nu_cont _ ((c.continuous_profileDeriv.comp
        (continuous_id.sub (continuous_const.add d.continuous_cumArrivalOffset))).neg) i)
      (hint_nu_cont _ ((c.continuous_profileDeriv.comp
        (continuous_const.sub (continuous_const.add d.continuous_cumArrivalOffset))).neg) i)
      fun θ hθ ↦ ?_
    rw [g.slotLeft_eq_slotCenter_sub] at hθ
    have harg : g.slotCenter i - (a₀ + g.delta / 2 + d.cumArrivalOffset θ) ≤
        θ - (a₀ + d.cumArrivalOffset θ) := by linarith [hθ.1]
    exact mul_le_mul_of_nonneg_left (neg_le_neg (c.monotone_profileDeriv harg)) (d.nu_nonneg θ)
  rw [abs_le]
  constructor
  · by_contra hlt
    push Not at hlt
    have hle_a : atilde ≤ a₀ - g.delta / 2 := by linarith
    have hbnd := (g.slotStartFoc_sub_bounds d c hle_a).1
    rw [g.slotOptStart_foc] at hbnd
    have hpos : 0 < d.totalMass * c.ddotMin * (a₀ - g.delta / 2 - atilde) :=
      mul_pos (mul_pos d.totalMass_pos c.ddotMin_pos) (by linarith)
    linarith
  · by_contra hgt
    push Not at hgt
    have hle_a : a₀ + g.delta / 2 ≤ atilde := by linarith
    have hbnd := (g.slotStartFoc_sub_bounds d c hle_a).1
    rw [g.slotOptStart_foc] at hbnd
    have hpos : 0 < d.totalMass * c.ddotMin * (atilde - (a₀ + g.delta / 2)) :=
      mul_pos (mul_pos d.totalMass_pos c.ddotMin_pos) (by linarith)
    linarith

end

end Papers.arxiv_2606_17400
