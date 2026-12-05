module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishi Dadlani, John S. McAlister, Tahra L.
   Eissa, Nina H. Fefferman, "Classification of dynamics for a two person model of planned
   behavior", arXiv:2601.11804, https://arxiv.org/abs/2601.11804, DOI:
   https://doi.org/10.1103/l3vx-x5yf. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_11804.Preliminary

/-!
# General No-Action/Full-Action Regimes and Two-Person Explicit Dynamics

This module formalizes the general $n$-individual classification theorems of Section 3
(`Prop:noAction`, `Cor:noActionState`, `Prop:fullActionEasy`), the two-person explicit
inter-action solution (`Prop:explicitSolution`), the scalar period invariant $M$
(`Prop: invariant`), the critical point derivation (`app:criticalpoint`), the ordering
preservation lemma (`startsHigher`), and the partial-action classification
(`Cor: partialAction1`, `Cor:PartialActionFull`).

## Main declarations

- `TPBParams.neverActs_of_autonomousRate_nonpos_of_zero_nudge`: Proposition 4 (`Prop:noAction`).
- `TPBParams.isNoAction_iff_all_autonomousRate_nonpos'`,
  `TPBParams.isNoAction_iff_all_autonomousRate_nonpos`, and
  `TPBParams.isNoAction_iff_max_alpha_nonpos`: Corollary 4 (`Cor:noActionState`).
- `TPBParams.isFullAction_of_all_autonomousRate_pos`: Proposition 5 (`Prop:fullActionEasy`).
- `TPBParams.twoPersonB`, `TPBParams.twoPersonC`, `TPBParams.twoPersonD`,
  `TPBParams.twoPersonStepFun`, `TPBParams.twoPerson_explicitSolution`,
  `TPBParams.twoPerson_hybridTrajectory_explicitSolution`: Proposition 6
  (`Prop:explicitSolution`).
- `TPBParams.twoPersonInvariant`, `TPBParams.twoPerson_invariant_trichotomy`, and
  `TPBParams.twoPerson_period_sign_independent`: Proposition 7 (`Prop: invariant`).
- `TPBParams.twoPersonCriticalTime`, `TPBParams.twoPersonCriticalTime_spec`, and
  `TPBParams.twoPersonCriticalTime_lt_period_of_invariant_nonpos`: Appendix A
  (`app:criticalpoint`).
- `TPBParams.perceivedControl_eq_of_y_eq`, `TPBParams.freeFlowX_mono_of_eq_alpha`,
  `TPBParams.freeFlowX_mono_left`, and `TPBParams.hybridTrajectory_mono_of_eq_alpha`: Proposition 8
  (`startsHigher`).
- `TPBParams.twoPerson_partialAction_of_subthreshold`: Corollaries 5 & 6 (`Cor: partialAction1`,
  `Cor:PartialActionFull`).

## Source correspondence

- Section 3 (`sec:ClassificationOfDynamics`): Proposition 4 (`Prop:noAction`), Corollary 4
  (`Cor:noActionState`), Proposition 5 (`Prop:fullActionEasy`).
- Section 3.1 (`subsec:Derivation`): Proposition 6 (`Prop:explicitSolution`).
- Section 3.2 (`subsec:Invariant`): Proposition 7 (`Prop: invariant`).
- Section 3.3 (`subsec:PartialAction`) & Appendix A (`app:criticalpoint`):
  `twoPersonCriticalTime_spec`, `freeFlowX_mono_of_eq_alpha`,
  `twoPerson_partialAction_of_subthreshold`.

## Formalization Notes

See `Papers/arxiv_2601_11804/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2601_11804/Errata.lean` for the boundary counterexample to Corollaries 5 & 6 when
$x_2(0)$ is arbitrarily close to $\tau$ and $\mu_C$ is small.
-/

@[expose] public section

namespace Papers.arxiv_2601_11804

open Set Filter Topology Finset

namespace TPBParams

/-! ### Section 3: General $n$-Individual No-Action and Full-Action Results -/

/-- **Proposition 4** (`Prop:noAction`): if $\gamma_i = 0$ at every step, $x_i(0) < \tau$, and
$\sigma_A \alpha_i - \sigma_S \mu_S \le 0$, then individual $i$ never acts. -/
theorem neverActs_of_autonomousRate_nonpos_of_zero_nudge {n : ℕ} (p : TPBParams n)
    (s₀ : TPBState n) (i : Fin n) (hx₀ : s₀.x i < p.τ)
    (hα : p.σA * p.α i - p.σS * p.μS ≤ 0)
    (hγ : ∀ k : ℕ, p.perceivedControl (p.eventStep s₀ k).2.y i = 0) :
    p.NeverActs s₀ i := by
  have hA : p.autonomousRate i ≤ 0 := by
    rw [autonomousRate_def]
    have hσμ : 0 ≤ p.σC * p.μC := mul_nonneg p.hσC p.hμC
    nlinarith
  have hstep_le : ∀ k : ℕ, (p.eventStep s₀ k).2.x i ≤ s₀.x i := by
    intro k
    induction k with
    | zero =>
      simp only [eventStep_zero, resetState_x]
      split_ifs with hge
      · exact absurd hge (not_le.mpr hx₀)
      · exact le_rfl
    | succ k ih =>
      have hδ_pos : 0 < p.nextStepDelta (p.eventStep s₀ k).2 :=
        p.nextStepDelta_pos (p.eventStep_state_lt_τ s₀ k)
      have hflow : p.freeFlowX (p.eventStep s₀ k).2
          (p.nextStepDelta (p.eventStep s₀ k).2) i ≤ (p.eventStep s₀ k).2.x i := by
        rw [p.freeFlowX_of_perceivedControl_zero _ i (hγ k)]
        have harg : p.autonomousRate i * p.nextStepDelta (p.eventStep s₀ k).2 +
            Real.artanh ((p.eventStep s₀ k).2.x i) ≤
            Real.artanh ((p.eventStep s₀ k).2.x i) := by
          nlinarith
        have hmono := Real.tanh_strictMono.monotone harg
        rwa [Real.tanh_artanh (mem_Ioo.mpr
          ⟨(p.eventStep s₀ k).2.hx_gt i, (p.eventStep s₀ k).2.hx_lt i⟩)] at hmono
      rw [p.eventStep_succ s₀ k]
      dsimp only
      rw [resetState_x, freeFlowState_x]
      split_ifs with hge
      · linarith [p.hτ_pos]
      · exact le_trans hflow ih
  intro k hact
  have hδ_pos : 0 < p.nextStepDelta (p.eventStep s₀ k).2 :=
    p.nextStepDelta_pos (p.eventStep_state_lt_τ s₀ k)
  have hflow : p.freeFlowX (p.eventStep s₀ k).2
      (p.nextStepDelta (p.eventStep s₀ k).2) i ≤ (p.eventStep s₀ k).2.x i := by
    rw [p.freeFlowX_of_perceivedControl_zero _ i (hγ k)]
    have harg : p.autonomousRate i * p.nextStepDelta (p.eventStep s₀ k).2 +
        Real.artanh ((p.eventStep s₀ k).2.x i) ≤
        Real.artanh ((p.eventStep s₀ k).2.x i) := by
      nlinarith
    have hmono := Real.tanh_strictMono.monotone harg
    rwa [Real.tanh_artanh (mem_Ioo.mpr
      ⟨(p.eventStep s₀ k).2.hx_gt i, (p.eventStep s₀ k).2.hx_lt i⟩)] at hmono
  have hk_le := hstep_le k
  have hact' : p.τ ≤ p.freeFlowX (p.eventStep s₀ k).2
      (p.nextStepDelta (p.eventStep s₀ k).2) i := hact
  linarith

/-- **Corollary 4 (unconditional autonomous-rate form, `Cor:noActionState`)**: assuming
$x_j(0) < \tau$ and $y_j(0) = 0$ for all $j$, the system is in the no-action regime if and only
if $A_j = (\sigma_A \alpha_j - \sigma_S \mu_S)\sigma_C \mu_C \le 0$ for every individual $j$. -/
theorem isNoAction_iff_all_autonomousRate_nonpos' {n : ℕ} (p : TPBParams n) (s₀ : TPBState n)
    (hx₀ : ∀ j : Fin n, s₀.x j < p.τ) (hy₀ : ∀ j : Fin n, s₀.y j = 0) :
    p.IsNoAction s₀ ↔ ∀ j : Fin n, p.autonomousRate j ≤ 0 := by
  constructor
  · intro hno j
    by_contra hpos
    push Not at hpos
    obtain ⟨hσC, hμC, hα⟩ := (p.autonomousRate_pos_iff j).mp hpos
    obtain ⟨t, _, _, k, rfl, hact⟩ :=
      p.firstActionTime_le_autonomousPeriod_of_lt_τ s₀ j (hx₀ j) hα hσC hμC
    exact hno j k hact
  · intro hall
    have hstep_flow : ∀ k : ℕ, ∀ j : Fin n,
        (p.eventStep s₀ k).2.x j < p.τ ∧ (p.eventStep s₀ k).2.y j = 0 := by
      intro k
      induction k with
      | zero =>
        intro j
        simp [eventStep_zero, hx₀ j, hy₀ j, not_le.mpr (hx₀ j)]
      | succ k ih =>
        intro j
        have hγj : p.perceivedControl (p.eventStep s₀ k).2.y j = 0 := by
          rw [perceivedControl_def]
          split_ifs with hn
          · rfl
          · simp [fun l ↦ (ih l).2]
        have hδ_pos : 0 < p.nextStepDelta (p.eventStep s₀ k).2 :=
          p.nextStepDelta_pos (p.eventStep_state_lt_τ s₀ k)
        have hflow_lt : p.freeFlowX (p.eventStep s₀ k).2
            (p.nextStepDelta (p.eventStep s₀ k).2) j < p.τ := by
          rw [p.freeFlowX_of_perceivedControl_zero _ j hγj]
          have harg : p.autonomousRate j * p.nextStepDelta (p.eventStep s₀ k).2 +
              Real.artanh ((p.eventStep s₀ k).2.x j) ≤
              Real.artanh ((p.eventStep s₀ k).2.x j) := by
            nlinarith [hall j]
          have hmono := Real.tanh_strictMono.monotone harg
          rw [Real.tanh_artanh (mem_Ioo.mpr
            ⟨(p.eventStep s₀ k).2.hx_gt j, (p.eventStep s₀ k).2.hx_lt j⟩)] at hmono
          exact lt_of_le_of_lt hmono (ih j).1
        rw [p.eventStep_succ s₀ k]
        dsimp only
        rw [resetState_x, resetState_y, freeFlowState_x, freeFlowState_y]
        split_ifs with hge
        · exact absurd hge (not_le.mpr hflow_lt)
        · exact ⟨hflow_lt, by simp [freeFlowY_def, (ih j).2]⟩
    intro i k hact
    have hγi : p.perceivedControl (p.eventStep s₀ k).2.y i = 0 := by
      rw [perceivedControl_def]
      split_ifs with hn
      · rfl
      · simp [fun l ↦ (hstep_flow k l).2]
    have hδ_pos : 0 < p.nextStepDelta (p.eventStep s₀ k).2 :=
      p.nextStepDelta_pos (p.eventStep_state_lt_τ s₀ k)
    have hflow_lt : p.freeFlowX (p.eventStep s₀ k).2
        (p.nextStepDelta (p.eventStep s₀ k).2) i < p.τ := by
      rw [p.freeFlowX_of_perceivedControl_zero _ i hγi]
      have harg : p.autonomousRate i * p.nextStepDelta (p.eventStep s₀ k).2 +
          Real.artanh ((p.eventStep s₀ k).2.x i) ≤
          Real.artanh ((p.eventStep s₀ k).2.x i) := by
        nlinarith [hall i]
      have hmono := Real.tanh_strictMono.monotone harg
      rw [Real.tanh_artanh (mem_Ioo.mpr
        ⟨(p.eventStep s₀ k).2.hx_gt i, (p.eventStep s₀ k).2.hx_lt i⟩)] at hmono
      exact lt_of_le_of_lt hmono (hstep_flow k i).1
    exact not_le.mpr hflow_lt hact

/-- **Corollary 4 (equivalence, `Cor:noActionState`)**: assuming $x_j(0) < \tau$ and $y_j(0) = 0$
for all $j$, together with $\sigma_C > 0$ and $\mu_C > 0$, the system is in the no-action regime
if and only if $\sigma_A \alpha_j - \sigma_S \mu_S \le 0$ for every individual $j$. -/
theorem isNoAction_iff_all_autonomousRate_nonpos {n : ℕ} (p : TPBParams n) (s₀ : TPBState n)
    (hx₀ : ∀ j : Fin n, s₀.x j < p.τ) (hy₀ : ∀ j : Fin n, s₀.y j = 0)
    (hσC : 0 < p.σC) (hμC : 0 < p.μC) :
    p.IsNoAction s₀ ↔ ∀ j : Fin n, p.σA * p.α j - p.σS * p.μS ≤ 0 := by
  rw [p.isNoAction_iff_all_autonomousRate_nonpos' s₀ hx₀ hy₀]
  refine forall_congr' fun j ↦ ?_
  rw [← not_lt, ← not_lt, not_iff_not]
  exact p.autonomousRate_pos_iff_of_pos j hσC hμC

/-- **Corollary 4 (max-$\alpha$ form, `Cor:noActionState`)**: assuming $x_j(0) < \tau$ and
$y_j(0) = 0$ for all $j$, together with $\sigma_C > 0$ and $\mu_C > 0$, the system is in the
no-action regime if and only if the individual $i$ with the largest $\alpha_i$ satisfies
$\sigma_A \alpha_i - \sigma_S \mu_S \le 0$. -/
theorem isNoAction_iff_max_alpha_nonpos {n : ℕ} (p : TPBParams n) (s₀ : TPBState n)
    (hx₀ : ∀ j : Fin n, s₀.x j < p.τ) (hy₀ : ∀ j : Fin n, s₀.y j = 0)
    (hσC : 0 < p.σC) (hμC : 0 < p.μC)
    {i : Fin n} (hi_max : ∀ j : Fin n, p.α j ≤ p.α i) :
    p.IsNoAction s₀ ↔ p.σA * p.α i - p.σS * p.μS ≤ 0 := by
  rw [p.isNoAction_iff_all_autonomousRate_nonpos s₀ hx₀ hy₀ hσC hμC]
  exact ⟨fun hall ↦ hall i, fun hi j ↦ by nlinarith [p.hσA, hi_max j]⟩

/-- **Proposition 5** (`Prop:fullActionEasy`): if $\sigma_C > 0$, $\mu_C > 0$, and
$\sigma_A \alpha_i - \sigma_S \mu_S > 0$ for every individual $i$, then the system is in the
full-action regime. -/
theorem isFullAction_of_all_autonomousRate_pos {n : ℕ} (p : TPBParams n) (s₀ : TPBState n)
    (hσC : 0 < p.σC) (hμC : 0 < p.μC)
    (hall : ∀ i : Fin n, 0 < p.σA * p.α i - p.σS * p.μS) :
    p.IsFullAction s₀ :=
  fun i ↦ p.actsInfinitelyOften_of_autonomousRate_pos s₀ i (hall i) hσC hμC

/-! ### Section 3.1: Two-Person Explicit Solution (`Prop:explicitSolution`) -/

/-- Coefficient
$B = -\frac{1}{r}[(\sigma_A \alpha_2 - \sigma_S \mu_S)\sigma_C + \sigma_S \sigma_C \mu_C]$
from Proposition 6 (`Prop:explicitSolution`). -/
noncomputable def twoPersonB (p : TPBParams 2) : ℝ :=
  -(1 / p.r) * ((p.σA * p.α 1 - p.σS * p.μS) * p.σC + p.σS * p.σC * p.μC)

theorem twoPersonB_def (p : TPBParams 2) :
    p.twoPersonB = -(1 / p.r) * ((p.σA * p.α 1 - p.σS * p.μS) * p.σC + p.σS * p.σC * p.μC) := rfl

/-- Coefficient $C = -\frac{\sigma_S \sigma_C}{2r}$ from Proposition 6 (`Prop:explicitSolution`). -/
noncomputable def twoPersonC (p : TPBParams 2) : ℝ :=
  -(p.σS * p.σC) / (2 * p.r)

theorem twoPersonC_def (p : TPBParams 2) :
    p.twoPersonC = -(p.σS * p.σC) / (2 * p.r) := rfl

/-- Initial-value constant $D(u_0) = \mathrm{artanh}(u_0) - B - C$ from Proposition 6. -/
noncomputable def twoPersonD (p : TPBParams 2) (u₀ : ℝ) : ℝ :=
  Real.artanh u₀ - p.twoPersonB - p.twoPersonC

theorem twoPersonD_def (p : TPBParams 2) (u₀ : ℝ) :
    p.twoPersonD u₀ = Real.artanh u₀ - p.twoPersonB - p.twoPersonC := rfl

/-- Integrated exponent $A_2 t + B e^{-rt} + C e^{-2rt} + D(u_0)$ for individual 2 after a nudge
by individual 1 ($y_1(0) = 1$). -/
noncomputable def twoPersonPhase (p : TPBParams 2) (t u₀ : ℝ) : ℝ :=
  p.autonomousRate 1 * t + p.twoPersonB * Real.exp (-p.r * t) +
    p.twoPersonC * Real.exp (-2 * p.r * t) + p.twoPersonD u₀

theorem twoPersonPhase_def (p : TPBParams 2) (t u₀ : ℝ) :
    p.twoPersonPhase t u₀ =
      p.autonomousRate 1 * t + p.twoPersonB * Real.exp (-p.r * t) +
        p.twoPersonC * Real.exp (-2 * p.r * t) + p.twoPersonD u₀ := rfl

/-- Explicit inter-action trajectory
$x_2(t; u_0) = \tanh(A_2 t + B e^{-rt} + C e^{-2rt} + D(u_0))$
from Proposition 6 (`Prop:explicitSolution`). -/
noncomputable def twoPersonStepFun (p : TPBParams 2) (t u₀ : ℝ) : ℝ :=
  Real.tanh (p.twoPersonPhase t u₀)

theorem twoPersonStepFun_def (p : TPBParams 2) (t u₀ : ℝ) :
    p.twoPersonStepFun t u₀ = Real.tanh (p.twoPersonPhase t u₀) := rfl

@[simp]
lemma twoPersonStepFun_zero (p : TPBParams 2) {u₀ : ℝ} (hu₀_gt : -1 < u₀) (hu₀_lt : u₀ < 1) :
    p.twoPersonStepFun 0 u₀ = u₀ := by
  have h0 : p.twoPersonPhase 0 u₀ = Real.artanh u₀ := by
    simp [twoPersonPhase, twoPersonD]
  rw [twoPersonStepFun, h0]
  exact Real.tanh_artanh (mem_Ioo.mpr ⟨hu₀_gt, hu₀_lt⟩)

/-- **Proposition 6** (`Prop:explicitSolution`): in the two-individual system with $r > 0$,
immediately after individual 1 acts ($y_1(0) = 1$, $x_2(0) = u_0$), the action-free trajectory of
individual 2 is given by $x_2(t) = \tanh(A_2 t + B e^{-rt} + C e^{-2rt} + D(u_0))$. -/
theorem twoPerson_explicitSolution (p : TPBParams 2) (hr : 0 < p.r) (s : TPBState 2)
    (hy₀ : s.y 0 = 1) (t : ℝ) :
    p.freeFlowX s t 1 = p.twoPersonStepFun t (s.x 1) := by
  have hr_ne : p.r ≠ 0 := ne_of_gt hr
  have h2r_ne : 2 * p.r ≠ 0 := by positivity
  have hpc : p.perceivedControl s.y 1 = 1 := by
    rw [perceivedControl_two_one, hy₀]
  rw [freeFlowX_def, twoPersonStepFun_def]
  congr 1
  simp only [freePhase_def, hr_ne, ↓reduceIte, twoPersonPhase, twoPersonB, twoPersonC, twoPersonD,
    linearNudgeCoeff_def, quadNudgeCoeff_def, hpc]
  field_simp [hr_ne, h2r_ne]
  ring

/-- First autonomous period $T = \frac{1}{A_1}\mathrm{artanh}(\tau)$ of individual 1 under
$(h_1), (h_3)$ (`x_1(0) = y_1(0) = y_2(0) = 0`) and $\sigma_C > 0, \mu_C > 0$. -/
noncomputable def twoPersonPeriod (p : TPBParams 2) : ℝ :=
  p.autonomousPeriod 0 0

theorem twoPersonPeriod_def (p : TPBParams 2) :
    p.twoPersonPeriod = p.autonomousPeriod 0 0 := rfl

lemma twoPersonPeriod_pos (p : TPBParams 2) (hσC : 0 < p.σC) (hμC : 0 < p.μC)
    (h₁ : 0 < p.σA * p.α 0 - p.σS * p.μS) :
    0 < p.twoPersonPeriod :=
  p.autonomousPeriod_pos 0 (by norm_num) p.hτ_pos
    ((p.autonomousRate_pos_iff_of_pos 0 hσC hμC).mpr h₁)

/-- First period $[0, T]$ under $(h_1)$–$(h_4)$ and $\sigma_C > 0, \mu_C > 0$: individual 2
strictly decreases (or stays flat if $\sigma_A \alpha_2 = \sigma_S \mu_S$), individual 1 acts at
time $T$, and the post-event state at $k = 1$ has $x_1 = 0, y_1 = 1, y_2 = 0$, and
$x_2(T) \le x_2(0) < \tau$. -/
theorem twoPerson_first_period_step (p : TPBParams 2) (s₀ : TPBState 2)
    (hσC : 0 < p.σC) (hμC : 0 < p.μC)
    (h₁ : 0 < p.σA * p.α 0 - p.σS * p.μS)
    (h₂ : p.σA * p.α 1 - p.σS * p.μS ≤ 0)
    (h₃ : s₀.x 0 = 0 ∧ s₀.y 0 = 0 ∧ s₀.y 1 = 0)
    (h₄ : s₀.x 1 < p.τ) :
    p.nextStepDelta s₀ = p.twoPersonPeriod ∧
    p.ActsAtStep s₀ 0 0 ∧
    ¬ p.ActsAtStep s₀ 1 0 ∧
    (p.eventStep s₀ 1).1 = p.twoPersonPeriod ∧
    (p.eventStep s₀ 1).2.x 0 = 0 ∧
    (p.eventStep s₀ 1).2.y 0 = 1 ∧
    (p.eventStep s₀ 1).2.y 1 = 0 ∧
    (p.eventStep s₀ 1).2.x 1 =
      Real.tanh (p.autonomousRate 1 * p.twoPersonPeriod + Real.artanh (s₀.x 1)) ∧
    (p.eventStep s₀ 1).2.x 1 ≤ s₀.x 1 := by
  obtain ⟨hx0, hy0, hy1⟩ := h₃
  have hA0 : 0 < p.autonomousRate 0 := (p.autonomousRate_pos_iff_of_pos 0 hσC hμC).mpr h₁
  have hT_pos : 0 < p.twoPersonPeriod := p.twoPersonPeriod_pos hσC hμC h₁
  have hA1 : p.autonomousRate 1 ≤ 0 := by
    rw [autonomousRate_def]
    have hσμ : 0 ≤ p.σC * p.μC := mul_nonneg p.hσC p.hμC
    nlinarith
  have hγ0 : p.perceivedControl s₀.y 0 = 0 := by rw [perceivedControl_two_zero, hy1]
  have hγ1 : p.perceivedControl s₀.y 1 = 0 := by rw [perceivedControl_two_one, hy0]
  have hx1_noninc : ∀ t : ℝ, 0 ≤ t → p.freeFlowX s₀ t 1 ≤ s₀.x 1 := by
    intro t ht
    rw [p.freeFlowX_of_perceivedControl_zero s₀ 1 hγ1]
    have harg : p.autonomousRate 1 * t + Real.artanh (s₀.x 1) ≤ Real.artanh (s₀.x 1) := by
      nlinarith
    have hmono := Real.tanh_strictMono.monotone harg
    rwa [Real.tanh_artanh (mem_Ioo.mpr ⟨s₀.hx_gt 1, s₀.hx_lt 1⟩)] at hmono
  have hno_early : ∀ j : Fin 2, ∀ t : ℝ, 0 ≤ t → t < p.autonomousPeriod 0 (s₀.x 0) →
      p.freeFlowX s₀ t j < p.τ := by
    intro j t ht0 ht_lt
    fin_cases j
    · change p.freeFlowX s₀ t 0 < p.τ
      rw [p.freeFlowX_of_perceivedControl_zero s₀ 0 hγ0]
      have harg : p.autonomousRate 0 * t + Real.artanh (s₀.x 0) < Real.artanh p.τ := by
        rw [autonomousPeriod_def] at ht_lt
        have hmul := (lt_div_iff₀ hA0).mp ht_lt
        linarith
      have hlt := Real.tanh_strictMono harg
      rwa [Real.tanh_artanh (mem_Ioo.mpr ⟨by linarith [p.hτ_pos], p.hτ_lt_one⟩)] at hlt
    · change p.freeFlowX s₀ t 1 < p.τ
      exact lt_of_le_of_lt (hx1_noninc t ht0) h₄
  have hfirst := p.firstActionTime_beforeNudge s₀ 0 hγ0 (by rw [hx0]; exact p.hτ_pos)
    h₁ hσC hμC hno_early
  rw [hx0] at hfirst
  obtain ⟨hx0_T, hδ_eq, hact0⟩ := hfirst
  have hs₀_lt : ∀ j : Fin 2, s₀.x j < p.τ := fun j ↦ by
    fin_cases j
    · change s₀.x 0 < p.τ; rw [hx0]; exact p.hτ_pos
    · exact h₄
  have hno_act1 : ¬ p.ActsAtStep s₀ 1 0 := by
    rw [ActsAtStep_iff, eventStep_zero]
    dsimp only
    rw [p.resetState_eq_self hs₀_lt, hδ_eq]
    exact not_le.mpr (lt_of_le_of_lt (hx1_noninc _ (le_of_lt hT_pos)) h₄)
  have hreset_s₀ : p.resetState s₀ = s₀ := p.resetState_eq_self hs₀_lt
  have hstep1_time : (p.eventStep s₀ 1).1 = p.twoPersonPeriod := by
    rw [p.eventStep_succ s₀ 0]
    dsimp only
    change 0 + p.nextStepDelta (p.resetState s₀) = p.twoPersonPeriod
    rw [hreset_s₀, hδ_eq, zero_add]
    rfl
  have hstep1_state : (p.eventStep s₀ 1).2 =
      p.resetState (p.freeFlowState s₀ (le_of_lt (p.nextStepDelta_pos hs₀_lt))) := by
    rw [p.eventStep_succ s₀ 0]
    dsimp only
    congr 2
    exact congrArg p.nextStepDelta hreset_s₀
  have hno_act1' : ¬ p.τ ≤ p.freeFlowX s₀ (p.nextStepDelta s₀) 1 := by
    simpa [ActsAtStep_iff, eventStep_zero, hreset_s₀] using hno_act1
  refine ⟨hδ_eq, hact0, hno_act1, hstep1_time, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hstep1_state, resetState_x, freeFlowState_x]
    split_ifs with hge
    · rfl
    · rw [hδ_eq] at hge
      exact absurd (le_of_eq hx0_T.symm) hge
  · rw [hstep1_state, resetState_y, freeFlowState_x]
    split_ifs with hge
    · rfl
    · rw [hδ_eq] at hge
      exact absurd (le_of_eq hx0_T.symm) hge
  · rw [hstep1_state, resetState_y, freeFlowState_x, freeFlowState_y]
    split_ifs
    · simp [freeFlowY_def, hy1]
  · rw [hstep1_state, resetState_x, freeFlowState_x]
    split_ifs
    · rw [hδ_eq, p.freeFlowX_of_perceivedControl_zero s₀ 1 hγ1]
      rfl
  · rw [hstep1_state, resetState_x, freeFlowState_x]
    split_ifs
    · rw [hδ_eq]; exact hx1_noninc _ (le_of_lt hT_pos)

/-- Periodic induction before individual 2 acts: if individual 2 has not acted on steps
`0, 1, ..., k - 1` (with `k ≥ 1`), then at checkpoint `k` the time is `k * T`, individual 1 is
at `(0, 1)`, and individual 2 has `y_2 = 0`. -/
theorem twoPerson_periodic_before_second_acts (p : TPBParams 2) (s₀ : TPBState 2)
    (hσC : 0 < p.σC) (hμC : 0 < p.μC)
    (h₁ : 0 < p.σA * p.α 0 - p.σS * p.μS)
    (h₃ : s₀.x 0 = 0 ∧ s₀.y 0 = 0 ∧ s₀.y 1 = 0)
    (h₄ : s₀.x 1 < p.τ) {k : ℕ} (hk : 1 ≤ k)
    (hno2 : ∀ m < k, ¬ p.ActsAtStep s₀ 1 m) :
    (p.eventStep s₀ k).1 = (k : ℝ) * p.twoPersonPeriod ∧
    (p.eventStep s₀ k).2.x 0 = 0 ∧
    (p.eventStep s₀ k).2.y 0 = 1 ∧
    (p.eventStep s₀ k).2.y 1 = 0 := by
  have hT_pos : 0 < p.twoPersonPeriod := p.twoPersonPeriod_pos hσC hμC h₁
  have hA0 : 0 < p.autonomousRate 0 := (p.autonomousRate_pos_iff_of_pos 0 hσC hμC).mpr h₁
  have hstep : ∀ m : ℕ,
      (p.eventStep s₀ m).1 = (m : ℝ) * p.twoPersonPeriod →
      (p.eventStep s₀ m).2.x 0 = 0 →
      (p.eventStep s₀ m).2.y 1 = 0 →
      ¬ p.ActsAtStep s₀ 1 m →
      (p.eventStep s₀ (m + 1)).1 = ((m + 1 : ℕ) : ℝ) * p.twoPersonPeriod ∧
      (p.eventStep s₀ (m + 1)).2.x 0 = 0 ∧
      (p.eventStep s₀ (m + 1)).2.y 0 = 1 ∧
      (p.eventStep s₀ (m + 1)).2.y 1 = 0 := by
    intro m hm_t hm_x0 hm_y1 hno_m
    have hγ0 : p.perceivedControl (p.eventStep s₀ m).2.y 0 = 0 := by
      rw [perceivedControl_two_zero, hm_y1]
    have hx0_T : p.freeFlowX (p.eventStep s₀ m).2 p.twoPersonPeriod 0 = p.τ := by
      rw [p.freeFlowX_of_perceivedControl_zero _ 0 hγ0, hm_x0, Real.artanh_zero, add_zero,
        twoPersonPeriod, autonomousPeriod_def, Real.artanh_zero, sub_zero,
        mul_div_cancel₀ _ (ne_of_gt hA0)]
      exact Real.tanh_artanh (mem_Ioo.mpr ⟨by linarith [p.hτ_pos], p.hτ_lt_one⟩)
    have hδ_le : p.nextStepDelta (p.eventStep s₀ m).2 ≤ p.twoPersonPeriod := by
      have hspec := p.nextStepDelta_spec (p.eventStep_state_lt_τ s₀ m)
      by_contra hgt
      push Not at hgt
      exact not_lt_of_ge (le_of_eq hx0_T.symm) (hspec.1 _ (le_of_lt hT_pos) hgt 0)
    have hδ_ge : p.twoPersonPeriod ≤ p.nextStepDelta (p.eventStep s₀ m).2 := by
      have hspec := p.nextStepDelta_spec (p.eventStep_state_lt_τ s₀ m)
      by_contra hlt
      push Not at hlt
      rcases hspec.2 with ⟨j, hj⟩ | ⟨_, hnever⟩
      · fin_cases j
        · change p.τ ≤ p.freeFlowX (p.eventStep s₀ m).2
              (p.nextStepDelta (p.eventStep s₀ m).2) 0 at hj
          rw [p.freeFlowX_of_perceivedControl_zero _ 0 hγ0, hm_x0, Real.artanh_zero, add_zero] at hj
          have harg : p.autonomousRate 0 * p.nextStepDelta (p.eventStep s₀ m).2 <
              Real.artanh p.τ := by
            rw [twoPersonPeriod, autonomousPeriod_def] at hlt
            rw [Real.artanh_zero, sub_zero, lt_div_iff₀ hA0] at hlt
            linarith
          have hlt_τ := Real.tanh_strictMono harg
          rw [Real.tanh_artanh (mem_Ioo.mpr ⟨by linarith [p.hτ_pos], p.hτ_lt_one⟩)] at hlt_τ
          linarith
        · exact hno_m hj
      · have := hnever 0 p.twoPersonPeriod (le_of_lt hT_pos)
        linarith
    have hδ_eq : p.nextStepDelta (p.eventStep s₀ m).2 = p.twoPersonPeriod :=
      le_antisymm hδ_le hδ_ge
    have hact0_m : p.τ ≤ p.freeFlowX (p.eventStep s₀ m).2
        (p.nextStepDelta (p.eventStep s₀ m).2) 0 := by
      rw [hδ_eq]
      exact le_of_eq hx0_T.symm
    rw [p.eventStep_succ s₀ m]
    dsimp only
    rw [resetState_x, resetState_y, resetState_y, freeFlowState_x, freeFlowState_y]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hm_t, hδ_eq, Nat.cast_add, Nat.cast_one]
      ring
    · split_ifs
      rfl
    · split_ifs
      rfl
    · split_ifs with hge
      · exact absurd hge hno_m
      · simp [freeFlowY_def, hm_y1]
  induction k, hk using Nat.le_induction with
  | base =>
    have hs₀_lt : ∀ j : Fin 2, s₀.x j < p.τ := fun j ↦ by
      fin_cases j
      · change s₀.x 0 < p.τ; rw [h₃.1]; exact p.hτ_pos
      · exact h₄
    have hreset_s₀ : p.resetState s₀ = s₀ := p.resetState_eq_self hs₀_lt
    have hno_zero : ¬ p.ActsAtStep s₀ 1 0 := hno2 0 (Nat.zero_lt_one)
    exact hstep 0 (by simp [eventStep_zero]) (by simp [eventStep_zero, hreset_s₀, h₃.1])
      (by simp [eventStep_zero, hreset_s₀, h₃.2.2]) hno_zero
  | succ k hk ih =>
    obtain ⟨iht, ihx0, _, ihy1⟩ := ih (fun m hm ↦ hno2 m (Nat.lt_succ_of_lt hm))
    exact hstep k iht ihx0 ihy1 (hno2 k (Nat.lt_succ_self k))

/-- **Proposition 6 (global hybrid trajectory form, `Prop:explicitSolution`)**: for $k \ge 1$, if
individual 2 has not acted on steps $0, \dots, k - 1$, then on $[kT, \min((k+1)T, t^*))$, the
hybrid trajectory component $x_2(kT +
  t)$ agrees with `p.twoPersonStepFun t ((p.eventStep s₀ k).2.x 1)`. -/
theorem twoPerson_hybridTrajectory_explicitSolution (p : TPBParams 2) (s₀ : TPBState 2)
    (hr : 0 < p.r) (hσC : 0 < p.σC) (hμC : 0 < p.μC)
    (h₁ : 0 < p.σA * p.α 0 - p.σS * p.μS)
    (h₃ : s₀.x 0 = 0 ∧ s₀.y 0 = 0 ∧ s₀.y 1 = 0)
    (h₄ : s₀.x 1 < p.τ) {k : ℕ} (hk : 1 ≤ k)
    (hno2 : ∀ m < k, ¬ p.ActsAtStep s₀ 1 m) {t : ℝ} (ht0 : 0 ≤ t)
    (ht_lt : t < min p.twoPersonPeriod (p.nextStepDelta (p.eventStep s₀ k).2)) :
    (p.hybridTrajectory s₀ ((k : ℝ) * p.twoPersonPeriod + t)).x 1 =
      p.twoPersonStepFun t ((p.eventStep s₀ k).2.x 1) := by
  obtain ⟨ht_k, _, hy0_k, _⟩ :=
    p.twoPerson_periodic_before_second_acts s₀ hσC hμC h₁ h₃ h₄ hk hno2
  have hT_pos : 0 < p.twoPersonPeriod := p.twoPersonPeriod_pos hσC hμC h₁
  have hnonneg : 0 ≤ (k : ℝ) * p.twoPersonPeriod + t := by positivity
  have hk1 : (p.eventStep s₀ k).1 ≤ (k : ℝ) * p.twoPersonPeriod + t := by
    rw [ht_k]; linarith
  have hk2 : (k : ℝ) * p.twoPersonPeriod + t < (p.eventStep s₀ (k + 1)).1 := by
    rw [p.eventStep_succ s₀ k]; dsimp only
    rw [ht_k]
    linarith [(lt_min_iff.mp ht_lt).2]
  rw [p.hybridTrajectory_on_interval s₀ hnonneg hk1 hk2, freeFlowState_x]
  have hdiff : (k : ℝ) * p.twoPersonPeriod + t - (p.eventStep s₀ k).1 = t := by
    rw [ht_k]; ring
  rw [hdiff]
  exact p.twoPerson_explicitSolution hr (p.eventStep s₀ k).2 hy0_k t

/-! ### Section 3.2: Scalar Period Invariant $M$ (`Prop: invariant`) -/

/-- Scalar period invariant $M = A_2 T + B e^{-rT} + C e^{-2rT} - B - C$ (Section 3.2). -/
noncomputable def twoPersonInvariant (p : TPBParams 2) : ℝ :=
  let T := p.twoPersonPeriod
  p.autonomousRate 1 * T + p.twoPersonB * Real.exp (-p.r * T) +
    p.twoPersonC * Real.exp (-2 * p.r * T) - p.twoPersonB - p.twoPersonC

theorem twoPersonInvariant_def (p : TPBParams 2) :
    p.twoPersonInvariant =
      p.autonomousRate 1 * p.twoPersonPeriod + p.twoPersonB * Real.exp (-p.r * p.twoPersonPeriod) +
        p.twoPersonC * Real.exp (-2 * p.r * p.twoPersonPeriod) - p.twoPersonB - p.twoPersonC :=
  rfl

lemma twoPersonPhase_period (p : TPBParams 2) (u₀ : ℝ) :
    p.twoPersonPhase p.twoPersonPeriod u₀ = p.twoPersonInvariant + Real.artanh u₀ := by
  simp only [twoPersonPhase, twoPersonInvariant, twoPersonD]
  ring

/-- **Proposition 7** (`Prop: invariant`): for every initial intention $u_0 \in (-1, 1)$, the net
change $x_2(T; u_0) - u_0$ over one period $T$ of individual 1 has the exact same sign as the
scalar invariant $M$:
- $u_0 < x_2(T; u_0) \iff M > 0$,
- $u_0 = x_2(T; u_0) \iff M = 0$,
- $x_2(T; u_0) < u_0 \iff M < 0$. -/
theorem twoPerson_invariant_trichotomy (p : TPBParams 2) {u₀ : ℝ}
    (hu₀_gt : -1 < u₀) (hu₀_lt : u₀ < 1) :
    (u₀ < p.twoPersonStepFun p.twoPersonPeriod u₀ ↔ 0 < p.twoPersonInvariant) ∧
    (u₀ = p.twoPersonStepFun p.twoPersonPeriod u₀ ↔ p.twoPersonInvariant = 0) ∧
    (p.twoPersonStepFun p.twoPersonPeriod u₀ < u₀ ↔ p.twoPersonInvariant < 0) := by
  have hu₀_eq : u₀ = Real.tanh (Real.artanh u₀) :=
    (Real.tanh_artanh (mem_Ioo.mpr ⟨hu₀_gt, hu₀_lt⟩)).symm
  have hstep_eq : p.twoPersonStepFun p.twoPersonPeriod u₀ =
      Real.tanh (p.twoPersonInvariant + Real.artanh u₀) := by
    rw [twoPersonStepFun, twoPersonPhase_period]
  refine ⟨?_, ?_, ?_⟩
  · rw [hstep_eq]
    conv_lhs => rw [hu₀_eq]
    rw [Real.tanh_strictMono.lt_iff_lt]
    simp only [Real.artanh_tanh]
    constructor <;> intro h <;> linarith
  · rw [hstep_eq]
    conv_lhs => rw [hu₀_eq]
    rw [Real.tanh_strictMono.injective.eq_iff]
    simp only [Real.artanh_tanh]
    constructor <;> intro h <;> linarith
  · rw [hstep_eq]
    conv_lhs => rw [hu₀_eq]
    rw [Real.tanh_strictMono.lt_iff_lt]
    simp only [Real.artanh_tanh]
    constructor <;> intro h <;> linarith

/-- **Proposition 7 (independence form, `Prop: invariant`)**: for any $u_0, v_0 \in (-1, 1)$,
the sign relation between the starting intention and the value after one period $T$ is independent
of the starting position. -/
theorem twoPerson_period_sign_independent (p : TPBParams 2) {u₀ v₀ : ℝ}
    (hu₀_gt : -1 < u₀) (hu₀_lt : u₀ < 1) (hv₀_gt : -1 < v₀) (hv₀_lt : v₀ < 1) :
    (u₀ < p.twoPersonStepFun p.twoPersonPeriod u₀ →
      v₀ < p.twoPersonStepFun p.twoPersonPeriod v₀) ∧
    (u₀ = p.twoPersonStepFun p.twoPersonPeriod u₀ →
      v₀ = p.twoPersonStepFun p.twoPersonPeriod v₀) ∧
    (p.twoPersonStepFun p.twoPersonPeriod u₀ < u₀ →
      p.twoPersonStepFun p.twoPersonPeriod v₀ < v₀) := by
  have hu := p.twoPerson_invariant_trichotomy hu₀_gt hu₀_lt
  have hv := p.twoPerson_invariant_trichotomy hv₀_gt hv₀_lt
  exact ⟨fun h ↦ hv.1.mpr (hu.1.mp h), fun h ↦ hv.2.1.mpr (hu.2.1.mp h),
    fun h ↦ hv.2.2.mpr (hu.2.2.mp h)⟩

/-! ### Appendix A (`app:criticalpoint`) and Section 3.3 Partial-Action Classification -/

/-- Critical time
$t_{\text{crit}} = -\frac{1}{r}\ln\left(\mu_S - \frac{\sigma_A \alpha_2}{\sigma_S}\right)$
within a period where $\dot{x}_2 = 0$ (Appendix A, `app:criticalpoint`). -/
noncomputable def twoPersonCriticalTime (p : TPBParams 2) : ℝ :=
  -(1 / p.r) * Real.log (p.μS - p.σA * p.α 1 / p.σS)

theorem twoPersonCriticalTime_def (p : TPBParams 2) :
    p.twoPersonCriticalTime = -(1 / p.r) * Real.log (p.μS - p.σA * p.α 1 / p.σS) := rfl

lemma hasDerivAt_twoPersonPhase (p : TPBParams 2) (hr : 0 < p.r) (u₀ s : ℝ) :
    HasDerivAt (fun v ↦ p.twoPersonPhase v u₀)
      ((p.σA * p.α 1 + p.σS * (Real.exp (-p.r * s) - p.μS)) *
        (p.σC * (Real.exp (-p.r * s) + p.μC))) s := by
  have hr_ne : p.r ≠ 0 := ne_of_gt hr
  have h2r_ne : 2 * p.r ≠ 0 := by positivity
  have h1 : HasDerivAt (fun v ↦ p.autonomousRate 1 * v) (p.autonomousRate 1) s := by
    simpa using (hasDerivAt_id s).const_mul (p.autonomousRate 1)
  have he1 : HasDerivAt (fun v ↦ Real.exp (-p.r * v)) (Real.exp (-p.r * s) * (-p.r)) s := by
    simpa using ((hasDerivAt_id s).const_mul (-p.r)).exp
  have he2 : HasDerivAt (fun v ↦ Real.exp (-2 * p.r * v))
      (Real.exp (-2 * p.r * s) * (-2 * p.r)) s := by
    simpa using ((hasDerivAt_id s).const_mul (-2 * p.r)).exp
  have hd := ((h1.add (he1.const_mul p.twoPersonB)).add
    (he2.const_mul p.twoPersonC)).add_const (p.twoPersonD u₀)
  have hexp_sq : Real.exp (-p.r * s) ^ 2 = Real.exp (-2 * p.r * s) := by
    rw [← Real.exp_nat_mul]; ring_nf
  convert hd using 1
  · funext v
    simp [twoPersonPhase]
  · rw [autonomousRate_def, twoPersonB, twoPersonC]
    field_simp [hr_ne, h2r_ne]
    have hsq : Real.exp (-(p.r * s)) ^ 2 = Real.exp (-(p.r * s * 2)) := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [← hsq]
    ring

/-- **Appendix A** (`app:criticalpoint`): when $r > 0$, $\sigma_A \alpha_2 - \sigma_S \mu_S < 0$,
and $\sigma_A \alpha_2 + \sigma_S(1 - \mu_S) > 0$, the critical time $t_{\text{crit}}$ satisfies
$t_{\text{crit}} > 0$ and $\sigma_A \alpha_2 + \sigma_S(e^{-r t_{\text{crit}}} - \mu_S) = 0$;
moreover, $t \mapsto x_2(t; u_0)$ is nondecreasing on $[0, t_{\text{crit}}]$ and nonincreasing on
$[t_{\text{crit}}, \infty)$, attaining its global maximum on $[0, \infty)$ at
$t = t_{\text{crit}}$. -/
theorem twoPersonCriticalTime_spec (p : TPBParams 2) (hr : 0 < p.r)
    (h₂_neg : p.σA * p.α 1 - p.σS * p.μS < 0)
    (h₂_pos_nudge : 0 < p.σA * p.α 1 + p.σS * (1 - p.μS)) :
    0 < p.twoPersonCriticalTime ∧
    p.σA * p.α 1 + p.σS * (Real.exp (-p.r * p.twoPersonCriticalTime) - p.μS) = 0 ∧
    ∀ u₀ : ℝ, ∀ t : ℝ, 0 ≤ t →
      p.twoPersonStepFun t u₀ ≤ p.twoPersonStepFun p.twoPersonCriticalTime u₀ := by
  have hσS_pos : 0 < p.σS := by
    by_contra hle
    push Not at hle
    have h0 : p.σS = 0 := le_antisymm hle p.hσS
    rw [h0] at h₂_neg h₂_pos_nudge
    linarith
  have hσS_ne : p.σS ≠ 0 := ne_of_gt hσS_pos
  have hr_ne : p.r ≠ 0 := ne_of_gt hr
  set q : ℝ := p.μS - p.σA * p.α 1 / p.σS
  have hq_pos : 0 < q := by
    unfold q
    rw [sub_pos, div_lt_iff₀ hσS_pos]
    linarith
  have hq_lt_one : q < 1 := by
    unfold q
    rw [sub_lt_comm, lt_div_iff₀ hσS_pos]
    linarith
  have htcrit_pos : 0 < p.twoPersonCriticalTime := by
    unfold twoPersonCriticalTime
    have hlog_neg : Real.log q < 0 := Real.log_neg hq_pos hq_lt_one
    have h1r_pos : 0 < 1 / p.r := div_pos zero_lt_one hr
    nlinarith
  have hexp_tcrit : Real.exp (-p.r * p.twoPersonCriticalTime) = q := by
    unfold twoPersonCriticalTime
    have harg : -p.r * (-(1 / p.r) * Real.log q) = Real.log q := by
      field_simp [hr_ne]
    rw [harg, Real.exp_log hq_pos]
  have hroot : p.σA * p.α 1 + p.σS * (Real.exp (-p.r * p.twoPersonCriticalTime) - p.μS) = 0 := by
    rw [hexp_tcrit]
    unfold q
    field_simp [hσS_ne]
    ring
  refine ⟨htcrit_pos, hroot, fun u₀ t ht0 ↦ ?_⟩
  apply Real.tanh_strictMono.monotone
  have hderiv := p.hasDerivAt_twoPersonPhase hr u₀
  have hcont : Continuous (fun v ↦ p.twoPersonPhase v u₀) := by
    unfold twoPersonPhase
    fun_prop
  by_cases hle : t ≤ p.twoPersonCriticalTime
  · have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t p.twoPersonCriticalTime)
      hcont.continuousOn
      (fun s _ ↦ (hderiv s).hasDerivWithinAt.mono interior_subset)
      (fun s hs ↦ by
        have hexp_ge : q ≤ Real.exp (-p.r * s) := by
          rw [← hexp_tcrit, Real.exp_le_exp]
          nlinarith [(interior_subset hs).2, hr]
        have hf1 : 0 ≤ p.σA * p.α 1 + p.σS * (Real.exp (-p.r * s) - p.μS) := by
          have : q - p.μS = -(p.σA * p.α 1 / p.σS) := by unfold q; ring
          have hsub : -(p.σA * p.α 1 / p.σS) ≤ Real.exp (-p.r * s) - p.μS := by linarith
          have hmul := mul_le_mul_of_nonneg_left hsub (le_of_lt hσS_pos)
          rw [mul_neg, mul_div_cancel₀ _ hσS_ne] at hmul
          linarith
        have hf2 : 0 ≤ p.σC * (Real.exp (-p.r * s) + p.μC) :=
          mul_nonneg p.hσC (by linarith [Real.exp_nonneg (-p.r * s), p.hμC])
        exact mul_nonneg hf1 hf2)
    exact hmono (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle
  · push Not at hle
    have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc p.twoPersonCriticalTime t)
      hcont.continuousOn
      (fun s _ ↦ (hderiv s).hasDerivWithinAt.mono interior_subset)
      (fun s hs ↦ by
        have hexp_le : Real.exp (-p.r * s) ≤ q := by
          rw [← hexp_tcrit, Real.exp_le_exp]
          nlinarith [(interior_subset hs).1, hr]
        have hf1 : p.σA * p.α 1 + p.σS * (Real.exp (-p.r * s) - p.μS) ≤ 0 := by
          have hsub : Real.exp (-p.r * s) - p.μS ≤ -(p.σA * p.α 1 / p.σS) := by
            unfold q at hexp_le; linarith
          have hmul := mul_le_mul_of_nonneg_left hsub (le_of_lt hσS_pos)
          rw [mul_neg, mul_div_cancel₀ _ hσS_ne] at hmul
          linarith
        have hf2 : 0 ≤ p.σC * (Real.exp (-p.r * s) + p.μC) :=
          mul_nonneg p.hσC (by linarith [Real.exp_nonneg (-p.r * s), p.hμC])
        exact mul_nonpos_of_nonpos_of_nonneg hf1 hf2)
    exact hanti (left_mem_Icc.mpr (le_of_lt hle)) (right_mem_Icc.mpr (le_of_lt hle)) (le_of_lt hle)

/-- **Appendix A** (`app:criticalpoint`): when $M \le 0$ and the nudge derivative at $t = 0^+$ is
positive, the critical time satisfies $t_{\text{crit}} < T$. -/
theorem twoPersonCriticalTime_lt_period_of_invariant_nonpos (p : TPBParams 2)
    (hr : 0 < p.r) (hσC : 0 < p.σC) (hμC : 0 < p.μC)
    (h₁ : 0 < p.σA * p.α 0 - p.σS * p.μS)
    (h₂_neg : p.σA * p.α 1 - p.σS * p.μS < 0)
    (h₂_pos_nudge : 0 < p.σA * p.α 1 + p.σS * (1 - p.μS))
    (hM : p.twoPersonInvariant ≤ 0) :
    p.twoPersonCriticalTime < p.twoPersonPeriod := by
  have hT_pos : 0 < p.twoPersonPeriod := p.twoPersonPeriod_pos hσC hμC h₁
  obtain ⟨_, hroot, _⟩ := p.twoPersonCriticalTime_spec hr h₂_neg h₂_pos_nudge
  have hσS_pos : 0 < p.σS := by
    by_contra hle
    push Not at hle
    have h0 : p.σS = 0 := le_antisymm hle p.hσS
    rw [h0] at h₂_neg h₂_pos_nudge
    linarith
  by_contra hle
  push Not at hle
  have hcont : Continuous (fun v ↦ p.twoPersonPhase v 0) := by
    unfold twoPersonPhase
    fun_prop
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun v ↦ p.twoPersonPhase v 0)
    (fun s ↦ (p.σA * p.α 1 + p.σS * (Real.exp (-p.r * s) - p.μS)) *
      (p.σC * (Real.exp (-p.r * s) + p.μC)))
    hT_pos hcont.continuousOn (fun s _ ↦ p.hasDerivAt_twoPersonPhase hr 0 s)
  have hphase0 : p.twoPersonPhase 0 0 = 0 := by
    simp [twoPersonPhase, twoPersonD, Real.artanh_zero]
  have hphaseT : p.twoPersonPhase p.twoPersonPeriod 0 = p.twoPersonInvariant := by
    rw [twoPersonPhase_period, Real.artanh_zero, add_zero]
  rw [hphaseT, hphase0, sub_zero, sub_zero] at hslope
  have hexp_lt : Real.exp (-p.r * p.twoPersonCriticalTime) < Real.exp (-p.r * c) := by
    rw [Real.exp_lt_exp]
    have hc_lt : c < p.twoPersonCriticalTime := lt_of_lt_of_le hc.2 hle
    nlinarith
  have hf1 : 0 < p.σA * p.α 1 + p.σS * (Real.exp (-p.r * c) - p.μS) := by
    nlinarith [hroot, hσS_pos]
  have hf2 : 0 < p.σC * (Real.exp (-p.r * c) + p.μC) :=
    mul_pos hσC (by linarith [Real.exp_pos (-p.r * c), p.hμC])
  have hdiv_pos : 0 < p.twoPersonInvariant / p.twoPersonPeriod := by
    rw [← hslope]
    exact mul_pos hf1 hf2
  have hM_pos : 0 < p.twoPersonInvariant := (div_pos_iff_of_pos_right hT_pos).mp hdiv_pos
  linarith

/-- Equal nudge components $y_i = y_j$ induce equal perceived-control coefficients
$\gamma_i(y) = \gamma_j(y)$. -/
theorem perceivedControl_eq_of_y_eq {n : ℕ} (p : TPBParams n) (y : Fin n → ℝ) {i j : Fin n}
    (hy : y i = y j) :
    p.perceivedControl y i = p.perceivedControl y j := by
  rw [perceivedControl_def, perceivedControl_def]
  split_ifs with hn
  · rfl
  · congr 1
    have hsum_i : ∑ l ∈ Finset.univ.erase i, y l + y i = ∑ l : Fin n, y l :=
      Finset.sum_erase_add Finset.univ y (Finset.mem_univ i)
    have hsum_j : ∑ l ∈ Finset.univ.erase j, y l + y j = ∑ l : Fin n, y l :=
      Finset.sum_erase_add Finset.univ y (Finset.mem_univ j)
    linarith

/-- **Proposition 8** (`startsHigher`): if $\alpha_i = \alpha_j$, $\gamma_i(0) = \gamma_j(0)$, and
$x_i(0) \ge x_j(0)$, then $x_i(t) \ge x_j(t)$ for all $t \ge 0$ before either acts. -/
theorem freeFlowX_mono_of_eq_alpha {n : ℕ} (p : TPBParams n) (s : TPBState n) {i j : Fin n}
    (hα_eq : p.α i = p.α j) (hγ_eq : p.perceivedControl s.y i = p.perceivedControl s.y j)
    (hx_ge : s.x j ≤ s.x i) {t : ℝ} (ht : 0 ≤ t) :
    p.freeFlowX s t j ≤ p.freeFlowX s t i :=
  p.freeFlowX_le_of_eq_perceivedControl s (le_of_eq hα_eq.symm) hx_ge hγ_eq.symm ht

/-- **Proposition 8 (same-individual state monotonicity, `startsHigher`)**: for any two states
$s_1, s_2$ with equal nudge vectors $s_1.y = s_2.y$ and $s_1.x_i \le s_2.x_i$, the action-free
flow preserves order: $x_i(t; s_1) \le x_i(t; s_2)$ for all $t \ge 0$. -/
theorem freeFlowX_mono_left {n : ℕ} (p : TPBParams n) {s₁ s₂ : TPBState n}
    (hy : s₁.y = s₂.y) {i : Fin n} (hx : s₁.x i ≤ s₂.x i) {t : ℝ} (_ht : 0 ≤ t) :
    p.freeFlowX s₁ t i ≤ p.freeFlowX s₂ t i := by
  rw [freeFlowX_def, freeFlowX_def, hy]
  apply Real.tanh_strictMono.monotone
  have hartanh := Real.artanh_le_artanh (s₁.hx_gt i) (s₂.hx_lt i) hx
  linarith

/-- **Proposition 8 (global hybrid trajectory form, `startsHigher`)**: if $\alpha_i = \alpha_j$,
$y_i(t_0) = y_j(t_0)$, $x_i(t_0) \ge x_j(t_0)$, and neither $i$ nor $j$ acts on $[t_0, t_1]$, then
$x_i(t) \ge x_j(t)$ for all $t \in [t_0, t_1]$. -/
theorem hybridTrajectory_mono_of_eq_alpha {n : ℕ} (p : TPBParams n) (s₀ : TPBState n)
    {i j : Fin n} {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (_ht₀_le : t₀ ≤ t₁)
    (hα_eq : p.α i = p.α j)
    (hy_eq : (p.hybridTrajectory s₀ t₀).y i = (p.hybridTrajectory s₀ t₀).y j)
    (hx_ge : (p.hybridTrajectory s₀ t₀).x j ≤ (p.hybridTrajectory s₀ t₀).x i)
    (hno_act : ∀ t ∈ Icc t₀ t₁, ¬ p.ActsAtTime s₀ i t ∧ ¬ p.ActsAtTime s₀ j t) :
    ∀ t ∈ Icc t₀ t₁, (p.hybridTrajectory s₀ t).x j ≤ (p.hybridTrajectory s₀ t).x i := by
  obtain ⟨k₀, hk₀_1, hk₀_2⟩ := p.exists_eventStep_bracket s₀ ht₀
  have htraj_t₀ : p.hybridTrajectory s₀ t₀ =
      p.freeFlowState (p.eventStep s₀ k₀).2 (sub_nonneg.mpr hk₀_1) :=
    p.hybridTrajectory_on_interval s₀ ht₀ hk₀_1 hk₀_2
  have hγ_t₀ : p.perceivedControl (p.hybridTrajectory s₀ t₀).y i =
      p.perceivedControl (p.hybridTrajectory s₀ t₀).y j :=
    p.perceivedControl_eq_of_y_eq _ hy_eq
  have hstep_inv : ∀ m : ℕ, (p.eventStep s₀ (k₀ + 1 + m)).1 ≤ t₁ →
      (p.eventStep s₀ (k₀ + 1 + m)).2.x j ≤ (p.eventStep s₀ (k₀ + 1 + m)).2.x i ∧
      (p.eventStep s₀ (k₀ + 1 + m)).2.y i = (p.eventStep s₀ (k₀ + 1 + m)).2.y j := by
    intro m
    induction m with
    | zero =>
      intro hm_le
      have hmem : (p.eventStep s₀ (k₀ + 1)).1 ∈ Icc t₀ t₁ := ⟨le_of_lt hk₀_2, hm_le⟩
      have hno := hno_act _ hmem
      have hnoi : ¬ p.ActsAtStep s₀ i k₀ := fun hact ↦ hno.1 ⟨k₀, rfl, hact⟩
      have hnoj : ¬ p.ActsAtStep s₀ j k₀ := fun hact ↦ hno.2 ⟨k₀, rfl, hact⟩
      have htime : (p.eventStep s₀ (k₀ + 1)).1 =
          (p.eventStep s₀ k₀).1 + p.nextStepDelta (p.eventStep s₀ k₀).2 := by
        rw [p.eventStep_succ s₀ k₀]
      have hsplit : p.nextStepDelta (p.eventStep s₀ k₀).2 =
          (t₀ - (p.eventStep s₀ k₀).1) + ((p.eventStep s₀ (k₀ + 1)).1 - t₀) := by
        linarith
      have hrem_nonneg : 0 ≤ (p.eventStep s₀ (k₀ + 1)).1 - t₀ := sub_nonneg.mpr (le_of_lt hk₀_2)
      have hx_eq_i : p.freeFlowX (p.eventStep s₀ k₀).2 (p.nextStepDelta (p.eventStep s₀ k₀).2) i =
          p.freeFlowX (p.hybridTrajectory s₀ t₀) ((p.eventStep s₀ (k₀ + 1)).1 - t₀) i := by
        rw [hsplit, p.freeFlowX_add _ (sub_nonneg.mpr hk₀_1), ← htraj_t₀]
      have hx_eq_j : p.freeFlowX (p.eventStep s₀ k₀).2 (p.nextStepDelta (p.eventStep s₀ k₀).2) j =
          p.freeFlowX (p.hybridTrajectory s₀ t₀) ((p.eventStep s₀ (k₀ + 1)).1 - t₀) j := by
        rw [hsplit, p.freeFlowX_add _ (sub_nonneg.mpr hk₀_1), ← htraj_t₀]
      have hy_eq_i : p.freeFlowY (p.eventStep s₀ k₀).2 (p.nextStepDelta (p.eventStep s₀ k₀).2) i =
          p.freeFlowY (p.hybridTrajectory s₀ t₀) ((p.eventStep s₀ (k₀ + 1)).1 - t₀) i := by
        rw [hsplit, p.freeFlowY_add _ (sub_nonneg.mpr hk₀_1), ← htraj_t₀]
      have hy_eq_j : p.freeFlowY (p.eventStep s₀ k₀).2 (p.nextStepDelta (p.eventStep s₀ k₀).2) j =
          p.freeFlowY (p.hybridTrajectory s₀ t₀) ((p.eventStep s₀ (k₀ + 1)).1 - t₀) j := by
        rw [hsplit, p.freeFlowY_add _ (sub_nonneg.mpr hk₀_1), ← htraj_t₀]
      rw [ActsAtStep_iff] at hnoi hnoj
      rw [p.eventStep_succ s₀ k₀]
      dsimp only
      rw [resetState_x, resetState_x, resetState_y, resetState_y, freeFlowState_x, freeFlowState_y]
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnoi h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hnoj h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hnoi h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hnoj h))]
      refine ⟨?_, ?_⟩
      · rw [hx_eq_i, hx_eq_j]
        exact p.freeFlowX_mono_of_eq_alpha _ hα_eq hγ_t₀ hx_ge hrem_nonneg
      · rw [hy_eq_i, hy_eq_j, freeFlowY_def, freeFlowY_def, hy_eq]
    | succ m ih =>
      intro hm_le
      set k := k₀ + 1 + m
      have hk_succ : k₀ + 1 + (m + 1) = k + 1 := by omega
      rw [hk_succ] at hm_le ⊢
      have hk_le : (p.eventStep s₀ k).1 ≤ t₁ :=
        le_trans ((p.eventStep_time_strictMono s₀).monotone (Nat.le_succ k)) hm_le
      obtain ⟨ihx, ihy⟩ := ih hk_le
      have hk_ge_t₀ : t₀ ≤ (p.eventStep s₀ (k + 1)).1 :=
        le_trans (le_of_lt hk₀_2) ((p.eventStep_time_strictMono s₀).monotone (by omega))
      have hno := hno_act _ ⟨hk_ge_t₀, hm_le⟩
      have hnoi : ¬ p.ActsAtStep s₀ i k := fun hact ↦ hno.1 ⟨k, rfl, hact⟩
      have hnoj : ¬ p.ActsAtStep s₀ j k := fun hact ↦ hno.2 ⟨k, rfl, hact⟩
      have hδ_pos : 0 < p.nextStepDelta (p.eventStep s₀ k).2 :=
        p.nextStepDelta_pos (p.eventStep_state_lt_τ s₀ k)
      have hγ_k : p.perceivedControl (p.eventStep s₀ k).2.y i =
          p.perceivedControl (p.eventStep s₀ k).2.y j :=
        p.perceivedControl_eq_of_y_eq _ ihy
      rw [ActsAtStep_iff] at hnoi hnoj
      rw [p.eventStep_succ s₀ k]
      dsimp only
      rw [resetState_x, resetState_x, resetState_y, resetState_y, freeFlowState_x, freeFlowState_y]
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnoi h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hnoj h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hnoi h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hnoj h))]
      refine ⟨p.freeFlowX_mono_of_eq_alpha _ hα_eq hγ_k ihx (le_of_lt hδ_pos), ?_⟩
      simp only [freeFlowY_def, ihy]
  intro t ht
  have ht_nonneg : 0 ≤ t := le_trans ht₀ ht.1
  obtain ⟨k, hk1, hk2⟩ := p.exists_eventStep_bracket s₀ ht_nonneg
  rw [p.hybridTrajectory_on_interval s₀ ht_nonneg hk1 hk2, freeFlowState_x]
  have hk_ge : k₀ ≤ k := by
    by_contra hlt
    push Not at hlt
    have hmono := (p.eventStep_time_strictMono s₀).monotone (Nat.succ_le_of_lt hlt)
    linarith [ht.1]
  rcases eq_or_lt_of_le hk_ge with hk_eq | hk_gt
  · rw [← hk_eq]
    have hsplit : t - (p.eventStep s₀ k₀).1 = (t₀ - (p.eventStep s₀ k₀).1) + (t - t₀) := by ring
    rw [hsplit, p.freeFlowX_add _ (sub_nonneg.mpr hk₀_1), p.freeFlowX_add _ (sub_nonneg.mpr hk₀_1),
      ← htraj_t₀]
    exact p.freeFlowX_mono_of_eq_alpha _ hα_eq hγ_t₀ hx_ge (sub_nonneg.mpr ht.1)
  · set m := k - (k₀ + 1)
    have hm_eq : k₀ + 1 + m = k := by omega
    have hk_le_t₁ : (p.eventStep s₀ (k₀ + 1 + m)).1 ≤ t₁ := by
      rw [hm_eq]; exact le_trans hk1 ht.2
    obtain ⟨hx_k, hy_k⟩ := hstep_inv m hk_le_t₁
    rw [hm_eq] at hx_k hy_k
    have hγ_k : p.perceivedControl (p.eventStep s₀ k).2.y i =
        p.perceivedControl (p.eventStep s₀ k).2.y j :=
      p.perceivedControl_eq_of_y_eq _ hy_k
    exact p.freeFlowX_mono_of_eq_alpha _ hα_eq hγ_k hx_k (sub_nonneg.mpr hk1)

/-- **Corollaries 5 & 6** (`Cor: partialAction1`, `Cor:PartialActionFull`): under $(h_1)$–$(h_4)$,
$r > 0, \sigma_C > 0, \mu_C > 0$, and $M \le 0$, if individual 2 remains strictly below $\tau$
during its first nudged period $[T, 2T]$, then individual 2 never acts on $[0, \infty)$ while
individual 1 acts infinitely often, so the system is in the partial-action regime
(`p.IsPartialAction s₀`). -/
theorem twoPerson_partialAction_of_subthreshold (p : TPBParams 2) (s₀ : TPBState 2)
    (hr : 0 < p.r) (hσC : 0 < p.σC) (hμC : 0 < p.μC)
    (h₁ : 0 < p.σA * p.α 0 - p.σS * p.μS)
    (h₂ : p.σA * p.α 1 - p.σS * p.μS ≤ 0)
    (h₃ : s₀.x 0 = 0 ∧ s₀.y 0 = 0 ∧ s₀.y 1 = 0)
    (h₄ : s₀.x 1 < p.τ)
    (hM : p.twoPersonInvariant ≤ 0)
    (hsub_first : ∀ t ∈ Icc 0 p.twoPersonPeriod,
      p.twoPersonStepFun t ((p.eventStep s₀ 1).2.x 1) < p.τ) :
    p.NeverActs s₀ 1 ∧ p.IsPartialAction s₀ := by
  have hT_pos : 0 < p.twoPersonPeriod := p.twoPersonPeriod_pos hσC hμC h₁
  have hA0 : 0 < p.autonomousRate 0 := (p.autonomousRate_pos_iff_of_pos 0 hσC hμC).mpr h₁
  obtain ⟨_, _, hno1_0, _, _, _, _, _, hx1_1_le⟩ :=
    p.twoPerson_first_period_step s₀ hσC hμC h₁ h₂ h₃ h₄
  have hnever1 : p.NeverActs s₀ 1 := by
    have hbound : ∀ k : ℕ, (∀ m < k, ¬ p.ActsAtStep s₀ 1 m) ∧
        (1 ≤ k → (p.eventStep s₀ k).2.x 1 ≤ (p.eventStep s₀ 1).2.x 1) := by
      intro k
      induction k with
      | zero =>
        exact ⟨fun m hm ↦ absurd hm (Nat.not_lt_zero m), fun hk ↦ absurd hk (by omega)⟩
      | succ k ih =>
        obtain ⟨ih_no, ih_x⟩ := ih
        by_cases hk0 : k = 0
        · subst hk0
          exact ⟨fun m hm ↦ by
            have : m = 0 := by omega
            subst this; exact hno1_0, fun _ ↦ le_rfl⟩
        · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
          have hxk_le : (p.eventStep s₀ k).2.x 1 ≤ (p.eventStep s₀ 1).2.x 1 := ih_x hk1
          obtain ⟨_, hx0_k, hy0_k, hy1_k⟩ :=
            p.twoPerson_periodic_before_second_acts s₀ hσC hμC h₁ h₃ h₄ hk1 ih_no
          have hγ0_k : p.perceivedControl (p.eventStep s₀ k).2.y 0 = 0 := by
            rw [perceivedControl_two_zero, hy1_k]
          have hmono_u : ∀ t : ℝ,
              p.twoPersonStepFun t ((p.eventStep s₀ k).2.x 1) ≤
                p.twoPersonStepFun t ((p.eventStep s₀ 1).2.x 1) := by
            intro t
            apply Real.tanh_strictMono.monotone
            simp only [twoPersonPhase, twoPersonD]
            have hartanh := Real.artanh_le_artanh
              ((p.eventStep s₀ k).2.hx_gt 1) ((p.eventStep s₀ 1).2.hx_lt 1) hxk_le
            linarith
          have hno_k : ¬ p.ActsAtStep s₀ 1 k := by
            rw [ActsAtStep_iff]
            have hδ_le : p.nextStepDelta (p.eventStep s₀ k).2 ≤ p.twoPersonPeriod := by
              have hx0_T : p.freeFlowX (p.eventStep s₀ k).2 p.twoPersonPeriod 0 = p.τ := by
                rw [p.freeFlowX_of_perceivedControl_zero _ 0 hγ0_k, hx0_k, Real.artanh_zero,
                  add_zero, twoPersonPeriod, autonomousPeriod_def, Real.artanh_zero, sub_zero,
                  mul_div_cancel₀ _ (ne_of_gt hA0)]
                exact Real.tanh_artanh (mem_Ioo.mpr ⟨by linarith [p.hτ_pos], p.hτ_lt_one⟩)
              have hspec := p.nextStepDelta_spec (p.eventStep_state_lt_τ s₀ k)
              by_contra hgt
              push Not at hgt
              exact not_lt_of_ge (le_of_eq hx0_T.symm) (hspec.1 _ (le_of_lt hT_pos) hgt 0)
            rw [p.twoPerson_explicitSolution hr _ hy0_k]
            have hδ_nonneg : 0 ≤ p.nextStepDelta (p.eventStep s₀ k).2 :=
              le_of_lt (p.nextStepDelta_pos (p.eventStep_state_lt_τ s₀ k))
            have hlt := hsub_first _ ⟨hδ_nonneg, hδ_le⟩
            exact not_le.mpr (lt_of_le_of_lt (hmono_u _) hlt)
          have hno_all : ∀ m < k + 1, ¬ p.ActsAtStep s₀ 1 m := by
            intro m hm
            by_cases hmk : m < k
            · exact ih_no m hmk
            · have : m = k := by omega
              subst this; exact hno_k
          obtain ⟨ht_k1, _, _, _⟩ :=
            p.twoPerson_periodic_before_second_acts s₀ hσC hμC h₁ h₃ h₄ (by omega) hno_all
          have hδ_k : p.nextStepDelta (p.eventStep s₀ k).2 = p.twoPersonPeriod := by
            have ht_k :=
              (p.twoPerson_periodic_before_second_acts s₀ hσC hμC h₁ h₃ h₄ hk1 ih_no).1
            rw [p.eventStep_succ s₀ k] at ht_k1
            rw [ht_k, Nat.cast_add, Nat.cast_one] at ht_k1
            linarith
          have hxk1_le : (p.eventStep s₀ (k + 1)).2.x 1 ≤ (p.eventStep s₀ 1).2.x 1 := by
            rw [p.eventStep_succ s₀ k]
            dsimp only
            rw [resetState_x, freeFlowState_x]
            split_ifs with hge
            · exact absurd hge hno_k
            · rw [hδ_k, p.twoPerson_explicitSolution hr _ hy0_k]
              have hinv_le := (p.twoPerson_invariant_trichotomy
                ((p.eventStep s₀ k).2.hx_gt 1) ((p.eventStep s₀ k).2.hx_lt 1)).2.2
              have hstep_le : p.twoPersonStepFun p.twoPersonPeriod
                  ((p.eventStep s₀ k).2.x 1) ≤ (p.eventStep s₀ k).2.x 1 := by
                rcases lt_or_eq_of_le hM with hM_lt | hM_eq
                · exact le_of_lt (hinv_le.mpr hM_lt)
                · exact le_of_eq ((p.twoPerson_invariant_trichotomy
                    ((p.eventStep s₀ k).2.hx_gt 1) ((p.eventStep s₀ k).2.hx_lt 1)).2.1.mpr
                    hM_eq).symm
              exact le_trans hstep_le hxk_le
          exact ⟨hno_all, fun _ ↦ hxk1_le⟩
    exact fun k ↦ (hbound (k + 1)).1 k (Nat.lt_succ_self k)
  refine ⟨hnever1, ?_, ?_, ?_⟩
  · exact ⟨0, p.actsInfinitelyOften_of_autonomousRate_pos s₀ 0 h₁ hσC hμC⟩
  · refine ⟨1, fun hinf ↦ ?_⟩
    obtain ⟨_, _, k, _, hk⟩ := hinf 0 le_rfl
    exact hnever1 k hk
  · intro i
    fin_cases i
    · dsimp only; exact Or.inr (p.actsInfinitelyOften_of_autonomousRate_pos s₀ 0 h₁ hσC hμC)
    · dsimp only; exact Or.inl hnever1

/-- Sufficient condition (non-positive nudge derivative
$\sigma_A \alpha_2 + \sigma_S(1 - \mu_S) \le 0$) under which Corollaries 5 & 6 hold unconditionally
for all $s_0.x_1 < \tau$ whenever $r > 0, \sigma_C > 0, \mu_C > 0$, and $M \le 0$. -/
theorem twoPerson_partialAction_of_nonpos_nudge_rate (p : TPBParams 2) (s₀ : TPBState 2)
    (hr : 0 < p.r) (hσC : 0 < p.σC) (hμC : 0 < p.μC)
    (h₁ : 0 < p.σA * p.α 0 - p.σS * p.μS)
    (h₂ : p.σA * p.α 1 - p.σS * p.μS ≤ 0)
    (h₂_nudge : p.σA * p.α 1 + p.σS * (1 - p.μS) ≤ 0)
    (h₃ : s₀.x 0 = 0 ∧ s₀.y 0 = 0 ∧ s₀.y 1 = 0)
    (h₄ : s₀.x 1 < p.τ)
    (hM : p.twoPersonInvariant ≤ 0) :
    p.NeverActs s₀ 1 ∧ p.IsPartialAction s₀ := by
  obtain ⟨_, _, _, _, _, hy0_1, _, _, hx1_1_le⟩ :=
    p.twoPerson_first_period_step s₀ hσC hμC h₁ h₂ h₃ h₄
  refine p.twoPerson_partialAction_of_subthreshold s₀ hr hσC hμC h₁ h₂ h₃ h₄ hM (fun t ht ↦ ?_)
  rw [← p.twoPerson_explicitSolution hr (p.eventStep s₀ 1).2 hy0_1 t]
  apply lt_of_le_of_lt _ (lt_of_le_of_lt hx1_1_le h₄)
  have hcont : Continuous (fun v ↦ p.freeFlowX (p.eventStep s₀ 1).2 v 1) :=
    (p.contDiff_freeFlowX (p.eventStep s₀ 1).2 1).continuous
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) hcont.continuousOn
    (fun s _ ↦ ((p.hasDerivAt_freeFlowX (p.eventStep s₀ 1).2 1 s).hasDerivWithinAt).mono
      interior_subset)
    (fun s hs ↦ by
      rw [intentionDrift_def]
      have hγ_eq : p.perceivedControl (p.freeFlowY (p.eventStep s₀ 1).2 s) 1 =
          Real.exp (-p.r * s) := by
        rw [perceivedControl_two_one]
        simp [freeFlowY_def, hy0_1]
      rw [hγ_eq]
      have hexp_le : Real.exp (-p.r * s) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [(interior_subset hs).1, p.hr])
      have hf1 : p.σA * p.α 1 + p.σS * (Real.exp (-p.r * s) - p.μS) ≤ 0 := by
        nlinarith [p.hσS]
      have hf2 : 0 ≤ p.σC * (Real.exp (-p.r * s) + p.μC) :=
        mul_nonneg p.hσC (by linarith [Real.exp_nonneg (-p.r * s), p.hμC])
      have hlog : 0 ≤ (1 - p.freeFlowX (p.eventStep s₀ 1).2 s 1) *
          (1 + p.freeFlowX (p.eventStep s₀ 1).2 s 1) := by
        have := p.freeFlowX_gt_neg_one (p.eventStep s₀ 1).2 s 1
        have := p.freeFlowX_lt_one (p.eventStep s₀ 1).2 s 1
        nlinarith
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hf1 hf2) hlog)
  have hle := hanti (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1
  simpa using hle

/-- Sharp threshold-margin criterion for Corollaries 5 & 6 when $r > 0, \sigma_C > 0, \mu_C > 0$,
$\dot{x}_2(T^+) > 0$, and $M \le 0$: individual 2 never acts whenever
$\mathrm{artanh}(x_2(0)) + A_2 T + \text{twoPersonPhase } t_{\text{crit}}\; 0 <
  \mathrm{artanh}(\tau)$
(which holds in particular whenever $x_2(0) \le 0$ and
$\text{twoPersonPhase } t_{\text{crit}}\; 0 < \mathrm{artanh}(\tau)$). -/
theorem twoPerson_partialAction_of_margin (p : TPBParams 2) (s₀ : TPBState 2)
    (hr : 0 < p.r) (hσC : 0 < p.σC) (hμC : 0 < p.μC)
    (h₁ : 0 < p.σA * p.α 0 - p.σS * p.μS)
    (h₂_neg : p.σA * p.α 1 - p.σS * p.μS < 0)
    (h₂_pos_nudge : 0 < p.σA * p.α 1 + p.σS * (1 - p.μS))
    (h₃ : s₀.x 0 = 0 ∧ s₀.y 0 = 0 ∧ s₀.y 1 = 0)
    (h₄ : s₀.x 1 < p.τ)
    (hM : p.twoPersonInvariant ≤ 0)
    (hmargin : Real.artanh (s₀.x 1) + p.autonomousRate 1 * p.twoPersonPeriod +
      p.twoPersonPhase p.twoPersonCriticalTime 0 < Real.artanh p.τ) :
    p.NeverActs s₀ 1 ∧ p.IsPartialAction s₀ := by
  obtain ⟨_, _, _, _, _, _, _, hx1_1_eq, _⟩ :=
    p.twoPerson_first_period_step s₀ hσC hμC h₁ (le_of_lt h₂_neg) h₃ h₄
  obtain ⟨_, _, hmax⟩ := p.twoPersonCriticalTime_spec hr h₂_neg h₂_pos_nudge
  refine p.twoPerson_partialAction_of_subthreshold s₀ hr hσC hμC h₁ (le_of_lt h₂_neg) h₃ h₄ hM
    (fun t ht ↦ ?_)
  refine lt_of_le_of_lt (hmax ((p.eventStep s₀ 1).2.x 1) t ht.1) ?_
  have hphase_eq : p.twoPersonPhase p.twoPersonCriticalTime ((p.eventStep s₀ 1).2.x 1) =
      Real.artanh (s₀.x 1) + p.autonomousRate 1 * p.twoPersonPeriod +
        p.twoPersonPhase p.twoPersonCriticalTime 0 := by
    rw [hx1_1_eq]
    simp only [twoPersonPhase, twoPersonD, Real.artanh_tanh, Real.artanh_zero]
    ring
  unfold twoPersonStepFun
  rw [hphase_eq]
  have hlt := Real.tanh_strictMono hmargin
  rwa [Real.tanh_artanh (mem_Ioo.mpr ⟨by linarith [p.hτ_pos], p.hτ_lt_one⟩)] at hlt

end TPBParams
end Papers.arxiv_2601_11804
