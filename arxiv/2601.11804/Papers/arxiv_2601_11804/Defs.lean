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

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Core Definitions for the Theory of Planned Behavior Hybrid System

Standing parameters (`TPBParams`, Table 1), state space (`TPBState`), ODE drifts (`intentionDrift`,
`nudgeDrift`), inter-event flow (`freePhase`, `freeFlowX`, `freeFlowY`), discrete reset
(`resetState`), and global hybrid trajectory predicate (`IsHybridTrajectory`).
-/

@[expose] public section

namespace Papers.arxiv_2601_11804

open Filter Finset Set

/-- Standing parameter tuple for the $n$-individual TPB hybrid system (Table 1). -/
structure TPBParams (n : ℕ) where
  /-- Immediacy decay rate $r \ge 0$. -/
  r : ℝ
  hr : 0 ≤ r
  /-- Action-taking threshold $\tau \in (0, 1)$. -/
  τ : ℝ
  hτ_pos : 0 < τ
  hτ_lt_one : τ < 1
  /-- Internal attitudes $\alpha_i \in (-1, 1)$. -/
  α : Fin n → ℝ
  hα_gt : ∀ i, -1 < α i
  hα_lt : ∀ i, α i < 1
  /-- Strength of internal attitudes $\sigma_A \ge 0$. -/
  σA : ℝ
  hσA : 0 ≤ σA
  /-- Strength of social norms $\sigma_S \ge 0$. -/
  σS : ℝ
  hσS : 0 ≤ σS
  /-- Strength of perceived behavioral control $\sigma_C \ge 0$. -/
  σC : ℝ
  hσC : 0 ≤ σC
  /-- Social norm threshold $\mu_S \in [0, 1]$. -/
  μS : ℝ
  hμS_nonneg : 0 ≤ μS
  hμS_le_one : μS ≤ 1
  /-- Baseline perceived control $\mu_C \ge 0$. -/
  μC : ℝ
  hμC : 0 ≤ μC

/-- State of the $n$-individual system: intentions $x_i \in (-1, 1)$ and nudges $y_i \in [0, 1]$. -/
@[ext]
structure TPBState (n : ℕ) where
  /-- Behavioral intentions $x_i \in (-1, 1)$. -/
  x : Fin n → ℝ
  hx_gt : ∀ i, -1 < x i
  hx_lt : ∀ i, x i < 1
  /-- Nudge effects $y_i \in [0, 1]$. -/
  y : Fin n → ℝ
  hy_nonneg : ∀ i, 0 ≤ y i
  hy_le_one : ∀ i, y i ≤ 1

namespace TPBParams

/-- Perceived-control coefficient $\gamma_i = \frac{1}{n-1}\sum_{j \neq i} y_j$. -/
noncomputable def perceivedControl {n : ℕ} (_p : TPBParams n) (y : Fin n → ℝ) (i : Fin n) : ℝ :=
  if _ : n ≤ 1 then 0 else (1 / ((n : ℝ) - 1)) * ∑ j ∈ univ.erase i, y j

theorem perceivedControl_def {n : ℕ} (p : TPBParams n) (y : Fin n → ℝ) (i : Fin n) :
    p.perceivedControl y i =
      if _ : n ≤ 1 then 0 else (1 / ((n : ℝ) - 1)) * ∑ j ∈ univ.erase i, y j := rfl

@[simp]
lemma perceivedControl_two_zero (p : TPBParams 2) (y : Fin 2 → ℝ) :
    p.perceivedControl y 0 = y 1 := by
  simp [perceivedControl]
  norm_num

@[simp]
lemma perceivedControl_two_one (p : TPBParams 2) (y : Fin 2 → ℝ) :
    p.perceivedControl y 1 = y 0 := by
  simp [perceivedControl]
  norm_num

/-- Autonomous intention rate $A_i = (\sigma_A \alpha_i - \sigma_S \mu_S)\sigma_C \mu_C$. -/
def autonomousRate {n : ℕ} (p : TPBParams n) (i : Fin n) : ℝ :=
  (p.σA * p.α i - p.σS * p.μS) * (p.σC * p.μC)

theorem autonomousRate_def {n : ℕ} (p : TPBParams n) (i : Fin n) :
    p.autonomousRate i = (p.σA * p.α i - p.σS * p.μS) * (p.σC * p.μC) := rfl

/-- Linear nudge coefficient $\tilde{B}_i$. -/
def linearNudgeCoeff {n : ℕ} (p : TPBParams n) (i : Fin n) : ℝ :=
  (p.σA * p.α i - p.σS * p.μS) * p.σC + p.σS * p.σC * p.μC

theorem linearNudgeCoeff_def {n : ℕ} (p : TPBParams n) (i : Fin n) :
    p.linearNudgeCoeff i = (p.σA * p.α i - p.σS * p.μS) * p.σC + p.σS * p.σC * p.μC := rfl

/-- Quadratic nudge coefficient $\tilde{C} = \sigma_S \sigma_C$. -/
def quadNudgeCoeff {n : ℕ} (p : TPBParams n) : ℝ :=
  p.σS * p.σC

theorem quadNudgeCoeff_def {n : ℕ} (p : TPBParams n) :
    p.quadNudgeCoeff = p.σS * p.σC := rfl

/-- Time-dependent rate factor $\Phi_i(t; g)$. -/
noncomputable def rateFactor {n : ℕ} (p : TPBParams n) (i : Fin n) (g t : ℝ) : ℝ :=
  (p.σA * p.α i + p.σS * (g * Real.exp (-p.r * t) - p.μS)) *
    (p.σC * (g * Real.exp (-p.r * t) + p.μC))

theorem rateFactor_def {n : ℕ} (p : TPBParams n) (i : Fin n) (g t : ℝ) :
    p.rateFactor i g t =
      (p.σA * p.α i + p.σS * (g * Real.exp (-p.r * t) - p.μS)) *
        (p.σC * (g * Real.exp (-p.r * t) + p.μC)) := rfl

/-- Continuous ODE drift $\dot{x}_i$ of behavioral intention. -/
noncomputable def intentionDrift {n : ℕ} (p : TPBParams n) (x y : Fin n → ℝ) (i : Fin n) : ℝ :=
  (p.σA * p.α i + p.σS * (p.perceivedControl y i - p.μS)) *
    (p.σC * (p.perceivedControl y i + p.μC)) * ((1 - x i) * (1 + x i))

theorem intentionDrift_def {n : ℕ} (p : TPBParams n) (x y : Fin n → ℝ) (i : Fin n) :
    p.intentionDrift x y i =
      (p.σA * p.α i + p.σS * (p.perceivedControl y i - p.μS)) *
        (p.σC * (p.perceivedControl y i + p.μC)) * ((1 - x i) * (1 + x i)) := rfl

/-- Continuous ODE drift $\dot{y}_i = -r y_i$ of the nudge effect. -/
def nudgeDrift {n : ℕ} (p : TPBParams n) (y : Fin n → ℝ) (i : Fin n) : ℝ :=
  -p.r * y i

theorem nudgeDrift_def {n : ℕ} (p : TPBParams n) (y : Fin n → ℝ) (i : Fin n) :
    p.nudgeDrift y i = -p.r * y i := rfl

/-- Uniform speed bound $V_{\max} = (\sigma_A + \sigma_S + 1)(\sigma_C + 1)(1 + \mu_C)$. -/
def maxIntentionSpeed {n : ℕ} (p : TPBParams n) : ℝ :=
  (p.σA + p.σS + 1) * (p.σC + 1) * (1 + p.μC)

/-- Integrated time-dependent rate $\int_0^t \Phi_i(u; \gamma_i(0))\,du$. -/
noncomputable def freePhase {n : ℕ} (p : TPBParams n) (y₀ : Fin n → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  if p.r = 0 then
    p.rateFactor i (p.perceivedControl y₀ i) 0 * t
  else
    p.autonomousRate i * t +
      (p.linearNudgeCoeff i * p.perceivedControl y₀ i / p.r) * (1 - Real.exp (-p.r * t)) +
      (p.quadNudgeCoeff * (p.perceivedControl y₀ i) ^ 2 / (2 * p.r)) *
        (1 - Real.exp (-2 * p.r * t))

theorem freePhase_def {n : ℕ} (p : TPBParams n) (y₀ : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    p.freePhase y₀ i t =
      if p.r = 0 then
        p.rateFactor i (p.perceivedControl y₀ i) 0 * t
      else
        p.autonomousRate i * t +
          (p.linearNudgeCoeff i * p.perceivedControl y₀ i / p.r) * (1 - Real.exp (-p.r * t)) +
          (p.quadNudgeCoeff * (p.perceivedControl y₀ i) ^ 2 / (2 * p.r)) *
            (1 - Real.exp (-2 * p.r * t)) := rfl

@[simp]
lemma freePhase_zero {n : ℕ} (p : TPBParams n) (y₀ : Fin n → ℝ) (i : Fin n) :
    p.freePhase y₀ i 0 = 0 := by
  unfold freePhase
  split_ifs <;> simp

/-- Explicit action-free intention trajectory $x_i(t)$ starting from `s₀`. -/
noncomputable def freeFlowX {n : ℕ} (p : TPBParams n) (s₀ : TPBState n) (t : ℝ) (i : Fin n) : ℝ :=
  Real.tanh (p.freePhase s₀.y i t + Real.artanh (s₀.x i))

theorem freeFlowX_def {n : ℕ} (p : TPBParams n) (s₀ : TPBState n) (t : ℝ) (i : Fin n) :
    p.freeFlowX s₀ t i = Real.tanh (p.freePhase s₀.y i t + Real.artanh (s₀.x i)) := rfl

/-- Explicit action-free nudge trajectory $y_i(t) = y_i(0) e^{-rt}$ starting from `s₀`. -/
noncomputable def freeFlowY {n : ℕ} (p : TPBParams n) (s₀ : TPBState n) (t : ℝ) (i : Fin n) : ℝ :=
  s₀.y i * Real.exp (-p.r * t)

theorem freeFlowY_def {n : ℕ} (p : TPBParams n) (s₀ : TPBState n) (t : ℝ) (i : Fin n) :
    p.freeFlowY s₀ t i = s₀.y i * Real.exp (-p.r * t) := rfl

/-- Bundled action-free state at elapsed time `t ≥ 0` starting from `s₀`. -/
noncomputable def freeFlowState {n : ℕ} (p : TPBParams n) (s₀ : TPBState n) {t : ℝ} (ht : 0 ≤ t) :
    TPBState n where
  x := p.freeFlowX s₀ t
  hx_gt _ := Real.neg_one_lt_tanh _
  hx_lt _ := Real.tanh_lt_one _
  y := p.freeFlowY s₀ t
  hy_nonneg i := mul_nonneg (s₀.hy_nonneg i) (Real.exp_nonneg _)
  hy_le_one i := by
    calc s₀.y i * Real.exp (-p.r * t) ≤ 1 * 1 :=
          mul_le_mul (s₀.hy_le_one i) (Real.exp_le_one_iff.mpr (by nlinarith [p.hr]))
            (Real.exp_nonneg _) zero_le_one
      _ = 1 := one_mul 1

@[simp]
theorem freeFlowState_x {n : ℕ} (p : TPBParams n) (s₀ : TPBState n) {t : ℝ} (ht : 0 ≤ t) :
    (p.freeFlowState s₀ ht).x = p.freeFlowX s₀ t := rfl

@[simp]
theorem freeFlowState_y {n : ℕ} (p : TPBParams n) (s₀ : TPBState n) {t : ℝ} (ht : 0 ≤ t) :
    (p.freeFlowState s₀ ht).y = p.freeFlowY s₀ t := rfl

/-- Discrete threshold action reset: any individual with $x_i \ge \tau$ resets to $(0, 1)$. -/
noncomputable def resetState {n : ℕ} (p : TPBParams n) (s : TPBState n) : TPBState n where
  x i := if p.τ ≤ s.x i then 0 else s.x i
  hx_gt i := by split_ifs <;> [norm_num; exact s.hx_gt i]
  hx_lt i := by split_ifs <;> [norm_num; exact s.hx_lt i]
  y i := if p.τ ≤ s.x i then 1 else s.y i
  hy_nonneg i := by split_ifs <;> [norm_num; exact s.hy_nonneg i]
  hy_le_one i := by split_ifs <;> [norm_num; exact s.hy_le_one i]

@[simp]
theorem resetState_x {n : ℕ} (p : TPBParams n) (s : TPBState n) (i : Fin n) :
    (p.resetState s).x i = if p.τ ≤ s.x i then 0 else s.x i := rfl

@[simp]
theorem resetState_y {n : ℕ} (p : TPBParams n) (s : TPBState n) (i : Fin n) :
    (p.resetState s).y i = if p.τ ≤ s.x i then 1 else s.y i := rfl

/-- Global càdlàg hybrid trajectory `traj : ℝ → TPBState n` on $[0, \infty)$ starting from `s₀`,
decomposed along a strictly increasing sequence of event/checkpoint times `T : ℕ →
  ℝ` to $\infty$. -/
def IsHybridTrajectory {n : ℕ} (p : TPBParams n) (s₀ : TPBState n) (traj : ℝ → TPBState n) : Prop :=
  ∃ T : ℕ → ℝ,
    T 0 = 0 ∧
    ∃ (hT_mono : StrictMono T),
      Tendsto T atTop atTop ∧
      traj 0 = p.resetState s₀ ∧
      ∀ k : ℕ,
        (∀ t, T k ≤ t → t < T (k + 1) →
          ∃ (ht : 0 ≤ t - T k),
            traj t = p.freeFlowState (traj (T k)) ht ∧
            ∀ i, (traj t).x i < p.τ) ∧
        let hk : 0 ≤ T (k + 1) - T k :=
          sub_nonneg.mpr (le_of_lt (hT_mono (Nat.lt_succ_self k)))
        let sMinus := p.freeFlowState (traj (T k)) hk
        traj (T (k + 1)) = p.resetState sMinus ∧
        ((∃ i, p.τ ≤ sMinus.x i) ∨
          (T (k + 1) = T k + 1 ∧ ∀ i, ∀ t ≥ T k, p.freeFlowX (traj (T k)) (t - T k) i < p.τ))

end TPBParams
end Papers.arxiv_2601_11804
