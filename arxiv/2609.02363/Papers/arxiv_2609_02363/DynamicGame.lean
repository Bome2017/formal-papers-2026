module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeongjun Jang, "On the Invariance of
   Risk-Sensitive LQR Gain Under Input Randomization", arXiv:2609.02363,
   https://arxiv.org/abs/2609.02363. Original paper copyright (c) 2026 Yeongjun Jang, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2609_02363.Defs
public import Papers.arxiv_2609_02363.Policies

/-!
# Zero-Sum Dynamic Game Formulation for Risk-Sensitive LQR (`arXiv:2609.02363`)

Equivalent finite-horizon zero-sum linear-quadratic dynamic game formulation of input-randomized
risk-sensitive LQR for risk-averse parameter $\theta > 0$, formalized under standard Lean axioms
from Section III.D of Yeongjun Jang, *On the Invariance of Risk-Sensitive LQR Gain Under Input
Randomization* (`arXiv:2609.02363`).

## Main declarations

* **Game objective & value**: `leqrGameCost`, `IsCausalGameCtrl`, `IsAdmissibleGameCtrl`,
  `leqrGameWorstCaseCost`, `leqrGameWorstCaseCostEReal`, `leqrGameValue`, `leqrGameValueEReal`,
  `leqrGameOptimalCost`, `leqrGameStageObj`.
* **Saddle strategies & best responses**: `leqrGameAdversaryInputResp`,
  `leqrGameAdversaryProcessResp`, `leqrGameOptFeedbackCtrl`, `leqrGameEqTraj`, `leqrGameEqCtrl`,
  `leqrGameEqProcessDist`, `leqrGameBestRespTraj`, `leqrGameBestRespInput`,
  `leqrGameBestRespProcess`, `leqrGameCtrlBestRespInput`, `leqrGameCtrlBestRespProcess`.
* **Telescoping identity**: `leqr_game_step_completion_of_squares`, `leqrGameCost_eq_quad_add_sum`.
* **Saddle-point & Bellman optimality**: `leqrGameCost_optFeedbackCtrl_le`,
  `leqrGameCost_optFeedbackCtrl_eq_iff`, `leqrGameCost_le_bestResp`, `leqrGameCost_bestResp_eq_iff`,
  `leqrGameCost_bestResp_eq_iff_eqCtrl`, `leqrGameCost_le_ctrlBestResp`, `leqrGameCost_eqCtrl_eq`,
  `leqrGameCost_eqCtrl_sub`, `leqrGameCost_eqCtrl_le`, `leqrGameCost_eqCtrl_eq_iff`,
  `leqrGameAdversaryInputResp_optimal`, `leqrGameAdversaryInputResp_eq_zero_iff`,
  `leqrGameWorstCaseCost_optFeedbackCtrl`, `leqrGameWorstCaseCostEReal_optFeedbackCtrl`,
  `leqrGameValue_eq`, `leqrGameValueEReal_eq`, `leqrGameOptimalCost_eq`,
  `isGreatest_leqrGameStageObj_process`, `isGreatest_leqrGameStageObj_input`,
  `isLeast_leqrGameStageObj_ctrl`, `leqrGameValue_bellman_step`.

## Source correspondence

* `\label{eq:game}`: `leqrGameCost`, `IsCausalGameCtrl`, `IsAdmissibleGameCtrl`,
  `leqrGameWorstCaseCost`, `leqrGameWorstCaseCostEReal`, `leqrGameValue`, `leqrGameValueEReal`,
  `leqrGameOptimalCost`, `leqrGameStageObj`.
* `\label{eqs:saddle}`, `\label{eq:saddleu}`--`\label{eq:saddlev}`:
  `leqrGameAdversaryInputResp`, `leqrGameAdversaryProcessResp`, `leqrGameOptFeedbackCtrl`,
  `leqrGameEqTraj`, `leqrGameEqCtrl`, `leqrGameEqProcessDist`, `leqrGameBestRespTraj`,
  `leqrGameBestRespInput`, `leqrGameBestRespProcess`, `leqrGameCtrlBestRespInput`,
  `leqrGameCtrlBestRespProcess`.
* `\label{thm:game}`: `leqrGameCost_eq_quad_add_sum`, `leqrGameCost_optFeedbackCtrl_le`,
  `leqrGameCost_optFeedbackCtrl_eq_iff`, `leqrGameCost_le_bestResp`, `leqrGameCost_bestResp_eq_iff`,
  `leqrGameCost_bestResp_eq_iff_eqCtrl`, `leqrGameCost_le_ctrlBestResp`, `leqrGameCost_eqCtrl_eq`,
  `leqrGameCost_eqCtrl_sub`, `leqrGameCost_eqCtrl_le`, `leqrGameCost_eqCtrl_eq_iff`,
  `leqrGameAdversaryInputResp_optimal`, `leqrGameAdversaryInputResp_eq_zero_iff`,
  `leqrGameWorstCaseCost_optFeedbackCtrl`, `leqrGameWorstCaseCostEReal_optFeedbackCtrl`,
  `leqrGameValue_eq`, `leqrGameValueEReal_eq`, `leqrGameOptimalCost_eq`,
  `isGreatest_leqrGameStageObj_process`, `isGreatest_leqrGameStageObj_input`,
  `isLeast_leqrGameStageObj_ctrl`, `leqrGameValue_bellman_step`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2609_02363

/-! ### 1. Zero-Sum Dynamic Game Objective, Causal Policies, and Saddle Strategies -/

section CausalGameCtrlDef

variable {n m : Type*}

/-- A controller strategy `ctrl : ℕ → (ℕ → EuclideanSpace ℝ n) → (ℕ → EuclideanSpace ℝ m) →
EuclideanSpace ℝ m` is **causal from step `t`** if at every step `k`, `ctrl k v d` depends only
on adversary disturbances `(v j, d j)` strictly prior to `k` (`t ≤ j < k`). -/
def IsCausalGameCtrl (t : ℕ)
    (ctrl : ℕ → (ℕ → EuclideanSpace ℝ n) → (ℕ → EuclideanSpace ℝ m) → EuclideanSpace ℝ m) : Prop :=
  ∀ k, ∀ v₁ v₂ : ℕ → EuclideanSpace ℝ n, ∀ d₁ d₂ : ℕ → EuclideanSpace ℝ m,
    (∀ j, t ≤ j → j < k → v₁ j = v₂ j ∧ d₁ j = d₂ j) → ctrl k v₁ d₁ = ctrl k v₂ d₂
@[simp, grind =] lemma isCausalGameCtrl_iff {t : ℕ}
    {ctrl : ℕ → (ℕ → EuclideanSpace ℝ n) → (ℕ → EuclideanSpace ℝ m) → EuclideanSpace ℝ m} :
    IsCausalGameCtrl t ctrl ↔
      ∀ k, ∀ v₁ v₂ : ℕ → EuclideanSpace ℝ n, ∀ d₁ d₂ : ℕ → EuclideanSpace ℝ m,
        (∀ j, t ≤ j → j < k → v₁ j = v₂ j ∧ d₁ j = d₂ j) → ctrl k v₁ d₁ = ctrl k v₂ d₂ := Iff.rfl
/-- Any open-loop control sequence `u_hat : ℕ → EuclideanSpace ℝ m` induces a causal controller
strategy `fun k _ _ ↦ u_hat k`. -/
theorem isCausalGameCtrl_const (n : Type*) (t : ℕ) (u_hat : ℕ → EuclideanSpace ℝ m) :
    IsCausalGameCtrl (n := n) t (fun k _ _ ↦ u_hat k) := fun _ _ _ _ _ _ ↦ rfl
end CausalGameCtrlDef

section GameCore

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
variable (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (Q : ℕ → Matrix n n ℝ)
  (R : ℕ → Matrix m m ℝ) (W : ℕ → Matrix n n ℝ) (SigmaE : ℕ → Matrix m m ℝ)

/-- Finite-horizon zero-sum dynamic game cost functional starting from state `x` at time `t`
up to terminal time `N`, under nominal control `u_hat`, process disturbance `v`, and input
disturbance `d`. -/
def leqrGameCost (θ : ℝ) (t N : ℕ) (x : EuclideanSpace ℝ n) (u_hat : ℕ → EuclideanSpace ℝ m)
    (v : ℕ → EuclideanSpace ℝ n) (d : ℕ → EuclideanSpace ℝ m) : ℝ :=
  leqrQuadCost Q R t N (leqrStateTraj A B t x (u_hat + d) v) (u_hat + d) -
    (1 / (2 * θ)) * ∑ k ∈ Finset.Ico t N,
      (⟪v k, (W k)⁻¹.toEuclideanLin (v k)⟫ + ⟪d k, (SigmaE k)⁻¹.toEuclideanLin (d k)⟫)
theorem leqrGameCost_def (θ : ℝ) (t N : ℕ) (x : EuclideanSpace ℝ n) (u_hat : ℕ → EuclideanSpace ℝ m)
    (v : ℕ → EuclideanSpace ℝ n) (d : ℕ → EuclideanSpace ℝ m) :
    leqrGameCost A B Q R W SigmaE θ t N x u_hat v d =
      leqrQuadCost Q R t N (leqrStateTraj A B t x (u_hat + d) v) (u_hat + d) -
        (1 / (2 * θ)) * ∑ k ∈ Finset.Ico t N,
          (⟪v k, (W k)⁻¹.toEuclideanLin (v k)⟫ + ⟪d k, (SigmaE k)⁻¹.toEuclideanLin (d k)⟫) := rfl
/-- For `N ≤ t`, `leqrGameCost` reduces to the terminal quadratic cost at `x`. -/
theorem leqrGameCost_of_ge (θ : ℝ) {t N : ℕ} (ht : N ≤ t) (x : EuclideanSpace ℝ n)
    (u_hat : ℕ → EuclideanSpace ℝ m) (v : ℕ → EuclideanSpace ℝ n) (d : ℕ → EuclideanSpace ℝ m) :
    leqrGameCost A B Q R W SigmaE θ t N x u_hat v d = ⟪x, (Q N).toEuclideanLin x⟫ := by
  rw [leqrGameCost_def, Finset.Ico_eq_empty_of_le ht, Finset.sum_empty, mul_zero, sub_zero,
    leqrQuadCost_def, Finset.Ico_eq_empty_of_le ht, Finset.sum_empty, add_zero,
    leqrStateTraj_of_le A B ht]
@[simp, grind =] lemma leqrGameCost_self (θ : ℝ) (N : ℕ) (x : EuclideanSpace ℝ n)
    (u_hat : ℕ → EuclideanSpace ℝ m) (v : ℕ → EuclideanSpace ℝ n) (d : ℕ → EuclideanSpace ℝ m) :
    leqrGameCost A B Q R W SigmaE θ N N x u_hat v d = ⟪x, (Q N).toEuclideanLin x⟫ :=
  leqrGameCost_of_ge A B Q R W SigmaE θ le_rfl x u_hat v d
/-- One-step Bellman decomposition of `leqrGameCost` for `t < N`. -/
theorem leqrGameCost_of_lt (θ : ℝ) {t N : ℕ} (ht : t < N) (x : EuclideanSpace ℝ n)
    (u_hat : ℕ → EuclideanSpace ℝ m) (v : ℕ → EuclideanSpace ℝ n) (d : ℕ → EuclideanSpace ℝ m) :
    leqrGameCost A B Q R W SigmaE θ t N x u_hat v d =
      ⟪x, (Q t).toEuclideanLin x⟫ + ⟪u_hat t + d t, (R t).toEuclideanLin (u_hat t + d t)⟫ -
        (1 / (2 * θ)) * (⟪v t, (W t)⁻¹.toEuclideanLin (v t)⟫ +
          ⟪d t, (SigmaE t)⁻¹.toEuclideanLin (d t)⟫) +
        leqrGameCost A B Q R W SigmaE θ (t + 1) N
          (leqrStep (A t) (B t) x (u_hat t + d t) (v t)) u_hat v d := by
  rw [leqrGameCost_def, leqrGameCost_def, leqrQuadCost_leqrStateTraj_of_lt A B Q R ht,
    Finset.sum_eq_sum_Ico_succ_bot ht, Pi.add_apply]; ring
/-- Trajectory congruence for `leqrGameCost` on indices `t ≤ k < N`. -/
theorem leqrGameCost_congr (θ : ℝ) (t N : ℕ) (x : EuclideanSpace ℝ n)
    {u₁ u₂ : ℕ → EuclideanSpace ℝ m} {v₁ v₂ : ℕ → EuclideanSpace ℝ n}
    {d₁ d₂ : ℕ → EuclideanSpace ℝ m}
    (h : ∀ k, t ≤ k → k < N → u₁ k = u₂ k ∧ v₁ k = v₂ k ∧ d₁ k = d₂ k) :
    leqrGameCost A B Q R W SigmaE θ t N x u₁ v₁ d₁ =
      leqrGameCost A B Q R W SigmaE θ t N x u₂ v₂ d₂ := by
  have hxN : leqrStateTraj A B t x (u₁ + d₁) v₁ N = leqrStateTraj A B t x (u₂ + d₂) v₂ N :=
    leqrStateTraj_congr A B t x N fun j hj₁ hj₂ ↦ by
      obtain ⟨hu, hv, hd⟩ := h j hj₁ hj₂; exact ⟨by simp only [Pi.add_apply, hu, hd], hv⟩
  have hquad : leqrQuadCost Q R t N (leqrStateTraj A B t x (u₁ + d₁) v₁) (u₁ + d₁) =
      leqrQuadCost Q R t N (leqrStateTraj A B t x (u₂ + d₂) v₂) (u₂ + d₂) :=
    leqrQuadCost_congr Q R t N hxN fun k hk₁ hk₂ ↦ ⟨leqrStateTraj_congr A B t x k fun j hj₁ hj₂ ↦ by
      obtain ⟨hu, hv, hd⟩ := h j hj₁ (lt_trans hj₂ hk₂)
      exact ⟨by simp only [Pi.add_apply, hu, hd], hv⟩,
      by obtain ⟨hu, _, hd⟩ := h k hk₁ hk₂; simp only [Pi.add_apply, hu, hd]⟩
  have hpen : ∑ k ∈ Finset.Ico t N, (⟪v₁ k, (W k)⁻¹.toEuclideanLin (v₁ k)⟫ +
        ⟪d₁ k, (SigmaE k)⁻¹.toEuclideanLin (d₁ k)⟫) = ∑ k ∈ Finset.Ico t N,
      (⟪v₂ k, (W k)⁻¹.toEuclideanLin (v₂ k)⟫ + ⟪d₂ k, (SigmaE k)⁻¹.toEuclideanLin (d₂ k)⟫) :=
    Finset.sum_congr rfl fun k hk ↦ by
      obtain ⟨_, hv, hd⟩ := h k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2; rw [hv, hd]
  rw [leqrGameCost_def, leqrGameCost_def, hquad, hpen]

/-- Worst-case real-valued game cost of `ctrl` over all adversary sequences `(v, d)`. -/
def leqrGameWorstCaseCost (θ : ℝ) (t N : ℕ) (x : EuclideanSpace ℝ n)
    (ctrl : ℕ → (ℕ → EuclideanSpace ℝ n) → (ℕ → EuclideanSpace ℝ m) → EuclideanSpace ℝ m) : ℝ :=
  sSup {J : ℝ | ∃ v d, J = leqrGameCost A B Q R W SigmaE θ t N x (fun k ↦ ctrl k v d) v d}
theorem leqrGameWorstCaseCost_def (θ : ℝ) (t N : ℕ) (x : EuclideanSpace ℝ n)
    (ctrl : ℕ → (ℕ → EuclideanSpace ℝ n) → (ℕ → EuclideanSpace ℝ m) → EuclideanSpace ℝ m) :
    leqrGameWorstCaseCost A B Q R W SigmaE θ t N x ctrl = sSup {J : ℝ | ∃ v d,
      J = leqrGameCost A B Q R W SigmaE θ t N x (fun k ↦ ctrl k v d) v d} := rfl
/-- Extended-real worst-case game cost of `ctrl` over all adversary sequences `(v, d)`. -/
def leqrGameWorstCaseCostEReal (θ : ℝ) (t N : ℕ) (x : EuclideanSpace ℝ n)
    (ctrl : ℕ → (ℕ → EuclideanSpace ℝ n) → (ℕ → EuclideanSpace ℝ m) → EuclideanSpace ℝ m) : EReal :=
  ⨆ (v : ℕ → EuclideanSpace ℝ n) (d : ℕ → EuclideanSpace ℝ m),
    (leqrGameCost A B Q R W SigmaE θ t N x (fun k ↦ ctrl k v d) v d : EReal)
theorem leqrGameWorstCaseCostEReal_def (θ : ℝ) (t N : ℕ) (x : EuclideanSpace ℝ n)
    (ctrl : ℕ → (ℕ → EuclideanSpace ℝ n) → (ℕ → EuclideanSpace ℝ m) → EuclideanSpace ℝ m) :
    leqrGameWorstCaseCostEReal A B Q R W SigmaE θ t N x ctrl =
      ⨆ (v : ℕ → EuclideanSpace ℝ n) (d : ℕ → EuclideanSpace ℝ m),
        (leqrGameCost A B Q R W SigmaE θ t N x (fun k ↦ ctrl k v d) v d : EReal) := rfl
/-- A controller strategy `ctrl` is **admissible for the game at `(t, N, x)`** if it is causal
from step `t` and its worst-case payoff over `(v, d)` is bounded above in `ℝ`. -/
def IsAdmissibleGameCtrl (θ : ℝ) (t N : ℕ) (x : EuclideanSpace ℝ n)
    (ctrl : ℕ → (ℕ → EuclideanSpace ℝ n) → (ℕ → EuclideanSpace ℝ m) → EuclideanSpace ℝ m) : Prop :=
  IsCausalGameCtrl t ctrl ∧
    BddAbove {J : ℝ | ∃ v d, J = leqrGameCost A B Q R W SigmaE θ t N x (fun k ↦ ctrl k v d) v d}
@[simp, grind =] lemma isAdmissibleGameCtrl_iff {θ : ℝ} {t N : ℕ} {x : EuclideanSpace ℝ n}
    {ctrl : ℕ → (ℕ → EuclideanSpace ℝ n) → (ℕ → EuclideanSpace ℝ m) → EuclideanSpace ℝ m} :
    IsAdmissibleGameCtrl A B Q R W SigmaE θ t N x ctrl ↔ IsCausalGameCtrl t ctrl ∧ BddAbove
      {J : ℝ | ∃ v d, J = leqrGameCost A B Q R W SigmaE θ t N x (fun k ↦ ctrl k v d) v d} := Iff.rfl
/-- Controller's worst-case cost-to-go value $\hat{V}_t(x)$ of the zero-sum dynamic game. -/
def leqrGameValue (θ : ℝ) (t N : ℕ) (x : EuclideanSpace ℝ n) : ℝ :=
  sInf {J : ℝ | ∃ ctrl, IsAdmissibleGameCtrl A B Q R W SigmaE θ t N x ctrl ∧
    J = leqrGameWorstCaseCost A B Q R W SigmaE θ t N x ctrl}
theorem leqrGameValue_def (θ : ℝ) (t N : ℕ) (x : EuclideanSpace ℝ n) :
    leqrGameValue A B Q R W SigmaE θ t N x = sInf {J : ℝ | ∃ ctrl,
      IsAdmissibleGameCtrl A B Q R W SigmaE θ t N x ctrl ∧
        J = leqrGameWorstCaseCost A B Q R W SigmaE θ t N x ctrl} := rfl
/-- Extended-real minimax value of the zero-sum dynamic game over causal strategies. -/
def leqrGameValueEReal (θ : ℝ) (t N : ℕ) (x : EuclideanSpace ℝ n) : EReal :=
  ⨅ ctrl : {c // IsCausalGameCtrl t c}, leqrGameWorstCaseCostEReal A B Q R W SigmaE θ t N x ctrl.1
theorem leqrGameValueEReal_def (θ : ℝ) (t N : ℕ) (x : EuclideanSpace ℝ n) :
    leqrGameValueEReal A B Q R W SigmaE θ t N x = ⨅ ctrl : {c // IsCausalGameCtrl t c},
      leqrGameWorstCaseCostEReal A B Q R W SigmaE θ t N x ctrl.1 := rfl
/-- Total optimal game value $\hat{J}^* := \hat{V}_0(x^{\mathrm{ini}})$ from time `0`. -/
def leqrGameOptimalCost (N : ℕ) (θ : ℝ) (x_ini : EuclideanSpace ℝ n) : ℝ :=
  leqrGameValue A B Q R W SigmaE θ 0 N x_ini
theorem leqrGameOptimalCost_def (N : ℕ) (θ : ℝ) (x_ini : EuclideanSpace ℝ n) :
    leqrGameOptimalCost A B Q R W SigmaE N θ x_ini =
      leqrGameValue A B Q R W SigmaE θ 0 N x_ini := rfl
/-- At terminal time `t = N`, `leqrGameValue` equals `⟪x, (Q N).toEuclideanLin x⟫`. -/
theorem leqrGameValue_terminal (θ : ℝ) (N : ℕ) (x : EuclideanSpace ℝ n) :
    leqrGameValue A B Q R W SigmaE θ N N x = ⟪x, (Q N).toEuclideanLin x⟫ := by
  let c := ⟪x, (Q N).toEuclideanLin x⟫
  have hworst : ∀ ctrl, leqrGameWorstCaseCost A B Q R W SigmaE θ N N x ctrl = c ∧ BddAbove
      {J : ℝ | ∃ v d, J = leqrGameCost A B Q R W SigmaE θ N N x (fun k ↦ ctrl k v d) v d} := by
    intro ctrl
    have hset : {J : ℝ | ∃ v d,
        J = leqrGameCost A B Q R W SigmaE θ N N x (fun k ↦ ctrl k v d) v d} = {c} := by
      ext J; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, leqrGameCost_self]
      exact ⟨fun ⟨_, _, hJ⟩ ↦ hJ, fun hJ ↦ ⟨0, 0, hJ⟩⟩
    rw [leqrGameWorstCaseCost_def, hset, csSup_singleton]; exact ⟨rfl, bddAbove_singleton⟩
  rw [leqrGameValue_def, show {J : ℝ | ∃ ctrl, IsAdmissibleGameCtrl A B Q R W SigmaE θ N N x ctrl
      ∧ J = leqrGameWorstCaseCost A B Q R W SigmaE θ N N x ctrl} = {c} by
    ext J; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨ctrl, _, hJ⟩ ↦ hJ.trans (hworst ctrl).1,
      fun hJ ↦ ⟨fun _ _ _ ↦ 0, ⟨isCausalGameCtrl_const n N 0, (hworst _).2⟩,
        hJ.trans (hworst _).1.symm⟩⟩, csInf_singleton]
/-- One-step Bellman stage objective at `(t, x)` with continuation value `Vnext`. -/
def leqrGameStageObj (θ : ℝ) (t : ℕ) (x : EuclideanSpace ℝ n) (Vnext : EuclideanSpace ℝ n → ℝ)
    (u_hat : EuclideanSpace ℝ m) (v : EuclideanSpace ℝ n) (d : EuclideanSpace ℝ m) : ℝ :=
  ⟪x, (Q t).toEuclideanLin x⟫ + ⟪u_hat + d, (R t).toEuclideanLin (u_hat + d)⟫ -
    (1 / (2 * θ)) * (⟪v, (W t)⁻¹.toEuclideanLin v⟫ + ⟪d, (SigmaE t)⁻¹.toEuclideanLin d⟫) +
    Vnext (leqrStep (A t) (B t) x (u_hat + d) v)
theorem leqrGameStageObj_def (θ : ℝ) (t : ℕ) (x : EuclideanSpace ℝ n)
    (Vnext : EuclideanSpace ℝ n → ℝ) (u_hat : EuclideanSpace ℝ m) (v : EuclideanSpace ℝ n)
    (d : EuclideanSpace ℝ m) :
    leqrGameStageObj A B Q R W SigmaE θ t x Vnext u_hat v d =
      ⟪x, (Q t).toEuclideanLin x⟫ + ⟪u_hat + d, (R t).toEuclideanLin (u_hat + d)⟫ -
        (1 / (2 * θ)) * (⟪v, (W t)⁻¹.toEuclideanLin v⟫ + ⟪d, (SigmaE t)⁻¹.toEuclideanLin d⟫) +
        Vnext (leqrStep (A t) (B t) x (u_hat + d) v) := rfl

/-- Adversary's optimal input-disturbance best response
$d_k^*(x_k, \hat{u}_k) := 2\theta\, \Xi_k^{-1} \widetilde{H}_k (\hat{u}_k - \widetilde{K}_k x_k)$
to state `xk` and nominal control `uk`. -/
def leqrGameAdversaryInputResp (N : ℕ) (θ : ℝ) (k : ℕ) (xk : EuclideanSpace ℝ n)
    (uk : EuclideanSpace ℝ m) : EuclideanSpace ℝ m :=
  (2 * θ) • (leqrRandXi A B Q R W SigmaE N θ k)⁻¹.toEuclideanLin
    ((leqrRiccatiHtilde A B Q R W N θ k).toEuclideanLin
      (uk - (leqrGain A B Q R W N θ k).toEuclideanLin xk))
theorem leqrGameAdversaryInputResp_def (N : ℕ) (θ : ℝ) (k : ℕ) (xk : EuclideanSpace ℝ n)
    (uk : EuclideanSpace ℝ m) :
    leqrGameAdversaryInputResp A B Q R W SigmaE N θ k xk uk =
      (2 * θ) • (leqrRandXi A B Q R W SigmaE N θ k)⁻¹.toEuclideanLin
        ((leqrRiccatiHtilde A B Q R W N θ k).toEuclideanLin
          (uk - (leqrGain A B Q R W N θ k).toEuclideanLin xk)) := rfl
@[simp, grind =] lemma leqrGameAdversaryInputResp_optimal (N : ℕ) (θ : ℝ) (k : ℕ)
    (xk : EuclideanSpace ℝ n) :
    leqrGameAdversaryInputResp A B Q R W SigmaE N θ k xk
      ((leqrGain A B Q R W N θ k).toEuclideanLin xk) = 0 := by
  rw [leqrGameAdversaryInputResp_def, sub_self, map_zero, map_zero, smul_zero]

end GameCore

section GameProcessOnly

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
variable (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (Q : ℕ → Matrix n n ℝ)
  (R : ℕ → Matrix m m ℝ) (W : ℕ → Matrix n n ℝ)

/-- Adversary's optimal process-disturbance best response
$v_k^*(x_k, \hat{u}_k, d_k) := 2\theta\, S_k^{-1} P_{k+1} (A_k x_k + B_k(\hat{u}_k + d_k))$. -/
def leqrGameAdversaryProcessResp (N : ℕ) (θ : ℝ) (k : ℕ) (xk : EuclideanSpace ℝ n)
    (uk dk : EuclideanSpace ℝ m) : EuclideanSpace ℝ n :=
  (2 * θ) • (leqrRiccatiS A B Q R W N θ k)⁻¹.toEuclideanLin
    ((leqrRiccatiP A B Q R W N θ (k + 1)).toEuclideanLin
      ((A k).toEuclideanLin xk + (B k).toEuclideanLin (uk + dk)))
theorem leqrGameAdversaryProcessResp_def (N : ℕ) (θ : ℝ) (k : ℕ) (xk : EuclideanSpace ℝ n)
    (uk dk : EuclideanSpace ℝ m) :
    leqrGameAdversaryProcessResp A B Q R W N θ k xk uk dk =
      (2 * θ) • (leqrRiccatiS A B Q R W N θ k)⁻¹.toEuclideanLin
        ((leqrRiccatiP A B Q R W N θ (k + 1)).toEuclideanLin
          ((A k).toEuclideanLin xk + (B k).toEuclideanLin (uk + dk))) := rfl

/-- Optimal causal state-feedback controller strategy
$\hat{u}_k^*(v, d) = \widetilde{K}_k x_k$ evaluated along the closed-loop trajectory
`leqrClosedLoopTraj`. -/
def leqrGameOptFeedbackCtrl (N : ℕ) (θ : ℝ) (t : ℕ) (x : EuclideanSpace ℝ n)
    (k : ℕ) (v : ℕ → EuclideanSpace ℝ n) (d : ℕ → EuclideanSpace ℝ m) : EuclideanSpace ℝ m :=
  (leqrGain A B Q R W N θ k).toEuclideanLin
    (leqrClosedLoopTraj A B (leqrGain A B Q R W N θ) t x d v k)
theorem leqrGameOptFeedbackCtrl_def (N : ℕ) (θ : ℝ) (t : ℕ) (x : EuclideanSpace ℝ n)
    (k : ℕ) (v : ℕ → EuclideanSpace ℝ n) (d : ℕ → EuclideanSpace ℝ m) :
    leqrGameOptFeedbackCtrl A B Q R W N θ t x k v d =
      (leqrGain A B Q R W N θ k).toEuclideanLin
        (leqrClosedLoopTraj A B (leqrGain A B Q R W N θ) t x d v k) := rfl
private lemma leqrClosedLoopTraj_congr (K : ℕ → Matrix m n ℝ) (t : ℕ) (x : EuclideanSpace ℝ n)
    {e₁ e₂ : ℕ → EuclideanSpace ℝ m} {w₁ w₂ : ℕ → EuclideanSpace ℝ n} (k : ℕ)
    (h : ∀ j, t ≤ j → j < k → e₁ j = e₂ j ∧ w₁ j = w₂ j) :
    leqrClosedLoopTraj A B K t x e₁ w₁ k = leqrClosedLoopTraj A B K t x e₂ w₂ k := by
  induction k with
  | zero => simp only [leqrClosedLoopTraj_of_le A B K (Nat.zero_le t)]
  | succ k ih =>
    by_cases htk : k < t
    · rw [leqrClosedLoopTraj_of_le A B K htk, leqrClosedLoopTraj_of_le A B K htk]
    · obtain ⟨he, hw⟩ := h k (Nat.le_of_not_lt htk) (Nat.lt_succ_self k)
      rw [leqrClosedLoopTraj_succ_of_ge A B K (Nat.le_of_not_lt htk),
        leqrClosedLoopTraj_succ_of_ge A B K (Nat.le_of_not_lt htk),
        ih (fun j hj hjk ↦ h j hj (Nat.lt_succ_of_lt hjk)), he, hw]
/-- The open-loop trajectory generated by `leqrGameOptFeedbackCtrl` against `(v, d)`
coincides with `leqrClosedLoopTraj`. -/
theorem leqrStateTraj_leqrGameOptFeedbackCtrl (N : ℕ) (θ : ℝ) (t : ℕ) (x : EuclideanSpace ℝ n)
    (v : ℕ → EuclideanSpace ℝ n) (d : ℕ → EuclideanSpace ℝ m) (k : ℕ) :
    leqrStateTraj A B t x ((fun j ↦ leqrGameOptFeedbackCtrl A B Q R W N θ t x j v d) + d) v k =
      leqrClosedLoopTraj A B (leqrGain A B Q R W N θ) t x d v k := by
  induction k with
  | zero => rw [leqrStateTraj_zero, leqrClosedLoopTraj_of_le A B _ (Nat.zero_le t)]
  | succ k ih =>
    by_cases htk : k < t
    · rw [leqrStateTraj_of_le A B htk, leqrClosedLoopTraj_of_le A B _ htk]
    · rw [leqrStateTraj_succ_of_ge A B (Nat.le_of_not_lt htk),
        leqrClosedLoopTraj_succ_of_ge A B _ (Nat.le_of_not_lt htk), ih]
      simp only [Pi.add_apply, leqrGameOptFeedbackCtrl_def]
/-- Along `leqrGameOptFeedbackCtrl`, the nominal control equals $\widetilde{K}_k x_k$. -/
theorem leqrGameOptFeedbackCtrl_eq_gain_mul_traj (N : ℕ) (θ : ℝ) (t : ℕ)
    (x : EuclideanSpace ℝ n) (v : ℕ → EuclideanSpace ℝ n) (d : ℕ → EuclideanSpace ℝ m) (k : ℕ) :
    leqrGameOptFeedbackCtrl A B Q R W N θ t x k v d = (leqrGain A B Q R W N θ k).toEuclideanLin
      (leqrStateTraj A B t x
        ((fun j ↦ leqrGameOptFeedbackCtrl A B Q R W N θ t x j v d) + d) v k) := by
  rw [leqrStateTraj_leqrGameOptFeedbackCtrl, leqrGameOptFeedbackCtrl_def]
/-- `leqrGameOptFeedbackCtrl` is a causal controller strategy from step `t`. -/
theorem isCausalGameCtrl_leqrGameOptFeedbackCtrl (N : ℕ) (θ : ℝ) (t : ℕ) (x : EuclideanSpace ℝ n) :
    IsCausalGameCtrl t (leqrGameOptFeedbackCtrl A B Q R W N θ t x) := fun k v₁ v₂ d₁ d₂ h ↦ by
  rw [leqrGameOptFeedbackCtrl_def, leqrGameOptFeedbackCtrl_def,
    leqrClosedLoopTraj_congr A B _ t x k fun j hj hjk ↦ (h j hj hjk).symm.imp Eq.symm Eq.symm]
/-- Equilibrium closed-loop trajectory `x_k^*` under the optimal feedback control
$\hat{u}_k^* = \widetilde{K}_k x_k^*$ and equilibrium adversary $(v_k^*, 0)$. -/
def leqrGameEqTraj (N : ℕ) (θ : ℝ) (t : ℕ) (x : EuclideanSpace ℝ n) : ℕ → EuclideanSpace ℝ n
  | 0 => x
  | k + 1 => if k < t then x else
      let xk := leqrGameEqTraj N θ t x k
      let uk := (leqrGain A B Q R W N θ k).toEuclideanLin xk
      leqrStep (A k) (B k) xk uk (leqrGameAdversaryProcessResp A B Q R W N θ k xk uk 0)
theorem leqrGameEqTraj_def (N : ℕ) (θ : ℝ) (t : ℕ) (x : EuclideanSpace ℝ n) :
    leqrGameEqTraj A B Q R W N θ t x = Nat.rec x (fun k xk ↦ if k < t then x else
      let uk := (leqrGain A B Q R W N θ k).toEuclideanLin xk
      leqrStep (A k) (B k) xk uk (leqrGameAdversaryProcessResp A B Q R W N θ k xk uk 0)) := by
  funext k; induction k with | zero => rfl | succ k ih => simp [leqrGameEqTraj, ih]
@[simp, grind =] lemma leqrGameEqTraj_zero (N : ℕ) (θ : ℝ) (t : ℕ) (x : EuclideanSpace ℝ n) :
    leqrGameEqTraj A B Q R W N θ t x 0 = x := rfl
/-- For every `k ≤ t`, `leqrGameEqTraj` equals the initial state `x`. -/
theorem leqrGameEqTraj_of_le (N : ℕ) (θ : ℝ) {t k : ℕ} (hk : k ≤ t) (x : EuclideanSpace ℝ n) :
    leqrGameEqTraj A B Q R W N θ t x k = x := by
  cases k with | zero => rfl | succ k => simp [leqrGameEqTraj, Nat.lt_of_succ_le hk]
@[simp, grind =] lemma leqrGameEqTraj_self (N : ℕ) (θ : ℝ) (t : ℕ) (x : EuclideanSpace ℝ n) :
    leqrGameEqTraj A B Q R W N θ t x t = x := leqrGameEqTraj_of_le A B Q R W N θ le_rfl x
@[simp, grind =] lemma leqrGameEqTraj_succ_of_ge (N : ℕ) (θ : ℝ) {t k : ℕ} (hk : t ≤ k)
    (x : EuclideanSpace ℝ n) :
    leqrGameEqTraj A B Q R W N θ t x (k + 1) =
      leqrStep (A k) (B k) (leqrGameEqTraj A B Q R W N θ t x k)
        ((leqrGain A B Q R W N θ k).toEuclideanLin (leqrGameEqTraj A B Q R W N θ t x k))
        (leqrGameAdversaryProcessResp A B Q R W N θ k (leqrGameEqTraj A B Q R W N θ t x k)
          ((leqrGain A B Q R W N θ k).toEuclideanLin (leqrGameEqTraj A B Q R W N θ t x k)) 0) := by
  simp [leqrGameEqTraj, Nat.not_lt.mpr hk]
/-- Open-loop equilibrium control sequence $\hat{u}_{k,\mathrm{eq}}^* = \widetilde{K}_k x_k^*$. -/
def leqrGameEqCtrl (N : ℕ) (θ : ℝ) (t : ℕ) (x : EuclideanSpace ℝ n) (k : ℕ) : EuclideanSpace ℝ m :=
  (leqrGain A B Q R W N θ k).toEuclideanLin (leqrGameEqTraj A B Q R W N θ t x k)
theorem leqrGameEqCtrl_def (N : ℕ) (θ : ℝ) (t : ℕ) (x : EuclideanSpace ℝ n) (k : ℕ) :
    leqrGameEqCtrl A B Q R W N θ t x k =
      (leqrGain A B Q R W N θ k).toEuclideanLin (leqrGameEqTraj A B Q R W N θ t x k) := rfl
/-- Open-loop equilibrium process-disturbance sequence
$v_{k,\mathrm{eq}}^* = 2\theta\, S_k^{-1} P_{k+1} (A_k + B_k \widetilde{K}_k) x_k^*$. -/
def leqrGameEqProcessDist (N : ℕ) (θ : ℝ) (t : ℕ) (x : EuclideanSpace ℝ n) (k : ℕ) :
    EuclideanSpace ℝ n :=
  leqrGameAdversaryProcessResp A B Q R W N θ k (leqrGameEqTraj A B Q R W N θ t x k)
    (leqrGameEqCtrl A B Q R W N θ t x k) 0
theorem leqrGameEqProcessDist_def (N : ℕ) (θ : ℝ) (t : ℕ) (x : EuclideanSpace ℝ n) (k : ℕ) :
    leqrGameEqProcessDist A B Q R W N θ t x k = leqrGameAdversaryProcessResp A B Q R W N θ k
      (leqrGameEqTraj A B Q R W N θ t x k) (leqrGameEqCtrl A B Q R W N θ t x k) 0 := rfl
/-- Trajectory under `(leqrGameEqCtrl, leqrGameEqProcessDist, 0)` equals `leqrGameEqTraj`. -/
theorem leqrStateTraj_leqrGameEq (N : ℕ) (θ : ℝ) (t : ℕ) (x : EuclideanSpace ℝ n) (k : ℕ) :
    leqrStateTraj A B t x (leqrGameEqCtrl A B Q R W N θ t x + 0)
        (leqrGameEqProcessDist A B Q R W N θ t x) k = leqrGameEqTraj A B Q R W N θ t x k := by
  induction k with | zero => rw [leqrStateTraj_zero, leqrGameEqTraj_zero] | succ k ih =>
    by_cases htk : k < t
    · rw [leqrStateTraj_of_le A B htk, leqrGameEqTraj_of_le A B Q R W N θ htk]
    · rw [leqrStateTraj_succ_of_ge A B (Nat.le_of_not_lt htk), leqrGameEqTraj_succ_of_ge A B Q R W
        N θ (Nat.le_of_not_lt htk), ih, Pi.add_apply, Pi.zero_apply, add_zero,
        leqrGameEqProcessDist_def, leqrGameEqCtrl_def]
/-- Closed-loop trajectory under `(0, leqrGameEqProcessDist)` equals `leqrGameEqTraj`. -/
theorem leqrClosedLoopTraj_leqrGameEq (N : ℕ) (θ : ℝ) (t : ℕ) (x : EuclideanSpace ℝ n) (k : ℕ) :
    leqrClosedLoopTraj A B (leqrGain A B Q R W N θ) t x 0
        (leqrGameEqProcessDist A B Q R W N θ t x) k = leqrGameEqTraj A B Q R W N θ t x k := by
  induction k with
  | zero => rw [leqrClosedLoopTraj_of_le A B _ (Nat.zero_le t), leqrGameEqTraj_zero]
  | succ k ih =>
    by_cases htk : k < t
    · rw [leqrClosedLoopTraj_of_le A B _ htk, leqrGameEqTraj_of_le A B Q R W N θ htk]
    · rw [leqrClosedLoopTraj_succ_of_ge A B _ (Nat.le_of_not_lt htk),
        leqrGameEqTraj_succ_of_ge A B Q R W N θ (Nat.le_of_not_lt htk), ih, Pi.zero_apply]
      dsimp only; rw [add_zero, leqrGameEqProcessDist_def, leqrGameEqCtrl_def]
/-- Evaluating `leqrGameOptFeedbackCtrl` at `(leqrGameEqProcessDist, 0)` yields `leqrGameEqCtrl`.
-/
theorem leqrGameOptFeedbackCtrl_eqProcessDist_zero (N : ℕ) (θ : ℝ) (t : ℕ)
    (x : EuclideanSpace ℝ n) (k : ℕ) :
    leqrGameOptFeedbackCtrl A B Q R W N θ t x k (leqrGameEqProcessDist A B Q R W N θ t x) 0 =
      leqrGameEqCtrl A B Q R W N θ t x k := by
  rw [leqrGameOptFeedbackCtrl_def, leqrClosedLoopTraj_leqrGameEq, leqrGameEqCtrl_def]
end GameProcessOnly

section GameBestResp
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
variable (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (Q : ℕ → Matrix n n ℝ)
  (R : ℕ → Matrix m m ℝ) (W : ℕ → Matrix n n ℝ) (SigmaE : ℕ → Matrix m m ℝ)

/-- State trajectory under `u_hat` and the adversary's coupled feedback best responses. -/
def leqrGameBestRespTraj (N : ℕ) (θ : ℝ) (t : ℕ) (x : EuclideanSpace ℝ n)
    (u_hat : ℕ → EuclideanSpace ℝ m) : ℕ → EuclideanSpace ℝ n
  | 0 => x
  | k + 1 => if k < t then x else
      let xk := leqrGameBestRespTraj N θ t x u_hat k
      let dk := leqrGameAdversaryInputResp A B Q R W SigmaE N θ k xk (u_hat k)
      leqrStep (A k) (B k) xk (u_hat k + dk)
        (leqrGameAdversaryProcessResp A B Q R W N θ k xk (u_hat k) dk)
theorem leqrGameBestRespTraj_def (N : ℕ) (θ : ℝ) (t : ℕ) (x : EuclideanSpace ℝ n)
    (u_hat : ℕ → EuclideanSpace ℝ m) :
    leqrGameBestRespTraj A B Q R W SigmaE N θ t x u_hat = Nat.rec x (fun k xk ↦ if k < t then x else
      let dk := leqrGameAdversaryInputResp A B Q R W SigmaE N θ k xk (u_hat k)
      leqrStep (A k) (B k) xk (u_hat k + dk)
        (leqrGameAdversaryProcessResp A B Q R W N θ k xk (u_hat k) dk)) := by
  funext k; induction k with | zero => rfl | succ k ih => simp [leqrGameBestRespTraj, ih]
@[simp, grind =] lemma leqrGameBestRespTraj_zero (N : ℕ) (θ : ℝ) (t : ℕ)
    (x : EuclideanSpace ℝ n) (u_hat : ℕ → EuclideanSpace ℝ m) :
    leqrGameBestRespTraj A B Q R W SigmaE N θ t x u_hat 0 = x := rfl
/-- For every `k ≤ t`, `leqrGameBestRespTraj` equals the initial state `x`. -/
theorem leqrGameBestRespTraj_of_le (N : ℕ) (θ : ℝ) {t k : ℕ} (hk : k ≤ t)
    (x : EuclideanSpace ℝ n) (u_hat : ℕ → EuclideanSpace ℝ m) :
    leqrGameBestRespTraj A B Q R W SigmaE N θ t x u_hat k = x := by
  cases k with | zero => rfl | succ k => simp [leqrGameBestRespTraj, Nat.lt_of_succ_le hk]
@[simp, grind =] lemma leqrGameBestRespTraj_self (N : ℕ) (θ : ℝ) (t : ℕ)
    (x : EuclideanSpace ℝ n) (u_hat : ℕ → EuclideanSpace ℝ m) :
    leqrGameBestRespTraj A B Q R W SigmaE N θ t x u_hat t = x :=
  leqrGameBestRespTraj_of_le A B Q R W SigmaE N θ le_rfl x u_hat
@[simp, grind =] lemma leqrGameBestRespTraj_succ_of_ge (N : ℕ) (θ : ℝ) {t k : ℕ} (hk : t ≤ k)
    (x : EuclideanSpace ℝ n) (u_hat : ℕ → EuclideanSpace ℝ m) :
    leqrGameBestRespTraj A B Q R W SigmaE N θ t x u_hat (k + 1) =
      leqrStep (A k) (B k) (leqrGameBestRespTraj A B Q R W SigmaE N θ t x u_hat k)
        (u_hat k + leqrGameAdversaryInputResp A B Q R W SigmaE N θ k
          (leqrGameBestRespTraj A B Q R W SigmaE N θ t x u_hat k) (u_hat k))
        (leqrGameAdversaryProcessResp A B Q R W N θ k
          (leqrGameBestRespTraj A B Q R W SigmaE N θ t x u_hat k) (u_hat k)
          (leqrGameAdversaryInputResp A B Q R W SigmaE N θ k
            (leqrGameBestRespTraj A B Q R W SigmaE N θ t x u_hat k) (u_hat k))) := by
  simp [leqrGameBestRespTraj, Nat.not_lt.mpr hk]
/-- Adversary input-disturbance best-response sequence $d_{k,\mathrm{br}}^*(\hat{u})$ to `u_hat`. -/
def leqrGameBestRespInput (N : ℕ) (θ : ℝ) (t : ℕ) (x : EuclideanSpace ℝ n)
    (u_hat : ℕ → EuclideanSpace ℝ m) (k : ℕ) : EuclideanSpace ℝ m :=
  leqrGameAdversaryInputResp A B Q R W SigmaE N θ k
    (leqrGameBestRespTraj A B Q R W SigmaE N θ t x u_hat k) (u_hat k)
theorem leqrGameBestRespInput_def (N : ℕ) (θ : ℝ) (t : ℕ) (x : EuclideanSpace ℝ n)
    (u_hat : ℕ → EuclideanSpace ℝ m) (k : ℕ) :
    leqrGameBestRespInput A B Q R W SigmaE N θ t x u_hat k = leqrGameAdversaryInputResp A B Q R W
      SigmaE N θ k (leqrGameBestRespTraj A B Q R W SigmaE N θ t x u_hat k) (u_hat k) := rfl
/-- Adversary process-disturbance best response $v_{k,\mathrm{br}}^*(\hat{u})$ to `u_hat`. -/
def leqrGameBestRespProcess (N : ℕ) (θ : ℝ) (t : ℕ) (x : EuclideanSpace ℝ n)
    (u_hat : ℕ → EuclideanSpace ℝ m) (k : ℕ) : EuclideanSpace ℝ n :=
  leqrGameAdversaryProcessResp A B Q R W N θ k (leqrGameBestRespTraj A B Q R W SigmaE N θ t x
    u_hat k) (u_hat k) (leqrGameBestRespInput A B Q R W SigmaE N θ t x u_hat k)
theorem leqrGameBestRespProcess_def (N : ℕ) (θ : ℝ) (t : ℕ) (x : EuclideanSpace ℝ n)
    (u_hat : ℕ → EuclideanSpace ℝ m) (k : ℕ) :
    leqrGameBestRespProcess A B Q R W SigmaE N θ t x u_hat k = leqrGameAdversaryProcessResp A B Q
      R W N θ k (leqrGameBestRespTraj A B Q R W SigmaE N θ t x u_hat k) (u_hat k)
      (leqrGameBestRespInput A B Q R W SigmaE N θ t x u_hat k) := rfl
/-- Trajectory under `(u_hat, leqrGameBestRespProcess, leqrGameBestRespInput)` equals
`leqrGameBestRespTraj`. -/
theorem leqrStateTraj_leqrGameBestResp (N : ℕ) (θ : ℝ) (t : ℕ) (x : EuclideanSpace ℝ n)
    (u_hat : ℕ → EuclideanSpace ℝ m) (k : ℕ) :
    leqrStateTraj A B t x (u_hat + leqrGameBestRespInput A B Q R W SigmaE N θ t x u_hat)
        (leqrGameBestRespProcess A B Q R W SigmaE N θ t x u_hat) k =
      leqrGameBestRespTraj A B Q R W SigmaE N θ t x u_hat k := by
  induction k with | zero => rw [leqrStateTraj_zero, leqrGameBestRespTraj_zero] | succ k ih =>
    by_cases htk : k < t
    · rw [leqrStateTraj_of_le A B htk, leqrGameBestRespTraj_of_le A B Q R W SigmaE N θ htk]
    · rw [leqrStateTraj_succ_of_ge A B (Nat.le_of_not_lt htk), leqrGameBestRespTraj_succ_of_ge A B
        Q R W SigmaE N θ (Nat.le_of_not_lt htk), ih, Pi.add_apply, leqrGameBestRespProcess_def,
        leqrGameBestRespInput_def]
/-- At `u_hat = leqrGameEqCtrl`, `leqrGameBestRespTraj` coincides with `leqrGameEqTraj`. -/
theorem leqrGameBestRespTraj_eqCtrl (N : ℕ) (θ : ℝ) (t : ℕ) (x : EuclideanSpace ℝ n) (k : ℕ) :
    leqrGameBestRespTraj A B Q R W SigmaE N θ t x (leqrGameEqCtrl A B Q R W N θ t x) k =
      leqrGameEqTraj A B Q R W N θ t x k := by
  induction k with | zero => rw [leqrGameBestRespTraj_zero, leqrGameEqTraj_zero] | succ k ih =>
    by_cases htk : k < t
    · rw [leqrGameBestRespTraj_of_le A B Q R W SigmaE N θ htk,
        leqrGameEqTraj_of_le A B Q R W N θ htk]
    · rw [leqrGameBestRespTraj_succ_of_ge A B Q R W SigmaE N θ (Nat.le_of_not_lt htk),
        leqrGameEqTraj_succ_of_ge A B Q R W N θ (Nat.le_of_not_lt htk), ih, leqrGameEqCtrl_def,
        leqrGameAdversaryInputResp_optimal, add_zero]
/-- At `u_hat = leqrGameEqCtrl`, the adversary input best response vanishes identically. -/
theorem leqrGameBestRespInput_eqCtrl (N : ℕ) (θ : ℝ) (t : ℕ) (x : EuclideanSpace ℝ n) (k : ℕ) :
    leqrGameBestRespInput A B Q R W SigmaE N θ t x (leqrGameEqCtrl A B Q R W N θ t x) k = 0 := by
  rw [leqrGameBestRespInput_def, leqrGameBestRespTraj_eqCtrl, leqrGameEqCtrl_def,
    leqrGameAdversaryInputResp_optimal]
/-- At `u_hat = leqrGameEqCtrl`, the process best response equals `leqrGameEqProcessDist`. -/
theorem leqrGameBestRespProcess_eqCtrl (N : ℕ) (θ : ℝ) (t : ℕ) (x : EuclideanSpace ℝ n) (k : ℕ) :
    leqrGameBestRespProcess A B Q R W SigmaE N θ t x (leqrGameEqCtrl A B Q R W N θ t x) k =
      leqrGameEqProcessDist A B Q R W N θ t x k := by
  rw [leqrGameBestRespProcess_def, leqrGameBestRespTraj_eqCtrl, leqrGameBestRespInput_eqCtrl,
    leqrGameEqProcessDist_def]
/-- Recursive state machine for the adversary's coupled best response against a causal `ctrl`. -/
def leqrGameCtrlBestRespIter (N : ℕ) (θ : ℝ) (t : ℕ) (x : EuclideanSpace ℝ n)
    (ctrl : ℕ → (ℕ → EuclideanSpace ℝ n) → (ℕ → EuclideanSpace ℝ m) → EuclideanSpace ℝ m) :
    ℕ → EuclideanSpace ℝ n × (ℕ → EuclideanSpace ℝ n) × (ℕ → EuclideanSpace ℝ m)
  | 0 => (x, 0, 0)
  | k + 1 => let st := leqrGameCtrlBestRespIter N θ t x ctrl k; if k < t then (x, st.2.1, st.2.2)
      else let uk := ctrl k st.2.1 st.2.2
        let dk := leqrGameAdversaryInputResp A B Q R W SigmaE N θ k st.1 uk
        let vk := leqrGameAdversaryProcessResp A B Q R W N θ k st.1 uk dk
        (leqrStep (A k) (B k) st.1 (uk + dk) vk,
          Function.update st.2.1 k vk, Function.update st.2.2 k dk)
theorem leqrGameCtrlBestRespIter_def (N : ℕ) (θ : ℝ) (t : ℕ) (x : EuclideanSpace ℝ n)
    (ctrl : ℕ → (ℕ → EuclideanSpace ℝ n) → (ℕ → EuclideanSpace ℝ m) → EuclideanSpace ℝ m) :
    leqrGameCtrlBestRespIter A B Q R W SigmaE N θ t x ctrl =
      Nat.rec (x, 0, 0) (fun k st ↦ if k < t then (x, st.2.1, st.2.2) else
        let uk := ctrl k st.2.1 st.2.2
        let dk := leqrGameAdversaryInputResp A B Q R W SigmaE N θ k st.1 uk
        let vk := leqrGameAdversaryProcessResp A B Q R W N θ k st.1 uk dk
        (leqrStep (A k) (B k) st.1 (uk + dk) vk,
          Function.update st.2.1 k vk, Function.update st.2.2 k dk)) := by
  funext k; induction k with | zero => rfl | succ k ih => simp [leqrGameCtrlBestRespIter, ih]
private lemma ctrlBestRespIter_prefix_eq (N : ℕ) (θ : ℝ) (t : ℕ) (x : EuclideanSpace ℝ n)
    (ctrl : ℕ → (ℕ → EuclideanSpace ℝ n) → (ℕ → EuclideanSpace ℝ m) → EuclideanSpace ℝ m)
    {k m₀ j : ℕ} (hkm : k ≤ m₀) (hjk : j < k) :
    (leqrGameCtrlBestRespIter A B Q R W SigmaE N θ t x ctrl m₀).2.1 j =
        (leqrGameCtrlBestRespIter A B Q R W SigmaE N θ t x ctrl k).2.1 j ∧
      (leqrGameCtrlBestRespIter A B Q R W SigmaE N θ t x ctrl m₀).2.2 j =
        (leqrGameCtrlBestRespIter A B Q R W SigmaE N θ t x ctrl k).2.2 j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  induction d with | zero => exact ⟨rfl, rfl⟩ | succ d ih =>
    obtain ⟨ihv, ihd⟩ := ih (by omega)
    rw [show k + (d + 1) = (k + d) + 1 by ring]; dsimp only [leqrGameCtrlBestRespIter]
    by_cases hkt : k + d < t
    · simp only [hkt, ↓reduceIte]; exact ⟨ihv, ihd⟩
    · simp only [hkt, ↓reduceIte, Function.update_of_ne (by omega : j ≠ k + d)]; exact ⟨ihv, ihd⟩
/-- Adversary process-disturbance best-response sequence against a causal controller `ctrl`. -/
def leqrGameCtrlBestRespProcess (N : ℕ) (θ : ℝ) (t : ℕ) (x : EuclideanSpace ℝ n)
    (ctrl : ℕ → (ℕ → EuclideanSpace ℝ n) → (ℕ → EuclideanSpace ℝ m) → EuclideanSpace ℝ m)
    (k : ℕ) : EuclideanSpace ℝ n :=
  (leqrGameCtrlBestRespIter A B Q R W SigmaE N θ t x ctrl (k + 1)).2.1 k
theorem leqrGameCtrlBestRespProcess_def (N : ℕ) (θ : ℝ) (t : ℕ) (x : EuclideanSpace ℝ n)
    (ctrl : ℕ → (ℕ → EuclideanSpace ℝ n) → (ℕ → EuclideanSpace ℝ m) → EuclideanSpace ℝ m)
    (k : ℕ) : leqrGameCtrlBestRespProcess A B Q R W SigmaE N θ t x ctrl k =
      (leqrGameCtrlBestRespIter A B Q R W SigmaE N θ t x ctrl (k + 1)).2.1 k := rfl
/-- Adversary input-disturbance best-response sequence against a causal controller `ctrl`. -/
def leqrGameCtrlBestRespInput (N : ℕ) (θ : ℝ) (t : ℕ) (x : EuclideanSpace ℝ n)
    (ctrl : ℕ → (ℕ → EuclideanSpace ℝ n) → (ℕ → EuclideanSpace ℝ m) → EuclideanSpace ℝ m)
    (k : ℕ) : EuclideanSpace ℝ m :=
  (leqrGameCtrlBestRespIter A B Q R W SigmaE N θ t x ctrl (k + 1)).2.2 k
theorem leqrGameCtrlBestRespInput_def (N : ℕ) (θ : ℝ) (t : ℕ) (x : EuclideanSpace ℝ n)
    (ctrl : ℕ → (ℕ → EuclideanSpace ℝ n) → (ℕ → EuclideanSpace ℝ m) → EuclideanSpace ℝ m)
    (k : ℕ) : leqrGameCtrlBestRespInput A B Q R W SigmaE N θ t x ctrl k =
      (leqrGameCtrlBestRespIter A B Q R W SigmaE N θ t x ctrl (k + 1)).2.2 k := rfl
private lemma ctrlBestRespInput_of_ge (N : ℕ) (θ : ℝ) {t k : ℕ} (hk : ¬k < t)
    (x : EuclideanSpace ℝ n)
    (ctrl : ℕ → (ℕ → EuclideanSpace ℝ n) → (ℕ → EuclideanSpace ℝ m) → EuclideanSpace ℝ m) :
    leqrGameCtrlBestRespInput A B Q R W SigmaE N θ t x ctrl k =
      leqrGameAdversaryInputResp A B Q R W SigmaE N θ k
        (leqrGameCtrlBestRespIter A B Q R W SigmaE N θ t x ctrl k).1
        (ctrl k (leqrGameCtrlBestRespIter A B Q R W SigmaE N θ t x ctrl k).2.1
          (leqrGameCtrlBestRespIter A B Q R W SigmaE N θ t x ctrl k).2.2) := by
  dsimp only [leqrGameCtrlBestRespInput_def, leqrGameCtrlBestRespIter]; simp [hk]
private lemma ctrlBestRespProcess_of_ge (N : ℕ) (θ : ℝ) {t k : ℕ} (hk : ¬k < t)
    (x : EuclideanSpace ℝ n)
    (ctrl : ℕ → (ℕ → EuclideanSpace ℝ n) → (ℕ → EuclideanSpace ℝ m) → EuclideanSpace ℝ m) :
    leqrGameCtrlBestRespProcess A B Q R W SigmaE N θ t x ctrl k =
      leqrGameAdversaryProcessResp A B Q R W N θ k
        (leqrGameCtrlBestRespIter A B Q R W SigmaE N θ t x ctrl k).1
        (ctrl k (leqrGameCtrlBestRespIter A B Q R W SigmaE N θ t x ctrl k).2.1
          (leqrGameCtrlBestRespIter A B Q R W SigmaE N θ t x ctrl k).2.2)
        (leqrGameCtrlBestRespInput A B Q R W SigmaE N θ t x ctrl k) := by
  dsimp only [leqrGameCtrlBestRespProcess_def, leqrGameCtrlBestRespIter]
  simp [hk, ctrlBestRespInput_of_ge A B Q R W SigmaE N θ hk x ctrl]
private lemma ctrlBestResp_traj_and_ctrl_eq (N : ℕ) (θ : ℝ) (t : ℕ) (x : EuclideanSpace ℝ n)
    {ctrl : ℕ → (ℕ → EuclideanSpace ℝ n) → (ℕ → EuclideanSpace ℝ m) → EuclideanSpace ℝ m}
    (hctrl : IsCausalGameCtrl t ctrl) (k : ℕ) :
    let vstar := leqrGameCtrlBestRespProcess A B Q R W SigmaE N θ t x ctrl
    let dstar := leqrGameCtrlBestRespInput A B Q R W SigmaE N θ t x ctrl
    ctrl k vstar dstar = ctrl k (leqrGameCtrlBestRespIter A B Q R W SigmaE N θ t x ctrl k).2.1
        (leqrGameCtrlBestRespIter A B Q R W SigmaE N θ t x ctrl k).2.2 ∧
      leqrStateTraj A B t x ((fun j ↦ ctrl j vstar dstar) + dstar) vstar k =
        (leqrGameCtrlBestRespIter A B Q R W SigmaE N θ t x ctrl k).1 := by
  intro vstar dstar
  have hc : ∀ m₀, ctrl m₀ vstar dstar =
      ctrl m₀ (leqrGameCtrlBestRespIter A B Q R W SigmaE N θ t x ctrl m₀).2.1
        (leqrGameCtrlBestRespIter A B Q R W SigmaE N θ t x ctrl m₀).2.2 := fun m₀ ↦
    hctrl m₀ vstar _ dstar _ fun j _ hjm ↦
      have hp := ctrlBestRespIter_prefix_eq A B Q R W SigmaE N θ t x ctrl hjm (Nat.lt_succ_self j)
      ⟨hp.1.symm, hp.2.symm⟩
  refine ⟨hc k, ?_⟩
  induction k with | zero => rw [leqrStateTraj_zero]; rfl | succ k ih =>
    by_cases htk : k < t
    · rw [leqrStateTraj_of_le A B htk]; dsimp only [leqrGameCtrlBestRespIter]; simp [htk]
    · rw [leqrStateTraj_succ_of_ge A B (Nat.le_of_not_lt htk), ih, Pi.add_apply, hc k]
      dsimp only [leqrGameCtrlBestRespIter, vstar, dstar]; simp only [htk, ↓reduceIte]
      rw [ctrlBestRespProcess_of_ge A B Q R W SigmaE N θ htk x ctrl,
        ctrlBestRespInput_of_ge A B Q R W SigmaE N θ htk x ctrl]
/-- Exact characterization of `leqrGameCtrlBestRespInput` and
`leqrGameCtrlBestRespProcess` along the closed-loop trajectory for `t ≤ k`. -/
theorem leqrGameCtrlBestResp_eq (N : ℕ) (θ : ℝ) {t k : ℕ} (hk : t ≤ k) (x : EuclideanSpace ℝ n)
    {ctrl : ℕ → (ℕ → EuclideanSpace ℝ n) → (ℕ → EuclideanSpace ℝ m) → EuclideanSpace ℝ m}
    (hctrl : IsCausalGameCtrl t ctrl) :
    let vstar := leqrGameCtrlBestRespProcess A B Q R W SigmaE N θ t x ctrl
    let dstar := leqrGameCtrlBestRespInput A B Q R W SigmaE N θ t x ctrl
    let xTraj := leqrStateTraj A B t x ((fun j ↦ ctrl j vstar dstar) + dstar) vstar
    dstar k = leqrGameAdversaryInputResp A B Q R W SigmaE N θ k (xTraj k) (ctrl k vstar dstar) ∧
      vstar k = leqrGameAdversaryProcessResp A B Q R W N θ k (xTraj k) (ctrl k vstar dstar)
        (dstar k) := by
  intro vstar dstar xTraj
  obtain ⟨hc, hx⟩ := ctrlBestResp_traj_and_ctrl_eq A B Q R W SigmaE N θ t x hctrl k
  have hnot : ¬k < t := Nat.not_lt.mpr hk
  dsimp only [vstar, dstar, xTraj]
  exact ⟨by rw [ctrlBestRespInput_of_ge A B Q R W SigmaE N θ hnot x ctrl, ← hc, ← hx],
    by rw [ctrlBestRespProcess_of_ge A B Q R W SigmaE N θ hnot x ctrl, ← hc, ← hx]⟩
end GameBestResp

/-! ### 2. Exact Game Completion-of-Squares and Telescoping Identity -/

section TelescopingIdentity
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
variable (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (Q : ℕ → Matrix n n ℝ)
  (R : ℕ → Matrix m m ℝ) (W : ℕ → Matrix n n ℝ) (SigmaE : ℕ → Matrix m m ℝ)

/-- Single-step dynamic game completion-of-squares identity at step `k < N` for nonzero `θ`. -/
theorem leqr_game_step_completion_of_squares {N k : ℕ} (hk : k < N) {θ : ℝ} (hθ : θ ≠ 0)
    (hQ : ∀ j ≤ N, (Q j).PosSemidef) (hR : ∀ j < N, (R j).PosDef) (hW : ∀ j < N, (W j).PosDef)
    (hSigma : ∀ j < N, (SigmaE j).PosDef) (hS : IsLEQRFeasible A B Q R W N θ)
    (hXi : IsRandLEQRFeasible A B Q R W SigmaE N θ) (xk : EuclideanSpace ℝ n)
    (uk : EuclideanSpace ℝ m) (vk : EuclideanSpace ℝ n) (dk : EuclideanSpace ℝ m) :
    ⟪xk, (Q k).toEuclideanLin xk⟫ + ⟪uk + dk, (R k).toEuclideanLin (uk + dk)⟫ -
        (1 / (2 * θ)) * (⟪vk, (W k)⁻¹.toEuclideanLin vk⟫ +
          ⟪dk, (SigmaE k)⁻¹.toEuclideanLin dk⟫) +
        ⟪leqrStep (A k) (B k) xk (uk + dk) vk,
          (leqrRiccatiP A B Q R W N θ (k + 1)).toEuclideanLin
            (leqrStep (A k) (B k) xk (uk + dk) vk)⟫ =
      ⟪xk, (leqrRiccatiP A B Q R W N θ k).toEuclideanLin xk⟫ +
        ⟪uk - (leqrGain A B Q R W N θ k).toEuclideanLin xk,
          (leqrRandGtilde A B Q R W SigmaE N θ k).toEuclideanLin
            (uk - (leqrGain A B Q R W N θ k).toEuclideanLin xk)⟫ -
        (1 / (2 * θ)) * ⟪dk - leqrGameAdversaryInputResp A B Q R W SigmaE N θ k xk uk,
          (leqrRandXi A B Q R W SigmaE N θ k).toEuclideanLin
            (dk - leqrGameAdversaryInputResp A B Q R W SigmaE N θ k xk uk)⟫ -
        (1 / (2 * θ)) * ⟪vk - leqrGameAdversaryProcessResp A B Q R W N θ k xk uk dk,
          (leqrRiccatiS A B Q R W N θ k).toEuclideanLin
            (vk - leqrGameAdversaryProcessResp A B Q R W N θ k xk uk dk)⟫ := by
  have hwell := isLEQRWellDefined_and_posSemidef_of_isLEQRFeasible hQ hR hW hS
  set z := (A k).toEuclideanLin xk + (B k).toEuclideanLin (uk + dk)
  set rk := uk - (leqrGain A B Q R W N θ k).toEuclideanLin xk
  have hv_sq := leqr_adversarial_completeSquare hθ (hwell.2.1 (k + 1) hk).isHermitian.isSymm
    (hW k hk).isHermitian.isSymm (hS k hk).isUnit z vk
  rw [← leqrRiccatiS_eq_leqrPrecisionPencil, ← leqrRiccatiPtilde_eq_leqrTiltedMatrix,
    ← leqrGameAdversaryProcessResp_def] at hv_sq
  have hu_sq := leqr_step_completion_of_squares A B Q R W hk (hR k hk) (hwell.2.2.1 k hk) xk
    (uk + dk)
  rw [show uk + dk - (leqrGain A B Q R W N θ k).toEuclideanLin xk = rk + dk by
    dsimp only [rk]; abel] at hu_sq
  have hd_sq := leqr_adversarial_completeSquare hθ (hwell.2.2.2 k hk).isHermitian.isSymm
    (hSigma k hk).isHermitian.isSymm (hXi k hk).isUnit rk dk
  rw [← leqrRandXi_eq_leqrPrecisionPencil, ← leqrRandGtilde_eq_leqrTiltedMatrix,
    ← leqrGameAdversaryInputResp_def] at hd_sq
  rw [leqrStep_def]; change _ + ⟪z + vk, _⟫ = _; linarith [hv_sq, hu_sq, hd_sq]
private def gameStepQuad (N : ℕ) (θ : ℝ) (k : ℕ) (xk : EuclideanSpace ℝ n)
    (uk dk : EuclideanSpace ℝ m) (vk : EuclideanSpace ℝ n) : ℝ :=
  ⟪uk - (leqrGain A B Q R W N θ k).toEuclideanLin xk,
      (leqrRandGtilde A B Q R W SigmaE N θ k).toEuclideanLin
        (uk - (leqrGain A B Q R W N θ k).toEuclideanLin xk)⟫ -
    (1 / (2 * θ)) * ⟪dk - leqrGameAdversaryInputResp A B Q R W SigmaE N θ k xk uk,
      (leqrRandXi A B Q R W SigmaE N θ k).toEuclideanLin
        (dk - leqrGameAdversaryInputResp A B Q R W SigmaE N θ k xk uk)⟫ -
    (1 / (2 * θ)) * ⟪vk - leqrGameAdversaryProcessResp A B Q R W N θ k xk uk dk,
      (leqrRiccatiS A B Q R W N θ k).toEuclideanLin
        (vk - leqrGameAdversaryProcessResp A B Q R W N θ k xk uk dk)⟫
/-- **Exact zero-sum dynamic game telescoping identity**: for `t ≤ N`, nonzero `θ`, and joint
feasibility `hS`, `hXi`, `leqrGameCost` decomposes into `⟪x, P_t x⟫` plus the sum of
three completed-square control and adversary deviation forms across `t ≤ k < N`. -/
theorem leqrGameCost_eq_quad_add_sum {θ : ℝ} {t N : ℕ} (ht : t ≤ N) (hθ : θ ≠ 0)
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef) (hW : ∀ k < N, (W k).PosDef)
    (hSigma : ∀ k < N, (SigmaE k).PosDef) (hS : IsLEQRFeasible A B Q R W N θ)
    (hXi : IsRandLEQRFeasible A B Q R W SigmaE N θ) (x : EuclideanSpace ℝ n)
    (u_hat : ℕ → EuclideanSpace ℝ m) (v : ℕ → EuclideanSpace ℝ n) (d : ℕ → EuclideanSpace ℝ m) :
    leqrGameCost A B Q R W SigmaE θ t N x u_hat v d =
      ⟪x, (leqrRiccatiP A B Q R W N θ t).toEuclideanLin x⟫ +
        ∑ k ∈ Finset.Ico t N,
          (⟪u_hat k - (leqrGain A B Q R W N θ k).toEuclideanLin
              (leqrStateTraj A B t x (u_hat + d) v k),
            (leqrRandGtilde A B Q R W SigmaE N θ k).toEuclideanLin
              (u_hat k - (leqrGain A B Q R W N θ k).toEuclideanLin
                (leqrStateTraj A B t x (u_hat + d) v k))⟫ -
          (1 / (2 * θ)) *
            ⟪d k - leqrGameAdversaryInputResp A B Q R W SigmaE N θ k
                (leqrStateTraj A B t x (u_hat + d) v k) (u_hat k),
              (leqrRandXi A B Q R W SigmaE N θ k).toEuclideanLin
                (d k - leqrGameAdversaryInputResp A B Q R W SigmaE N θ k
                  (leqrStateTraj A B t x (u_hat + d) v k) (u_hat k))⟫ -
          (1 / (2 * θ)) *
            ⟪v k - leqrGameAdversaryProcessResp A B Q R W N θ k
                (leqrStateTraj A B t x (u_hat + d) v k) (u_hat k) (d k),
              (leqrRiccatiS A B Q R W N θ k).toEuclideanLin
                (v k - leqrGameAdversaryProcessResp A B Q R W N θ k
                  (leqrStateTraj A B t x (u_hat + d) v k) (u_hat k) (d k))⟫) := by
  change _ = _ + ∑ k ∈ Finset.Ico t N, gameStepQuad A B Q R W SigmaE N θ k
    (leqrStateTraj A B t x (u_hat + d) v k) (u_hat k) (d k) (v k)
  suffices h : ∀ len : ℕ, ∀ t₀ ≤ N, N - t₀ = len → ∀ x₀ : EuclideanSpace ℝ n,
      leqrGameCost A B Q R W SigmaE θ t₀ N x₀ u_hat v d =
        ⟪x₀, (leqrRiccatiP A B Q R W N θ t₀).toEuclideanLin x₀⟫ +
          ∑ k ∈ Finset.Ico t₀ N, gameStepQuad A B Q R W SigmaE N θ k
            (leqrStateTraj A B t₀ x₀ (u_hat + d) v k) (u_hat k) (d k) (v k) from
    h (N - t) t ht rfl x
  intro len; induction len with
  | zero => intro t₀ ht₀ hsub x₀; obtain rfl : t₀ = N := by omega
            rw [leqrGameCost_self, leqrRiccatiP_terminal, Finset.Ico_self, Finset.sum_empty,
              add_zero]
  | succ len ih =>
    intro t₀ ht₀ hsub x₀; have ht_lt : t₀ < N := by omega
    set x₁ := leqrStep (A t₀) (B t₀) x₀ (u_hat t₀ + d t₀) (v t₀)
    have hsum_shift : ∑ k ∈ Finset.Ico (t₀ + 1) N, gameStepQuad A B Q R W SigmaE N θ k
          (leqrStateTraj A B (t₀ + 1) x₁ (u_hat + d) v k) (u_hat k) (d k) (v k) =
        ∑ k ∈ Finset.Ico (t₀ + 1) N, gameStepQuad A B Q R W SigmaE N θ k
          (leqrStateTraj A B t₀ x₀ (u_hat + d) v k) (u_hat k) (d k) (v k) :=
      Finset.sum_congr rfl fun k hk ↦ by
        have htraj := leqrStateTraj_eq_succ_of_gt A B (Finset.mem_Ico.mp hk).1 x₀ (u_hat + d) v
        simp only [x₁, Pi.add_apply] at htraj ⊢; rw [htraj]
    have hstep := leqr_game_step_completion_of_squares A B Q R W SigmaE ht_lt hθ hQ hR hW hSigma
      hS hXi x₀ (u_hat t₀) (v t₀) (d t₀)
    rw [leqrGameCost_of_lt A B Q R W SigmaE θ ht_lt, ih (t₀ + 1) ht_lt (by omega) x₁, hsum_shift,
      Finset.sum_eq_sum_Ico_succ_bot ht_lt, leqrStateTraj_self]
    dsimp only [gameStepQuad] at hstep ⊢; linarith [hstep]
end TelescopingIdentity

/-! ### 3. Saddle-Point Optimality and Bellman Value Characterization -/

section SaddlePointAndBellman
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
variable {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ} {Q : ℕ → Matrix n n ℝ}
  {R : ℕ → Matrix m m ℝ} {W : ℕ → Matrix n n ℝ} {SigmaE : ℕ → Matrix m m ℝ}

/-- **Equilibrium game value**: for nonzero `θ` and `t ≤ N`, evaluating
`leqrGameCost` at the open-loop equilibrium triple
`(leqrGameEqCtrl, leqrGameEqProcessDist, 0)` equals `⟪x, P_t x⟫`. -/
theorem leqrGameCost_eqCtrl_eq {θ : ℝ} {t N : ℕ} (ht : t ≤ N) (hθ : θ ≠ 0)
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef) (hW : ∀ k < N, (W k).PosDef)
    (hS : IsLEQRFeasible A B Q R W N θ) (x : EuclideanSpace ℝ n) :
    leqrGameCost A B Q R W SigmaE θ t N x (leqrGameEqCtrl A B Q R W N θ t x)
        (leqrGameEqProcessDist A B Q R W N θ t x) 0 =
      ⟪x, (leqrRiccatiP A B Q R W N θ t).toEuclideanLin x⟫ := by
  have hwell := isLEQRWellDefined_and_posSemidef_of_isLEQRFeasible hQ hR hW hS
  suffices h : ∀ len : ℕ, ∀ t₀ ≤ N, N - t₀ = len → ∀ x₀ : EuclideanSpace ℝ n,
      leqrGameCost A B Q R W SigmaE θ t₀ N x₀ (leqrGameEqCtrl A B Q R W N θ t₀ x₀)
          (leqrGameEqProcessDist A B Q R W N θ t₀ x₀) 0 =
        ⟪x₀, (leqrRiccatiP A B Q R W N θ t₀).toEuclideanLin x₀⟫ from h (N - t) t ht rfl x
  intro len; induction len with
  | zero => intro t₀ ht₀ hsub x₀; obtain rfl : t₀ = N := by omega
            rw [leqrGameCost_self, leqrRiccatiP_terminal]
  | succ len ih =>
    intro t₀ ht₀ hsub x₀; have ht_lt : t₀ < N := by omega
    let ustar := leqrGameEqCtrl A B Q R W N θ t₀ x₀
    let vstar := leqrGameEqProcessDist A B Q R W N θ t₀ x₀
    let x₁ := leqrStep (A t₀) (B t₀) x₀ (ustar t₀ + 0) (vstar t₀)
    have htraj_shift : ∀ k, t₀ + 1 ≤ k →
        leqrGameEqTraj A B Q R W N θ t₀ x₀ k = leqrGameEqTraj A B Q R W N θ (t₀ + 1) x₁ k := by
      intro k hk; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      induction d with
      | zero => dsimp only [x₁, ustar, vstar]; rw [Nat.add_zero, leqrGameEqTraj_succ_of_ge A B Q R
          W N θ le_rfl, leqrGameEqTraj_self, add_zero, leqrGameEqProcessDist_def,
          leqrGameEqCtrl_def, leqrGameEqTraj_self, leqrGameEqTraj_self]
      | succ d ihd => rw [show t₀ + 1 + (d + 1) = (t₀ + 1 + d) + 1 by ring,
          leqrGameEqTraj_succ_of_ge A B Q R W N θ (by omega),
          leqrGameEqTraj_succ_of_ge A B Q R W N θ (by omega), ihd (by omega)]
    have hshift : leqrGameCost A B Q R W SigmaE θ (t₀ + 1) N x₁ ustar vstar 0 =
        leqrGameCost A B Q R W SigmaE θ (t₀ + 1) N x₁ (leqrGameEqCtrl A B Q R W N θ (t₀ + 1) x₁)
          (leqrGameEqProcessDist A B Q R W N θ (t₀ + 1) x₁) 0 :=
      leqrGameCost_congr A B Q R W SigmaE θ (t₀ + 1) N x₁ fun k hk₁ _ ↦
        ⟨by dsimp only [ustar]; rw [leqrGameEqCtrl_def, leqrGameEqCtrl_def, htraj_shift k hk₁],
          by dsimp only [vstar]; rw [leqrGameEqProcessDist_def, leqrGameEqProcessDist_def,
            leqrGameEqCtrl_def, leqrGameEqCtrl_def, htraj_shift k hk₁], rfl⟩
    set z₀ := (A t₀).toEuclideanLin x₀ + (B t₀).toEuclideanLin (ustar t₀)
    have hu_eq : ustar t₀ = (leqrGain A B Q R W N θ t₀).toEuclideanLin x₀ := by
      dsimp only [ustar]; rw [leqrGameEqCtrl_def, leqrGameEqTraj_self]
    have hv_sq := leqr_adversarial_completeSquare hθ (hwell.2.1 (t₀ + 1) ht_lt).isHermitian.isSymm
      (hW t₀ ht_lt).isHermitian.isSymm (hS t₀ ht_lt).isUnit z₀ (vstar t₀)
    rw [← leqrRiccatiS_eq_leqrPrecisionPencil, ← leqrRiccatiPtilde_eq_leqrTiltedMatrix,
      show (2 * θ) • (leqrRiccatiS A B Q R W N θ t₀)⁻¹.toEuclideanLin
          ((leqrRiccatiP A B Q R W N θ (t₀ + 1)).toEuclideanLin z₀) = vstar t₀ by
        dsimp only [vstar, z₀]; rw [leqrGameEqProcessDist_def, leqrGameAdversaryProcessResp_def,
          leqrGameEqTraj_self, leqrGameEqCtrl_def, leqrGameEqTraj_self, ← hu_eq, add_zero],
      sub_self, map_zero, inner_zero_right, mul_zero, zero_add] at hv_sq
    have hu_sq := leqr_step_completion_of_squares A B Q R W ht_lt (hR t₀ ht_lt)
      (hwell.2.2.1 t₀ ht_lt) x₀ (ustar t₀)
    rw [hu_eq, sub_self, map_zero, inner_zero_right, add_zero] at hu_sq
    rw [leqrGameCost_of_lt A B Q R W SigmaE θ ht_lt]
    simp only [Pi.zero_apply, add_zero, map_zero, inner_zero_right]
    rw [show leqrStep (A t₀) (B t₀) x₀ (ustar t₀) (vstar t₀) = x₁ by
        dsimp only [x₁]; rw [add_zero], hshift, ih (t₀ + 1) ht_lt (by omega) x₁]
    dsimp only [x₁, z₀] at hv_sq ⊢
    rw [add_zero, leqrStep_def, show leqrGameEqCtrl A B Q R W N θ t₀ x₀ = ustar from rfl,
      show leqrGameEqProcessDist A B Q R W N θ t₀ x₀ = vstar from rfl]
    rw [hu_eq] at hv_sq ⊢; linarith [hv_sq, hu_sq]
/-- **Upper feedback saddle inequality**: for `θ > 0` and `t ≤ N`, the optimal causal
state-feedback controller `leqrGameOptFeedbackCtrl` guarantees game cost at most
`⟪x, P_t x⟫` against every adversary disturbance pair `(v, d)`. -/
theorem leqrGameCost_optFeedbackCtrl_le {θ : ℝ} {t N : ℕ} (ht : t ≤ N) (hθ : 0 < θ)
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef) (hW : ∀ k < N, (W k).PosDef)
    (hSigma : ∀ k < N, (SigmaE k).PosDef) (hS : IsLEQRFeasible A B Q R W N θ)
    (hXi : IsRandLEQRFeasible A B Q R W SigmaE N θ) (x : EuclideanSpace ℝ n)
    (v : ℕ → EuclideanSpace ℝ n) (d : ℕ → EuclideanSpace ℝ m) :
    leqrGameCost A B Q R W SigmaE θ t N x
        (fun k ↦ leqrGameOptFeedbackCtrl A B Q R W N θ t x k v d) v d ≤
      ⟪x, (leqrRiccatiP A B Q R W N θ t).toEuclideanLin x⟫ := by
  rw [leqrGameCost_eq_quad_add_sum A B Q R W SigmaE ht hθ.ne' hQ hR hW hSigma hS hXi]
  have hcoef : 0 < 1 / (2 * θ) := by positivity
  refine add_le_of_nonpos_right (Finset.sum_nonpos fun k hk ↦ ?_)
  have hkm := Finset.mem_Ico.mp hk
  set xk := leqrStateTraj A B t x ((fun j ↦ leqrGameOptFeedbackCtrl A B Q R W N θ t x j v d) + d)
    v k
  set uk := (leqrGain A B Q R W N θ k).toEuclideanLin xk
  rw [leqrGameOptFeedbackCtrl_eq_gain_mul_traj A B Q R W N θ t x v d k, sub_self, map_zero,
    inner_zero_right]
  linarith [mul_nonneg hcoef.le (inner_toEuclideanLin_nonneg (hXi k hkm.2).posSemidef
      (d k - leqrGameAdversaryInputResp A B Q R W SigmaE N θ k xk uk)),
    mul_nonneg hcoef.le (inner_toEuclideanLin_nonneg (hS k hkm.2).posSemidef
      (v k - leqrGameAdversaryProcessResp A B Q R W N θ k xk uk (d k)))]
/-- **Uniqueness of the equilibrium adversary under feedback control**: under
`leqrGameOptFeedbackCtrl` with `θ > 0` and `t ≤ N`, equality `leqrGameCost ... =
⟪x, P_t x⟫` holds if and only if `d k = 0` and `v k = leqrGameEqProcessDist ... k` for every
`t ≤ k < N`. -/
theorem leqrGameCost_optFeedbackCtrl_eq_iff {θ : ℝ} {t N : ℕ} (ht : t ≤ N) (hθ : 0 < θ)
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef) (hW : ∀ k < N, (W k).PosDef)
    (hSigma : ∀ k < N, (SigmaE k).PosDef) (hS : IsLEQRFeasible A B Q R W N θ)
    (hXi : IsRandLEQRFeasible A B Q R W SigmaE N θ) (x : EuclideanSpace ℝ n)
    (v : ℕ → EuclideanSpace ℝ n) (d : ℕ → EuclideanSpace ℝ m) :
    leqrGameCost A B Q R W SigmaE θ t N x
        (fun k ↦ leqrGameOptFeedbackCtrl A B Q R W N θ t x k v d) v d =
      ⟪x, (leqrRiccatiP A B Q R W N θ t).toEuclideanLin x⟫ ↔
        ∀ k ∈ Finset.Ico t N, d k = 0 ∧ v k = leqrGameEqProcessDist A B Q R W N θ t x k := by
  let ufb : ℕ → EuclideanSpace ℝ m := fun k ↦ leqrGameOptFeedbackCtrl A B Q R W N θ t x k v d
  let xTraj := leqrStateTraj A B t x (ufb + d) v
  let d_diff := fun k ↦ d k - leqrGameAdversaryInputResp A B Q R W SigmaE N θ k (xTraj k) (ufb k)
  let v_diff := fun k ↦ v k - leqrGameAdversaryProcessResp A B Q R W N θ k (xTraj k) (ufb k) (d k)
  have hufb : ∀ k, ufb k = (leqrGain A B Q R W N θ k).toEuclideanLin (xTraj k) := fun k ↦
    leqrGameOptFeedbackCtrl_eq_gain_mul_traj A B Q R W N θ t x v d k
  have htele := leqrGameCost_eq_quad_add_sum A B Q R W SigmaE ht hθ.ne' hQ hR hW hSigma hS hXi
    x ufb v d
  have hcoef : 0 < 1 / (2 * θ) := by positivity
  refine ⟨fun heq ↦ ?_, fun hdv ↦ ?_⟩
  · have hrewrite : ∑ k ∈ Finset.Ico t N,
        (⟪ufb k - (leqrGain A B Q R W N θ k).toEuclideanLin (xTraj k),
            (leqrRandGtilde A B Q R W SigmaE N θ k).toEuclideanLin
              (ufb k - (leqrGain A B Q R W N θ k).toEuclideanLin (xTraj k))⟫ -
          (1 / (2 * θ)) * ⟪d_diff k, (leqrRandXi A B Q R W SigmaE N θ k).toEuclideanLin
            (d_diff k)⟫ -
          (1 / (2 * θ)) * ⟪v_diff k, (leqrRiccatiS A B Q R W N θ k).toEuclideanLin (v_diff k)⟫) =
        -(∑ k ∈ Finset.Ico t N, ((1 / (2 * θ)) * ⟪d_diff k, (leqrRandXi A B Q R W SigmaE N θ k
              ).toEuclideanLin (d_diff k)⟫ +
            (1 / (2 * θ)) * ⟪v_diff k, (leqrRiccatiS A B Q R W N θ k).toEuclideanLin
              (v_diff k)⟫)) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hufb k, sub_self, map_zero, inner_zero_right]; ring
    have hnn : ∀ k ∈ Finset.Ico t N, 0 ≤ (1 / (2 * θ)) *
        ⟪d_diff k, (leqrRandXi A B Q R W SigmaE N θ k).toEuclideanLin (d_diff k)⟫ +
        (1 / (2 * θ)) * ⟪v_diff k, (leqrRiccatiS A B Q R W N θ k).toEuclideanLin (v_diff k)⟫ :=
      fun k hk ↦ add_nonneg (mul_nonneg hcoef.le (inner_toEuclideanLin_nonneg (hXi k
          (Finset.mem_Ico.mp hk).2).posSemidef _))
        (mul_nonneg hcoef.le (inner_toEuclideanLin_nonneg (hS k
          (Finset.mem_Ico.mp hk).2).posSemidef _))
    change leqrGameCost A B Q R W SigmaE θ t N x ufb v d = _ at heq; rw [heq] at htele
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (by
      dsimp only [d_diff, v_diff] at hrewrite; linarith [htele, hrewrite])
    have hpoint : ∀ k ∈ Finset.Ico t N, d k = 0 ∧
        v k = leqrGameAdversaryProcessResp A B Q R W N θ k (xTraj k) (ufb k) 0 := fun k hk ↦ by
      have hkm := Finset.mem_Ico.mp hk
      obtain ⟨h1_eq, h2_eq⟩ := (add_eq_zero_iff_of_nonneg
        (mul_nonneg hcoef.le (inner_toEuclideanLin_nonneg (hXi k hkm.2).posSemidef (d_diff k)))
        (mul_nonneg hcoef.le (inner_toEuclideanLin_nonneg (hS k hkm.2).posSemidef (v_diff k)))).mp
        (hzero k hk)
      have hd0 := (inner_toEuclideanLin_eq_zero_iff (hXi k hkm.2) (d_diff k)).mp
        ((mul_eq_zero.mp h1_eq).resolve_left hcoef.ne')
      have hv0 := (inner_toEuclideanLin_eq_zero_iff (hS k hkm.2) (v_diff k)).mp
        ((mul_eq_zero.mp h2_eq).resolve_left hcoef.ne')
      have hdk_eq : d k = 0 := by
        dsimp only [d_diff] at hd0; rwa [hufb k, leqrGameAdversaryInputResp_optimal, sub_zero] at
          hd0
      exact ⟨hdk_eq, by dsimp only [v_diff] at hv0; rw [hdk_eq] at hv0; exact sub_eq_zero.mp hv0⟩
    have htraj_eq : ∀ k, t ≤ k → k ≤ N → xTraj k = leqrGameEqTraj A B Q R W N θ t x k := by
      intro k htk hkN; obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le htk
      induction s with
      | zero => dsimp only [xTraj]; rw [Nat.add_zero, leqrStateTraj_self, leqrGameEqTraj_self]
      | succ s ihs =>
        obtain ⟨hd_p, hv_p⟩ := hpoint (t + s) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        rw [show t + (s + 1) = (t + s) + 1 by ring]; dsimp only [xTraj]
        rw [leqrStateTraj_succ_of_ge A B (by omega), leqrGameEqTraj_succ_of_ge A B Q R W N θ
          (by omega), Pi.add_apply, hd_p, add_zero, hv_p, hufb (t + s)]
        dsimp only [xTraj] at ihs ⊢; rw [ihs (by omega) (by omega)]
    intro k hk; have hkm := Finset.mem_Ico.mp hk; obtain ⟨hdk, hvk⟩ := hpoint k hk
    exact ⟨hdk, by rw [hvk, hufb k, htraj_eq k hkm.1 hkm.2.le, leqrGameEqProcessDist_def,
      leqrGameEqCtrl_def]⟩
  · have htraj_congr : ∀ k, t ≤ k → k ≤ N →
        leqrClosedLoopTraj A B (leqrGain A B Q R W N θ) t x d v k =
          leqrGameEqTraj A B Q R W N θ t x k := by
      intro k htk hkN; obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le htk
      induction s with
      | zero => rw [Nat.add_zero, leqrClosedLoopTraj_self, leqrGameEqTraj_self]
      | succ s ihs =>
        obtain ⟨hd_s, hv_s⟩ := hdv (t + s) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        rw [show t + (s + 1) = (t + s) + 1 by ring, leqrClosedLoopTraj_succ_of_ge A B _ (by omega),
          leqrGameEqTraj_succ_of_ge A B Q R W N θ (by omega), ihs (by omega) (by omega)]
        dsimp only; rw [hd_s, add_zero, hv_s, leqrGameEqProcessDist_def, leqrGameEqCtrl_def]
    have hcongr := leqrGameCost_congr A B Q R W SigmaE θ t N x (u₁ := ufb) (v₁ := v) (d₁ := d)
      (u₂ := leqrGameEqCtrl A B Q R W N θ t x) (v₂ := leqrGameEqProcessDist A B Q R W N θ t x)
      (d₂ := 0) fun k hk₁ hk₂ ↦ by
      obtain ⟨hdk, hvk⟩ := hdv k (Finset.mem_Ico.mpr ⟨hk₁, hk₂⟩)
      exact ⟨by dsimp only [ufb]; rw [leqrGameOptFeedbackCtrl_def, htraj_congr k hk₁ hk₂.le,
        leqrGameEqCtrl_def], hvk, hdk⟩
    change leqrGameCost A B Q R W SigmaE θ t N x ufb v d = _
    rw [hcongr]; exact leqrGameCost_eqCtrl_eq ht hθ.ne' hQ hR hW hS x
/-- **Adversary best-response lower inequality (open-loop control)**: for `θ > 0`, `t ≤ N`, and
`u_hat`, `(leqrGameBestRespProcess, leqrGameBestRespInput)` enforces cost at least `⟪x, P_t x⟫`. -/
theorem leqrGameCost_le_bestResp {θ : ℝ} {t N : ℕ} (ht : t ≤ N) (hθ : 0 < θ)
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef) (hW : ∀ k < N, (W k).PosDef)
    (hSigma : ∀ k < N, (SigmaE k).PosDef) (hS : IsLEQRFeasible A B Q R W N θ)
    (hXi : IsRandLEQRFeasible A B Q R W SigmaE N θ) (x : EuclideanSpace ℝ n)
    (u_hat : ℕ → EuclideanSpace ℝ m) :
    ⟪x, (leqrRiccatiP A B Q R W N θ t).toEuclideanLin x⟫ ≤ leqrGameCost A B Q R W SigmaE θ t N x
      u_hat (leqrGameBestRespProcess A B Q R W SigmaE N θ t x u_hat)
      (leqrGameBestRespInput A B Q R W SigmaE N θ t x u_hat) := by
  rw [leqrGameCost_eq_quad_add_sum A B Q R W SigmaE ht hθ.ne' hQ hR hW hSigma hS hXi]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun k hk ↦ ?_)
  simp only [leqrStateTraj_leqrGameBestResp, ← leqrGameBestRespInput_def,
    ← leqrGameBestRespProcess_def, sub_self, map_zero, inner_zero_right, mul_zero, sub_zero]
  exact inner_toEuclideanLin_nonneg
    (posDef_leqrRandGtilde_of_feasible hQ hR hW hSigma hS hXi (Finset.mem_Ico.mp hk).2).posSemidef _
/-- Uniqueness of the minimizing control against the adversary's coupled best response:
equality `leqrGameCost ... = ⟪x, P_t x⟫` holds iff `u_hat k = \tilde{K}_k x_k` for all
`t ≤ k < N`. -/
theorem leqrGameCost_bestResp_eq_iff {θ : ℝ} {t N : ℕ} (ht : t ≤ N) (hθ : 0 < θ)
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef) (hW : ∀ k < N, (W k).PosDef)
    (hSigma : ∀ k < N, (SigmaE k).PosDef) (hS : IsLEQRFeasible A B Q R W N θ)
    (hXi : IsRandLEQRFeasible A B Q R W SigmaE N θ) (x : EuclideanSpace ℝ n)
    (u_hat : ℕ → EuclideanSpace ℝ m) :
    leqrGameCost A B Q R W SigmaE θ t N x u_hat
        (leqrGameBestRespProcess A B Q R W SigmaE N θ t x u_hat)
        (leqrGameBestRespInput A B Q R W SigmaE N θ t x u_hat) =
      ⟪x, (leqrRiccatiP A B Q R W N θ t).toEuclideanLin x⟫ ↔
        ∀ k ∈ Finset.Ico t N, u_hat k = (leqrGain A B Q R W N θ k).toEuclideanLin
          (leqrGameBestRespTraj A B Q R W SigmaE N θ t x u_hat k) := by
  rw [leqrGameCost_eq_quad_add_sum A B Q R W SigmaE ht hθ.ne' hQ hR hW hSigma hS hXi]
  rw [show ∑ k ∈ Finset.Ico t N, _ = ∑ k ∈ Finset.Ico t N,
      ⟪u_hat k - (leqrGain A B Q R W N θ k).toEuclideanLin
          (leqrGameBestRespTraj A B Q R W SigmaE N θ t x u_hat k),
        (leqrRandGtilde A B Q R W SigmaE N θ k).toEuclideanLin
          (u_hat k - (leqrGain A B Q R W N θ k).toEuclideanLin
            (leqrGameBestRespTraj A B Q R W SigmaE N θ t x u_hat k))⟫ by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [leqrStateTraj_leqrGameBestResp, ← leqrGameBestRespInput_def,
      ← leqrGameBestRespProcess_def, sub_self, map_zero, inner_zero_right, mul_zero, sub_zero],
    add_eq_left, Finset.sum_eq_zero_iff_of_nonneg fun k hk ↦ inner_toEuclideanLin_nonneg
      (posDef_leqrRandGtilde_of_feasible hQ hR hW hSigma hS hXi
        (Finset.mem_Ico.mp hk).2).posSemidef _]
  refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ by rw [h k hk, sub_self, map_zero, inner_zero_right]⟩
  exact sub_eq_zero.mp ((inner_toEuclideanLin_eq_zero_iff
    (posDef_leqrRandGtilde_of_feasible hQ hR hW hSigma hS hXi (Finset.mem_Ico.mp hk).2) _).mp
    (h k hk))
private lemma bestRespTraj_eq_eqTraj {N t : ℕ} {θ : ℝ} (x : EuclideanSpace ℝ n)
    {u_hat : ℕ → EuclideanSpace ℝ m}
    (h : ∀ k ∈ Finset.Ico t N, u_hat k = (leqrGain A B Q R W N θ k).toEuclideanLin
        (leqrGameBestRespTraj A B Q R W SigmaE N θ t x u_hat k) ∨
      u_hat k = leqrGameEqCtrl A B Q R W N θ t x k) :
    ∀ k, t ≤ k → k ≤ N →
      leqrGameBestRespTraj A B Q R W SigmaE N θ t x u_hat k =
        leqrGameEqTraj A B Q R W N θ t x k := by
  intro k htk hkN; obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le htk
  induction s with
  | zero => rw [Nat.add_zero, leqrGameBestRespTraj_self, leqrGameEqTraj_self]
  | succ s ihs =>
    have ih := ihs (by omega) (by omega)
    rw [show t + (s + 1) = (t + s) + 1 by ring,
      leqrGameBestRespTraj_succ_of_ge A B Q R W SigmaE N θ (by omega),
      leqrGameEqTraj_succ_of_ge A B Q R W N θ (by omega)]
    rcases h (t + s) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) with hk | hk
    · rw [hk, ih, leqrGameAdversaryInputResp_optimal, add_zero]
    · rw [hk, ih, leqrGameEqCtrl_def, leqrGameAdversaryInputResp_optimal, add_zero]
/-- Equivalent open-loop uniqueness criterion against the adversary best response:
equality `leqrGameCost ... = ⟪x, P_t x⟫` holds iff `u_hat k = leqrGameEqCtrl ... k` for all
`t ≤ k < N`. -/
theorem leqrGameCost_bestResp_eq_iff_eqCtrl {θ : ℝ} {t N : ℕ} (ht : t ≤ N) (hθ : 0 < θ)
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef) (hW : ∀ k < N, (W k).PosDef)
    (hSigma : ∀ k < N, (SigmaE k).PosDef) (hS : IsLEQRFeasible A B Q R W N θ)
    (hXi : IsRandLEQRFeasible A B Q R W SigmaE N θ) (x : EuclideanSpace ℝ n)
    (u_hat : ℕ → EuclideanSpace ℝ m) :
    leqrGameCost A B Q R W SigmaE θ t N x u_hat
        (leqrGameBestRespProcess A B Q R W SigmaE N θ t x u_hat)
        (leqrGameBestRespInput A B Q R W SigmaE N θ t x u_hat) =
      ⟪x, (leqrRiccatiP A B Q R W N θ t).toEuclideanLin x⟫ ↔
        ∀ k ∈ Finset.Ico t N, u_hat k = leqrGameEqCtrl A B Q R W N θ t x k := by
  rw [leqrGameCost_bestResp_eq_iff ht hθ hQ hR hW hSigma hS hXi]
  refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩
  · have hmem := Finset.mem_Ico.mp hk
    rw [h k hk, bestRespTraj_eq_eqTraj x (fun j hj ↦ Or.inl (h j hj)) k hmem.1 hmem.2.le,
      leqrGameEqCtrl_def]
  · have hmem := Finset.mem_Ico.mp hk
    rw [h k hk, bestRespTraj_eq_eqTraj x (fun j hj ↦ Or.inr (h j hj)) k hmem.1 hmem.2.le,
      leqrGameEqCtrl_def]
/-- **Adversary best-response lower inequality (causal controller strategies)**: for `θ > 0`,
`t ≤ N`, and any causal controller strategy `ctrl`, the adversary's coupled best response
`(leqrGameCtrlBestRespProcess, leqrGameCtrlBestRespInput)` enforces game cost at least
`⟪x, P_t x⟫`. -/
theorem leqrGameCost_le_ctrlBestResp {θ : ℝ} {t N : ℕ} (ht : t ≤ N) (hθ : 0 < θ)
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef) (hW : ∀ k < N, (W k).PosDef)
    (hSigma : ∀ k < N, (SigmaE k).PosDef) (hS : IsLEQRFeasible A B Q R W N θ)
    (hXi : IsRandLEQRFeasible A B Q R W SigmaE N θ) (x : EuclideanSpace ℝ n)
    {ctrl : ℕ → (ℕ → EuclideanSpace ℝ n) → (ℕ → EuclideanSpace ℝ m) → EuclideanSpace ℝ m}
    (hctrl : IsCausalGameCtrl t ctrl) :
    ⟪x, (leqrRiccatiP A B Q R W N θ t).toEuclideanLin x⟫ ≤ leqrGameCost A B Q R W SigmaE θ t N x
      (fun k ↦ ctrl k (leqrGameCtrlBestRespProcess A B Q R W SigmaE N θ t x ctrl)
        (leqrGameCtrlBestRespInput A B Q R W SigmaE N θ t x ctrl))
      (leqrGameCtrlBestRespProcess A B Q R W SigmaE N θ t x ctrl)
      (leqrGameCtrlBestRespInput A B Q R W SigmaE N θ t x ctrl) := by
  rw [leqrGameCost_eq_quad_add_sum A B Q R W SigmaE ht hθ.ne' hQ hR hW hSigma hS hXi]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun k hk ↦ ?_)
  have hkm := Finset.mem_Ico.mp hk
  obtain ⟨hdk, hvk⟩ := leqrGameCtrlBestResp_eq A B Q R W SigmaE N θ hkm.1 x hctrl
  simp only [hdk, hvk, sub_self, map_zero, inner_zero_right, mul_zero, sub_zero]
  exact inner_toEuclideanLin_nonneg
    (posDef_leqrRandGtilde_of_feasible hQ hR hW hSigma hS hXi hkm.2).posSemidef _
private lemma quad_add_sub_self_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) (a b : EuclideanSpace ℝ ι) :
    ⟪a, M.toEuclideanLin a⟫ - ⟪b, M.toEuclideanLin b⟫ =
      ⟪a - b, M.toEuclideanLin (a - b)⟫ + 2 * ⟪a - b, M.toEuclideanLin b⟫ := by
  have hsym : ⟪b, M.toEuclideanLin (a - b)⟫ = ⟪a - b, M.toEuclideanLin b⟫ := by
    rw [inner_toEuclideanLin_eq_dotProduct_mulVec, inner_toEuclideanLin_eq_dotProduct_mulVec]
    exact hM.dotProduct_mulVec_comm
  conv_lhs => rw [(sub_add_cancel a b).symm]
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, hsym]; ring
private lemma leqrGameCost_eqCtrl_step_cross {θ : ℝ} {t N k : ℕ} (htk : t ≤ k) (hkN : k < N)
    (hQ : ∀ j ≤ N, (Q j).PosSemidef) (hR : ∀ j < N, (R j).PosDef)
    (hW : ∀ j < N, (W j).PosDef) (hS : IsLEQRFeasible A B Q R W N θ)
    (x : EuclideanSpace ℝ n) (u_hat : ℕ → EuclideanSpace ℝ m) :
    let ustar := leqrGameEqCtrl A B Q R W N θ t x
    let vstar := leqrGameEqProcessDist A B Q R W N θ t x
    let xstar := leqrGameEqTraj A B Q R W N θ t x
    let xTraj := leqrStateTraj A B t x (u_hat + 0) vstar
    ⟪xTraj k - xstar k, (Q k).toEuclideanLin (xstar k)⟫ +
        ⟪u_hat k - ustar k, (R k).toEuclideanLin (ustar k)⟫ +
        ⟪xTraj (k + 1) - xstar (k + 1),
          (leqrRiccatiP A B Q R W N θ (k + 1)).toEuclideanLin (xstar (k + 1))⟫ =
      ⟪xTraj k - xstar k, (leqrRiccatiP A B Q R W N θ k).toEuclideanLin (xstar k)⟫ := by
  intro ustar vstar xstar xTraj
  have hwell := isLEQRWellDefined_and_posSemidef_of_isLEQRFeasible hQ hR hW hS
  set Ptil := leqrRiccatiPtilde A B Q R W N θ k; set K := leqrGain A B Q R W N θ k
  have hHk_det := (Matrix.isUnit_iff_isUnit_det _).mp (hwell.2.2.2 k hkN).isUnit
  have hx_diff_succ : xTraj (k + 1) - xstar (k + 1) =
      (A k).toEuclideanLin (xTraj k - xstar k) + (B k).toEuclideanLin (u_hat k - ustar k) := by
    dsimp only [xTraj, xstar, vstar, ustar]
    rw [leqrStateTraj_succ_of_ge A B htk, leqrGameEqTraj_succ_of_ge A B Q R W N θ htk, leqrStep_def,
      leqrStep_def, Pi.add_apply, Pi.zero_apply, add_zero, ← leqrGameEqCtrl_def,
      ← leqrGameEqProcessDist_def]; simp only [map_sub]; abel_nf
  have hPxstar : (leqrRiccatiP A B Q R W N θ (k + 1)).toEuclideanLin (xstar (k + 1)) =
      Ptil.toEuclideanLin ((A k).toEuclideanLin (xstar k) + (B k).toEuclideanLin (ustar k)) := by
    dsimp only [xstar, ustar, Ptil]
    rw [leqrGameEqTraj_succ_of_ge A B Q R W N θ htk, leqrStep_def, ← leqrGameEqCtrl_def,
      leqrGameAdversaryProcessResp_def, leqrGameEqCtrl_def, add_zero, map_add, map_smul,
      ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply]
    ext i; simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ofLp_toEuclideanLin_apply, leqrRiccatiPtilde_def, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  have hMat1 : R k * K + (B k)ᵀ * Ptil * A k + (B k)ᵀ * Ptil * B k * K = 0 := by
    have hHK : leqrRiccatiHtilde A B Q R W N θ k * K = -((B k)ᵀ * Ptil * A k) := by
      rw [show K = leqrGain A B Q R W N θ k from rfl, leqrGain_def, Matrix.neg_mul, Matrix.mul_neg,
        ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hHk_det, Matrix.one_mul]
    rw [show (B k)ᵀ * Ptil * A k = -(leqrRiccatiHtilde A B Q R W N θ k * K) by rw [hHK, neg_neg]]
    dsimp only [Ptil]
    rw [show R k * K + -(leqrRiccatiHtilde A B Q R W N θ k * K) +
        (B k)ᵀ * leqrRiccatiPtilde A B Q R W N θ k * B k * K =
      (R k + (B k)ᵀ * leqrRiccatiPtilde A B Q R W N θ k * B k) * K -
        leqrRiccatiHtilde A B Q R W N θ k * K by
      simp only [Matrix.add_mul, Matrix.mul_assoc]; abel, ← leqrRiccatiHtilde_def, sub_self]
  have hMat2 : Q k + (A k)ᵀ * Ptil * A k + (A k)ᵀ * Ptil * B k * K =
      leqrRiccatiP A B Q R W N θ k := by
    rw [leqrRiccatiP_of_lt A B Q R W hkN θ, show K = leqrGain A B Q R W N θ k from rfl,
      leqrGain_def, Matrix.neg_mul, Matrix.mul_neg]
    dsimp only [Ptil]; simp only [Matrix.mul_assoc, sub_eq_add_neg, add_assoc]
  rw [hx_diff_succ, hPxstar]
  simp only [inner_add_left, inner_toEuclideanLin_eq_dotProduct_mulVec, WithLp.ofLp_add,
    ofLp_toEuclideanLin_apply]
  have hdotA : ∀ p q : n → ℝ, (A k *ᵥ p) ⬝ᵥ (Ptil *ᵥ q) = p ⬝ᵥ (((A k)ᵀ * Ptil) *ᵥ q) :=
    fun p q ↦ by
      symm; rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hdotB : ∀ p : m → ℝ, ∀ q : n → ℝ,
      (B k *ᵥ p) ⬝ᵥ (Ptil *ᵥ q) = p ⬝ᵥ (((B k)ᵀ * Ptil) *ᵥ q) := fun p q ↦ by
    symm; rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [hdotA, hdotB]
  have hu_ofLp : (ustar k).ofLp = K *ᵥ (xstar k).ofLp := by
    dsimp only [ustar, K]; rw [leqrGameEqCtrl_def, ofLp_toEuclideanLin_apply]
  have h_u_term : (u_hat k - ustar k).ofLp ⬝ᵥ (R k *ᵥ (ustar k).ofLp) +
      ((u_hat k - ustar k).ofLp ⬝ᵥ (((B k)ᵀ * Ptil) *ᵥ (A k *ᵥ (xstar k).ofLp)) +
        (u_hat k - ustar k).ofLp ⬝ᵥ (((B k)ᵀ * Ptil) *ᵥ (B k *ᵥ (ustar k).ofLp))) = 0 := by
    rw [hu_ofLp, ← dotProduct_add, ← dotProduct_add, show R k *ᵥ (K *ᵥ (xstar k).ofLp) +
      (((B k)ᵀ * Ptil) *ᵥ (A k *ᵥ (xstar k).ofLp) + ((B k)ᵀ * Ptil) *ᵥ (B k *ᵥ (K *ᵥ
        (xstar k).ofLp))) = 0 by rw [← Matrix.zero_mulVec (xstar k).ofLp, ← hMat1]; simp only
        [Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.mul_assoc, add_assoc], dotProduct_zero]
  have h_x_term : (xTraj k - xstar k).ofLp ⬝ᵥ (Q k *ᵥ (xstar k).ofLp) +
      ((xTraj k - xstar k).ofLp ⬝ᵥ (((A k)ᵀ * Ptil) *ᵥ (A k *ᵥ (xstar k).ofLp)) +
        (xTraj k - xstar k).ofLp ⬝ᵥ (((A k)ᵀ * Ptil) *ᵥ (B k *ᵥ (ustar k).ofLp))) =
      (xTraj k - xstar k).ofLp ⬝ᵥ (leqrRiccatiP A B Q R W N θ k *ᵥ (xstar k).ofLp) := by
    rw [hu_ofLp, ← dotProduct_add, ← dotProduct_add]; congr 1
    rw [← hMat2]; simp only [Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.mul_assoc, add_assoc]
  simp only [Matrix.mulVec_add, dotProduct_add] at h_u_term h_x_term ⊢
  linarith [h_u_term, h_x_term]
/-- Exact quadratic deviation identity for `leqrGameCost` at the fixed open-loop
equilibrium adversary `(leqrGameEqProcessDist, 0)`:
`J_game(u_hat, v^*_{eq}, 0) - J_game(u^*_{eq}, v^*_{eq}, 0) =
leqrQuadCost Q R t N (x - x^*) (u_hat - u^*)`. -/
theorem leqrGameCost_eqCtrl_sub {θ : ℝ} {t N : ℕ} (ht : t ≤ N)
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef) (hW : ∀ k < N, (W k).PosDef)
    (hS : IsLEQRFeasible A B Q R W N θ) (x : EuclideanSpace ℝ n) (u_hat : ℕ → EuclideanSpace ℝ m) :
    let ustar := leqrGameEqCtrl A B Q R W N θ t x
    let vstar := leqrGameEqProcessDist A B Q R W N θ t x
    let xstar := leqrGameEqTraj A B Q R W N θ t x
    let xTraj := leqrStateTraj A B t x (u_hat + 0) vstar
    leqrGameCost A B Q R W SigmaE θ t N x u_hat vstar 0 -
        leqrGameCost A B Q R W SigmaE θ t N x ustar vstar 0 =
      leqrQuadCost Q R t N (xTraj - xstar) (u_hat - ustar) := by
  intro ustar vstar xstar xTraj
  let cross := fun k ↦ ⟪xTraj k - xstar k, (Q k).toEuclideanLin (xstar k)⟫ +
    ⟪u_hat k - ustar k, (R k).toEuclideanLin (ustar k)⟫
  have hxstar_traj : xstar = leqrStateTraj A B t x (ustar + 0) vstar :=
    funext fun k ↦ (leqrStateTraj_leqrGameEq A B Q R W N θ t x k).symm
  have hcost_diff : leqrGameCost A B Q R W SigmaE θ t N x u_hat vstar 0 -
        leqrGameCost A B Q R W SigmaE θ t N x ustar vstar 0 =
      leqrQuadCost Q R t N (xTraj - xstar) (u_hat - ustar) + 2 * (⟪xTraj N - xstar N,
        (Q N).toEuclideanLin (xstar N)⟫ + ∑ k ∈ Finset.Ico t N, cross k) := by
    rw [leqrGameCost_def, leqrGameCost_def, ← hxstar_traj, leqrQuadCost_def, leqrQuadCost_def,
      leqrQuadCost_def]
    have hsubN := quad_add_sub_self_eq (hQ N le_rfl).isHermitian.isSymm (xTraj N) (xstar N)
    have hsub_sum : ∑ k ∈ Finset.Ico t N, (⟪xTraj k, (Q k).toEuclideanLin (xTraj k)⟫ +
            ⟪(u_hat + 0) k, (R k).toEuclideanLin ((u_hat + 0) k)⟫) -
          ∑ k ∈ Finset.Ico t N, (⟪xstar k, (Q k).toEuclideanLin (xstar k)⟫ +
            ⟪(ustar + 0) k, (R k).toEuclideanLin ((ustar + 0) k)⟫) =
        ∑ k ∈ Finset.Ico t N, (⟪(xTraj - xstar) k, (Q k).toEuclideanLin ((xTraj - xstar) k)⟫ +
          ⟪(u_hat - ustar) k, (R k).toEuclideanLin ((u_hat - ustar) k)⟫) +
          2 * ∑ k ∈ Finset.Ico t N, cross k := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_; have hkm := Finset.mem_Ico.mp hk
      dsimp only [cross]; simp only [Pi.add_apply, Pi.zero_apply, add_zero, Pi.sub_apply]
      linarith [quad_add_sub_self_eq (hQ k hkm.2.le).isHermitian.isSymm (xTraj k) (xstar k),
        quad_add_sub_self_eq (hR k hkm.2).isHermitian.isSymm (u_hat k) (ustar k)]
    dsimp only [xTraj] at hsubN hsub_sum ⊢
    simp only [Pi.add_apply, Pi.zero_apply, add_zero, Pi.sub_apply] at hsubN hsub_sum ⊢
    linarith [hsubN, hsub_sum]
  have htele : ∀ M, t ≤ M → M ≤ N → ∑ k ∈ Finset.Ico t M, cross k =
      ⟪xTraj t - xstar t, (leqrRiccatiP A B Q R W N θ t).toEuclideanLin (xstar t)⟫ -
        ⟪xTraj M - xstar M, (leqrRiccatiP A B Q R W N θ M).toEuclideanLin (xstar M)⟫ := by
    intro M htM hMN; obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le htM
    induction s with | zero => simp | succ s ihs =>
      rw [show t + (s + 1) = (t + s) + 1 by ring, Finset.sum_Ico_succ_top (by omega),
        ihs (by omega) (by omega)]
      linarith [leqrGameCost_eqCtrl_step_cross (t := t) (N := N) (k := t + s) (by omega)
        (by omega) hQ hR hW hS x u_hat]
  have hcross0 : ⟪xTraj N - xstar N, (Q N).toEuclideanLin (xstar N)⟫ +
      ∑ k ∈ Finset.Ico t N, cross k = 0 := by
    rw [htele N ht le_rfl, leqrRiccatiP_terminal, show xTraj t - xstar t = 0 by
      dsimp only [xTraj, xstar]; rw [leqrStateTraj_self, leqrGameEqTraj_self, sub_self],
      inner_zero_left]; ring
  rw [hcost_diff, hcross0, mul_zero, add_zero]
/-- **Open-loop equilibrium lower saddle inequality**: at `(leqrGameEqProcessDist, 0)` for
`t ≤ N`, no open-loop control `u_hat` achieves strictly smaller cost than `leqrGameEqCtrl`. -/
theorem leqrGameCost_eqCtrl_le {θ : ℝ} {t N : ℕ} (ht : t ≤ N)
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef) (hW : ∀ k < N, (W k).PosDef)
    (hS : IsLEQRFeasible A B Q R W N θ) (x : EuclideanSpace ℝ n) (u_hat : ℕ → EuclideanSpace ℝ m) :
    leqrGameCost A B Q R W SigmaE θ t N x (leqrGameEqCtrl A B Q R W N θ t x)
        (leqrGameEqProcessDist A B Q R W N θ t x) 0 ≤
      leqrGameCost A B Q R W SigmaE θ t N x u_hat
        (leqrGameEqProcessDist A B Q R W N θ t x) 0 := by
  have hsub := leqrGameCost_eqCtrl_sub (SigmaE := SigmaE) ht hQ hR hW hS x u_hat
  have hnn := leqrQuadCost_nonneg (t := t) hQ (fun k hk ↦ (hR k hk).posSemidef)
    (leqrStateTraj A B t x (u_hat + 0) (leqrGameEqProcessDist A B Q R W N θ t x) -
      leqrGameEqTraj A B Q R W N θ t x) (u_hat - leqrGameEqCtrl A B Q R W N θ t x)
  linarith [hsub, hnn]
/-- Uniqueness of the open-loop equilibrium control at fixed `(leqrGameEqProcessDist, 0)`:
equality holds iff `u_hat k = leqrGameEqCtrl ... k` for all `t ≤ k < N`. -/
theorem leqrGameCost_eqCtrl_eq_iff {θ : ℝ} {t N : ℕ} (ht : t ≤ N)
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef) (hW : ∀ k < N, (W k).PosDef)
    (hS : IsLEQRFeasible A B Q R W N θ) (x : EuclideanSpace ℝ n) (u_hat : ℕ → EuclideanSpace ℝ m) :
    leqrGameCost A B Q R W SigmaE θ t N x u_hat (leqrGameEqProcessDist A B Q R W N θ t x) 0 =
      leqrGameCost A B Q R W SigmaE θ t N x (leqrGameEqCtrl A B Q R W N θ t x)
        (leqrGameEqProcessDist A B Q R W N θ t x) 0 ↔
      ∀ k ∈ Finset.Ico t N, u_hat k = leqrGameEqCtrl A B Q R W N θ t x k := by
  let ustar := leqrGameEqCtrl A B Q R W N θ t x
  let vstar := leqrGameEqProcessDist A B Q R W N θ t x
  let dx := leqrStateTraj A B t x (u_hat + 0) vstar - leqrGameEqTraj A B Q R W N θ t x
  let du := u_hat - ustar
  refine ⟨fun heq k hk ↦ ?_, fun hu ↦ leqrGameCost_congr A B Q R W SigmaE θ t N x fun k h1 h2 ↦
    ⟨hu k (Finset.mem_Ico.mpr ⟨h1, h2⟩), rfl, rfl⟩⟩
  have hsub := leqrGameCost_eqCtrl_sub (SigmaE := SigmaE) ht hQ hR hW hS x u_hat
  have hq0 : leqrQuadCost Q R t N dx du = 0 := by
    change leqrGameCost A B Q R W SigmaE θ t N x u_hat vstar 0 -
        leqrGameCost A B Q R W SigmaE θ t N x ustar vstar 0 = _ at hsub; linarith [heq, hsub]
  rw [leqrQuadCost_def] at hq0
  have hQN := inner_toEuclideanLin_nonneg (hQ N le_rfl) (dx N)
  have hnn : ∀ j ∈ Finset.Ico t N, 0 ≤ ⟪dx j, (Q j).toEuclideanLin (dx j)⟫ +
      ⟪du j, (R j).toEuclideanLin (du j)⟫ := fun j hj ↦ add_nonneg
    (inner_toEuclideanLin_nonneg (hQ j (Finset.mem_Ico.mp hj).2.le) _)
    (inner_toEuclideanLin_nonneg (hR j (Finset.mem_Ico.mp hj).2).posSemidef _)
  have hsum_nn := Finset.sum_nonneg hnn
  have hkj := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (by linarith) k hk
  have hkm := Finset.mem_Ico.mp hk
  have ⟨_, hRk0⟩ := (add_eq_zero_iff_of_nonneg (inner_toEuclideanLin_nonneg (hQ k hkm.2.le) _)
    (inner_toEuclideanLin_nonneg (hR k hkm.2).posSemidef _)).mp hkj
  exact sub_eq_zero.mp ((inner_toEuclideanLin_eq_zero_iff (hR k hkm.2) _).mp hRk0)
/-- **Exact zero-deviation characterization of $d_k^*$**: at step `k < N` with `θ ≠ 0`,
`leqrGameAdversaryInputResp` vanishes if and only if `uk = \tilde{K}_k xk`. -/
theorem leqrGameAdversaryInputResp_eq_zero_iff {N k : ℕ} (hk : k < N) {θ : ℝ} (hθ : θ ≠ 0)
    (hQ : ∀ j ≤ N, (Q j).PosSemidef) (hR : ∀ j < N, (R j).PosDef) (hW : ∀ j < N, (W j).PosDef)
    (hS : IsLEQRFeasible A B Q R W N θ) (hXi : IsRandLEQRFeasible A B Q R W SigmaE N θ)
    (xk : EuclideanSpace ℝ n) (uk : EuclideanSpace ℝ m) :
    leqrGameAdversaryInputResp A B Q R W SigmaE N θ k xk uk = 0 ↔
      uk = (leqrGain A B Q R W N θ k).toEuclideanLin xk := by
  have hwell := isLEQRWellDefined_and_posSemidef_of_isLEQRFeasible hQ hR hW hS
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, leqrGameAdversaryInputResp_optimal]⟩
  rw [leqrGameAdversaryInputResp_def] at h
  have hlin := (smul_eq_zero.mp h).resolve_left (mul_ne_zero two_ne_zero hθ)
  have hH := (inner_toEuclideanLin_eq_zero_iff (hXi k hk).inv _).mp (by rw [hlin, inner_zero_right])
  exact sub_eq_zero.mp ((inner_toEuclideanLin_eq_zero_iff (hwell.2.2.2 k hk) _).mp
    (by rw [hH, inner_zero_right]))
/-- For `θ > 0` and `t ≤ N`, `leqrGameOptFeedbackCtrl` has worst-case cost `⟪x, P_t x⟫`. -/
theorem leqrGameWorstCaseCost_optFeedbackCtrl {θ : ℝ} {t N : ℕ} (ht : t ≤ N) (hθ : 0 < θ)
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef) (hW : ∀ k < N, (W k).PosDef)
    (hSigma : ∀ k < N, (SigmaE k).PosDef) (hS : IsLEQRFeasible A B Q R W N θ)
    (hXi : IsRandLEQRFeasible A B Q R W SigmaE N θ) (x : EuclideanSpace ℝ n) :
    leqrGameWorstCaseCost A B Q R W SigmaE θ t N x (leqrGameOptFeedbackCtrl A B Q R W N θ t x) =
      ⟪x, (leqrRiccatiP A B Q R W N θ t).toEuclideanLin x⟫ :=
  IsGreatest.csSup_eq ⟨⟨leqrGameEqProcessDist A B Q R W N θ t x, 0,
      ((leqrGameCost_optFeedbackCtrl_eq_iff ht hθ hQ hR hW hSigma hS hXi x _ _).mpr
        fun _ _ ↦ ⟨rfl, rfl⟩).symm⟩,
    fun _ ⟨_, _, hJ⟩ ↦ hJ ▸ leqrGameCost_optFeedbackCtrl_le ht hθ hQ hR hW hSigma hS hXi x _ _⟩
/-- `leqrGameOptFeedbackCtrl` is an admissible game controller strategy. -/
theorem isAdmissibleGameCtrl_optFeedbackCtrl {θ : ℝ} {t N : ℕ} (ht : t ≤ N) (hθ : 0 < θ)
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef) (hW : ∀ k < N, (W k).PosDef)
    (hSigma : ∀ k < N, (SigmaE k).PosDef) (hS : IsLEQRFeasible A B Q R W N θ)
    (hXi : IsRandLEQRFeasible A B Q R W SigmaE N θ) (x : EuclideanSpace ℝ n) :
    IsAdmissibleGameCtrl A B Q R W SigmaE θ t N x (leqrGameOptFeedbackCtrl A B Q R W N θ t x) :=
  ⟨isCausalGameCtrl_leqrGameOptFeedbackCtrl A B Q R W N θ t x,
    ⟨⟪x, (leqrRiccatiP A B Q R W N θ t).toEuclideanLin x⟫, fun _ ⟨_, _, hJ⟩ ↦
      hJ ▸ leqrGameCost_optFeedbackCtrl_le ht hθ hQ hR hW hSigma hS hXi x _ _⟩⟩
/-- Extended-real worst-case cost of `leqrGameOptFeedbackCtrl` equals `(⟪x, P_t x⟫ : EReal)`. -/
theorem leqrGameWorstCaseCostEReal_optFeedbackCtrl {θ : ℝ} {t N : ℕ} (ht : t ≤ N) (hθ : 0 < θ)
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef) (hW : ∀ k < N, (W k).PosDef)
    (hSigma : ∀ k < N, (SigmaE k).PosDef) (hS : IsLEQRFeasible A B Q R W N θ)
    (hXi : IsRandLEQRFeasible A B Q R W SigmaE N θ) (x : EuclideanSpace ℝ n) :
    leqrGameWorstCaseCostEReal A B Q R W SigmaE θ t N x
        (leqrGameOptFeedbackCtrl A B Q R W N θ t x) =
      (⟪x, (leqrRiccatiP A B Q R W N θ t).toEuclideanLin x⟫ : EReal) := by
  rw [leqrGameWorstCaseCostEReal_def]
  refine le_antisymm (iSup₂_le fun v d ↦ EReal.coe_le_coe_iff.mpr
      (leqrGameCost_optFeedbackCtrl_le ht hθ hQ hR hW hSigma hS hXi x v d)) ?_
  rw [← (leqrGameCost_optFeedbackCtrl_eq_iff ht hθ hQ hR hW hSigma hS hXi x
    (leqrGameEqProcessDist A B Q R W N θ t x) 0).mpr fun _ _ ↦ ⟨rfl, rfl⟩]
  exact le_iSup₂ (f := fun v d ↦ (leqrGameCost A B Q R W SigmaE θ t N x
    (fun k ↦ leqrGameOptFeedbackCtrl A B Q R W N θ t x k v d) v d : EReal)) _ 0
/-- **Horizon-level minimax value**: for `θ > 0` and `t ≤ N`,
$\hat{V}_t(x) = \langle x, P_t x \rangle$. -/
theorem leqrGameValue_eq {θ : ℝ} {t N : ℕ} (ht : t ≤ N) (hθ : 0 < θ)
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef) (hW : ∀ k < N, (W k).PosDef)
    (hSigma : ∀ k < N, (SigmaE k).PosDef) (hS : IsLEQRFeasible A B Q R W N θ)
    (hXi : IsRandLEQRFeasible A B Q R W SigmaE N θ) (x : EuclideanSpace ℝ n) :
    leqrGameValue A B Q R W SigmaE θ t N x =
      ⟪x, (leqrRiccatiP A B Q R W N θ t).toEuclideanLin x⟫ := by
  rw [leqrGameValue_def]
  refine IsLeast.csInf_eq ⟨⟨leqrGameOptFeedbackCtrl A B Q R W N θ t x,
    isAdmissibleGameCtrl_optFeedbackCtrl ht hθ hQ hR hW hSigma hS hXi x,
    (leqrGameWorstCaseCost_optFeedbackCtrl ht hθ hQ hR hW hSigma hS hXi x).symm⟩, ?_⟩
  rintro J ⟨ctrl, hadm, rfl⟩
  exact (leqrGameCost_le_ctrlBestResp ht hθ hQ hR hW hSigma hS hXi x hadm.1).trans
    (le_csSup hadm.2 ⟨leqrGameCtrlBestRespProcess A B Q R W SigmaE N θ t x ctrl,
      leqrGameCtrlBestRespInput A B Q R W SigmaE N θ t x ctrl, rfl⟩)
/-- Extended-real minimax value: for `θ > 0` and `t ≤ N`, `leqrGameValueEReal = ⟪x, P_t x⟫`. -/
theorem leqrGameValueEReal_eq {θ : ℝ} {t N : ℕ} (ht : t ≤ N) (hθ : 0 < θ)
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef) (hW : ∀ k < N, (W k).PosDef)
    (hSigma : ∀ k < N, (SigmaE k).PosDef) (hS : IsLEQRFeasible A B Q R W N θ)
    (hXi : IsRandLEQRFeasible A B Q R W SigmaE N θ) (x : EuclideanSpace ℝ n) :
    leqrGameValueEReal A B Q R W SigmaE θ t N x =
      (⟪x, (leqrRiccatiP A B Q R W N θ t).toEuclideanLin x⟫ : EReal) := by
  rw [leqrGameValueEReal_def]
  refine le_antisymm ?_ (le_iInf fun ctrl ↦ (EReal.coe_le_coe_iff.mpr
      (leqrGameCost_le_ctrlBestResp ht hθ hQ hR hW hSigma hS hXi x ctrl.2)).trans
    (le_iSup₂ (f := fun v d ↦ (leqrGameCost A B Q R W SigmaE θ t N x
      (fun k ↦ ctrl.1 k v d) v d : EReal)) _ _))
  have hopt := iInf_le (fun ctrl : {c // IsCausalGameCtrl t c} ↦
      leqrGameWorstCaseCostEReal A B Q R W SigmaE θ t N x ctrl.1)
    ⟨leqrGameOptFeedbackCtrl A B Q R W N θ t x,
      isCausalGameCtrl_leqrGameOptFeedbackCtrl A B Q R W N θ t x⟩
  rwa [leqrGameWorstCaseCostEReal_optFeedbackCtrl ht hθ hQ hR hW hSigma hS hXi] at hopt
/-- Total optimal game value $\hat{J}^* = \langle x^{\mathrm{ini}}, P_0 x^{\mathrm{ini}}
\rangle$. -/
theorem leqrGameOptimalCost_eq {N : ℕ} {θ : ℝ} (hθ : 0 < θ) (hQ : ∀ k ≤ N, (Q k).PosSemidef)
    (hR : ∀ k < N, (R k).PosDef) (hW : ∀ k < N, (W k).PosDef) (hSigma : ∀ k < N, (SigmaE k).PosDef)
    (hS : IsLEQRFeasible A B Q R W N θ) (hXi : IsRandLEQRFeasible A B Q R W SigmaE N θ)
    (x_ini : EuclideanSpace ℝ n) :
    leqrGameOptimalCost A B Q R W SigmaE N θ x_ini =
      ⟪x_ini, (leqrRiccatiP A B Q R W N θ 0).toEuclideanLin x_ini⟫ :=
  leqrGameValue_eq (Nat.zero_le N) hθ hQ hR hW hSigma hS hXi x_ini
/-- **Stagewise Bellman process-noise maximization**: for `t < N` with `θ > 0`, `u_hat`, and `d`,
the maximization over `v` of `leqrGameStageObj` against `leqrGameValue` at `t + 1` is attained at
`leqrGameAdversaryProcessResp ... t x u_hat d`. -/
theorem isGreatest_leqrGameStageObj_process {θ : ℝ} {t N : ℕ} (ht : t < N) (hθ : 0 < θ)
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef) (hW : ∀ k < N, (W k).PosDef)
    (hSigma : ∀ k < N, (SigmaE k).PosDef) (hS : IsLEQRFeasible A B Q R W N θ)
    (hXi : IsRandLEQRFeasible A B Q R W SigmaE N θ) (x : EuclideanSpace ℝ n)
    (u_hat d : EuclideanSpace ℝ m) :
    IsGreatest {r : ℝ | ∃ v : EuclideanSpace ℝ n, r = leqrGameStageObj A B Q R W SigmaE θ t x
        (leqrGameValue A B Q R W SigmaE θ (t + 1) N) u_hat v d}
      (⟪x, (Q t).toEuclideanLin x⟫ + ⟪u_hat + d, (R t).toEuclideanLin (u_hat + d)⟫ -
        (1 / (2 * θ)) * ⟪d, (SigmaE t)⁻¹.toEuclideanLin d⟫ +
        ⟪(A t).toEuclideanLin x + (B t).toEuclideanLin (u_hat + d),
          (leqrRiccatiPtilde A B Q R W N θ t).toEuclideanLin
            ((A t).toEuclideanLin x + (B t).toEuclideanLin (u_hat + d))⟫) := by
  have hwell := isLEQRWellDefined_and_posSemidef_of_isLEQRFeasible hQ hR hW hS
  have hcoef : 0 < 1 / (2 * θ) := by positivity
  set z := (A t).toEuclideanLin x + (B t).toEuclideanLin (u_hat + d)
  let base := ⟪x, (Q t).toEuclideanLin x⟫ + ⟪u_hat + d, (R t).toEuclideanLin (u_hat + d)⟫ -
    (1 / (2 * θ)) * ⟪d, (SigmaE t)⁻¹.toEuclideanLin d⟫ +
    ⟪z, (leqrRiccatiPtilde A B Q R W N θ t).toEuclideanLin z⟫
  have hform : ∀ v, leqrGameStageObj A B Q R W SigmaE θ t x
        (leqrGameValue A B Q R W SigmaE θ (t + 1) N) u_hat v d = base -
      (1 / (2 * θ)) * ⟪v - leqrGameAdversaryProcessResp A B Q R W N θ t x u_hat d,
        (leqrRiccatiS A B Q R W N θ t).toEuclideanLin
          (v - leqrGameAdversaryProcessResp A B Q R W N θ t x u_hat d)⟫ := fun v ↦ by
    rw [leqrGameStageObj_def, leqrGameValue_eq ht hθ hQ hR hW hSigma hS hXi, leqrStep_def]
    have hsq := leqr_adversarial_completeSquare hθ.ne' (hwell.2.1 (t + 1) ht).isHermitian.isSymm
      (hW t ht).isHermitian.isSymm (hS t ht).isUnit z v
    rw [← leqrRiccatiS_eq_leqrPrecisionPencil, ← leqrRiccatiPtilde_eq_leqrTiltedMatrix,
      ← leqrGameAdversaryProcessResp_def] at hsq
    change _ + ⟪z + v, _⟫ = _; dsimp only [base]; linarith [hsq]
  refine ⟨⟨leqrGameAdversaryProcessResp A B Q R W N θ t x u_hat d,
    by rw [hform, sub_self, map_zero, inner_zero_right, mul_zero, sub_zero]⟩, fun r ⟨v, hr⟩ ↦ ?_⟩
  rw [hr, hform v]
  have hnn := mul_nonneg hcoef.le (inner_toEuclideanLin_nonneg (hS t ht).posSemidef
    (v - leqrGameAdversaryProcessResp A B Q R W N θ t x u_hat d))
  dsimp only [base] at hnn ⊢; linarith
/-- **Stagewise Bellman joint adversary maximization**: for `t < N` with `θ > 0` and `u_hat`,
the supremum over `(v, d)` of `leqrGameStageObj` against `leqrGameValue` at `t + 1` is attained
at `(v_t^*, d_t^*)` with value `⟪x, P_t x⟫ + ⟪u_hat - \tilde{K}_t x, \tilde{G}_t (...)⟫`. -/
theorem isGreatest_leqrGameStageObj_input {θ : ℝ} {t N : ℕ} (ht : t < N) (hθ : 0 < θ)
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef) (hW : ∀ k < N, (W k).PosDef)
    (hSigma : ∀ k < N, (SigmaE k).PosDef) (hS : IsLEQRFeasible A B Q R W N θ)
    (hXi : IsRandLEQRFeasible A B Q R W SigmaE N θ) (x : EuclideanSpace ℝ n)
    (u_hat : EuclideanSpace ℝ m) :
    IsGreatest {r : ℝ | ∃ v : EuclideanSpace ℝ n, ∃ d : EuclideanSpace ℝ m,
        r = leqrGameStageObj A B Q R W SigmaE θ t x
          (leqrGameValue A B Q R W SigmaE θ (t + 1) N) u_hat v d}
      (⟪x, (leqrRiccatiP A B Q R W N θ t).toEuclideanLin x⟫ +
        ⟪u_hat - (leqrGain A B Q R W N θ t).toEuclideanLin x,
          (leqrRandGtilde A B Q R W SigmaE N θ t).toEuclideanLin
            (u_hat - (leqrGain A B Q R W N θ t).toEuclideanLin x)⟫) := by
  have hcoef : 0 < 1 / (2 * θ) := by positivity
  set dstar := leqrGameAdversaryInputResp A B Q R W SigmaE N θ t x u_hat
  set vstar := leqrGameAdversaryProcessResp A B Q R W N θ t x u_hat dstar
  let base := ⟪x, (leqrRiccatiP A B Q R W N θ t).toEuclideanLin x⟫ +
    ⟪u_hat - (leqrGain A B Q R W N θ t).toEuclideanLin x,
      (leqrRandGtilde A B Q R W SigmaE N θ t).toEuclideanLin
        (u_hat - (leqrGain A B Q R W N θ t).toEuclideanLin x)⟫
  have hform : ∀ v d, leqrGameStageObj A B Q R W SigmaE θ t x
        (leqrGameValue A B Q R W SigmaE θ (t + 1) N) u_hat v d = base -
      (1 / (2 * θ)) * ⟪d - dstar, (leqrRandXi A B Q R W SigmaE N θ t).toEuclideanLin (d - dstar)⟫ -
      (1 / (2 * θ)) * ⟪v - leqrGameAdversaryProcessResp A B Q R W N θ t x u_hat d,
        (leqrRiccatiS A B Q R W N θ t).toEuclideanLin
          (v - leqrGameAdversaryProcessResp A B Q R W N θ t x u_hat d)⟫ := fun v d ↦ by
    rw [leqrGameStageObj_def, leqrGameValue_eq ht hθ hQ hR hW hSigma hS hXi]
    exact leqr_game_step_completion_of_squares A B Q R W SigmaE ht hθ.ne' hQ hR hW hSigma hS hXi
      x u_hat v d
  refine ⟨⟨vstar, dstar, ?_⟩, fun r ⟨v, d, hr⟩ ↦ ?_⟩
  · rw [hform vstar dstar]; dsimp only [vstar]
    simp only [sub_self, map_zero, inner_zero_right, mul_zero, sub_zero]; rfl
  · rw [hr, hform v d]
    have h1 := mul_nonneg hcoef.le (inner_toEuclideanLin_nonneg (hXi t ht).posSemidef (d - dstar))
    have h2 := mul_nonneg hcoef.le (inner_toEuclideanLin_nonneg (hS t ht).posSemidef
      (v - leqrGameAdversaryProcessResp A B Q R W N θ t x u_hat d))
    dsimp only [base]; linarith
/-- Closed-form worst-case one-step Bellman objective at fixed `u_hat`. -/
theorem leqrGameStageObj_worstCase_eq {θ : ℝ} {t N : ℕ} (ht : t < N) (hθ : 0 < θ)
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef) (hW : ∀ k < N, (W k).PosDef)
    (hSigma : ∀ k < N, (SigmaE k).PosDef) (hS : IsLEQRFeasible A B Q R W N θ)
    (hXi : IsRandLEQRFeasible A B Q R W SigmaE N θ) (x : EuclideanSpace ℝ n)
    (u_hat : EuclideanSpace ℝ m) :
    sSup {r : ℝ | ∃ v : EuclideanSpace ℝ n, ∃ d : EuclideanSpace ℝ m,
        r = leqrGameStageObj A B Q R W SigmaE θ t x
          (leqrGameValue A B Q R W SigmaE θ (t + 1) N) u_hat v d} =
      ⟪x, (leqrRiccatiP A B Q R W N θ t).toEuclideanLin x⟫ +
        ⟪u_hat - (leqrGain A B Q R W N θ t).toEuclideanLin x,
          (leqrRandGtilde A B Q R W SigmaE N θ t).toEuclideanLin
            (u_hat - (leqrGain A B Q R W N θ t).toEuclideanLin x)⟫ :=
  (isGreatest_leqrGameStageObj_input ht hθ hQ hR hW hSigma hS hXi x u_hat).csSup_eq
/-- **Stagewise Bellman outer control minimization**: for `t < N` with `θ > 0`, the infimum over
`u_hat` of the worst-case stage cost is uniquely attained at `u_hat = \tilde{K}_t x` with value
`⟪x, P_t x⟫`. -/
theorem isLeast_leqrGameStageObj_ctrl {θ : ℝ} {t N : ℕ} (ht : t < N) (hθ : 0 < θ)
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef) (hW : ∀ k < N, (W k).PosDef)
    (hSigma : ∀ k < N, (SigmaE k).PosDef) (hS : IsLEQRFeasible A B Q R W N θ)
    (hXi : IsRandLEQRFeasible A B Q R W SigmaE N θ) (x : EuclideanSpace ℝ n) :
    IsLeast {q : ℝ | ∃ u_hat : EuclideanSpace ℝ m, q = sSup {r : ℝ | ∃ v : EuclideanSpace ℝ n,
        ∃ d : EuclideanSpace ℝ m, r = leqrGameStageObj A B Q R W SigmaE θ t x
          (leqrGameValue A B Q R W SigmaE θ (t + 1) N) u_hat v d}}
      ⟪x, (leqrRiccatiP A B Q R W N θ t).toEuclideanLin x⟫ := by
  have hGt := posDef_leqrRandGtilde_of_feasible hQ hR hW hSigma hS hXi ht
  refine ⟨⟨(leqrGain A B Q R W N θ t).toEuclideanLin x, ?_⟩, ?_⟩
  · rw [leqrGameStageObj_worstCase_eq ht hθ hQ hR hW hSigma hS hXi, sub_self, map_zero,
      inner_zero_right, add_zero]
  · rintro q ⟨u_hat, rfl⟩; rw [leqrGameStageObj_worstCase_eq ht hθ hQ hR hW hSigma hS hXi]
    exact le_add_of_nonneg_right (inner_toEuclideanLin_nonneg hGt.posSemidef _)
/-- Uniqueness of the stagewise Bellman controller minimizer at `u_hat = \tilde{K}_t x`. -/
theorem leqrGameStageObj_worstCase_eq_iff {θ : ℝ} {t N : ℕ} (ht : t < N) (hθ : 0 < θ)
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef) (hW : ∀ k < N, (W k).PosDef)
    (hSigma : ∀ k < N, (SigmaE k).PosDef) (hS : IsLEQRFeasible A B Q R W N θ)
    (hXi : IsRandLEQRFeasible A B Q R W SigmaE N θ) (x : EuclideanSpace ℝ n)
    (u_hat : EuclideanSpace ℝ m) :
    sSup {r : ℝ | ∃ v : EuclideanSpace ℝ n, ∃ d : EuclideanSpace ℝ m,
        r = leqrGameStageObj A B Q R W SigmaE θ t x
          (leqrGameValue A B Q R W SigmaE θ (t + 1) N) u_hat v d} =
      ⟪x, (leqrRiccatiP A B Q R W N θ t).toEuclideanLin x⟫ ↔
        u_hat = (leqrGain A B Q R W N θ t).toEuclideanLin x := by
  have hGt := posDef_leqrRandGtilde_of_feasible hQ hR hW hSigma hS hXi ht
  rw [leqrGameStageObj_worstCase_eq ht hθ hQ hR hW hSigma hS hXi, add_eq_left,
    inner_toEuclideanLin_eq_zero_iff hGt, sub_eq_zero]
/-- **Bellman principle of optimality for `leqrGameValue`**: for `t < N` and `θ > 0`,
`leqrGameValue ... t N x` satisfies the one-step minimax Bellman recursion. -/
theorem leqrGameValue_bellman_step {θ : ℝ} {t N : ℕ} (ht : t < N) (hθ : 0 < θ)
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef) (hW : ∀ k < N, (W k).PosDef)
    (hSigma : ∀ k < N, (SigmaE k).PosDef) (hS : IsLEQRFeasible A B Q R W N θ)
    (hXi : IsRandLEQRFeasible A B Q R W SigmaE N θ) (x : EuclideanSpace ℝ n) :
    leqrGameValue A B Q R W SigmaE θ t N x = sInf {q : ℝ | ∃ u_hat : EuclideanSpace ℝ m,
        q = sSup {r : ℝ | ∃ v : EuclideanSpace ℝ n, ∃ d : EuclideanSpace ℝ m,
          r = leqrGameStageObj A B Q R W SigmaE θ t x
            (leqrGameValue A B Q R W SigmaE θ (t + 1) N) u_hat v d}} := by
  rw [leqrGameValue_eq ht.le hθ hQ hR hW hSigma hS hXi]
  exact (isLeast_leqrGameStageObj_ctrl ht hθ hQ hR hW hSigma hS hXi x).csInf_eq.symm
end SaddlePointAndBellman

end Papers.arxiv_2609_02363
