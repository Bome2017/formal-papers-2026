module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anja Hellander, Daniel Axehill,
   "Multi-Agent Motion Planning for Simultaneous Arrival using Time-Reversed Search and
   Distributed Optimal Control", arXiv:2605.02019, https://arxiv.org/abs/2605.02019. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_02019.Problem
public import Papers.arxiv_2605_02019.MotionPrimitives

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simultaneous Arrival via Time-Reversed Search and Completeness

Formalizes the backward multi-agent motion planning (MAMP) problem, Algorithm 2 rest-padding, and
completeness (Theorem 1) from Section III of Hellander and Axehill (`arXiv:2605.02019`).

## Main declarations

- `reversedAgent`, `backwardMampProblem`, `timeReversedTraj`, `timeReversedCtrl`: time-reversed
  agent dynamics `f_rev(x, u) = -f(x, u)`, swapped boundary-value `MampProblem`, and trajectory/
  control reversal operators, with exact involutivity and single-agent / joint equivalence
  (`isAgentTrajFeasible_backward_iff`, `simArrival_backward_equiv`).
- `alg2Horizon`, `alg2State`, `alg2Ctrl`: Algorithm 2 horizon `t_f = max_i t_{f, i}` and initial-
  state rest-padding construction (`alg2State_isPiecewiseC1On`, `alg2_agent_feasible`).
- `IsFreeArrivalFeasible`, `extendedBackwardState`, `IsBackwardExtendedFeasible`,
  `alg2_feasible_of_backward_extended`, `alg2_existence_iff`, `alg2_complete`: Theorem 1
  completeness under goal-resting backward collision checking on `[0, max_i t_{f, i}]` and
  equilibrium-at-rest (`0 ∈ U_i`, `f_i(x_{s, i}, 0) = 0`), paired with the sharpness witness
  `alg2_collision_of_unpadded_backward` showing collision during waiting if backward collision
  avoidance is only enforced up to `min (t_{f, i}, t_{f, j})`.

## Source correspondence

Formalizes Section III.A–B (`search.tex`, lines 1–52):
- Algorithm 2: `backwardMampProblem`, `alg2Horizon`, `alg2State`,
  `alg2Ctrl`.
- Theorem 1 (`search.tex:46-52`): `simArrival_backward_equiv`, `alg2_feasible_of_backward_extended`,
  `alg2_existence_iff`, `alg2_complete`, and sharpness witness
  `alg2_collision_of_unpadded_backward`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_02019

open MeasureTheory Set

/-! ### Backward MAMP problem, time reversal, and Algorithm 2 padding -/

section BackwardAndAlg2

/-- Time-reversed agent dynamics `f_rev(x, u) = -a.f x u` keeping control set, footprint, and
running cost unchanged. -/
def reversedAgent {n m : ℕ} (a : AgentDynamics n m) : AgentDynamics n m where
  f x u := -a.f x u
  controlSet := a.controlSet
  footprint := a.footprint
  runningCost := a.runningCost

lemma reversedAgent_def {n m : ℕ} (a : AgentDynamics n m) :
    reversedAgent a =
      { f := fun x u ↦ -a.f x u
        controlSet := a.controlSet
        footprint := a.footprint
        runningCost := a.runningCost } := rfl

@[simp, grind =]
lemma reversedAgent_f {n m : ℕ} (a : AgentDynamics n m)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    (reversedAgent a).f x u = -a.f x u := rfl

@[simp, grind =]
lemma reversedAgent_controlSet {n m : ℕ} (a : AgentDynamics n m) :
    (reversedAgent a).controlSet = a.controlSet := rfl

@[simp, grind =]
lemma reversedAgent_footprint {n m : ℕ} (a : AgentDynamics n m)
    (x : EuclideanSpace ℝ (Fin n)) :
    (reversedAgent a).footprint x = a.footprint x := rfl

@[simp, grind =]
lemma reversedAgent_runningCost {n m : ℕ} (a : AgentDynamics n m)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    (reversedAgent a).runningCost x u = a.runningCost x u := rfl

@[simp]
theorem reversedAgent_reversedAgent {n m : ℕ} (a : AgentDynamics n m) :
    reversedAgent (reversedAgent a) = a := by
  ext x u
  · simp [reversedAgent_f]
  · rfl
  · rfl
  · rfl

/-- The backward MAMP problem associated with `P`: swaps `initState` and `goalState` and negates
every agent's vector field while retaining the workspace, obstacle, and footprints. -/
def backwardMampProblem {K : ℕ} (P : MampProblem K) : MampProblem K where
  workspace := P.workspace
  obstacle := P.obstacle
  obstacle_subset := P.obstacle_subset
  stateDim := P.stateDim
  controlDim := P.controlDim
  agent i := reversedAgent (P.agent i)
  initState := P.goalState
  goalState := P.initState

lemma backwardMampProblem_def {K : ℕ} (P : MampProblem K) :
    backwardMampProblem P =
      { workspace := P.workspace
        obstacle := P.obstacle
        obstacle_subset := P.obstacle_subset
        stateDim := P.stateDim
        controlDim := P.controlDim
        agent := fun i ↦ reversedAgent (P.agent i)
        initState := P.goalState
        goalState := P.initState } := rfl

@[simp]
lemma backwardMampProblem_freeSpace {K : ℕ} (P : MampProblem K) (i : Fin K) :
    (backwardMampProblem P).freeSpace i = P.freeSpace i := rfl

lemma backwardMampProblem_workspace {K : ℕ} (P : MampProblem K) :
    (backwardMampProblem P).workspace = P.workspace := rfl

lemma backwardMampProblem_obstacle {K : ℕ} (P : MampProblem K) :
    (backwardMampProblem P).obstacle = P.obstacle := rfl

lemma backwardMampProblem_stateDim {K : ℕ} (P : MampProblem K) (i : Fin K) :
    (backwardMampProblem P).stateDim i = P.stateDim i := rfl

lemma backwardMampProblem_controlDim {K : ℕ} (P : MampProblem K) (i : Fin K) :
    (backwardMampProblem P).controlDim i = P.controlDim i := rfl

lemma backwardMampProblem_agent {K : ℕ} (P : MampProblem K) (i : Fin K) :
    (backwardMampProblem P).agent i = reversedAgent (P.agent i) := rfl

lemma backwardMampProblem_initState {K : ℕ} (P : MampProblem K) (i : Fin K) :
    (backwardMampProblem P).initState i = P.goalState i := rfl

lemma backwardMampProblem_goalState {K : ℕ} (P : MampProblem K) (i : Fin K) :
    (backwardMampProblem P).goalState i = P.initState i := rfl

@[simp]
theorem backwardMampProblem_backwardMampProblem {K : ℕ} (P : MampProblem K) :
    backwardMampProblem (backwardMampProblem P) = P := by
  cases P
  ext <;> simp [backwardMampProblem]

/-- Time-reversal of a state trajectory about horizon `T`: `s ↦ x (T - s)`. -/
def timeReversedTraj {X : Type*} (T : ℝ) (x : ℝ → X) (s : ℝ) : X :=
  x (T - s)

lemma timeReversedTraj_def {X : Type*} (T : ℝ) (x : ℝ → X) :
    timeReversedTraj T x = fun s ↦ x (T - s) := rfl

@[simp, grind =]
lemma timeReversedTraj_apply {X : Type*} (T : ℝ) (x : ℝ → X) (s : ℝ) :
    timeReversedTraj T x s = x (T - s) := rfl

@[simp]
theorem timeReversedTraj_timeReversedTraj {X : Type*} (T : ℝ) (x : ℝ → X) :
    timeReversedTraj T (timeReversedTraj T x) = x := by
  ext s
  simp [timeReversedTraj_apply]

/-- Time-reversal of a control trajectory about horizon `T`: `s ↦ u (T - s)`. -/
def timeReversedCtrl {U : Type*} (T : ℝ) (u : ℝ → U) (s : ℝ) : U :=
  u (T - s)

lemma timeReversedCtrl_def {U : Type*} (T : ℝ) (u : ℝ → U) :
    timeReversedCtrl T u = fun s ↦ u (T - s) := rfl

@[simp, grind =]
lemma timeReversedCtrl_apply {U : Type*} (T : ℝ) (u : ℝ → U) (s : ℝ) :
    timeReversedCtrl T u s = u (T - s) := rfl

@[simp]
theorem timeReversedCtrl_timeReversedCtrl {U : Type*} (T : ℝ) (u : ℝ → U) :
    timeReversedCtrl T (timeReversedCtrl T u) = u := by
  ext s
  simp [timeReversedCtrl_apply]

/-- `TauCeti.IsPiecewiseC1On` is preserved by time-reversal on `[0, T]`. -/
theorem timeReversedTraj_isPiecewiseC1On {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : ℝ → E} {T : ℝ} (hx : TauCeti.IsPiecewiseC1On x 0 T) :
    TauCeti.IsPiecewiseC1On (timeReversedTraj T x) 0 T := by
  simpa only [timeReversedTraj_def, sub_zero, sub_self, TauCeti.isPiecewiseC1On_comm] using
    hx.comp_const_sub T

private lemma isAgentTrajFeasible_forward_to_backward {K : ℕ} (P : MampProblem K)
    (i : Fin K) (T : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u : ℝ → EuclideanSpace ℝ (Fin (P.controlDim i)))
    (hx : P.IsAgentTrajFeasible i 0 T x u) :
    (backwardMampProblem P).IsAgentTrajFeasible i 0 T
      (timeReversedTraj T x) (timeReversedCtrl T u) := by
  classical
  dsimp only [backwardMampProblem, reversedAgent]
  rw [MampProblem.isAgentTrajFeasible_iff] at hx ⊢
  obtain ⟨hT, hadm, hterm, hfree⟩ := hx
  rw [Dynamics.isPiecewiseAdmissibleProcess_iff] at hadm ⊢
  obtain ⟨hinit, hcont, hctrl, hf_int, hl_int, F, hderiv⟩ := hadm
  refine ⟨hT, ⟨?_, ?_, ?_, ?_, ?_, F.image (T - ·), ?_⟩, ?_, ?_⟩
  · simpa [timeReversedTraj_apply] using hterm
  · have hsub_maps : MapsTo (fun s : ℝ ↦ T - s) (Icc 0 T) (Icc 0 T) := fun s hs ↦
      ⟨sub_nonneg.mpr hs.2, sub_le_self T hs.1⟩
    exact hcont.comp (continuous_const.sub continuous_id).continuousOn hsub_maps
  · intro s hs
    exact hctrl (T - s) ⟨sub_nonneg.mpr hs.2, sub_le_self T hs.1⟩
  · have hcomp := (hf_int.comp_sub_left T).symm.neg
    convert hcomp using 1
    · ext s; simp [timeReversedTraj, timeReversedCtrl]
    · exact (sub_self T).symm
    · exact (sub_zero T).symm
  · have hcomp := (hl_int.comp_sub_left T).symm
    simpa only [timeReversedTraj, timeReversedCtrl, sub_zero, sub_self] using hcomp
  · intro s hs
    have hs_Ioo : T - s ∈ Ioo 0 T := ⟨sub_pos.mpr hs.1.2, sub_lt_self T hs.1.1⟩
    have hs_not_F : T - s ∉ (F : Set ℝ) := fun hmem ↦
      hs.2 (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨T - s, hmem, sub_sub_cancel T s⟩))
    have hdx := hderiv (T - s) ⟨hs_Ioo, hs_not_F⟩
    have hsub : HasDerivAt (fun x : ℝ ↦ T - x) (-1) s := by
      rw [hasDerivAt_iff_hasFDerivAt]
      convert (hasDerivAt_const s T).hasFDerivAt.sub (hasDerivAt_id s).hasFDerivAt using 1
      · ext x; rfl
      · ext
        simp only [sub_apply, ContinuousLinearMap.toSpanSingleton_apply,
          smul_eq_mul, one_mul, zero_sub]
    have hcomp := hdx.scomp s hsub
    dsimp only [backwardMampProblem, reversedAgent, timeReversedCtrl]
    change HasDerivAt (fun s' ↦ x (T - s')) (-(P.agent i).f (x (T - s)) (u (T - s))) s
    simpa only [Function.comp_def, sub_zero, zero_sub, neg_one_smul] using hcomp
  · simpa [timeReversedTraj_apply] using hinit
  · intro s hs
    exact hfree (T - s) ⟨sub_nonneg.mpr hs.2, sub_le_self T hs.1⟩

/-- Single-agent trajectory feasibility on `[0, T]` is invariant under simultaneous problem and
trajectory time-reversal. -/
theorem isAgentTrajFeasible_backward_iff {K : ℕ} (P : MampProblem K) (i : Fin K) (T : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u : ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))) :
    P.IsAgentTrajFeasible i 0 T x u ↔
      (backwardMampProblem P).IsAgentTrajFeasible i 0 T
        (timeReversedTraj T x) (timeReversedCtrl T u) := by
  constructor
  · exact isAgentTrajFeasible_forward_to_backward P i T x u
  · intro hback
    have hfwd := isAgentTrajFeasible_forward_to_backward (backwardMampProblem P) i T
      (timeReversedTraj T x) (timeReversedCtrl T u) hback
    dsimp only [backwardMampProblem, reversedAgent] at hfwd
    rw [timeReversedTraj_timeReversedTraj, timeReversedCtrl_timeReversedCtrl] at hfwd
    convert hfwd using 2
    ext j : 1
    cases P.agent j
    simp

/-- **Simultaneous-arrival time-reversal equivalence** (`search.tex:51`): a simultaneous-arrival
trajectory pair `(x, u)` on `[0, t_f]` is feasible for `P` iff its time-reversal is feasible for
`backwardMampProblem P` on `[0, t_f]`. Holds without any rest assumption at `x_{s, i}`. -/
theorem simArrival_backward_equiv {K : ℕ} (P : MampProblem K) (t_f : ℝ)
    (x : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))) :
    P.IsSimArrivalFeasible 0 t_f x u ↔
      (backwardMampProblem P).IsSimArrivalFeasible 0 t_f
        (fun i ↦ timeReversedTraj t_f (x i))
        (fun i ↦ timeReversedCtrl t_f (u i)) := by
  have hrev : (backwardMampProblem P).IsSimArrivalFeasible 0 t_f
      (fun i ↦ timeReversedTraj t_f (x i))
      (fun i ↦ timeReversedCtrl t_f (u i)) ↔
      0 ≤ t_f ∧
        (∀ i : Fin K, (backwardMampProblem P).IsAgentTrajFeasible i 0 t_f
          (timeReversedTraj t_f (x i)) (timeReversedCtrl t_f (u i))) ∧
        ∀ i j : Fin K, i ≠ j → ∀ s ∈ Icc 0 t_f,
          Disjoint ((P.agent i).footprint (timeReversedTraj t_f (x i) s))
            ((P.agent j).footprint (timeReversedTraj t_f (x j) s)) := by
    dsimp only [backwardMampProblem, reversedAgent]
    rw [MampProblem.isSimArrivalFeasible_iff, MampProblem.isPairwiseCollisionFree_iff]
  rw [MampProblem.isSimArrivalFeasible_iff, MampProblem.isPairwiseCollisionFree_iff, hrev]
  constructor
  · rintro ⟨ht_f, hagents, hcf⟩
    refine ⟨ht_f, fun i ↦ (isAgentTrajFeasible_backward_iff P i t_f (x i) (u i)).mp (hagents i),
      fun i j hij s hs ↦ ?_⟩
    simpa [timeReversedTraj_apply] using
      hcf i j hij (t_f - s) ⟨sub_nonneg.mpr hs.2, sub_le_self t_f hs.1⟩
  · rintro ⟨ht_f, hagents, hcf⟩
    refine ⟨ht_f, fun i ↦ (isAgentTrajFeasible_backward_iff P i t_f (x i) (u i)).mpr (hagents i),
      fun i j hij t ht ↦ ?_⟩
    have hdisj := hcf i j hij (t_f - t) ⟨sub_nonneg.mpr ht.2, sub_le_self t_f ht.1⟩
    simpa [timeReversedTraj_apply, sub_sub_cancel] using hdisj

/-- Algorithm 2 shared arrival horizon `t_f = max_i t_{f, i}` (Algorithm 2, line 3). -/
def alg2Horizon {K : ℕ} [NeZero K] (t_f : Fin K → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty t_f

lemma alg2Horizon_def {K : ℕ} [NeZero K] (t_f : Fin K → ℝ) :
    alg2Horizon t_f = Finset.univ.sup' Finset.univ_nonempty t_f := rfl

lemma le_alg2Horizon {K : ℕ} [NeZero K] (t_f : Fin K → ℝ) (i : Fin K) :
    t_f i ≤ alg2Horizon t_f :=
  Finset.le_sup' t_f (Finset.mem_univ i)

lemma alg2Horizon_le_iff {K : ℕ} [NeZero K] (t_f : Fin K → ℝ) {M : ℝ} :
    alg2Horizon t_f ≤ M ↔ ∀ i : Fin K, t_f i ≤ M :=
  ⟨fun h i ↦ (le_alg2Horizon t_f i).trans h, fun h ↦ Finset.sup'_le _ _ fun i _ ↦ h i⟩

@[simp]
lemma alg2Horizon_const {K : ℕ} [NeZero K] (T : ℝ) :
    alg2Horizon (fun _ : Fin K ↦ T) = T :=
  le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
    (le_alg2Horizon (fun _ : Fin K ↦ T) 0)

lemma exists_eq_alg2Horizon {K : ℕ} [NeZero K] (t_f : Fin K → ℝ) :
    ∃ i : Fin K, alg2Horizon t_f = t_f i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty t_f
  exact ⟨i, hi⟩

/-- Algorithm 2 padded forward state trajectory (Algorithm 2, line 5): waits at `x_s i` for
`t < t_f - t_{f, i}` and executes `x_rev i (t_f - t)` for `t ≥ t_f - t_{f, i}`. -/
noncomputable def alg2State {K : ℕ} [NeZero K] {X : Fin K → Type*}
    (x_s : (i : Fin K) → X i) (x_rev : (i : Fin K) → ℝ → X i)
    (t_f : Fin K → ℝ) (i : Fin K) (t : ℝ) : X i :=
  if t < alg2Horizon t_f - t_f i then x_s i else x_rev i (alg2Horizon t_f - t)

lemma alg2State_def {K : ℕ} [NeZero K] {X : Fin K → Type*}
    (x_s : (i : Fin K) → X i) (x_rev : (i : Fin K) → ℝ → X i)
    (t_f : Fin K → ℝ) (i : Fin K) (t : ℝ) :
    alg2State x_s x_rev t_f i t =
      if t < alg2Horizon t_f - t_f i then x_s i else x_rev i (alg2Horizon t_f - t) := rfl

@[simp, grind =]
lemma alg2State_apply {K : ℕ} [NeZero K] {X : Fin K → Type*}
    (x_s : (i : Fin K) → X i) (x_rev : (i : Fin K) → ℝ → X i)
    (t_f : Fin K → ℝ) (i : Fin K) (t : ℝ) :
    alg2State x_s x_rev t_f i t =
      if t < alg2Horizon t_f - t_f i then x_s i else x_rev i (alg2Horizon t_f - t) := rfl

lemma alg2State_eq_of_lt {K : ℕ} [NeZero K] {X : Fin K → Type*}
    {x_s : (i : Fin K) → X i} {x_rev : (i : Fin K) → ℝ → X i}
    {t_f : Fin K → ℝ} {i : Fin K} {t : ℝ} (ht : t < alg2Horizon t_f - t_f i) :
    alg2State x_s x_rev t_f i t = x_s i :=
  ite_eq_left ht

lemma alg2State_eq_of_le {K : ℕ} [NeZero K] {X : Fin K → Type*}
    {x_s : (i : Fin K) → X i} {x_rev : (i : Fin K) → ℝ → X i}
    {t_f : Fin K → ℝ} {i : Fin K} {t : ℝ} (ht : alg2Horizon t_f - t_f i ≤ t) :
    alg2State x_s x_rev t_f i t = x_rev i (alg2Horizon t_f - t) :=
  ite_eq_right (not_lt.mpr ht)

/-- Algorithm 2 padded forward control trajectory: applies zero control `0` while waiting at
`x_s i` on `[0, t_f - t_{f, i})` and `u_rev i (t_f - t)` for `t ≥ t_f - t_{f, i}`. -/
noncomputable def alg2Ctrl {K : ℕ} [NeZero K] {U : Fin K → Type*} [∀ i, Zero (U i)]
    (u_rev : (i : Fin K) → ℝ → U i) (t_f : Fin K → ℝ) (i : Fin K) (t : ℝ) : U i :=
  if t < alg2Horizon t_f - t_f i then 0 else u_rev i (alg2Horizon t_f - t)

lemma alg2Ctrl_def {K : ℕ} [NeZero K] {U : Fin K → Type*} [∀ i, Zero (U i)]
    (u_rev : (i : Fin K) → ℝ → U i) (t_f : Fin K → ℝ) (i : Fin K) (t : ℝ) :
    alg2Ctrl u_rev t_f i t =
      if t < alg2Horizon t_f - t_f i then 0 else u_rev i (alg2Horizon t_f - t) := rfl

@[simp, grind =]
lemma alg2Ctrl_apply {K : ℕ} [NeZero K] {U : Fin K → Type*} [∀ i, Zero (U i)]
    (u_rev : (i : Fin K) → ℝ → U i) (t_f : Fin K → ℝ) (i : Fin K) (t : ℝ) :
    alg2Ctrl u_rev t_f i t =
      if t < alg2Horizon t_f - t_f i then 0 else u_rev i (alg2Horizon t_f - t) := rfl

lemma alg2Ctrl_eq_of_lt {K : ℕ} [NeZero K] {U : Fin K → Type*} [∀ i, Zero (U i)]
    {u_rev : (i : Fin K) → ℝ → U i} {t_f : Fin K → ℝ} {i : Fin K} {t : ℝ}
    (ht : t < alg2Horizon t_f - t_f i) :
    alg2Ctrl u_rev t_f i t = 0 :=
  ite_eq_left ht

lemma alg2Ctrl_eq_of_le {K : ℕ} [NeZero K] {U : Fin K → Type*} [∀ i, Zero (U i)]
    {u_rev : (i : Fin K) → ℝ → U i} {t_f : Fin K → ℝ} {i : Fin K} {t : ℝ}
    (ht : alg2Horizon t_f - t_f i ≤ t) :
    alg2Ctrl u_rev t_f i t = u_rev i (alg2Horizon t_f - t) :=
  ite_eq_right (not_lt.mpr ht)

/-- `alg2State` preserves `TauCeti.IsPiecewiseC1On` when spliced at `alg2Horizon t_f - t_f i`
via `TauCeti.IsPiecewiseC1On.if_le`. -/
theorem alg2State_isPiecewiseC1On {K : ℕ} [NeZero K] {E : Fin K → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (x_s : (i : Fin K) → E i) (x_rev : (i : Fin K) → ℝ → E i)
    (t_f : Fin K → ℝ) (i : Fin K) (htf : 0 ≤ t_f i)
    (hrev : TauCeti.IsPiecewiseC1On (x_rev i) 0 (t_f i)) (hend : x_rev i (t_f i) = x_s i) :
    TauCeti.IsPiecewiseC1On (alg2State x_s x_rev t_f i) 0 (alg2Horizon t_f) := by
  let T := alg2Horizon t_f
  let b := T - t_f i
  have hle : t_f i ≤ T := le_alg2Horizon t_f i
  have h0b : 0 ≤ b := sub_nonneg.mpr hle
  have hbT : b ≤ T := sub_le_self T htf
  have hconst : TauCeti.IsPiecewiseC1On (fun _ : ℝ ↦ x_s i) 0 b :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const
  have hrev_shift : TauCeti.IsPiecewiseC1On (fun t ↦ x_rev i (T - t)) b T := by
    simpa only [sub_zero, TauCeti.isPiecewiseC1On_comm] using hrev.comp_const_sub T
  have hsplice := hconst.if_le hrev_shift h0b hbT (by simp [b, T, hend])
  refine hsplice.congr fun t _ ↦ ?_
  rw [alg2State_apply]
  dsimp only
  by_cases hlt : t < b
  · rw [ite_eq_left hlt, ite_eq_left hlt.le]
  · rw [ite_eq_right hlt]
    rcases eq_or_lt_of_le (not_lt.mp hlt) with rfl | hgt
    · simp [b, T, hend]
    · rw [ite_eq_right (not_le.mpr hgt)]

/-- Unpadded free-arrival feasibility on individual horizons `t_f i`: each agent satisfies
`IsAgentTrajFeasible` on `[t₀, t_f i]` and distinct agents are disjoint on
`[t₀, min (t_f i) (t_f j)]`. -/
def IsFreeArrivalFeasible {K : ℕ} (P : MampProblem K) (t₀ : ℝ) (t_f : Fin K → ℝ)
    (x : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))) : Prop :=
  (∀ i : Fin K, P.IsAgentTrajFeasible i t₀ (t_f i) (x i) (u i)) ∧
    ∀ i j : Fin K, i ≠ j → ∀ t ∈ Icc t₀ (min (t_f i) (t_f j)),
      Disjoint ((P.agent i).footprint (x i t)) ((P.agent j).footprint (x j t))

lemma isFreeArrivalFeasible_def {K : ℕ} (P : MampProblem K) (t₀ : ℝ) (t_f : Fin K → ℝ)
    (x : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))) :
    IsFreeArrivalFeasible P t₀ t_f x u =
      ((∀ i : Fin K, P.IsAgentTrajFeasible i t₀ (t_f i) (x i) (u i)) ∧
        ∀ i j : Fin K, i ≠ j → ∀ t ∈ Icc t₀ (min (t_f i) (t_f j)),
          Disjoint ((P.agent i).footprint (x i t)) ((P.agent j).footprint (x j t))) := rfl

@[simp, grind =]
lemma isFreeArrivalFeasible_iff {K : ℕ} (P : MampProblem K) (t₀ : ℝ) (t_f : Fin K → ℝ)
    (x : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))) :
    IsFreeArrivalFeasible P t₀ t_f x u ↔
      (∀ i : Fin K, P.IsAgentTrajFeasible i t₀ (t_f i) (x i) (u i)) ∧
        ∀ i j : Fin K, i ≠ j → ∀ t ∈ Icc t₀ (min (t_f i) (t_f j)),
          Disjoint ((P.agent i).footprint (x i t)) ((P.agent j).footprint (x j t)) := Iff.rfl

/-- Goal-extended backward trajectory: follows `x_rev i s` on `[0, t_f i]` and remains at
`P.initState i` (the goal of `backwardMampProblem P`) for `s > t_f i`. -/
noncomputable def extendedBackwardState {K : ℕ} (P : MampProblem K)
    (x_rev : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (t_f : Fin K → ℝ) (i : Fin K) (s : ℝ) : EuclideanSpace ℝ (Fin (P.stateDim i)) :=
  if t_f i < s then P.initState i else x_rev i s

lemma extendedBackwardState_def {K : ℕ} (P : MampProblem K)
    (x_rev : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (t_f : Fin K → ℝ) (i : Fin K) (s : ℝ) :
    extendedBackwardState P x_rev t_f i s =
      if t_f i < s then P.initState i else x_rev i s := rfl

@[simp, grind =]
lemma extendedBackwardState_apply {K : ℕ} (P : MampProblem K)
    (x_rev : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (t_f : Fin K → ℝ) (i : Fin K) (s : ℝ) :
    extendedBackwardState P x_rev t_f i s =
      if t_f i < s then P.initState i else x_rev i s := rfl

/-- Exact duality between Algorithm 2 forward padding and goal-extended backward trajectories:
`alg2State P.initState x_rev t_f i t = extendedBackwardState P x_rev t_f i (alg2Horizon t_f - t)`.
-/
theorem alg2State_eq_extendedBackwardState {K : ℕ} [NeZero K] (P : MampProblem K)
    (x_rev : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (t_f : Fin K → ℝ) (i : Fin K) (t : ℝ) :
    alg2State P.initState x_rev t_f i t =
      extendedBackwardState P x_rev t_f i (alg2Horizon t_f - t) := by
  simp only [alg2State_apply, extendedBackwardState_apply, lt_sub_comm]

/-- Backward MAMP feasibility with stationary goal occupancy on `[0, max_i t_{f, i}]` (as
enforced by SIPP-IP end-cell / target-at-goal intervals). -/
def IsBackwardExtendedFeasible {K : ℕ} [NeZero K] (P : MampProblem K) (t_f : Fin K → ℝ)
    (x_rev : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u_rev : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))) : Prop :=
  (∀ i : Fin K, (backwardMampProblem P).IsAgentTrajFeasible i 0 (t_f i) (x_rev i) (u_rev i)) ∧
    (backwardMampProblem P).IsPairwiseCollisionFree 0 (alg2Horizon t_f)
      (extendedBackwardState P x_rev t_f)

lemma isBackwardExtendedFeasible_def {K : ℕ} [NeZero K] (P : MampProblem K) (t_f : Fin K → ℝ)
    (x_rev : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u_rev : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))) :
    IsBackwardExtendedFeasible P t_f x_rev u_rev =
      ((∀ i : Fin K, (backwardMampProblem P).IsAgentTrajFeasible i 0 (t_f i) (x_rev i) (u_rev i)) ∧
        (backwardMampProblem P).IsPairwiseCollisionFree 0 (alg2Horizon t_f)
          (extendedBackwardState P x_rev t_f)) := rfl

@[simp, grind =]
lemma isBackwardExtendedFeasible_iff {K : ℕ} [NeZero K] (P : MampProblem K) (t_f : Fin K → ℝ)
    (x_rev : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u_rev : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))) :
    IsBackwardExtendedFeasible P t_f x_rev u_rev ↔
      (∀ i : Fin K, (backwardMampProblem P).IsAgentTrajFeasible i 0 (t_f i) (x_rev i) (u_rev i)) ∧
        (backwardMampProblem P).IsPairwiseCollisionFree 0 (alg2Horizon t_f)
          (extendedBackwardState P x_rev t_f) := Iff.rfl

/-- Every simultaneous-arrival feasible solution of `backwardMampProblem P` is trivially
`IsBackwardExtendedFeasible` with uniform horizon `fun _ ↦ T`. -/
theorem isBackwardExtendedFeasible_of_simArrival {K : ℕ} [NeZero K] (P : MampProblem K) (T : ℝ)
    (x_rev : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u_rev : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i)))
    (h : (backwardMampProblem P).IsSimArrivalFeasible 0 T x_rev u_rev) :
    IsBackwardExtendedFeasible P (fun _ ↦ T) x_rev u_rev := by
  have h' : 0 ≤ T ∧
      (∀ i : Fin K, (backwardMampProblem P).IsAgentTrajFeasible i 0 T (x_rev i) (u_rev i)) ∧
      (backwardMampProblem P).IsPairwiseCollisionFree 0 T x_rev := by
    dsimp only [backwardMampProblem, reversedAgent] at h ⊢
    rw [MampProblem.isSimArrivalFeasible_iff] at h
    exact h
  refine ⟨h'.2.1, ?_⟩
  have hcf := h'.2.2
  dsimp only [backwardMampProblem, reversedAgent] at hcf ⊢
  rw [MampProblem.isPairwiseCollisionFree_iff] at hcf ⊢
  intro i j hij s hs
  rw [alg2Horizon_const] at hs
  have hnot : ¬ T < s := not_lt.mpr hs.2
  simpa [extendedBackwardState_apply, hnot] using hcf i j hij s hs

/-- Forward-to-backward reduction (`search.tex:51`): any simultaneous-arrival solution of `P`
reverses to a goal-extended feasible solution of `backwardMampProblem P`. -/
theorem isBackwardExtendedFeasible_of_forward_simArrival {K : ℕ} [NeZero K]
    (P : MampProblem K) (T : ℝ)
    (x : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i)))
    (h : P.IsSimArrivalFeasible 0 T x u) :
    IsBackwardExtendedFeasible P (fun _ ↦ T)
      (fun i ↦ timeReversedTraj T (x i)) (fun i ↦ timeReversedCtrl T (u i)) :=
  isBackwardExtendedFeasible_of_simArrival P T _ _ ((simArrival_backward_equiv P T x u).mp h)

end BackwardAndAlg2

/-! ### Completeness of Algorithm 2 (Theorem 1) and unpadded-padding sharpness -/

section Completeness

/-- Algorithm 2 single-agent feasibility (`search.tex:26, 36, 51`): reversing and rest-padding an
individually feasible backward trajectory produces a forward trajectory in `P.IsAgentTrajFeasible`
over `[0, alg2Horizon t_f]` whenever `0 ∈ controlSet` and `f (initState i) 0 = 0`. -/
theorem alg2_agent_feasible {K : ℕ} [NeZero K] (P : MampProblem K) (i : Fin K)
    (t_f : Fin K → ℝ)
    (x_rev : (j : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim j)))
    (u_rev : (j : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim j)))
    (h_zero_ctrl : 0 ∈ (P.agent i).controlSet)
    (h_rest : (P.agent i).f (P.initState i) 0 = 0)
    (h_back : (backwardMampProblem P).IsAgentTrajFeasible i 0 (t_f i) (x_rev i) (u_rev i)) :
    P.IsAgentTrajFeasible i 0 (alg2Horizon t_f)
      (alg2State P.initState x_rev t_f i) (alg2Ctrl u_rev t_f i) := by
  classical
  dsimp only [backwardMampProblem, reversedAgent] at h_back
  rw [MampProblem.isAgentTrajFeasible_iff] at h_back ⊢
  obtain ⟨htf_nonneg, hadm_back, hgoal_back, hfree_back⟩ := h_back
  rw [Dynamics.isPiecewiseAdmissibleProcess_iff] at hadm_back ⊢
  obtain ⟨hinit_back, hcont_back, hctrl_back, hf_back_int, hl_back_int, F, hderiv_back⟩ := hadm_back
  let T := alg2Horizon t_f
  let b := T - t_f i
  have hle : t_f i ≤ T := le_alg2Horizon t_f i
  have h0b : 0 ≤ b := sub_nonneg.mpr hle
  have hbT : b ≤ T := sub_le_self T htf_nonneg
  have h0T : 0 ≤ T := htf_nonneg.trans hle
  have hgoal_eq : x_rev i (t_f i) = P.initState i := hgoal_back
  have hinit_eq : x_rev i 0 = P.goalState i := hinit_back
  have hcont_rev : ContinuousOn (fun t ↦ x_rev i (T - t)) (Icc b T) := by
    refine hcont_back.comp (continuous_const.sub continuous_id).continuousOn fun t ht ↦ ?_
    exact ⟨sub_nonneg.mpr ht.2, by dsimp [b] at ht; linarith [ht.1]⟩
  have hEq_wait : EqOn (alg2State P.initState x_rev t_f i) (fun _ ↦ P.initState i) (Icc 0 b) := by
    intro t ht
    rw [alg2State_apply]
    rcases lt_or_eq_of_le ht.2 with hlt | heq
    · exact ite_eq_left hlt
    · rw [heq, ite_eq_right (lt_irrefl b)]
      simpa [b, T] using hgoal_eq
  have hEq_move : EqOn (alg2State P.initState x_rev t_f i) (fun t ↦ x_rev i (T - t)) (Icc b T) := by
    intro t ht
    exact alg2State_eq_of_le ht.1
  have hcont_fwd : ContinuousOn (alg2State P.initState x_rev t_f i) (Icc 0 T) := by
    rw [← Icc_union_Icc_eq_Icc h0b hbT]
    exact ContinuousOn.union_of_isClosed (continuousOn_const.congr hEq_wait)
      (hcont_rev.congr hEq_move) isClosed_Icc isClosed_Icc
  have hf_int_wait : IntervalIntegrable
      (fun t ↦ (P.agent i).f (alg2State P.initState x_rev t_f i t) (alg2Ctrl u_rev t_f i t))
      volume 0 b := by
    refine (intervalIntegrable_const
      (c := (0 : EuclideanSpace ℝ (Fin (P.stateDim i))))).congr_uIoo ?_
    intro t ht
    rw [uIoo_of_le h0b] at ht
    dsimp only
    rw [alg2State_apply, ite_eq_left ht.2, alg2Ctrl_apply, ite_eq_left ht.2, h_rest]
  have hf_int_move : IntervalIntegrable
      (fun t ↦ (P.agent i).f (alg2State P.initState x_rev t_f i t) (alg2Ctrl u_rev t_f i t))
      volume b T := by
    have hcomp := (hf_back_int.comp_sub_left T).symm.neg
    have hcomp' : IntervalIntegrable
        (fun t ↦ (P.agent i).f (x_rev i (T - t)) (u_rev i (T - t))) volume b T := by
      convert hcomp using 1
      · ext t
        simp [T]
      · simp
    refine hcomp'.congr_uIoo fun t ht ↦ ?_
    rw [uIoo_of_le hbT] at ht
    rw [alg2State_eq_of_le ht.1.le, alg2Ctrl_eq_of_le ht.1.le]
  have hl_int_wait : IntervalIntegrable
      (fun t ↦ (P.agent i).runningCost
        (alg2State P.initState x_rev t_f i t) (alg2Ctrl u_rev t_f i t))
      volume 0 b := by
    refine (intervalIntegrable_const (c := (P.agent i).runningCost (P.initState i) 0)).congr_uIoo ?_
    intro t ht
    rw [uIoo_of_le h0b] at ht
    dsimp only
    rw [alg2State_apply, ite_eq_left ht.2, alg2Ctrl_apply, ite_eq_left ht.2]
  have hl_int_move : IntervalIntegrable
      (fun t ↦ (P.agent i).runningCost
        (alg2State P.initState x_rev t_f i t) (alg2Ctrl u_rev t_f i t))
      volume b T := by
    have hcomp := (hl_back_int.comp_sub_left T).symm
    have hcomp' : IntervalIntegrable
        (fun t ↦ (P.agent i).runningCost (x_rev i (T - t)) (u_rev i (T - t))) volume b T := by
      simpa only [b, T, sub_zero] using hcomp
    refine hcomp'.congr_uIoo fun t ht ↦ ?_
    rw [uIoo_of_le hbT] at ht
    rw [alg2State_eq_of_le ht.1.le, alg2Ctrl_eq_of_le ht.1.le]
  refine ⟨h0T, ⟨?_, hcont_fwd, ?_, hf_int_wait.trans hf_int_move, hl_int_wait.trans hl_int_move,
      insert b (F.image (T - ·)), ?_⟩, ?_, ?_⟩
  · by_cases h0 : 0 < b
    · rw [alg2State_apply, ite_eq_left h0]
    · have hb0 : b = 0 := le_antisymm (not_lt.mp h0) h0b
      rw [alg2State_eq_of_le (le_of_eq hb0)]
      have hT_eq : T - 0 = t_f i := by dsimp [b] at hb0; linarith
      rw [hT_eq, hgoal_eq]
  · intro t ht
    by_cases hlt : t < b
    · rw [alg2Ctrl_eq_of_lt hlt]
      exact h_zero_ctrl
    · have hle_bt : b ≤ t := not_lt.mp hlt
      rw [alg2Ctrl_eq_of_le hle_bt]
      exact hctrl_back (T - t) ⟨sub_nonneg.mpr ht.2, by dsimp [b] at hle_bt; linarith⟩
  · intro t ht
    have htb : t ≠ b := fun heq ↦
      ht.2 (Finset.mem_coe.mpr (by rw [heq]; exact Finset.mem_insert_self b _))
    rcases lt_or_gt_of_ne htb with hlt | hgt
    · have hev : alg2State P.initState x_rev t_f i =ᶠ[nhds t] fun _ ↦ P.initState i :=
        Filter.eventually_of_mem (isOpen_Iio.mem_nhds hlt) fun s hs ↦
          alg2State_eq_of_lt (show s < b from hs)
      have hd : HasDerivAt (alg2State P.initState x_rev t_f i) 0 t :=
        (hasDerivAt_const t (P.initState i)).congr_of_eventuallyEq hev
      rw [alg2State_eq_of_lt hlt, alg2Ctrl_eq_of_lt hlt, h_rest]
      exact hd
    · have ht_Ioo : T - t ∈ Ioo 0 (t_f i) := ⟨sub_pos.mpr ht.1.2, by dsimp [b] at hgt; linarith⟩
      have ht_not_F : T - t ∉ (F : Set ℝ) := fun hmem ↦
        ht.2 (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨T - t, hmem, sub_sub_cancel T t⟩)))
      have hdx := hderiv_back (T - t) ⟨ht_Ioo, ht_not_F⟩
      have hsub : HasDerivAt (fun x : ℝ ↦ T - x) (-1) t := by
        rw [hasDerivAt_iff_hasFDerivAt]
        convert (hasDerivAt_const t T).hasFDerivAt.sub (hasDerivAt_id t).hasFDerivAt using 1
        · ext x; rfl
        · ext
          simp only [sub_apply, ContinuousLinearMap.toSpanSingleton_apply,
            smul_eq_mul, one_mul, zero_sub]
      have hcomp := hdx.scomp t hsub
      have hev : alg2State P.initState x_rev t_f i =ᶠ[nhds t] fun s ↦ x_rev i (T - s) :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hgt) fun s hs ↦
          alg2State_eq_of_le (le_of_lt (show b < s from hs))
      have hderiv_val : (-1 : ℝ) • (-(P.agent i).f (x_rev i (T - t)) (u_rev i (T - t))) =
          (P.agent i).f (if t < b then P.initState i else x_rev i (T - t))
            (if t < b then 0 else u_rev i (T - t)) := by
        rw [ite_eq_right (not_lt.mpr hgt.le), ite_eq_right (not_lt.mpr hgt.le)]
        simp
      rw [hderiv_val] at hcomp
      exact hcomp.congr_of_eventuallyEq hev
  · rw [alg2State_eq_of_le hbT, sub_self, hinit_eq]
  · intro t ht
    by_cases hlt : t < b
    · rw [alg2State_eq_of_lt hlt, ← hgoal_eq]
      exact hfree_back (t_f i) ⟨htf_nonneg, le_rfl⟩
    · have hle_bt : b ≤ t := not_lt.mp hlt
      rw [alg2State_eq_of_le hle_bt]
      exact hfree_back (T - t) ⟨sub_nonneg.mpr ht.2, by dsimp [b] at hle_bt; linarith⟩

/-- **Algorithm 2 feasibility (`search.tex:26, 46-52`)**: if `(t_f, x_rev, u_rev)` solves the
goal-extended backward MAMP problem on `[0, max_i t_{f, i}]` and every agent is at equilibrium when
applying zero control at `P.initState i`, then Algorithm 2 returns a simultaneous-arrival feasible
solution on `[0, alg2Horizon t_f]`. -/
theorem alg2_feasible_of_backward_extended {K : ℕ} [NeZero K] (P : MampProblem K)
    (t_f : Fin K → ℝ)
    (x_rev : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u_rev : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i)))
    (h_zero_ctrl : ∀ i : Fin K, 0 ∈ (P.agent i).controlSet)
    (h_rest : ∀ i : Fin K, (P.agent i).f (P.initState i) 0 = 0)
    (h_back : IsBackwardExtendedFeasible P t_f x_rev u_rev) :
    P.IsSimArrivalFeasible 0 (alg2Horizon t_f)
      (alg2State P.initState x_rev t_f) (alg2Ctrl u_rev t_f) := by
  rw [isBackwardExtendedFeasible_iff] at h_back
  rw [MampProblem.isSimArrivalFeasible_iff]
  have h0T : 0 ≤ alg2Horizon t_f := by
    have h0 := h_back.1 0
    dsimp only [backwardMampProblem, reversedAgent] at h0
    rw [MampProblem.isAgentTrajFeasible_iff] at h0
    exact h0.1.trans (le_alg2Horizon t_f 0)
  refine ⟨h0T, fun i ↦ alg2_agent_feasible P i t_f x_rev u_rev (h_zero_ctrl i) (h_rest i)
      (h_back.1 i), ?_⟩
  have hcf := h_back.2
  dsimp only [backwardMampProblem, reversedAgent] at hcf
  rw [MampProblem.isPairwiseCollisionFree_iff] at hcf ⊢
  intro i j hij t ht
  have hdisj := hcf i j hij (alg2Horizon t_f - t) ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  rw [← alg2State_eq_extendedBackwardState, ← alg2State_eq_extendedBackwardState] at hdisj
  exact hdisj

/-- **Solvability equivalence**: under the initial-rest equilibrium hypothesis, `P` admits a
simultaneous-arrival feasible solution iff the goal-extended backward problem is feasible. -/
theorem alg2_existence_iff {K : ℕ} [NeZero K] (P : MampProblem K)
    (h_zero_ctrl : ∀ i : Fin K, 0 ∈ (P.agent i).controlSet)
    (h_rest : ∀ i : Fin K, (P.agent i).f (P.initState i) 0 = 0) :
    (∃ (t_f : ℝ)
        (x : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
        (u : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))),
        P.IsSimArrivalFeasible 0 t_f x u) ↔
      (∃ (t_f : Fin K → ℝ)
          (x_rev : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
          (u_rev : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))),
          IsBackwardExtendedFeasible P t_f x_rev u_rev) := by
  constructor
  · rintro ⟨T, x, u, h⟩
    exact ⟨fun _ ↦ T, _, _, isBackwardExtendedFeasible_of_forward_simArrival P T x u h⟩
  · rintro ⟨t_f, x_rev, u_rev, h⟩
    exact ⟨alg2Horizon t_f, _, _,
      alg2_feasible_of_backward_extended P t_f x_rev u_rev h_zero_ctrl h_rest h⟩

/-- **Theorem 1 (Completeness of Algorithm 2, `search.tex:46-52`).** Suppose every agent is at
equilibrium under zero control at its initial state. If a backward MAMP solver produces a
goal-extended feasible plan `(t_f, x_rev, u_rev)` whenever one exists, then whenever `P` admits
a simultaneous-arrival solution, Algorithm 2 produces a simultaneous-arrival feasible solution. -/
theorem alg2_complete {K : ℕ} [NeZero K] (P : MampProblem K)
    (h_zero_ctrl : ∀ i : Fin K, 0 ∈ (P.agent i).controlSet)
    (h_rest : ∀ i : Fin K, (P.agent i).f (P.initState i) 0 = 0)
    (solverOut :
      (_t_f : Fin K → ℝ) ×
      ((i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i))) ×
      ((i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))))
    (h_solver_complete :
      (∃ (t_f' : Fin K → ℝ)
          (x_rev' : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
          (u_rev' : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))),
          IsBackwardExtendedFeasible P t_f' x_rev' u_rev') →
        IsBackwardExtendedFeasible P solverOut.1 solverOut.2.1 solverOut.2.2)
    (h_solvable :
      ∃ (t_f₀ : ℝ)
        (x₀ : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
        (u₀ : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))),
        P.IsSimArrivalFeasible 0 t_f₀ x₀ u₀) :
    P.IsSimArrivalFeasible 0 (alg2Horizon solverOut.1)
      (alg2State P.initState solverOut.2.1 solverOut.1)
      (alg2Ctrl solverOut.2.2 solverOut.1) := by
  have h_back_exists := (alg2_existence_iff P h_zero_ctrl h_rest).mp h_solvable
  exact alg2_feasible_of_backward_extended P solverOut.1 solverOut.2.1 solverOut.2.2
    h_zero_ctrl h_rest (h_solver_complete h_back_exists)

/-! #### Sharpness of goal-extended collision checking -/

private noncomputable def unpaddedSharpnessAgent : AgentDynamics 2 2 where
  f _ u := u
  controlSet := Set.univ
  footprint x := {q : Workspace2D | |q 0 - x 0| ≤ 1 / 2 ∧ |q 1 - x 1| ≤ 1 / 2}
  runningCost _ _ := 1

private lemma mem_unpaddedFootprint_iff (x q : Workspace2D) :
    q ∈ unpaddedSharpnessAgent.footprint x ↔ |q 0 - x 0| ≤ 1 / 2 ∧ |q 1 - x 1| ≤ 1 / 2 :=
  Iff.rfl

private noncomputable def unpaddedSharpnessProblem : MampProblem 2 where
  workspace := Set.univ
  obstacle := ∅
  obstacle_subset := Set.empty_subset _
  stateDim _ := 2
  controlDim _ := 2
  agent _ := unpaddedSharpnessAgent
  initState i := if i = 0 then !₂[0, 0] else !₂[0, -3]
  goalState i := if i = 0 then !₂[4, 0] else !₂[0, 3]

private noncomputable def unpaddedSharpnessBackTraj (i : Fin 2) (s : ℝ) : Workspace2D :=
  if i = 0 then !₂[4 - 4 * s, 0] else !₂[0, 3 - s]

private noncomputable def unpaddedSharpnessBackCtrl (i : Fin 2) (_ : ℝ) : Workspace2D :=
  if i = 0 then !₂[4, 0] else !₂[0, 1]

private lemma unpaddedSharpnessBackTraj_hasDerivAt (i : Fin 2) (s : ℝ) :
    HasDerivAt (unpaddedSharpnessBackTraj i) (-unpaddedSharpnessBackCtrl i s) s := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · have heq : unpaddedSharpnessBackTraj 0 = fun t : ℝ ↦ !₂[4, 0] + t • !₂[-4, 0] := by
      ext t k; fin_cases k <;> simp [unpaddedSharpnessBackTraj]; ring
    have hctrl : -unpaddedSharpnessBackCtrl 0 s = !₂[-4, 0] := by
      ext k; fin_cases k <;> simp [unpaddedSharpnessBackCtrl]
    rw [heq, hctrl, hasDerivAt_iff_hasFDerivAt]
    convert (((ContinuousLinearMap.id ℝ ℝ).smulRight
      (!₂[-4, 0] : Workspace2D)).hasFDerivAt.const_add (!₂[4, 0] : Workspace2D)) using 1
    · ext x; simp
    · ext x; simp
  · have heq : unpaddedSharpnessBackTraj 1 = fun t : ℝ ↦ !₂[0, 3] + t • !₂[0, -1] := by
      ext t k; fin_cases k <;> simp [unpaddedSharpnessBackTraj]; ring
    have hctrl : -unpaddedSharpnessBackCtrl 1 s = !₂[0, -1] := by
      ext k; fin_cases k <;> simp [unpaddedSharpnessBackCtrl]
    rw [heq, hctrl, hasDerivAt_iff_hasFDerivAt]
    convert (((ContinuousLinearMap.id ℝ ℝ).smulRight
      (!₂[0, -1] : Workspace2D)).hasFDerivAt.const_add (!₂[0, 3] : Workspace2D)) using 1
    · ext x; simp
    · ext x; simp

/-- **Sharpness of post-arrival goal occupancy in Theorem 1**: if backward collision avoidance
is only required up to `min (t_{f, i}, t_{f, j})` (`IsFreeArrivalFeasible`, without reserving
stationary goal occupancy on `[t_{f, i}, max_j t_{f, j}]`), a backward-feasible resting problem
can collide during Algorithm 2's initial waiting period `[0, t_f - t_{f, i}]`. Here agent `0`
completes backward motion in `t_{f, 0} = 1` (so waits at `(0, 0)` on `[0, 5)` forward time)
while agent `1` takes `t_{f, 1} = 6` and passes through `(0, 0)` at `s = 3` (`t = 3`). -/
theorem alg2_collision_of_unpadded_backward :
    ∃ (P : MampProblem 2) (t_f : Fin 2 → ℝ)
      (x_rev : (i : Fin 2) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
      (u_rev : (i : Fin 2) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))),
      (∀ i : Fin 2, 0 ∈ (P.agent i).controlSet ∧ (P.agent i).f (P.initState i) 0 = 0) ∧
      Disjoint ((P.agent 0).footprint (P.initState 0))
        ((P.agent 1).footprint (P.initState 1)) ∧
      Disjoint ((P.agent 0).footprint (P.goalState 0))
        ((P.agent 1).footprint (P.goalState 1)) ∧
      IsFreeArrivalFeasible (backwardMampProblem P) 0 t_f x_rev u_rev ∧
      ¬ P.IsSimArrivalFeasible 0 (alg2Horizon t_f)
          (alg2State P.initState x_rev t_f) (alg2Ctrl u_rev t_f) := by
  refine ⟨unpaddedSharpnessProblem, ![1, 6], unpaddedSharpnessBackTraj,
    unpaddedSharpnessBackCtrl, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ⟨Set.mem_univ _, rfl⟩
  · rw [Set.disjoint_left]
    intro q hq0 hq1
    dsimp only [unpaddedSharpnessProblem] at hq0 hq1
    rw [mem_unpaddedFootprint_iff] at hq0 hq1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ite_true, one_ne_zero,
      ite_false, Matrix.cons_val_fin_one, sub_zero, sub_neg_eq_add] at hq0 hq1
    rcases abs_le.mp hq0.2 with ⟨_, _⟩
    rcases abs_le.mp hq1.2 with ⟨_, _⟩
    linarith
  · rw [Set.disjoint_left]
    intro q hq0 hq1
    dsimp only [unpaddedSharpnessProblem] at hq0 hq1
    rw [mem_unpaddedFootprint_iff] at hq0 hq1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ite_true, one_ne_zero,
      ite_false, Matrix.cons_val_fin_one, sub_zero] at hq0 hq1
    rcases abs_le.mp hq0.2 with ⟨_, _⟩
    rcases abs_le.mp hq1.2 with ⟨_, _⟩
    linarith
  · refine ⟨fun i ↦ ?_, fun i j hij s hs ↦ ?_⟩
    · dsimp only [backwardMampProblem, unpaddedSharpnessProblem, reversedAgent]
      rw [MampProblem.isAgentTrajFeasible_iff, Dynamics.isPiecewiseAdmissibleProcess_iff]
      have htf : 0 ≤ (![1, 6] : Fin 2 → ℝ) i := by fin_cases i <;> norm_num
      refine ⟨htf, ⟨?_, ?_, fun _ _ ↦ Set.mem_univ _, ?_, ?_, ∅, fun s _ ↦ ?_⟩, ?_, ?_⟩
      · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
        · ext k; fin_cases k <;> simp [unpaddedSharpnessBackTraj]
        · ext k; fin_cases k <;> simp [unpaddedSharpnessBackTraj]
      · exact (continuous_iff_continuousAt.mpr fun s ↦
          (unpaddedSharpnessBackTraj_hasDerivAt i s).continuousAt).continuousOn
      · have h_int_ctrl : IntervalIntegrable (fun s ↦ -unpaddedSharpnessBackCtrl i s) volume 0
            ((![1, 6] : Fin 2 → ℝ) i) :=
          (continuous_const (y := -unpaddedSharpnessBackCtrl i 0)).intervalIntegrable 0 _
        exact h_int_ctrl
      · change IntervalIntegrable (fun _ ↦ (1 : ℝ)) volume 0 ((![1, 6] : Fin 2 → ℝ) i)
        exact continuous_const.intervalIntegrable 0 _
      · exact unpaddedSharpnessBackTraj_hasDerivAt i s
      · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
        · ext k; fin_cases k <;> simp [unpaddedSharpnessBackTraj]
        · ext k; fin_cases k <;> simp [unpaddedSharpnessBackTraj]; norm_num
      · intro s _
        rw [MampProblem.mem_freeSpace_iff]
        exact ⟨Set.subset_univ _, Set.disjoint_left.mpr fun _ _ h ↦ False.elim h⟩
    · dsimp only [backwardMampProblem, unpaddedSharpnessProblem, reversedAgent]
      have hs_le_one : s ≤ 1 := by
        have hmin : min ((![1, 6] : Fin 2 → ℝ) i) ((![1, 6] : Fin 2 → ℝ) j) = 1 := by
          obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
          · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
            · exact absurd rfl hij
            · norm_num
          · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
            · norm_num
            · exact absurd rfl hij
        exact hmin ▸ hs.2
      rw [Set.disjoint_left]
      intro q hqi hqj
      rw [mem_unpaddedFootprint_iff] at hqi hqj
      rcases abs_le.mp hqi.2 with ⟨_, _⟩
      rcases abs_le.mp hqj.2 with ⟨_, _⟩
      obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
        · exact absurd rfl hij
        · have hy0 : (unpaddedSharpnessBackTraj 0 s) 1 = 0 := by
            simp [unpaddedSharpnessBackTraj]
          have hy1 : (unpaddedSharpnessBackTraj 1 s) 1 = 3 - s := by
            simp [unpaddedSharpnessBackTraj]
          linarith
      · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
        · have hy0 : (unpaddedSharpnessBackTraj 0 s) 1 = 0 := by
            simp [unpaddedSharpnessBackTraj]
          have hy1 : (unpaddedSharpnessBackTraj 1 s) 1 = 3 - s := by
            simp [unpaddedSharpnessBackTraj]
          linarith
        · exact absurd rfl hij
  · intro hsim
    dsimp only [unpaddedSharpnessProblem] at hsim
    rw [MampProblem.isSimArrivalFeasible_iff, MampProblem.isPairwiseCollisionFree_iff] at hsim
    have hT : alg2Horizon (![1, 6] : Fin 2 → ℝ) = 6 := by
      refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
      · fin_cases i <;> norm_num
      · simpa using le_alg2Horizon (![1, 6] : Fin 2 → ℝ) 1
    have hdisj := hsim.2.2 0 1 (by decide) 3 (by rw [hT]; constructor <;> norm_num)
    have h0_eq : alg2State (X := fun _ ↦ Workspace2D)
        (fun i ↦ if i = 0 then !₂[0, 0] else !₂[0, -3]) unpaddedSharpnessBackTraj
        (![1, 6] : Fin 2 → ℝ) 0 3 = !₂[0, 0] := by
      rw [alg2State_eq_of_lt (by rw [hT]; norm_num)]
      simp
    have h1_eq : alg2State (X := fun _ ↦ Workspace2D)
        (fun i ↦ if i = 0 then !₂[0, 0] else !₂[0, -3]) unpaddedSharpnessBackTraj
        (![1, 6] : Fin 2 → ℝ) 1 3 = !₂[0, 0] := by
      rw [alg2State_eq_of_le (by rw [hT]; norm_num), hT]
      ext k; fin_cases k <;> simp [unpaddedSharpnessBackTraj]; norm_num
    have hmem : (!₂[0, 0] : Workspace2D) ∈
        unpaddedSharpnessAgent.footprint
          (alg2State (X := fun _ ↦ Workspace2D)
            (fun i ↦ if i = 0 then !₂[0, 0] else !₂[0, -3]) unpaddedSharpnessBackTraj
            (![1, 6] : Fin 2 → ℝ) 0 3) ∩
        unpaddedSharpnessAgent.footprint
          (alg2State (X := fun _ ↦ Workspace2D)
            (fun i ↦ if i = 0 then !₂[0, 0] else !₂[0, -3]) unpaddedSharpnessBackTraj
            (![1, 6] : Fin 2 → ℝ) 1 3) := by
      rw [h0_eq, h1_eq]
      exact ⟨⟨by simp, by simp⟩, ⟨by simp, by simp⟩⟩
    exact Set.disjoint_left.mp hdisj hmem.1 hmem.2

end Completeness

end Papers.arxiv_2605_02019
