module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongju Park, Zhenyao Ye, Shuo Chen, "A Fast
   Screening Approach for High-dimensional Outcomes and High-dimensional Predictors",
   arXiv:2606.03018 (v1), https://arxiv.org/abs/2606.03018. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_03018.BipartiteDensity
public import Papers.arxiv_2606_03018.ErdosRenyiConcentration

import Mathlib.Tactic

/-!
# Greedy Row–Column Exclusion Algorithm and Trajectory Structure for GIDS

Formalizes Section 2.3 (`\label{algo1}` and Algorithm 2 GIDS procedure), incremental score-vector
state invariants, single- and batch-granularity greedy exclusion steps, trajectory existence,
excluded noise-row/column permutation suffix identities (`main.tex` line 1530), measurability of
the canonical greedy trajectory, Phase 2 subgraph extraction, significance acceptance and stopping
criteria, iterative peeling, calibrated submodel construction, KL-based $\lambda$ selection, and
two-phase trajectory extension from Park, Ye, and Chen
(`arXiv:2606.03018v1`).
-/

public section

open scoped BigOperators
namespace Papers.arxiv_2606_03018
noncomputable section

/-! ### Section 2.3: Active Scores, Incremental Score State, and Trajectory Existence -/

/-- Active row score $\sum_{j \in V_t} W_{i,j}$ for row $i$ over active columns $V_t$. -/
def activeRowSum {U V : Type*} (W : U → V → ℝ) (V_t : Finset V) (i : U) : ℝ := ∑ j ∈ V_t, W i j
theorem activeRowSum_def {U V : Type*} (W : U → V → ℝ) (V_t : Finset V) (i : U) :
    activeRowSum W V_t i = ∑ j ∈ V_t, W i j := by unfold activeRowSum; rfl
@[simp, grind =] theorem activeRowSum_empty {U V : Type*} (W : U → V → ℝ) (i : U) :
    activeRowSum W ∅ i = 0 := by simp [activeRowSum]

/-- Active column score $\sum_{i \in U_t} W_{i,j}$ for column $j$ over active rows $U_t$. -/
def activeColSum {U V : Type*} (W : U → V → ℝ) (U_t : Finset U) (j : V) : ℝ := ∑ i ∈ U_t, W i j
theorem activeColSum_def {U V : Type*} (W : U → V → ℝ) (U_t : Finset U) (j : V) :
    activeColSum W U_t j = ∑ i ∈ U_t, W i j := by unfold activeColSum; rfl
@[simp, grind =] theorem activeColSum_empty {U V : Type*} (W : U → V → ℝ) (j : V) :
    activeColSum W ∅ j = 0 := by simp [activeColSum]

theorem sum_activeRowSum_eq_sum_activeColSum {U V : Type*} (W : U → V → ℝ)
    (U_t : Finset U) (V_t : Finset V) :
    ∑ i ∈ U_t, activeRowSum W V_t i = ∑ j ∈ V_t, activeColSum W U_t j := by
  simp only [activeRowSum, activeColSum]; exact Finset.sum_comm

theorem activeColSum_sdiff {U V : Type*} [DecidableEq U] (W : U → V → ℝ)
    (U_t u_t : Finset U) (hu : u_t ⊆ U_t) (j : V) :
    activeColSum W (U_t \ u_t) j = activeColSum W U_t j - ∑ u ∈ u_t, W u j := by
  simp only [activeColSum]; exact Finset.sum_sdiff_eq_sub hu

theorem activeRowSum_sdiff {U V : Type*} [DecidableEq V] (W : U → V → ℝ)
    (V_t v_t : Finset V) (hv : v_t ⊆ V_t) (i : U) :
    activeRowSum W (V_t \ v_t) i = activeRowSum W V_t i - ∑ v ∈ v_t, W i v := by
  simp only [activeRowSum]; exact Finset.sum_sdiff_eq_sub hv

@[simp, grind =] theorem activeColSum_erase {U V : Type*} [DecidableEq U] (W : U → V → ℝ)
    (U_t : Finset U) {u : U} (hu : u ∈ U_t) (j : V) :
    activeColSum W (U_t.erase u) j = activeColSum W U_t j - W u j := by
  simp only [activeColSum]; exact Finset.sum_erase_eq_sub hu

@[simp, grind =] theorem activeRowSum_erase {U V : Type*} [DecidableEq V] (W : U → V → ℝ)
    (V_t : Finset V) {v : V} (hv : v ∈ V_t) (i : U) :
    activeRowSum W (V_t.erase v) i = activeRowSum W V_t i - W i v := by
  simp only [activeRowSum]; exact Finset.sum_erase_eq_sub hv

theorem activeColSum_sub_decomp {U V : Type*} [DecidableEq U] (W : U → V → ℝ)
    (U_t I_X : Finset U) (j₁ j₂ : V) :
    activeColSum W U_t j₁ - activeColSum W U_t j₂ =
      (∑ i ∈ U_t ∩ I_X, (W i j₁ - W i j₂)) + (∑ i ∈ U_t \ I_X, (W i j₁ - W i j₂)) := by
  simp only [activeColSum, ← Finset.sum_sub_distrib]
  have hs : U_t \ (U_t ∩ I_X) = U_t \ I_X := by ext i; simp
  rw [← hs, Finset.sum_sdiff_eq_sub Finset.inter_subset_left]; ring

theorem activeRowSum_sub_decomp {U V : Type*} [DecidableEq V] (W : U → V → ℝ)
    (V_t I_Y : Finset V) (i₁ i₂ : U) :
    activeRowSum W V_t i₁ - activeRowSum W V_t i₂ =
      (∑ j ∈ V_t ∩ I_Y, (W i₁ j - W i₂ j)) + (∑ j ∈ V_t \ I_Y, (W i₁ j - W i₂ j)) := by
  simp only [activeRowSum, ← Finset.sum_sub_distrib]
  have hs : V_t \ (V_t ∩ I_Y) = V_t \ I_Y := by ext j; simp
  rw [← hs, Finset.sum_sdiff_eq_sub Finset.inter_subset_left]; ring

/-- Incremental active row and column score cache for greedy exclusion. -/
structure GreedyScoreState {p q : ℕ} (W : Fin p → Fin q → ℝ) where
  /-- Current active predictor index set $U_t$. -/
  U_t : Finset (Fin p)
  /-- Current active outcome index set $V_t$. -/
  V_t : Finset (Fin q)
  /-- Cached active row sums for $i \in U_t$. -/
  rsum : Fin p → ℝ
  /-- Cached active column sums for $j \in V_t$. -/
  csum : Fin q → ℝ
  rsum_eq : ∀ i, rsum i = if i ∈ U_t then activeRowSum W V_t i else 0
  csum_eq : ∀ j, csum j = if j ∈ V_t then activeColSum W U_t j else 0

/-- Initial `GreedyScoreState` on `(U_init, V_init)`. -/
def GreedyScoreState.init {p q : ℕ} (W : Fin p → Fin q → ℝ)
    (U_init : Finset (Fin p)) (V_init : Finset (Fin q)) : GreedyScoreState W :=
  ⟨U_init, V_init, fun i ↦ if i ∈ U_init then activeRowSum W V_init i else 0,
    fun j ↦ if j ∈ V_init then activeColSum W U_init j else 0, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Incremental update of `GreedyScoreState` after removing row `u`. -/
def GreedyScoreState.eraseRow {p q : ℕ} {W : Fin p → Fin q → ℝ}
    (s : GreedyScoreState W) {u : Fin p} (hu : u ∈ s.U_t) : GreedyScoreState W :=
  ⟨s.U_t.erase u, s.V_t, fun i ↦ if i = u then 0 else s.rsum i,
    fun j ↦ if j ∈ s.V_t then s.csum j - W u j else 0,
    fun i ↦ by by_cases hiu : i = u <;> simp [hiu, s.rsum_eq i],
    fun j ↦ by by_cases hj : j ∈ s.V_t <;> simp [hj, s.csum_eq j, activeColSum_erase W s.U_t hu j]⟩

/-- Incremental update of `GreedyScoreState` after removing column `v`. -/
def GreedyScoreState.eraseCol {p q : ℕ} {W : Fin p → Fin q → ℝ}
    (s : GreedyScoreState W) {v : Fin q} (hv : v ∈ s.V_t) : GreedyScoreState W :=
  ⟨s.U_t, s.V_t.erase v, fun i ↦ if i ∈ s.U_t then s.rsum i - W i v else 0,
    fun j ↦ if j = v then 0 else s.csum j,
    fun i ↦ by by_cases hi : i ∈ s.U_t <;> simp [hi, s.rsum_eq i, activeRowSum_erase W s.V_t hv i],
    fun j ↦ by by_cases hjv : j = v <;> simp [hjv, s.csum_eq j]⟩

/-- Predicate stating that row `u` achieves the minimum active row sum in `U_t`. -/
def IsGreedyRowMinimizer {U V : Type*} (W : U → V → ℝ)
    (U_t : Finset U) (V_t : Finset V) (u : U) : Prop :=
  u ∈ U_t ∧ ∀ i ∈ U_t, activeRowSum W V_t u ≤ activeRowSum W V_t i

theorem isGreedyRowMinimizer_iff {U V : Type*} (W : U → V → ℝ)
    (U_t : Finset U) (V_t : Finset V) (u : U) :
    IsGreedyRowMinimizer W U_t V_t u ↔
      u ∈ U_t ∧ ∀ i ∈ U_t, activeRowSum W V_t u ≤ activeRowSum W V_t i := Iff.rfl
theorem IsGreedyRowMinimizer.mem {U V : Type*} {W : U → V → ℝ} {U_t : Finset U} {V_t : Finset V}
    {u : U} (h : IsGreedyRowMinimizer W U_t V_t u) : u ∈ U_t := h.1
theorem IsGreedyRowMinimizer.le {U V : Type*} {W : U → V → ℝ} {U_t : Finset U} {V_t : Finset V}
    {u : U} (h : IsGreedyRowMinimizer W U_t V_t u) :
    ∀ i ∈ U_t, activeRowSum W V_t u ≤ activeRowSum W V_t i := h.2

/-- Predicate stating that column `v` achieves the minimum active column sum in `V_t`. -/
def IsGreedyColMinimizer {U V : Type*} (W : U → V → ℝ)
    (U_t : Finset U) (V_t : Finset V) (v : V) : Prop :=
  v ∈ V_t ∧ ∀ j ∈ V_t, activeColSum W U_t v ≤ activeColSum W U_t j

theorem isGreedyColMinimizer_iff {U V : Type*} (W : U → V → ℝ)
    (U_t : Finset U) (V_t : Finset V) (v : V) :
    IsGreedyColMinimizer W U_t V_t v ↔
      v ∈ V_t ∧ ∀ j ∈ V_t, activeColSum W U_t v ≤ activeColSum W U_t j := Iff.rfl
theorem IsGreedyColMinimizer.mem {U V : Type*} {W : U → V → ℝ} {U_t : Finset U} {V_t : Finset V}
    {v : V} (h : IsGreedyColMinimizer W U_t V_t v) : v ∈ V_t := h.1
theorem IsGreedyColMinimizer.le {U V : Type*} {W : U → V → ℝ} {U_t : Finset U} {V_t : Finset V}
    {v : V} (h : IsGreedyColMinimizer W U_t V_t v) :
    ∀ j ∈ V_t, activeColSum W U_t v ≤ activeColSum W U_t j := h.2

theorem exists_isGreedyRowMinimizer {U V : Type*} (W : U → V → ℝ)
    {U_t : Finset U} (hU : U_t.Nonempty) (V_t : Finset V) :
    ∃ u, IsGreedyRowMinimizer W U_t V_t u := by
  obtain ⟨u, hu, hmin⟩ := U_t.exists_min_image (activeRowSum W V_t) hU; exact ⟨u, hu, hmin⟩

theorem exists_isGreedyColMinimizer {U V : Type*} (W : U → V → ℝ)
    (U_t : Finset U) {V_t : Finset V} (hV : V_t.Nonempty) :
    ∃ v, IsGreedyColMinimizer W U_t V_t v := by
  obtain ⟨v, hv, hmin⟩ := V_t.exists_min_image (activeColSum W U_t) hV; exact ⟨v, hv, hmin⟩

/-- One greedy exclusion transition from `(U_t, V_t)` to `(U_next, V_next)`. -/
def IsGreedyExclusionStep {p q : ℕ} (W : Fin p → Fin q → ℝ) (p_target q_target : ℕ)
    (U_t : Finset (Fin p)) (V_t : Finset (Fin q))
    (U_next : Finset (Fin p)) (V_next : Finset (Fin q)) : Prop :=
  (p_target < U_t.card ∧ ∃ u_t, IsGreedyRowMinimizer W U_t V_t u_t ∧
    (V_t.card ≤ q_target ∨ ∃ v_t, IsGreedyColMinimizer W U_t V_t v_t ∧
      activeRowSum W V_t u_t / (V_t.card : ℝ) ≤ activeColSum W U_t v_t / (U_t.card : ℝ)) ∧
    U_next = U_t.erase u_t ∧ V_next = V_t) ∨
  (q_target < V_t.card ∧ ∃ v_t, IsGreedyColMinimizer W U_t V_t v_t ∧
    (U_t.card ≤ p_target ∨ ∃ u_t, IsGreedyRowMinimizer W U_t V_t u_t ∧
      activeColSum W U_t v_t / (U_t.card : ℝ) ≤ activeRowSum W V_t u_t / (V_t.card : ℝ)) ∧
    U_next = U_t ∧ V_next = V_t.erase v_t)

theorem isGreedyExclusionStep_iff {p q : ℕ} (W : Fin p → Fin q → ℝ) (p_target q_target : ℕ)
    (U_t : Finset (Fin p)) (V_t : Finset (Fin q))
    (U_next : Finset (Fin p)) (V_next : Finset (Fin q)) :
    IsGreedyExclusionStep W p_target q_target U_t V_t U_next V_next ↔
      (p_target < U_t.card ∧ ∃ u_t, IsGreedyRowMinimizer W U_t V_t u_t ∧
        (V_t.card ≤ q_target ∨ ∃ v_t, IsGreedyColMinimizer W U_t V_t v_t ∧
          activeRowSum W V_t u_t / (V_t.card : ℝ) ≤
            activeColSum W U_t v_t / (U_t.card : ℝ)) ∧
        U_next = U_t.erase u_t ∧ V_next = V_t) ∨
      (q_target < V_t.card ∧ ∃ v_t, IsGreedyColMinimizer W U_t V_t v_t ∧
        (U_t.card ≤ p_target ∨ ∃ u_t, IsGreedyRowMinimizer W U_t V_t u_t ∧
          activeColSum W U_t v_t / (U_t.card : ℝ) ≤
            activeRowSum W V_t u_t / (V_t.card : ℝ)) ∧
        U_next = U_t ∧ V_next = V_t.erase v_t) := Iff.rfl

theorem IsGreedyExclusionStep.card_add_eq {p q : ℕ} {W : Fin p → Fin q → ℝ}
    {p_target q_target : ℕ} {U_t U_next : Finset (Fin p)} {V_t V_next : Finset (Fin q)}
    (hstep : IsGreedyExclusionStep W p_target q_target U_t V_t U_next V_next) :
    U_next.card + V_next.card + 1 = U_t.card + V_t.card := by
  rcases hstep with ⟨_, u_t, ⟨hu, _⟩, _, hU, hV⟩ | ⟨_, v_t, ⟨hv, _⟩, _, hU, hV⟩ <;>
    rw [hU, hV] <;> [have := Finset.card_erase_add_one hu; have := Finset.card_erase_add_one hv] <;>
    omega

theorem IsGreedyExclusionStep.subset_left {p q : ℕ} {W : Fin p → Fin q → ℝ}
    {p_target q_target : ℕ} {U_t U_next : Finset (Fin p)} {V_t V_next : Finset (Fin q)}
    (hstep : IsGreedyExclusionStep W p_target q_target U_t V_t U_next V_next) : U_next ⊆ U_t := by
  rcases hstep with ⟨_, u_t, _, _, hU, _⟩ | ⟨_, _, _, _, hU, _⟩ <;> rw [hU]
  exact Finset.erase_subset u_t U_t

theorem IsGreedyExclusionStep.subset_right {p q : ℕ} {W : Fin p → Fin q → ℝ}
    {p_target q_target : ℕ} {U_t U_next : Finset (Fin p)} {V_t V_next : Finset (Fin q)}
    (hstep : IsGreedyExclusionStep W p_target q_target U_t V_t U_next V_next) : V_next ⊆ V_t := by
  rcases hstep with ⟨_, _, _, _, _, hV⟩ | ⟨_, v_t, _, _, _, hV⟩ <;> rw [hV]
  exact Finset.erase_subset v_t V_t

/-- A `T`-step trajectory of greedy row/column exclusions from `(U_init, V_init)`. -/
structure GreedyExclusionTrajectory {p q : ℕ} (W : Fin p → Fin q → ℝ)
    (U_init : Finset (Fin p)) (V_init : Finset (Fin q)) (p_target q_target T : ℕ) where
  /-- Sequence of active predictor sets $U_0, \dots, U_T$. -/
  U : Fin (T + 1) → Finset (Fin p)
  /-- Sequence of active outcome sets $V_0, \dots, V_T$. -/
  V : Fin (T + 1) → Finset (Fin q)
  init_U : U 0 = U_init
  init_V : V 0 = V_init
  step : ∀ t : Fin T,
    IsGreedyExclusionStep W p_target q_target (U t.castSucc) (V t.castSucc) (U t.succ) (V t.succ)

theorem GreedyExclusionTrajectory.card_add_at {p q : ℕ} {W : Fin p → Fin q → ℝ}
    {U_init : Finset (Fin p)} {V_init : Finset (Fin q)} {p_target q_target T : ℕ}
    (traj : GreedyExclusionTrajectory W U_init V_init p_target q_target T) (t : Fin (T + 1)) :
    (traj.U t).card + (traj.V t).card + (t : ℕ) = U_init.card + V_init.card := by
  induction t using Fin.induction with
  | zero => simp [traj.init_U, traj.init_V]
  | succ i ih =>
    have hstep := (traj.step i).card_add_eq; rw [Fin.val_castSucc] at ih; rw [Fin.val_succ]; omega

theorem GreedyExclusionTrajectory.subset_init_U {p q : ℕ} {W : Fin p → Fin q → ℝ}
    {U_init : Finset (Fin p)} {V_init : Finset (Fin q)} {p_target q_target T : ℕ}
    (traj : GreedyExclusionTrajectory W U_init V_init p_target q_target T) (t : Fin (T + 1)) :
    traj.U t ⊆ U_init := by
  induction t using Fin.induction with
  | zero => rw [traj.init_U]
  | succ i ih => exact ((traj.step i).subset_left).trans ih

theorem GreedyExclusionTrajectory.subset_init_V {p q : ℕ} {W : Fin p → Fin q → ℝ}
    {U_init : Finset (Fin p)} {V_init : Finset (Fin q)} {p_target q_target T : ℕ}
    (traj : GreedyExclusionTrajectory W U_init V_init p_target q_target T) (t : Fin (T + 1)) :
    traj.V t ⊆ V_init := by
  induction t using Fin.induction with
  | zero => rw [traj.init_V]
  | succ i ih => exact ((traj.step i).subset_right).trans ih

theorem GreedyExclusionTrajectory.card_U_ge {p q : ℕ} {W : Fin p → Fin q → ℝ}
    {U_init : Finset (Fin p)} {V_init : Finset (Fin q)} {p_target q_target T : ℕ}
    (traj : GreedyExclusionTrajectory W U_init V_init p_target q_target T)
    (hU_init : p_target ≤ U_init.card) (t : Fin (T + 1)) : p_target ≤ (traj.U t).card := by
  induction t using Fin.induction with
  | zero => rwa [traj.init_U]
  | succ i ih =>
    rcases traj.step i with ⟨_, u_t, ⟨hu, _⟩, _, hU, _⟩ | ⟨_, _, _, _, hU, _⟩
    · rw [hU]; have := Finset.card_erase_add_one hu; omega
    · rwa [hU]

theorem GreedyExclusionTrajectory.card_V_ge {p q : ℕ} {W : Fin p → Fin q → ℝ}
    {U_init : Finset (Fin p)} {V_init : Finset (Fin q)} {p_target q_target T : ℕ}
    (traj : GreedyExclusionTrajectory W U_init V_init p_target q_target T)
    (hV_init : q_target ≤ V_init.card) (t : Fin (T + 1)) : q_target ≤ (traj.V t).card := by
  induction t using Fin.induction with
  | zero => rwa [traj.init_V]
  | succ i ih =>
    rcases traj.step i with ⟨_, _, _, _, _, hV⟩ | ⟨_, v_t, ⟨hv, _⟩, _, _, hV⟩
    · rwa [hV]
    · rw [hV]; have := Finset.card_erase_add_one hv; omega

theorem GreedyExclusionTrajectory.antitone_U {p q : ℕ} {W : Fin p → Fin q → ℝ}
    {U_init : Finset (Fin p)} {V_init : Finset (Fin q)} {p_target q_target T : ℕ}
    (traj : GreedyExclusionTrajectory W U_init V_init p_target q_target T) : Antitone traj.U := by
  refine antitone_iff_forall_lt.mpr (fun a b hab ↦ ?_)
  induction b using Fin.induction with
  | zero => exact (Nat.not_lt_zero a.1 hab).elim
  | succ i ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hab with hlt | heq
    · exact ((traj.step i).subset_left).trans (ih hlt)
    · have ha : a = i.castSucc := Fin.ext heq; rw [ha]; exact (traj.step i).subset_left

theorem GreedyExclusionTrajectory.antitone_V {p q : ℕ} {W : Fin p → Fin q → ℝ}
    {U_init : Finset (Fin p)} {V_init : Finset (Fin q)} {p_target q_target T : ℕ}
    (traj : GreedyExclusionTrajectory W U_init V_init p_target q_target T) : Antitone traj.V := by
  refine antitone_iff_forall_lt.mpr (fun a b hab ↦ ?_)
  induction b using Fin.induction with
  | zero => exact (Nat.not_lt_zero a.1 hab).elim
  | succ i ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hab with hlt | heq
    · exact ((traj.step i).subset_right).trans (ih hlt)
    · have ha : a = i.castSucc := Fin.ext heq; rw [ha]; exact (traj.step i).subset_right

private def canonicalGreedyRow {p q : ℕ} (W : Fin p → Fin q → ℝ)
    (U_t : Finset (Fin p)) (V_t : Finset (Fin q)) (hU : U_t.Nonempty) : Fin p :=
  let S_img := U_t.image (activeRowSum W V_t)
  let m := S_img.min' (hU.image (activeRowSum W V_t))
  (U_t.filter (fun u ↦ activeRowSum W V_t u = m)).min' (by
    obtain ⟨u, hu, hum⟩ := Finset.mem_image.mp (Finset.min'_mem S_img (hU.image _))
    exact ⟨u, Finset.mem_filter.mpr ⟨hu, hum⟩⟩)

private def canonicalGreedyCol {p q : ℕ} (W : Fin p → Fin q → ℝ)
    (U_t : Finset (Fin p)) (V_t : Finset (Fin q)) (hV : V_t.Nonempty) : Fin q :=
  let S_img := V_t.image (activeColSum W U_t)
  let m := S_img.min' (hV.image (activeColSum W U_t))
  (V_t.filter (fun v ↦ activeColSum W U_t v = m)).min' (by
    obtain ⟨v, hv, hvm⟩ := Finset.mem_image.mp (Finset.min'_mem S_img (hV.image _))
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, hvm⟩⟩)

private theorem canonicalGreedyRow_spec {p q : ℕ} (W : Fin p → Fin q → ℝ)
    (U_t : Finset (Fin p)) (V_t : Finset (Fin q)) (hU : U_t.Nonempty) :
    IsGreedyRowMinimizer W U_t V_t (canonicalGreedyRow W U_t V_t hU) := by
  let S_img := U_t.image (activeRowSum W V_t)
  let m := S_img.min' (hU.image (activeRowSum W V_t))
  have hne : (U_t.filter (fun u ↦ activeRowSum W V_t u = m)).Nonempty := by
    obtain ⟨u, hu, hum⟩ := Finset.mem_image.mp (Finset.min'_mem S_img (hU.image _))
    exact ⟨u, Finset.mem_filter.mpr ⟨hu, hum⟩⟩
  have hmem := Finset.mem_filter.mp (Finset.min'_mem _ hne)
  refine ⟨hmem.1, fun i hi ↦ ?_⟩
  change activeRowSum W V_t ((U_t.filter (fun u ↦ activeRowSum W V_t u = m)).min' hne) ≤
    activeRowSum W V_t i
  rw [hmem.2]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hi)

private theorem canonicalGreedyRow_eq_iff {p q : ℕ} (W : Fin p → Fin q → ℝ)
    (U_t : Finset (Fin p)) (V_t : Finset (Fin q)) (hU : U_t.Nonempty) (u : Fin p) :
    canonicalGreedyRow W U_t V_t hU = u ↔
      u ∈ U_t ∧
      (∀ i ∈ U_t, activeRowSum W V_t u ≤ activeRowSum W V_t i) ∧
      (∀ i ∈ U_t, i < u → activeRowSum W V_t u < activeRowSum W V_t i) := by
  let S_img := U_t.image (activeRowSum W V_t)
  let m := S_img.min' (hU.image (activeRowSum W V_t))
  let S := U_t.filter (fun x ↦ activeRowSum W V_t x = m)
  have hne : S.Nonempty := by
    obtain ⟨x, hx, hxm⟩ := Finset.mem_image.mp (Finset.min'_mem S_img (hU.image _))
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, hxm⟩⟩
  have hspec := canonicalGreedyRow_spec W U_t V_t hU
  change S.min' hne = u ↔ _
  change S.min' hne ∈ U_t ∧ ∀ i ∈ U_t, activeRowSum W V_t (S.min' hne) ≤ activeRowSum W V_t i
    at hspec
  have hmin_eq : activeRowSum W V_t (S.min' hne) = m :=
    (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
  constructor
  · rintro rfl
    refine ⟨hspec.1, hspec.2, fun i hi hiu ↦ lt_of_le_of_ne (hspec.2 i hi) (fun heq ↦ ?_)⟩
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨hi, heq ▸ hmin_eq⟩
    exact absurd (Finset.min'_le S i hiS) (not_le_of_gt hiu)
  · rintro ⟨hu, hle, hlt⟩
    have hu_eq_m : activeRowSum W V_t u = m := by
      apply le_antisymm
      · obtain ⟨x, hx, hxm⟩ := Finset.mem_image.mp (Finset.min'_mem S_img (hU.image _))
        exact (hle x hx).trans_eq hxm
      · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hu)
    have h_le_u : S.min' hne ≤ u := Finset.min'_le S u (Finset.mem_filter.mpr ⟨hu, hu_eq_m⟩)
    by_contra hne_u
    have h_lt_u : S.min' hne < u := lt_of_le_of_ne h_le_u hne_u
    linarith [hlt (S.min' hne) hspec.1 h_lt_u, hspec.2 u hu]

/-- Deterministic tie-broken greedy exclusion step from `(U_t, V_t)`. -/
def canonicalGreedyStep {p q : ℕ} (W : Fin p → Fin q → ℝ) (p_target q_target : ℕ)
    (U_t : Finset (Fin p)) (V_t : Finset (Fin q)) : Finset (Fin p) × Finset (Fin q) :=
  if hU : p_target < U_t.card then
    let u := canonicalGreedyRow W U_t V_t (Finset.card_pos.mp (by omega))
    if hV : q_target < V_t.card then
      let v := canonicalGreedyCol W U_t V_t (Finset.card_pos.mp (by omega))
      if activeRowSum W V_t u / (V_t.card : ℝ) < activeColSum W U_t v / (U_t.card : ℝ) then
        (U_t.erase u, V_t)
      else
        (U_t, V_t.erase v)
    else
      (U_t.erase u, V_t)
  else if hV : q_target < V_t.card then
    let v := canonicalGreedyCol W U_t V_t (Finset.card_pos.mp (by omega))
    (U_t, V_t.erase v)
  else
    (U_t, V_t)

theorem canonicalGreedyStep_isGreedyExclusionStep {p q : ℕ} (W : Fin p → Fin q → ℝ)
    {p_target q_target : ℕ} {U_t : Finset (Fin p)} {V_t : Finset (Fin q)}
    (hU_ge : p_target ≤ U_t.card) (hV_ge : q_target ≤ V_t.card)
    (h_lt : p_target + q_target < U_t.card + V_t.card) :
    IsGreedyExclusionStep W p_target q_target U_t V_t
      (canonicalGreedyStep W p_target q_target U_t V_t).1
      (canonicalGreedyStep W p_target q_target U_t V_t).2 := by
  by_cases hU : p_target < U_t.card
  · have hu := canonicalGreedyRow_spec W U_t V_t (Finset.card_pos.mp (by omega))
    by_cases hV : q_target < V_t.card
    · have hv : IsGreedyColMinimizer W U_t V_t
          (canonicalGreedyCol W U_t V_t (Finset.card_pos.mp (by omega))) :=
        canonicalGreedyRow_spec (fun j i ↦ W i j) V_t U_t (Finset.card_pos.mp (by omega))
      by_cases hlt :
          activeRowSum W V_t (canonicalGreedyRow W U_t V_t (Finset.card_pos.mp (by omega))) /
            (V_t.card : ℝ) <
          activeColSum W U_t (canonicalGreedyCol W U_t V_t (Finset.card_pos.mp (by omega))) /
            (U_t.card : ℝ)
      · simp only [canonicalGreedyStep, hU, ↓reduceDIte, hV, hlt, ↓reduceIte]
        exact Or.inl ⟨hU, _, hu, Or.inr ⟨_, hv, le_of_lt hlt⟩, rfl, rfl⟩
      · simp only [canonicalGreedyStep, hU, ↓reduceDIte, hV, hlt, ↓reduceIte]
        exact Or.inr ⟨hV, _, hv, Or.inr ⟨_, hu, le_of_not_gt hlt⟩, rfl, rfl⟩
    · simp only [canonicalGreedyStep, hU, ↓reduceDIte, hV]
      exact Or.inl ⟨hU, _, hu, Or.inl (by omega), rfl, rfl⟩
  · have hV : q_target < V_t.card := by omega
    have hv : IsGreedyColMinimizer W U_t V_t
        (canonicalGreedyCol W U_t V_t (Finset.card_pos.mp (by omega))) :=
      canonicalGreedyRow_spec (fun j i ↦ W i j) V_t U_t (Finset.card_pos.mp (by omega))
    simp only [canonicalGreedyStep, hU, ↓reduceDIte, hV]
    exact Or.inr ⟨hV, _, hv, Or.inl (by omega), rfl, rfl⟩

private def canonicalGreedyPair {p q : ℕ} (W : Fin p → Fin q → ℝ) (p_target q_target : ℕ)
    (U_init : Finset (Fin p)) (V_init : Finset (Fin q)) : ℕ → Finset (Fin p) × Finset (Fin q)
  | 0 => (U_init, V_init)
  | t + 1 =>
    let prev := canonicalGreedyPair W p_target q_target U_init V_init t
    canonicalGreedyStep W p_target q_target prev.1 prev.2

private theorem canonicalGreedyPair_inv {p q : ℕ} (W : Fin p → Fin q → ℝ)
    (U_init : Finset (Fin p)) (V_init : Finset (Fin q)) (p_target q_target : ℕ)
    (hU : p_target ≤ U_init.card) (hV : q_target ≤ V_init.card) (k : ℕ)
    (hk : k ≤ (U_init.card - p_target) + (V_init.card - q_target)) :
    p_target ≤ (canonicalGreedyPair W p_target q_target U_init V_init k).1.card ∧
    q_target ≤ (canonicalGreedyPair W p_target q_target U_init V_init k).2.card ∧
    (canonicalGreedyPair W p_target q_target U_init V_init k).1.card +
      (canonicalGreedyPair W p_target q_target U_init V_init k).2.card + k =
      U_init.card + V_init.card := by
  induction k with
  | zero => exact ⟨hU, hV, by simp [canonicalGreedyPair]⟩
  | succ m ih =>
    obtain ⟨hUm, hVm, hsum⟩ := ih (by omega)
    have hlt : p_target + q_target <
        (canonicalGreedyPair W p_target q_target U_init V_init m).1.card +
        (canonicalGreedyPair W p_target q_target U_init V_init m).2.card := by omega
    have hstep := canonicalGreedyStep_isGreedyExclusionStep W hUm hVm hlt
    have hcard := hstep.card_add_eq
    change (canonicalGreedyPair W p_target q_target U_init V_init (m + 1)).1.card +
      (canonicalGreedyPair W p_target q_target U_init V_init (m + 1)).2.card + 1 = _ at hcard
    rcases hstep with ⟨_, u, ⟨hu, _⟩, _, h1, h2⟩ | ⟨_, v, ⟨hv, _⟩, _, h1, h2⟩
    · change (canonicalGreedyPair W p_target q_target U_init V_init (m + 1)).1 = _ at h1
      change (canonicalGreedyPair W p_target q_target U_init V_init (m + 1)).2 = _ at h2
      have := Finset.card_erase_add_one hu
      refine ⟨by rw [h1]; omega, by rw [h2]; exact hVm, by omega⟩
    · change (canonicalGreedyPair W p_target q_target U_init V_init (m + 1)).1 = _ at h1
      change (canonicalGreedyPair W p_target q_target U_init V_init (m + 1)).2 = _ at h2
      have := Finset.card_erase_add_one hv
      refine ⟨by rw [h1]; exact hUm, by rw [h2]; omega, by omega⟩

/-- Canonical measurable greedy exclusion trajectory constructed via `canonicalGreedyStep`. -/
def canonicalGreedyTrajectory {p q : ℕ} (W : Fin p → Fin q → ℝ)
    (U_init : Finset (Fin p)) (V_init : Finset (Fin q)) (p_target q_target T : ℕ)
    (hU : p_target ≤ U_init.card) (hV : q_target ≤ V_init.card)
    (hT : T = (U_init.card - p_target) + (V_init.card - q_target)) :
    GreedyExclusionTrajectory W U_init V_init p_target q_target T where
  U t := (canonicalGreedyPair W p_target q_target U_init V_init t.1).1
  V t := (canonicalGreedyPair W p_target q_target U_init V_init t.1).2
  init_U := rfl
  init_V := rfl
  step t := by
    obtain ⟨hUt, hVt, hsum⟩ :=
      canonicalGreedyPair_inv W U_init V_init p_target q_target hU hV t.1 (by omega)
    simp only [Fin.val_castSucc]
    exact canonicalGreedyStep_isGreedyExclusionStep W hUt hVt (by omega)

theorem exists_greedyExclusionTrajectory {p q : ℕ} (W : Fin p → Fin q → ℝ)
    (U_init : Finset (Fin p)) (V_init : Finset (Fin q)) (p_target q_target T : ℕ)
    (hU : p_target ≤ U_init.card) (hV : q_target ≤ V_init.card)
    (hT : T = (U_init.card - p_target) + (V_init.card - q_target)) :
    Nonempty (GreedyExclusionTrajectory W U_init V_init p_target q_target T) :=
  ⟨canonicalGreedyTrajectory W U_init V_init p_target q_target T hU hV hT⟩

/-- Choice of an arbitrary `GreedyExclusionTrajectory` from `(U_init, V_init)`. -/
def greedyTrajectory {p q : ℕ} (W : Fin p → Fin q → ℝ)
    (U_init : Finset (Fin p)) (V_init : Finset (Fin q)) (p_target q_target T : ℕ)
    (hU : p_target ≤ U_init.card) (hV : q_target ≤ V_init.card)
    (hT : T = (U_init.card - p_target) + (V_init.card - q_target)) :
    GreedyExclusionTrajectory W U_init V_init p_target q_target T :=
  Classical.choice (exists_greedyExclusionTrajectory W U_init V_init p_target q_target T hU hV hT)

/-! ### Excluded Noise-Row/Column Permutation & Two-Phase Extension (`main.tex` line 1530) -/

/-- Noise predictor row `u ∉ I_X` removed at step `k`, if any. -/
def stepRemovedNoiseRow {p q p_target q_target T : ℕ} {W : Fin p → Fin q → ℝ}
    (traj : GreedyExclusionTrajectory W Finset.univ Finset.univ p_target q_target T)
    (I_X : Finset (Fin p)) (k : Fin T) : Option (Fin p) :=
  match (traj.U k.castSucc \ traj.U k.succ).sort (· ≤ ·) with
  | [u] => if u ∉ I_X then some u else none
  | _ => none

/-- Ordered list of noise predictor rows removed during steps `0, ..., t - 1`. -/
def excludedNoiseRowsPrefix {p q p_target q_target T : ℕ} {W : Fin p → Fin q → ℝ}
    (traj : GreedyExclusionTrajectory W Finset.univ Finset.univ p_target q_target T)
    (I_X : Finset (Fin p)) (t : Fin (T + 1)) : List (Fin p) :=
  ((List.finRange T).take t.1).filterMap (stepRemovedNoiseRow traj I_X)

/-- Number of noise predictor rows removed up to step `t`. -/
def excludedNoiseRowCount {p q p_target q_target T : ℕ} {W : Fin p → Fin q → ℝ}
    (traj : GreedyExclusionTrajectory W Finset.univ Finset.univ p_target q_target T)
    (I_X : Finset (Fin p)) (t : Fin (T + 1)) : ℕ :=
  (excludedNoiseRowsPrefix traj I_X t).length

/-- Complete ordered enumeration of noise predictor rows `Finset.univ \ I_X` along `traj`. -/
def excludedNoiseRows {p q p_target q_target T : ℕ} {W : Fin p → Fin q → ℝ}
    (traj : GreedyExclusionTrajectory W Finset.univ Finset.univ p_target q_target T)
    (I_X : Finset (Fin p)) : List (Fin p) :=
  excludedNoiseRowsPrefix traj I_X (Fin.last T) ++ (traj.U (Fin.last T) \ I_X).sort (· ≤ ·)

private theorem stepRemovedNoiseRow_eq_of_erase {p q p_target q_target T : ℕ}
    {W : Fin p → Fin q → ℝ}
    (traj : GreedyExclusionTrajectory W Finset.univ Finset.univ p_target q_target T)
    (I_X : Finset (Fin p)) (k : Fin T) {u : Fin p} (hu : u ∈ traj.U k.castSucc)
    (hU : traj.U k.succ = (traj.U k.castSucc).erase u) :
    stepRemovedNoiseRow traj I_X k = if u ∉ I_X then some u else none := by
  have hsdiff : traj.U k.castSucc \ traj.U k.succ = {u} := by
    rw [hU]; ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
    exact ⟨fun ⟨hx, hnot⟩ ↦ by_contra (fun hne ↦ hnot ⟨hne, hx⟩),
      fun h ↦ by subst h; exact ⟨hu, fun h' ↦ h'.1 rfl⟩⟩
  simp [stepRemovedNoiseRow, hsdiff]

private theorem excludedNoiseRowsPrefix_succ {p q p_target q_target T : ℕ}
    {W : Fin p → Fin q → ℝ}
    (traj : GreedyExclusionTrajectory W Finset.univ Finset.univ p_target q_target T)
    (I_X : Finset (Fin p)) (k : Fin T) :
    excludedNoiseRowsPrefix traj I_X k.succ =
      excludedNoiseRowsPrefix traj I_X k.castSucc ++ (stepRemovedNoiseRow traj I_X k).toList := by
  have hlt : k.1 < (List.finRange T).length := by simp
  have htake : (List.finRange T).take (k.1 + 1) = (List.finRange T).take k.1 ++ [k] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hlt, List.getElem_finRange]; simp
  simp only [excludedNoiseRowsPrefix, Fin.val_succ, Fin.val_castSucc, htake, List.filterMap_append]
  cases h : stepRemovedNoiseRow traj I_X k <;> simp [h]

private theorem excludedNoiseRowsPrefix_inv {p q p_target q_target T : ℕ}
    {W : Fin p → Fin q → ℝ}
    (traj : GreedyExclusionTrajectory W Finset.univ Finset.univ p_target q_target T)
    (I_X : Finset (Fin p)) (t : Fin (T + 1)) :
    (excludedNoiseRowsPrefix traj I_X t).Nodup ∧
    (∀ u, u ∈ excludedNoiseRowsPrefix traj I_X t ↔ u ∉ traj.U t ∧ u ∉ I_X) ∧
    (excludedNoiseRowsPrefix traj I_X t).length + (traj.U t \ I_X).card = p - I_X.card ∧
    (∀ f : Fin p → ℝ, ∑ i ∈ Finset.univ \ I_X, f i =
      ((excludedNoiseRowsPrefix traj I_X t).map f).sum + ∑ i ∈ traj.U t \ I_X, f i) := by
  induction t using Fin.induction with
  | zero =>
    refine ⟨List.nodup_nil, fun u ↦ by simp [excludedNoiseRowsPrefix, traj.init_U], ?_, ?_⟩
    · simp [excludedNoiseRowsPrefix, traj.init_U,
      Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    · intro f; simp [excludedNoiseRowsPrefix, traj.init_U]
  | succ k ih =>
    obtain ⟨hnodup, hmem, hlen, hsum⟩ := ih
    rw [excludedNoiseRowsPrefix_succ]
    rcases traj.step k with ⟨_, u, ⟨hum, _⟩, _, hU, _⟩ | ⟨_, _, _, _, hU, _⟩
    · rw [stepRemovedNoiseRow_eq_of_erase traj I_X k hum hU]
      by_cases huIX : u ∈ I_X
      · have hsdiff : traj.U k.succ \ I_X = traj.U k.castSucc \ I_X := by
          rw [hU]; ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]
          exact ⟨fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h1, h2⟩,
            fun ⟨h1, h2⟩ ↦ ⟨⟨fun hxu ↦ h2 (hxu ▸ huIX), h1⟩, h2⟩⟩
        simp only [huIX, not_true_eq_false, ↓reduceIte, Option.toList_none, List.append_nil, hsdiff]
        refine ⟨hnodup, fun x ↦ ?_, hlen, hsum⟩
        rw [hmem x, hU]; simp only [Finset.mem_erase]
        by_cases hxu : x = u <;> simp [hxu, huIX]
      · simp only [huIX, not_false_eq_true, ↓reduceIte, Option.toList_some]
        have hu_not_pre : u ∉ excludedNoiseRowsPrefix traj I_X k.castSucc :=
          fun h ↦ ((hmem u).1 h).1 hum
        have hsdiff : traj.U k.succ \ I_X = (traj.U k.castSucc \ I_X).erase u := by
          rw [hU]; ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
        have hu_sdiff : u ∈ traj.U k.castSucc \ I_X := Finset.mem_sdiff.2 ⟨hum, huIX⟩
        refine ⟨List.nodup_append.2 ⟨hnodup, List.nodup_singleton u, fun x hx y hy hxy ↦ by
            simp only [List.mem_singleton] at hy; subst hy hxy; exact hu_not_pre hx⟩,
          fun x ↦ ?_, ?_, fun f ↦ ?_⟩
        · simp only [List.mem_append, List.mem_singleton, hmem x, hU, Finset.mem_erase]
          by_cases hxu : x = u <;> simp [hxu, huIX]
        · rw [List.length_append, List.length_singleton, hsdiff]
          have := Finset.card_erase_add_one hu_sdiff; omega
        · rw [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, hsdiff]
          have := Finset.add_sum_erase (traj.U k.castSucc \ I_X) f hu_sdiff; linarith [hsum f]
    · have hnone : stepRemovedNoiseRow traj I_X k = none := by simp [stepRemovedNoiseRow, hU]
      rw [hnone]; simp only [Option.toList_none, List.append_nil, hU]
      exact ⟨hnodup, hmem, hlen, hsum⟩

theorem excludedNoiseRows_nodup {p q p_target q_target T : ℕ} {W : Fin p → Fin q → ℝ}
    (traj : GreedyExclusionTrajectory W Finset.univ Finset.univ p_target q_target T)
    (I_X : Finset (Fin p)) : (excludedNoiseRows traj I_X).Nodup := by
  obtain ⟨hnodup, hmem, _, _⟩ := excludedNoiseRowsPrefix_inv traj I_X (Fin.last T)
  refine List.nodup_append.2 ⟨hnodup, Finset.sort_nodup _ _, fun x hx y hy hxy ↦ ?_⟩
  subst hxy; rw [Finset.mem_sort, Finset.mem_sdiff] at hy; exact ((hmem x).1 hx).1 hy.1

theorem excludedNoiseRows_length {p q p_target q_target T : ℕ} {W : Fin p → Fin q → ℝ}
    (traj : GreedyExclusionTrajectory W Finset.univ Finset.univ p_target q_target T)
    (I_X : Finset (Fin p)) : (excludedNoiseRows traj I_X).length = p - I_X.card := by
  obtain ⟨_, _, hlen, _⟩ := excludedNoiseRowsPrefix_inv traj I_X (Fin.last T)
  simpa [excludedNoiseRows, Finset.length_sort] using hlen

theorem excludedNoiseRows_mem_iff {p q p_target q_target T : ℕ} {W : Fin p → Fin q → ℝ}
    (traj : GreedyExclusionTrajectory W Finset.univ Finset.univ p_target q_target T)
    (I_X : Finset (Fin p)) (i : Fin p) : i ∈ excludedNoiseRows traj I_X ↔ i ∉ I_X := by
  obtain ⟨_, hmem, _, _⟩ := excludedNoiseRowsPrefix_inv traj I_X (Fin.last T)
  simp only [excludedNoiseRows, List.mem_append, hmem i, Finset.mem_sort, Finset.mem_sdiff]
  by_cases hiU : i ∈ traj.U (Fin.last T) <;> simp [hiU]

private theorem list_drop_map_sum_eq_sum_Ico {α : Type*} (L : List α) (f : α → ℝ) (d : α) (k : ℕ) :
    ((L.drop k).map f).sum = ∑ r ∈ Finset.Ico k L.length, f (L[r]?.getD d) := by
  induction L generalizing k with
  | nil => simp
  | cons a tl ih =>
    cases k with
    | zero =>
      simp only [List.drop_zero, List.map_cons, List.sum_cons, List.length_cons]
      have hIco : Finset.Ico 0 (tl.length + 1) =
          insert 0 ((Finset.Ico 0 tl.length).map ⟨Nat.succ, Nat.succ_injective⟩) := by
        ext r; cases r <;> simp
      rw [hIco, Finset.sum_insert (by simp), Finset.sum_map]; simpa using ih 0
    | succ k' =>
      simp only [List.drop_succ_cons, List.length_cons]
      have hIco : Finset.Ico (k' + 1) (tl.length + 1) =
          (Finset.Ico k' tl.length).map ⟨Nat.succ, Nat.succ_injective⟩ := by
        ext r; cases r <;> simp
      rw [hIco, Finset.sum_map]; simpa using ih k'

/-- Exact suffix sum identity (`main.tex` line 1530) for remaining active noise rows. -/
theorem traj_sdiff_eq_suffix_excludedNoiseRows {p q p_target q_target T : ℕ}
    {W : Fin p → Fin q → ℝ}
    (traj : GreedyExclusionTrajectory W Finset.univ Finset.univ p_target q_target T)
    (I_X : Finset (Fin p)) (hp : 0 < p) (t : Fin (T + 1)) (f : Fin p → ℝ) :
    ∑ i ∈ traj.U t \ I_X, f i =
      ∑ r ∈ Finset.Ico (excludedNoiseRowCount traj I_X t) (p - I_X.card),
        f ((excludedNoiseRows traj I_X)[r]?.getD ⟨0, hp⟩) := by
  obtain ⟨_, _, _, hsum_t⟩ := excludedNoiseRowsPrefix_inv traj I_X t
  obtain ⟨_, _, _, hsum_T⟩ := excludedNoiseRowsPrefix_inv traj I_X (Fin.last T)
  have hsub : excludedNoiseRowsPrefix traj I_X (Fin.last T) =
      excludedNoiseRowsPrefix traj I_X t ++
        ((List.finRange T).drop t.1).filterMap (stepRemovedNoiseRow traj I_X) := by
    simp only [excludedNoiseRowsPrefix, Fin.val_last]
    have htakeT : (List.finRange T).take T = List.finRange T := by simp
    rw [htakeT]; conv_lhs => rw [← List.take_append_drop t.1 (List.finRange T),
      List.filterMap_append]
  have hprefix_take : (excludedNoiseRows traj I_X).take (excludedNoiseRowCount traj I_X t) =
      excludedNoiseRowsPrefix traj I_X t := by
    rw [excludedNoiseRows, hsub, List.append_assoc, excludedNoiseRowCount, List.take_left]
  have hmap_sum : ((excludedNoiseRows traj I_X).map f).sum =
      ((excludedNoiseRowsPrefix traj I_X t).map f).sum +
        (((excludedNoiseRows traj I_X).drop (excludedNoiseRowCount traj I_X t)).map f).sum := by
    conv_lhs =>
      rw [← List.take_append_drop (excludedNoiseRowCount traj I_X t) (excludedNoiseRows traj I_X),
        hprefix_take, List.map_append, List.sum_append]
  have hsort_sum : (((traj.U (Fin.last T) \ I_X).sort (· ≤ ·)).map f).sum =
      ∑ i ∈ traj.U (Fin.last T) \ I_X, f i := by
    rw [List.Perm.sum_eq ((Finset.sort_perm_toList _ (· ≤
      ·)).map f)]; exact Finset.sum_map_toList _ f
  have hfull_sum : ((excludedNoiseRows traj I_X).map f).sum = ∑ i ∈ Finset.univ \ I_X, f i := by
    rw [excludedNoiseRows, List.map_append, List.sum_append, hsort_sum]; linarith [hsum_T f]
  have hdrop := list_drop_map_sum_eq_sum_Ico (excludedNoiseRows traj I_X) f ⟨0, hp⟩
    (excludedNoiseRowCount traj I_X t)
  rw [excludedNoiseRows_length] at hdrop; linarith [hsum_t f]

/-- Transposed trajectory swapping predictor rows and outcome columns. -/
def GreedyExclusionTrajectory.transpose {p q p_target q_target T : ℕ} {W : Fin p → Fin q → ℝ}
    (traj : GreedyExclusionTrajectory W Finset.univ Finset.univ p_target q_target T) :
    GreedyExclusionTrajectory (fun j i ↦ W i j) Finset.univ Finset.univ q_target p_target T where
  U := traj.V
  V := traj.U
  init_U := traj.init_V
  init_V := traj.init_U
  step := fun k ↦ by
    rcases traj.step k with ⟨h1, u, hu, hc, hU, hV⟩ | ⟨h1, v, hv, hc, hU, hV⟩
    · exact Or.inr ⟨h1, u, hu, hc, hV, hU⟩
    · exact Or.inl ⟨h1, v, hv, hc, hV, hU⟩

/-- Number of noise outcome columns removed up to step `t`. -/
def excludedNoiseColCount {p q p_target q_target T : ℕ} {W : Fin p → Fin q → ℝ}
    (traj : GreedyExclusionTrajectory W Finset.univ Finset.univ p_target q_target T)
    (I_Y : Finset (Fin q)) (t : Fin (T + 1)) : ℕ :=
  excludedNoiseRowCount traj.transpose I_Y t

/-- Complete ordered enumeration of noise outcome columns `Finset.univ \ I_Y` along `traj`. -/
def excludedNoiseCols {p q p_target q_target T : ℕ} {W : Fin p → Fin q → ℝ}
    (traj : GreedyExclusionTrajectory W Finset.univ Finset.univ p_target q_target T)
    (I_Y : Finset (Fin q)) : List (Fin q) :=
  excludedNoiseRows traj.transpose I_Y

theorem excludedNoiseCols_nodup {p q p_target q_target T : ℕ} {W : Fin p → Fin q → ℝ}
    (traj : GreedyExclusionTrajectory W Finset.univ Finset.univ p_target q_target T)
    (I_Y : Finset (Fin q)) : (excludedNoiseCols traj I_Y).Nodup :=
  excludedNoiseRows_nodup traj.transpose I_Y

theorem excludedNoiseCols_length {p q p_target q_target T : ℕ} {W : Fin p → Fin q → ℝ}
    (traj : GreedyExclusionTrajectory W Finset.univ Finset.univ p_target q_target T)
    (I_Y : Finset (Fin q)) : (excludedNoiseCols traj I_Y).length = q - I_Y.card :=
  excludedNoiseRows_length traj.transpose I_Y

theorem excludedNoiseCols_mem_iff {p q p_target q_target T : ℕ} {W : Fin p → Fin q → ℝ}
    (traj : GreedyExclusionTrajectory W Finset.univ Finset.univ p_target q_target T)
    (I_Y : Finset (Fin q)) (j : Fin q) : j ∈ excludedNoiseCols traj I_Y ↔ j ∉ I_Y :=
  excludedNoiseRows_mem_iff traj.transpose I_Y j

theorem traj_sdiff_col_eq_suffix_excludedNoiseCols {p q p_target q_target T : ℕ}
    {W : Fin p → Fin q → ℝ}
    (traj : GreedyExclusionTrajectory W Finset.univ Finset.univ p_target q_target T)
    (I_Y : Finset (Fin q)) (hq : 0 < q) (t : Fin (T + 1)) (g : Fin q → ℝ) :
    ∑ j ∈ traj.V t \ I_Y, g j =
      ∑ r ∈ Finset.Ico (excludedNoiseColCount traj I_Y t) (q - I_Y.card),
        g ((excludedNoiseCols traj I_Y)[r]?.getD ⟨0, hq⟩) :=
  traj_sdiff_eq_suffix_excludedNoiseRows traj.transpose I_Y hq t g

private theorem measurableSet_comp_eq {Ω α β : Type*} [MeasurableSpace Ω] [Finite α]
    {f : Ω → α} (hf : ∀ a, MeasurableSet {ω | f ω = a}) (g : α → β) (b : β) :
    MeasurableSet {ω | g (f ω) = b} := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have h_eq : {ω | g (f ω) = b} =
      ⋃ a ∈ Finset.univ.filter (fun a ↦ g a = b), {ω | f ω = a} := by
    ext ω; simp
  rw [h_eq]
  exact Finset.measurableSet_biUnion _ (fun a _ ↦ hf a)

private theorem measurableSet_canonicalGreedyRow_eq
    {Ω : Type*} [MeasurableSpace Ω] {p q : ℕ} (W : Ω → Fin p → Fin q → ℝ)
    (hW : ∀ i j, Measurable (fun ω ↦ W ω i j))
    (U_t : Finset (Fin p)) (V_t : Finset (Fin q)) (hU : U_t.Nonempty) (u : Fin p) :
    MeasurableSet {ω | canonicalGreedyRow (W ω) U_t V_t hU = u} := by
  by_cases hu : u ∈ U_t
  · have h_eq : {ω | canonicalGreedyRow (W ω) U_t V_t hU = u} =
        (⋂ i ∈ U_t, {ω | activeRowSum (W ω) V_t u ≤ activeRowSum (W ω) V_t i}) ∩
        (⋂ i ∈ U_t.filter (· < u),
          {ω | activeRowSum (W ω) V_t u < activeRowSum (W ω) V_t i}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_filter,
        canonicalGreedyRow_eq_iff, hu, true_and, and_imp]
    rw [h_eq]
    have hmeas_row : ∀ x : Fin p, Measurable (fun ω ↦ activeRowSum (W ω) V_t x) := fun x ↦ by
      simpa only [activeRowSum] using Finset.measurable_sum V_t (fun j _ ↦ hW x j)
    refine MeasurableSet.inter
      (Finset.measurableSet_biInter U_t (fun i _ ↦ measurableSet_le (hmeas_row u) (hmeas_row i)))
      (Finset.measurableSet_biInter (U_t.filter (· < u))
        (fun i _ ↦ measurableSet_lt (hmeas_row u) (hmeas_row i)))
  · have h_empty : {ω | canonicalGreedyRow (W ω) U_t V_t hU = u} = ∅ := by
      ext ω; simp [canonicalGreedyRow_eq_iff, hu]
    rw [h_empty]; exact MeasurableSet.empty

private theorem measurableSet_canonicalGreedyStep_eq
    {Ω : Type*} [MeasurableSpace Ω] {p q : ℕ} (W : Ω → Fin p → Fin q → ℝ)
    (hW : ∀ i j, Measurable (fun ω ↦ W ω i j)) (p_target q_target : ℕ)
    (U_t : Finset (Fin p)) (V_t : Finset (Fin q)) (target : Finset (Fin p) × Finset (Fin q)) :
    MeasurableSet {ω | canonicalGreedyStep (W ω) p_target q_target U_t V_t = target} := by
  by_cases hU : p_target < U_t.card
  · have hU_ne : U_t.Nonempty := Finset.card_pos.mp (by omega)
    have hmeas_u : ∀ u, MeasurableSet {ω | canonicalGreedyRow (W ω) U_t V_t hU_ne = u} :=
      measurableSet_canonicalGreedyRow_eq W hW U_t V_t hU_ne
    by_cases hV : q_target < V_t.card
    · have hV_ne : V_t.Nonempty := Finset.card_pos.mp (by omega)
      have hmeas_v : ∀ v, MeasurableSet {ω | canonicalGreedyCol (W ω) U_t V_t hV_ne = v} :=
        fun v ↦ measurableSet_canonicalGreedyRow_eq (fun ω j i ↦ W ω i j) (fun j i ↦ hW i j)
          V_t U_t hV_ne v
      have hmeas_row : ∀ u, Measurable (fun ω ↦ activeRowSum (W ω) V_t u / (V_t.card : ℝ)) :=
        fun u ↦ Measurable.div_const (by
          simpa only [activeRowSum] using Finset.measurable_sum V_t (fun j _ ↦ hW u j)) _
      have hmeas_col : ∀ v, Measurable (fun ω ↦ activeColSum (W ω) U_t v / (U_t.card : ℝ)) :=
        fun v ↦ Measurable.div_const (by
          simpa only [activeColSum] using Finset.measurable_sum U_t (fun i _ ↦ hW i v)) _
      let C : Fin p → Fin q → Set Ω := fun u v ↦
        {ω | activeRowSum (W ω) V_t u / (V_t.card : ℝ) <
          activeColSum (W ω) U_t v / (U_t.card : ℝ)}
      have hC_meas : ∀ u v, MeasurableSet (C u v) :=
        fun u v ↦ measurableSet_lt (hmeas_row u) (hmeas_col v)
      have h_eq : {ω | canonicalGreedyStep (W ω) p_target q_target U_t V_t = target} =
          ⋃ uv ∈ U_t ×ˢ V_t,
            ({ω | canonicalGreedyRow (W ω) U_t V_t hU_ne = uv.1} ∩
             {ω | canonicalGreedyCol (W ω) U_t V_t hV_ne = uv.2}) ∩
            ((if (U_t.erase uv.1, V_t) = target then C uv.1 uv.2 else ∅) ∪
             (if (U_t, V_t.erase uv.2) = target then (C uv.1 uv.2)ᶜ else ∅)) := by
        ext ω
        simp only [canonicalGreedyStep, hU, ↓reduceDIte, hV, Set.mem_ofPred_eq, Set.mem_iUnion,
          Finset.mem_product, Set.mem_inter_iff, Set.mem_union, exists_prop]
        constructor
        · intro h
          refine ⟨(canonicalGreedyRow (W ω) U_t V_t hU_ne,
            canonicalGreedyCol (W ω) U_t V_t hV_ne),
            ⟨(canonicalGreedyRow_spec (W ω) U_t V_t hU_ne).1,
             (canonicalGreedyRow_spec (fun j i ↦ W ω i j) V_t U_t hV_ne).1⟩,
            ⟨rfl, rfl⟩, ?_⟩
          split_ifs at h with hle
          · exact Or.inl (by simp [C, hle, h])
          · exact Or.inr (by simp [C, hle, h])
        · rintro ⟨⟨u, v⟩, _, ⟨rfl, rfl⟩, hbranch⟩
          split_ifs with hle
          · rcases hbranch with h1 | h2
            · split_ifs at h1 with htar
              · exact htar
              · simp at h1
            · split_ifs at h2
              · simp only [C, Set.mem_compl_iff, Set.mem_ofPred_eq] at h2
                exact absurd hle h2
              · simp at h2
          · rcases hbranch with h1 | h2
            · split_ifs at h1
              · simp only [C, Set.mem_ofPred_eq] at h1
                exact absurd h1 hle
              · simp at h1
            · split_ifs at h2 with htar
              · exact htar
              · simp at h2
      rw [h_eq]
      refine Finset.measurableSet_biUnion _ (fun uv _ ↦ ((hmeas_u uv.1).inter (hmeas_v uv.2)).inter
        (MeasurableSet.union ?_ ?_))
      · split_ifs <;> [exact hC_meas uv.1 uv.2; exact MeasurableSet.empty]
      · split_ifs <;> [exact (hC_meas uv.1 uv.2).compl; exact MeasurableSet.empty]
    · have h_eq : {ω | canonicalGreedyStep (W ω) p_target q_target U_t V_t = target} =
          {ω | (U_t.erase (canonicalGreedyRow (W ω) U_t V_t hU_ne), V_t) = target} := by
        ext ω; simp [canonicalGreedyStep, hU, hV]
      rw [h_eq]
      exact measurableSet_comp_eq hmeas_u (fun u ↦ (U_t.erase u, V_t)) target
  · by_cases hV : q_target < V_t.card
    · have hV_ne : V_t.Nonempty := Finset.card_pos.mp (by omega)
      have hmeas_v : ∀ v, MeasurableSet {ω | canonicalGreedyCol (W ω) U_t V_t hV_ne = v} :=
        fun v ↦ measurableSet_canonicalGreedyRow_eq (fun ω j i ↦ W ω i j) (fun j i ↦ hW i j)
          V_t U_t hV_ne v
      have h_eq : {ω | canonicalGreedyStep (W ω) p_target q_target U_t V_t = target} =
          {ω | (U_t, V_t.erase (canonicalGreedyCol (W ω) U_t V_t hV_ne)) = target} := by
        ext ω; simp [canonicalGreedyStep, hU, hV]
      rw [h_eq]
      exact measurableSet_comp_eq hmeas_v (fun v ↦ (U_t, V_t.erase v)) target
    · have h_eq : {ω | canonicalGreedyStep (W ω) p_target q_target U_t V_t = target} =
          if (U_t, V_t) = target then Set.univ else ∅ := by
        ext ω; simp [canonicalGreedyStep, hU, hV]
      rw [h_eq]; split_ifs <;> [exact MeasurableSet.univ; exact MeasurableSet.empty]

private theorem measurableSet_canonicalGreedyPair_eq
    {Ω : Type*} [MeasurableSpace Ω] {p q : ℕ} (W : Ω → Fin p → Fin q → ℝ)
    (hW : ∀ i j, Measurable (fun ω ↦ W ω i j))
    (U_init : Finset (Fin p)) (V_init : Finset (Fin q)) (p_target q_target n : ℕ)
    (target : Finset (Fin p) × Finset (Fin q)) :
    MeasurableSet {ω | canonicalGreedyPair (W ω) p_target q_target U_init V_init n = target} := by
  induction n generalizing target with
  | zero =>
    by_cases h : (U_init, V_init) = target
    · simp [canonicalGreedyPair, h]
    · simp [canonicalGreedyPair, h]
  | succ k ih =>
    have h_eq : {ω | canonicalGreedyPair (W ω) p_target q_target U_init V_init (k + 1) = target} =
        ⋃ prev ∈ (Finset.univ : Finset (Finset (Fin p) × Finset (Fin q))),
          ({ω | canonicalGreedyPair (W ω) p_target q_target U_init V_init k = prev} ∩
            {ω | canonicalGreedyStep (W ω) p_target q_target prev.1 prev.2 = target}) := by
      ext ω; simp [canonicalGreedyPair]
    rw [h_eq]
    exact Finset.measurableSet_biUnion _ (fun prev _ ↦ (ih prev).inter
      (measurableSet_canonicalGreedyStep_eq W hW p_target q_target prev.1 prev.2 target))

theorem measurableSet_canonicalGreedyTrajectory_U_eq
    {Ω : Type*} [MeasurableSpace Ω] {p q : ℕ} (W : Ω → Fin p → Fin q → ℝ)
    (hW : ∀ i j, Measurable (fun ω ↦ W ω i j))
    (U_init : Finset (Fin p)) (V_init : Finset (Fin q)) (p_target q_target T : ℕ)
    (hU : p_target ≤ U_init.card) (hV : q_target ≤ V_init.card)
    (hT : T = (U_init.card - p_target) + (V_init.card - q_target))
    (t : Fin (T + 1)) (S : Finset (Fin p)) :
    MeasurableSet
      {ω | (canonicalGreedyTrajectory (W ω) U_init V_init p_target q_target T hU hV hT).U t = S} :=
  measurableSet_comp_eq
    (measurableSet_canonicalGreedyPair_eq W hW U_init V_init p_target q_target t.1) Prod.fst S

theorem measurableSet_canonicalGreedyTrajectory_V_eq
    {Ω : Type*} [MeasurableSpace Ω] {p q : ℕ} (W : Ω → Fin p → Fin q → ℝ)
    (hW : ∀ i j, Measurable (fun ω ↦ W ω i j))
    (U_init : Finset (Fin p)) (V_init : Finset (Fin q)) (p_target q_target T : ℕ)
    (hU : p_target ≤ U_init.card) (hV : q_target ≤ V_init.card)
    (hT : T = (U_init.card - p_target) + (V_init.card - q_target))
    (t : Fin (T + 1)) (T' : Finset (Fin q)) :
    MeasurableSet
      {ω | (canonicalGreedyTrajectory (W ω) U_init V_init p_target q_target T hU hV hT).V t = T'} :=
  measurableSet_comp_eq
    (measurableSet_canonicalGreedyPair_eq W hW U_init V_init p_target q_target t.1) Prod.snd T'

theorem measurable_canonicalGreedyTrajectory
    {Ω : Type*} [MeasurableSpace Ω] {p q : ℕ} (W : Ω → Fin p → Fin q → ℝ)
    (hW : ∀ i j, Measurable (fun ω ↦ W ω i j))
    (U_init : Finset (Fin p)) (V_init : Finset (Fin q)) (p_target q_target T : ℕ)
    (hU : p_target ≤ U_init.card) (hV : q_target ≤ V_init.card)
    (hT : T = (U_init.card - p_target) + (V_init.card - q_target))
    (t : Fin (T + 1)) :
    @Measurable Ω (Finset (Fin p)) _ ⊤
      (fun ω ↦
        (canonicalGreedyTrajectory (W ω) U_init V_init p_target q_target T hU hV hT).U t) ∧
    @Measurable Ω (Finset (Fin q)) _ ⊤
      (fun ω ↦
        (canonicalGreedyTrajectory (W ω) U_init V_init p_target q_target T hU hV hT).V t) := by
  classical
  let tr := fun ω ↦ canonicalGreedyTrajectory (W ω) U_init V_init p_target q_target T hU hV hT
  refine ⟨fun s _ ↦ ?_, fun s _ ↦ ?_⟩
  · rw [show (fun ω ↦ (tr ω).U t) ⁻¹' s =
        ⋃ S ∈ Finset.univ.filter (· ∈ s), {ω | (tr ω).U t = S} by ext ω; simp]
    exact Finset.measurableSet_biUnion _ (fun S _ ↦ measurableSet_comp_eq
      (measurableSet_canonicalGreedyPair_eq W hW U_init V_init p_target q_target t.1) Prod.fst S)
  · rw [show (fun ω ↦ (tr ω).V t) ⁻¹' s =
        ⋃ T' ∈ Finset.univ.filter (· ∈ s), {ω | (tr ω).V t = T'} by ext ω; simp]
    exact Finset.measurableSet_biUnion _ (fun T' _ ↦ measurableSet_comp_eq
      (measurableSet_canonicalGreedyPair_eq W hW U_init V_init p_target q_target t.1) Prod.snd T')

private def seqStepRemovedNoiseRow {p T : ℕ} (U : Fin (T + 1) → Finset (Fin p))
    (I_X : Finset (Fin p)) (k : Fin T) : Option (Fin p) :=
  match (U k.castSucc \ U k.succ).sort (· ≤ ·) with
  | [u] => if u ∉ I_X then some u else none
  | _ => none

private def seqExcludedNoiseRowsPrefix {p T : ℕ} (U : Fin (T + 1) → Finset (Fin p))
    (I_X : Finset (Fin p)) (t : Fin (T + 1)) : List (Fin p) :=
  ((List.finRange T).take t.1).filterMap (seqStepRemovedNoiseRow U I_X)

private def seqExcludedNoiseRows {p T : ℕ} (U : Fin (T + 1) → Finset (Fin p))
    (I_X : Finset (Fin p)) : List (Fin p) :=
  seqExcludedNoiseRowsPrefix U I_X (Fin.last T) ++ (U (Fin.last T) \ I_X).sort (· ≤ ·)

theorem measurableSet_canonicalGreedyTrajectory_U_comp_eq
    {Ω β : Type*} [MeasurableSpace Ω] {p q : ℕ} (W : Ω → Fin p → Fin q → ℝ)
    (hW : ∀ i j, Measurable (fun ω ↦ W ω i j))
    (U_init : Finset (Fin p)) (V_init : Finset (Fin q)) (p_target q_target T : ℕ)
    (hU : p_target ≤ U_init.card) (hV : q_target ≤ V_init.card)
    (hT : T = (U_init.card - p_target) + (V_init.card - q_target))
    (g : (Fin (T + 1) → Finset (Fin p)) → β) (b : β) :
    MeasurableSet {ω |
      g (canonicalGreedyTrajectory (W ω) U_init V_init p_target q_target T hU hV hT).U = b} :=
  measurableSet_comp_eq (fun U_seq ↦ by
    rw [show {ω | (canonicalGreedyTrajectory (W ω) U_init V_init p_target q_target T
        hU hV hT).U = U_seq} = ⋂ t : Fin (T + 1), {ω | (canonicalGreedyTrajectory (W ω)
        U_init V_init p_target q_target T hU hV hT).U t = U_seq t} by ext ω; simp [funext_iff]]
    exact MeasurableSet.iInter fun t ↦ measurableSet_canonicalGreedyTrajectory_U_eq
      W hW U_init V_init p_target q_target T hU hV hT t (U_seq t)) g b

theorem measurableSet_canonicalGreedyTrajectory_V_comp_eq
    {Ω β : Type*} [MeasurableSpace Ω] {p q : ℕ} (W : Ω → Fin p → Fin q → ℝ)
    (hW : ∀ i j, Measurable (fun ω ↦ W ω i j))
    (U_init : Finset (Fin p)) (V_init : Finset (Fin q)) (p_target q_target T : ℕ)
    (hU : p_target ≤ U_init.card) (hV : q_target ≤ V_init.card)
    (hT : T = (U_init.card - p_target) + (V_init.card - q_target))
    (g : (Fin (T + 1) → Finset (Fin q)) → β) (b : β) :
    MeasurableSet {ω |
      g (canonicalGreedyTrajectory (W ω) U_init V_init p_target q_target T hU hV hT).V = b} :=
  measurableSet_comp_eq (fun V_seq ↦ by
    rw [show {ω | (canonicalGreedyTrajectory (W ω) U_init V_init p_target q_target T
        hU hV hT).V = V_seq} = ⋂ t : Fin (T + 1), {ω | (canonicalGreedyTrajectory (W ω)
        U_init V_init p_target q_target T hU hV hT).V t = V_seq t} by ext ω; simp [funext_iff]]
    exact MeasurableSet.iInter fun t ↦ measurableSet_canonicalGreedyTrajectory_V_eq
      W hW U_init V_init p_target q_target T hU hV hT t (V_seq t)) g b

theorem measurableSet_excludedNoiseRows_canonicalGreedyTrajectory_getElem?_eq
    {Ω : Type*} [MeasurableSpace Ω] {p q p_target q_target T : ℕ}
    (W : Ω → Fin p → Fin q → ℝ) (hW : ∀ i j, Measurable (fun ω ↦ W ω i j))
    (hU : p_target ≤ (Finset.univ : Finset (Fin p)).card)
    (hV : q_target ≤ (Finset.univ : Finset (Fin q)).card)
    (hT : T = ((Finset.univ : Finset (Fin p)).card - p_target) +
      ((Finset.univ : Finset (Fin q)).card - q_target))
    (I_X : Finset (Fin p)) (r : ℕ) (i : Fin p) :
    MeasurableSet {ω | (excludedNoiseRows
      (canonicalGreedyTrajectory (W ω) Finset.univ Finset.univ p_target q_target T hU hV hT)
      I_X)[r]? = some i} :=
  measurableSet_canonicalGreedyTrajectory_U_comp_eq
    W hW Finset.univ Finset.univ p_target q_target T hU hV hT
    (fun U_seq ↦ (seqExcludedNoiseRows U_seq I_X)[r]?) (some i)

theorem measurableSet_excludedNoiseCols_canonicalGreedyTrajectory_getElem?_eq
    {Ω : Type*} [MeasurableSpace Ω] {p q p_target q_target T : ℕ}
    (W : Ω → Fin p → Fin q → ℝ) (hW : ∀ i j, Measurable (fun ω ↦ W ω i j))
    (hU : p_target ≤ (Finset.univ : Finset (Fin p)).card)
    (hV : q_target ≤ (Finset.univ : Finset (Fin q)).card)
    (hT : T = ((Finset.univ : Finset (Fin p)).card - p_target) +
      ((Finset.univ : Finset (Fin q)).card - q_target))
    (I_Y : Finset (Fin q)) (r : ℕ) (j : Fin q) :
    MeasurableSet {ω | (excludedNoiseCols
      (canonicalGreedyTrajectory (W ω) Finset.univ Finset.univ p_target q_target T hU hV hT)
      I_Y)[r]? = some j} :=
  measurableSet_canonicalGreedyTrajectory_V_comp_eq
    W hW Finset.univ Finset.univ p_target q_target T hU hV hT
    (fun V_seq ↦ (seqExcludedNoiseRows V_seq I_Y)[r]?) (some j)

/-- Combined Phase 1 (to `(p_phase1, q_phase1)`) and Phase 2 (to `(1, 1)`) greedy trajectory. -/
structure TwoPhaseGreedyTrajectory {p q : ℕ} (W : Fin p → Fin q → ℝ)
    (p_phase1 q_phase1 T₁ T : ℕ) where
  /-- Sequence of active predictor sets $U_0, \dots, U_T$. -/
  U : Fin (T + 1) → Finset (Fin p)
  /-- Sequence of active outcome sets $V_0, \dots, V_T$. -/
  V : Fin (T + 1) → Finset (Fin q)
  init_U : U 0 = Finset.univ
  init_V : V 0 = Finset.univ
  step_phase1 : ∀ t : Fin T, (t : ℕ) < T₁ →
    IsGreedyExclusionStep W p_phase1 q_phase1 (U t.castSucc) (V t.castSucc) (U t.succ) (V t.succ)
  step_phase2 : ∀ t : Fin T, T₁ ≤ (t : ℕ) →
    IsGreedyExclusionStep W 1 1 (U t.castSucc) (V t.castSucc) (U t.succ) (V t.succ)

theorem exists_phase1_to_full_trajectory {p q p₀ q₀ p_phase1 q_phase1 T₁ : ℕ}
    (W : Fin p → Fin q → ℝ) (hp₀ : 1 ≤ p₀) (hp₁ : p₀ ≤ p_phase1) (hp : p_phase1 ≤ p)
    (hq₀ : 1 ≤ q₀) (hq₁ : q₀ ≤ q_phase1) (hq : q_phase1 ≤ q)
    (hT₁ : T₁ = (p - p_phase1) + (q - q_phase1))
    (traj₁ : GreedyExclusionTrajectory W Finset.univ Finset.univ p_phase1 q_phase1 T₁) :
    ∃ traj : TwoPhaseGreedyTrajectory W p_phase1 q_phase1 T₁ ((p - 1) + (q - 1)),
      ∀ (t : Fin (T₁ + 1)) (ht : (t : ℕ) ≤ (p - 1) + (q - 1)),
        traj.U ⟨t.1, Nat.lt_succ_of_le ht⟩ = traj₁.U t ∧
        traj.V ⟨t.1, Nat.lt_succ_of_le ht⟩ = traj₁.V t := by
  have hp1 : 1 ≤ p_phase1 := hp₀.trans hp₁
  have hq1 : 1 ≤ q_phase1 := hq₀.trans hq₁
  have hU_end := traj₁.card_U_ge (by simpa using hp) (Fin.last T₁)
  have hV_end := traj₁.card_V_ge (by simpa using hq) (Fin.last T₁)
  have h_sum_end := traj₁.card_add_at (Fin.last T₁)
  simp only [Fin.val_last, Finset.card_univ, Fintype.card_fin] at h_sum_end hU_end hV_end
  set T₂ := (p_phase1 - 1) + (q_phase1 - 1)
  obtain ⟨traj₂⟩ := exists_greedyExclusionTrajectory W
    (traj₁.U (Fin.last T₁)) (traj₁.V (Fin.last T₁)) 1 1 T₂ (by omega) (by omega) (by omega)
  let U_full : Fin (((p - 1) + (q - 1)) + 1) → Finset (Fin p) := fun t ↦
    if h : t.1 ≤ T₁ then traj₁.U ⟨t.1, Nat.lt_succ_of_le h⟩ else traj₂.U ⟨t.1 - T₁, by omega⟩
  let V_full : Fin (((p - 1) + (q - 1)) + 1) → Finset (Fin q) := fun t ↦
    if h : t.1 ≤ T₁ then traj₁.V ⟨t.1, Nat.lt_succ_of_le h⟩ else traj₂.V ⟨t.1 - T₁, by omega⟩
  refine ⟨⟨U_full, V_full, by simp [U_full, traj₁.init_U], by simp [V_full, traj₁.init_V],
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩, fun t ht ↦ by simp [U_full, V_full, Fin.is_le t]⟩
  · let k₁ : Fin T₁ := ⟨t.1, ht⟩
    have ht1 : t.1 ≤ T₁ := le_of_lt ht; have ht2 : t.1 + 1 ≤ T₁ := ht
    have hU1 : U_full t.castSucc = traj₁.U k₁.castSucc := by
      simp only [U_full, Fin.val_castSucc, ht1, ↓reduceDIte]; rfl
    have hV1 : V_full t.castSucc = traj₁.V k₁.castSucc := by
      simp only [V_full, Fin.val_castSucc, ht1, ↓reduceDIte]; rfl
    have hU2 : U_full t.succ = traj₁.U k₁.succ := by
      simp only [U_full, Fin.val_succ, ht2, ↓reduceDIte]; rfl
    have hV2 : V_full t.succ = traj₁.V k₁.succ := by
      simp only [V_full, Fin.val_succ, ht2, ↓reduceDIte]; rfl
    rw [hU1, hV1, hU2, hV2]; exact traj₁.step k₁
  · let k₂ : Fin T₂ := ⟨t.1 - T₁, by omega⟩
    have ht2 : ¬ (t.1 + 1 ≤ T₁) := by omega
    have hU2 : U_full t.succ = traj₂.U k₂.succ := by
      simp only [U_full, Fin.val_succ, ht2, ↓reduceDIte]
      exact congrArg traj₂.U (Fin.ext (by dsimp [k₂]; omega))
    have hV2 : V_full t.succ = traj₂.V k₂.succ := by
      simp only [V_full, Fin.val_succ, ht2, ↓reduceDIte]
      exact congrArg traj₂.V (Fin.ext (by dsimp [k₂]; omega))
    have hU1 : U_full t.castSucc = traj₂.U k₂.castSucc := by
      by_cases heq : t.1 = T₁
      · simp only [U_full, Fin.val_castSucc, heq, le_rfl, ↓reduceDIte]
        rw [show k₂.castSucc = 0 from Fin.ext (by dsimp [k₂]; omega)]; exact traj₂.init_U.symm
      · simp only [U_full, Fin.val_castSucc, show ¬ (t.1 ≤ T₁) by omega, ↓reduceDIte]; rfl
    have hV1 : V_full t.castSucc = traj₂.V k₂.castSucc := by
      by_cases heq : t.1 = T₁
      · simp only [V_full, Fin.val_castSucc, heq, le_rfl, ↓reduceDIte]
        rw [show k₂.castSucc = 0 from Fin.ext (by dsimp [k₂]; omega)]; exact traj₂.init_V.symm
      · simp only [V_full, Fin.val_castSucc, show ¬ (t.1 ≤ T₁) by omega, ↓reduceDIte]; rfl
    rw [hU1, hV1, hU2, hV2]; exact traj₂.step k₂

/-! ### General $(k_1, k_2)$ Batch Greedy Exclusion Step (`main.tex` lines 482–511) -/

/-- Batch of $\min(k, |U_t|)$ active rows with minimal active row sums (`main.tex` line 494). -/
def IsGreedyRowBatchMinimizer {U V : Type*} (W : U → V → ℝ)
    (U_t : Finset U) (V_t : Finset V) (k : ℕ) (u_batch : Finset U) : Prop :=
  u_batch ⊆ U_t ∧ u_batch.card = min k U_t.card ∧
    ∀ u ∈ u_batch, ∀ i ∈ U_t, i ∉ u_batch → activeRowSum W V_t u ≤ activeRowSum W V_t i
/-- Batch of $\min(k, |V_t|)$ active columns with minimal active column sums (`main.tex` line 495).
-/
def IsGreedyColBatchMinimizer {U V : Type*} (W : U → V → ℝ)
    (U_t : Finset U) (V_t : Finset V) (k : ℕ) (v_batch : Finset V) : Prop :=
  v_batch ⊆ V_t ∧ v_batch.card = min k V_t.card ∧
    ∀ v ∈ v_batch, ∀ j ∈ V_t, j ∉ v_batch → activeColSum W U_t v ≤ activeColSum W U_t j
/-- General $(k_1, k_2)$-batch greedy row–column exclusion step (`main.tex` lines 482–511). -/
def IsBatchGreedyExclusionStep {p q : ℕ} (W : Fin p → Fin q → ℝ) (p_target q_target k₁ k₂ : ℕ)
    (U_t : Finset (Fin p)) (V_t : Finset (Fin q))
    (U_next : Finset (Fin p)) (V_next : Finset (Fin q)) : Prop :=
  (p_target < U_t.card ∧ ∃ u_t, IsGreedyRowBatchMinimizer W U_t V_t k₁ u_t ∧
    (V_t.card ≤ q_target ∨ ∃ v_t, IsGreedyColBatchMinimizer W U_t V_t k₂ v_t ∧
      (∑ u ∈ u_t, activeRowSum W V_t u) / ((V_t.card : ℝ) * (k₁ : ℝ)) ≤
        (∑ v ∈ v_t, activeColSum W U_t v) / ((U_t.card : ℝ) * (k₂ : ℝ))) ∧
    U_next = U_t \ u_t ∧ V_next = V_t) ∨
  (q_target < V_t.card ∧ ∃ v_t, IsGreedyColBatchMinimizer W U_t V_t k₂ v_t ∧
    (U_t.card ≤ p_target ∨ ∃ u_t, IsGreedyRowBatchMinimizer W U_t V_t k₁ u_t ∧
      (∑ v ∈ v_t, activeColSum W U_t v) / ((U_t.card : ℝ) * (k₂ : ℝ)) ≤
        (∑ u ∈ u_t, activeRowSum W V_t u) / ((V_t.card : ℝ) * (k₁ : ℝ))) ∧
    U_next = U_t ∧ V_next = V_t \ v_t)
theorem IsBatchGreedyExclusionStep.subset_left {p q : ℕ} {W : Fin p → Fin q → ℝ}
    {p_target q_target k₁ k₂ : ℕ} {U_t U_next : Finset (Fin p)} {V_t V_next : Finset (Fin q)}
    (hstep : IsBatchGreedyExclusionStep W p_target q_target k₁ k₂ U_t V_t U_next V_next) :
    U_next ⊆ U_t := by
  rcases hstep with ⟨_, u_t, _, _, hU, _⟩ | ⟨_, _, _, _, hU, _⟩ <;> rw [hU]
  exact Finset.sdiff_subset
theorem IsBatchGreedyExclusionStep.subset_right {p q : ℕ} {W : Fin p → Fin q → ℝ}
    {p_target q_target k₁ k₂ : ℕ} {U_t U_next : Finset (Fin p)} {V_t V_next : Finset (Fin q)}
    (hstep : IsBatchGreedyExclusionStep W p_target q_target k₁ k₂ U_t V_t U_next V_next) :
    V_next ⊆ V_t := by
  rcases hstep with ⟨_, _, _, _, _, hV⟩ | ⟨_, v_t, _, _, _, hV⟩ <;> rw [hV]
  exact Finset.sdiff_subset
theorem IsBatchGreedyExclusionStep.card_add_eq {p q : ℕ} {W : Fin p → Fin q → ℝ}
    {p_target q_target k₁ k₂ : ℕ} {U_t U_next : Finset (Fin p)} {V_t V_next : Finset (Fin q)}
    (hstep : IsBatchGreedyExclusionStep W p_target q_target k₁ k₂ U_t V_t U_next V_next) :
    (U_next.card + min k₁ U_t.card = U_t.card ∧ V_next = V_t) ∨
      (U_next = U_t ∧ V_next.card + min k₂ V_t.card = V_t.card) := by
  rcases hstep with ⟨_, u_t, ⟨hu_sub, hu_card, _⟩, _, hU, hV⟩ |
      ⟨_, v_t, ⟨hv_sub, hv_card, _⟩, _, hU, hV⟩
  · have hle : min k₁ U_t.card ≤ U_t.card := min_le_right _ _
    exact Or.inl ⟨by rw [hU, Finset.card_sdiff_of_subset hu_sub, hu_card]; omega, hV⟩
  · have hle : min k₂ V_t.card ≤ V_t.card := min_le_right _ _
    exact Or.inr ⟨hU, by rw [hV, Finset.card_sdiff_of_subset hv_sub, hv_card]; omega⟩
theorem isGreedyRowBatchMinimizer_one_iff {U V : Type*} (W : U → V → ℝ)
    {U_t : Finset U} (hU : U_t.Nonempty) (V_t : Finset V) (u_batch : Finset U) :
    IsGreedyRowBatchMinimizer W U_t V_t 1 u_batch ↔
      ∃ u, u_batch = {u} ∧ IsGreedyRowMinimizer W U_t V_t u := by
  have hmin : min 1 U_t.card = 1 := min_eq_left hU.card_pos
  constructor
  · rintro ⟨hsub, hcard, hmin_prop⟩; rw [hmin] at hcard
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hcard
    refine ⟨u, rfl, hsub (Finset.mem_singleton_self u), fun i hi ↦ ?_⟩
    by_cases hiu : i = u
    · subst hiu; exact le_rfl
    · exact hmin_prop u (Finset.mem_singleton_self u) i hi (by simpa using hiu)
  · rintro ⟨u, rfl, hu, hmin_prop⟩
    refine ⟨Finset.singleton_subset_iff.mpr hu, by simp [hmin], fun x hx i hi _ ↦ ?_⟩
    rw [Finset.mem_singleton] at hx; subst hx; exact hmin_prop i hi
theorem isGreedyColBatchMinimizer_one_iff {U V : Type*} (W : U → V → ℝ)
    (U_t : Finset U) {V_t : Finset V} (hV : V_t.Nonempty) (v_batch : Finset V) :
    IsGreedyColBatchMinimizer W U_t V_t 1 v_batch ↔
      ∃ v, v_batch = {v} ∧ IsGreedyColMinimizer W U_t V_t v := by
  simpa only [IsGreedyColBatchMinimizer, IsGreedyColMinimizer, IsGreedyRowBatchMinimizer,
    IsGreedyRowMinimizer, activeColSum, activeRowSum] using
    isGreedyRowBatchMinimizer_one_iff (fun j i ↦ W i j) hV U_t v_batch
theorem isBatchGreedyExclusionStep_one_one_iff {p q : ℕ} (W : Fin p → Fin q → ℝ)
    (p_target q_target : ℕ) (U_t : Finset (Fin p)) (V_t : Finset (Fin q))
    (U_next : Finset (Fin p)) (V_next : Finset (Fin q)) :
    IsBatchGreedyExclusionStep W p_target q_target 1 1 U_t V_t U_next V_next ↔
      IsGreedyExclusionStep W p_target q_target U_t V_t U_next V_next := by
  constructor
  · rintro (⟨hp, u_t, hu_batch, hcond, hU, hV⟩ | ⟨hq, v_t, hv_batch, hcond, hU, hV⟩)
    · obtain ⟨u, rfl, hu⟩ :=
        (isGreedyRowBatchMinimizer_one_iff W (Finset.card_pos.mp (by omega)) V_t u_t).mp hu_batch
      refine Or.inl ⟨hp, u, hu, ?_, by simpa [Finset.sdiff_singleton_eq_erase] using hU, hV⟩
      by_cases hV_le : V_t.card ≤ q_target
      · exact Or.inl hV_le
      · rcases hcond with hle | ⟨v_t, hv_batch, hineq⟩
        · exact Or.inl hle
        · obtain ⟨v, rfl, hv⟩ := (isGreedyColBatchMinimizer_one_iff W U_t
            (Finset.card_pos.mp (by omega)) v_t).mp hv_batch
          exact Or.inr ⟨v, hv, by simpa using hineq⟩
    · obtain ⟨v, rfl, hv⟩ :=
        (isGreedyColBatchMinimizer_one_iff W U_t (Finset.card_pos.mp (by omega)) v_t).mp hv_batch
      refine Or.inr ⟨hq, v, hv, ?_, hU, by simpa [Finset.sdiff_singleton_eq_erase] using hV⟩
      by_cases hU_le : U_t.card ≤ p_target
      · exact Or.inl hU_le
      · rcases hcond with hle | ⟨u_t, hu_batch, hineq⟩
        · exact Or.inl hle
        · obtain ⟨u, rfl, hu⟩ := (isGreedyRowBatchMinimizer_one_iff W
            (Finset.card_pos.mp (by omega)) V_t u_t).mp hu_batch
          exact Or.inr ⟨u, hu, by simpa using hineq⟩
  · rintro (⟨hp, u, hu, hcond, hU, hV⟩ | ⟨hq, v, hv, hcond, hU, hV⟩)
    · refine Or.inl ⟨hp, {u}, (isGreedyRowBatchMinimizer_one_iff W
          (Finset.card_pos.mp (by omega)) V_t {u}).mpr ⟨u, rfl, hu⟩,
        ?_, by simpa [Finset.sdiff_singleton_eq_erase] using hU, hV⟩
      rcases hcond with hle | ⟨v, hv, hineq⟩
      · exact Or.inl hle
      · exact Or.inr ⟨{v}, (isGreedyColBatchMinimizer_one_iff W U_t
          ⟨v, hv.mem⟩ {v}).mpr ⟨v, rfl, hv⟩, by simpa using hineq⟩
    · refine Or.inr ⟨hq, {v}, (isGreedyColBatchMinimizer_one_iff W U_t
          (Finset.card_pos.mp (by omega)) {v}).mpr ⟨v, rfl, hv⟩,
        ?_, hU, by simpa [Finset.sdiff_singleton_eq_erase] using hV⟩
      rcases hcond with hle | ⟨u, hu, hineq⟩
      · exact Or.inl hle
      · exact Or.inr ⟨{u}, (isGreedyRowBatchMinimizer_one_iff W
          ⟨u, hu.mem⟩ V_t {u}).mpr ⟨u, rfl, hu⟩, by simpa using hineq⟩


/-! ### Phase 2 Extraction, Stopping Criterion, and Algorithm 2 (`main.tex` L443–535) -/

/-- Empirical binary edge proportion $\gamma_c^{\varepsilon_2}$ (`main.tex` line 445). -/
def binaryEdgeDensity {p q : ℕ} (R : Fin p → Fin q → ℝ) (ε₂ : ℝ)
    (S : Finset (Fin p)) (T : Finset (Fin q)) : ℝ :=
  (∑ i ∈ S, ∑ j ∈ T, if ε₂ < |R i j| then (1 : ℝ) else 0) / ((rectArea S T : ℕ) : ℝ)

/-- Step $t_\star$ maximizes $\mathrm{den}_\lambda$ along a Phase 2 trajectory (`main.tex:527`). -/
def IsPhase2SubgraphMaximizer {p q T : ℕ} (R : Fin p → Fin q → ℝ) (ε₁ lam : ℝ)
    {U_init : Finset (Fin p)} {V_init : Finset (Fin q)}
    (traj : GreedyExclusionTrajectory (fun i j ↦ truncCorr ε₁ (R i j)) U_init V_init 1 1 T)
    (t_star : Fin (T + 1)) : Prop :=
  ∀ t : Fin (T + 1),
    lambdaDensity (fun i j ↦ truncCorr ε₁ (R i j)) lam (traj.U t) (traj.V t) ≤
      lambdaDensity (fun i j ↦ truncCorr ε₁ (R i j)) lam (traj.U t_star) (traj.V t_star)

theorem exists_isPhase2SubgraphMaximizer {p q T : ℕ} (R : Fin p → Fin q → ℝ) (ε₁ lam : ℝ)
    {U_init : Finset (Fin p)} {V_init : Finset (Fin q)}
    (traj : GreedyExclusionTrajectory (fun i j ↦ truncCorr ε₁ (R i j)) U_init V_init 1 1 T) :
    ∃ t_star : Fin (T + 1), IsPhase2SubgraphMaximizer R ε₁ lam traj t_star := by
  obtain ⟨t_star, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (T + 1)))
    (fun t ↦ lambdaDensity (fun i j ↦ truncCorr ε₁ (R i j)) lam (traj.U t) (traj.V t))
    Finset.univ_nonempty
  exact ⟨t_star, fun t ↦ hmax t (Finset.mem_univ t)⟩

/-- Subgraph acceptance criterion $h(U_c, V_c) < \delta$ (`main.tex` L444, 529). -/
def gidsAcceptsSubgraph {p q : ℕ} (R : Fin p → Fin q → ℝ) (ε₂ δ : ℝ)
    (U_c : Finset (Fin p)) (V_c : Finset (Fin q)) : Prop :=
  subgraphSignificanceBound p q U_c.card V_c.card
    (binaryEdgeDensity R ε₂ U_c V_c) (binaryEdgeDensity R ε₂ Finset.univ Finset.univ) < δ
theorem gidsAcceptsSubgraph_iff {p q : ℕ} (R : Fin p → Fin q → ℝ) (ε₂ δ : ℝ)
    (U_c : Finset (Fin p)) (V_c : Finset (Fin q)) : gidsAcceptsSubgraph R ε₂ δ U_c V_c ↔
      let γ_c := binaryEdgeDensity R ε₂ U_c V_c
      let γ_0 := binaryEdgeDensity R ε₂ Finset.univ Finset.univ
      Real.exp (-(U_c.card : ℝ) * (V_c.card : ℝ) * (bernoulliKL γ_c γ_0 -
        Real.log ((p : ℝ) * Real.exp 1 / (U_c.card : ℝ)) / (V_c.card : ℝ) -
        Real.log ((q : ℝ) * Real.exp 1 / (V_c.card : ℝ)) / (U_c.card : ℝ))) < δ := by
  simp only [gidsAcceptsSubgraph, subgraphSignificanceBound_def]
/-- Phase 2 stopping criterion $\delta \le h(U_c, V_c)$ (`main.tex` L444, 529). -/
def gidsStopsAt {p q : ℕ} (R : Fin p → Fin q → ℝ) (ε₂ δ : ℝ)
    (U_c : Finset (Fin p)) (V_c : Finset (Fin q)) : Prop := ¬ gidsAcceptsSubgraph R ε₂ δ U_c V_c
@[simp] theorem gidsStopsAt_iff {p q : ℕ} (R : Fin p → Fin q → ℝ) (ε₂ δ : ℝ)
    (U_c : Finset (Fin p)) (V_c : Finset (Fin q)) :
    gidsStopsAt R ε₂ δ U_c V_c ↔ δ ≤ subgraphSignificanceBound p q U_c.card V_c.card
      (binaryEdgeDensity R ε₂ U_c V_c) (binaryEdgeDensity R ε₂ Finset.univ Finset.univ) := by
  simp [gidsStopsAt, gidsAcceptsSubgraph, not_lt]
/-- Single Phase 2 `(1, 1)` greedy extraction and peeling step (`main.tex` L401–413, 526–528). -/
structure GidsPeelingStep {p q : ℕ} (R : Fin p → Fin q → ℝ) (ε₁ lam : ℝ)
    (U_cur : Finset (Fin p)) (V_cur : Finset (Fin q)) where
  U_cur_nonempty : U_cur.Nonempty
  V_cur_nonempty : V_cur.Nonempty
  /-- Phase 2 `(1, 1)` greedy trajectory from `(U_cur, V_cur)` down to `(1, 1)`. -/
  traj : GreedyExclusionTrajectory (fun i j ↦ truncCorr ε₁ (R i j)) U_cur V_cur 1 1
    ((U_cur.card - 1) + (V_cur.card - 1))
  /-- Step index attaining the maximum $\lambda$-density along `traj`. -/
  t_star : Fin (((U_cur.card - 1) + (V_cur.card - 1)) + 1)
  is_maximizer : IsPhase2SubgraphMaximizer R ε₁ lam traj t_star
section
variable {p q : ℕ} {R : Fin p → Fin q → ℝ} {ε₁ lam : ℝ}
  {U₀ : Finset (Fin p)} {V₀ : Finset (Fin q)}
/-- Extracted row set $\widetilde{U}_{c, t_{\lambda, c}}^\lambda$ of a peeling step. -/
def GidsPeelingStep.U_c (s : GidsPeelingStep R ε₁ lam U₀ V₀) := s.traj.U s.t_star
/-- Extracted column set $\widetilde{V}_{c, t_{\lambda, c}}^\lambda$ of a peeling step. -/
def GidsPeelingStep.V_c (s : GidsPeelingStep R ε₁ lam U₀ V₀) := s.traj.V s.t_star
/-- Remaining row set after peeling `s.U_c`. -/
def GidsPeelingStep.U_next (s : GidsPeelingStep R ε₁ lam U₀ V₀) := U₀ \ s.U_c
/-- Remaining column set after peeling `s.V_c`. -/
def GidsPeelingStep.V_next (s : GidsPeelingStep R ε₁ lam U₀ V₀) := V₀ \ s.V_c
theorem GidsPeelingStep.U_c_subset (s : GidsPeelingStep R ε₁ lam U₀ V₀) : s.U_c ⊆ U₀ :=
  s.traj.subset_init_U s.t_star
theorem GidsPeelingStep.V_c_subset (s : GidsPeelingStep R ε₁ lam U₀ V₀) : s.V_c ⊆ V₀ :=
  s.traj.subset_init_V s.t_star
theorem GidsPeelingStep.U_next_card_lt (s : GidsPeelingStep R ε₁ lam U₀ V₀) :
    s.U_next.card < U₀.card := by
  rw [GidsPeelingStep.U_next, Finset.card_sdiff_of_subset s.U_c_subset]
  exact Nat.sub_lt s.U_cur_nonempty.card_pos (s.traj.card_U_ge s.U_cur_nonempty.card_pos s.t_star)
end
theorem exists_gidsPeelingStep {p q : ℕ} (R : Fin p → Fin q → ℝ) (ε₁ lam : ℝ)
    {U_cur : Finset (Fin p)} {V_cur : Finset (Fin q)} (hU : U_cur.Nonempty) (hV : V_cur.Nonempty) :
    Nonempty (GidsPeelingStep R ε₁ lam U_cur V_cur) := by
  obtain ⟨traj⟩ := exists_greedyExclusionTrajectory (fun i j ↦ truncCorr ε₁ (R i j))
    U_cur V_cur 1 1 ((U_cur.card - 1) + (V_cur.card - 1)) hU.card_pos hV.card_pos rfl
  obtain ⟨t_star, ht⟩ := exists_isPhase2SubgraphMaximizer R ε₁ lam traj
  exact ⟨⟨hU, hV, traj, t_star, ht⟩⟩
/-- Iterative Phase 2 GIDS peeling sequence extracting $C$ subgraphs (`main.tex` L524–530). -/
structure GidsPeelingSequence {p q : ℕ} (R : Fin p → Fin q → ℝ) (ε₁ ε₂ lam δ : ℝ)
    (U_phase1 : Finset (Fin p)) (V_phase1 : Finset (Fin q)) (C : ℕ) where
  /-- Remaining active row sets before each peeling round. -/
  U_rem : Fin (C + 1) → Finset (Fin p)
  /-- Remaining active column sets before each peeling round. -/
  V_rem : Fin (C + 1) → Finset (Fin q)
  init_U : U_rem 0 = U_phase1
  init_V : V_rem 0 = V_phase1
  /-- Peeling step executed in round `c`. -/
  step : ∀ c : Fin C, GidsPeelingStep R ε₁ lam (U_rem c.castSucc) (V_rem c.castSucc)
  peel_U : ∀ c : Fin C, U_rem c.succ = (step c).U_next
  peel_V : ∀ c : Fin C, V_rem c.succ = (step c).V_next
  accepted : ∀ c : Fin C, gidsAcceptsSubgraph R ε₂ δ (step c).U_c (step c).V_c
  terminated : U_rem (Fin.last C) = ∅ ∨ V_rem (Fin.last C) = ∅ ∨
    ∃ cand : GidsPeelingStep R ε₁ lam (U_rem (Fin.last C)) (V_rem (Fin.last C)),
      gidsStopsAt R ε₂ δ cand.U_c cand.V_c
private theorem antitone_of_step_subset {α : Type*} {C : ℕ} {f : Fin (C + 1) → Finset α}
    (hstep : ∀ i : Fin C, f i.succ ⊆ f i.castSucc) : Antitone f := by
  refine antitone_iff_forall_lt.mpr fun a b hab ↦ ?_
  induction b using Fin.induction with
  | zero => exact (Nat.not_lt_zero a.1 hab).elim
  | succ i ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hab with hlt | heq
    · exact (hstep i).trans (ih hlt)
    · have ha : a = i.castSucc := Fin.ext heq; exact ha ▸ hstep i
/-- Calibrated edges $\{(i, j) \in U_c \times V_c : |R_{ij}| > \varepsilon^\star\}$ (L452). -/
def gidsCalibratedEdges {p q : ℕ} (R : Fin p → Fin q → ℝ) (ε_star : ℝ)
    (U_c : Finset (Fin p)) (V_c : Finset (Fin q)) : Finset (Fin p × Fin q) :=
  (U_c ×ˢ V_c).filter (fun ij ↦ ε_star < |R ij.1 ij.2|)
@[simp] theorem mem_gidsCalibratedEdges {p q : ℕ} (R : Fin p → Fin q → ℝ) (ε_star : ℝ)
    (U_c : Finset (Fin p)) (V_c : Finset (Fin q)) (ij : Fin p × Fin q) :
    ij ∈ gidsCalibratedEdges R ε_star U_c V_c ↔
      ij.1 ∈ U_c ∧ ij.2 ∈ V_c ∧ ε_star < |R ij.1 ij.2| := by simp [gidsCalibratedEdges, and_assoc]
/-- Final GIDS edge submodel $\widehat{\mathcal{M}} = \bigcup_{c=1}^C \widehat{E}_c$ (L452). -/
def gidsFinalSubmodel {p q C : ℕ} (R : Fin p → Fin q → ℝ) (ε_star : ℝ)
    (U_c : Fin C → Finset (Fin p)) (V_c : Fin C → Finset (Fin q)) : Finset (Fin p × Fin q) :=
  Finset.univ.biUnion (fun c ↦ gidsCalibratedEdges R ε_star (U_c c) (V_c c))
@[simp] theorem mem_gidsFinalSubmodel {p q C : ℕ} (R : Fin p → Fin q → ℝ) (ε_star : ℝ)
    (U_c : Fin C → Finset (Fin p)) (V_c : Fin C → Finset (Fin q)) (ij : Fin p × Fin q) :
    ij ∈ gidsFinalSubmodel R ε_star U_c V_c ↔
      ∃ c : Fin C, ij ∈ gidsCalibratedEdges R ε_star (U_c c) (V_c c) := by simp [gidsFinalSubmodel]
section
variable {p q C : ℕ} {R : Fin p → Fin q → ℝ} {ε₁ ε₂ lam δ : ℝ}
  {U₁ : Finset (Fin p)} {V₁ : Finset (Fin q)}
/-- Extracted row set $\widehat{U}_c^\lambda$ of the $c$-th subgraph in `seq`. -/
def GidsPeelingSequence.U_c (seq : GidsPeelingSequence R ε₁ ε₂ lam δ U₁ V₁ C) (c : Fin C) :=
  (seq.step c).U_c
/-- Extracted column set $\widehat{V}_c^\lambda$ of the $c$-th subgraph in `seq`. -/
def GidsPeelingSequence.V_c (seq : GidsPeelingSequence R ε₁ ε₂ lam δ U₁ V₁ C) (c : Fin C) :=
  (seq.step c).V_c
theorem GidsPeelingSequence.antitone_U_rem (seq : GidsPeelingSequence R ε₁ ε₂ lam δ U₁ V₁ C) :
    Antitone seq.U_rem :=
  antitone_of_step_subset fun i ↦ by rw [seq.peel_U i]; exact Finset.sdiff_subset
theorem GidsPeelingSequence.antitone_V_rem (seq : GidsPeelingSequence R ε₁ ε₂ lam δ U₁ V₁ C) :
    Antitone seq.V_rem :=
  antitone_of_step_subset fun i ↦ by rw [seq.peel_V i]; exact Finset.sdiff_subset
/-- Extracted `QuasiBicliqueSubgraph` family $\widehat{B}_c$ (`main.tex` L452). -/
def GidsPeelingSequence.toSubgraphs (seq : GidsPeelingSequence R ε₁ ε₂ lam δ U₁ V₁ C)
    (ε_star : ℝ) : Fin C → QuasiBicliqueSubgraph (Fin p) (Fin q) := fun c ↦
  { U_c := seq.U_c c, V_c := seq.V_c c, E_c := gidsCalibratedEdges R ε_star (seq.U_c c) (seq.V_c c)
    edges_subset := Finset.filter_subset _ _ }
theorem gidsFinalSubmodel_eq_trueSubmodel (seq : GidsPeelingSequence R ε₁ ε₂ lam δ U₁ V₁ C)
    (ε_star : ℝ) :
    gidsFinalSubmodel R ε_star seq.U_c seq.V_c = trueSubmodel (seq.toSubgraphs ε_star) := by
  ext ij; simp only [mem_gidsFinalSubmodel, mem_trueSubmodel]; rfl
theorem GidsPeelingSequence.pairwiseDisjoint_sets
    (seq : GidsPeelingSequence R ε₁ ε₂ lam δ U₁ V₁ C) : Pairwise (fun c₁ c₂ ↦
      Disjoint (seq.U_c c₁) (seq.U_c c₂) ∧ Disjoint (seq.V_c c₁) (seq.V_c c₂)) := by
  have hlt : ∀ c₁ c₂ : Fin C, c₁ < c₂ → Disjoint (seq.U_c c₁) (seq.U_c c₂) ∧
      Disjoint (seq.V_c c₁) (seq.V_c c₂) := fun c₁ c₂ h12 ↦ by
    have hle : c₁.succ ≤ c₂.castSucc := Fin.le_iff_val_le_val.mpr h12
    have hU : Disjoint (seq.U_c c₁) (seq.U_rem c₁.succ) := by
      rw [seq.peel_U c₁]; exact disjoint_sdiff_self_right
    have hV : Disjoint (seq.V_c c₁) (seq.V_rem c₁.succ) := by
      rw [seq.peel_V c₁]; exact disjoint_sdiff_self_right
    exact ⟨hU.mono_right ((seq.step c₂).U_c_subset.trans (seq.antitone_U_rem hle)),
      hV.mono_right ((seq.step c₂).V_c_subset.trans (seq.antitone_V_rem hle))⟩
  intro c₁ c₂ hne; rcases lt_or_gt_of_ne hne with h12 | h21
  · exact hlt c₁ c₂ h12
  · exact ⟨(hlt c₂ c₁ h21).1.symm, (hlt c₂ c₁ h21).2.symm⟩
theorem GidsPeelingSequence.pairwiseDisjoint (seq : GidsPeelingSequence R ε₁ ε₂ lam δ U₁ V₁ C)
    (ε_star : ℝ) : PairwiseDisjointSubgraphs (seq.toSubgraphs ε_star) :=
  (pairwiseDisjointSubgraphs_iff _).mpr seq.pairwiseDisjoint_sets
end
theorem exists_gidsPeelingSequence {p q : ℕ} (R : Fin p → Fin q → ℝ)
    (ε₁ ε₂ lam δ : ℝ) (U_phase1 : Finset (Fin p)) (V_phase1 : Finset (Fin q)) :
    ∃ C : ℕ, Nonempty (GidsPeelingSequence R ε₁ ε₂ lam δ U_phase1 V_phase1 C) := by
  suffices h : ∀ n (U₀ : Finset (Fin p)) (V₀ : Finset (Fin q)), U₀.card ≤ n →
      ∃ C : ℕ, Nonempty (GidsPeelingSequence R ε₁ ε₂ lam δ U₀ V₀ C) from
    h U_phase1.card U_phase1 V_phase1 le_rfl
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro U₀ V₀ hn
    have mk0 : (U₀ = ∅ ∨ V₀ = ∅ ∨ ∃ cand : GidsPeelingStep R ε₁ lam U₀ V₀,
        gidsStopsAt R ε₂ δ cand.U_c cand.V_c) →
        ∃ C : ℕ, Nonempty (GidsPeelingSequence R ε₁ ε₂ lam δ U₀ V₀ C) := fun ht ↦
      ⟨0, ⟨⟨fun _ ↦ U₀, fun _ ↦ V₀, rfl, rfl, fun c ↦ c.elim0, fun c ↦ c.elim0,
        fun c ↦ c.elim0, fun c ↦ c.elim0, ht⟩⟩⟩
    by_cases hU : U₀.Nonempty; swap
    · exact mk0 (Or.inl (Finset.not_nonempty_iff_eq_empty.mp hU))
    by_cases hV : V₀.Nonempty; swap
    · exact mk0 (Or.inr (Or.inl (Finset.not_nonempty_iff_eq_empty.mp hV)))
    obtain ⟨s₀⟩ := exists_gidsPeelingStep R ε₁ lam hU hV
    by_cases hstop : gidsStopsAt R ε₂ δ s₀.U_c s₀.V_c
    · exact mk0 (Or.inr (Or.inr ⟨s₀, hstop⟩))
    have hacc : gidsAcceptsSubgraph R ε₂ δ s₀.U_c s₀.V_c := by simpa [gidsStopsAt] using hstop
    obtain ⟨C', ⟨seq'⟩⟩ :=
      ih s₀.U_next.card (s₀.U_next_card_lt.trans_le hn) s₀.U_next s₀.V_next le_rfl
    let U_r : Fin (C' + 2) → Finset (Fin p) := fun i ↦ match i with
      | ⟨0, _⟩ => U₀ | ⟨k + 1, hk⟩ => seq'.U_rem ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    let V_r : Fin (C' + 2) → Finset (Fin q) := fun i ↦ match i with
      | ⟨0, _⟩ => V₀ | ⟨k + 1, hk⟩ => seq'.V_rem ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    refine ⟨C' + 1, ⟨⟨U_r, V_r, rfl, rfl,
      fun c ↦ match c with | ⟨0, _⟩ => s₀ | ⟨k + 1, hk⟩ => seq'.step ⟨k, by omega⟩,
      fun c ↦ match c with | ⟨0, _⟩ => seq'.init_U | ⟨k + 1, hk⟩ => seq'.peel_U ⟨k, by omega⟩,
      fun c ↦ match c with | ⟨0, _⟩ => seq'.init_V | ⟨k + 1, hk⟩ => seq'.peel_V ⟨k, by omega⟩,
      fun c ↦ match c with | ⟨0, _⟩ => hacc | ⟨k + 1, hk⟩ => seq'.accepted ⟨k, by omega⟩,
      seq'.terminated⟩⟩⟩
/-- Empirical proportion of thresholded edges on a pair set $E \subseteq [p] \times [q]$. -/
def pairSetEdgeDensity {p q : ℕ} (R : Fin p → Fin q → ℝ) (ε : ℝ) (E : Finset (Fin p × Fin q)) : ℝ :=
  (∑ ij ∈ E, if ε < |R ij.1 ij.2| then (1 : ℝ) else 0) / (E.card : ℝ)
section
variable {p q : ℕ} (R : Fin p → Fin q → ℝ)
/-- Block-Bernoulli KL divergence (`main.tex` L449–451, 1179–1181). -/
def gidsBlockKL {C : ℕ} (B : Fin C → QuasiBicliqueSubgraph (Fin p) (Fin q)) (ε : ℝ) : ℝ :=
  blockBernoulliKL B (pairSetEdgeDensity R ε (subgraphBlocks B))
    (pairSetEdgeDensity R ε (subgraphBlocks B)ᶜ) (binaryEdgeDensity R ε Finset.univ Finset.univ)
/-- Normalized block-Bernoulli KL divergence (`main.tex` L450, 1177–1184). -/
def gidsNormalizedBlockKL {C : ℕ} (B : Fin C → QuasiBicliqueSubgraph (Fin p) (Fin q)) (ε : ℝ) : ℝ :=
  normalizedBlockBernoulliKL B (pairSetEdgeDensity R ε (subgraphBlocks B))
    (pairSetEdgeDensity R ε (subgraphBlocks B)ᶜ) (binaryEdgeDensity R ε Finset.univ Finset.univ)
variable (C : ℝ → ℕ) (B : ∀ lam, Fin (C lam) → QuasiBicliqueSubgraph (Fin p) (Fin q))
/-- Optimal $\lambda^\star \in \bm{\lambda}$ maximizing $\max_{\varepsilon \in \bm{\varepsilon}}
D_{\mathrm{KL}}(P_{\lambda, \varepsilon} \| Q_\varepsilon)$ (`\label{eq:normKL}`, L449–451, 531). -/
def IsOptimalLambdaSelection (lam_grid eps_grid : Finset ℝ) (hε : eps_grid.Nonempty)
    (lam_star : ℝ) : Prop := lam_star ∈ lam_grid ∧ ∀ lam ∈ lam_grid,
  eps_grid.sup' hε (gidsBlockKL R (B lam)) ≤ eps_grid.sup' hε (gidsBlockKL R (B lam_star))
/-- Normalized KL variant of `IsOptimalLambdaSelection` (`main.tex` L1177). -/
def IsOptimalNormalizedLambdaSelection (lam_grid eps_grid : Finset ℝ) (hε : eps_grid.Nonempty)
    (lam_star : ℝ) : Prop := lam_star ∈ lam_grid ∧ ∀ lam ∈ lam_grid,
  eps_grid.sup' hε (gidsNormalizedBlockKL R (B lam)) ≤
    eps_grid.sup' hε (gidsNormalizedBlockKL R (B lam_star))
theorem exists_isOptimalLambdaSelection {lam_grid eps_grid : Finset ℝ}
    (hlam : lam_grid.Nonempty) (hε : eps_grid.Nonempty) :
    ∃ lam_star, IsOptimalLambdaSelection R C B lam_grid eps_grid hε lam_star :=
  lam_grid.exists_max_image (fun lam ↦ eps_grid.sup' hε (gidsBlockKL R (B lam))) hlam
theorem exists_isOptimalNormalizedLambdaSelection {lam_grid eps_grid : Finset ℝ}
    (hlam : lam_grid.Nonempty) (hε : eps_grid.Nonempty) :
    ∃ lam_star, IsOptimalNormalizedLambdaSelection R C B lam_grid eps_grid hε lam_star :=
  lam_grid.exists_max_image (fun lam ↦ eps_grid.sup' hε (gidsNormalizedBlockKL R (B lam))) hlam
end
/-- Non-vacuity witness for `GidsPeelingSequence` (`C = 1`, $\delta = 1/2$, $32 \times 32$). -/
theorem GidsPeelingSequence.nonvacuous : ∃ (p q C : ℕ) (R : Fin p → Fin q → ℝ)
    (ε₁ ε₂ lam δ : ℝ) (U₁ : Finset (Fin p)) (V₁ : Finset (Fin q))
    (seq : GidsPeelingSequence R ε₁ ε₂ lam δ U₁ V₁ C), 0 < C ∧
      PairwiseDisjointSubgraphs (seq.toSubgraphs ε₂) := by
  let U₀ : Finset (Fin 32) := {0, 1}
  let R : Fin 32 → Fin 32 → ℝ := fun i j ↦ if i ∈ U₀ ∧ j ∈ U₀ then 1 else 0
  have hU2 : U₀.card = 2 := by decide
  let traj := canonicalGreedyTrajectory (fun i j ↦ truncCorr (1 / 2) (R i j)) U₀ U₀ 1 1
    ((U₀.card - 1) + (U₀.card - 1)) (by decide) (by decide) rfl
  have hmax : IsPhase2SubgraphMaximizer R (1 / 2) 0 traj 0 := fun t ↦ by
    simp only [lambdaDensity_zero, rectWeight_def, traj.init_U, traj.init_V]
    exact (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum_of_subset_of_nonneg (traj.subset_init_V t)
      fun _ _ _ ↦ truncCorr_nonneg _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (traj.subset_init_U t) fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ truncCorr_nonneg _ _)
  let s₀ : GidsPeelingStep R (1 / 2) 0 U₀ U₀ := ⟨by decide, by decide, traj, 0, hmax⟩
  have hacc : gidsAcceptsSubgraph R (1 / 2) (1 / 2) s₀.U_c s₀.V_c := by
    rw [show s₀.U_c = U₀ from traj.init_U, show s₀.V_c = U₀ from traj.init_V,
      gidsAcceptsSubgraph_iff]; dsimp only
    have hγc : binaryEdgeDensity R (1 / 2) U₀ U₀ = 1 := by
      have h1 : ∀ i ∈ U₀, ∀ j ∈ U₀, (if (1 / 2 : ℝ) < |R i j| then (1 : ℝ) else 0) = 1 :=
        fun i hi j hj ↦ by simp [R, hi, hj]; norm_num
      rw [binaryEdgeDensity, Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl (h1 i hi),
        rectArea_def]; simp [hU2]; norm_num
    have hγ₀ : binaryEdgeDensity R (1 / 2) Finset.univ Finset.univ = 1 / 256 := by
      have hsum : (∑ i : Fin 32, ∑ j : Fin 32, if (1 / 2 : ℝ) < |R i j| then (1 : ℝ) else 0) =
          ∑ i ∈ U₀, ∑ j ∈ U₀, (1 : ℝ) := by
        rw [← Finset.sum_subset (Finset.subset_univ U₀)
          fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [R, hi]]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [← Finset.sum_subset (Finset.subset_univ U₀) fun j _ hj ↦ by simp [R, hj]]
        exact Finset.sum_congr rfl fun j hj ↦ by simp [R, hi, hj]; norm_num
      rw [binaryEdgeDensity, hsum, rectArea_def,
        show (Finset.univ : Finset (Fin 32)).card = 32 by decide]; simp [hU2]; norm_num
    have hlog16 : 2 ≤ Real.log 16 := (Real.le_log_iff_exp_le (by norm_num)).mpr (by
      have h12 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2))⁻¹ := by
        rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      have hm := mul_le_mul_of_nonneg_left h12 (Real.exp_pos (1 / 2)).le
      rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at hm
      rw [show (2 : ℝ) = (4 : ℕ) * (1 / 2 : ℝ) by norm_num, Real.exp_nat_mul]
      exact (pow_le_pow_left₀ (Real.exp_pos _).le (show Real.exp (1 / 2) ≤ 2 by linarith) 4).trans
        (by norm_num))
    rw [hγc, hγ₀, hU2, bernoulliKL_def]
    simp only [one_mul, sub_self, zero_mul, add_zero]; push_cast
    rw [show (1 : ℝ) / (1 / 256 : ℝ) = 16 ^ (2 : ℕ) by norm_num, Real.log_pow,
      show (32 : ℝ) * Real.exp 1 / 2 = 16 * Real.exp 1 by ring,
      Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
    calc Real.exp (-2 * 2 *
          ((2 : ℕ) * Real.log 16 - (Real.log 16 + 1) / 2 - (Real.log 16 + 1) / 2))
        < Real.exp (-1) := Real.exp_lt_exp.mpr (by push_cast; linarith)
      _ ≤ 1 / 2 := by
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hpeel : s₀.U_next = ∅ := by
    change U₀ \ s₀.U_c = ∅; rw [show s₀.U_c = U₀ from traj.init_U]; simp
  let seq : GidsPeelingSequence R (1 / 2) (1 / 2) 0 (1 / 2) U₀ U₀ 1 :=
    { U_rem := fun i ↦ match i.1 with | 0 => U₀ | _ => ∅
      V_rem := fun i ↦ match i.1 with | 0 => U₀ | _ => ∅
      init_U := rfl, init_V := rfl, step := fun c ↦ match c with | ⟨0, _⟩ => s₀
      peel_U := fun c ↦ match c with | ⟨0, _⟩ => hpeel.symm
      peel_V := fun c ↦ match c with | ⟨0, _⟩ => hpeel.symm
      accepted := fun c ↦ match c with | ⟨0, _⟩ => hacc, terminated := Or.inl rfl }
  exact ⟨32, 32, 1, R, 1 / 2, 1 / 2, 0, 1 / 2, U₀, U₀, seq, by omega, seq.pairwiseDisjoint (1 / 2)⟩
end
end Papers.arxiv_2606_03018
