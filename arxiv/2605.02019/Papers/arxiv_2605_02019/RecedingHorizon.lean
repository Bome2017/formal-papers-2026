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

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Receding-Horizon Improvement and Algorithm 4

Formalizes the receding-horizon sliding-window subproblem, candidate trajectory splicing, exact
candidate cost decomposition, and Algorithm 4 acceptance loop with feasibility preservation and
monotone cost descent from Hellander and Axehill (`arXiv:2605.02019`).

## Main declarations

- `windowProblem`, `IsWindowFeasible`: sliding-window MAMP subproblem on `[0, T_star]` (equivalently
  shifted to `[t_curr, t_curr + T_star]`) with boundary states `(x̄ i t_curr, x̄ i (t_curr + T))`,
  and `nominal_window_isWindowFeasible`.
- `spliceCtrl`, `spliceState`, `spliceState_isPiecewiseC1On`, `splice_isSimArrivalFeasible`:
  3-piece candidate splicing on `[0, t_f - (T - T_star)]` with tail shift `t + (T - T_star)`,
  preserving `TauCeti.IsPiecewiseC1On`, `Dynamics.IsPiecewiseAdmissibleProcess`, and
  `MampProblem.IsSimArrivalFeasible`.
- `splice_totalCost_eq_split`, `splice_totalCost_eq`, `splice_totalCost_le`: exact piecewise
  additive decomposition of `MampProblem.totalCost` and sufficient condition for cost improvement.
- `RhIterate`, `spliceIterate`, `alg4Step`, `alg4Seq`, `alg4Seq_isSimArrivalFeasible`,
  `alg4Seq_cost_antitone`: Algorithm 4 iterate sequence preserving simultaneous-arrival feasibility
  and monotonically non-increasing total cost.
- `brokenSourceTailCtrl`, `corridorQuartic_feasible`, `corridorQuartic_repaired_splice_feasible`,
  `corridorQuartic_brokenSourceTailCtrl_not_feasible`: non-degenerate `twoAgentCorridorProblem`
  benchmark and formal counterexample showing that the literal `t - ΔT` tail shift misses the
  terminal state.

## Source correspondence

Section IV.B and Algorithm 4 (`improvement.tex`, lines 92–146):
- Sliding-window OCP (`improvement.tex:94–96`): `windowProblem`, `IsWindowFeasible`,
  `isWindowFeasible_iff_shifted`, `nominal_window_isWindowFeasible`.
- Candidate trajectory splicing (`improvement.tex:100–109`): `spliceCtrl`, `spliceState`,
  `splice_isSimArrivalFeasible`, `splice_totalCost_eq`, `splice_totalCost_le`.
- Acceptance rule and monotone cost descent (`improvement.tex:111–138`): `alg4Step`, `alg4Seq`,
  `alg4Seq_isSimArrivalFeasible`, `alg4Seq_cost_antitone`.

## Formalization Notes

In `improvement.tex` (line 105, unnumbered candidate control
equation), the tail piece for `t ∈ (kδ + T_k^*, t_f - ΔT]` with `ΔT = T - T_k^*` is written as
`\bar{u}_i^{(k)}(t - ΔT)`. As explained in the accompanying prose (line 109), this tail replays
the nominal trajectory over `[kδ + T, t_f]` displaced earlier by `ΔT`, which requires evaluating
at `t + ΔT` (mapping `t = kδ + T_k^*` to `kδ + T` and `t = t_f - ΔT` to `t_f`). Using `t - ΔT`
instead replays an earlier segment when `ΔT ≠ 0` and fails to satisfy the terminal constraint at
`t_{\text{cand}, f}`; this is formalized in `corridorQuartic_brokenSourceTailCtrl_not_feasible`.
-/

@[expose] public section

namespace Papers.arxiv_2605_02019

open MeasureTheory Set
open scoped Topology

/-! ### Sliding-window subproblem and time-shift invariance -/

section WindowProblem

variable {K : ℕ}

/-- Sliding-window MAMP subproblem starting from `x_bar · t_curr` and targeting
`x_bar · (t_curr + T)` with the same workspace, obstacles, dynamics, and running costs as `P`. -/
def windowProblem (P : MampProblem K)
    (x_bar : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (t_curr T : ℝ) : MampProblem K where
  workspace := P.workspace
  obstacle := P.obstacle
  obstacle_subset := P.obstacle_subset
  stateDim := P.stateDim
  controlDim := P.controlDim
  agent := P.agent
  initState i := x_bar i t_curr
  goalState i := x_bar i (t_curr + T)

lemma windowProblem_def (P : MampProblem K)
    (x_bar : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i))) (t_curr T : ℝ) :
    windowProblem P x_bar t_curr T =
      { workspace := P.workspace
        obstacle := P.obstacle
        obstacle_subset := P.obstacle_subset
        stateDim := P.stateDim
        controlDim := P.controlDim
        agent := P.agent
        initState := fun i ↦ x_bar i t_curr
        goalState := fun i ↦ x_bar i (t_curr + T) } := rfl

@[simp, grind =]
lemma windowProblem_workspace (P : MampProblem K)
    (x_bar : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i))) (t_curr T : ℝ) :
    (windowProblem P x_bar t_curr T).workspace = P.workspace := rfl

@[simp, grind =]
lemma windowProblem_obstacle (P : MampProblem K)
    (x_bar : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i))) (t_curr T : ℝ) :
    (windowProblem P x_bar t_curr T).obstacle = P.obstacle := rfl

@[simp, grind =]
lemma windowProblem_stateDim (P : MampProblem K)
    (x_bar : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i))) (t_curr T : ℝ) :
    (windowProblem P x_bar t_curr T).stateDim = P.stateDim := rfl

@[simp, grind =]
lemma windowProblem_controlDim (P : MampProblem K)
    (x_bar : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i))) (t_curr T : ℝ) :
    (windowProblem P x_bar t_curr T).controlDim = P.controlDim := rfl

@[simp, grind =]
lemma windowProblem_agent (P : MampProblem K)
    (x_bar : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i))) (t_curr T : ℝ) :
    (windowProblem P x_bar t_curr T).agent = P.agent := rfl

@[simp, grind =]
lemma windowProblem_initState (P : MampProblem K)
    (x_bar : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i))) (t_curr T : ℝ)
    (i : Fin K) :
    (windowProblem P x_bar t_curr T).initState i = x_bar i t_curr := rfl

@[simp, grind =]
lemma windowProblem_goalState (P : MampProblem K)
    (x_bar : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i))) (t_curr T : ℝ)
    (i : Fin K) :
    (windowProblem P x_bar t_curr T).goalState i = x_bar i (t_curr + T) := rfl

@[simp, grind =]
lemma windowProblem_freeSpace (P : MampProblem K)
    (x_bar : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i))) (t_curr T : ℝ)
    (i : Fin K) :
    (windowProblem P x_bar t_curr T).freeSpace i = P.freeSpace i := rfl

@[simp, grind =]
lemma windowProblem_totalCost (P : MampProblem K)
    (x_bar : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (t_curr T a b : ℝ)
    (x_star : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u_star : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))) :
    (windowProblem P x_bar t_curr T).totalCost a b x_star u_star =
      P.totalCost a b x_star u_star := rfl

/-- Joint feasibility of a window trajectory `(x_star, u_star)` on `[0, T_star]` for the
sliding-window subproblem `windowProblem P x_bar t_curr T`. -/
def IsWindowFeasible (P : MampProblem K)
    (x_bar : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (t_curr T T_star : ℝ)
    (x_star : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u_star : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))) : Prop :=
  (windowProblem P x_bar t_curr T).IsSimArrivalFeasible 0 T_star x_star u_star

lemma isWindowFeasible_def (P : MampProblem K)
    (x_bar : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (t_curr T T_star : ℝ)
    (x_star : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u_star : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))) :
    IsWindowFeasible P x_bar t_curr T T_star x_star u_star =
      (windowProblem P x_bar t_curr T).IsSimArrivalFeasible 0 T_star x_star u_star := rfl

@[simp, grind =]
lemma isWindowFeasible_iff (P : MampProblem K)
    (x_bar : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (t_curr T T_star : ℝ)
    (x_star : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u_star : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))) :
    IsWindowFeasible P x_bar t_curr T T_star x_star u_star ↔
      (windowProblem P x_bar t_curr T).IsSimArrivalFeasible 0 T_star x_star u_star := Iff.rfl

private lemma windowProblem_isSimArrivalFeasible_iff (P : MampProblem K)
    (x_bar : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (t_curr T a b : ℝ)
    (x_star : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u_star : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))) :
    (windowProblem P x_bar t_curr T).IsSimArrivalFeasible a b x_star u_star ↔
      a ≤ b ∧
        (∀ i : Fin K,
          a ≤ b ∧
          Dynamics.IsPiecewiseAdmissibleProcess (fun _ ↦ (P.agent i).f)
            (fun _ ↦ (P.agent i).runningCost) (P.agent i).controlSet a b
            (x_bar i t_curr) (x_star i) (u_star i) ∧
          x_star i b = x_bar i (t_curr + T) ∧
          ∀ t ∈ Icc a b, x_star i t ∈ P.freeSpace i) ∧
        P.IsPairwiseCollisionFree a b x_star := by
  refine (MampProblem.isSimArrivalFeasible_iff (windowProblem P x_bar t_curr T) a b
    x_star u_star).trans ?_
  dsimp only [windowProblem]
  simp only [MampProblem.isAgentTrajFeasible_iff, MampProblem.isPairwiseCollisionFree_iff]
  have hfree : ∀ (i : Fin K) (q : EuclideanSpace ℝ (Fin (P.stateDim i))),
      q ∈ ({ workspace := P.workspace
             obstacle := P.obstacle
             obstacle_subset := P.obstacle_subset
             stateDim := P.stateDim
             controlDim := P.controlDim
             agent := P.agent
             initState := fun i ↦ x_bar i t_curr
             goalState := fun i ↦ x_bar i (t_curr + T) } : MampProblem K).freeSpace i ↔
        q ∈ P.freeSpace i := fun _ _ ↦ by simp only [MampProblem.mem_freeSpace_iff]
  simp_rw [hfree]

lemma isWindowFeasible_iff_parts (P : MampProblem K)
    (x_bar : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (t_curr T T_star : ℝ)
    (x_star : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u_star : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))) :
    IsWindowFeasible P x_bar t_curr T T_star x_star u_star ↔
      0 ≤ T_star ∧
        (∀ i : Fin K,
          0 ≤ T_star ∧
          Dynamics.IsPiecewiseAdmissibleProcess (fun _ ↦ (P.agent i).f)
            (fun _ ↦ (P.agent i).runningCost) (P.agent i).controlSet 0 T_star
            (x_bar i t_curr) (x_star i) (u_star i) ∧
          x_star i T_star = x_bar i (t_curr + T) ∧
          ∀ t ∈ Icc 0 T_star, x_star i t ∈ P.freeSpace i) ∧
        P.IsPairwiseCollisionFree 0 T_star x_star :=
  windowProblem_isSimArrivalFeasible_iff P x_bar t_curr T 0 T_star x_star u_star

private lemma isPiecewiseAdmissibleProcess_shift_iff {H U : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → U → H} {L : H → U → ℝ} {Ω : Set U}
    {a b c : ℝ} {x₀ : H} {x : ℝ → H} {u : ℝ → U} :
    Dynamics.IsPiecewiseAdmissibleProcess (fun _ ↦ f) (fun _ ↦ L) Ω a b x₀ x u ↔
      Dynamics.IsPiecewiseAdmissibleProcess (fun _ ↦ f) (fun _ ↦ L) Ω (a + c) (b + c) x₀
        (fun t ↦ x (t - c)) (fun t ↦ u (t - c)) := by
  classical
  simp only [Dynamics.isPiecewiseAdmissibleProcess_iff]
  have hcont : ContinuousOn x (Icc a b) ↔
      ContinuousOn (fun t ↦ x (t - c)) (Icc (a + c) (b + c)) := by
    constructor
    · intro hx
      exact hx.comp (continuous_id.sub continuous_const).continuousOn
        fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · intro hxc
      have hx' : ContinuousOn (fun s ↦ x (s + c - c)) (Icc a b) :=
        hxc.comp (continuous_id.add continuous_const).continuousOn
          fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
      exact hx'.congr fun s _ ↦ by simp [add_sub_cancel_right]
  have hu : (∀ t ∈ Icc a b, u t ∈ Ω) ↔
      (∀ t ∈ Icc (a + c) (b + c), u (t - c) ∈ Ω) := by
    constructor
    · intro h t ht; exact h (t - c) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · intro h s hs
      simpa [add_sub_cancel_right] using h (s + c) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hint_f : IntervalIntegrable (fun t ↦ f (x t) (u t)) volume a b ↔
      IntervalIntegrable (fun t ↦ f (x (t - c)) (u (t - c))) volume (a + c) (b + c) :=
    (IntervalIntegrable.comp_sub_right_iff (c := c) (eNorm_lt_top.ne)).symm
  have hint_L : IntervalIntegrable (fun t ↦ L (x t) (u t)) volume a b ↔
      IntervalIntegrable (fun t ↦ L (x (t - c)) (u (t - c))) volume (a + c) (b + c) :=
    (IntervalIntegrable.comp_sub_right_iff (c := c) (eNorm_lt_top.ne)).symm
  have hderiv : (∃ F : Finset ℝ, ∀ t ∈ Ioo a b \ (F : Set ℝ),
        HasDerivAt x (f (x t) (u t)) t) ↔
      (∃ F : Finset ℝ, ∀ t ∈ Ioo (a + c) (b + c) \ (F : Set ℝ),
        HasDerivAt (fun s ↦ x (s - c)) (f (x (t - c)) (u (t - c))) t) := by
    constructor
    · rintro ⟨F, hF⟩
      refine ⟨F.image (· + c), fun t ht ↦ ?_⟩
      have hs : t - c ∈ Ioo a b \ (F : Set ℝ) := ⟨⟨by linarith [ht.1.1], by linarith [ht.1.2]⟩,
        fun hmem ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨t - c, hmem, by ring⟩))⟩
      exact (hF (t - c) hs).comp_sub_const t c
    · rintro ⟨F, hF⟩
      refine ⟨F.image (· - c), fun s hs ↦ ?_⟩
      have ht : s + c ∈ Ioo (a + c) (b + c) \ (F : Set ℝ) :=
        ⟨⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩,
          fun hmem ↦ hs.2 (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨s + c, hmem, by ring⟩))⟩
      simpa only [add_sub_cancel_right] using (hF (s + c) ht).comp_add_const s c
  simp only [add_sub_cancel_right, hcont, hu, hint_f, hint_L, hderiv]

/-- A window trajectory `(x_star, u_star)` on `[0, T_star]` is window-feasible if and only if its
time-shifted version `t ↦ (x_star · (t - t_curr), u_star · (t - t_curr))` is feasible on
`[t_curr, t_curr + T_star]`. -/
theorem isWindowFeasible_iff_shifted (P : MampProblem K)
    (x_bar : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (t_curr T T_star : ℝ)
    (x_star : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u_star : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))) :
    IsWindowFeasible P x_bar t_curr T T_star x_star u_star ↔
      (windowProblem P x_bar t_curr T).IsSimArrivalFeasible t_curr (t_curr + T_star)
        (fun i t ↦ x_star i (t - t_curr)) (fun i t ↦ u_star i (t - t_curr)) := by
  rw [isWindowFeasible_iff_parts, windowProblem_isSimArrivalFeasible_iff]
  simp only [MampProblem.isPairwiseCollisionFree_iff]
  have hle : 0 ≤ T_star ↔ t_curr ≤ t_curr + T_star := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hfree : ∀ i : Fin K,
      (∀ t ∈ Icc 0 T_star, x_star i t ∈ P.freeSpace i) ↔
        (∀ t ∈ Icc t_curr (t_curr + T_star), x_star i (t - t_curr) ∈ P.freeSpace i) := by
    intro i; constructor
    · intro h t ht; exact h (t - t_curr) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · intro h s hs
      simpa [add_sub_cancel_right] using h (s + t_curr) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hcf :
      (∀ i j : Fin K, i ≠ j → ∀ t ∈ Icc 0 T_star,
        Disjoint ((P.agent i).footprint (x_star i t)) ((P.agent j).footprint (x_star j t))) ↔
      (∀ i j : Fin K, i ≠ j → ∀ t ∈ Icc t_curr (t_curr + T_star),
        Disjoint ((P.agent i).footprint (x_star i (t - t_curr)))
          ((P.agent j).footprint (x_star j (t - t_curr)))) := by
    constructor
    · intro h i j hij t ht
      exact h i j hij (t - t_curr) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · intro h i j hij s hs
      simpa [add_sub_cancel_right] using
        h i j hij (s + t_curr) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hadm : ∀ i : Fin K,
      Dynamics.IsPiecewiseAdmissibleProcess (fun _ ↦ (P.agent i).f)
        (fun _ ↦ (P.agent i).runningCost) (P.agent i).controlSet 0 T_star
        (x_bar i t_curr) (x_star i) (u_star i) ↔
      Dynamics.IsPiecewiseAdmissibleProcess (fun _ ↦ (P.agent i).f)
        (fun _ ↦ (P.agent i).runningCost) (P.agent i).controlSet t_curr (t_curr + T_star)
        (x_bar i t_curr) (fun t ↦ x_star i (t - t_curr)) (fun t ↦ u_star i (t - t_curr)) := by
    intro i
    have hsh := isPiecewiseAdmissibleProcess_shift_iff
      (H := EuclideanSpace ℝ (Fin (P.stateDim i)))
      (U := EuclideanSpace ℝ (Fin (P.controlDim i)))
      (f := (P.agent i).f) (L := (P.agent i).runningCost)
      (Ω := (P.agent i).controlSet) (a := 0) (b := T_star) (c := t_curr)
      (x₀ := x_bar i t_curr) (x := x_star i) (u := u_star i)
    simpa only [zero_add, add_comm T_star t_curr] using hsh
  have hgoal : ∀ i : Fin K,
      x_star i T_star = x_bar i (t_curr + T) ↔
        x_star i (t_curr + T_star - t_curr) = x_bar i (t_curr + T) := by
    intro i; simp [add_sub_cancel_left]
  simp_rw [hle, hadm, hgoal, hfree, hcf]

/-- Total cost is invariant under shifting a window trajectory from `[0, T_star]` to
`[t_curr, t_curr + T_star]`. -/
theorem window_totalCost_eq_shifted (P : MampProblem K) (t_curr T_star : ℝ)
    (x_star : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u_star : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))) :
    P.totalCost 0 T_star x_star u_star =
      P.totalCost t_curr (t_curr + T_star)
        (fun i t ↦ x_star i (t - t_curr)) (fun i t ↦ u_star i (t - t_curr)) := by
  simp only [MampProblem.totalCost_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_comp_sub_right
    (fun s ↦ (P.agent i).runningCost (x_star i s) (u_star i s)) t_curr,
    sub_self, add_sub_cancel_left]

/-- Restricting and shifting a nominal feasible trajectory `(x_bar, u_bar)` from
`[t_curr, t_curr + T] ⊆ [0, t_f]` to `[0, T]` yields a window-feasible solution of `windowProblem`.
-/
theorem nominal_window_isWindowFeasible (P : MampProblem K) {t_f t_curr T : ℝ}
    {x_bar : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i))}
    {u_bar : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))}
    (h_nom : P.IsSimArrivalFeasible 0 t_f x_bar u_bar)
    (ht_curr : 0 ≤ t_curr) (hT : 0 ≤ T) (h_end : t_curr + T ≤ t_f) :
    IsWindowFeasible P x_bar t_curr T T
      (fun i s ↦ x_bar i (s + t_curr)) (fun i s ↦ u_bar i (s + t_curr)) := by
  rw [isWindowFeasible_iff_shifted, windowProblem_isSimArrivalFeasible_iff]
  simp only [MampProblem.isPairwiseCollisionFree_iff, sub_add_cancel]
  rw [MampProblem.isSimArrivalFeasible_iff] at h_nom
  obtain ⟨_, h_agents, h_cf⟩ := h_nom
  rw [MampProblem.isPairwiseCollisionFree_iff] at h_cf
  refine ⟨by linarith, fun i ↦ ?_, fun i j hij t ht ↦
    h_cf i j hij t ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  have hi := h_agents i
  rw [MampProblem.isAgentTrajFeasible_iff] at hi
  obtain ⟨_, hadm, _, hfree⟩ := hi
  rw [Dynamics.isPiecewiseAdmissibleProcess_iff] at hadm
  obtain ⟨_, hcont, hu_mem, hf_int, hL_int, F, hderiv⟩ := hadm
  have hsub : Icc t_curr (t_curr + T) ⊆ Icc 0 t_f :=
    fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have huIcc_sub : Set.uIcc t_curr (t_curr + T) ⊆ Set.uIcc 0 t_f := by
    rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]; exact hsub
  refine ⟨by linarith, ?_, by simp, fun t ht ↦ hfree t (hsub ht)⟩
  rw [Dynamics.isPiecewiseAdmissibleProcess_iff]
  refine ⟨rfl, hcont.mono hsub, fun t ht ↦ hu_mem t (hsub ht),
    hf_int.mono_set huIcc_sub, hL_int.mono_set huIcc_sub, F, fun t ht ↦
      hderiv t ⟨⟨by linarith [ht.1.1], by linarith [ht.1.2]⟩, ht.2⟩⟩

end WindowProblem

/-! ### Candidate splicing, feasibility preservation, and exact cost decomposition -/

section Splicing

variable {K : ℕ}

/-- Repaired 3-piece candidate control input on `[0, t_f - (T - T_star)]` splicing the prefix of
`u_bar` on `[0, t_curr)`, the shifted window control `u_star (· - t_curr)` on
`[t_curr, t_curr + T_star]`, and the time-shifted tail `u_bar (· + (T - T_star))` on
`(t_curr + T_star, t_f - (T - T_star)]`. -/
noncomputable def spliceCtrl {m : ℕ} (u_bar u_star : ℝ → EuclideanSpace ℝ (Fin m))
    (t_curr T T_star t : ℝ) : EuclideanSpace ℝ (Fin m) :=
  if t < t_curr then u_bar t
  else if t ≤ t_curr + T_star then u_star (t - t_curr)
  else u_bar (t + (T - T_star))

lemma spliceCtrl_def {m : ℕ} (u_bar u_star : ℝ → EuclideanSpace ℝ (Fin m))
    (t_curr T T_star t : ℝ) :
    spliceCtrl u_bar u_star t_curr T T_star t =
      if t < t_curr then u_bar t
      else if t ≤ t_curr + T_star then u_star (t - t_curr)
      else u_bar (t + (T - T_star)) := rfl

lemma spliceCtrl_of_lt {m : ℕ} (u_bar u_star : ℝ → EuclideanSpace ℝ (Fin m))
    {t_curr T T_star t : ℝ} (ht : t < t_curr) :
    spliceCtrl u_bar u_star t_curr T T_star t = u_bar t := by
  rw [spliceCtrl_def, ite_eq_left ht]

lemma spliceCtrl_of_mem {m : ℕ} (u_bar u_star : ℝ → EuclideanSpace ℝ (Fin m))
    {t_curr T T_star t : ℝ} (ht₁ : t_curr ≤ t) (ht₂ : t ≤ t_curr + T_star) :
    spliceCtrl u_bar u_star t_curr T T_star t = u_star (t - t_curr) := by
  rw [spliceCtrl_def, ite_eq_right (not_lt.mpr ht₁), ite_eq_left ht₂]

lemma spliceCtrl_of_gt {m : ℕ} (u_bar u_star : ℝ → EuclideanSpace ℝ (Fin m))
    {t_curr T T_star t : ℝ} (hT_star : 0 ≤ T_star) (ht : t_curr + T_star < t) :
    spliceCtrl u_bar u_star t_curr T T_star t = u_bar (t + (T - T_star)) := by
  rw [spliceCtrl_def, ite_eq_right (not_lt.mpr (by linarith)), ite_eq_right (not_le.mpr ht)]

/-- Repaired 3-piece candidate state trajectory corresponding to `spliceCtrl`. -/
noncomputable def spliceState {n : ℕ} (x_bar x_star : ℝ → EuclideanSpace ℝ (Fin n))
    (t_curr T T_star t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  if t < t_curr then x_bar t
  else if t ≤ t_curr + T_star then x_star (t - t_curr)
  else x_bar (t + (T - T_star))

lemma spliceState_def {n : ℕ} (x_bar x_star : ℝ → EuclideanSpace ℝ (Fin n))
    (t_curr T T_star t : ℝ) :
    spliceState x_bar x_star t_curr T T_star t =
      if t < t_curr then x_bar t
      else if t ≤ t_curr + T_star then x_star (t - t_curr)
      else x_bar (t + (T - T_star)) := rfl

lemma spliceState_of_lt {n : ℕ} (x_bar x_star : ℝ → EuclideanSpace ℝ (Fin n))
    {t_curr T T_star t : ℝ} (ht : t < t_curr) :
    spliceState x_bar x_star t_curr T T_star t = x_bar t := by
  rw [spliceState_def, ite_eq_left ht]

lemma spliceState_of_mem {n : ℕ} (x_bar x_star : ℝ → EuclideanSpace ℝ (Fin n))
    {t_curr T T_star t : ℝ} (ht₁ : t_curr ≤ t) (ht₂ : t ≤ t_curr + T_star) :
    spliceState x_bar x_star t_curr T T_star t = x_star (t - t_curr) := by
  rw [spliceState_def, ite_eq_right (not_lt.mpr ht₁), ite_eq_left ht₂]

lemma spliceState_of_gt {n : ℕ} (x_bar x_star : ℝ → EuclideanSpace ℝ (Fin n))
    {t_curr T T_star t : ℝ} (hT_star : 0 ≤ T_star) (ht : t_curr + T_star < t) :
    spliceState x_bar x_star t_curr T T_star t = x_bar (t + (T - T_star)) := by
  rw [spliceState_def, ite_eq_right (not_lt.mpr (by linarith)), ite_eq_right (not_le.mpr ht)]

lemma spliceState_eqOn_prefix {n : ℕ} (x_bar x_star : ℝ → EuclideanSpace ℝ (Fin n))
    {t_curr T T_star : ℝ} (hT_star : 0 ≤ T_star) (hjoin : x_star 0 = x_bar t_curr) :
    EqOn (spliceState x_bar x_star t_curr T T_star) x_bar (Icc 0 t_curr) := by
  intro t ht
  rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · exact spliceState_of_lt x_bar x_star hlt
  · rw [spliceState_of_mem x_bar x_star le_rfl (by linarith), sub_self, hjoin]

lemma spliceState_eqOn_mid {n : ℕ} (x_bar x_star : ℝ → EuclideanSpace ℝ (Fin n))
    (t_curr T T_star : ℝ) :
    EqOn (spliceState x_bar x_star t_curr T T_star) (fun t ↦ x_star (t - t_curr))
      (Icc t_curr (t_curr + T_star)) :=
  fun _ ht ↦ spliceState_of_mem x_bar x_star ht.1 ht.2

lemma spliceState_eqOn_tail {n : ℕ} (x_bar x_star : ℝ → EuclideanSpace ℝ (Fin n))
    {t_curr T T_star t_f : ℝ} (hT_star : 0 ≤ T_star)
    (hjoin : x_star T_star = x_bar (t_curr + T)) :
    EqOn (spliceState x_bar x_star t_curr T T_star) (fun t ↦ x_bar (t + (T - T_star)))
      (Icc (t_curr + T_star) (t_f - (T - T_star))) := by
  intro t ht
  rcases lt_or_eq_of_le ht.1 with hgt | rfl
  · exact spliceState_of_gt x_bar x_star hT_star hgt
  · rw [spliceState_of_mem x_bar x_star (by linarith) le_rfl, add_sub_cancel_left, hjoin]
    congr 1; ring

lemma spliceState_at_zero {n : ℕ} (x_bar x_star : ℝ → EuclideanSpace ℝ (Fin n))
    {t_curr T T_star : ℝ} (ht_curr : 0 ≤ t_curr) (hT_star : 0 ≤ T_star)
    (hjoin : x_star 0 = x_bar t_curr) :
    spliceState x_bar x_star t_curr T T_star 0 = x_bar 0 :=
  spliceState_eqOn_prefix x_bar x_star hT_star hjoin ⟨le_rfl, ht_curr⟩

lemma spliceState_at_end {n : ℕ} (x_bar x_star : ℝ → EuclideanSpace ℝ (Fin n))
    {t_curr T T_star t_f : ℝ} (hT_star : 0 ≤ T_star) (h_end : t_curr + T ≤ t_f)
    (hjoin : x_star T_star = x_bar (t_curr + T)) :
    spliceState x_bar x_star t_curr T T_star (t_f - (T - T_star)) = x_bar t_f := by
  simpa using spliceState_eqOn_tail x_bar x_star (t_f := t_f) hT_star hjoin
    ⟨by linarith, le_rfl⟩

/-- Splicing two `TauCeti.IsPiecewiseC1On` curves `x_bar` on `[0, t_f]` and `x_star` on
`[0, T_star]` that agree at the two window junctions produces a `TauCeti.IsPiecewiseC1On` curve
on `[0, t_f - (T - T_star)]`. -/
theorem spliceState_isPiecewiseC1On {n : ℕ} {x_bar x_star : ℝ → EuclideanSpace ℝ (Fin n)}
    {t_f t_curr T T_star : ℝ}
    (h_bar : TauCeti.IsPiecewiseC1On x_bar 0 t_f)
    (h_star : TauCeti.IsPiecewiseC1On x_star 0 T_star)
    (ht_curr : 0 ≤ t_curr) (hT : 0 ≤ T) (hT_star : 0 ≤ T_star) (h_end : t_curr + T ≤ t_f)
    (hjoin₁ : x_star 0 = x_bar t_curr) (hjoin₂ : x_star T_star = x_bar (t_curr + T)) :
    TauCeti.IsPiecewiseC1On (spliceState x_bar x_star t_curr T T_star) 0 (t_f - (T - T_star)) := by
  have h1 : TauCeti.IsPiecewiseC1On x_bar 0 t_curr :=
    h_bar.mono (by rw [uIcc_of_le ht_curr, uIcc_of_le (by linarith)]
                   exact Icc_subset_Icc_right (by linarith))
  have h2 : TauCeti.IsPiecewiseC1On (fun t ↦ x_star (t - t_curr)) t_curr (t_curr + T_star) := by
    have h := h_star.comp_add_const (-t_curr)
    simpa [sub_eq_add_neg, add_comm] using h
  have h3 : TauCeti.IsPiecewiseC1On (fun t ↦ x_bar (t + (T - T_star)))
      (t_curr + T_star) (t_f - (T - T_star)) := by
    have h_tail : TauCeti.IsPiecewiseC1On x_bar (t_curr + T) t_f :=
      h_bar.mono (by rw [uIcc_of_le h_end, uIcc_of_le (by linarith)]
                     exact Icc_subset_Icc_left (by linarith))
    have h := h_tail.comp_add_const (T - T_star)
    rwa [show t_curr + T - (T - T_star) = t_curr + T_star from by ring] at h
  have h23 : TauCeti.IsPiecewiseC1On
      (fun t ↦ if t ≤ t_curr + T_star then x_star (t - t_curr) else x_bar (t + (T - T_star)))
      t_curr (t_f - (T - T_star)) := by
    refine h2.if_le h3 (by linarith) (by linarith) ?_
    simp [hjoin₂]
  have h123 := h1.if_le h23 ht_curr (by linarith) (by simp [hT_star, hjoin₁])
  refine h123.congr fun t _ ↦ ?_
  dsimp only
  rcases lt_trichotomy t t_curr with hlt | rfl | hgt
  · rw [spliceState_of_lt x_bar x_star hlt, ite_eq_left hlt.le]
  · rw [spliceState_of_mem x_bar x_star le_rfl (by linarith), ite_eq_left le_rfl, sub_self, hjoin₁]
  · rw [spliceState_def, ite_eq_right (not_lt.mpr hgt.le), ite_eq_right (not_le.mpr hgt)]

private lemma splice_piece_integrable {E : Type*} [NormedAddCommGroup E]
    {m n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → E)
    {x_bar x_star : ℝ → EuclideanSpace ℝ (Fin n)}
    {u_bar u_star : ℝ → EuclideanSpace ℝ (Fin m)}
    {t_f t_curr T T_star : ℝ}
    (ht_curr : 0 ≤ t_curr) (hT : 0 ≤ T) (hT_star : 0 ≤ T_star) (h_end : t_curr + T ≤ t_f)
    (h_bar_int : IntervalIntegrable (fun t ↦ F (x_bar t) (u_bar t)) volume 0 t_f)
    (h_star_int : IntervalIntegrable (fun t ↦ F (x_star t) (u_star t)) volume 0 T_star) :
    IntervalIntegrable (fun t ↦
      F (spliceState x_bar x_star t_curr T T_star t)
        (spliceCtrl u_bar u_star t_curr T T_star t)) volume 0 t_curr ∧
    IntervalIntegrable (fun t ↦
      F (spliceState x_bar x_star t_curr T T_star t)
        (spliceCtrl u_bar u_star t_curr T T_star t)) volume t_curr (t_curr + T_star) ∧
    IntervalIntegrable (fun t ↦
      F (spliceState x_bar x_star t_curr T T_star t)
        (spliceCtrl u_bar u_star t_curr T T_star t))
      volume (t_curr + T_star) (t_f - (T - T_star)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine (h_bar_int.mono_set (by
      rw [uIcc_of_le ht_curr, uIcc_of_le (by linarith)]
      exact Icc_subset_Icc_right (by linarith))).congr_uIoo fun t ht ↦ ?_
    rw [uIoo_of_le ht_curr] at ht
    dsimp only
    rw [spliceState_of_lt x_bar x_star ht.2, spliceCtrl_of_lt u_bar u_star ht.2]
  · have hshift : IntervalIntegrable (fun t ↦ F (x_star (t - t_curr)) (u_star (t - t_curr)))
        volume t_curr (t_curr + T_star) := by
      simpa only [zero_add, add_comm T_star t_curr] using h_star_int.comp_sub_right t_curr
    refine hshift.congr_uIoo fun t ht ↦ ?_
    rw [uIoo_of_le (by linarith)] at ht
    dsimp only
    rw [spliceState_of_mem x_bar x_star ht.1.le ht.2.le,
      spliceCtrl_of_mem u_bar u_star ht.1.le ht.2.le]
  · have h_tail : IntervalIntegrable (fun t ↦ F (x_bar t) (u_bar t)) volume (t_curr + T) t_f :=
      h_bar_int.mono_set (by
        rw [uIcc_of_le h_end, uIcc_of_le (by linarith)]
        exact Icc_subset_Icc_left (by linarith))
    have hshift : IntervalIntegrable
        (fun t ↦ F (x_bar (t + (T - T_star))) (u_bar (t + (T - T_star))))
        volume (t_curr + T_star) (t_f - (T - T_star)) := by
      simpa only [show t_curr + T - (T - T_star) = t_curr + T_star from by ring] using
        h_tail.comp_add_right (T - T_star)
    refine hshift.congr_uIoo fun t ht ↦ ?_
    rw [uIoo_of_le (by linarith)] at ht
    dsimp only
    rw [spliceState_of_gt x_bar x_star hT_star ht.1,
      spliceCtrl_of_gt u_bar u_star hT_star ht.1]

private lemma splice_intervalIntegrable {E : Type*} [NormedAddCommGroup E]
    {m n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → E)
    {x_bar x_star : ℝ → EuclideanSpace ℝ (Fin n)}
    {u_bar u_star : ℝ → EuclideanSpace ℝ (Fin m)}
    {t_f t_curr T T_star : ℝ}
    (ht_curr : 0 ≤ t_curr) (hT : 0 ≤ T) (hT_star : 0 ≤ T_star) (h_end : t_curr + T ≤ t_f)
    (h_bar_int : IntervalIntegrable (fun t ↦ F (x_bar t) (u_bar t)) volume 0 t_f)
    (h_star_int : IntervalIntegrable (fun t ↦ F (x_star t) (u_star t)) volume 0 T_star) :
    IntervalIntegrable (fun t ↦
      F (spliceState x_bar x_star t_curr T T_star t)
        (spliceCtrl u_bar u_star t_curr T T_star t)) volume 0 (t_f - (T - T_star)) :=
  have ⟨h1, h2, h3⟩ :=
    splice_piece_integrable F ht_curr hT hT_star h_end h_bar_int h_star_int
  (h1.trans h2).trans h3

/-- **Feasibility preservation under repaired candidate splicing.** If `(x_bar, u_bar)` is
simultaneously arrival feasible on `[0, t_f]` and `(x_star, u_star)` is window-feasible on
`[0, T_star]` for `[t_curr, t_curr + T] ⊆ [0, t_f]`, then the spliced trajectory
`(spliceState, spliceCtrl)` is simultaneously arrival feasible on `[0, t_f - (T - T_star)]`. -/
theorem splice_isSimArrivalFeasible (P : MampProblem K) {t_f t_curr T T_star : ℝ}
    {x_bar : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i))}
    {u_bar : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))}
    {x_star : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i))}
    {u_star : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))}
    (h_nom : P.IsSimArrivalFeasible 0 t_f x_bar u_bar)
    (h_win : IsWindowFeasible P x_bar t_curr T T_star x_star u_star)
    (ht_curr : 0 ≤ t_curr) (hT : 0 ≤ T) (h_end : t_curr + T ≤ t_f) :
    P.IsSimArrivalFeasible 0 (t_f - (T - T_star))
      (fun i ↦ spliceState (x_bar i) (x_star i) t_curr T T_star)
      (fun i ↦ spliceCtrl (u_bar i) (u_star i) t_curr T T_star) := by
  classical
  rw [MampProblem.isSimArrivalFeasible_iff] at h_nom ⊢
  rw [isWindowFeasible_iff_parts] at h_win
  obtain ⟨_, h_nom_agents, h_nom_cf⟩ := h_nom
  obtain ⟨hT_star, h_win_agents, h_win_cf⟩ := h_win
  have ht_cand : 0 ≤ t_f - (T - T_star) := by linarith
  refine ⟨ht_cand, fun i ↦ ?_, ?_⟩
  · have h_nom_i := h_nom_agents i
    obtain ⟨_, h_win_adm, h_win_goal, h_win_free⟩ := h_win_agents i
    rw [MampProblem.isAgentTrajFeasible_iff] at h_nom_i ⊢
    obtain ⟨_, h_nom_adm, h_nom_goal, h_nom_free⟩ := h_nom_i
    rw [Dynamics.isPiecewiseAdmissibleProcess_iff] at h_nom_adm h_win_adm
    obtain ⟨h_nom_init, h_nom_cont, h_nom_u, h_nom_fint, h_nom_Lint, F_nom, h_nom_deriv⟩ :=
      h_nom_adm
    obtain ⟨h_win_init, h_win_cont, h_win_u, h_win_fint, h_win_Lint, F_star, h_win_deriv⟩ :=
      h_win_adm
    refine ⟨ht_cand, ?_, ?_, ?_⟩
    · rw [Dynamics.isPiecewiseAdmissibleProcess_iff]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact (spliceState_at_zero (x_bar i) (x_star i) ht_curr hT_star h_win_init).trans h_nom_init
      · have hp1 : ContinuousOn (spliceState (x_bar i) (x_star i) t_curr T T_star) (Icc 0 t_curr) :=
          (h_nom_cont.mono fun t (ht : t ∈ Icc 0 t_curr) ↦ ⟨ht.1, by linarith [ht.2]⟩).congr
            (spliceState_eqOn_prefix (x_bar i) (x_star i) hT_star h_win_init)
        have hp2 : ContinuousOn (spliceState (x_bar i) (x_star i) t_curr T T_star)
            (Icc t_curr (t_curr + T_star)) :=
          (h_win_cont.comp (continuous_id.sub continuous_const).continuousOn
            fun t (ht : t ∈ Icc t_curr (t_curr + T_star)) ↦
              ⟨by dsimp; linarith [ht.1], by dsimp; linarith [ht.2]⟩).congr
              (spliceState_eqOn_mid (x_bar i) (x_star i) t_curr T T_star)
        have hp3 : ContinuousOn (spliceState (x_bar i) (x_star i) t_curr T T_star)
            (Icc (t_curr + T_star) (t_f - (T - T_star))) :=
          (h_nom_cont.comp (continuous_id.add continuous_const).continuousOn
            fun t (ht : t ∈ Icc (t_curr + T_star) (t_f - (T - T_star))) ↦
              ⟨by dsimp; linarith [ht.1], by dsimp; linarith [ht.2]⟩).congr
              (spliceState_eqOn_tail (x_bar i) (x_star i) hT_star h_win_goal)
        rw [← Icc_union_Icc_eq_Icc ht_curr (by linarith : t_curr ≤ t_f - (T - T_star)),
          ← Icc_union_Icc_eq_Icc (by linarith : t_curr ≤ t_curr + T_star)
            (by linarith : t_curr + T_star ≤ t_f - (T - T_star))]
        exact hp1.union_of_isClosed (hp2.union_of_isClosed hp3 isClosed_Icc isClosed_Icc)
          isClosed_Icc (isClosed_Icc.union isClosed_Icc)
      · intro t ht
        by_cases hlt : t < t_curr
        · rw [spliceCtrl_of_lt (u_bar i) (u_star i) hlt]
          exact h_nom_u t ⟨ht.1, by linarith⟩
        · by_cases hle : t ≤ t_curr + T_star
          · rw [spliceCtrl_of_mem (u_bar i) (u_star i) (not_lt.mp hlt) hle]
            exact h_win_u (t - t_curr) ⟨by linarith [not_lt.mp hlt], by linarith⟩
          · rw [spliceCtrl_of_gt (u_bar i) (u_star i) hT_star (not_le.mp hle)]
            exact h_nom_u (t + (T - T_star)) ⟨by linarith [not_le.mp hle], by linarith [ht.2]⟩
      · exact splice_intervalIntegrable (P.agent i).f ht_curr hT hT_star h_end h_nom_fint h_win_fint
      · exact splice_intervalIntegrable (P.agent i).runningCost ht_curr hT hT_star h_end
          h_nom_Lint h_win_Lint
      · refine ⟨F_nom ∪ F_star.image (· + t_curr) ∪ F_nom.image (· - (T - T_star)) ∪
            {t_curr, t_curr + T_star}, fun t ht ↦ ?_⟩
        have hnot1 : t ≠ t_curr := fun h ↦ ht.2 (by simp [h])
        have hnot2 : t ≠ t_curr + T_star := fun h ↦ ht.2 (by simp [h])
        rcases lt_or_gt_of_ne hnot1 with hlt1 | hgt1
        · have hev : spliceState (x_bar i) (x_star i) t_curr T T_star =ᶠ[𝓝 t] x_bar i :=
            Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds hlt1)
              fun s hs ↦ spliceState_of_lt (x_bar i) (x_star i) hs
          have hmem : t ∈ Ioo 0 t_f \ (F_nom : Set ℝ) :=
            ⟨⟨ht.1.1, by linarith⟩, fun hm ↦ ht.2 (by simp [hm])⟩
          rw [spliceState_of_lt (x_bar i) (x_star i) hlt1,
            spliceCtrl_of_lt (u_bar i) (u_star i) hlt1]
          exact (h_nom_deriv t hmem).congr_of_eventuallyEq hev
        · rcases lt_or_gt_of_ne hnot2 with hlt2 | hgt2
          · have hev : spliceState (x_bar i) (x_star i) t_curr T T_star =ᶠ[𝓝 t]
                fun s ↦ x_star i (s - t_curr) :=
              Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ⟨hgt1, hlt2⟩)
                fun s (hs : s ∈ Ioo t_curr (t_curr + T_star)) ↦
                  spliceState_of_mem (x_bar i) (x_star i) hs.1.le hs.2.le
            have hmem : t - t_curr ∈ Ioo 0 T_star \ (F_star : Set ℝ) :=
              ⟨⟨by linarith, by linarith⟩, fun hm ↦ ht.2 (Finset.mem_coe.mpr (by
                simp only [Finset.mem_union, Finset.mem_image]
                left; left; right; exact ⟨t - t_curr, hm, by ring⟩))⟩
            rw [spliceState_of_mem (x_bar i) (x_star i) hgt1.le hlt2.le,
              spliceCtrl_of_mem (u_bar i) (u_star i) hgt1.le hlt2.le]
            exact ((h_win_deriv (t - t_curr) hmem).comp_sub_const t
              t_curr).congr_of_eventuallyEq hev
          · have hev : spliceState (x_bar i) (x_star i) t_curr T T_star =ᶠ[𝓝 t]
                fun s ↦ x_bar i (s + (T - T_star)) :=
              Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hgt2)
                fun s hs ↦ spliceState_of_gt (x_bar i) (x_star i) hT_star hs
            have hmem : t + (T - T_star) ∈ Ioo 0 t_f \ (F_nom : Set ℝ) :=
              ⟨⟨by linarith, by linarith [ht.1.2]⟩, fun hm ↦ ht.2 (Finset.mem_coe.mpr (by
                simp only [Finset.mem_union, Finset.mem_image]
                left; right; exact ⟨t + (T - T_star), hm, by ring⟩))⟩
            rw [spliceState_of_gt (x_bar i) (x_star i) hT_star hgt2,
              spliceCtrl_of_gt (u_bar i) (u_star i) hT_star hgt2]
            exact ((h_nom_deriv (t + (T - T_star)) hmem).comp_add_const t
              (T - T_star)).congr_of_eventuallyEq hev
    · exact (spliceState_at_end (x_bar i) (x_star i) hT_star h_end h_win_goal).trans h_nom_goal
    · intro t ht
      by_cases hlt : t < t_curr
      · rw [spliceState_of_lt (x_bar i) (x_star i) hlt]
        exact h_nom_free t ⟨ht.1, by linarith⟩
      · by_cases hle : t ≤ t_curr + T_star
        · rw [spliceState_of_mem (x_bar i) (x_star i) (not_lt.mp hlt) hle]
          exact h_win_free (t - t_curr) ⟨by linarith [not_lt.mp hlt], by linarith⟩
        · rw [spliceState_of_gt (x_bar i) (x_star i) hT_star (not_le.mp hle)]
          exact h_nom_free (t + (T - T_star)) ⟨by linarith [not_le.mp hle], by linarith [ht.2]⟩
  · intro i j hij t ht
    rw [MampProblem.isPairwiseCollisionFree_iff] at h_nom_cf h_win_cf
    dsimp only
    by_cases hlt : t < t_curr
    · rw [spliceState_of_lt (x_bar i) (x_star i) hlt, spliceState_of_lt (x_bar j) (x_star j) hlt]
      exact h_nom_cf i j hij t ⟨ht.1, by linarith⟩
    · by_cases hle : t ≤ t_curr + T_star
      · rw [spliceState_of_mem (x_bar i) (x_star i) (not_lt.mp hlt) hle,
          spliceState_of_mem (x_bar j) (x_star j) (not_lt.mp hlt) hle]
        exact h_win_cf i j hij (t - t_curr) ⟨by linarith [not_lt.mp hlt], by linarith⟩
      · rw [spliceState_of_gt (x_bar i) (x_star i) hT_star (not_le.mp hle),
          spliceState_of_gt (x_bar j) (x_star j) hT_star (not_le.mp hle)]
        exact h_nom_cf i j hij (t + (T - T_star)) ⟨by linarith [not_le.mp hle], by linarith [ht.2]⟩

/-- Exact three-piece cost formula for the repaired spliced candidate trajectory:
`totalCost 0 (t_f - (T - T_star)) x_cand u_cand = prefix + window + suffix`. -/
theorem splice_totalCost_eq_split (P : MampProblem K) {t_f t_curr T T_star : ℝ}
    {x_bar : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i))}
    {u_bar : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))}
    {x_star : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i))}
    {u_star : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))}
    (h_nom : P.IsSimArrivalFeasible 0 t_f x_bar u_bar)
    (h_win : IsWindowFeasible P x_bar t_curr T T_star x_star u_star)
    (ht_curr : 0 ≤ t_curr) (hT : 0 ≤ T) (h_end : t_curr + T ≤ t_f) :
    P.totalCost 0 (t_f - (T - T_star))
        (fun i ↦ spliceState (x_bar i) (x_star i) t_curr T T_star)
        (fun i ↦ spliceCtrl (u_bar i) (u_star i) t_curr T T_star) =
      P.totalCost 0 t_curr x_bar u_bar + P.totalCost 0 T_star x_star u_star +
        P.totalCost (t_curr + T) t_f x_bar u_bar := by
  rw [MampProblem.isSimArrivalFeasible_iff] at h_nom
  rw [isWindowFeasible_iff_parts] at h_win
  obtain ⟨_, h_nom_agents, _⟩ := h_nom
  obtain ⟨hT_star, h_win_agents, _⟩ := h_win
  simp only [MampProblem.totalCost_apply]
  have hsum : ∀ i : Fin K,
      (∫ t in 0..(t_f - (T - T_star)), (P.agent i).runningCost
          (spliceState (x_bar i) (x_star i) t_curr T T_star t)
          (spliceCtrl (u_bar i) (u_star i) t_curr T T_star t)) =
        (∫ t in 0..t_curr, (P.agent i).runningCost (x_bar i t) (u_bar i t)) +
          (∫ t in 0..T_star, (P.agent i).runningCost (x_star i t) (u_star i t)) +
          (∫ t in (t_curr + T)..t_f, (P.agent i).runningCost (x_bar i t) (u_bar i t)) := by
    intro i
    have h_nom_i := h_nom_agents i
    rw [MampProblem.isAgentTrajFeasible_iff, Dynamics.isPiecewiseAdmissibleProcess_iff]
      at h_nom_i
    have h_win_adm := (h_win_agents i).2.1
    rw [Dynamics.isPiecewiseAdmissibleProcess_iff] at h_win_adm
    obtain ⟨hi1, hi2, hi3⟩ := splice_piece_integrable (P.agent i).runningCost
      ht_curr hT hT_star h_end h_nom_i.2.1.2.2.2.2.1 h_win_adm.2.2.2.2.1
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
      ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have eq1 : (∫ t in 0..t_curr, (P.agent i).runningCost
        (spliceState (x_bar i) (x_star i) t_curr T T_star t)
        (spliceCtrl (u_bar i) (u_star i) t_curr T T_star t)) =
        ∫ t in 0..t_curr, (P.agent i).runningCost (x_bar i t) (u_bar i t) :=
      intervalIntegral.integral_congr_Ioo_of_le ht_curr fun t ht ↦ by
        rw [spliceState_of_lt (x_bar i) (x_star i) ht.2,
          spliceCtrl_of_lt (u_bar i) (u_star i) ht.2]
    have eq2 : (∫ t in t_curr..(t_curr + T_star), (P.agent i).runningCost
        (spliceState (x_bar i) (x_star i) t_curr T T_star t)
        (spliceCtrl (u_bar i) (u_star i) t_curr T T_star t)) =
        ∫ t in 0..T_star, (P.agent i).runningCost (x_star i t) (u_star i t) := by
      rw [intervalIntegral.integral_congr_Ioo_of_le (by linarith) fun t ht ↦ by
          rw [spliceState_of_mem (x_bar i) (x_star i) ht.1.le ht.2.le,
            spliceCtrl_of_mem (u_bar i) (u_star i) ht.1.le ht.2.le],
        intervalIntegral.integral_comp_sub_right
          (fun s ↦ (P.agent i).runningCost (x_star i s) (u_star i s)) t_curr,
        sub_self, add_sub_cancel_left]
    have eq3 : (∫ t in (t_curr + T_star)..(t_f - (T - T_star)), (P.agent i).runningCost
        (spliceState (x_bar i) (x_star i) t_curr T T_star t)
        (spliceCtrl (u_bar i) (u_star i) t_curr T T_star t)) =
        ∫ t in (t_curr + T)..t_f, (P.agent i).runningCost (x_bar i t) (u_bar i t) := by
      rw [intervalIntegral.integral_congr_Ioo_of_le (by linarith) fun t ht ↦ by
          rw [spliceState_of_gt (x_bar i) (x_star i) hT_star ht.1,
            spliceCtrl_of_gt (u_bar i) (u_star i) hT_star ht.1],
        intervalIntegral.integral_comp_add_right
          (fun s ↦ (P.agent i).runningCost (x_bar i s) (u_bar i s)) (T - T_star)]
      congr 1 <;> ring
    rw [eq1, eq2, eq3]
  simp_rw [hsum, Finset.sum_add_distrib]

/-- Exact candidate cost identity: `totalCost 0 (t_f - (T - T_star)) x_cand u_cand` equals
`totalCost 0 t_f x_bar u_bar - totalCost t_curr (t_curr + T) x_bar u_bar +`
`totalCost 0 T_star x_star u_star`. -/
theorem splice_totalCost_eq (P : MampProblem K) {t_f t_curr T T_star : ℝ}
    {x_bar : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i))}
    {u_bar : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))}
    {x_star : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i))}
    {u_star : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))}
    (h_nom : P.IsSimArrivalFeasible 0 t_f x_bar u_bar)
    (h_win : IsWindowFeasible P x_bar t_curr T T_star x_star u_star)
    (ht_curr : 0 ≤ t_curr) (hT : 0 ≤ T) (h_end : t_curr + T ≤ t_f) :
    P.totalCost 0 (t_f - (T - T_star))
        (fun i ↦ spliceState (x_bar i) (x_star i) t_curr T T_star)
        (fun i ↦ spliceCtrl (u_bar i) (u_star i) t_curr T T_star) =
      P.totalCost 0 t_f x_bar u_bar - P.totalCost t_curr (t_curr + T) x_bar u_bar +
        P.totalCost 0 T_star x_star u_star := by
  have hsplit := splice_totalCost_eq_split P h_nom h_win ht_curr hT h_end
  rw [MampProblem.isSimArrivalFeasible_iff] at h_nom
  obtain ⟨_, h_nom_agents, _⟩ := h_nom
  have hnom_split : P.totalCost 0 t_f x_bar u_bar =
      P.totalCost 0 t_curr x_bar u_bar + P.totalCost t_curr (t_curr + T) x_bar u_bar +
        P.totalCost (t_curr + T) t_f x_bar u_bar := by
    simp only [MampProblem.totalCost_apply]
    have hi : ∀ i : Fin K,
        (∫ t in 0..t_f, (P.agent i).runningCost (x_bar i t) (u_bar i t)) =
          (∫ t in 0..t_curr, (P.agent i).runningCost (x_bar i t) (u_bar i t)) +
            (∫ t in t_curr..(t_curr + T), (P.agent i).runningCost (x_bar i t) (u_bar i t)) +
            (∫ t in (t_curr + T)..t_f, (P.agent i).runningCost (x_bar i t) (u_bar i t)) := by
      intro i
      have h_nom_i := h_nom_agents i
      rw [MampProblem.isAgentTrajFeasible_iff, Dynamics.isPiecewiseAdmissibleProcess_iff]
        at h_nom_i
      have hLint := h_nom_i.2.1.2.2.2.2.1
      have h1 : IntervalIntegrable (fun t ↦ (P.agent i).runningCost (x_bar i t) (u_bar i t))
          volume 0 t_curr :=
        hLint.mono_set (by
          rw [uIcc_of_le ht_curr, uIcc_of_le (by linarith)]
          exact Icc_subset_Icc_right (by linarith))
      have h2 : IntervalIntegrable (fun t ↦ (P.agent i).runningCost (x_bar i t) (u_bar i t))
          volume t_curr (t_curr + T) :=
        hLint.mono_set (by
          rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
          exact Icc_subset_Icc ht_curr h_end)
      have h3 : IntervalIntegrable (fun t ↦ (P.agent i).runningCost (x_bar i t) (u_bar i t))
          volume (t_curr + T) t_f :=
        hLint.mono_set (by
          rw [uIcc_of_le h_end, uIcc_of_le (by linarith)]
          exact Icc_subset_Icc_left (by linarith))
      rw [← intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3,
        ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    simp_rw [hi, Finset.sum_add_distrib]
  linarith

/-- Whenever the optimized window trajectory improves cost relative to the nominal window
`[t_curr, t_curr + T]`, the spliced candidate has cost at most the nominal total cost. -/
theorem splice_totalCost_le (P : MampProblem K) {t_f t_curr T T_star : ℝ}
    {x_bar : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i))}
    {u_bar : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))}
    {x_star : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i))}
    {u_star : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))}
    (h_nom : P.IsSimArrivalFeasible 0 t_f x_bar u_bar)
    (h_win : IsWindowFeasible P x_bar t_curr T T_star x_star u_star)
    (ht_curr : 0 ≤ t_curr) (hT : 0 ≤ T) (h_end : t_curr + T ≤ t_f)
    (h_imp : P.totalCost 0 T_star x_star u_star ≤ P.totalCost t_curr (t_curr + T) x_bar u_bar) :
    P.totalCost 0 (t_f - (T - T_star))
        (fun i ↦ spliceState (x_bar i) (x_star i) t_curr T T_star)
        (fun i ↦ spliceCtrl (u_bar i) (u_star i) t_curr T T_star) ≤
      P.totalCost 0 t_f x_bar u_bar := by
  rw [splice_totalCost_eq P h_nom h_win ht_curr hT h_end]
  linarith

end Splicing

/-! ### Algorithm 4 acceptance step and monotone cost descent -/

section Algorithm4

variable {K : ℕ}

/-- A joint MAMP solution iterate `(tf, x, u)` for problem `P`. -/
@[ext]
structure RhIterate (P : MampProblem K) where
  /-- Common terminal arrival time `t_f`. -/
  tf : ℝ
  /-- Per-agent state trajectories `x_i(t)`. -/
  x : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i))
  /-- Per-agent control trajectories `u_i(t)`. -/
  u : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))

/-- Construct the candidate iterate obtained by splicing window proposal `prop` into `cur` over
`[t_curr, t_curr + T]`. -/
noncomputable def spliceIterate {P : MampProblem K} (cur prop : RhIterate P)
    (t_curr T : ℝ) : RhIterate P where
  tf := cur.tf - (T - prop.tf)
  x i := spliceState (cur.x i) (prop.x i) t_curr T prop.tf
  u i := spliceCtrl (cur.u i) (prop.u i) t_curr T prop.tf

lemma spliceIterate_def {P : MampProblem K} (cur prop : RhIterate P) (t_curr T : ℝ) :
    spliceIterate cur prop t_curr T =
      { tf := cur.tf - (T - prop.tf)
        x := fun i ↦ spliceState (cur.x i) (prop.x i) t_curr T prop.tf
        u := fun i ↦ spliceCtrl (cur.u i) (prop.u i) t_curr T prop.tf } := rfl

@[simp, grind =]
lemma spliceIterate_tf {P : MampProblem K} (cur prop : RhIterate P) (t_curr T : ℝ) :
    (spliceIterate cur prop t_curr T).tf = cur.tf - (T - prop.tf) := rfl

@[simp, grind =]
lemma spliceIterate_x {P : MampProblem K} (cur prop : RhIterate P) (t_curr T : ℝ) (i : Fin K) :
    (spliceIterate cur prop t_curr T).x i =
      spliceState (cur.x i) (prop.x i) t_curr T prop.tf := rfl

@[simp, grind =]
lemma spliceIterate_u {P : MampProblem K} (cur prop : RhIterate P) (t_curr T : ℝ) (i : Fin K) :
    (spliceIterate cur prop t_curr T).u i =
      spliceCtrl (cur.u i) (prop.u i) t_curr T prop.tf := rfl

/-- Acceptance step of Algorithm 4: selects `cand = spliceIterate cur prop t_curr T` iff `cand` is
simultaneously arrival feasible and achieves total cost at most `cur`, and otherwise keeps `cur`.
-/
noncomputable def alg4Step (P : MampProblem K) (t_curr T : ℝ)
    (cur prop : RhIterate P) : RhIterate P :=
  let cand := spliceIterate cur prop t_curr T
  let _ := Classical.propDecidable
    (P.IsSimArrivalFeasible 0 cand.tf cand.x cand.u ∧
      P.totalCost 0 cand.tf cand.x cand.u ≤ P.totalCost 0 cur.tf cur.x cur.u)
  if P.IsSimArrivalFeasible 0 cand.tf cand.x cand.u ∧
      P.totalCost 0 cand.tf cand.x cand.u ≤ P.totalCost 0 cur.tf cur.x cur.u
  then cand
  else cur

lemma alg4Step_def (P : MampProblem K) (t_curr T : ℝ) (cur prop : RhIterate P) :
    alg4Step P t_curr T cur prop =
      let cand := spliceIterate cur prop t_curr T
      let _ := Classical.propDecidable
        (P.IsSimArrivalFeasible 0 cand.tf cand.x cand.u ∧
          P.totalCost 0 cand.tf cand.x cand.u ≤ P.totalCost 0 cur.tf cur.x cur.u)
      if P.IsSimArrivalFeasible 0 cand.tf cand.x cand.u ∧
          P.totalCost 0 cand.tf cand.x cand.u ≤ P.totalCost 0 cur.tf cur.x cur.u
      then cand
      else cur := rfl

/-- `alg4Step` preserves simultaneous-arrival feasibility. -/
theorem alg4Step_isSimArrivalFeasible (P : MampProblem K) (t_curr T : ℝ)
    (cur prop : RhIterate P)
    (h_cur : P.IsSimArrivalFeasible 0 cur.tf cur.x cur.u) :
    P.IsSimArrivalFeasible 0 (alg4Step P t_curr T cur prop).tf
      (alg4Step P t_curr T cur prop).x (alg4Step P t_curr T cur prop).u := by
  rw [alg4Step_def]
  dsimp only
  split_ifs with h
  · exact h.1
  · exact h_cur

/-- `alg4Step` produces a total cost at most the previous iterate's total cost. -/
theorem alg4Step_cost_le (P : MampProblem K) (t_curr T : ℝ) (cur prop : RhIterate P) :
    P.totalCost 0 (alg4Step P t_curr T cur prop).tf
        (alg4Step P t_curr T cur prop).x (alg4Step P t_curr T cur prop).u ≤
      P.totalCost 0 cur.tf cur.x cur.u := by
  rw [alg4Step_def]
  dsimp only
  split_ifs with h
  · exact h.2
  · exact le_rfl

/-- Sufficient condition for `alg4Step` to accept the spliced window candidate. -/
theorem alg4Step_accept_of_window (P : MampProblem K) {t_curr T : ℝ}
    (cur prop : RhIterate P)
    (h_cur : P.IsSimArrivalFeasible 0 cur.tf cur.x cur.u)
    (h_win : IsWindowFeasible P cur.x t_curr T prop.tf prop.x prop.u)
    (ht_curr : 0 ≤ t_curr) (hT : 0 ≤ T) (h_end : t_curr + T ≤ cur.tf)
    (h_imp : P.totalCost 0 prop.tf prop.x prop.u ≤
      P.totalCost t_curr (t_curr + T) cur.x cur.u) :
    alg4Step P t_curr T cur prop = spliceIterate cur prop t_curr T := by
  rw [alg4Step_def]
  dsimp only
  refine ite_eq_left ⟨?_, ?_⟩
  · exact splice_isSimArrivalFeasible P h_cur h_win ht_curr hT h_end
  · exact splice_totalCost_le P h_cur h_win ht_curr hT h_end h_imp

/-- Sequence of Algorithm 4 iterates `k ↦ (x^(k), u^(k), t_f^(k))` with step size `δ`, horizon `T`,
initial iterate `init`, and window proposals `prop`. Whenever `(k : ℝ) * δ + T ≤ cur.tf`, one step
`alg4Step` at `t_curr = (k : ℝ) * δ` is executed; once the while-loop guard fails, the iterate is
held fixed. -/
noncomputable def alg4Seq (P : MampProblem K) (δ T : ℝ)
    (init : RhIterate P) (prop : ℕ → RhIterate P) : ℕ → RhIterate P
  | 0 => init
  | k + 1 =>
      let cur := alg4Seq P δ T init prop k
      let _ := Classical.propDecidable ((k : ℝ) * δ + T ≤ cur.tf)
      if (k : ℝ) * δ + T ≤ cur.tf then
        alg4Step P ((k : ℝ) * δ) T cur (prop k)
      else
        cur

@[simp, grind =]
lemma alg4Seq_zero (P : MampProblem K) (δ T : ℝ)
    (init : RhIterate P) (prop : ℕ → RhIterate P) :
    alg4Seq P δ T init prop 0 = init := rfl

@[simp, grind =]
lemma alg4Seq_succ (P : MampProblem K) (δ T : ℝ)
    (init : RhIterate P) (prop : ℕ → RhIterate P) (k : ℕ) :
    alg4Seq P δ T init prop (k + 1) =
      let cur := alg4Seq P δ T init prop k
      let _ := Classical.propDecidable ((k : ℝ) * δ + T ≤ cur.tf)
      if (k : ℝ) * δ + T ≤ cur.tf then
        alg4Step P ((k : ℝ) * δ) T cur (prop k)
      else
        cur := rfl

/-- Every iterate of `alg4Seq` preserves simultaneous-arrival feasibility on
`[0, (alg4Seq P δ T init prop k).tf]`. -/
theorem alg4Seq_isSimArrivalFeasible (P : MampProblem K) (δ T : ℝ)
    (init : RhIterate P) (prop : ℕ → RhIterate P)
    (h_init : P.IsSimArrivalFeasible 0 init.tf init.x init.u) (k : ℕ) :
    P.IsSimArrivalFeasible 0 (alg4Seq P δ T init prop k).tf
      (alg4Seq P δ T init prop k).x (alg4Seq P δ T init prop k).u := by
  induction k with
  | zero => simpa only [alg4Seq_zero] using h_init
  | succ k ih =>
      rw [alg4Seq_succ]
      dsimp only
      split_ifs
      · exact alg4Step_isSimArrivalFeasible P ((k : ℝ) * δ) T _ (prop k) ih
      · exact ih

/-- Single-step cost monotonicity of `alg4Seq`. -/
theorem alg4Seq_cost_le_succ (P : MampProblem K) (δ T : ℝ)
    (init : RhIterate P) (prop : ℕ → RhIterate P) (k : ℕ) :
    P.totalCost 0 (alg4Seq P δ T init prop (k + 1)).tf
        (alg4Seq P δ T init prop (k + 1)).x (alg4Seq P δ T init prop (k + 1)).u ≤
      P.totalCost 0 (alg4Seq P δ T init prop k).tf
        (alg4Seq P δ T init prop k).x (alg4Seq P δ T init prop k).u := by
  rw [alg4Seq_succ]
  dsimp only
  split_ifs
  · exact alg4Step_cost_le P ((k : ℝ) * δ) T _ (prop k)
  · exact le_rfl

/-- **Monotone cost descent of Algorithm 4.** Along any `alg4Seq` sequence, the total objective
value is antitone in the iteration index `k`. -/
theorem alg4Seq_cost_antitone (P : MampProblem K) (δ T : ℝ)
    (init : RhIterate P) (prop : ℕ → RhIterate P) :
    Antitone fun k ↦ P.totalCost 0 (alg4Seq P δ T init prop k).tf
      (alg4Seq P δ T init prop k).x (alg4Seq P δ T init prop k).u :=
  antitone_nat_of_succ_le fun k ↦ alg4Seq_cost_le_succ P δ T init prop k

/-- Monotone descent for `k ≤ m` along `alg4Seq`. -/
theorem alg4Seq_cost_le (P : MampProblem K) (δ T : ℝ)
    (init : RhIterate P) (prop : ℕ → RhIterate P) {k m : ℕ} (hkm : k ≤ m) :
    P.totalCost 0 (alg4Seq P δ T init prop m).tf
        (alg4Seq P δ T init prop m).x (alg4Seq P δ T init prop m).u ≤
      P.totalCost 0 (alg4Seq P δ T init prop k).tf
        (alg4Seq P δ T init prop k).x (alg4Seq P δ T init prop k).u :=
  alg4Seq_cost_antitone P δ T init prop hkm

end Algorithm4

/-! ### Non-degenerate corridor instantiation and erratum counterexample -/

section ErratumCounterexample

/-- Verbatim tail-control formula from the source manuscript (`t - (T - T_star)` instead of
`t + (T - T_star)` on `(t_curr + T_star, t_f - (T - T_star)]`). -/
noncomputable def brokenSourceTailCtrl {m : ℕ} (u_bar : ℝ → EuclideanSpace ℝ (Fin m))
    (t_curr T T_star : ℝ) (u_star : ℝ → EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    EuclideanSpace ℝ (Fin m) :=
  if t < t_curr then u_bar t
  else if t ≤ t_curr + T_star then u_star (t - t_curr)
  else u_bar (t - (T - T_star))

lemma brokenSourceTailCtrl_def {m : ℕ} (u_bar : ℝ → EuclideanSpace ℝ (Fin m))
    (t_curr T T_star : ℝ) (u_star : ℝ → EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    brokenSourceTailCtrl u_bar t_curr T T_star u_star t =
      if t < t_curr then u_bar t
      else if t ≤ t_curr + T_star then u_star (t - t_curr)
      else u_bar (t - (T - T_star)) := rfl

lemma brokenSourceTailCtrl_of_gt {m : ℕ} (u_bar : ℝ → EuclideanSpace ℝ (Fin m))
    {t_curr T T_star t : ℝ} (u_star : ℝ → EuclideanSpace ℝ (Fin m))
    (hT_star : 0 ≤ T_star) (ht : t_curr + T_star < t) :
    brokenSourceTailCtrl u_bar t_curr T T_star u_star t = u_bar (t - (T - T_star)) := by
  rw [brokenSourceTailCtrl_def, ite_eq_right (not_lt.mpr (by linarith)),
    ite_eq_right (not_le.mpr ht)]

private lemma twoAgentCorridor_agent_f (i : Fin 2) (x u : Workspace2D) :
    (twoAgentCorridorProblem.agent i).f x u = u := rfl

private lemma twoAgentCorridor_initState_eq (i : Fin 2) :
    twoAgentCorridorProblem.initState i = if i = 0 then !₂[-2, 3] else !₂[2, -3] := rfl

private lemma twoAgentCorridor_goalState_eq (i : Fin 2) :
    twoAgentCorridorProblem.goalState i = if i = 0 then !₂[2, 3] else !₂[-2, -3] := rfl

private lemma twoAgentCorridor_initState_zero :
    twoAgentCorridorProblem.initState 0 = !₂[-2, 3] := rfl

private lemma twoAgentCorridor_goalState_zero :
    twoAgentCorridorProblem.goalState 0 = !₂[2, 3] := rfl

/-- Non-uniform-speed nominal trajectory on `[0, 4]` for `twoAgentCorridorProblem`. -/
noncomputable def corridorQuarticTraj (i : Fin 2) (t : ℝ) : Workspace2D :=
  if i = 0 then !₂[-2, 3] + (t ^ 2 / 4) • !₂[1, 0]
  else !₂[2, -3] + (t ^ 2 / 4) • !₂[-1, 0]

/-- Nominal control input `t ↦ ū_i(t) = (t / 2, 0)` (resp. `(-t / 2, 0)`) on `[0, 4]`. -/
noncomputable def corridorQuarticCtrl (i : Fin 2) (t : ℝ) : Workspace2D :=
  if i = 0 then (t / 2) • !₂[1, 0] else (t / 2) • !₂[-1, 0]

/-- Window trajectory on `[0, 1]` connecting `corridorQuarticTraj · 1` to
`corridorQuarticTraj · 3`. -/
noncomputable def corridorWindowTraj (i : Fin 2) (s : ℝ) : Workspace2D :=
  if i = 0 then !₂[-7 / 4, 3] + s • !₂[2, 0]
  else !₂[7 / 4, -3] + s • !₂[-2, 0]

/-- Constant window control input on `[0, 1]`. -/
noncomputable def corridorWindowCtrl (i : Fin 2) (_ : ℝ) : Workspace2D :=
  if i = 0 then !₂[2, 0] else !₂[-2, 0]

private lemma corridorQuarticTraj_hasDerivAt (i : Fin 2) (t : ℝ) :
    HasDerivAt (corridorQuarticTraj i) (corridorQuarticCtrl i t) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 4) (t / 2) t := by
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    convert hpow.div_const 4 using 1
    ring
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · rw [show corridorQuarticTraj 0 = fun s ↦ !₂[-2, 3] + (s ^ 2 / 4) • !₂[1, 0] from
        funext fun _ ↦ ite_eq_left rfl,
      show corridorQuarticCtrl 0 t = (t / 2) • !₂[1, 0] from ite_eq_left rfl]
    exact (hd.smul_const (!₂[1, 0] : Workspace2D)).const_add (!₂[-2, 3] : Workspace2D)
  · rw [show corridorQuarticTraj 1 = fun s ↦ !₂[2, -3] + (s ^ 2 / 4) • !₂[-1, 0] from
        funext fun _ ↦ ite_eq_right one_ne_zero,
      show corridorQuarticCtrl 1 t = (t / 2) • !₂[-1, 0] from ite_eq_right one_ne_zero]
    exact (hd.smul_const (!₂[-1, 0] : Workspace2D)).const_add (!₂[2, -3] : Workspace2D)

private lemma corridorWindowTraj_hasDerivAt (i : Fin 2) (s : ℝ) :
    HasDerivAt (corridorWindowTraj i) (corridorWindowCtrl i s) s := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · rw [show corridorWindowTraj 0 = fun τ ↦ !₂[-7 / 4, 3] + τ • !₂[2, 0] from
        funext fun _ ↦ ite_eq_left rfl,
      show corridorWindowCtrl 0 s = !₂[2, 0] from ite_eq_left rfl]
    simpa using ((hasDerivAt_id s).smul_const (!₂[2, 0] : Workspace2D)).const_add
      (!₂[-7 / 4, 3] : Workspace2D)
  · rw [show corridorWindowTraj 1 = fun τ ↦ !₂[7 / 4, -3] + τ • !₂[-2, 0] from
        funext fun _ ↦ ite_eq_right one_ne_zero,
      show corridorWindowCtrl 1 s = !₂[-2, 0] from ite_eq_right one_ne_zero]
    simpa using ((hasDerivAt_id s).smul_const (!₂[-2, 0] : Workspace2D)).const_add
      (!₂[7 / 4, -3] : Workspace2D)

private lemma corridor_freeSpace_of_bounds (i : Fin 2) {x : Workspace2D}
    (hx0 : |x 0| ≤ 2) (hx1 : x 1 = if i = 0 then 3 else -3) :
    x ∈ twoAgentCorridorProblem.freeSpace i := by
  refine (MampProblem.mem_freeSpace_iff twoAgentCorridorProblem i x).mpr ?_
  refine ⟨fun q hq ↦ ?_, Set.disjoint_left.mpr fun q hq hq_obs ↦ ?_⟩
  · change |q 0 - x 0| ≤ 1 / 2 ∧ |q 1 - x 1| ≤ 1 / 2 at hq
    change |q 0| ≤ 10 ∧ |q 1| ≤ 10
    rcases abs_le.mp hx0 with ⟨_, _⟩
    rcases abs_le.mp hq.1 with ⟨_, _⟩
    rcases abs_le.mp hq.2 with ⟨_, _⟩
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · simp only [ite_true] at hx1
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · simp only [one_ne_zero, ite_false] at hx1
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · change |q 0 - x 0| ≤ 1 / 2 ∧ |q 1 - x 1| ≤ 1 / 2 at hq
    change |q 0| ≤ 1 ∧ |q 1| ≤ 1 at hq_obs
    rcases abs_le.mp hq.2 with ⟨_, _⟩
    rcases abs_le.mp hq_obs.2 with ⟨_, _⟩
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · simp only [ite_true] at hx1; linarith
    · simp only [one_ne_zero, ite_false] at hx1; linarith

private lemma corridor_disjoint_of_y {i j : Fin 2} (hij : i ≠ j) {xi xj : Workspace2D}
    (hi : xi 1 = if i = 0 then 3 else -3) (hj : xj 1 = if j = 0 then 3 else -3) :
    Disjoint ((twoAgentCorridorProblem.agent i).footprint xi)
      ((twoAgentCorridorProblem.agent j).footprint xj) := by
  refine Set.disjoint_left.mpr fun q hqi hqj ↦ ?_
  change |q 0 - xi 0| ≤ 1 / 2 ∧ |q 1 - xi 1| ≤ 1 / 2 at hqi
  change |q 0 - xj 0| ≤ 1 / 2 ∧ |q 1 - xj 1| ≤ 1 / 2 at hqj
  rcases abs_le.mp hqi.2 with ⟨_, _⟩
  rcases abs_le.mp hqj.2 with ⟨_, _⟩
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · exact absurd rfl hij
    · simp only [ite_true] at hi; simp only [one_ne_zero, ite_false] at hj; linarith
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · simp only [one_ne_zero, ite_false] at hi; simp only [ite_true] at hj; linarith
    · exact absurd rfl hij

/-- The nominal trajectory `(corridorQuarticTraj, corridorQuarticCtrl)` is simultaneously arrival
feasible on `[0, 4]` with total cost `8`. -/
theorem corridorQuartic_feasible :
    twoAgentCorridorProblem.IsSimArrivalFeasible 0 4
        corridorQuarticTraj corridorQuarticCtrl ∧
      twoAgentCorridorProblem.totalCost 0 4 corridorQuarticTraj corridorQuarticCtrl = 8 := by
  have hy : ∀ (i : Fin 2) (t : ℝ),
      (corridorQuarticTraj i t) 1 = if i = 0 then 3 else -3 := by
    intro i t
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · simp [corridorQuarticTraj]
    · simp [corridorQuarticTraj]
  refine ⟨⟨by norm_num, fun i ↦ ?_, fun i j hij t _ ↦
    corridor_disjoint_of_y hij (hy i t) (hy j t)⟩, ?_⟩
  · refine (MampProblem.isAgentTrajFeasible_iff twoAgentCorridorProblem i 0 4
      (corridorQuarticTraj i) (corridorQuarticCtrl i)).mpr ⟨by norm_num, ?_, ?_, ?_⟩
    · refine (Dynamics.isPiecewiseAdmissibleProcess_iff).mpr
        ⟨?_, ?_, fun _ _ ↦ Set.mem_univ _, ?_, ?_, ∅, fun t _ ↦
          corridorQuarticTraj_hasDerivAt i t⟩
      · rw [twoAgentCorridor_initState_eq]
        obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
        · ext k; fin_cases k <;> simp [corridorQuarticTraj]
        · ext k; fin_cases k <;> simp [corridorQuarticTraj]
      · exact Continuous.continuousOn (continuous_iff_continuousAt.mpr fun t ↦
          (corridorQuarticTraj_hasDerivAt i t).continuousAt)
      · change IntervalIntegrable (corridorQuarticCtrl i) volume 0 4
        obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
        · exact ((continuous_id.div_const 2).smul continuous_const).intervalIntegrable 0 4
        · exact ((continuous_id.div_const 2).smul continuous_const).intervalIntegrable 0 4
      · change IntervalIntegrable (fun _ ↦ (1 : ℝ)) volume 0 4
        exact continuous_const.intervalIntegrable 0 4
    · rw [twoAgentCorridor_goalState_eq]
      obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · ext k; fin_cases k <;> simp [corridorQuarticTraj]; norm_num
      · ext k; fin_cases k <;> simp [corridorQuarticTraj]; norm_num
    · intro t ht
      refine corridor_freeSpace_of_bounds i ?_ (hy i t)
      have ht2 : 0 ≤ t ^ 2 / 4 ∧ t ^ 2 / 4 ≤ 4 :=
        ⟨by positivity, by nlinarith [ht.1, ht.2]⟩
      obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · have hx : (corridorQuarticTraj 0 t) 0 = -2 + t ^ 2 / 4 := by
          simp [corridorQuarticTraj]
        rw [hx]; exact abs_le.mpr ⟨by linarith, by linarith⟩
      · have hx : (corridorQuarticTraj 1 t) 0 = 2 - t ^ 2 / 4 := by
          simp [corridorQuarticTraj]; ring
        rw [hx]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [twoAgentCorridorProblem.totalCost_eq_mul_of_const_one 0 4
      corridorQuarticTraj corridorQuarticCtrl (fun _ _ _ ↦ rfl)]
    norm_num

/-- The shortened window trajectory `(corridorWindowTraj, corridorWindowCtrl)` on `[0, 1]` is
window-feasible for `[1, 3]`, and the repaired spliced candidate is feasible on `[0, 3]` with
total cost `6 < 8`, accepted by `alg4Step`. -/
theorem corridorQuartic_repaired_splice_feasible :
    IsWindowFeasible twoAgentCorridorProblem corridorQuarticTraj 1 2 1
        corridorWindowTraj corridorWindowCtrl ∧
      twoAgentCorridorProblem.IsSimArrivalFeasible 0 3
        (fun i ↦ spliceState (corridorQuarticTraj i) (corridorWindowTraj i) 1 2 1)
        (fun i ↦ spliceCtrl (corridorQuarticCtrl i) (corridorWindowCtrl i) 1 2 1) ∧
      twoAgentCorridorProblem.totalCost 0 3
        (fun i ↦ spliceState (corridorQuarticTraj i) (corridorWindowTraj i) 1 2 1)
        (fun i ↦ spliceCtrl (corridorQuarticCtrl i) (corridorWindowCtrl i) 1 2 1) = 6 := by
  have hy : ∀ (i : Fin 2) (s : ℝ),
      (corridorWindowTraj i s) 1 = if i = 0 then 3 else -3 := by
    intro i s
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · simp [corridorWindowTraj]
    · simp [corridorWindowTraj]
  have hwin : IsWindowFeasible twoAgentCorridorProblem corridorQuarticTraj 1 2 1
      corridorWindowTraj corridorWindowCtrl := by
    refine (isWindowFeasible_iff_parts twoAgentCorridorProblem corridorQuarticTraj 1 2 1
      corridorWindowTraj corridorWindowCtrl).mpr ?_
    refine ⟨by norm_num, fun i ↦ ?_, fun i j hij s _ ↦
      corridor_disjoint_of_y hij (hy i s) (hy j s)⟩
    refine ⟨by norm_num, ?_, ?_, ?_⟩
    · refine (Dynamics.isPiecewiseAdmissibleProcess_iff).mpr
        ⟨?_, ?_, fun _ _ ↦ Set.mem_univ _, ?_, ?_, ∅, fun s _ ↦
          corridorWindowTraj_hasDerivAt i s⟩
      · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
        · ext k; fin_cases k <;> simp [corridorWindowTraj, corridorQuarticTraj]; norm_num
        · ext k; fin_cases k <;> simp [corridorWindowTraj, corridorQuarticTraj]; norm_num
      · exact Continuous.continuousOn (continuous_iff_continuousAt.mpr fun s ↦
          (corridorWindowTraj_hasDerivAt i s).continuousAt)
      · change IntervalIntegrable (corridorWindowCtrl i) volume 0 1
        exact continuous_const.intervalIntegrable 0 1
      · change IntervalIntegrable (fun _ ↦ (1 : ℝ)) volume 0 1
        exact continuous_const.intervalIntegrable 0 1
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · ext k; fin_cases k <;> simp [corridorWindowTraj, corridorQuarticTraj]; norm_num
      · ext k; fin_cases k <;> simp [corridorWindowTraj, corridorQuarticTraj]; norm_num
    · intro s hs
      refine corridor_freeSpace_of_bounds i ?_ (hy i s)
      obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · have hx : (corridorWindowTraj 0 s) 0 = -7 / 4 + 2 * s := by
          simp [corridorWindowTraj]; ring
        rw [hx]; exact abs_le.mpr ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
      · have hx : (corridorWindowTraj 1 s) 0 = 7 / 4 - 2 * s := by
          simp [corridorWindowTraj]; ring
        rw [hx]; exact abs_le.mpr ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
  have hfeas := splice_isSimArrivalFeasible twoAgentCorridorProblem corridorQuartic_feasible.1
    hwin (by norm_num) (by norm_num) (by norm_num)
  rw [show (4 : ℝ) - (2 - 1) = 3 from by norm_num] at hfeas
  refine ⟨hwin, hfeas, ?_⟩
  rw [twoAgentCorridorProblem.totalCost_eq_mul_of_const_one 0 3 _ _ (fun _ _ _ ↦ rfl)]
  norm_num

/-- `alg4Step` accepts the repaired spliced candidate on `twoAgentCorridorProblem`, strictly
reducing total cost from `8` to `6`. -/
theorem corridorQuartic_alg4Step_accepts :
    let init : RhIterate twoAgentCorridorProblem :=
      ⟨4, corridorQuarticTraj, corridorQuarticCtrl⟩
    let prop : RhIterate twoAgentCorridorProblem :=
      ⟨1, corridorWindowTraj, corridorWindowCtrl⟩
    alg4Step twoAgentCorridorProblem 1 2 init prop = spliceIterate init prop 1 2 ∧
      twoAgentCorridorProblem.totalCost 0 (alg4Step twoAgentCorridorProblem 1 2 init prop).tf
          (alg4Step twoAgentCorridorProblem 1 2 init prop).x
          (alg4Step twoAgentCorridorProblem 1 2 init prop).u = 6 := by
  intro init prop
  have h_imp : twoAgentCorridorProblem.totalCost 0 prop.tf prop.x prop.u ≤
      twoAgentCorridorProblem.totalCost 1 (1 + 2) init.x init.u := by
    rw [twoAgentCorridorProblem.totalCost_eq_mul_of_const_one 0 prop.tf prop.x prop.u
          (fun _ _ _ ↦ rfl),
        twoAgentCorridorProblem.totalCost_eq_mul_of_const_one 1 (1 + 2) init.x init.u
          (fun _ _ _ ↦ rfl)]
    dsimp only [init, prop]
    norm_num
  have hacc := alg4Step_accept_of_window twoAgentCorridorProblem init prop
    corridorQuartic_feasible.1 corridorQuartic_repaired_splice_feasible.1
    (by norm_num) (by norm_num) (by norm_num) h_imp
  refine ⟨hacc, ?_⟩
  rw [hacc]
  rw [twoAgentCorridorProblem.totalCost_eq_mul_of_const_one 0
    (spliceIterate init prop 1 2).tf (spliceIterate init prop 1 2).x
    (spliceIterate init prop 1 2).u (fun _ _ _ ↦ rfl)]
  dsimp only [spliceIterate, init, prop]
  norm_num

/-- **Erratum counterexample for `improvement.tex:105`.** Under the verbatim source tail shift
`ū (t - ΔT)` on `(2, 3]` (for `t_f = 4`, `t_curr = 1`, `T = 2`, `T_star = 1`, `ΔT = 1`), any
trajectory `x_broken` satisfying the dynamics on `[0, 3]` arrives at `x_broken 0 3 = !₂[1, 3]`
instead of `twoAgentCorridorProblem.goalState 0 = !₂[2, 3]`, so no trajectory driven by
`brokenSourceTailCtrl` can be simultaneously arrival feasible on `[0, 3]`. -/
theorem corridorQuartic_brokenSourceTailCtrl_not_feasible
    (x_broken : (i : Fin 2) → ℝ → EuclideanSpace ℝ (Fin (twoAgentCorridorProblem.stateDim i))) :
    ¬ twoAgentCorridorProblem.IsSimArrivalFeasible 0 3 x_broken
        (fun i ↦ brokenSourceTailCtrl (corridorQuarticCtrl i) 1 2 1 (corridorWindowCtrl i)) := by
  intro hfeas
  obtain ⟨_, h_agents, _⟩ := (MampProblem.isSimArrivalFeasible_iff _ _ _ _ _).mp hfeas
  obtain ⟨_, hadm, hx0_goal, _⟩ :=
    (MampProblem.isAgentTrajFeasible_iff _ _ _ _ _ _).mp (h_agents 0)
  obtain ⟨hx0_init, hx0_cont, _, _, _, F, hx0_deriv⟩ :=
    (Dynamics.isPiecewiseAdmissibleProcess_iff).mp hadm
  let x0 : ℝ → Workspace2D := x_broken 0
  let u_b : ℝ → Workspace2D :=
    brokenSourceTailCtrl (corridorQuarticCtrl 0) 1 2 1 (corridorWindowCtrl 0)
  change ContinuousOn x0 (Icc 0 3) at hx0_cont
  change ∀ t ∈ Ioo 0 3 \ (F : Set ℝ), HasDerivAt x0 (u_b t) t at hx0_deriv
  have hint_u : IntervalIntegrable u_b volume 0 3 := by
    have hp1 : IntervalIntegrable u_b volume 0 1 := by
      have hc : IntervalIntegrable (corridorQuarticCtrl 0) volume 0 1 :=
        ((continuous_id.div_const 2).smul continuous_const).intervalIntegrable 0 1
      exact hc.congr_uIoo fun t ht ↦ by
        rw [uIoo_of_le (by norm_num)] at ht
        dsimp only [u_b]
        rw [brokenSourceTailCtrl_def, ite_eq_left ht.2]
    have hp2 : IntervalIntegrable u_b volume 1 2 := by
      have hc : IntervalIntegrable (fun _ : ℝ ↦ (!₂[2, 0] : Workspace2D)) volume 1 2 :=
        continuous_const.intervalIntegrable 1 2
      exact hc.congr_uIoo fun t ht ↦ by
        rw [uIoo_of_le (by norm_num)] at ht
        dsimp only [u_b]
        rw [brokenSourceTailCtrl_def, ite_eq_right (not_lt.mpr ht.1.le),
          ite_eq_left (by linarith [ht.2])]
        simp [corridorWindowCtrl]
    have hp3 : IntervalIntegrable u_b volume 2 3 := by
      have hc : IntervalIntegrable (fun t : ℝ ↦ corridorQuarticCtrl 0 (t - 1)) volume 2 3 := by
        have h12 : IntervalIntegrable (corridorQuarticCtrl 0) volume 1 2 :=
          ((continuous_id.div_const 2).smul continuous_const).intervalIntegrable 1 2
        simpa only [show (1 : ℝ) + 1 = 2 from by norm_num,
          show (2 : ℝ) + 1 = 3 from by norm_num] using h12.comp_sub_right 1
      exact hc.congr_uIoo fun t ht ↦ by
        rw [uIoo_of_le (by norm_num)] at ht
        dsimp only [u_b]
        rw [brokenSourceTailCtrl_of_gt _ _ (by norm_num) (by linarith [ht.1])]
        norm_num
    exact (hp1.trans hp2).trans hp3
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset
    (F := F) (a := 0) (b := 3) (γ := x0) (g := u_b)
    (by simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3)] using hx0_cont)
    (fun t ht ↦ by
      rw [min_eq_left (by norm_num), max_eq_right (by norm_num)] at ht
      exact hx0_deriv t ht)
    hint_u
  have hint_01 : ∫ t in (0 : ℝ)..1, u_b t = (1 / 4 : ℝ) • !₂[1, 0] := by
    have hq : ∫ t in (0 : ℝ)..1, corridorQuarticCtrl 0 t = (1 / 4 : ℝ) • !₂[1, 0] := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := 0) (b := 1) (f := corridorQuarticTraj 0) (f' := corridorQuarticCtrl 0)
        (fun t _ ↦ corridorQuarticTraj_hasDerivAt 0 t)
        (((continuous_id.div_const 2).smul continuous_const).intervalIntegrable 0 1)
      rw [h]
      ext k; fin_cases k <;> simp [corridorQuarticTraj]
    rw [← hq]
    exact intervalIntegral.integral_congr_Ioo_of_le (by norm_num) fun t ht ↦ by
      dsimp only [u_b]
      rw [brokenSourceTailCtrl_def, ite_eq_left ht.2]
  have hint_12 : ∫ t in (1 : ℝ)..2, u_b t = !₂[2, 0] := by
    have hc : ∫ _ in (1 : ℝ)..2, (!₂[2, 0] : Workspace2D) = !₂[2, 0] := by
      rw [intervalIntegral.integral_const, show (2 : ℝ) - 1 = 1 from by norm_num, one_smul]
    rw [← hc]
    exact intervalIntegral.integral_congr_Ioo_of_le (by norm_num) fun t ht ↦ by
      dsimp only [u_b]
      rw [brokenSourceTailCtrl_def, ite_eq_right (not_lt.mpr ht.1.le),
        ite_eq_left (by linarith [ht.2])]
      simp [corridorWindowCtrl]
  have hint_23 : ∫ t in (2 : ℝ)..3, u_b t = (3 / 4 : ℝ) • !₂[1, 0] := by
    have hq : ∫ t in (1 : ℝ)..2, corridorQuarticCtrl 0 t = (3 / 4 : ℝ) • !₂[1, 0] := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := 1) (b := 2) (f := corridorQuarticTraj 0) (f' := corridorQuarticCtrl 0)
        (fun t _ ↦ corridorQuarticTraj_hasDerivAt 0 t)
        (((continuous_id.div_const 2).smul continuous_const).intervalIntegrable 1 2)
      rw [h]
      ext k; fin_cases k <;> simp [corridorQuarticTraj]; norm_num
    have hc : ∫ t in (2 : ℝ)..3, u_b t = ∫ t in (2 : ℝ)..3, corridorQuarticCtrl 0 (t - 1) :=
      intervalIntegral.integral_congr_Ioo_of_le (by norm_num) fun t ht ↦ by
        dsimp only [u_b]
        rw [brokenSourceTailCtrl_of_gt _ _ (by norm_num) (by linarith [ht.1])]
        norm_num
    rw [hc, intervalIntegral.integral_comp_sub_right (corridorQuarticCtrl 0) 1]
    norm_num [hq]
  have hint_03 : ∫ t in (0 : ℝ)..3, u_b t = !₂[3, 0] := by
    have h12 : IntervalIntegrable u_b volume 0 1 :=
      hint_u.mono_set (by rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
                          exact Icc_subset_Icc_right (by norm_num))
    have h23 : IntervalIntegrable u_b volume 1 2 :=
      hint_u.mono_set (by rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
                          exact Icc_subset_Icc (by norm_num) (by norm_num))
    have h34 : IntervalIntegrable u_b volume 2 3 :=
      hint_u.mono_set (by rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
                          exact Icc_subset_Icc_left (by norm_num))
    rw [← intervalIntegral.integral_add_adjacent_intervals (h12.trans h23) h34,
      ← intervalIntegral.integral_add_adjacent_intervals h12 h23,
      hint_01, hint_12, hint_23]
    ext k; fin_cases k <;> norm_num
  have hx0_at_3 : (x0 3) 0 = 1 := by
    have hsub := congr_arg (fun v : Workspace2D ↦ v (0 : Fin 2)) hftc
    rw [hint_03, PiLp.sub_apply] at hsub
    have hi : (x0 0) (0 : Fin 2) = -2 := by
      change (x_broken 0 0) (0 : Fin 2) = -2
      rw [hx0_init, twoAgentCorridor_initState_zero]
      simp
    simp only [Matrix.cons_val_zero] at hsub
    linarith
  have hg : (x0 3) (0 : Fin 2) = 2 := by
    change (x_broken 0 3) (0 : Fin 2) = 2
    rw [hx0_goal, twoAgentCorridor_goalState_zero]
    simp
  linarith

end ErratumCounterexample

end Papers.arxiv_2605_02019
