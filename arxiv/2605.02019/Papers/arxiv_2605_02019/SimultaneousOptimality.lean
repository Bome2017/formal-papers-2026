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

public import Papers.arxiv_2605_02019.SimultaneousArrival

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimality and Non-Optimality Conditions for Time-Reversed Simultaneous Arrival

Formalizes the backward objective `\tilde{J}`, Lemma 2 (non-optimality in general), Theorem 3
(`\label{th:optimality}`, optimality under zero waiting cost), and Theorem 4 (optimality for
minimum-time / constant-cost objectives via minimax backward optimization) from Section III.B of
Hellander and Axehill (`arXiv:2605.02019`).

## Main declarations

- `tildeAgentCost`, `tildeCost`, `tildeCost_reversed_eq_totalCost`, `IsBackwardExtendedOptimal`:
  backward objective `\tilde{J}` (eq. `(7)`), cost invariance under simultaneous-arrival
  reversal, and global backward optimality.
- `lemma2Prim1`, `lemma2Prim2`, `lemma2PrimWait`, `lemma2_primitive_counterexample`,
  `lemma2MampProblem`, `lemma2_mamp_not_optimal`: Lemma 2 non-optimality on both the discrete
  `MotionPrimitive` example (`27 < 28` vs `32 < 33`) and a continuous-time `MampProblem 2` where
  every backward-optimal plan produces a strictly suboptimal simultaneous-arrival trajectory.
- `zero_wait_integral_of_pointwise`, `alg2_agentCost_eq_tildeCost`, `alg2_totalCost_eq_tildeCost`,
  `alg2_optimal_of_zero_wait_cost`, `theorem3Problem`, `theorem3_unequalHorizon_witness`:
  Theorem 3 optimality under zero waiting cost at `x_{s, i}`, plus a
  concrete unequal-horizon (`t_f = (4, 2)`) witness.
- `minimaxTildeCost`, `minimaxTildeCost_const_cost`, `IsBackwardMinimaxOptimal`,
  `alg2_optimal_of_const_cost`, `theorem4Problem`, `theorem4_corridor_witness`: Theorem 4
  minimum-time / constant-cost optimality via minimax backward objective `\max_i \tilde{J}_i`,
  plus a concrete corridor witness where zero-wait-cost fails (`l = 1 ≠ 0`) yet Algorithm 2
  remains globally optimal.

## Source correspondence

Formalizes Section III.B (`search.tex`, lines 54–110):
- Eq. `(7)` and Lemma 2 (`search.tex:58-79`): `tildeCost`, `lemma2_primitive_counterexample`,
  `lemma2_mamp_not_optimal`.
- Theorem 3 (`\label{th:optimality}`, `search.tex:81-100`): `alg2_agentCost_eq_tildeCost`,
  `alg2_totalCost_eq_tildeCost`, `alg2_optimal_of_zero_wait_cost`.
- Theorem 4 (`search.tex:104-110`): `minimaxTildeCost`, `IsBackwardMinimaxOptimal`,
  `alg2_optimal_of_const_cost`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_02019

open MeasureTheory Set

/-! ### Backward cost functional, discrepancy, and Lemma 2 -/

section CostDiscrepancyAndLemma2

/-- Individual backward agent cost `\tilde{J}_i = ∫_0^{t_{f, i}} l(x_{rev, i}(t), u_{rev, i}(t))`
(eq. `(7)` in `search.tex:60`). -/
noncomputable def tildeAgentCost {K : ℕ} (P : MampProblem K) (i : Fin K) (t_f : ℝ)
    (x_rev : ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u_rev : ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))) : ℝ :=
  P.agentCost i 0 t_f x_rev u_rev

@[simp, grind =]
lemma tildeAgentCost_apply {K : ℕ} (P : MampProblem K) (i : Fin K) (t_f : ℝ)
    (x_rev : ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u_rev : ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))) :
    tildeAgentCost P i t_f x_rev u_rev =
      ∫ t in (0 : ℝ)..t_f, (P.agent i).runningCost (x_rev t) (u_rev t) :=
  P.agentCost_apply i 0 t_f x_rev u_rev

/-- Total backward objective `\tilde{J} = ∑ i, \tilde{J}_i` minimized by the backward solver
(`search.tex:62`). -/
noncomputable def tildeCost {K : ℕ} (P : MampProblem K) (t_f : Fin K → ℝ)
    (x_rev : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u_rev : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))) : ℝ :=
  ∑ i : Fin K, tildeAgentCost P i (t_f i) (x_rev i) (u_rev i)

lemma tildeCost_def {K : ℕ} (P : MampProblem K) (t_f : Fin K → ℝ)
    (x_rev : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u_rev : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))) :
    tildeCost P t_f x_rev u_rev =
      ∑ i : Fin K, tildeAgentCost P i (t_f i) (x_rev i) (u_rev i) := rfl

@[simp, grind =]
lemma tildeCost_apply {K : ℕ} (P : MampProblem K) (t_f : Fin K → ℝ)
    (x_rev : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u_rev : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))) :
    tildeCost P t_f x_rev u_rev =
      ∑ i : Fin K, ∫ t in (0 : ℝ)..t_f i, (P.agent i).runningCost (x_rev i t) (u_rev i t) := by
  simp [tildeCost_def]

/-- Reversing a simultaneous-arrival trajectory pair on `[0, T]` preserves total running cost
unconditionally: `\tilde{J}(x_rev, u_rev, T) = J(x, u, T)`. -/
theorem tildeCost_reversed_eq_totalCost {K : ℕ} (P : MampProblem K) (T : ℝ)
    (x : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))) :
    tildeCost P (fun _ ↦ T)
        (fun i ↦ timeReversedTraj T (x i)) (fun i ↦ timeReversedCtrl T (u i)) =
      P.totalCost 0 T x u := by
  simp only [tildeCost_apply, MampProblem.totalCost_apply, timeReversedTraj_apply,
    timeReversedCtrl_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa only [sub_zero, sub_self] using
    intervalIntegral.integral_comp_sub_left (a := 0) (b := T)
      (fun s ↦ (P.agent i).runningCost (x i s) (u i s)) T

/-- Global optimality for the backward MAMP problem under `tildeCost` and goal-extended collision
avoidance. -/
def IsBackwardExtendedOptimal {K : ℕ} [NeZero K] (P : MampProblem K) (t_f : Fin K → ℝ)
    (x_rev : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u_rev : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))) : Prop :=
  IsBackwardExtendedFeasible P t_f x_rev u_rev ∧
    ∀ (t_f' : Fin K → ℝ)
      (x_rev' : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
      (u_rev' : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))),
      IsBackwardExtendedFeasible P t_f' x_rev' u_rev' →
        tildeCost P t_f x_rev u_rev ≤ tildeCost P t_f' x_rev' u_rev'

@[simp, grind =]
lemma isBackwardExtendedOptimal_iff {K : ℕ} [NeZero K] (P : MampProblem K) (t_f : Fin K → ℝ)
    (x_rev : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u_rev : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))) :
    IsBackwardExtendedOptimal P t_f x_rev u_rev ↔
      IsBackwardExtendedFeasible P t_f x_rev u_rev ∧
        ∀ (t_f' : Fin K → ℝ)
          (x_rev' : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
          (u_rev' : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))),
          IsBackwardExtendedFeasible P t_f' x_rev' u_rev' →
            tildeCost P t_f x_rev u_rev ≤ tildeCost P t_f' x_rev' u_rev' := Iff.rfl

private lemma boxFootprint_disjoint_of_y {x y : Workspace2D}
    (hx : x (1 : Fin 2) = 3) (hy : y (1 : Fin 2) = -3) :
    Disjoint {q : Workspace2D | |q 0 - x 0| ≤ 1 / 2 ∧ |q 1 - x 1| ≤ 1 / 2}
      {q : Workspace2D | |q 0 - y 0| ≤ 1 / 2 ∧ |q 1 - y 1| ≤ 1 / 2} := by
  refine Set.disjoint_left.mpr fun q hq1 hq2 ↦ ?_
  rcases abs_le.mp hq1.2 with ⟨_, _⟩; rcases abs_le.mp hq2.2 with ⟨_, _⟩; linarith

/-! #### Discrete `MotionPrimitive` example for Lemma 2 (`search.tex:77-79`) -/

/-- Forward primitive `p₁` from `search.tex:77`: displacement `2`, duration `6`, cost `9`. -/
noncomputable def lemma2Prim1 : MotionPrimitive 2 1 where
  δx := 2
  δy := 0
  duration := 6
  duration_nonneg := by norm_num
  cells := [⟨0, 0, 0, 2, false⟩, ⟨1, 0, 2, 2, false⟩, ⟨2, 0, 4, 2, true⟩]
  stateTraj := fun τ ↦ !₂[τ / 3, 0]
  ctrlTraj := fun _ ↦ !₂[1 / 3]
  cost := 9

/-- Forward primitive `p₂` from `search.tex:77`: displacement `1`, duration `4`, cost `5`. -/
noncomputable def lemma2Prim2 : MotionPrimitive 2 1 where
  δx := 1
  δy := 0
  duration := 4
  duration_nonneg := by norm_num
  cells := [⟨0, 0, 0, 2, false⟩, ⟨1, 0, 2, 2, true⟩]
  stateTraj := fun τ ↦ !₂[τ / 4, 0]
  ctrlTraj := fun _ ↦ !₂[1 / 4]
  cost := 5

/-- Wait primitive `p_w` from `search.tex:77`: zero displacement, duration `1`, cost `1`. -/
noncomputable def lemma2PrimWait : MotionPrimitive 2 1 where
  δx := 0
  δy := 0
  duration := 1
  duration_nonneg := by norm_num
  cells := [⟨0, 0, 0, 1, true⟩]
  stateTraj := fun _ ↦ !₂[0, 0]
  ctrlTraj := fun _ ↦ !₂[0]
  cost := 1

theorem lemma2Prim1_wellFormed : lemma2Prim1.WellFormed := by
  intro c hc
  simp only [lemma2Prim1, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;>
    simp [SweptCell.wellFormed_def, lemma2Prim1] <;> norm_num

theorem lemma2Prim2_wellFormed : lemma2Prim2.WellFormed := by
  intro c hc
  simp only [lemma2Prim2, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> simp [SweptCell.wellFormed_def, lemma2Prim2] <;> norm_num

theorem lemma2PrimWait_wellFormed : lemma2PrimWait.WellFormed := by
  intro c hc
  simp only [lemma2PrimWait, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  simp [SweptCell.wellFormed_def, lemma2PrimWait]

/-- Total duration of a primitive sequence. -/
def primitivePlanDuration {n m : ℕ} (ps : List (MotionPrimitive n m)) : ℝ :=
  (ps.map MotionPrimitive.duration).sum

/-- Total execution cost of a primitive sequence. -/
def primitivePlanCost {n m : ℕ} (ps : List (MotionPrimitive n m)) : ℝ :=
  (ps.map MotionPrimitive.cost).sum

/-- Net x-displacement of a primitive sequence. -/
def primitivePlanDispX {n m : ℕ} (ps : List (MotionPrimitive n m)) : ℝ :=
  (ps.map MotionPrimitive.δx).sum

/-- **Lemma 2 discrete primitive witness (`search.tex:77-79`)**:
Plan 1 (agent A `[p₁, p₁]`, agent B `6 * p_w ++ [p₁]`) achieves backward cost `27` and forward
simultaneous cost `33` at horizon `12`, whereas Plan 2 (agent A `[p₁, p₁]`, agent B
`4 * p_w ++ [p₂, p₂]`) has larger backward cost `28` (`27 < 28`) yet strictly smaller forward
simultaneous cost `32` (`32 < 33`). -/
theorem lemma2_primitive_counterexample :
    let planA := [lemma2Prim1, lemma2Prim1]
    let planB1Back := [lemma2Prim1.reverse]
    let planB1Fwd := List.replicate 6 lemma2PrimWait ++ [lemma2Prim1]
    let planB2Back := [lemma2Prim2.reverse, lemma2Prim2.reverse]
    let planB2Fwd := List.replicate 4 lemma2PrimWait ++ [lemma2Prim2, lemma2Prim2]
    primitivePlanDispX planA = 4 ∧
      primitivePlanDispX planB1Fwd = 2 ∧
      primitivePlanDispX planB2Fwd = 2 ∧
      primitivePlanDuration planA = 12 ∧
      primitivePlanDuration planB1Fwd = 12 ∧
      primitivePlanDuration planB2Fwd = 12 ∧
      primitivePlanCost planA + primitivePlanCost planB1Back = 27 ∧
      primitivePlanCost planA + primitivePlanCost planB2Back = 28 ∧
      primitivePlanCost planA + primitivePlanCost planB1Fwd = 33 ∧
      primitivePlanCost planA + primitivePlanCost planB2Fwd = 32 ∧
      (primitivePlanCost planA + primitivePlanCost planB1Back <
        primitivePlanCost planA + primitivePlanCost planB2Back) ∧
      (primitivePlanCost planA + primitivePlanCost planB2Fwd <
        primitivePlanCost planA + primitivePlanCost planB1Fwd) := by
  dsimp only
  simp only [primitivePlanDispX, primitivePlanDuration, primitivePlanCost,
    List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    MotionPrimitive.reverse_cost, lemma2Prim1, lemma2Prim2, lemma2PrimWait]
  norm_num

/-! #### Continuous-time `MampProblem` proof of Lemma 2 (`search.tex:72-74`) -/

/-- Two-dimensional integrator agent with quadratic running cost `l(x, u) = 1 + 4 ‖u‖²`. -/
noncomputable def quadCostAgent (Ω : Set (EuclideanSpace ℝ (Fin 2))) : AgentDynamics 2 2 where
  f _ u := u
  controlSet := Ω
  footprint x := {q : Workspace2D | |q 0 - x 0| ≤ 1 / 2 ∧ |q 1 - x 1| ≤ 1 / 2}
  runningCost _ u := 1 + 4 * ‖u‖ ^ 2

private lemma mem_quadFootprint_iff (Ω : Set (EuclideanSpace ℝ (Fin 2))) (x q : Workspace2D) :
    q ∈ (quadCostAgent Ω).footprint x ↔ |q 0 - x 0| ≤ 1 / 2 ∧ |q 1 - x 1| ≤ 1 / 2 :=
  Iff.rfl

/-- Two-agent MAMP instance where every `tildeCost`-optimal backward plan yields a strictly
suboptimal simultaneous-arrival forward plan (`56` backward cost vs `27664/369 > 218/3`). -/
noncomputable def lemma2MampProblem : MampProblem 2 where
  workspace := Set.univ
  obstacle := {q : Workspace2D | |q 0| ≤ 1 ∧ |q 1| ≤ 1}
  obstacle_subset := Set.subset_univ _
  stateDim _ := 2
  controlDim _ := 2
  agent i := if i = 0 then quadCostAgent {u | ‖u‖ ≤ 1} else quadCostAgent Set.univ
  initState i := if i = 0 then !₂[0, 3] else !₂[0, -3]
  goalState i := if i = 0 then !₂[12, 3] else !₂[2, -3]

private lemma lemma2MampProblem_agent (i : Fin 2) :
    lemma2MampProblem.agent i =
      if i = 0 then quadCostAgent {u | ‖u‖ ≤ 1} else quadCostAgent Set.univ := rfl
private lemma lemma2MampProblem_initState (i : Fin 2) :
    lemma2MampProblem.initState i = if i = 0 then !₂[0, 3] else !₂[0, -3] := rfl
private lemma lemma2MampProblem_goalState (i : Fin 2) :
    lemma2MampProblem.goalState i = if i = 0 then !₂[12, 3] else !₂[2, -3] := rfl

/-- Backward reference trajectory for `lemma2MampProblem` on `[0, 24]` and `[0, 4]`. -/
noncomputable def lemma2BackTraj (i : Fin 2) (s : ℝ) : Workspace2D :=
  if i = 0 then !₂[12 - s / 2, 3] else !₂[2 - s / 2, -3]

/-- Backward reference control for `lemma2MampProblem`. -/
noncomputable def lemma2BackCtrl (_ : Fin 2) (_ : ℝ) : Workspace2D :=
  !₂[1 / 2, 0]

/-- Forward simultaneous-arrival comparison trajectory on `[0, 24]` with cost `218 / 3 < 56`. -/
noncomputable def lemma2SimTraj (i : Fin 2) (t : ℝ) : Workspace2D :=
  if i = 0 then !₂[t / 2, 3] else !₂[t / 12, -3]

/-- Forward simultaneous-arrival comparison control on `[0, 24]`. -/
noncomputable def lemma2SimCtrl (i : Fin 2) (_ : ℝ) : Workspace2D :=
  if i = 0 then !₂[1 / 2, 0] else !₂[1 / 12, 0]

private lemma norm_basis0_mul (c : ℝ) : ‖(!₂[c, 0] : Workspace2D)‖ = |c| := by
  have hsq : ∑ k : Fin 2, ‖(!₂[c, 0] : Workspace2D) k‖ ^ 2 = c ^ 2 := by
    rw [Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  rw [EuclideanSpace.norm_eq, hsq, Real.sqrt_sq_eq_abs]

private lemma lemma2BackTraj_hasDerivAt (i : Fin 2) (s : ℝ) :
    HasDerivAt (lemma2BackTraj i) (-lemma2BackCtrl i s) s := by
  have hctrl : -lemma2BackCtrl i s = !₂[-1 / 2, 0] := by
    ext k; fin_cases k <;> simp [lemma2BackCtrl]; norm_num
  rw [hctrl]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · have heq : lemma2BackTraj 0 = fun t : ℝ ↦ !₂[12, 3] + t • !₂[-1 / 2, 0] := by
      ext t k; fin_cases k <;> simp [lemma2BackTraj]; ring
    rw [heq, hasDerivAt_iff_hasFDerivAt]
    convert (((ContinuousLinearMap.id ℝ ℝ).smulRight
      (!₂[-1 / 2, 0] : Workspace2D)).hasFDerivAt.const_add (!₂[12, 3] : Workspace2D)) using 1 <;>
      · ext x; simp
  · have heq : lemma2BackTraj 1 = fun t : ℝ ↦ !₂[2, -3] + t • !₂[-1 / 2, 0] := by
      ext t k; fin_cases k <;> simp [lemma2BackTraj]; ring
    rw [heq, hasDerivAt_iff_hasFDerivAt]
    convert (((ContinuousLinearMap.id ℝ ℝ).smulRight
      (!₂[-1 / 2, 0] : Workspace2D)).hasFDerivAt.const_add (!₂[2, -3] : Workspace2D)) using 1 <;>
      · ext x; simp

private lemma lemma2SimTraj_hasDerivAt (i : Fin 2) (t : ℝ) :
    HasDerivAt (lemma2SimTraj i) (lemma2SimCtrl i t) t := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · have heq : lemma2SimTraj 0 = fun s : ℝ ↦ !₂[0, 3] + s • !₂[1 / 2, 0] := by
      ext s k; fin_cases k <;> simp [lemma2SimTraj]; ring
    have hctrl : lemma2SimCtrl 0 t = !₂[1 / 2, 0] := ite_eq_left rfl
    rw [heq, hctrl, hasDerivAt_iff_hasFDerivAt]
    convert (((ContinuousLinearMap.id ℝ ℝ).smulRight
      (!₂[1 / 2, 0] : Workspace2D)).hasFDerivAt.const_add (!₂[0, 3] : Workspace2D)) using 1 <;>
      · ext x; simp
  · have heq : lemma2SimTraj 1 = fun s : ℝ ↦ !₂[0, -3] + s • !₂[1 / 12, 0] := by
      ext s k; fin_cases k <;> simp [lemma2SimTraj]; ring
    have hctrl : lemma2SimCtrl 1 t = !₂[1 / 12, 0] := ite_eq_right one_ne_zero
    rw [heq, hctrl, hasDerivAt_iff_hasFDerivAt]
    convert (((ContinuousLinearMap.id ℝ ℝ).smulRight
      (!₂[1 / 12, 0] : Workspace2D)).hasFDerivAt.const_add (!₂[0, -3] : Workspace2D)) using 1 <;>
      · ext x; simp

private lemma quadCost_integral_lower_bound {T r : ℝ} (hT : 0 ≤ T)
    {u : ℝ → Workspace2D}
    (hu_int : IntervalIntegrable u volume 0 T)
    (hl_int : IntervalIntegrable (fun s ↦ 1 + 4 * ‖u s‖ ^ 2) volume 0 T) :
    (1 - 4 * r ^ 2) * T + 8 * r * ∫ s in (0 : ℝ)..T, ‖u s‖ ≤
      ∫ s in (0 : ℝ)..T, (1 + 4 * ‖u s‖ ^ 2) := by
  have hint_lhs : IntervalIntegrable (fun s ↦ (1 - 4 * r ^ 2) + 8 * r * ‖u s‖) volume 0 T :=
    intervalIntegrable_const.add (hu_int.norm.const_mul (8 * r))
  have hmono := intervalIntegral.integral_mono_on hT hint_lhs hl_int fun s _ ↦ by
    have hsq : 0 ≤ 4 * (‖u s‖ - r) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    linarith
  rw [intervalIntegral.integral_add intervalIntegrable_const (hu_int.norm.const_mul (8 * r)),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, intervalIntegral.integral_const_mul]
    at hmono
  linarith

private lemma lemma2_agent_back_displacement_bound {i : Fin 2} {T : ℝ}
    {x_rev u_rev : ℝ → Workspace2D}
    (hback : (backwardMampProblem lemma2MampProblem).IsAgentTrajFeasible i 0 T x_rev u_rev) :
    0 ≤ T ∧
      ‖(if i = (0 : Fin 2) then (!₂[0, 3] : Workspace2D) else !₂[0, -3]) -
        (if i = (0 : Fin 2) then (!₂[12, 3] : Workspace2D) else !₂[2, -3])‖ ≤
        ∫ s in (0 : ℝ)..T, ‖u_rev s‖ := by
  obtain ⟨hT, ⟨hinit, hcont, -, hf_int, -, F, hderiv⟩, hgoal, -⟩ := hback
  have hf_eq : (fun s ↦ ((backwardMampProblem lemma2MampProblem).agent i).f
      (x_rev s) (u_rev s)) = fun s ↦ -u_rev s := by
    ext s; obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · rfl
    · rfl
  rw [hf_eq] at hf_int
  have hinit' : x_rev 0 = if i = (0 : Fin 2) then !₂[12, 3] else !₂[2, -3] := hinit
  have hgoal' : x_rev T = if i = (0 : Fin 2) then !₂[0, 3] else !₂[0, -3] := hgoal
  have hint_eq : ∫ s in (0 : ℝ)..T, -u_rev s =
      (if i = (0 : Fin 2) then !₂[0, 3] else !₂[0, -3]) -
        (if i = (0 : Fin 2) then !₂[12, 3] else !₂[2, -3]) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset
      ((uIcc_of_le hT).symm ▸ hcont)
      (fun s hs ↦ by
        rw [min_eq_left hT, max_eq_right hT] at hs
        have hd := hderiv s hs
        change HasDerivAt x_rev (((backwardMampProblem lemma2MampProblem).agent i).f
          (x_rev s) (u_rev s)) s at hd
        rw [congrFun hf_eq s] at hd
        exact hd)
      hf_int
    have hsub : x_rev T - x_rev 0 =
        (if i = (0 : Fin 2) then (!₂[0, 3] : Workspace2D) else !₂[0, -3]) -
          (if i = (0 : Fin 2) then !₂[12, 3] else !₂[2, -3]) := by
      rw [hinit', hgoal']
    exact hftc.trans hsub
  refine ⟨hT, ?_⟩
  have hnorm_eq :
      ‖(if i = (0 : Fin 2) then (!₂[0, 3] : Workspace2D) else !₂[0, -3]) -
        (if i = (0 : Fin 2) then !₂[12, 3] else !₂[2, -3])‖ =
        ‖∫ s in (0 : ℝ)..T, -u_rev s‖ := congrArg norm hint_eq.symm
  rw [hnorm_eq]
  simpa only [norm_neg] using
    (intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := fun s ↦ -u_rev s) hT)

private lemma lemma2_back_feasible_and_cost :
    IsBackwardExtendedFeasible lemma2MampProblem ![24, 4] lemma2BackTraj lemma2BackCtrl ∧
      tildeCost lemma2MampProblem ![24, 4] lemma2BackTraj lemma2BackCtrl = 56 := by
  refine ⟨⟨fun i ↦ ?_, ?_⟩, ?_⟩
  · have hT : 0 ≤ (![24, 4] : Fin 2 → ℝ) i := by fin_cases i <;> norm_num
    refine ⟨hT, ⟨?_, ?_, fun s _ ↦ ?_, ?_, ?_, ∅, fun s _ ↦ ?_⟩, ?_, ?_⟩
    · rw [backwardMampProblem_initState, lemma2MampProblem_goalState]
      obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · ext k; fin_cases k <;> simp [lemma2BackTraj]
      · ext k; fin_cases k <;> simp [lemma2BackTraj]
    · exact (continuous_iff_continuousAt.mpr fun s ↦
        (lemma2BackTraj_hasDerivAt i s).continuousAt).continuousOn
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · change ‖lemma2BackCtrl 0 s‖ ≤ 1
        simp only [lemma2BackCtrl, norm_basis0_mul]; norm_num
      · exact Set.mem_univ _
    · have heq : (fun s ↦ ((backwardMampProblem lemma2MampProblem).agent i).f
          (lemma2BackTraj i s) (lemma2BackCtrl i s)) =
          fun _ ↦ -!₂[(1 : ℝ) / 2, 0] := by
        ext s k
        obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
        · rfl
        · rfl
      rw [heq]
      exact (continuous_const (y := -!₂[(1 : ℝ) / 2, 0])).intervalIntegrable (μ := volume) 0 _
    · have heq : (fun s ↦ ((backwardMampProblem lemma2MampProblem).agent i).runningCost
          (lemma2BackTraj i s) (lemma2BackCtrl i s)) = fun _ ↦ (2 : ℝ) := by
        ext s
        obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
        · change 1 + 4 * ‖lemma2BackCtrl 0 s‖ ^ 2 = 2
          simp [lemma2BackCtrl, norm_basis0_mul]; norm_num
        · change 1 + 4 * ‖lemma2BackCtrl 1 s‖ ^ 2 = 2
          simp [lemma2BackCtrl, norm_basis0_mul]; norm_num
      rw [heq]
      exact (continuous_const (y := (2 : ℝ))).intervalIntegrable (μ := volume) 0 _
    · change HasDerivAt (lemma2BackTraj i)
        (((backwardMampProblem lemma2MampProblem).agent i).f
          (lemma2BackTraj i s) (lemma2BackCtrl i s)) s
      have hfeq : ((backwardMampProblem lemma2MampProblem).agent i).f
          (lemma2BackTraj i s) (lemma2BackCtrl i s) = -lemma2BackCtrl i s := by
        obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
        · rfl
        · rfl
      rw [hfeq]
      exact lemma2BackTraj_hasDerivAt i s
    · rw [backwardMampProblem_goalState, lemma2MampProblem_initState]
      obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · ext k; fin_cases k <;> simp [lemma2BackTraj]; norm_num
      · ext k; fin_cases k <;> simp [lemma2BackTraj]; norm_num
    · intro s _
      refine (MampProblem.mem_freeSpace_iff (backwardMampProblem lemma2MampProblem) i _).mpr ?_
      refine ⟨Set.subset_univ _, Set.disjoint_left.mpr fun q hq hq_obs ↦ ?_⟩
      change |q 0| ≤ 1 ∧ |q 1| ≤ 1 at hq_obs
      obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · change |q 0 - (lemma2BackTraj 0 s) 0| ≤ 1 / 2 ∧
            |q 1 - (lemma2BackTraj 0 s) 1| ≤ 1 / 2 at hq
        have hy : (lemma2BackTraj 0 s) 1 = 3 := by simp [lemma2BackTraj]
        rcases abs_le.mp hq.2 with ⟨_, _⟩; rcases abs_le.mp hq_obs.2 with ⟨_, _⟩; linarith
      · change |q 0 - (lemma2BackTraj 1 s) 0| ≤ 1 / 2 ∧
            |q 1 - (lemma2BackTraj 1 s) 1| ≤ 1 / 2 at hq
        have hy : (lemma2BackTraj 1 s) 1 = -3 := by simp [lemma2BackTraj]
        rcases abs_le.mp hq.2 with ⟨_, _⟩; rcases abs_le.mp hq_obs.2 with ⟨_, _⟩; linarith
  · intro i j hij s _
    have happ0 := extendedBackwardState_apply lemma2MampProblem lemma2BackTraj ![24, 4] 0 s
    have hy0 : ((extendedBackwardState lemma2MampProblem lemma2BackTraj ![24, 4] 0 s :
        Workspace2D) (1 : Fin 2)) = 3 := by
      calc ((extendedBackwardState lemma2MampProblem lemma2BackTraj ![24, 4] 0 s :
              Workspace2D) (1 : Fin 2))
          = ((if (![24, 4] : Fin 2 → ℝ) 0 < s then lemma2MampProblem.initState 0
              else lemma2BackTraj 0 s) : Workspace2D) (1 : Fin 2) :=
            congrArg (fun v : Workspace2D ↦ v (1 : Fin 2)) happ0
        _ = 3 := by rw [lemma2MampProblem_initState]; split_ifs <;> simp_all [lemma2BackTraj]
    have happ1 := extendedBackwardState_apply lemma2MampProblem lemma2BackTraj ![24, 4] 1 s
    have hy1 : ((extendedBackwardState lemma2MampProblem lemma2BackTraj ![24, 4] 1 s :
        Workspace2D) (1 : Fin 2)) = -3 := by
      calc ((extendedBackwardState lemma2MampProblem lemma2BackTraj ![24, 4] 1 s :
              Workspace2D) (1 : Fin 2))
          = ((if (![24, 4] : Fin 2 → ℝ) 1 < s then lemma2MampProblem.initState 1
              else lemma2BackTraj 1 s) : Workspace2D) (1 : Fin 2) :=
            congrArg (fun v : Workspace2D ↦ v (1 : Fin 2)) happ1
        _ = -3 := by rw [lemma2MampProblem_initState]; split_ifs <;> simp_all [lemma2BackTraj]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      · exact absurd rfl hij
      · exact boxFootprint_disjoint_of_y hy0 hy1
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      · exact (boxFootprint_disjoint_of_y hy0 hy1).symm
      · exact absurd rfl hij
  · change (∑ i : Fin 2, tildeAgentCost lemma2MampProblem i ((![24, 4] : Fin 2 → ℝ) i)
        (lemma2BackTraj i) (lemma2BackCtrl i)) = 56
    rw [Fin.sum_univ_two,
      tildeAgentCost_apply lemma2MampProblem 0 (![24, 4] 0) (lemma2BackTraj 0) (lemma2BackCtrl 0),
      tildeAgentCost_apply lemma2MampProblem 1 (![24, 4] 1) (lemma2BackTraj 1) (lemma2BackCtrl 1)]
    have hc : ∀ i : Fin 2, ∀ s : ℝ,
        (lemma2MampProblem.agent i).runningCost (lemma2BackTraj i s) (lemma2BackCtrl i s) = 2 := by
      intro i s; obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · simp [lemma2MampProblem_agent, quadCostAgent, lemma2BackCtrl, norm_basis0_mul]; norm_num
      · simp [lemma2MampProblem_agent, quadCostAgent, lemma2BackCtrl, norm_basis0_mul]; norm_num
    simp [hc]; norm_num

private lemma lemma2_sim_feasible_and_cost :
    lemma2MampProblem.IsSimArrivalFeasible 0 24 lemma2SimTraj lemma2SimCtrl ∧
      lemma2MampProblem.totalCost 0 24 lemma2SimTraj lemma2SimCtrl = 218 / 3 := by
  refine ⟨⟨by norm_num, fun i ↦ ?_, fun i j hij t _ ↦ ?_⟩, ?_⟩
  · refine ⟨by norm_num, ⟨?_, ?_, fun t _ ↦ ?_, ?_, ?_, ∅, fun t _ ↦ ?_⟩, ?_, ?_⟩
    · rw [lemma2MampProblem_initState]
      obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · ext k; fin_cases k <;> simp [lemma2SimTraj]
      · ext k; fin_cases k <;> simp [lemma2SimTraj]
    · exact (continuous_iff_continuousAt.mpr fun t ↦
        (lemma2SimTraj_hasDerivAt i t).continuousAt).continuousOn
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · change ‖lemma2SimCtrl 0 t‖ ≤ 1
        simp only [lemma2SimCtrl, ↓reduceIte, norm_basis0_mul]; norm_num
      · exact Set.mem_univ _
    · have heq : (fun t ↦ (lemma2MampProblem.agent i).f (lemma2SimTraj i t) (lemma2SimCtrl i t)) =
          fun _ ↦ lemma2SimCtrl i 0 := by
        ext t; obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
        · simp [lemma2MampProblem_agent, quadCostAgent, lemma2SimCtrl]
        · simp [lemma2MampProblem_agent, quadCostAgent, lemma2SimCtrl]
      rw [heq]
      exact (continuous_const (y := lemma2SimCtrl i 0)).intervalIntegrable (μ := volume) 0 24
    · have heq : (fun t ↦ (lemma2MampProblem.agent i).runningCost
          (lemma2SimTraj i t) (lemma2SimCtrl i t)) =
          fun _ ↦ 1 + 4 * ‖lemma2SimCtrl i 0‖ ^ 2 := by
        ext t; obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
        · simp [lemma2MampProblem_agent, quadCostAgent, lemma2SimCtrl]
        · simp [lemma2MampProblem_agent, quadCostAgent, lemma2SimCtrl]
      rw [heq]
      exact (continuous_const (y := 1 + 4 * ‖lemma2SimCtrl i 0‖ ^ 2)).intervalIntegrable
        (μ := volume) 0 24
    · change HasDerivAt (lemma2SimTraj i)
        ((lemma2MampProblem.agent i).f (lemma2SimTraj i t) (lemma2SimCtrl i t)) t
      have hfeq : (lemma2MampProblem.agent i).f (lemma2SimTraj i t) (lemma2SimCtrl i t) =
          lemma2SimCtrl i t := by
        obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
        · rfl
        · rfl
      rw [hfeq]
      exact lemma2SimTraj_hasDerivAt i t
    · rw [lemma2MampProblem_goalState]
      obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · ext k; fin_cases k <;> simp [lemma2SimTraj]; norm_num
      · ext k; fin_cases k <;> simp [lemma2SimTraj]; norm_num
    · intro t _
      refine (MampProblem.mem_freeSpace_iff lemma2MampProblem i _).mpr ?_
      refine ⟨Set.subset_univ _, Set.disjoint_left.mpr fun q hq hq_obs ↦ ?_⟩
      change |q 0| ≤ 1 ∧ |q 1| ≤ 1 at hq_obs
      obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · change |q 0 - (lemma2SimTraj 0 t) 0| ≤ 1 / 2 ∧
            |q 1 - (lemma2SimTraj 0 t) 1| ≤ 1 / 2 at hq
        have hy : (lemma2SimTraj 0 t) 1 = 3 := by simp [lemma2SimTraj]
        rcases abs_le.mp hq.2 with ⟨_, _⟩; rcases abs_le.mp hq_obs.2 with ⟨_, _⟩; linarith
      · change |q 0 - (lemma2SimTraj 1 t) 0| ≤ 1 / 2 ∧
            |q 1 - (lemma2SimTraj 1 t) 1| ≤ 1 / 2 at hq
        have hy : (lemma2SimTraj 1 t) 1 = -3 := by simp [lemma2SimTraj]
        rcases abs_le.mp hq.2 with ⟨_, _⟩; rcases abs_le.mp hq_obs.2 with ⟨_, _⟩; linarith
  · have hy0 : (lemma2SimTraj 0 t) (1 : Fin 2) = 3 := by simp [lemma2SimTraj]
    have hy1 : (lemma2SimTraj 1 t) (1 : Fin 2) = -3 := by simp [lemma2SimTraj]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      · exact absurd rfl hij
      · exact boxFootprint_disjoint_of_y hy0 hy1
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      · exact (boxFootprint_disjoint_of_y hy0 hy1).symm
      · exact absurd rfl hij
  · change (∑ i : Fin 2, lemma2MampProblem.agentCost i 0 24 (lemma2SimTraj i) (lemma2SimCtrl i)) =
        218 / 3
    rw [Fin.sum_univ_two,
      MampProblem.agentCost_apply lemma2MampProblem 0 0 24 (lemma2SimTraj 0) (lemma2SimCtrl 0),
      MampProblem.agentCost_apply lemma2MampProblem 1 0 24 (lemma2SimTraj 1) (lemma2SimCtrl 1)]
    have hc0 : ∀ t : ℝ,
        (lemma2MampProblem.agent 0).runningCost (lemma2SimTraj 0 t) (lemma2SimCtrl 0 t) = 2 := by
      intro t
      simp [lemma2MampProblem_agent, quadCostAgent, lemma2SimCtrl, norm_basis0_mul]; norm_num
    have hc1 : ∀ t : ℝ,
        (lemma2MampProblem.agent 1).runningCost (lemma2SimTraj 1 t) (lemma2SimCtrl 1 t) =
          37 / 36 := by
      intro t
      simp [lemma2MampProblem_agent, quadCostAgent, lemma2SimCtrl, norm_basis0_mul]; norm_num
    simp [hc0, hc1]; norm_num

/-- **Lemma 2 (`search.tex:72-74`) on continuous-time `MampProblem`**: there exists a two-agent
`MampProblem 2` admitting a globally `tildeCost`-optimal backward solution (with `tildeCost = 56`),
such that **every** globally `tildeCost`-optimal backward solution produces an Algorithm 2
simultaneous-arrival solution that is feasible yet **strictly suboptimal** for
`IsSimArrivalOptimal`. -/
theorem lemma2_mamp_not_optimal :
    (∃ (t_f : Fin 2 → ℝ)
        (x_rev : (i : Fin 2) → ℝ → EuclideanSpace ℝ (Fin (lemma2MampProblem.stateDim i)))
        (u_rev : (i : Fin 2) → ℝ →
          EuclideanSpace ℝ (Fin (lemma2MampProblem.controlDim i))),
        IsBackwardExtendedOptimal lemma2MampProblem t_f x_rev u_rev) ∧
      ∀ (t_f : Fin 2 → ℝ)
        (x_rev : (i : Fin 2) → ℝ → EuclideanSpace ℝ (Fin (lemma2MampProblem.stateDim i)))
        (u_rev : (i : Fin 2) → ℝ →
          EuclideanSpace ℝ (Fin (lemma2MampProblem.controlDim i))),
        IsBackwardExtendedOptimal lemma2MampProblem t_f x_rev u_rev →
          lemma2MampProblem.IsSimArrivalFeasible 0 (alg2Horizon t_f)
            (alg2State lemma2MampProblem.initState x_rev t_f)
            (alg2Ctrl u_rev t_f) ∧
          ¬ lemma2MampProblem.IsSimArrivalOptimal 0 (alg2Horizon t_f)
            (alg2State lemma2MampProblem.initState x_rev t_f)
            (alg2Ctrl u_rev t_f) := by
  have hlower : ∀ (t_f' : Fin 2 → ℝ) (x_rev' u_rev' : (i : Fin 2) → ℝ → Workspace2D),
      IsBackwardExtendedFeasible lemma2MampProblem t_f' x_rev' u_rev' →
      48 ≤ tildeAgentCost lemma2MampProblem 0 (t_f' 0) (x_rev' 0) (u_rev' 0) ∧
        8 ≤ tildeAgentCost lemma2MampProblem 1 (t_f' 1) (x_rev' 1) (u_rev' 1) ∧
        (tildeAgentCost lemma2MampProblem 0 (t_f' 0) (x_rev' 0) (u_rev' 0) ≤ 48 →
          960 / 41 ≤ t_f' 0) ∧
        (tildeAgentCost lemma2MampProblem 1 (t_f' 1) (x_rev' 1) (u_rev' 1) ≤ 8 →
          t_f' 1 ≤ 40 / 9) := by
    intro t_f' x_rev' u_rev' hfeas
    have hb0 := hfeas.1 0
    have hb1 := hfeas.1 1
    obtain ⟨hT0, hdisp0⟩ := lemma2_agent_back_displacement_bound hb0
    obtain ⟨hT1, hdisp1⟩ := lemma2_agent_back_displacement_bound hb1
    simp only [↓reduceIte, one_ne_zero] at hdisp0 hdisp1
    have hd0 : (12 : ℝ) ≤ ‖(!₂[0, 3] : Workspace2D) - !₂[12, 3]‖ := by
      have h0 : (((!₂[0, 3] : Workspace2D) - !₂[12, 3]) : EuclideanSpace ℝ (Fin 2)) (0 : Fin 2) =
          -12 := by change (0 : ℝ) - 12 = -12; norm_num
      calc (12 : ℝ) = |(-12 : ℝ)| := by norm_num
        _ = |(((!₂[0, 3] : Workspace2D) - !₂[12, 3]) : EuclideanSpace ℝ (Fin 2)) (0 : Fin 2)| := by
          rw [h0]
        _ ≤ ‖(!₂[0, 3] : Workspace2D) - !₂[12, 3]‖ :=
          PiLp.norm_apply_le ((!₂[0, 3] : Workspace2D) - !₂[12, 3]) (0 : Fin 2)
    have hd1 : (2 : ℝ) ≤ ‖(!₂[0, -3] : Workspace2D) - !₂[2, -3]‖ := by
      have h1 : (((!₂[0, -3] : Workspace2D) - !₂[2, -3]) : EuclideanSpace ℝ (Fin 2)) (0 : Fin 2) =
          -2 := by change (0 : ℝ) - 2 = -2; norm_num
      calc (2 : ℝ) = |(-2 : ℝ)| := by norm_num
        _ = |(((!₂[0, -3] : Workspace2D) - !₂[2, -3]) : EuclideanSpace ℝ (Fin 2)) (0 : Fin 2)| := by
          rw [h1]
        _ ≤ ‖(!₂[0, -3] : Workspace2D) - !₂[2, -3]‖ :=
          PiLp.norm_apply_le ((!₂[0, -3] : Workspace2D) - !₂[2, -3]) (0 : Fin 2)
    obtain ⟨-, ⟨-, -, -, hf_int0, hl_int0, -⟩, -⟩ := hb0
    obtain ⟨-, ⟨-, -, -, hf_int1, hl_int1, -⟩, -⟩ := hb1
    have hint_u0 : IntervalIntegrable (u_rev' 0) volume 0 (t_f' 0) := by
      have h0 : (fun s ↦ ((backwardMampProblem lemma2MampProblem).agent 0).f
          (x_rev' 0 s) (u_rev' 0 s)) = fun s ↦ -u_rev' 0 s := rfl
      rw [h0] at hf_int0
      have hneg : (-(fun s ↦ -u_rev' 0 s)) = u_rev' 0 := funext fun s ↦ neg_neg (u_rev' 0 s)
      exact hneg ▸ hf_int0.neg
    have hint_u1 : IntervalIntegrable (u_rev' 1) volume 0 (t_f' 1) := by
      have h1 : (fun s ↦ ((backwardMampProblem lemma2MampProblem).agent 1).f
          (x_rev' 1 s) (u_rev' 1 s)) = fun s ↦ -u_rev' 1 s := rfl
      rw [h1] at hf_int1
      have hneg : (-(fun s ↦ -u_rev' 1 s)) = u_rev' 1 := funext fun s ↦ neg_neg (u_rev' 1 s)
      exact hneg ▸ hf_int1.neg
    have hint_l0 : IntervalIntegrable (fun s ↦ 1 + 4 * ‖u_rev' 0 s‖ ^ 2) volume 0 (t_f' 0) :=
      hl_int0
    have hint_l1 : IntervalIntegrable (fun s ↦ 1 + 4 * ‖u_rev' 1 s‖ ^ 2) volume 0 (t_f' 1) :=
      hl_int1
    have hq0_half := quadCost_integral_lower_bound (r := 1 / 2) hT0 hint_u0 hint_l0
    have hq1_half := quadCost_integral_lower_bound (r := 1 / 2) hT1 hint_u1 hint_l1
    have hq0_hi := quadCost_integral_lower_bound (r := 21 / 40) hT0 hint_u0 hint_l0
    have hq1_lo := quadCost_integral_lower_bound (r := 2 / 5) hT1 hint_u1 hint_l1
    rw [tildeAgentCost_apply lemma2MampProblem 0 (t_f' 0) (x_rev' 0) (u_rev' 0),
      tildeAgentCost_apply lemma2MampProblem 1 (t_f' 1) (x_rev' 1) (u_rev' 1)]
    have hrc0 : ∀ t, (lemma2MampProblem.agent 0).runningCost (x_rev' 0 t) (u_rev' 0 t) =
        1 + 4 * ‖u_rev' 0 t‖ ^ 2 := fun _ ↦ rfl
    have hrc1 : ∀ t, (lemma2MampProblem.agent 1).runningCost (x_rev' 1 t) (u_rev' 1 t) =
        1 + 4 * ‖u_rev' 1 t‖ ^ 2 := fun _ ↦ rfl
    simp only [hrc0, hrc1]
    have hdisp0' : 12 ≤ ∫ s in (0 : ℝ)..t_f' 0, ‖u_rev' 0 s‖ := hd0.trans hdisp0
    have hdisp1' : 2 ≤ ∫ s in (0 : ℝ)..t_f' 1, ‖u_rev' 1 s‖ := hd1.trans hdisp1
    refine ⟨by linarith, by linarith, fun hc0 ↦ by linarith, fun hc1 ↦ by linarith⟩
  refine ⟨⟨![24, 4], lemma2BackTraj, lemma2BackCtrl, lemma2_back_feasible_and_cost.1,
      fun t_f' x_rev' u_rev' hfeas' ↦ ?_⟩, ?_⟩
  · obtain ⟨hc0, hc1, _, _⟩ := hlower t_f' x_rev' u_rev' hfeas'
    rw [lemma2_back_feasible_and_cost.2, tildeCost_def, Fin.sum_univ_two]
    linarith
  · intro t_f x_rev u_rev hopt
    have hfwd_feas : lemma2MampProblem.IsSimArrivalFeasible 0 (alg2Horizon t_f)
        (alg2State lemma2MampProblem.initState x_rev t_f) (alg2Ctrl u_rev t_f) :=
      alg2_feasible_of_backward_extended lemma2MampProblem t_f x_rev u_rev
        (fun i ↦ by
          obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
          · change ‖(0 : Workspace2D)‖ ≤ 1; norm_num
          · exact Set.mem_univ _)
        (fun i ↦ by
          obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
          · rfl
          · rfl) hopt.1
    refine ⟨hfwd_feas, fun hsim_opt ↦ ?_⟩
    have hle_56 : tildeCost lemma2MampProblem t_f x_rev u_rev ≤ 56 := by
      simpa only [lemma2_back_feasible_and_cost.2] using
        hopt.2 ![24, 4] lemma2BackTraj lemma2BackCtrl lemma2_back_feasible_and_cost.1
    obtain ⟨hc0, hc1, hT0_lb, hT1_ub⟩ := hlower t_f x_rev u_rev hopt.1
    rw [tildeCost_def, Fin.sum_univ_two] at hle_56
    have hc0_le : tildeAgentCost lemma2MampProblem 0 (t_f 0) (x_rev 0) (u_rev 0) ≤ 48 := by
      linarith
    have hc1_le : tildeAgentCost lemma2MampProblem 1 (t_f 1) (x_rev 1) (u_rev 1) ≤ 8 := by
      linarith
    have hT0 : 960 / 41 ≤ t_f 0 := hT0_lb hc0_le
    have hT1 : t_f 1 ≤ 40 / 9 := hT1_ub hc1_le
    let T := alg2Horizon t_f
    have hle0 : t_f 0 ≤ T := le_alg2Horizon t_f 0
    have hle1 : t_f 1 ≤ T := le_alg2Horizon t_f 1
    have hT0_nonneg : 0 ≤ t_f 0 := by linarith
    have hT1_nonneg : 0 ≤ t_f 1 := (hopt.1.1 1).1
    have hcost_split : ∀ i : Fin 2,
        lemma2MampProblem.agentCost i 0 T
          (alg2State lemma2MampProblem.initState x_rev t_f i) (alg2Ctrl u_rev t_f i) =
          (T - t_f i) + tildeAgentCost lemma2MampProblem i (t_f i) (x_rev i) (u_rev i) := by
      intro i
      obtain ⟨htfi, ⟨_, _, _, _, hl_int, _⟩, _⟩ := hopt.1.1 i
      simp only [backwardMampProblem_agent, reversedAgent_runningCost] at hl_int
      have hlei : t_f i ≤ T := le_alg2Horizon t_f i
      have h0b : 0 ≤ T - t_f i := sub_nonneg.mpr hlei
      have hbT : T - t_f i ≤ T := sub_le_self T htfi
      have hwait_int : IntervalIntegrable
          (fun t ↦ (lemma2MampProblem.agent i).runningCost
            (alg2State lemma2MampProblem.initState x_rev t_f i t)
            (alg2Ctrl u_rev t_f i t)) volume 0 (T - t_f i) := by
        refine (intervalIntegrable_const (c := (1 : ℝ))).congr_uIoo ?_
        intro t ht
        rw [uIoo_of_le h0b] at ht
        dsimp only
        rw [alg2State_eq_of_lt ht.2, alg2Ctrl_eq_of_lt ht.2]
        fin_cases i <;>
          (change (1 : ℝ) = 1 + 4 * ‖(0 : Workspace2D)‖ ^ 2; rw [norm_zero]; norm_num)
      have hmove_int : IntervalIntegrable
          (fun t ↦ (lemma2MampProblem.agent i).runningCost
            (alg2State lemma2MampProblem.initState x_rev t_f i t)
            (alg2Ctrl u_rev t_f i t)) volume (T - t_f i) T := by
        have hcomp := (hl_int.comp_sub_left T).symm
        have hcomp' : IntervalIntegrable
            (fun t ↦ (lemma2MampProblem.agent i).runningCost
              (x_rev i (T - t)) (u_rev i (T - t))) volume (T - t_f i) T := by
          simpa only [sub_zero] using hcomp
        refine hcomp'.congr_uIoo fun t ht ↦ ?_
        rw [uIoo_of_le hbT] at ht
        dsimp only
        rw [alg2State_eq_of_le ht.1.le, alg2Ctrl_eq_of_le ht.1.le]
      rw [MampProblem.agentCost_apply,
        ← intervalIntegral.integral_add_adjacent_intervals hwait_int hmove_int]
      have hw_eq : ∫ t in (0 : ℝ)..(T - t_f i),
          (lemma2MampProblem.agent i).runningCost
            (alg2State lemma2MampProblem.initState x_rev t_f i t)
            (alg2Ctrl u_rev t_f i t) = T - t_f i := by
        have hzero : (lemma2MampProblem.agent i).runningCost (lemma2MampProblem.initState i) 0 =
            1 := by
          obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
          · change 1 + 4 * ‖(0 : Workspace2D)‖ ^ 2 = 1; norm_num
          · change 1 + 4 * ‖(0 : Workspace2D)‖ ^ 2 = 1; norm_num
        calc ∫ t in (0 : ℝ)..(T - t_f i),
              (lemma2MampProblem.agent i).runningCost
                (alg2State lemma2MampProblem.initState x_rev t_f i t)
                (alg2Ctrl u_rev t_f i t)
            = ∫ _ in (0 : ℝ)..(T - t_f i),
                (lemma2MampProblem.agent i).runningCost (lemma2MampProblem.initState i) 0 := by
              refine intervalIntegral.integral_congr_Ioo_of_le h0b fun t ht ↦ ?_
              rw [alg2State_eq_of_lt ht.2, alg2Ctrl_eq_of_lt ht.2]
          _ = T - t_f i := by simp [hzero]
      have hm_eq : ∫ t in (T - t_f i)..T,
          (lemma2MampProblem.agent i).runningCost
            (alg2State lemma2MampProblem.initState x_rev t_f i t)
            (alg2Ctrl u_rev t_f i t) =
          tildeAgentCost lemma2MampProblem i (t_f i) (x_rev i) (u_rev i) := by
        rw [tildeAgentCost_apply]
        calc ∫ t in (T - t_f i)..T,
              (lemma2MampProblem.agent i).runningCost
                (alg2State lemma2MampProblem.initState x_rev t_f i t)
                (alg2Ctrl u_rev t_f i t)
            = ∫ t in (T - t_f i)..T,
                (lemma2MampProblem.agent i).runningCost (x_rev i (T - t)) (u_rev i (T - t)) := by
              refine intervalIntegral.integral_congr_Ioo_of_le hbT fun t ht ↦ ?_
              rw [alg2State_eq_of_le ht.1.le, alg2Ctrl_eq_of_le ht.1.le]
          _ = ∫ s in (0 : ℝ)..t_f i,
                (lemma2MampProblem.agent i).runningCost (x_rev i s) (u_rev i s) := by
              simpa [sub_self, sub_sub_cancel] using
                intervalIntegral.integral_comp_sub_left (a := T - t_f i) (b := T)
                  (fun s ↦ (lemma2MampProblem.agent i).runningCost (x_rev i s) (u_rev i s)) T
      rw [hw_eq, hm_eq]
    have htotal_lb : (27664 : ℝ) / 369 ≤
        lemma2MampProblem.totalCost 0 T
          (alg2State lemma2MampProblem.initState x_rev t_f) (alg2Ctrl u_rev t_f) := by
      rw [MampProblem.totalCost_def, Fin.sum_univ_two, hcost_split 0, hcost_split 1]
      linarith
    have hcomp_le := hsim_opt.2 24 lemma2SimTraj lemma2SimCtrl lemma2_sim_feasible_and_cost.1
    rw [lemma2_sim_feasible_and_cost.2] at hcomp_le
    linarith

end CostDiscrepancyAndLemma2

/-! ### Optimality under zero waiting cost (Theorem 3) -/

section ZeroWaitCostOptimality

/-- Pointwise zero running cost `(P.agent i).runningCost (P.initState i) 0 = 0` implies zero
waiting integral over every `[0, t]`. -/
theorem zero_wait_integral_of_pointwise {K : ℕ} (P : MampProblem K) (i : Fin K)
    (h_pt : (P.agent i).runningCost (P.initState i) 0 = 0) :
    ∀ t : ℝ, 0 ≤ t →
      ∫ _ in (0 : ℝ)..t, (P.agent i).runningCost (P.initState i) 0 = 0 := by
  intro t _
  simp [h_pt]

/-- Cost-preservation lemma (`search.tex:93-98`): if waiting at `P.initState i` with zero control
has zero integral cost, then the Algorithm 2 forward agent cost equals the backward cost
`tildeAgentCost`. -/
theorem alg2_agentCost_eq_tildeCost {K : ℕ} [NeZero K] (P : MampProblem K) (i : Fin K)
    (t_f : Fin K → ℝ)
    (x_rev : (j : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim j)))
    (u_rev : (j : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim j)))
    (htf : 0 ≤ t_f i)
    (hl_int : IntervalIntegrable
      (fun s ↦ (P.agent i).runningCost (x_rev i s) (u_rev i s)) volume 0 (t_f i))
    (h_zero_wait : ∀ t : ℝ, 0 ≤ t →
      ∫ _ in (0 : ℝ)..t, (P.agent i).runningCost (P.initState i) 0 = 0) :
    P.agentCost i 0 (alg2Horizon t_f)
        (alg2State P.initState x_rev t_f i) (alg2Ctrl u_rev t_f i) =
      tildeAgentCost P i (t_f i) (x_rev i) (u_rev i) := by
  let T := alg2Horizon t_f
  have hlei : t_f i ≤ T := le_alg2Horizon t_f i
  have h0b : 0 ≤ T - t_f i := sub_nonneg.mpr hlei
  have hbT : T - t_f i ≤ T := sub_le_self T htf
  have hwait_int : IntervalIntegrable
      (fun t ↦ (P.agent i).runningCost
        (alg2State P.initState x_rev t_f i t) (alg2Ctrl u_rev t_f i t))
      volume 0 (T - t_f i) := by
    refine (intervalIntegrable_const
      (c := (P.agent i).runningCost (P.initState i) 0)).congr_uIoo ?_
    intro t ht
    rw [uIoo_of_le h0b] at ht
    dsimp only
    rw [alg2State_eq_of_lt ht.2, alg2Ctrl_eq_of_lt ht.2]
  have hmove_int : IntervalIntegrable
      (fun t ↦ (P.agent i).runningCost
        (alg2State P.initState x_rev t_f i t) (alg2Ctrl u_rev t_f i t))
      volume (T - t_f i) T := by
    have hcomp := (hl_int.comp_sub_left T).symm
    have hcomp' : IntervalIntegrable
        (fun t ↦ (P.agent i).runningCost (x_rev i (T - t)) (u_rev i (T - t)))
        volume (T - t_f i) T := by
      simpa only [sub_zero] using hcomp
    refine hcomp'.congr_uIoo fun t ht ↦ ?_
    rw [uIoo_of_le hbT] at ht
    rw [alg2State_eq_of_le ht.1.le, alg2Ctrl_eq_of_le ht.1.le]
  rw [MampProblem.agentCost_apply, tildeAgentCost_apply,
    ← intervalIntegral.integral_add_adjacent_intervals hwait_int hmove_int]
  have hwait_zero : ∫ t in (0 : ℝ)..(T - t_f i),
      (P.agent i).runningCost
        (alg2State P.initState x_rev t_f i t) (alg2Ctrl u_rev t_f i t) = 0 := by
    calc ∫ t in (0 : ℝ)..(T - t_f i),
          (P.agent i).runningCost
            (alg2State P.initState x_rev t_f i t) (alg2Ctrl u_rev t_f i t)
        = ∫ _ in (0 : ℝ)..(T - t_f i), (P.agent i).runningCost (P.initState i) 0 := by
          refine intervalIntegral.integral_congr_Ioo_of_le h0b fun t ht ↦ ?_
          rw [alg2State_eq_of_lt ht.2, alg2Ctrl_eq_of_lt ht.2]
      _ = 0 := h_zero_wait (T - t_f i) h0b
  have hmove_eq : ∫ t in (T - t_f i)..T,
      (P.agent i).runningCost
        (alg2State P.initState x_rev t_f i t) (alg2Ctrl u_rev t_f i t) =
      ∫ s in (0 : ℝ)..t_f i, (P.agent i).runningCost (x_rev i s) (u_rev i s) := by
    calc ∫ t in (T - t_f i)..T,
          (P.agent i).runningCost
            (alg2State P.initState x_rev t_f i t) (alg2Ctrl u_rev t_f i t)
        = ∫ t in (T - t_f i)..T,
            (P.agent i).runningCost (x_rev i (T - t)) (u_rev i (T - t)) := by
          refine intervalIntegral.integral_congr_Ioo_of_le hbT fun t ht ↦ ?_
          rw [alg2State_eq_of_le ht.1.le, alg2Ctrl_eq_of_le ht.1.le]
      _ = ∫ s in (0 : ℝ)..t_f i, (P.agent i).runningCost (x_rev i s) (u_rev i s) := by
          have hsub := intervalIntegral.integral_comp_sub_left (a := T - t_f i) (b := T)
            (fun s ↦ (P.agent i).runningCost (x_rev i s) (u_rev i s)) T
          simpa [sub_self, sub_sub_cancel] using hsub
  rw [hwait_zero, zero_add, hmove_eq]

/-- Total-cost identity `J(alg2) = \tilde{J}(x_rev, u_rev)` under zero waiting cost. -/
theorem alg2_totalCost_eq_tildeCost {K : ℕ} [NeZero K] (P : MampProblem K)
    (t_f : Fin K → ℝ)
    (x_rev : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u_rev : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i)))
    (h_feas : ∀ i : Fin K,
      (backwardMampProblem P).IsAgentTrajFeasible i 0 (t_f i) (x_rev i) (u_rev i))
    (h_zero_wait : ∀ i : Fin K, ∀ t : ℝ, 0 ≤ t →
      ∫ _ in (0 : ℝ)..t, (P.agent i).runningCost (P.initState i) 0 = 0) :
    P.totalCost 0 (alg2Horizon t_f) (alg2State P.initState x_rev t_f) (alg2Ctrl u_rev t_f) =
      tildeCost P t_f x_rev u_rev := by
  rw [MampProblem.totalCost_def, tildeCost_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨htfi, ⟨_, _, _, _, hl_int, _⟩, _⟩ := h_feas i
  simp only [backwardMampProblem_agent, reversedAgent_runningCost] at hl_int
  exact alg2_agentCost_eq_tildeCost P i t_f x_rev u_rev htfi hl_int (h_zero_wait i)

/-- **Theorem 3 (`\label{th:optimality}`, `search.tex:81-100`)**: if waiting at `P.initState i`
with zero control has zero integral cost for every agent and every duration `t ≥ 0`, and
`(t_f, x_rev, u_rev)` minimizes `tildeCost` over all goal-extended backward feasible solutions,
then Algorithm 2 yields a globally optimal solution `P.IsSimArrivalOptimal` to
`\eqref{eq:opt-mamp}`. -/
theorem alg2_optimal_of_zero_wait_cost {K : ℕ} [NeZero K] (P : MampProblem K)
    (t_f : Fin K → ℝ)
    (x_rev : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u_rev : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i)))
    (h_zero_ctrl : ∀ i : Fin K, 0 ∈ (P.agent i).controlSet)
    (h_rest : ∀ i : Fin K, (P.agent i).f (P.initState i) 0 = 0)
    (h_zero_wait : ∀ i : Fin K, ∀ t : ℝ, 0 ≤ t →
      ∫ _ in (0 : ℝ)..t, (P.agent i).runningCost (P.initState i) 0 = 0)
    (h_opt : IsBackwardExtendedOptimal P t_f x_rev u_rev) :
    P.IsSimArrivalOptimal 0 (alg2Horizon t_f)
      (alg2State P.initState x_rev t_f) (alg2Ctrl u_rev t_f) := by
  rw [isBackwardExtendedOptimal_iff] at h_opt
  rw [MampProblem.isSimArrivalOptimal_iff]
  refine ⟨alg2_feasible_of_backward_extended P t_f x_rev u_rev h_zero_ctrl h_rest h_opt.1,
    fun t_f' x' u' h_fwd' ↦ ?_⟩
  rw [alg2_totalCost_eq_tildeCost P t_f x_rev u_rev h_opt.1.1 h_zero_wait,
    ← tildeCost_reversed_eq_totalCost P t_f' x' u']
  exact h_opt.2 (fun _ ↦ t_f') (fun i ↦ timeReversedTraj t_f' (x' i))
    (fun i ↦ timeReversedCtrl t_f' (u' i))
    (isBackwardExtendedFeasible_of_forward_simArrival P t_f' x' u' h_fwd')

/-! #### Concrete unequal-horizon witness for Theorem 3 -/

/-- Two-dimensional integrator agent with Euclidean control-norm running cost `l(x, u) = ‖u‖`. -/
noncomputable def absNormAgent : AgentDynamics 2 2 where
  f _ u := u
  controlSet := Set.univ
  footprint x := {q : Workspace2D | |q 0 - x 0| ≤ 1 / 2 ∧ |q 1 - x 1| ≤ 1 / 2}
  runningCost _ u := ‖u‖

private lemma mem_absNormFootprint_iff (x q : Workspace2D) :
    q ∈ absNormAgent.footprint x ↔ |q 0 - x 0| ≤ 1 / 2 ∧ |q 1 - x 1| ≤ 1 / 2 :=
  Iff.rfl

/-- Two-agent unequal-horizon MAMP instance (`t_f = (4, 2)`) satisfying Theorem 3's zero waiting
cost condition (`runningCost x u = ‖u‖`). -/
noncomputable def theorem3Problem : MampProblem 2 where
  workspace := Set.univ
  obstacle := {q : Workspace2D | |q 0| ≤ 1 ∧ |q 1| ≤ 1}
  obstacle_subset := Set.subset_univ _
  stateDim _ := 2
  controlDim _ := 2
  agent _ := absNormAgent
  initState i := if i = 0 then !₂[0, 3] else !₂[0, -3]
  goalState i := if i = 0 then !₂[4, 3] else !₂[2, -3]

private lemma theorem3Problem_initState (i : Fin 2) :
    theorem3Problem.initState i = if i = 0 then !₂[0, 3] else !₂[0, -3] := rfl
private lemma theorem3Problem_goalState (i : Fin 2) :
    theorem3Problem.goalState i = if i = 0 then !₂[4, 3] else !₂[2, -3] := rfl

/-- Backward reference trajectory for `theorem3Problem` on `[0, 4]` and `[0, 2]`. -/
noncomputable def theorem3BackTraj (i : Fin 2) (s : ℝ) : Workspace2D :=
  if i = 0 then !₂[4 - s, 3] else !₂[2 - s, -3]

/-- Backward unit-speed control for `theorem3Problem`. -/
noncomputable def theorem3BackCtrl (_ : Fin 2) (_ : ℝ) : Workspace2D :=
  !₂[1, 0]

private lemma theorem3BackTraj_hasDerivAt (i : Fin 2) (s : ℝ) :
    HasDerivAt (theorem3BackTraj i) (-theorem3BackCtrl i s) s := by
  have hctrl : -theorem3BackCtrl i s = !₂[-1, 0] := by
    ext k; fin_cases k <;> simp [theorem3BackCtrl]
  rw [hctrl]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · have heq : theorem3BackTraj 0 = fun t : ℝ ↦ !₂[4, 3] + t • !₂[-1, 0] := by
      ext t k; fin_cases k <;> simp [theorem3BackTraj]; ring
    rw [heq, hasDerivAt_iff_hasFDerivAt]
    convert (((ContinuousLinearMap.id ℝ ℝ).smulRight
      (!₂[-1, 0] : Workspace2D)).hasFDerivAt.const_add (!₂[4, 3] : Workspace2D)) using 1
    <;> · ext x; simp
  · have heq : theorem3BackTraj 1 = fun t : ℝ ↦ !₂[2, -3] + t • !₂[-1, 0] := by
      ext t k; fin_cases k <;> simp [theorem3BackTraj]; ring
    rw [heq, hasDerivAt_iff_hasFDerivAt]
    convert (((ContinuousLinearMap.id ℝ ℝ).smulRight
      (!₂[-1, 0] : Workspace2D)).hasFDerivAt.const_add (!₂[2, -3] : Workspace2D)) using 1
    <;> · ext x; simp

/-- Non-degenerate unequal-horizon (`t_f = (4, 2)`, `alg2Horizon = 4`) witness certifying
`alg2_optimal_of_zero_wait_cost` (Theorem 3) with exact optimal forward objective `6`. -/
theorem theorem3_unequalHorizon_witness :
    theorem3Problem.IsSimArrivalOptimal 0 (alg2Horizon ![4, 2])
      (alg2State theorem3Problem.initState theorem3BackTraj ![4, 2])
      (alg2Ctrl theorem3BackCtrl ![4, 2]) ∧
      alg2Horizon ![4, 2] = 4 ∧
      theorem3Problem.totalCost 0 (alg2Horizon ![4, 2])
        (alg2State theorem3Problem.initState theorem3BackTraj ![4, 2])
        (alg2Ctrl theorem3BackCtrl ![4, 2]) = 6 := by
  have hback_feas : IsBackwardExtendedFeasible theorem3Problem ![4, 2]
      theorem3BackTraj theorem3BackCtrl := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · have hT : 0 ≤ (![4, 2] : Fin 2 → ℝ) i := by fin_cases i <;> norm_num
      refine ⟨hT, ⟨?_, ?_, fun _ _ ↦ Set.mem_univ _, ?_, ?_, ∅, fun s _ ↦ ?_⟩, ?_, ?_⟩
      · rw [backwardMampProblem_initState, theorem3Problem_goalState]
        obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
        · ext k; fin_cases k <;> simp [theorem3BackTraj]
        · ext k; fin_cases k <;> simp [theorem3BackTraj]
      · exact (continuous_iff_continuousAt.mpr fun s ↦
          (theorem3BackTraj_hasDerivAt i s).continuousAt).continuousOn
      · change IntervalIntegrable (fun s ↦ -theorem3BackCtrl i s) volume 0
          ((![4, 2] : Fin 2 → ℝ) i)
        exact (continuous_const (y := -theorem3BackCtrl i 0)).intervalIntegrable (μ := volume) 0 _
      · change IntervalIntegrable (fun s ↦ ‖theorem3BackCtrl i s‖) volume 0
          ((![4, 2] : Fin 2 → ℝ) i)
        exact (continuous_const (y := ‖theorem3BackCtrl i 0‖)).intervalIntegrable (μ := volume) 0 _
      · exact theorem3BackTraj_hasDerivAt i s
      · rw [backwardMampProblem_goalState, theorem3Problem_initState]
        obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
        · ext k; fin_cases k <;> simp [theorem3BackTraj]
        · ext k; fin_cases k <;> simp [theorem3BackTraj]
      · intro s _
        refine (MampProblem.mem_freeSpace_iff (backwardMampProblem theorem3Problem) i _).mpr ?_
        refine ⟨Set.subset_univ _, Set.disjoint_left.mpr fun q hq hq_obs ↦ ?_⟩
        change |q 0 - (theorem3BackTraj i s) (0 : Fin 2)| ≤ 1 / 2 ∧
          |q 1 - (theorem3BackTraj i s) (1 : Fin 2)| ≤ 1 / 2 at hq
        change |q 0| ≤ 1 ∧ |q 1| ≤ 1 at hq_obs
        obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
        · have hy : (theorem3BackTraj 0 s) (1 : Fin 2) = 3 := by simp [theorem3BackTraj]
          rcases abs_le.mp hq.2 with ⟨_, _⟩; rcases abs_le.mp hq_obs.2 with ⟨_, _⟩; linarith
        · have hy : (theorem3BackTraj 1 s) (1 : Fin 2) = -3 := by simp [theorem3BackTraj]
          rcases abs_le.mp hq.2 with ⟨_, _⟩; rcases abs_le.mp hq_obs.2 with ⟨_, _⟩; linarith
    · intro i j hij s _
      have happ0 := extendedBackwardState_apply theorem3Problem theorem3BackTraj ![4, 2] 0 s
      have hy0 : ((extendedBackwardState theorem3Problem theorem3BackTraj ![4, 2] 0 s :
          Workspace2D) (1 : Fin 2)) = 3 := by
        calc ((extendedBackwardState theorem3Problem theorem3BackTraj ![4, 2] 0 s :
                Workspace2D) (1 : Fin 2))
            = ((if (![4, 2] : Fin 2 → ℝ) 0 < s then theorem3Problem.initState 0
                else theorem3BackTraj 0 s) : Workspace2D) (1 : Fin 2) :=
              congrArg (fun v : Workspace2D ↦ v (1 : Fin 2)) happ0
          _ = 3 := by rw [theorem3Problem_initState]; split_ifs <;> simp_all [theorem3BackTraj]
      have happ1 := extendedBackwardState_apply theorem3Problem theorem3BackTraj ![4, 2] 1 s
      have hy1 : ((extendedBackwardState theorem3Problem theorem3BackTraj ![4, 2] 1 s :
          Workspace2D) (1 : Fin 2)) = -3 := by
        calc ((extendedBackwardState theorem3Problem theorem3BackTraj ![4, 2] 1 s :
                Workspace2D) (1 : Fin 2))
            = ((if (![4, 2] : Fin 2 → ℝ) 1 < s then theorem3Problem.initState 1
                else theorem3BackTraj 1 s) : Workspace2D) (1 : Fin 2) :=
              congrArg (fun v : Workspace2D ↦ v (1 : Fin 2)) happ1
          _ = -3 := by rw [theorem3Problem_initState]; split_ifs <;> simp_all [theorem3BackTraj]
      obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
        · exact absurd rfl hij
        · exact boxFootprint_disjoint_of_y hy0 hy1
      · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
        · exact (boxFootprint_disjoint_of_y hy0 hy1).symm
        · exact absurd rfl hij
  have hcost_val : tildeCost theorem3Problem ![4, 2] theorem3BackTraj theorem3BackCtrl = 6 := by
    change (∑ i : Fin 2, tildeAgentCost theorem3Problem i ((![4, 2] : Fin 2 → ℝ) i)
        (theorem3BackTraj i) (theorem3BackCtrl i)) = 6
    rw [Fin.sum_univ_two,
      tildeAgentCost_apply theorem3Problem 0 (![4, 2] 0) (theorem3BackTraj 0) (theorem3BackCtrl 0),
      tildeAgentCost_apply theorem3Problem 1 (![4, 2] 1) (theorem3BackTraj 1) (theorem3BackCtrl 1)]
    have hnorm : ∀ i s, (theorem3Problem.agent i).runningCost (theorem3BackTraj i s)
        (theorem3BackCtrl i s) = 1 := fun _ _ ↦ by
      change ‖theorem3BackCtrl _ _‖ = 1
      simp [theorem3BackCtrl, norm_basis0_mul]
    simp [hnorm]; norm_num
  have hback_opt : IsBackwardExtendedOptimal theorem3Problem ![4, 2]
      theorem3BackTraj theorem3BackCtrl := by
    refine ⟨hback_feas, fun t_f' x_rev' u_rev' hfeas' ↦ ?_⟩
    rw [hcost_val]
    change (6 : ℝ) ≤ ∑ i : Fin 2,
      tildeAgentCost theorem3Problem i (t_f' i) (x_rev' i) (u_rev' i)
    rw [Fin.sum_univ_two,
      tildeAgentCost_apply theorem3Problem 0 (t_f' 0) (x_rev' 0) (u_rev' 0),
      tildeAgentCost_apply theorem3Problem 1 (t_f' 1) (x_rev' 1) (u_rev' 1)]
    have hrc : ∀ i s, (theorem3Problem.agent i).runningCost (x_rev' i s) (u_rev' i s) =
        ‖u_rev' i s‖ := fun _ _ ↦ rfl
    simp only [hrc]
    have hlb : ∀ i : Fin 2,
        ‖(if i = (0 : Fin 2) then (!₂[0, 3] : Workspace2D) else !₂[0, -3]) -
          (if i = (0 : Fin 2) then (!₂[4, 3] : Workspace2D) else !₂[2, -3])‖ ≤
          ∫ s in (0 : ℝ)..t_f' i, ‖u_rev' i s‖ := by
      intro i
      obtain ⟨hT, ⟨hinit, hcont, -, hf_int, -, F, hderiv⟩, hgoal, -⟩ := hfeas'.1 i
      have hfeq : (fun s ↦ ((backwardMampProblem theorem3Problem).agent i).f
          (x_rev' i s) (u_rev' i s)) = fun s ↦ -u_rev' i s := rfl
      rw [hfeq] at hf_int
      have hinit' : x_rev' i 0 = if i = (0 : Fin 2) then !₂[4, 3] else !₂[2, -3] := hinit
      have hgoal' : x_rev' i (t_f' i) = if i = (0 : Fin 2) then !₂[0, 3] else !₂[0, -3] := hgoal
      have hint : ∫ s in (0 : ℝ)..t_f' i, -u_rev' i s =
          (if i = (0 : Fin 2) then !₂[0, 3] else !₂[0, -3]) -
            (if i = (0 : Fin 2) then !₂[4, 3] else !₂[2, -3]) := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset
          ((uIcc_of_le hT).symm ▸ hcont)
          (fun s hs ↦ by
            rw [min_eq_left hT, max_eq_right hT] at hs
            exact hderiv s hs)
          hf_int
        have hsub : x_rev' i (t_f' i) - x_rev' i 0 =
            (if i = (0 : Fin 2) then (!₂[0, 3] : Workspace2D) else !₂[0, -3]) -
              (if i = (0 : Fin 2) then !₂[4, 3] else !₂[2, -3]) := by
          rw [hinit', hgoal']; rfl
        exact hftc.trans hsub
      have hnorm_eq :
          ‖(if i = (0 : Fin 2) then (!₂[0, 3] : Workspace2D) else !₂[0, -3]) -
            (if i = (0 : Fin 2) then (!₂[4, 3] : Workspace2D) else !₂[2, -3])‖ =
            ‖∫ s in (0 : ℝ)..t_f' i, -u_rev' i s‖ := congrArg norm hint.symm
      rw [hnorm_eq]
      simpa only [norm_neg] using
        intervalIntegral.norm_integral_le_integral_norm
          (μ := volume) (f := fun s ↦ -u_rev' i s) hT
    have hd0 : (4 : ℝ) ≤ ‖(!₂[0, 3] : Workspace2D) - !₂[4, 3]‖ := by
      have h0 : (((!₂[0, 3] : Workspace2D) - !₂[4, 3]) : EuclideanSpace ℝ (Fin 2)) (0 : Fin 2) =
          -4 := by
        change (0 : ℝ) - 4 = -4; norm_num
      calc (4 : ℝ) = |(-4 : ℝ)| := by norm_num
        _ = |(((!₂[0, 3] : Workspace2D) - !₂[4, 3]) : EuclideanSpace ℝ (Fin 2)) (0 : Fin 2)| := by
          rw [h0]
        _ ≤ ‖(!₂[0, 3] : Workspace2D) - !₂[4, 3]‖ :=
          PiLp.norm_apply_le ((!₂[0, 3] : Workspace2D) - !₂[4, 3]) (0 : Fin 2)
    have hd1 : (2 : ℝ) ≤ ‖(!₂[0, -3] : Workspace2D) - !₂[2, -3]‖ := by
      have h1 : (((!₂[0, -3] : Workspace2D) - !₂[2, -3]) : EuclideanSpace ℝ (Fin 2)) (0 : Fin 2) =
          -2 := by
        change (0 : ℝ) - 2 = -2; norm_num
      calc (2 : ℝ) = |(-2 : ℝ)| := by norm_num
        _ = |(((!₂[0, -3] : Workspace2D) - !₂[2, -3]) : EuclideanSpace ℝ (Fin 2)) (0 : Fin 2)| := by
          rw [h1]
        _ ≤ ‖(!₂[0, -3] : Workspace2D) - !₂[2, -3]‖ :=
          PiLp.norm_apply_le ((!₂[0, -3] : Workspace2D) - !₂[2, -3]) (0 : Fin 2)
    have h0' : (4 : ℝ) ≤ ∫ t in (0 : ℝ)..t_f' 0, ‖u_rev' 0 t‖ := hd0.trans (by simpa using hlb 0)
    have h1' : (2 : ℝ) ≤ ∫ t in (0 : ℝ)..t_f' 1, ‖u_rev' 1 t‖ := hd1.trans (by simpa using hlb 1)
    linarith
  have hzero_wait : ∀ i : Fin 2, ∀ t : ℝ, 0 ≤ t →
      ∫ _ in (0 : ℝ)..t,
        (theorem3Problem.agent i).runningCost (theorem3Problem.initState i) 0 = 0 :=
    fun i ↦ zero_wait_integral_of_pointwise theorem3Problem i
      (by change ‖(0 : Workspace2D)‖ = 0; simp)
  have hsim := alg2_optimal_of_zero_wait_cost theorem3Problem ![4, 2]
    theorem3BackTraj theorem3BackCtrl (fun _ ↦ Set.mem_univ _)
    (fun _ ↦ rfl) hzero_wait hback_opt
  have hH : alg2Horizon (![4, 2] : Fin 2 → ℝ) = 4 := by
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · fin_cases i <;> norm_num
    · simpa using le_alg2Horizon (![4, 2] : Fin 2 → ℝ) 0
  have htot := alg2_totalCost_eq_tildeCost theorem3Problem ![4, 2]
    theorem3BackTraj theorem3BackCtrl hback_feas.1 hzero_wait
  exact ⟨hsim, hH, by rw [htot, hcost_val]⟩

end ZeroWaitCostOptimality

/-! ### Minimax backward objective and minimum-time optimality (Theorem 4) -/

section MinTimeOptimality

/-- Minimax backward cost `\tilde{J}_{\max} = \max_i \tilde{J}_i` (`search.tex:102, 109`). -/
noncomputable def minimaxTildeCost {K : ℕ} [NeZero K] (P : MampProblem K) (t_f : Fin K → ℝ)
    (x_rev : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u_rev : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ tildeAgentCost P i (t_f i) (x_rev i) (u_rev i)

lemma minimaxTildeCost_def {K : ℕ} [NeZero K] (P : MampProblem K) (t_f : Fin K → ℝ)
    (x_rev : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u_rev : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))) :
    minimaxTildeCost P t_f x_rev u_rev =
      Finset.univ.sup' Finset.univ_nonempty
        fun i ↦ tildeAgentCost P i (t_f i) (x_rev i) (u_rev i) := rfl

/-- Under constant running cost `l ≡ c ≥ 0`, `minimaxTildeCost = c * alg2Horizon t_f`
(`max_i (c * t_{f, i}) = c * max_i t_{f, i}`). -/
theorem minimaxTildeCost_const_cost {K : ℕ} [NeZero K] (P : MampProblem K) (c : ℝ)
    (hc : 0 ≤ c) (t_f : Fin K → ℝ)
    (x_rev : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u_rev : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i)))
    (h_const : ∀ i q v, (P.agent i).runningCost q v = c) :
    minimaxTildeCost P t_f x_rev u_rev = c * alg2Horizon t_f := by
  have heq : ∀ i : Fin K, tildeAgentCost P i (t_f i) (x_rev i) (u_rev i) = c * t_f i := by
    intro i
    simp [tildeAgentCost_apply, h_const, intervalIntegral.integral_const, mul_comm]
  rw [minimaxTildeCost_def]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    rw [heq i]
    exact mul_le_mul_of_nonneg_left (le_alg2Horizon t_f i) hc
  · obtain ⟨i, hi⟩ := exists_eq_alg2Horizon t_f
    rw [hi, ← heq i]
    exact Finset.le_sup' (fun j ↦ tildeAgentCost P j (t_f j) (x_rev j) (u_rev j))
      (Finset.mem_univ i)

/-- Under constant running cost `l ≡ c`, `P.totalCost 0 T x u = (K : ℝ) * (c * T)`. -/
theorem totalCost_eq_mul_of_const {K : ℕ} (P : MampProblem K) (c t₀ t_f : ℝ)
    (x : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i)))
    (h_const : ∀ i q v, (P.agent i).runningCost q v = c) :
    P.totalCost t₀ t_f x u = (K : ℝ) * (c * (t_f - t₀)) := by
  simp only [MampProblem.totalCost_apply, h_const, intervalIntegral.integral_const, smul_eq_mul,
    mul_comm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Global optimality for the backward MAMP problem under the minimax objective
`minimaxTildeCost`. -/
def IsBackwardMinimaxOptimal {K : ℕ} [NeZero K] (P : MampProblem K) (t_f : Fin K → ℝ)
    (x_rev : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u_rev : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))) : Prop :=
  IsBackwardExtendedFeasible P t_f x_rev u_rev ∧
    ∀ (t_f' : Fin K → ℝ)
      (x_rev' : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
      (u_rev' : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))),
      IsBackwardExtendedFeasible P t_f' x_rev' u_rev' →
        minimaxTildeCost P t_f x_rev u_rev ≤ minimaxTildeCost P t_f' x_rev' u_rev'

@[simp, grind =]
lemma isBackwardMinimaxOptimal_iff {K : ℕ} [NeZero K] (P : MampProblem K) (t_f : Fin K → ℝ)
    (x_rev : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u_rev : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))) :
    IsBackwardMinimaxOptimal P t_f x_rev u_rev ↔
      IsBackwardExtendedFeasible P t_f x_rev u_rev ∧
        ∀ (t_f' : Fin K → ℝ)
          (x_rev' : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
          (u_rev' : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))),
          IsBackwardExtendedFeasible P t_f' x_rev' u_rev' →
            minimaxTildeCost P t_f x_rev u_rev ≤ minimaxTildeCost P t_f' x_rev' u_rev' := Iff.rfl

/-- Equivalence between minimax cost comparison and forward simultaneous-arrival total cost
comparison when all agents have constant running cost `c` (`[NeZero K]`). -/
theorem minimax_le_iff_totalCost_le {K : ℕ} [NeZero K] (P : MampProblem K) (c : ℝ)
    (hc : 0 ≤ c) (t_f t_f' : Fin K → ℝ)
    (x_rev : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u_rev : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i)))
    (x_rev' : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u_rev' : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i)))
    (x : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i)))
    (x' : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u' : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i)))
    (h_const : ∀ i q v, (P.agent i).runningCost q v = c) :
    minimaxTildeCost P t_f x_rev u_rev ≤ minimaxTildeCost P t_f' x_rev' u_rev' ↔
      P.totalCost 0 (alg2Horizon t_f) x u ≤ P.totalCost 0 (alg2Horizon t_f') x' u' := by
  have hK : (0 : ℝ) < K := Nat.cast_pos.mpr (NeZero.pos K)
  rw [minimaxTildeCost_const_cost P c hc t_f x_rev u_rev h_const,
    minimaxTildeCost_const_cost P c hc t_f' x_rev' u_rev' h_const,
    totalCost_eq_mul_of_const P c 0 (alg2Horizon t_f) x u h_const,
    totalCost_eq_mul_of_const P c 0 (alg2Horizon t_f') x' u' h_const,
    sub_zero, sub_zero]
  exact (mul_le_mul_iff_right₀ hK).symm

/-- **Theorem 4 (`search.tex:104-110`)**: for any constant running cost `l ≡ c ≥ 0` (covering
both minimum-time `c = 1` where `J = K * t_f` and normalized `c' = c / K` where `J = c * t_f`),
a solution to the backward problem minimizing `minimaxTildeCost` yields via Algorithm 2 a
globally optimal solution `P.IsSimArrivalOptimal` to `\eqref{eq:opt-mamp}`. -/
theorem alg2_optimal_of_const_cost {K : ℕ} [NeZero K] (P : MampProblem K) (c : ℝ)
    (hc : 0 ≤ c) (t_f : Fin K → ℝ)
    (x_rev : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u_rev : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i)))
    (h_zero_ctrl : ∀ i : Fin K, 0 ∈ (P.agent i).controlSet)
    (h_rest : ∀ i : Fin K, (P.agent i).f (P.initState i) 0 = 0)
    (h_const : ∀ i q v, (P.agent i).runningCost q v = c)
    (h_opt : IsBackwardMinimaxOptimal P t_f x_rev u_rev) :
    P.IsSimArrivalOptimal 0 (alg2Horizon t_f)
      (alg2State P.initState x_rev t_f) (alg2Ctrl u_rev t_f) := by
  rw [isBackwardMinimaxOptimal_iff] at h_opt
  rw [MampProblem.isSimArrivalOptimal_iff]
  refine ⟨alg2_feasible_of_backward_extended P t_f x_rev u_rev h_zero_ctrl h_rest h_opt.1,
    fun t_f' x' u' h_fwd' ↦ ?_⟩
  have hmin := h_opt.2 (fun _ ↦ t_f')
    (fun i ↦ timeReversedTraj t_f' (x' i))
    (fun i ↦ timeReversedCtrl t_f' (u' i))
    (isBackwardExtendedFeasible_of_forward_simArrival P t_f' x' u' h_fwd')
  have hiff := minimax_le_iff_totalCost_le P c hc t_f (fun _ ↦ t_f') x_rev u_rev
    (fun i ↦ timeReversedTraj t_f' (x' i)) (fun i ↦ timeReversedCtrl t_f' (u' i))
    (alg2State P.initState x_rev t_f) (alg2Ctrl u_rev t_f) x' u' h_const
  rw [alg2Horizon_const] at hiff
  exact hiff.mp hmin

/-! #### Concrete corridor witness for Theorem 4 -/

/-- Two-dimensional integrator agent with control bound `‖u‖ ≤ 4` and unit running cost `l ≡ 1`. -/
noncomputable def boundedBoxAgent : AgentDynamics 2 2 where
  f _ u := u
  controlSet := {u : EuclideanSpace ℝ (Fin 2) | ‖u‖ ≤ 4}
  footprint x := {q : Workspace2D | |q 0 - x 0| ≤ 1 / 2 ∧ |q 1 - x 1| ≤ 1 / 2}
  runningCost _ _ := 1

private lemma mem_boundedBoxFootprint_iff (x q : Workspace2D) :
    q ∈ boundedBoxAgent.footprint x ↔ |q 0 - x 0| ≤ 1 / 2 ∧ |q 1 - x 1| ≤ 1 / 2 :=
  Iff.rfl

/-- Two-agent minimum-time corridor MAMP instance (`runningCost x u = 1`, `‖u‖ ≤ 4`). -/
noncomputable def theorem4Problem : MampProblem 2 where
  workspace := {q : Workspace2D | |q 0| ≤ 10 ∧ |q 1| ≤ 10}
  obstacle := {q : Workspace2D | |q 0| ≤ 1 ∧ |q 1| ≤ 1}
  obstacle_subset := fun _ ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩
  stateDim _ := 2
  controlDim _ := 2
  agent _ := boundedBoxAgent
  initState i := if i = 0 then !₂[-2, 3] else !₂[2, -3]
  goalState i := if i = 0 then !₂[2, 3] else !₂[-2, -3]

private lemma theorem4Problem_agent (i : Fin 2) : theorem4Problem.agent i = boundedBoxAgent := rfl
private lemma theorem4Problem_initState (i : Fin 2) :
    theorem4Problem.initState i = if i = 0 then !₂[-2, 3] else !₂[2, -3] := rfl
private lemma theorem4Problem_goalState (i : Fin 2) :
    theorem4Problem.goalState i = if i = 0 then !₂[2, 3] else !₂[-2, -3] := rfl

/-- Backward minimum-time trajectory for `theorem4Problem` on `[0, 1]`. -/
noncomputable def theorem4BackTraj (i : Fin 2) (s : ℝ) : Workspace2D :=
  if i = 0 then !₂[2 - 4 * s, 3] else !₂[-2 + 4 * s, -3]

/-- Backward maximum-speed control for `theorem4Problem`. -/
noncomputable def theorem4BackCtrl (i : Fin 2) (_ : ℝ) : Workspace2D :=
  if i = 0 then !₂[4, 0] else !₂[-4, 0]

private lemma theorem4BackTraj_hasDerivAt (i : Fin 2) (s : ℝ) :
    HasDerivAt (theorem4BackTraj i) (-theorem4BackCtrl i s) s := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · have heq : theorem4BackTraj 0 = fun t : ℝ ↦ !₂[2, 3] + t • !₂[-4, 0] := by
      ext t k; fin_cases k <;> simp [theorem4BackTraj]; ring
    have hctrl : -theorem4BackCtrl 0 s = !₂[-4, 0] := by
      ext k; fin_cases k <;> simp [theorem4BackCtrl]
    rw [heq, hctrl, hasDerivAt_iff_hasFDerivAt]
    convert (((ContinuousLinearMap.id ℝ ℝ).smulRight
      (!₂[-4, 0] : Workspace2D)).hasFDerivAt.const_add (!₂[2, 3] : Workspace2D)) using 1
    <;> · ext x; simp
  · have heq : theorem4BackTraj 1 = fun t : ℝ ↦ !₂[-2, -3] + t • !₂[4, 0] := by
      ext t k; fin_cases k <;> simp [theorem4BackTraj]; ring
    have hctrl : -theorem4BackCtrl 1 s = !₂[4, 0] := by
      ext k; fin_cases k <;> simp [theorem4BackCtrl]
    rw [heq, hctrl, hasDerivAt_iff_hasFDerivAt]
    convert (((ContinuousLinearMap.id ℝ ℝ).smulRight
      (!₂[4, 0] : Workspace2D)).hasFDerivAt.const_add (!₂[-2, -3] : Workspace2D)) using 1
    <;> · ext x; simp

/-- Non-degenerate two-agent corridor witness for Theorem 4 (`search.tex:102-110`):
unit running cost `l ≡ 1` violates Theorem 3's zero-wait-cost hypothesis (`l(x_{s, i}, 0) = 1 ≠ 0`),
yet `alg2_optimal_of_const_cost` certifies global simultaneous-arrival optimality on `[0, 1]` with
total cost `2`. -/
theorem theorem4_corridor_witness :
    (∀ i : Fin 2, (theorem4Problem.agent i).runningCost (theorem4Problem.initState i) 0 ≠ 0) ∧
      theorem4Problem.IsSimArrivalOptimal 0 (alg2Horizon ![1, 1])
        (alg2State theorem4Problem.initState theorem4BackTraj ![1, 1])
        (alg2Ctrl theorem4BackCtrl ![1, 1]) ∧
      theorem4Problem.totalCost 0 (alg2Horizon ![1, 1])
        (alg2State theorem4Problem.initState theorem4BackTraj ![1, 1])
        (alg2Ctrl theorem4BackCtrl ![1, 1]) = 2 := by
  have hback_feas : IsBackwardExtendedFeasible theorem4Problem ![1, 1]
      theorem4BackTraj theorem4BackCtrl := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · refine ⟨by fin_cases i <;> norm_num, ⟨?_, ?_, fun s _ ↦ ?_, ?_, ?_, ∅, fun s _ ↦ ?_⟩, ?_, ?_⟩
      · rw [backwardMampProblem_initState, theorem4Problem_goalState]
        obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
        · ext k; fin_cases k <;> simp [theorem4BackTraj]
        · ext k; fin_cases k <;> simp [theorem4BackTraj]
      · exact (continuous_iff_continuousAt.mpr fun s ↦
          (theorem4BackTraj_hasDerivAt i s).continuousAt).continuousOn
      · change ‖theorem4BackCtrl i s‖ ≤ 4
        obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
        · simp [theorem4BackCtrl, norm_basis0_mul]
        · simp [theorem4BackCtrl, norm_basis0_mul]
      · change IntervalIntegrable (fun s ↦ -theorem4BackCtrl i s) volume 0
          ((![1, 1] : Fin 2 → ℝ) i)
        exact (continuous_const (y := -theorem4BackCtrl i 0)).intervalIntegrable (μ := volume) 0 _
      · change IntervalIntegrable (fun _ ↦ (1 : ℝ)) volume 0 ((![1, 1] : Fin 2 → ℝ) i)
        exact (continuous_const (y := (1 : ℝ))).intervalIntegrable (μ := volume) 0 _
      · exact theorem4BackTraj_hasDerivAt i s
      · rw [backwardMampProblem_goalState, theorem4Problem_initState]
        obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
        · ext k; fin_cases k <;> simp [theorem4BackTraj]; norm_num
        · ext k; fin_cases k <;> simp [theorem4BackTraj]; norm_num
      · intro s hs
        have hs' : s ∈ Icc (0 : ℝ) 1 := by fin_cases i <;> exact hs
        refine (MampProblem.mem_freeSpace_iff (backwardMampProblem theorem4Problem) i _).mpr ?_
        refine ⟨fun q hq ↦ ?_, Set.disjoint_left.mpr fun q hq hq_obs ↦ ?_⟩
        · change |q 0 - (theorem4BackTraj i s) (0 : Fin 2)| ≤ 1 / 2 ∧
            |q 1 - (theorem4BackTraj i s) (1 : Fin 2)| ≤ 1 / 2 at hq
          change |q 0| ≤ 10 ∧ |q 1| ≤ 10
          rcases abs_le.mp hq.1 with ⟨_, _⟩; rcases abs_le.mp hq.2 with ⟨_, _⟩
          obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
          · have hx : (theorem4BackTraj 0 s) (0 : Fin 2) = 2 - 4 * s := by simp [theorem4BackTraj]
            have hy : (theorem4BackTraj 0 s) (1 : Fin 2) = 3 := by simp [theorem4BackTraj]
            exact ⟨abs_le.mpr ⟨by linarith [hs'.1, hs'.2], by linarith [hs'.1, hs'.2]⟩,
              abs_le.mpr ⟨by linarith, by linarith⟩⟩
          · have hx : (theorem4BackTraj 1 s) (0 : Fin 2) = -2 + 4 * s := by simp [theorem4BackTraj]
            have hy : (theorem4BackTraj 1 s) (1 : Fin 2) = -3 := by simp [theorem4BackTraj]
            exact ⟨abs_le.mpr ⟨by linarith [hs'.1, hs'.2], by linarith [hs'.1, hs'.2]⟩,
              abs_le.mpr ⟨by linarith, by linarith⟩⟩
        · change |q 0 - (theorem4BackTraj i s) (0 : Fin 2)| ≤ 1 / 2 ∧
            |q 1 - (theorem4BackTraj i s) (1 : Fin 2)| ≤ 1 / 2 at hq
          change |q 0| ≤ 1 ∧ |q 1| ≤ 1 at hq_obs
          rcases abs_le.mp hq.2 with ⟨_, _⟩; rcases abs_le.mp hq_obs.2 with ⟨_, _⟩
          obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
          · have hy : (theorem4BackTraj 0 s) (1 : Fin 2) = 3 := by simp [theorem4BackTraj]
            linarith
          · have hy : (theorem4BackTraj 1 s) (1 : Fin 2) = -3 := by simp [theorem4BackTraj]
            linarith
    · intro i j hij s _
      have happ0 := extendedBackwardState_apply theorem4Problem theorem4BackTraj ![1, 1] 0 s
      have hy0 : ((extendedBackwardState theorem4Problem theorem4BackTraj ![1, 1] 0 s :
          Workspace2D) (1 : Fin 2)) = 3 := by
        calc ((extendedBackwardState theorem4Problem theorem4BackTraj ![1, 1] 0 s :
                Workspace2D) (1 : Fin 2))
            = ((if (![1, 1] : Fin 2 → ℝ) 0 < s then theorem4Problem.initState 0
                else theorem4BackTraj 0 s) : Workspace2D) (1 : Fin 2) :=
              congrArg (fun v : Workspace2D ↦ v (1 : Fin 2)) happ0
          _ = 3 := by rw [theorem4Problem_initState]; split_ifs <;> simp_all [theorem4BackTraj]
      have happ1 := extendedBackwardState_apply theorem4Problem theorem4BackTraj ![1, 1] 1 s
      have hy1 : ((extendedBackwardState theorem4Problem theorem4BackTraj ![1, 1] 1 s :
          Workspace2D) (1 : Fin 2)) = -3 := by
        calc ((extendedBackwardState theorem4Problem theorem4BackTraj ![1, 1] 1 s :
                Workspace2D) (1 : Fin 2))
            = ((if (![1, 1] : Fin 2 → ℝ) 1 < s then theorem4Problem.initState 1
                else theorem4BackTraj 1 s) : Workspace2D) (1 : Fin 2) :=
              congrArg (fun v : Workspace2D ↦ v (1 : Fin 2)) happ1
          _ = -3 := by rw [theorem4Problem_initState]; split_ifs <;> simp_all [theorem4BackTraj]
      obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
        · exact absurd rfl hij
        · exact boxFootprint_disjoint_of_y hy0 hy1
      · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
        · exact (boxFootprint_disjoint_of_y hy0 hy1).symm
        · exact absurd rfl hij
  have hminimax_opt : IsBackwardMinimaxOptimal theorem4Problem ![1, 1]
      theorem4BackTraj theorem4BackCtrl := by
    refine ⟨hback_feas, fun t_f' x_rev' u_rev' hfeas' ↦ ?_⟩
    rw [minimaxTildeCost_const_cost theorem4Problem 1 zero_le_one (![1, 1] : Fin 2 → ℝ)
        theorem4BackTraj theorem4BackCtrl (fun _ _ _ ↦ rfl),
      minimaxTildeCost_const_cost theorem4Problem 1 zero_le_one t_f' x_rev' u_rev'
        (fun _ _ _ ↦ rfl),
      one_mul, one_mul]
    have hH1 : alg2Horizon (![1, 1] : Fin 2 → ℝ) = 1 := alg2Horizon_const (K := 2) 1
    rw [hH1]
    obtain ⟨hT0, ⟨hinit, hcont, hctrl, hf_int, -, F, hderiv⟩, hgoal, -⟩ := hfeas'.1 0
    have hfeq : (fun s ↦ ((backwardMampProblem theorem4Problem).agent 0).f
        (x_rev' 0 s) (u_rev' 0 s)) = fun s ↦ -u_rev' 0 s := rfl
    rw [hfeq] at hf_int
    have hinit' : x_rev' 0 0 = !₂[2, 3] := hinit
    have hgoal' : x_rev' 0 (t_f' 0) = !₂[-2, 3] := hgoal
    have hint : ∫ s in (0 : ℝ)..t_f' 0, -u_rev' 0 s =
        (!₂[-2, 3] : Workspace2D) - !₂[2, 3] := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset
        ((uIcc_of_le hT0).symm ▸ hcont)
        (fun s hs ↦ by
          rw [min_eq_left hT0, max_eq_right hT0] at hs
          exact hderiv s hs)
        hf_int
      have hsub : x_rev' 0 (t_f' 0) - x_rev' 0 0 =
          (!₂[-2, 3] : Workspace2D) - !₂[2, 3] := by
        rw [hinit', hgoal']; rfl
      exact hftc.trans hsub
    have hnorm_lb : (4 : ℝ) ≤ ∫ s in (0 : ℝ)..t_f' 0, ‖u_rev' 0 s‖ := by
      have hd0 : (4 : ℝ) ≤ ‖(!₂[-2, 3] : Workspace2D) - !₂[2, 3]‖ := by
        have h0x :
            (((!₂[-2, 3] : Workspace2D) - !₂[2, 3]) : EuclideanSpace ℝ (Fin 2)) (0 : Fin 2) =
              -4 := by
          change (-2 : ℝ) - 2 = -4; norm_num
        calc (4 : ℝ) = |(-4 : ℝ)| := by norm_num
          _ = |(((!₂[-2, 3] : Workspace2D) - !₂[2, 3]) : EuclideanSpace ℝ (Fin 2))
                (0 : Fin 2)| := by
            rw [h0x]
          _ ≤ ‖(!₂[-2, 3] : Workspace2D) - !₂[2, 3]‖ :=
            PiLp.norm_apply_le ((!₂[-2, 3] : Workspace2D) - !₂[2, 3]) (0 : Fin 2)
      refine hd0.trans ?_
      have hnorm_eq :
          ‖(!₂[-2, 3] : Workspace2D) - !₂[2, 3]‖ =
            ‖∫ s in (0 : ℝ)..t_f' 0, -u_rev' 0 s‖ := congrArg norm hint.symm
      rw [hnorm_eq]
      simpa only [norm_neg] using
        intervalIntegral.norm_integral_le_integral_norm
          (μ := volume) (f := fun s ↦ -u_rev' 0 s) hT0
    have hint_u0 : IntervalIntegrable (u_rev' 0) volume 0 (t_f' 0) := by
      have hneg : (-(fun s ↦ -u_rev' 0 s)) = u_rev' 0 := funext fun s ↦ neg_neg (u_rev' 0 s)
      exact hneg ▸ hf_int.neg
    have hnorm_ub : ∫ s in (0 : ℝ)..t_f' 0, ‖u_rev' 0 s‖ ≤ 4 * t_f' 0 := by
      have hmono := intervalIntegral.integral_mono_on hT0 hint_u0.norm intervalIntegrable_const
        fun s hs ↦ hctrl s hs
      simpa [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm] using hmono
    have h1_le_t0 : 1 ≤ t_f' 0 := by linarith
    exact h1_le_t0.trans (le_alg2Horizon t_f' 0)
  have hsim := alg2_optimal_of_const_cost theorem4Problem 1 zero_le_one ![1, 1]
    theorem4BackTraj theorem4BackCtrl
    (fun _ ↦ by change ‖(0 : Workspace2D)‖ ≤ 4; norm_num)
    (fun _ ↦ rfl)
    (fun _ _ _ ↦ rfl) hminimax_opt
  have hH1 : alg2Horizon (![1, 1] : Fin 2 → ℝ) = 1 := alg2Horizon_const (K := 2) 1
  refine ⟨fun _ ↦ by simp [theorem4Problem_agent, boundedBoxAgent], hsim, ?_⟩
  rw [totalCost_eq_mul_of_const theorem4Problem 1 0 _ _ _ (fun _ _ _ ↦ rfl), hH1]
  norm_num

end MinTimeOptimality

end Papers.arxiv_2605_02019
