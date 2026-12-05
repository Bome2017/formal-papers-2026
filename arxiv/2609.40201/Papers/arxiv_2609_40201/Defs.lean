module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minsen Yuan, Amanuel Adane, James Humann,
   Yue Yu, "Nonlinear Trajectory Optimization Models for Uncrewed Aerial Vehicles with Mobile
   Charging Support", arXiv:2609.40201 (v1), https://arxiv.org/abs/2609.40201v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Disjunctive UAV Trajectory Optimization Model: Core Definitions

Core decision variables, stacked real Hilbert space carrier, unified charging/discharging battery
dynamics, and smooth and disjunctive trajectory constraints from Section II of Yuan, Adane,
Humann, and Yu (`arXiv:2609.40201v1`).

## Main declarations

* `Papers.arxiv_2609_40201.stepStart`, `Papers.arxiv_2609_40201.stepEnd`,
  `Papers.arxiv_2609_40201.lastTimestamp`:
  segment start, segment end, and terminal timestamp indices in `Fin N`.
* `Papers.arxiv_2609_40201.UAVTrajectory`, `Papers.arxiv_2609_40201.TrajectorySpace`,
  `Papers.arxiv_2609_40201.UAVTrajectory.toSpace`,
  `Papers.arxiv_2609_40201.UAVTrajectory.ofSpace`,
  `Papers.arxiv_2609_40201.UAVTrajectory.equivSpace`,
  `Papers.arxiv_2609_40201.UAVTrajectory.missionTime`:
  trajectory decision variables, stacked real Hilbert space carrier, smooth coordinate projections,
  and total mission-time objective.
* `Papers.arxiv_2609_40201.HasZeroDurationIdentity`,
  `Papers.arxiv_2609_40201.unifiedBatteryStep`,
  `Papers.arxiv_2609_40201.unifiedBatteryStep_zero_charge`,
  `Papers.arxiv_2609_40201.unifiedBatteryStep_full_charge`,
  `Papers.arxiv_2609_40201.contDiff_unifiedBatteryStep`:
  zero-duration battery identity, unified charging/discharging transition map, mode recovery, and
  `C^n` smoothness.
* `Papers.arxiv_2609_40201.TrajectoryProblem`,
  `Papers.arxiv_2609_40201.TrajectoryProblem.IsSmoothFeasible`,
  `Papers.arxiv_2609_40201.TrajectoryProblem.IsSmoothFeasible.energy_bounds_all`,
  `Papers.arxiv_2609_40201.speed_le_iff_norm_sq_le`,
  `Papers.arxiv_2609_40201.TrajectoryProblem.VisitsAllTasks`,
  `Papers.arxiv_2609_40201.TrajectoryProblem.IsChargingOnRegion`,
  `Papers.arxiv_2609_40201.TrajectoryProblem.IsModeDisjunctionStep`,
  `Papers.arxiv_2609_40201.TrajectoryProblem.IsDisjunctiveFeasible`,
  `Papers.arxiv_2609_40201.TrajectoryProblem.IsGeneralOCPFeasible`,
  `Papers.arxiv_2609_40201.TrajectoryProblem.energy_step_of_isGeneralOCPFeasible`,
  `Papers.arxiv_2609_40201.TrajectoryProblem.chargeDur_bounds_of_isGeneralOCPFeasible`:
  trajectory optimization problem data, smooth constraints, disjunctive task and charging-mode
  constraints, general disjunctive optimal control problem feasibility, and per-step properties.

## Source correspondence

From Minsen Yuan, Amanuel Adane, James Humann, and Yue Yu, *Nonlinear Trajectory Optimization
Models for Uncrewed Aerial Vehicles with Mobile Charging Support*, `arXiv:2609.40201v1`:

* Section II, and Section III-B (`method/method.tex`, stacked trajectory vector):
  `stepStart`, `stepEnd`, `lastTimestamp`, `UAVTrajectory`, `TrajectorySpace`,
  `UAVTrajectory.toSpace`, `UAVTrajectory.ofSpace`, `UAVTrajectory.equivSpace`.
* Equation `\label{eqn: obj}`: `UAVTrajectory.missionTime`,
  `UAVTrajectory.contDiff_missionTime_ofSpace`.
* Equations `\label{eqn:zero_duration_identity}`, and
  `\label{eq:batteryDynamics}`: `HasZeroDurationIdentity`, `unifiedBatteryStep`,
  `unifiedBatteryStep_zero_charge`, `unifiedBatteryStep_full_charge`, `contDiff_unifiedBatteryStep`.
* Equations `\label{eqn: speed_const}`, and
  `\label{opt: General_OCP}`: `TrajectoryProblem`, `speed_le_iff_norm_sq_le`,
  `TrajectoryProblem.IsSmoothFeasible`, `TrajectoryProblem.VisitsAllTasks`,
  `TrajectoryProblem.IsChargingOnRegion`, `TrajectoryProblem.IsModeDisjunctionStep`,
  `TrajectoryProblem.IsDisjunctiveFeasible`, `TrajectoryProblem.IsGeneralOCPFeasible`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace Papers.arxiv_2609_40201

/-! ### Discretized timestamp index helpers -/

/-- Starting timestamp index `k ∈ Fin N` of transition segment `k ∈ Fin (N - 1)`. -/
def stepStart {N : ℕ} (k : Fin (N - 1)) : Fin N :=
  ⟨k.val, by omega⟩

/-- Defining formula for `stepStart`. -/
theorem stepStart_def {N : ℕ} (k : Fin (N - 1)) :
    stepStart k = ⟨k.val, by omega⟩ := rfl

@[simp, grind =]
theorem stepStart_val {N : ℕ} (k : Fin (N - 1)) : (stepStart k).val = k.val := rfl

/-- Ending timestamp index `k + 1 ∈ Fin N` of transition segment `k ∈ Fin (N - 1)`. -/
def stepEnd {N : ℕ} (k : Fin (N - 1)) : Fin N :=
  ⟨k.val + 1, by omega⟩

/-- Defining formula for `stepEnd`. -/
theorem stepEnd_def {N : ℕ} (k : Fin (N - 1)) :
    stepEnd k = ⟨k.val + 1, by omega⟩ := rfl

@[simp, grind =]
theorem stepEnd_val {N : ℕ} (k : Fin (N - 1)) : (stepEnd k).val = k.val + 1 := rfl

/-- Terminal timestamp index `N - 1 ∈ Fin N` for a nonempty horizon `N ≠ 0`. -/
def lastTimestamp (N : ℕ) [NeZero N] : Fin N :=
  ⟨N - 1, Nat.sub_one_lt (NeZero.ne N)⟩

/-- Defining formula for `lastTimestamp`. -/
theorem lastTimestamp_def (N : ℕ) [NeZero N] :
    lastTimestamp N = ⟨N - 1, Nat.sub_one_lt (NeZero.ne N)⟩ := rfl

@[simp, grind =]
theorem lastTimestamp_val (N : ℕ) [NeZero N] : (lastTimestamp N).val = N - 1 := rfl

private lemma eq_zero_or_exists_stepEnd {N : ℕ} [NeZero N] (i : Fin N) :
    i = 0 ∨ ∃ k : Fin (N - 1), i = stepEnd k := by
  rcases Nat.eq_zero_or_pos i.val with hi | hi
  · left
    exact Fin.ext hi
  · right
    refine ⟨⟨i.val - 1, by omega⟩, Fin.ext ?_⟩
    simp only [stepEnd_val]
    omega

/-! ### Trajectory decision variables and stacked real Hilbert space -/

/-- Discretized UAV trajectory decision variables over `N` timestamps in `ℝ^d`: positions `r_k`,
normalized battery levels `e_k`, segment durations `s_k`, and charging durations `c_k`. -/
@[ext]
structure UAVTrajectory (N d : ℕ) where
  /-- UAV spatial position `r_k ∈ ℝ^d` at each timestamp `k ∈ Fin N`. -/
  pos : Fin N → EuclideanSpace ℝ (Fin d)
  /-- Normalized UAV battery level `e_k ∈ ℝ` at each timestamp `k ∈ Fin N`. -/
  energy : Fin N → ℝ
  /-- Time duration `s_k ∈ ℝ` elapsed between timestamps `k` and `k + 1`. -/
  stepDur : Fin (N - 1) → ℝ
  /-- Charging duration `c_k ∈ ℝ` allocated between timestamps `k` and `k + 1`. -/
  chargeDur : Fin (N - 1) → ℝ

/-- Stacked finite-dimensional real Hilbert space of discretized UAV trajectory variables equipped
with the `L²` inner product across positions, battery levels, segment durations, and charging
durations. -/
abbrev TrajectorySpace (N d : ℕ) : Type :=
  WithLp 2
    (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) ×
      WithLp 2
        (EuclideanSpace ℝ (Fin N) ×
          WithLp 2 (EuclideanSpace ℝ (Fin (N - 1)) × EuclideanSpace ℝ (Fin (N - 1)))))

namespace UAVTrajectory

/-- Embeds a discretized UAV trajectory into the stacked real Hilbert space `TrajectorySpace N d`.
-/
def toSpace {N d : ℕ} (x : UAVTrajectory N d) : TrajectorySpace N d :=
  WithLp.toLp 2
    (WithLp.toLp 2 x.pos,
      WithLp.toLp 2
        (WithLp.toLp 2 x.energy,
          WithLp.toLp 2 (WithLp.toLp 2 x.stepDur, WithLp.toLp 2 x.chargeDur)))

/-- Defining formula for `UAVTrajectory.toSpace`. -/
theorem toSpace_def {N d : ℕ} (x : UAVTrajectory N d) :
    x.toSpace =
      WithLp.toLp 2
        (WithLp.toLp 2 x.pos,
          WithLp.toLp 2
            (WithLp.toLp 2 x.energy,
              WithLp.toLp 2 (WithLp.toLp 2 x.stepDur, WithLp.toLp 2 x.chargeDur))) := rfl

/-- Reconstructs a discretized UAV trajectory from a vector in `TrajectorySpace N d`. -/
def ofSpace {N d : ℕ} (v : TrajectorySpace N d) : UAVTrajectory N d where
  pos := v.fst
  energy := v.snd.fst
  stepDur := v.snd.snd.fst
  chargeDur := v.snd.snd.snd

/-- Defining formula for `UAVTrajectory.ofSpace`. -/
theorem ofSpace_def {N d : ℕ} (v : TrajectorySpace N d) :
    ofSpace v =
      { pos := v.fst
        energy := v.snd.fst
        stepDur := v.snd.snd.fst
        chargeDur := v.snd.snd.snd } := rfl

@[simp, grind =]
theorem ofSpace_pos {N d : ℕ} (v : TrajectorySpace N d) : (ofSpace v).pos = v.fst := rfl

@[simp, grind =]
theorem ofSpace_energy {N d : ℕ} (v : TrajectorySpace N d) : (ofSpace v).energy = v.snd.fst := rfl

@[simp, grind =]
theorem ofSpace_stepDur {N d : ℕ} (v : TrajectorySpace N d) :
    (ofSpace v).stepDur = v.snd.snd.fst := rfl

@[simp, grind =]
theorem ofSpace_chargeDur {N d : ℕ} (v : TrajectorySpace N d) :
    (ofSpace v).chargeDur = v.snd.snd.snd := rfl

@[simp, grind =]
theorem ofSpace_toSpace {N d : ℕ} (x : UAVTrajectory N d) : ofSpace x.toSpace = x := by
  ext <;> rfl

@[simp, grind =]
theorem toSpace_ofSpace {N d : ℕ} (v : TrajectorySpace N d) : (ofSpace v).toSpace = v := rfl

/-- Canonical bijection between `UAVTrajectory N d` and the stacked Hilbert space
`TrajectorySpace N d`. -/
def equivSpace (N d : ℕ) : UAVTrajectory N d ≃ TrajectorySpace N d where
  toFun := toSpace
  invFun := ofSpace
  left_inv := ofSpace_toSpace
  right_inv := toSpace_ofSpace

@[simp, grind =]
theorem equivSpace_apply {N d : ℕ} (x : UAVTrajectory N d) : equivSpace N d x = x.toSpace := rfl

@[simp, grind =]
theorem equivSpace_symm_apply {N d : ℕ} (v : TrajectorySpace N d) :
    (equivSpace N d).symm v = ofSpace v := rfl

/-- Evaluating the `k`-th position vector on `TrajectorySpace N d` is smooth (`C^∞`). -/
theorem contDiff_ofSpace_pos_apply {N d : ℕ} (k : Fin N) :
    ContDiff ℝ ⊤ (fun v : TrajectorySpace N d ↦ (ofSpace v).pos k) := by
  let L₁ :=
    WithLp.fstL 2 ℝ (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)))
      (WithLp 2
        (EuclideanSpace ℝ (Fin N) ×
          WithLp 2 (EuclideanSpace ℝ (Fin (N - 1)) × EuclideanSpace ℝ (Fin (N - 1)))))
  exact (contDiff_piLp_apply (p := 2) (i := k)).comp L₁.contDiff

/-- Evaluating the `k`-th scalar battery level on `TrajectorySpace N d` is smooth (`C^∞`). -/
theorem contDiff_ofSpace_energy_apply {N d : ℕ} (k : Fin N) :
    ContDiff ℝ ⊤ (fun v : TrajectorySpace N d ↦ (ofSpace v).energy k) := by
  let L₁ :=
    WithLp.sndL 2 ℝ (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)))
      (WithLp 2
        (EuclideanSpace ℝ (Fin N) ×
          WithLp 2 (EuclideanSpace ℝ (Fin (N - 1)) × EuclideanSpace ℝ (Fin (N - 1)))))
  let L₂ :=
    WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin N))
      (WithLp 2 (EuclideanSpace ℝ (Fin (N - 1)) × EuclideanSpace ℝ (Fin (N - 1))))
  exact (contDiff_piLp_apply (p := 2) (i := k)).comp (L₂.comp L₁).contDiff

/-- Evaluating the `k`-th segment duration on `TrajectorySpace N d` is smooth (`C^∞`). -/
theorem contDiff_ofSpace_stepDur_apply {N d : ℕ} (k : Fin (N - 1)) :
    ContDiff ℝ ⊤ (fun v : TrajectorySpace N d ↦ (ofSpace v).stepDur k) := by
  let L₁ :=
    WithLp.sndL 2 ℝ (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)))
      (WithLp 2
        (EuclideanSpace ℝ (Fin N) ×
          WithLp 2 (EuclideanSpace ℝ (Fin (N - 1)) × EuclideanSpace ℝ (Fin (N - 1)))))
  let L₂ :=
    WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin N))
      (WithLp 2 (EuclideanSpace ℝ (Fin (N - 1)) × EuclideanSpace ℝ (Fin (N - 1))))
  let L₃ :=
    WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin (N - 1))) (EuclideanSpace ℝ (Fin (N - 1)))
  exact (contDiff_piLp_apply (p := 2) (i := k)).comp (L₃.comp (L₂.comp L₁)).contDiff

/-- Evaluating the `k`-th charging duration on `TrajectorySpace N d` is smooth (`C^∞`). -/
theorem contDiff_ofSpace_chargeDur_apply {N d : ℕ} (k : Fin (N - 1)) :
    ContDiff ℝ ⊤ (fun v : TrajectorySpace N d ↦ (ofSpace v).chargeDur k) := by
  let L₁ :=
    WithLp.sndL 2 ℝ (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)))
      (WithLp 2
        (EuclideanSpace ℝ (Fin N) ×
          WithLp 2 (EuclideanSpace ℝ (Fin (N - 1)) × EuclideanSpace ℝ (Fin (N - 1)))))
  let L₂ :=
    WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin N))
      (WithLp 2 (EuclideanSpace ℝ (Fin (N - 1)) × EuclideanSpace ℝ (Fin (N - 1))))
  let L₃ :=
    WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin (N - 1))) (EuclideanSpace ℝ (Fin (N - 1)))
  exact (contDiff_piLp_apply (p := 2) (i := k)).comp (L₃.comp (L₂.comp L₁)).contDiff

/-! ### Total mission-time objective -/

/-- Total mission time `∑ k, s_k` of a discretized UAV trajectory. -/
def missionTime {N d : ℕ} (x : UAVTrajectory N d) : ℝ :=
  ∑ k : Fin (N - 1), x.stepDur k

/-- Defining formula for `UAVTrajectory.missionTime`. -/
theorem missionTime_def {N d : ℕ} (x : UAVTrajectory N d) :
    x.missionTime = ∑ k : Fin (N - 1), x.stepDur k := rfl

/-- The mission-time objective is smooth (`C^∞`) on the stacked Hilbert space
`TrajectorySpace N d`. -/
theorem contDiff_missionTime_ofSpace {N d : ℕ} :
    ContDiff ℝ ⊤ (fun v : TrajectorySpace N d ↦ (ofSpace v).missionTime) :=
  ContDiff.sum fun k _ ↦ contDiff_ofSpace_stepDur_apply k

end UAVTrajectory

/-! ### Unified battery dynamics -/

/-- Zero-duration identity `f_c(e, 0) = e` and `f_d(e, 0) = e` for charging and discharging battery
evolution maps. -/
def HasZeroDurationIdentity (fc fd : ℝ → ℝ → ℝ) : Prop :=
  (∀ e : ℝ, fc e 0 = e) ∧ ∀ e : ℝ, fd e 0 = e

/-- Defining condition for `HasZeroDurationIdentity`. -/
theorem hasZeroDurationIdentity_def (fc fd : ℝ → ℝ → ℝ) :
    HasZeroDurationIdentity fc fd = ((∀ e : ℝ, fc e 0 = e) ∧ ∀ e : ℝ, fd e 0 = e) := rfl

@[simp, grind =]
theorem hasZeroDurationIdentity_iff {fc fd : ℝ → ℝ → ℝ} :
    HasZeroDurationIdentity fc fd ↔ (∀ e : ℝ, fc e 0 = e) ∧ ∀ e : ℝ, fd e 0 = e := Iff.rfl

/-- Unified single-step battery update `f(e, s, c) = f_c(e, c) + f_d(e, s - c) - e` combining
charging map `fc` and discharging map `fd`. -/
def unifiedBatteryStep (fc fd : ℝ → ℝ → ℝ) (e s c : ℝ) : ℝ :=
  fc e c + fd e (s - c) - e

/-- Defining formula for `unifiedBatteryStep`. -/
theorem unifiedBatteryStep_def (fc fd : ℝ → ℝ → ℝ) (e s c : ℝ) :
    unifiedBatteryStep fc fd e s c = fc e c + fd e (s - c) - e := rfl

/-- Under `HasZeroDurationIdentity`, setting charging duration `c = 0` in `unifiedBatteryStep`
recovers the pure discharging update `fd e s`. -/
theorem unifiedBatteryStep_zero_charge {fc fd : ℝ → ℝ → ℝ} (h : HasZeroDurationIdentity fc fd)
    (e s : ℝ) :
    unifiedBatteryStep fc fd e s 0 = fd e s := by
  rw [unifiedBatteryStep_def, h.1 e, sub_zero, add_sub_cancel_left]

/-- Under `HasZeroDurationIdentity`, setting charging duration `c = s` in `unifiedBatteryStep`
recovers the pure charging update `fc e s`. -/
theorem unifiedBatteryStep_full_charge {fc fd : ℝ → ℝ → ℝ} (h : HasZeroDurationIdentity fc fd)
    (e s : ℝ) :
    unifiedBatteryStep fc fd e s s = fc e s := by
  rw [unifiedBatteryStep_def, sub_self, h.2 e, add_sub_cancel_right]

/-- If `Function.uncurry fc` and `Function.uncurry fd` are `C^n`, then `unifiedBatteryStep fc fd` is
jointly `C^n` in `(e, s, c)`. -/
theorem contDiff_unifiedBatteryStep {fc fd : ℝ → ℝ → ℝ} {n : WithTop ℕ∞}
    (hfc : ContDiff ℝ n (Function.uncurry fc)) (hfd : ContDiff ℝ n (Function.uncurry fd)) :
    ContDiff ℝ n (fun p : ℝ × ℝ × ℝ ↦ unifiedBatteryStep fc fd p.1 p.2.1 p.2.2) := by
  have hc : ContDiff ℝ n (fun p : ℝ × ℝ × ℝ ↦ fc p.1 p.2.2) :=
    hfc.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))
  have hd : ContDiff ℝ n (fun p : ℝ × ℝ × ℝ ↦ fd p.1 (p.2.1 - p.2.2)) :=
    hfd.comp (contDiff_fst.prodMk
      ((contDiff_fst.comp contDiff_snd).sub (contDiff_snd.comp contDiff_snd)))
  exact (hc.add hd).sub contDiff_fst

/-! ### Trajectory optimization problem data and smooth/disjunctive constraints -/

/-- Problem instance parameters for UAV trajectory optimization with `N` timestamps in `ℝ^d`, `τ`
task locations, and `J` mobile charging regions each defined by `l` scalar inequality constraints.
-/
@[ext]
structure TrajectoryProblem (N d τ J l : ℕ) where
  /-- Prescribed initial UAV position `r̄_0 ∈ ℝ^d`. -/
  initPos : EuclideanSpace ℝ (Fin d)
  /-- Prescribed terminal UAV position `r̄_f ∈ ℝ^d`. -/
  finalPos : EuclideanSpace ℝ (Fin d)
  /-- Maximum UAV flight speed `v_d`. -/
  maxSpeed : ℝ
  /-- Minimum allowable battery level `e_min`. -/
  eMin : ℝ
  /-- Maximum allowable battery level `e_max`. -/
  eMax : ℝ
  /-- Minimum allowable step duration `s_min`. -/
  sMin : ℝ
  /-- Maximum allowable step duration `s_max`. -/
  sMax : ℝ
  /-- Charging battery dynamics map `f_c(e, t)`. -/
  chargeMap : ℝ → ℝ → ℝ
  /-- Discharging battery dynamics map `f_d(e, t)`. -/
  dischargeMap : ℝ → ℝ → ℝ
  /-- Spatial coordinates `a_i ∈ ℝ^d` of the `τ` mission tasks. -/
  taskLoc : Fin τ → EuclideanSpace ℝ (Fin d)
  /-- Mobile charging constraint map `g_j(r_k, r_{k+1}, s_k) ∈ ℝ^l` for region `j ∈ Fin J`. -/
  chargeConstr :
    Fin J → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin l)

/-- For nonnegative maximum speed `vd` and nonnegative duration `s`, the Euclidean displacement
bound `‖rNext - rCurr‖ ≤ vd * s` is equivalent to its smooth squared form
`‖rNext - rCurr‖ ^ 2 ≤ (vd * s) ^ 2`. -/
theorem speed_le_iff_norm_sq_le {d : ℕ} {rNext rCurr : EuclideanSpace ℝ (Fin d)} {vd s : ℝ}
    (hvd : 0 ≤ vd) (hs : 0 ≤ s) :
    ‖rNext - rCurr‖ ≤ vd * s ↔ ‖rNext - rCurr‖ ^ 2 ≤ (vd * s) ^ 2 :=
  (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hvd hs)).symm

namespace TrajectoryProblem

/-- Smooth trajectory constraints: boundary positions, full initial charge, maximum flight speed,
step-end battery bounds, step-duration box bounds, and unified battery dynamics. -/
def IsSmoothFeasible {N d τ J l : ℕ} [NeZero N] (P : TrajectoryProblem N d τ J l)
    (x : UAVTrajectory N d) : Prop :=
  x.pos 0 = P.initPos ∧
    x.pos (lastTimestamp N) = P.finalPos ∧
    x.energy 0 = P.eMax ∧
    (∀ k : Fin (N - 1), ‖x.pos (stepEnd k) - x.pos (stepStart k)‖ ≤ P.maxSpeed * x.stepDur k) ∧
    (∀ k : Fin (N - 1), P.eMin ≤ x.energy (stepEnd k) ∧ x.energy (stepEnd k) ≤ P.eMax) ∧
    (∀ k : Fin (N - 1), P.sMin ≤ x.stepDur k ∧ x.stepDur k ≤ P.sMax) ∧
    ∀ k : Fin (N - 1),
      x.energy (stepEnd k) =
        unifiedBatteryStep P.chargeMap P.dischargeMap (x.energy (stepStart k))
          (x.stepDur k) (x.chargeDur k)

/-- Defining condition for `TrajectoryProblem.IsSmoothFeasible`. -/
theorem isSmoothFeasible_def {N d τ J l : ℕ} [NeZero N] (P : TrajectoryProblem N d τ J l)
    (x : UAVTrajectory N d) :
    P.IsSmoothFeasible x =
      (x.pos 0 = P.initPos ∧
        x.pos (lastTimestamp N) = P.finalPos ∧
        x.energy 0 = P.eMax ∧
        (∀ k : Fin (N - 1),
          ‖x.pos (stepEnd k) - x.pos (stepStart k)‖ ≤ P.maxSpeed * x.stepDur k) ∧
        (∀ k : Fin (N - 1), P.eMin ≤ x.energy (stepEnd k) ∧ x.energy (stepEnd k) ≤ P.eMax) ∧
        (∀ k : Fin (N - 1), P.sMin ≤ x.stepDur k ∧ x.stepDur k ≤ P.sMax) ∧
        ∀ k : Fin (N - 1),
          x.energy (stepEnd k) =
            unifiedBatteryStep P.chargeMap P.dischargeMap (x.energy (stepStart k))
              (x.stepDur k) (x.chargeDur k)) := rfl

@[simp, grind =]
theorem isSmoothFeasible_iff {N d τ J l : ℕ} [NeZero N] {P : TrajectoryProblem N d τ J l}
    {x : UAVTrajectory N d} :
    P.IsSmoothFeasible x ↔
      x.pos 0 = P.initPos ∧
        x.pos (lastTimestamp N) = P.finalPos ∧
        x.energy 0 = P.eMax ∧
        (∀ k : Fin (N - 1),
          ‖x.pos (stepEnd k) - x.pos (stepStart k)‖ ≤ P.maxSpeed * x.stepDur k) ∧
        (∀ k : Fin (N - 1), P.eMin ≤ x.energy (stepEnd k) ∧ x.energy (stepEnd k) ≤ P.eMax) ∧
        (∀ k : Fin (N - 1), P.sMin ≤ x.stepDur k ∧ x.stepDur k ≤ P.sMax) ∧
        ∀ k : Fin (N - 1),
          x.energy (stepEnd k) =
            unifiedBatteryStep P.chargeMap P.dischargeMap (x.energy (stepStart k))
              (x.stepDur k) (x.chargeDur k) := Iff.rfl

/-- Every timestamp along a smooth-feasible trajectory satisfies `eMin ≤ x.energy k ≤ eMax`
whenever `eMin ≤ eMax`. -/
theorem IsSmoothFeasible.energy_bounds_all {N d τ J l : ℕ} [NeZero N]
    {P : TrajectoryProblem N d τ J l} {x : UAVTrajectory N d} (h : P.IsSmoothFeasible x)
    (he : P.eMin ≤ P.eMax) (k : Fin N) :
    P.eMin ≤ x.energy k ∧ x.energy k ≤ P.eMax := by
  rcases eq_zero_or_exists_stepEnd k with rfl | ⟨j, rfl⟩
  · rw [h.2.2.1]
    exact ⟨he, le_rfl⟩
  · exact h.2.2.2.2.1 j

/-- Task-visitation disjunction: every task location `a_i` is visited at some timestamp `k`. -/
def VisitsAllTasks {N d τ J l : ℕ} (P : TrajectoryProblem N d τ J l)
    (x : UAVTrajectory N d) : Prop :=
  ∀ i : Fin τ, ∃ k : Fin N, x.pos k = P.taskLoc i

/-- Defining condition for `TrajectoryProblem.VisitsAllTasks`. -/
theorem visitsAllTasks_def {N d τ J l : ℕ} (P : TrajectoryProblem N d τ J l)
    (x : UAVTrajectory N d) :
    P.VisitsAllTasks x = ∀ i : Fin τ, ∃ k : Fin N, x.pos k = P.taskLoc i := rfl

@[simp, grind =]
theorem visitsAllTasks_iff {N d τ J l : ℕ} {P : TrajectoryProblem N d τ J l}
    {x : UAVTrajectory N d} :
    P.VisitsAllTasks x ↔ ∀ i : Fin τ, ∃ k : Fin N, x.pos k = P.taskLoc i := Iff.rfl

/-- Charging condition on mobile charging region `j` during segment `k`: full segment duration is
allocated to charging (`c_k = s_k`) and all `l` scalar constraints of `g_j(r_k, r_{k+1}, s_k)` are
nonpositive. -/
def IsChargingOnRegion {N d τ J l : ℕ} (P : TrajectoryProblem N d τ J l)
    (x : UAVTrajectory N d) (k : Fin (N - 1)) (j : Fin J) : Prop :=
  x.chargeDur k = x.stepDur k ∧
    ∀ m : Fin l,
      P.chargeConstr j (x.pos (stepStart k)) (x.pos (stepEnd k)) (x.stepDur k) m ≤ 0

/-- Defining condition for `TrajectoryProblem.IsChargingOnRegion`. -/
theorem isChargingOnRegion_def {N d τ J l : ℕ} (P : TrajectoryProblem N d τ J l)
    (x : UAVTrajectory N d) (k : Fin (N - 1)) (j : Fin J) :
    P.IsChargingOnRegion x k j =
      (x.chargeDur k = x.stepDur k ∧
        ∀ m : Fin l,
          P.chargeConstr j (x.pos (stepStart k)) (x.pos (stepEnd k)) (x.stepDur k) m ≤ 0) := rfl

@[simp, grind =]
theorem isChargingOnRegion_iff {N d τ J l : ℕ} {P : TrajectoryProblem N d τ J l}
    {x : UAVTrajectory N d} {k : Fin (N - 1)} {j : Fin J} :
    P.IsChargingOnRegion x k j ↔
      x.chargeDur k = x.stepDur k ∧
        ∀ m : Fin l,
          P.chargeConstr j (x.pos (stepStart k)) (x.pos (stepEnd k)) (x.stepDur k) m ≤ 0 :=
  Iff.rfl

/-- Single-step charging/discharging disjunction: on segment `k`, either the UAV charges within some
prescribed region `j ∈ Fin J` or no charging occurs (`c_k = 0`). -/
def IsModeDisjunctionStep {N d τ J l : ℕ} (P : TrajectoryProblem N d τ J l)
    (x : UAVTrajectory N d) (k : Fin (N - 1)) : Prop :=
  (∃ j : Fin J, P.IsChargingOnRegion x k j) ∨ x.chargeDur k = 0

/-- Defining condition for `TrajectoryProblem.IsModeDisjunctionStep`. -/
theorem isModeDisjunctionStep_def {N d τ J l : ℕ} (P : TrajectoryProblem N d τ J l)
    (x : UAVTrajectory N d) (k : Fin (N - 1)) :
    P.IsModeDisjunctionStep x k =
      ((∃ j : Fin J, P.IsChargingOnRegion x k j) ∨ x.chargeDur k = 0) := rfl

@[simp, grind =]
theorem isModeDisjunctionStep_iff {N d τ J l : ℕ} {P : TrajectoryProblem N d τ J l}
    {x : UAVTrajectory N d} {k : Fin (N - 1)} :
    P.IsModeDisjunctionStep x k ↔
      (∃ j : Fin J, P.IsChargingOnRegion x k j) ∨ x.chargeDur k = 0 := Iff.rfl

/-- Combined disjunctive feasibility: all mission tasks are visited and every transition step
satisfies the charging/discharging mode disjunction. -/
def IsDisjunctiveFeasible {N d τ J l : ℕ} (P : TrajectoryProblem N d τ J l)
    (x : UAVTrajectory N d) : Prop :=
  P.VisitsAllTasks x ∧ ∀ k : Fin (N - 1), P.IsModeDisjunctionStep x k

/-- Defining condition for `TrajectoryProblem.IsDisjunctiveFeasible`. -/
theorem isDisjunctiveFeasible_def {N d τ J l : ℕ} (P : TrajectoryProblem N d τ J l)
    (x : UAVTrajectory N d) :
    P.IsDisjunctiveFeasible x =
      (P.VisitsAllTasks x ∧ ∀ k : Fin (N - 1), P.IsModeDisjunctionStep x k) := rfl

@[simp, grind =]
theorem isDisjunctiveFeasible_iff {N d τ J l : ℕ} {P : TrajectoryProblem N d τ J l}
    {x : UAVTrajectory N d} :
    P.IsDisjunctiveFeasible x ↔
      P.VisitsAllTasks x ∧ ∀ k : Fin (N - 1), P.IsModeDisjunctionStep x k := Iff.rfl

/-- Full feasibility for the general disjunctive UAV trajectory optimization problem, combining
smooth physical constraints with disjunctive task and charging-mode constraints. -/
def IsGeneralOCPFeasible {N d τ J l : ℕ} [NeZero N] (P : TrajectoryProblem N d τ J l)
    (x : UAVTrajectory N d) : Prop :=
  P.IsSmoothFeasible x ∧ P.IsDisjunctiveFeasible x

/-- Defining condition for `TrajectoryProblem.IsGeneralOCPFeasible`. -/
theorem isGeneralOCPFeasible_def {N d τ J l : ℕ} [NeZero N] (P : TrajectoryProblem N d τ J l)
    (x : UAVTrajectory N d) :
    P.IsGeneralOCPFeasible x = (P.IsSmoothFeasible x ∧ P.IsDisjunctiveFeasible x) := rfl

@[simp, grind =]
theorem isGeneralOCPFeasible_iff {N d τ J l : ℕ} [NeZero N] {P : TrajectoryProblem N d τ J l}
    {x : UAVTrajectory N d} :
    P.IsGeneralOCPFeasible x ↔ P.IsSmoothFeasible x ∧ P.IsDisjunctiveFeasible x := Iff.rfl

/-- Along any feasible trajectory of the general disjunctive OCP whose charging and discharging maps
satisfy `HasZeroDurationIdentity`, every segment `k` evolves either according to pure discharging
(`c_k = 0`) or according to pure charging on some admissible region `j ∈ Fin J` (`c_k = s_k`). -/
theorem energy_step_of_isGeneralOCPFeasible {N d τ J l : ℕ} [NeZero N]
    {P : TrajectoryProblem N d τ J l} {x : UAVTrajectory N d} (hFeas : P.IsGeneralOCPFeasible x)
    (hZero : HasZeroDurationIdentity P.chargeMap P.dischargeMap) (k : Fin (N - 1)) :
    (x.chargeDur k = 0 ∧
        x.energy (stepEnd k) = P.dischargeMap (x.energy (stepStart k)) (x.stepDur k)) ∨
      ∃ j : Fin J,
        P.IsChargingOnRegion x k j ∧
          x.energy (stepEnd k) = P.chargeMap (x.energy (stepStart k)) (x.stepDur k) := by
  have hDyn := hFeas.1.2.2.2.2.2.2 k
  rcases hFeas.2.2 k with ⟨j, hj⟩ | hc0
  · right
    refine ⟨j, hj, ?_⟩
    rw [hDyn, hj.1, unifiedBatteryStep_full_charge hZero]
  · left
    refine ⟨hc0, ?_⟩
    rw [hDyn, hc0, unifiedBatteryStep_zero_charge hZero]

/-- Along any feasible trajectory of the general disjunctive OCP with `0 ≤ sMin`, every charging
duration satisfies `0 ≤ x.chargeDur k ≤ x.stepDur k`. -/
theorem chargeDur_bounds_of_isGeneralOCPFeasible {N d τ J l : ℕ} [NeZero N]
    {P : TrajectoryProblem N d τ J l} {x : UAVTrajectory N d} (hFeas : P.IsGeneralOCPFeasible x)
    (hsMin : 0 ≤ P.sMin) (k : Fin (N - 1)) :
    0 ≤ x.chargeDur k ∧ x.chargeDur k ≤ x.stepDur k := by
  have hsNonneg : 0 ≤ x.stepDur k := hsMin.trans (hFeas.1.2.2.2.2.2.1 k).1
  rcases hFeas.2.2 k with ⟨_, hj⟩ | hc0
  · rw [hj.1]
    exact ⟨hsNonneg, le_rfl⟩
  · rw [hc0]
    exact ⟨le_rfl, hsNonneg⟩

end TrajectoryProblem

end Papers.arxiv_2609_40201
