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

public import Papers.arxiv_2609_40201.Defs

/-!
# Big-M Mixed-Integer Nonlinear Programming (MINLP) Reformulation

Big-M binary schedule variables, binary constraint encoding, unconditional soundness, Big-M
completeness, trajectory-wise and compact-set Big-M existence, optimal mission-time equivalence
with the general disjunctive trajectory optimization problem, and concrete non-vacuity and
sharpness benchmarks from Section III-A of Yuan, Adane, Humann, and Yu (`arXiv:2609.40201v1`).

## Main declarations

* `Papers.arxiv_2609_40201.MINLPSchedule`,
  `Papers.arxiv_2609_40201.TrajectoryProblem.IsBinaryFeasible`,
  `Papers.arxiv_2609_40201.TrajectoryProblem.IsMINLPFeasible`,
  `Papers.arxiv_2609_40201.TrajectoryProblem.IsBoundedByBigM`,
  `Papers.arxiv_2609_40201.TrajectoryProblem.IsBoundedByBigM.mono`:
  Big-M binary schedule variables and constraints.
* `Papers.arxiv_2609_40201.TrajectoryProblem.IsBinaryFeasible.isDisjunctiveFeasible`,
  `Papers.arxiv_2609_40201.TrajectoryProblem.IsMINLPFeasible.isGeneralOCPFeasible`:
  unconditional soundness of the Big-M binary encoding for every `μ ∈ ℝ`.
* `Papers.arxiv_2609_40201.TrajectoryProblem.exists_minlpSchedule_of_isDisjunctiveFeasible`,
  `Papers.arxiv_2609_40201.TrajectoryProblem.exists_isMINLPFeasible_iff_isGeneralOCPFeasible`,
  `Papers.arxiv_2609_40201.TrajectoryProblem.exists_pos_bigM_of_trajectory`,
  `Papers.arxiv_2609_40201.TrajectoryProblem.exists_pos_bigM_of_isCompact`,
  `Papers.arxiv_2609_40201.TrajectoryProblem.setOf_missionTime_isMINLPFeasible_eq`,
  `Papers.arxiv_2609_40201.TrajectoryProblem.sInf_missionTime_isMINLPFeasible_eq`:
  Big-M completeness, existence of valid Big-M constants, and exact mission-time equivalence.
* `Papers.arxiv_2609_40201.planarPt`, `Papers.arxiv_2609_40201.planarMissionBenchmark`,
  `Papers.arxiv_2609_40201.planarBenchmarkTrajectory`,
  `Papers.arxiv_2609_40201.isGeneralOCPFeasible_planarBenchmarkTrajectory`,
  `Papers.arxiv_2609_40201.exists_isMINLPFeasible_planarBenchmarkTrajectory`,
  `Papers.arxiv_2609_40201.not_exists_isMINLPFeasible_planarBenchmarkTrajectory_half`:
  concrete planar mission benchmark demonstrating joint feasibility and sharpness of `μ`.

## Source correspondence

Anchored to `method/method.tex` (lines 36–68):

* Equations `\label{eq: binaryConstraints}`, and `\label{opt: MINLP}`:
  `MINLPSchedule`, `TrajectoryProblem.IsBinaryFeasible`, `TrajectoryProblem.IsMINLPFeasible`,
  `TrajectoryProblem.IsBoundedByBigM`,
  `TrajectoryProblem.IsBinaryFeasible.isDisjunctiveFeasible`,
  `TrajectoryProblem.IsMINLPFeasible.isGeneralOCPFeasible`,
  `TrajectoryProblem.exists_minlpSchedule_of_isDisjunctiveFeasible`,
  `TrajectoryProblem.exists_isMINLPFeasible_iff_isGeneralOCPFeasible`,
  `TrajectoryProblem.exists_pos_bigM_of_trajectory`,
  `TrajectoryProblem.exists_pos_bigM_of_isCompact`,
  `TrajectoryProblem.setOf_missionTime_isMINLPFeasible_eq`,
  `TrajectoryProblem.sInf_missionTime_isMINLPFeasible_eq`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_40201

/-! ### Big-M mixed-integer nonlinear programming reformulation -/

/-- Discrete schedule variables for the Big-M MINLP formulation: binary task-visit indicators
`taskBin k i` (`U_{ki}`) and binary charging/discharging mode indicators `modeBin k j` (`Z_{kj}`).
-/
@[ext]
structure MINLPSchedule (N τ J : ℕ) where
  /-- Task-assignment indicator `U_{ki}` for timestamp `k ∈ Fin N` and task `i ∈ Fin τ`. -/
  taskBin : Fin N → Fin τ → ℝ
  /-- Mode-selection indicator `Z_{kj}` for step `k ∈ Fin (N - 1)` and mode `j ∈ Fin (J + 1)`,
  where `j.castSucc` encodes charging on region `j ∈ Fin J` and `Fin.last J` encodes discharging. -/
  modeBin : Fin (N - 1) → Fin (J + 1) → ℝ

namespace TrajectoryProblem

/-- Big-M binary constraints coupling a continuous trajectory `x` with binary schedule `b` at
Big-M parameter `μ`:
1. `∑ k, U_{ki} = 1` and `U_{ki} ∈ {0, 1}`;
2. `‖r_k - a_i‖_∞ ≤ μ (1 - U_{ki})`;
3. `∑ j, Z_{kj} = 1` and `Z_{kj} ∈ {0, 1}`;
4. `|c_k - s_k| ≤ μ (1 - Z_{kj})` for `j ∈ Fin J`;
5. `g_j(r_k, r_{k+1}, s_k) ≤ μ (1 - Z_{kj}) 1^l` componentwise for `j ∈ Fin J`;
6. `|c_k| ≤ μ (1 - Z_{k, J+1})`. -/
def IsBinaryFeasible {N d τ J l : ℕ} (P : TrajectoryProblem N d τ J l) (μ : ℝ)
    (x : UAVTrajectory N d) (b : MINLPSchedule N τ J) : Prop :=
  (∀ i : Fin τ, ∑ k : Fin N, b.taskBin k i = 1) ∧
    (∀ k : Fin N, ∀ i : Fin τ, b.taskBin k i = 0 ∨ b.taskBin k i = 1) ∧
    (∀ k : Fin N, ∀ i : Fin τ, ‖(x.pos k - P.taskLoc i).ofLp‖ ≤ μ * (1 - b.taskBin k i)) ∧
    (∀ k : Fin (N - 1), ∑ j : Fin (J + 1), b.modeBin k j = 1) ∧
    (∀ k : Fin (N - 1), ∀ j : Fin (J + 1), b.modeBin k j = 0 ∨ b.modeBin k j = 1) ∧
    (∀ k : Fin (N - 1), ∀ j : Fin J,
      |x.chargeDur k - x.stepDur k| ≤ μ * (1 - b.modeBin k j.castSucc)) ∧
    (∀ k : Fin (N - 1), ∀ j : Fin J, ∀ m : Fin l,
      P.chargeConstr j (x.pos (stepStart k)) (x.pos (stepEnd k)) (x.stepDur k) m ≤
        μ * (1 - b.modeBin k j.castSucc)) ∧
    ∀ k : Fin (N - 1), |x.chargeDur k| ≤ μ * (1 - b.modeBin k (Fin.last J))

/-- Defining condition for `TrajectoryProblem.IsBinaryFeasible`. -/
theorem isBinaryFeasible_def {N d τ J l : ℕ} (P : TrajectoryProblem N d τ J l) (μ : ℝ)
    (x : UAVTrajectory N d) (b : MINLPSchedule N τ J) :
    P.IsBinaryFeasible μ x b =
      ((∀ i : Fin τ, ∑ k : Fin N, b.taskBin k i = 1) ∧
        (∀ k : Fin N, ∀ i : Fin τ, b.taskBin k i = 0 ∨ b.taskBin k i = 1) ∧
        (∀ k : Fin N, ∀ i : Fin τ, ‖(x.pos k - P.taskLoc i).ofLp‖ ≤ μ * (1 - b.taskBin k i)) ∧
        (∀ k : Fin (N - 1), ∑ j : Fin (J + 1), b.modeBin k j = 1) ∧
        (∀ k : Fin (N - 1), ∀ j : Fin (J + 1), b.modeBin k j = 0 ∨ b.modeBin k j = 1) ∧
        (∀ k : Fin (N - 1), ∀ j : Fin J,
          |x.chargeDur k - x.stepDur k| ≤ μ * (1 - b.modeBin k j.castSucc)) ∧
        (∀ k : Fin (N - 1), ∀ j : Fin J, ∀ m : Fin l,
          P.chargeConstr j (x.pos (stepStart k)) (x.pos (stepEnd k)) (x.stepDur k) m ≤
            μ * (1 - b.modeBin k j.castSucc)) ∧
        ∀ k : Fin (N - 1), |x.chargeDur k| ≤ μ * (1 - b.modeBin k (Fin.last J))) := rfl

@[simp, grind =]
theorem isBinaryFeasible_iff {N d τ J l : ℕ} {P : TrajectoryProblem N d τ J l} {μ : ℝ}
    {x : UAVTrajectory N d} {b : MINLPSchedule N τ J} :
    P.IsBinaryFeasible μ x b ↔
      (∀ i : Fin τ, ∑ k : Fin N, b.taskBin k i = 1) ∧
        (∀ k : Fin N, ∀ i : Fin τ, b.taskBin k i = 0 ∨ b.taskBin k i = 1) ∧
        (∀ k : Fin N, ∀ i : Fin τ, ‖(x.pos k - P.taskLoc i).ofLp‖ ≤ μ * (1 - b.taskBin k i)) ∧
        (∀ k : Fin (N - 1), ∑ j : Fin (J + 1), b.modeBin k j = 1) ∧
        (∀ k : Fin (N - 1), ∀ j : Fin (J + 1), b.modeBin k j = 0 ∨ b.modeBin k j = 1) ∧
        (∀ k : Fin (N - 1), ∀ j : Fin J,
          |x.chargeDur k - x.stepDur k| ≤ μ * (1 - b.modeBin k j.castSucc)) ∧
        (∀ k : Fin (N - 1), ∀ j : Fin J, ∀ m : Fin l,
          P.chargeConstr j (x.pos (stepStart k)) (x.pos (stepEnd k)) (x.stepDur k) m ≤
            μ * (1 - b.modeBin k j.castSucc)) ∧
        ∀ k : Fin (N - 1), |x.chargeDur k| ≤ μ * (1 - b.modeBin k (Fin.last J)) := Iff.rfl

/-- Feasibility of a trajectory-schedule pair `(x, b)` for the Big-M MINLP at parameter `μ`. -/
def IsMINLPFeasible {N d τ J l : ℕ} [NeZero N] (P : TrajectoryProblem N d τ J l) (μ : ℝ)
    (x : UAVTrajectory N d) (b : MINLPSchedule N τ J) : Prop :=
  P.IsSmoothFeasible x ∧ P.IsBinaryFeasible μ x b

/-- Defining condition for `TrajectoryProblem.IsMINLPFeasible`. -/
theorem isMINLPFeasible_def {N d τ J l : ℕ} [NeZero N] (P : TrajectoryProblem N d τ J l) (μ : ℝ)
    (x : UAVTrajectory N d) (b : MINLPSchedule N τ J) :
    P.IsMINLPFeasible μ x b = (P.IsSmoothFeasible x ∧ P.IsBinaryFeasible μ x b) := rfl

@[simp, grind =]
theorem isMINLPFeasible_iff {N d τ J l : ℕ} [NeZero N] {P : TrajectoryProblem N d τ J l} {μ : ℝ}
    {x : UAVTrajectory N d} {b : MINLPSchedule N τ J} :
    P.IsMINLPFeasible μ x b ↔ P.IsSmoothFeasible x ∧ P.IsBinaryFeasible μ x b := Iff.rfl

/-- Sufficiently-large Big-M condition for `μ` on trajectory `x`: `0 ≤ μ` and `μ` bounds all four
deactivated constraint residuals (`‖r_k - a_i‖_∞`, `|c_k - s_k|`, `g_j(r_k, r_{k+1}, s_k)_m`, and
`|c_k|`). -/
def IsBoundedByBigM {N d τ J l : ℕ} (P : TrajectoryProblem N d τ J l) (μ : ℝ)
    (x : UAVTrajectory N d) : Prop :=
  0 ≤ μ ∧
    (∀ k : Fin N, ∀ i : Fin τ, ‖(x.pos k - P.taskLoc i).ofLp‖ ≤ μ) ∧
    (∀ k : Fin (N - 1), |x.chargeDur k - x.stepDur k| ≤ μ) ∧
    (∀ k : Fin (N - 1), ∀ j : Fin J, ∀ m : Fin l,
      P.chargeConstr j (x.pos (stepStart k)) (x.pos (stepEnd k)) (x.stepDur k) m ≤ μ) ∧
    ∀ k : Fin (N - 1), |x.chargeDur k| ≤ μ

/-- Defining condition for `TrajectoryProblem.IsBoundedByBigM`. -/
theorem isBoundedByBigM_def {N d τ J l : ℕ} (P : TrajectoryProblem N d τ J l) (μ : ℝ)
    (x : UAVTrajectory N d) :
    P.IsBoundedByBigM μ x =
      (0 ≤ μ ∧
        (∀ k : Fin N, ∀ i : Fin τ, ‖(x.pos k - P.taskLoc i).ofLp‖ ≤ μ) ∧
        (∀ k : Fin (N - 1), |x.chargeDur k - x.stepDur k| ≤ μ) ∧
        (∀ k : Fin (N - 1), ∀ j : Fin J, ∀ m : Fin l,
          P.chargeConstr j (x.pos (stepStart k)) (x.pos (stepEnd k)) (x.stepDur k) m ≤ μ) ∧
        ∀ k : Fin (N - 1), |x.chargeDur k| ≤ μ) := rfl

@[simp, grind =]
theorem isBoundedByBigM_iff {N d τ J l : ℕ} {P : TrajectoryProblem N d τ J l} {μ : ℝ}
    {x : UAVTrajectory N d} :
    P.IsBoundedByBigM μ x ↔
      0 ≤ μ ∧
        (∀ k : Fin N, ∀ i : Fin τ, ‖(x.pos k - P.taskLoc i).ofLp‖ ≤ μ) ∧
        (∀ k : Fin (N - 1), |x.chargeDur k - x.stepDur k| ≤ μ) ∧
        (∀ k : Fin (N - 1), ∀ j : Fin J, ∀ m : Fin l,
          P.chargeConstr j (x.pos (stepStart k)) (x.pos (stepEnd k)) (x.stepDur k) m ≤ μ) ∧
        ∀ k : Fin (N - 1), |x.chargeDur k| ≤ μ := Iff.rfl

/-- Monotonicity of `IsBoundedByBigM` with respect to the Big-M constant `μ`. -/
theorem IsBoundedByBigM.mono {N d τ J l : ℕ} {P : TrajectoryProblem N d τ J l} {μ μ' : ℝ}
    {x : UAVTrajectory N d} (h : P.IsBoundedByBigM μ x) (hμ : μ ≤ μ') :
    P.IsBoundedByBigM μ' x :=
  ⟨h.1.trans hμ,
    fun k i ↦ (h.2.1 k i).trans hμ,
    fun k ↦ (h.2.2.1 k).trans hμ,
    fun k j m ↦ (h.2.2.2.1 k j m).trans hμ,
    fun k ↦ (h.2.2.2.2 k).trans hμ⟩

private lemma exists_eq_one_of_sum_eq_one {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hsum : ∑ i : ι, w i = 1) (hbin : ∀ i : ι, w i = 0 ∨ w i = 1) :
    ∃ i : ι, w i = 1 := by
  by_contra! hne
  have hzero : ∀ i : ι, w i = 0 := fun i ↦ (hbin i).resolve_right (hne i)
  have h0 : ∑ i : ι, w i = 0 := Finset.sum_eq_zero fun i _ ↦ hzero i
  linarith

/-- Unconditional soundness of the Big-M binary encoding: for **every** `μ ∈ ℝ`, if `(x, b)`
satisfies `IsBinaryFeasible μ x b`, then `x` satisfies all disjunctive constraints
`IsDisjunctiveFeasible x`. -/
theorem IsBinaryFeasible.isDisjunctiveFeasible {N d τ J l : ℕ} {P : TrajectoryProblem N d τ J l}
    {μ : ℝ} {x : UAVTrajectory N d} {b : MINLPSchedule N τ J} (hb : P.IsBinaryFeasible μ x b) :
    P.IsDisjunctiveFeasible x := by
  rcases hb with ⟨hUSum, hUBin, hUPos, hZSum, hZBin, hZDur, hZReg, hZDis⟩
  refine ⟨fun i ↦ ?_, fun k ↦ ?_⟩
  · obtain ⟨k, hk1⟩ := exists_eq_one_of_sum_eq_one (hUSum i) (fun k ↦ hUBin k i)
    refine ⟨k, ?_⟩
    have hle : ‖(x.pos k - P.taskLoc i).ofLp‖ ≤ 0 := by
      simpa [hk1] using hUPos k i
    have hnorm : ‖(x.pos k - P.taskLoc i).ofLp‖ = 0 :=
      le_antisymm hle (norm_nonneg _)
    have hsub : x.pos k - P.taskLoc i = 0 :=
      (WithLp.ofLp_injective 2) (norm_eq_zero.mp hnorm)
    exact sub_eq_zero.mp hsub
  · obtain ⟨j₀, hj1⟩ := exists_eq_one_of_sum_eq_one (hZSum k) (hZBin k)
    revert hj1
    refine Fin.lastCases ?_ ?_ j₀
    · intro hj1
      right
      have hle : |x.chargeDur k| ≤ 0 := by
        simpa [hj1] using hZDis k
      exact abs_nonpos_iff.mp hle
    · intro j hj1
      left
      refine ⟨j, ?_, fun m ↦ ?_⟩
      · have hle : |x.chargeDur k - x.stepDur k| ≤ 0 := by
          simpa [hj1] using hZDur k j
        exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
      · simpa [hj1] using hZReg k j m

/-- Unconditional soundness of the Big-M MINLP: for every `μ ∈ ℝ`, any MINLP-feasible pair `(x, b)`
projects to a feasible trajectory `x` of the general disjunctive OCP. -/
theorem IsMINLPFeasible.isGeneralOCPFeasible {N d τ J l : ℕ} [NeZero N]
    {P : TrajectoryProblem N d τ J l} {μ : ℝ} {x : UAVTrajectory N d} {b : MINLPSchedule N τ J}
    (h : P.IsMINLPFeasible μ x b) :
    P.IsGeneralOCPFeasible x :=
  ⟨h.1, h.2.isDisjunctiveFeasible⟩

/-- Completeness of the Big-M binary encoding: if `x` satisfies `IsDisjunctiveFeasible x` and `μ`
bounds all deactivated constraint residuals (`IsBoundedByBigM μ x`), there exists a binary schedule
`b` satisfying `IsBinaryFeasible μ x b`. -/
theorem exists_minlpSchedule_of_isDisjunctiveFeasible {N d τ J l : ℕ}
    {P : TrajectoryProblem N d τ J l} {μ : ℝ} {x : UAVTrajectory N d}
    (hDisj : P.IsDisjunctiveFeasible x) (hBigM : P.IsBoundedByBigM μ x) :
    ∃ b : MINLPSchedule N τ J, P.IsBinaryFeasible μ x b := by
  classical
  let kStar : Fin τ → Fin N := fun i ↦ (hDisj.1 i).choose
  have hkStar : ∀ i : Fin τ, x.pos (kStar i) = P.taskLoc i :=
    fun i ↦ (hDisj.1 i).choose_spec
  let jStar : Fin (N - 1) → Fin (J + 1) := fun k ↦
    if h : ∃ j : Fin J, P.IsChargingOnRegion x k j then
      h.choose.castSucc
    else
      Fin.last J
  have hchg_of_eq : ∀ (k : Fin (N - 1)) (j : Fin J),
      j.castSucc = jStar k → P.IsChargingOnRegion x k j := by
    intro k j hj
    dsimp only [jStar] at hj
    split_ifs at hj with hex
    · obtain rfl := Fin.castSucc_injective J hj
      exact hex.choose_spec
    · exact False.elim (Fin.castSucc_ne_last j hj)
  refine ⟨⟨fun k i ↦ if k = kStar i then 1 else 0,
    fun k j ↦ if j = jStar k then 1 else 0⟩, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simp [kStar]
  · intro k i
    by_cases hk : k = kStar i <;> simp [hk]
  · intro k i
    by_cases hk : k = kStar i
    · subst hk
      simp [hkStar i]
    · simpa [hk] using hBigM.2.1 k i
  · intro k
    simp [jStar]
  · intro k j
    by_cases hj : j = jStar k <;> simp [hj]
  · intro k j
    by_cases hj : j.castSucc = jStar k
    · simp [hj, (hchg_of_eq k j hj).1]
    · simpa [hj] using hBigM.2.2.1 k
  · intro k j m
    by_cases hj : j.castSucc = jStar k
    · simpa [hj] using (hchg_of_eq k j hj).2 m
    · simpa [hj] using hBigM.2.2.2.1 k j m
  · intro k
    by_cases hlast : Fin.last J = jStar k
    · have hlast' := hlast
      dsimp only [jStar] at hlast'
      split_ifs at hlast' with hex
      · exact False.elim (Fin.castSucc_ne_last hex.choose hlast'.symm)
      · have hc0 : x.chargeDur k = 0 := (hDisj.2 k).resolve_left hex
        simp [hlast, hc0]
    · simpa [hlast] using hBigM.2.2.2.2 k

/-- Exact projection equivalence between the Big-M MINLP and the general disjunctive OCP whenever
`μ` bounds the deactivated constraint residuals of `x`. -/
theorem exists_isMINLPFeasible_iff_isGeneralOCPFeasible {N d τ J l : ℕ} [NeZero N]
    {P : TrajectoryProblem N d τ J l} {μ : ℝ} {x : UAVTrajectory N d}
    (hBigM : P.IsBoundedByBigM μ x) :
    (∃ b : MINLPSchedule N τ J, P.IsMINLPFeasible μ x b) ↔ P.IsGeneralOCPFeasible x := by
  constructor
  · rintro ⟨b, hb⟩
    exact hb.isGeneralOCPFeasible
  · rintro ⟨hSmooth, hDisj⟩
    obtain ⟨b, hb⟩ := exists_minlpSchedule_of_isDisjunctiveFeasible hDisj hBigM
    exact ⟨b, hSmooth, hb⟩

/-- Explicit positive Big-M upper bound for a single trajectory `x`. -/
private def trajectoryBigMBound {N d τ J l : ℕ} (P : TrajectoryProblem N d τ J l)
    (x : UAVTrajectory N d) : ℝ :=
  1 + (∑ k : Fin N, ∑ i : Fin τ, ‖(x.pos k - P.taskLoc i).ofLp‖) +
    (∑ k : Fin (N - 1), |x.chargeDur k - x.stepDur k|) +
    (∑ k : Fin (N - 1), ∑ j : Fin J, ∑ m : Fin l,
      max (P.chargeConstr j (x.pos (stepStart k)) (x.pos (stepEnd k))
        (x.stepDur k) m) 0) +
    ∑ k : Fin (N - 1), |x.chargeDur k|

private lemma trajectoryBigMBound_pos {N d τ J l : ℕ} (P : TrajectoryProblem N d τ J l)
    (x : UAVTrajectory N d) :
    0 < P.trajectoryBigMBound x := by
  have h₁ : 0 ≤ ∑ k : Fin N, ∑ i : Fin τ, ‖(x.pos k - P.taskLoc i).ofLp‖ :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have h₂ : 0 ≤ ∑ k : Fin (N - 1), |x.chargeDur k - x.stepDur k| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have h₃ : 0 ≤ ∑ k : Fin (N - 1), ∑ j : Fin J, ∑ m : Fin l,
      max (P.chargeConstr j (x.pos (stepStart k)) (x.pos (stepEnd k))
        (x.stepDur k) m) 0 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have h₄ : 0 ≤ ∑ k : Fin (N - 1), |x.chargeDur k| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [trajectoryBigMBound]
  linarith

private lemma le_sum_univ {ι : Type*} [Fintype ι] (f : ι → ℝ) (hf : ∀ i : ι, 0 ≤ f i)
    (i : ι) : f i ≤ ∑ j : ι, f j :=
  Finset.single_le_sum (f := f) (fun j _ ↦ hf j) (Finset.mem_univ i)

private lemma isBoundedByBigM_trajectoryBigMBound {N d τ J l : ℕ}
    (P : TrajectoryProblem N d τ J l) (x : UAVTrajectory N d) :
    P.IsBoundedByBigM (P.trajectoryBigMBound x) x := by
  have h₁ : 0 ≤ ∑ k : Fin N, ∑ i : Fin τ, ‖(x.pos k - P.taskLoc i).ofLp‖ :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have h₂ : 0 ≤ ∑ k : Fin (N - 1), |x.chargeDur k - x.stepDur k| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have h₃ : 0 ≤ ∑ k : Fin (N - 1), ∑ j : Fin J, ∑ m : Fin l,
      max (P.chargeConstr j (x.pos (stepStart k)) (x.pos (stepEnd k))
        (x.stepDur k) m) 0 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have h₄ : 0 ≤ ∑ k : Fin (N - 1), |x.chargeDur k| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨(P.trajectoryBigMBound_pos x).le, ?_, ?_, ?_, ?_⟩
  · intro k i
    have hi := le_sum_univ (fun i' : Fin τ ↦ ‖(x.pos k - P.taskLoc i').ofLp‖)
      (fun _ ↦ norm_nonneg _) i
    have hk := le_sum_univ (fun k' : Fin N ↦ ∑ i' : Fin τ, ‖(x.pos k' - P.taskLoc i').ofLp‖)
      (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) k
    rw [trajectoryBigMBound]
    linarith
  · intro k
    have hle := le_sum_univ (fun k' : Fin (N - 1) ↦ |x.chargeDur k' - x.stepDur k'|)
      (fun _ ↦ abs_nonneg _) k
    rw [trajectoryBigMBound]
    linarith
  · intro k j m
    let gVal (k' : Fin (N - 1)) (j' : Fin J) (m' : Fin l) : ℝ :=
      max (P.chargeConstr j' (x.pos (stepStart k')) (x.pos (stepEnd k')) (x.stepDur k') m') 0
    have hm₀ : P.chargeConstr j (x.pos (stepStart k)) (x.pos (stepEnd k)) (x.stepDur k) m ≤
        gVal k j m := le_max_left _ _
    have hm := le_sum_univ (fun m' : Fin l ↦ gVal k j m') (fun _ ↦ le_max_right _ _) m
    have hj := le_sum_univ (fun j' : Fin J ↦ ∑ m' : Fin l, gVal k j' m')
      (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _) j
    have hk := le_sum_univ (fun k' : Fin (N - 1) ↦ ∑ j' : Fin J, ∑ m' : Fin l, gVal k' j' m')
      (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _) k
    rw [trajectoryBigMBound]
    linarith
  · intro k
    have hle := le_sum_univ (fun k' : Fin (N - 1) ↦ |x.chargeDur k'|)
      (fun _ ↦ abs_nonneg _) k
    rw [trajectoryBigMBound]
    linarith

/-- For every discretized trajectory `x`, there exists a strictly positive Big-M threshold `μ > 0`
such that `P.IsBoundedByBigM μ' x` holds for every `μ' ≥ μ`. -/
theorem exists_pos_bigM_of_trajectory {N d τ J l : ℕ} (P : TrajectoryProblem N d τ J l)
    (x : UAVTrajectory N d) :
    ∃ μ > 0, ∀ μ' ≥ μ, P.IsBoundedByBigM μ' x :=
  ⟨P.trajectoryBigMBound x, P.trajectoryBigMBound_pos x,
    fun _ hμ' ↦ (P.isBoundedByBigM_trajectoryBigMBound x).mono hμ'⟩

private lemma continuous_sum_univ {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {f : ι → X → ℝ} (hf : ∀ i : ι, Continuous (f i)) :
    Continuous (fun x : X ↦ ∑ i : ι, f i x) := by
  classical
  refine Finset.induction_on (motive := fun s ↦ Continuous (fun x : X ↦ ∑ i ∈ s, f i x))
    Finset.univ continuous_const fun i s hi ih ↦ ?_
  have hfun : (fun x : X ↦ ∑ j ∈ insert i s, f j x) =
      fun x : X ↦ f i x + ∑ j ∈ s, f j x :=
    funext fun _ ↦ Finset.sum_insert hi
  rw [hfun]
  exact (hf i).add ih

/-- Over any trajectory subset `S` whose image in `TrajectorySpace N d` is compact, if every region
constraint map `P.chargeConstr j` is jointly continuous, there exists a uniform Big-M constant
`μ > 0` satisfying `P.IsBoundedByBigM μ' x` for all `x ∈ S` and all `μ' ≥ μ`. -/
theorem exists_pos_bigM_of_isCompact {N d τ J l : ℕ} (P : TrajectoryProblem N d τ J l)
    (S : Set (UAVTrajectory N d)) (hK : IsCompact (UAVTrajectory.toSpace '' S))
    (hCont : ∀ j : Fin J,
      Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ ↦
        P.chargeConstr j p.1 p.2.1 p.2.2)) :
    ∃ μ > 0, ∀ μ' ≥ μ, ∀ x ∈ S, P.IsBoundedByBigM μ' x := by
  have hBoundCont : Continuous (fun v : TrajectorySpace N d ↦
      P.trajectoryBigMBound (UAVTrajectory.ofSpace v)) := by
    dsimp only [trajectoryBigMBound]
    refine (((continuous_const.add ?_).add ?_).add ?_).add ?_
    · refine continuous_sum_univ fun k ↦ continuous_sum_univ fun i ↦ ?_
      have hpos : Continuous (fun v : TrajectorySpace N d ↦
          (UAVTrajectory.ofSpace v).pos k - P.taskLoc i) :=
        (UAVTrajectory.contDiff_ofSpace_pos_apply k).continuous.sub continuous_const
      exact continuous_norm.comp ((PiLp.continuous_ofLp 2 _).comp hpos)
    · refine continuous_sum_univ fun k ↦ ?_
      exact continuous_abs.comp
        ((UAVTrajectory.contDiff_ofSpace_chargeDur_apply k).continuous.sub
          (UAVTrajectory.contDiff_ofSpace_stepDur_apply k).continuous)
    · refine continuous_sum_univ fun k ↦ continuous_sum_univ fun j ↦ continuous_sum_univ fun m ↦ ?_
      have harg : Continuous (fun v : TrajectorySpace N d ↦
          ((UAVTrajectory.ofSpace v).pos (stepStart k),
            (UAVTrajectory.ofSpace v).pos (stepEnd k),
            (UAVTrajectory.ofSpace v).stepDur k)) :=
        (UAVTrajectory.contDiff_ofSpace_pos_apply (stepStart k)).continuous.prodMk
          ((UAVTrajectory.contDiff_ofSpace_pos_apply (stepEnd k)).continuous.prodMk
            (UAVTrajectory.contDiff_ofSpace_stepDur_apply k).continuous)
      have hval : Continuous (fun v : TrajectorySpace N d ↦
          P.chargeConstr j ((UAVTrajectory.ofSpace v).pos (stepStart k))
            ((UAVTrajectory.ofSpace v).pos (stepEnd k))
            ((UAVTrajectory.ofSpace v).stepDur k) m) :=
        ((contDiff_piLp_apply (𝕜 := ℝ) (n := ⊤) (p := 2) (i := m)).continuous).comp
          ((hCont j).comp harg)
      exact hval.max continuous_const
    · refine continuous_sum_univ fun k ↦ ?_
      exact continuous_abs.comp (UAVTrajectory.contDiff_ofSpace_chargeDur_apply k).continuous
  obtain ⟨C, hC⟩ := (hK.image hBoundCont).bddAbove
  refine ⟨max C 1, by positivity, fun μ' hμ' x hx ↦ ?_⟩
  have hxMem : P.trajectoryBigMBound x ∈
      (fun v : TrajectorySpace N d ↦ P.trajectoryBigMBound (UAVTrajectory.ofSpace v)) ''
        (UAVTrajectory.toSpace '' S) :=
    ⟨x.toSpace, ⟨x, hx, rfl⟩, by simp⟩
  have hle : P.trajectoryBigMBound x ≤ μ' :=
    ((hC hxMem).trans (le_max_left C 1)).trans hμ'
  exact (P.isBoundedByBigM_trajectoryBigMBound x).mono hle

/-- Whenever `μ` bounds the deactivated constraint residuals of every trajectory in `S`, the set of
achievable mission times under the Big-M MINLP over `S` coincides with the set of achievable mission
times under the general disjunctive OCP over `S`. -/
theorem setOf_missionTime_isMINLPFeasible_eq {N d τ J l : ℕ} [NeZero N]
    (P : TrajectoryProblem N d τ J l) (μ : ℝ) (S : Set (UAVTrajectory N d))
    (hBigM : ∀ x ∈ S, P.IsBoundedByBigM μ x) :
    {t : ℝ | ∃ x ∈ S, ∃ b : MINLPSchedule N τ J,
        P.IsMINLPFeasible μ x b ∧ x.missionTime = t} =
      {t : ℝ | ∃ x ∈ S, P.IsGeneralOCPFeasible x ∧ x.missionTime = t} := by
  ext t
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hxS, b, hFeas, rfl⟩
    exact ⟨x, hxS, hFeas.isGeneralOCPFeasible, rfl⟩
  · rintro ⟨x, hxS, hFeas, rfl⟩
    obtain ⟨b, hb⟩ := (P.exists_isMINLPFeasible_iff_isGeneralOCPFeasible (hBigM x hxS)).mpr hFeas
    exact ⟨x, hxS, b, hb, rfl⟩

/-- Optimal mission-time equivalence: whenever `μ` bounds the deactivated constraint residuals
across `S`, the infimum of achievable mission times of the Big-M MINLP over `S` equals that of the
general disjunctive OCP over `S`. -/
theorem sInf_missionTime_isMINLPFeasible_eq {N d τ J l : ℕ} [NeZero N]
    (P : TrajectoryProblem N d τ J l) (μ : ℝ) (S : Set (UAVTrajectory N d))
    (hBigM : ∀ x ∈ S, P.IsBoundedByBigM μ x) :
    sInf {t : ℝ | ∃ x ∈ S, ∃ b : MINLPSchedule N τ J,
        P.IsMINLPFeasible μ x b ∧ x.missionTime = t} =
      sInf {t : ℝ | ∃ x ∈ S, P.IsGeneralOCPFeasible x ∧ x.missionTime = t} := by
  rw [P.setOf_missionTime_isMINLPFeasible_eq μ S hBigM]

end TrajectoryProblem

/-! ### Concrete planar mission benchmark and Big-M sharpness -/

/-- Planar point `(x, y) ∈ ℝ²` represented in `EuclideanSpace ℝ (Fin 2)`. -/
def planarPt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

/-- Defining formula for `planarPt`. -/
theorem planarPt_def (x y : ℝ) :
    planarPt x y = WithLp.toLp 2 ![x, y] := rfl

/-- Concrete 3-timestamp planar UAV problem (`N = 3`, `d = 2`, `τ = 1`, `J = 1`, `l = 3`) with one
task at `(1, 0)` and one circular mobile charging region of radius `1` centered at `(1, 0)`. -/
def planarMissionBenchmark : TrajectoryProblem 3 2 1 1 3 where
  initPos := planarPt 0 0
  finalPos := planarPt 1 0
  maxSpeed := 2
  eMin := 0
  eMax := 1
  sMin := 1
  sMax := 2
  chargeMap e c := e + (1 / 2) * c
  dischargeMap e t := e - (1 / 2) * t
  taskLoc _ := planarPt 1 0
  chargeConstr _ rCurr rNext s :=
    WithLp.toLp 2
      ![‖rCurr - planarPt 1 0‖ - 1, ‖rNext - planarPt 1 0‖ - 1, ‖rNext - rCurr‖ - s]

/-- Concrete 2-step planar trajectory that flies from `(0, 0)` to task `(1, 0)` while discharging on
step `0`, then recharges back to full capacity at `(1, 0)` on step `1`. -/
def planarBenchmarkTrajectory : UAVTrajectory 3 2 where
  pos := ![planarPt 0 0, planarPt 1 0, planarPt 1 0]
  energy := ![1, 1 / 2, 1]
  stepDur := ![1, 1]
  chargeDur := ![0, 1]

/-- The charging and discharging maps of `planarMissionBenchmark` satisfy
`HasZeroDurationIdentity`. -/
theorem hasZeroDurationIdentity_planarMissionBenchmark :
    HasZeroDurationIdentity planarMissionBenchmark.chargeMap
      planarMissionBenchmark.dischargeMap := by
  simp [planarMissionBenchmark]

private lemma norm_planarPt_one_zero : ‖planarPt 1 0 - planarPt 0 0‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [planarPt, Fin.sum_univ_two]

private lemma sup_norm_planarPt_one_zero : ‖(planarPt 0 0 - planarPt 1 0).ofLp‖ = 1 := by
  rw [Pi.norm_def]
  have hsup : (Finset.univ : Finset (Fin 2)).sup
      (fun b ↦ ‖((planarPt 0 0 - planarPt 1 0).ofLp) b‖₊) = 1 := by
    rw [Fin.univ_succ]
    simp [planarPt]
  exact congrArg NNReal.toReal hsup

/-- Non-vacuity benchmark: `planarBenchmarkTrajectory` is feasible for the general disjunctive OCP
`planarMissionBenchmark` and exercises both discharging and mobile-region charging modes. -/
theorem isGeneralOCPFeasible_planarBenchmarkTrajectory :
    planarMissionBenchmark.IsGeneralOCPFeasible planarBenchmarkTrajectory := by
  refine ⟨?_, ?_⟩
  · refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · intro k
      fin_cases k
      · change ‖planarPt 1 0 - planarPt 0 0‖ ≤ 2 * 1
        rw [norm_planarPt_one_zero]
        norm_num
      · change ‖planarPt 1 0 - planarPt 1 0‖ ≤ 2 * 1
        rw [sub_self, norm_zero]
        norm_num
    · intro k
      fin_cases k <;>
        norm_num [planarBenchmarkTrajectory, planarMissionBenchmark, stepEnd_def]
    · intro k
      fin_cases k <;>
        norm_num [planarBenchmarkTrajectory, planarMissionBenchmark]
    · intro k
      fin_cases k <;>
        norm_num [planarBenchmarkTrajectory, planarMissionBenchmark, stepStart_def, stepEnd_def,
          unifiedBatteryStep_def]
  · refine ⟨fun i ↦ ⟨1, ?_⟩, fun k ↦ ?_⟩
    · fin_cases i
      rfl
    · fin_cases k
      · right
        rfl
      · left
        refine ⟨0, rfl, fun m ↦ ?_⟩
        fin_cases m <;>
          · change ‖planarPt 1 0 - planarPt 1 0‖ - 1 ≤ 0
            rw [sub_self, norm_zero]
            norm_num

/-- Non-vacuity of the Big-M MINLP: with `μ = 2`, `planarBenchmarkTrajectory` admits a feasible
binary schedule in `planarMissionBenchmark`. -/
theorem exists_isMINLPFeasible_planarBenchmarkTrajectory :
    ∃ b : MINLPSchedule 3 1 1,
      planarMissionBenchmark.IsMINLPFeasible 2 planarBenchmarkTrajectory b := by
  apply (planarMissionBenchmark.exists_isMINLPFeasible_iff_isGeneralOCPFeasible
    (μ := 2) ?_).mpr isGeneralOCPFeasible_planarBenchmarkTrajectory
  refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩
  · intro k i
    fin_cases i
    fin_cases k
    · change ‖(planarPt 0 0 - planarPt 1 0).ofLp‖ ≤ 2
      rw [sup_norm_planarPt_one_zero]
      norm_num
    · change ‖(planarPt 1 0 - planarPt 1 0).ofLp‖ ≤ 2
      rw [sub_self]
      norm_num
    · change ‖(planarPt 1 0 - planarPt 1 0).ofLp‖ ≤ 2
      rw [sub_self]
      norm_num
  · intro k
    fin_cases k <;> norm_num [planarBenchmarkTrajectory]
  · intro k j m
    fin_cases j
    fin_cases k
    · fin_cases m
      · change ‖planarPt 0 0 - planarPt 1 0‖ - 1 ≤ 2
        rw [norm_sub_rev, norm_planarPt_one_zero]
        norm_num
      · change ‖planarPt 1 0 - planarPt 1 0‖ - 1 ≤ 2
        rw [sub_self, norm_zero]
        norm_num
      · change ‖planarPt 1 0 - planarPt 0 0‖ - 1 ≤ 2
        rw [norm_planarPt_one_zero]
        norm_num
    · fin_cases m <;>
        · change ‖planarPt 1 0 - planarPt 1 0‖ - 1 ≤ 2
          rw [sub_self, norm_zero]
          norm_num
  · intro k
    fin_cases k <;> norm_num [planarBenchmarkTrajectory]

/-- Sharpness of the Big-M bound `IsBoundedByBigM`: for positive `μ = 1 / 2` strictly smaller than
the deactivated residual `|c_0 - s_0| = 1`, `planarBenchmarkTrajectory` is feasible for the general
disjunctive OCP yet admits no feasible binary schedule at `μ = 1 / 2`. -/
theorem not_exists_isMINLPFeasible_planarBenchmarkTrajectory_half :
    ¬ ∃ b : MINLPSchedule 3 1 1,
      planarMissionBenchmark.IsMINLPFeasible (1 / 2) planarBenchmarkTrajectory b := by
  rintro ⟨b, _, hb⟩
  rcases hb with ⟨_, _, _, _, hZBin, hZDur, _, _⟩
  have hle := hZDur 0 0
  rcases hZBin 0 0 with h0 | h1
  · simp only [Fin.castSucc_zero, h0, planarBenchmarkTrajectory] at hle
    norm_num at hle
  · simp only [Fin.castSucc_zero, h1, planarBenchmarkTrajectory] at hle
    norm_num at hle

end Papers.arxiv_2609_40201
