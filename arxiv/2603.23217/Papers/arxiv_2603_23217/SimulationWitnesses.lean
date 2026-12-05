module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinran Fang, Wei Feng, Yanmin Wang, Yunfei
   Chen, Baoquan Ren, Ning Ge, Shi Jin, "Joint Task Orchestration and Resource Optimization for
   SC3 Closed Loop in 6G Networks", arXiv:2603.23217 (v1), https://arxiv.org/abs/2603.23217.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_23217.ClosedLoopModel
public import Papers.arxiv_2603_23217.LoacFramework
public import Papers.arxiv_2603_23217.OptimizationFormulation

/-!
# Simulation Topology, Table 1 Instantiation, and Joint Feasibility Witnesses

Concrete non-vacuity and intended-domain instantiation of the $\mathbf{SC}^3$ closed-loop
orchestration model (`S = 20` sensors, `K = 4` actuators, `n_k = m_k = 100`, `R_k = 0`,
`Q_k = I_{100}`, `\Sigma_{v_k} = 0.01 I_{100}`, intrinsic entropies `[10, 100, 60, 40]`, and
urban air-to-ground EIH parameters) from Section IV and Table 1 of Fang et al., "Joint Task
Orchestration and Resource Optimization for $\mathbf{SC}^3$ Closed Loop in 6G Networks"
(`arXiv:2603.23217v1`).

## Main declarations

- **Simulation plants, actuators, and sensors**: `simIntrinsicEntropies`, `simStateMatrix`,
  `simIntrinsicEntropy_eq`, `simActuatorPos`, `simActuators`, `simSensorPos`, `simSensors`.
- **Effective sensor partition (`15` effective vs `5` excluded)**: `allEffectiveSensorSet`,
  `excludedSensorSet`, `sim_effective_sensor_partition`.
- **Valid pairing and joint feasibility of `(P1)`, `(P2)`, `(P3)`**: `simPairingSel`,
  `simPairingSel_injective`, `simPairingSel_mem_effSets`, `simP3Point`,
  `sim_p3_feasible_and_convex`, `sim_p2_feasible`, `sim_p1_feasible`,
  `sim_actor_network_normalized`.

## Source correspondence

- Section IV, Fig. 6: `simActuatorPos`, `simSensorPos`,
  `sim_effective_sensor_partition` (`15` effective sensors vs `5` excluded sensors).
- Section IV, Table 1: `simIntrinsicEntropies`, `simStateMatrix`,
  `simIntrinsicEntropy_eq`, `simActuators`, `simSensors`.
- Section III & IV joint feasibility and Theorem 1 instantiation:
  `simPairingSel`, `simP3Point`, `sim_p3_feasible_and_convex`, `sim_p2_feasible`,
  `sim_p1_feasible`, `sim_actor_network_normalized`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Matrix NNReal Topology

namespace Papers.arxiv_2603_23217

/-! ### Simulation plants, actuators, and sensors -/

section SimulationSetup

/-- Target intrinsic entropies `[10, 100, 60, 40]` (bits/cycle) for the `K = 4` closed-loop
control tasks. -/
def simIntrinsicEntropies : Fin 4 → ℝ := ![10, 100, 60, 40]

/-- Definitional formula for `simIntrinsicEntropies`. -/
theorem simIntrinsicEntropies_def : simIntrinsicEntropies = ![10, 100, 60, 40] := rfl

/-- Diagonal `100 × 100` state transition matrix `A_k = diag(2^(H_k), 1, ..., 1)` realizing
exact intrinsic entropy `log_2 |det A_k| = simIntrinsicEntropies k`. -/
noncomputable def simStateMatrix (k : Fin 4) : Matrix (Fin 100) (Fin 100) ℝ :=
  Matrix.diagonal fun i : Fin 100 ↦ if i = 0 then (2 : ℝ) ^ (simIntrinsicEntropies k) else 1

/-- Definitional formula for `simStateMatrix`. -/
theorem simStateMatrix_def (k : Fin 4) :
    simStateMatrix k =
      Matrix.diagonal fun i : Fin 100 ↦ if i = 0 then (2 : ℝ) ^ (simIntrinsicEntropies k) else 1 :=
  rfl

/-- Exact intrinsic entropy verification `intrinsicEntropy (simStateMatrix k) =
simIntrinsicEntropies k` for all `k : Fin 4`. -/
theorem simIntrinsicEntropy_eq (k : Fin 4) :
    intrinsicEntropy (simStateMatrix k) = simIntrinsicEntropies k := by
  rw [simStateMatrix_def, intrinsicEntropy_diagonal]
  have hprod :
      (∏ i : Fin 100, if i = (0 : Fin 100) then (2 : ℝ) ^ (simIntrinsicEntropies k) else 1) =
        (2 : ℝ) ^ (simIntrinsicEntropies k) := by
    simp
  rw [hprod, abs_of_pos (Real.rpow_pos_of_pos zero_lt_two _),
    Real.logb_rpow zero_lt_two (by norm_num)]

/-- Planar coordinates `(x, y)` (in meters) of the `K = 4` actuators in the `4000 m × 4000 m`
simulation area. -/
noncomputable def simActuatorPos : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[1000, 2500], !₂[1200, 1000], !₂[2500, 2750], !₂[3000, 1500]]

/-- The `K = 4` simulation actuators with `n_k = m_k = 100`, `R_k = 0`, `Q_k = I_{100}`,
`Σ_{v_k} = 0.01 • I_{100}`, and intrinsic entropies `[10, 100, 60, 40]`. -/
noncomputable def simActuators (k : Fin 4) : ClosedLoopActuator 100 100 :=
  benchmarkActuator 100 (simActuatorPos k) (simStateMatrix k) 1

/-- Planar coordinates `(x, y)` (in meters) of the `S = 20` sensors in the `4000 m × 4000 m`
simulation area (`0..14` effective inside the `1000` m circles; `15..19` outside all circles). -/
noncomputable def simSensorPos : Fin 20 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[800, 2200], !₂[850, 2000], !₂[1450, 2300], !₂[1800, 2750],
    !₂[600, 650], !₂[700, 1700], !₂[1820, 1450], !₂[1800, 3250],
    !₂[2700, 3150], !₂[3200, 2100], !₂[2900, 700], !₂[3150, 600],
    !₂[3250, 1550], !₂[3500, 1020], !₂[3700, 1300], !₂[150, 3650],
    !₂[350, 3620], !₂[150, 250], !₂[3700, 2900], !₂[3900, 2000]]

/-- Computational intensities `γ_s ∈ [50, 500]` (CPU cycles/bit) for the `20` simulation sensors. -/
def simCompIntensity (s : Fin 20) : ℝ :=
  50 + 2 * (s.1 : ℝ)

/-- The `S = 20` simulation sensors with `r_s = 1000` m, `p^u_{s,max} = 0.1` W, `ρ_s = 0.01`, and
`γ_s ∈ [50, 500]` CPU cycles/bit. -/
noncomputable def simSensors (s : Fin 20) : ClosedLoopSensor :=
  benchmarkSensor (simSensorPos s) (simCompIntensity s)

end SimulationSetup

/-! ### Effective vs excluded sensor partition (`15` effective, `5` excluded) -/

section EffectiveSensorPartition

/-- Union of effective sensor sets across all `K = 4` actuators. -/
noncomputable def allEffectiveSensorSet : Finset (Fin 20) :=
  Finset.univ.filter fun s : Fin 20 ↦ ∃ k : Fin 4, s ∈ effectiveSensors simSensors simActuators k

/-- Excluded sensors having no actuator within their `1000` m sensing radius. -/
noncomputable def excludedSensorSet : Finset (Fin 20) :=
  Finset.univ.filter fun s : Fin 20 ↦ ∀ k : Fin 4, s ∉ effectiveSensors simSensors simActuators k

private lemma norm_sub_piLp2_sq (x₁ y₁ x₂ y₂ : ℝ) :
    ‖(!₂[x₁, y₁] : EuclideanSpace ℝ (Fin 2)) - !₂[x₂, y₂]‖ ^ 2 =
      (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma norm_sub_piLp2_le_of_sq {x₁ y₁ x₂ y₂ r : ℝ} (hr : 0 ≤ r)
    (hsq : (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 ≤ r ^ 2) :
    ‖(!₂[x₁, y₁] : EuclideanSpace ℝ (Fin 2)) - !₂[x₂, y₂]‖ ≤ r := by
  have hnorm_sq : ‖(!₂[x₁, y₁] : EuclideanSpace ℝ (Fin 2)) - !₂[x₂, y₂]‖ ^ 2 ≤ r ^ 2 := by
    rw [norm_sub_piLp2_sq]; exact hsq
  nlinarith [norm_nonneg ((!₂[x₁, y₁] : EuclideanSpace ℝ (Fin 2)) - !₂[x₂, y₂])]

private lemma not_norm_sub_piLp2_le_of_sq {x₁ y₁ x₂ y₂ r : ℝ} (hr : 0 ≤ r)
    (hsq : r ^ 2 < (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) :
    ¬ ‖(!₂[x₁, y₁] : EuclideanSpace ℝ (Fin 2)) - !₂[x₂, y₂]‖ ≤ r := by
  intro hle
  have hnorm_sq : ‖(!₂[x₁, y₁] : EuclideanSpace ℝ (Fin 2)) - !₂[x₂, y₂]‖ ^ 2 ≤ r ^ 2 := by
    nlinarith [norm_nonneg ((!₂[x₁, y₁] : EuclideanSpace ℝ (Fin 2)) - !₂[x₂, y₂])]
  rw [norm_sub_piLp2_sq] at hnorm_sq
  linarith

private lemma simSensor_mem_eff_iff (s : Fin 20) (k : Fin 4) :
    s ∈ effectiveSensors simSensors simActuators k ↔
      ‖simSensorPos s - simActuatorPos k‖ ≤ 1000 := by
  rw [mem_effectiveSensors_iff]
  rfl

private lemma simSensor_effective_lt_15 {s : Fin 20} (hs : s.1 < 15) :
    ∃ k : Fin 4, s ∈ effectiveSensors simSensors simActuators k := by
  fin_cases s <;> (try exact absurd hs (by decide))
  · exact ⟨0, (simSensor_mem_eff_iff 0 0).mpr
      (norm_sub_piLp2_le_of_sq (by norm_num) (by norm_num))⟩
  · exact ⟨0, (simSensor_mem_eff_iff 1 0).mpr
      (norm_sub_piLp2_le_of_sq (by norm_num) (by norm_num))⟩
  · exact ⟨0, (simSensor_mem_eff_iff 2 0).mpr
      (norm_sub_piLp2_le_of_sq (by norm_num) (by norm_num))⟩
  · exact ⟨0, (simSensor_mem_eff_iff 3 0).mpr
      (norm_sub_piLp2_le_of_sq (by norm_num) (by norm_num))⟩
  · exact ⟨1, (simSensor_mem_eff_iff 4 1).mpr
      (norm_sub_piLp2_le_of_sq (by norm_num) (by norm_num))⟩
  · exact ⟨1, (simSensor_mem_eff_iff 5 1).mpr
      (norm_sub_piLp2_le_of_sq (by norm_num) (by norm_num))⟩
  · exact ⟨1, (simSensor_mem_eff_iff 6 1).mpr
      (norm_sub_piLp2_le_of_sq (by norm_num) (by norm_num))⟩
  · exact ⟨2, (simSensor_mem_eff_iff 7 2).mpr
      (norm_sub_piLp2_le_of_sq (by norm_num) (by norm_num))⟩
  · exact ⟨2, (simSensor_mem_eff_iff 8 2).mpr
      (norm_sub_piLp2_le_of_sq (by norm_num) (by norm_num))⟩
  · exact ⟨2, (simSensor_mem_eff_iff 9 2).mpr
      (norm_sub_piLp2_le_of_sq (by norm_num) (by norm_num))⟩
  · exact ⟨3, (simSensor_mem_eff_iff 10 3).mpr
      (norm_sub_piLp2_le_of_sq (by norm_num) (by norm_num))⟩
  · exact ⟨3, (simSensor_mem_eff_iff 11 3).mpr
      (norm_sub_piLp2_le_of_sq (by norm_num) (by norm_num))⟩
  · exact ⟨3, (simSensor_mem_eff_iff 12 3).mpr
      (norm_sub_piLp2_le_of_sq (by norm_num) (by norm_num))⟩
  · exact ⟨3, (simSensor_mem_eff_iff 13 3).mpr
      (norm_sub_piLp2_le_of_sq (by norm_num) (by norm_num))⟩
  · exact ⟨3, (simSensor_mem_eff_iff 14 3).mpr
      (norm_sub_piLp2_le_of_sq (by norm_num) (by norm_num))⟩

private lemma simSensor_excluded_ge_15 {s : Fin 20} (hs : 15 ≤ s.1) (k : Fin 4) :
    s ∉ effectiveSensors simSensors simActuators k := by
  rw [simSensor_mem_eff_iff]
  fin_cases s <;> (try exact absurd hs (by decide))
  all_goals
    fin_cases k <;>
    exact not_norm_sub_piLp2_le_of_sq (by norm_num) (by norm_num)

/-- **Exact simulation sensor classification**: out of `S = 20` sensors, precisely `15` lie within
the `1000` m sensing radius of at least one actuator and `5` are excluded
(`allEffectiveSensorSet.card = 15`, `excludedSensorSet.card = 5`). -/
theorem sim_effective_sensor_partition :
    allEffectiveSensorSet.card = 15 ∧ excludedSensorSet.card = 5 ∧
      Disjoint allEffectiveSensorSet excludedSensorSet ∧
      allEffectiveSensorSet ∪ excludedSensorSet = Finset.univ := by
  have heff_eq : allEffectiveSensorSet = Finset.univ.filter fun s : Fin 20 ↦ s.1 < 15 := by
    ext s
    simp only [allEffectiveSensorSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk⟩
      by_contra hge
      push Not at hge
      exact simSensor_excluded_ge_15 hge k hk
    · exact simSensor_effective_lt_15
  have hexcl_eq : excludedSensorSet = Finset.univ.filter fun s : Fin 20 ↦ ¬ s.1 < 15 := by
    ext s
    simp only [excludedSensorSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    constructor
    · intro hall
      by_contra hlt
      push Not at hlt
      obtain ⟨k, hk⟩ := simSensor_effective_lt_15 hlt
      exact hall k hk
    · exact fun hge k ↦ simSensor_excluded_ge_15 hge k
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [heff_eq]; decide
  · rw [hexcl_eq]; decide
  · rw [heff_eq, hexcl_eq]
    exact Finset.disjoint_left.mpr fun s h1 h2 ↦
      (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  · rw [heff_eq, hexcl_eq]
    ext s
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact em (s.1 < 15)

end EffectiveSensorPartition

/-! ### Joint feasibility of `(P1)`, `(P2)`, and `(P3)` on the simulation network -/

section JointFeasibilityWitness

/-- Valid one-to-one pairing selecting sensor `0` for actuator `0`, sensor `4` for actuator `1`,
sensor `7` for actuator `2`, and sensor `10` for actuator `3`. -/
def simPairingSel : Fin 4 → Fin 20 := ![0, 4, 7, 10]

/-- Injectivity of `simPairingSel`. -/
theorem simPairingSel_injective : Function.Injective simPairingSel := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [simPairingSel] at hij ⊢

/-- Every actuator `k : Fin 4` is paired with a sensor inside `effectiveSensors`. -/
theorem simPairingSel_mem_effSets (k : Fin 4) :
    simPairingSel k ∈ effectiveSensors simSensors simActuators k := by
  fin_cases k
  · exact (simSensor_mem_eff_iff 0 0).mpr (norm_sub_piLp2_le_of_sq (by norm_num) (by norm_num))
  · exact (simSensor_mem_eff_iff 4 1).mpr (norm_sub_piLp2_le_of_sq (by norm_num) (by norm_num))
  · exact (simSensor_mem_eff_iff 7 2).mpr (norm_sub_piLp2_le_of_sq (by norm_num) (by norm_num))
  · exact (simSensor_mem_eff_iff 10 3).mpr (norm_sub_piLp2_le_of_sq (by norm_num) (by norm_num))

/-- Explicit resource allocation point `(B, f, pD, Du, Dd, Dsc, l) : P3Decision 4` built directly
from the simulation actuator Riccati solution `S_k = M_k = I_{100}` and noise differential entropy
power `N(v_k) = 0.01` (`B_k = 2.5e5` Hz, `f_k = 2.5e8` Hz, `p^d_k = 1` W, `D^{SC^3}_k = 105`). -/
noncomputable def simP3Point : P3Decision 4 :=
  (fun _ ↦ 250000, fun _ ↦ 250000000, fun _ ↦ 1, fun _ ↦ 10500, fun _ ↦ 105, fun _ ↦ 105,
    fun k ↦ plantLqrCostBound (simActuators k).plant
      (diffEntropyPower (InformationTheory.isotropicGaussianPDF (1 / 100 : ℝ) :
        EuclideanSpace ℝ (Fin 100) → ℝ))
      1 1 105)

/-- **Joint feasibility and convexity witness**: on the `S = 20, K = 4, n_k = 100` simulation
network (`B_max = 10^6` Hz, `f_max = 10^9` Hz, `p^d_max = 4` W, `p^u_{s,max} = 0.1` W,
`t^u_k = t^c_k = 4` ms, `t^d_k = 1` ms, `ρ_s = 0.01`, `N_0 = 10^{-20}` W/Hz, and channel gains
`|h^u_s|^2 = |h^d_k|^2 = 10^{-10}`), with DARE matrices `(S_k, M_k) = (I_{100}, I_{100})`,
noise differential entropy power `N(v_k) = diffEntropyPower (isotropicGaussianPDF 0.01)` derived
from `simActuators`, and positive elevated path-loss `airToGroundBeta`, `simP3Point` is jointly
feasible for `(P3)`, `(P2)`, and `(P1)`, and `(P3)` has convex feasible set and convex
objective. -/
theorem sim_p3_feasible_and_convex :
    let n : Fin 4 → ℕ := fun _ ↦ 100
    let nv : Fin 4 → ℝ := fun _ ↦
      diffEntropyPower (InformationTheory.isotropicGaussianPDF (1 / 100 : ℝ) :
        EuclideanSpace ℝ (Fin 100) → ℝ)
    let detM : Fin 4 → ℝ := fun _ ↦ (1 : Matrix (Fin 100) (Fin 100) ℝ).det
    let detA : Fin 4 → ℝ := fun k ↦ (simActuators k).plant.A.det
    let trSigmaS : Fin 4 → ℝ := fun k ↦
      Matrix.trace ((simActuators k).plant.noiseCov * (1 : Matrix (Fin 100) (Fin 100) ℝ))
    let ρ : Fin 20 → ℝ := fun s ↦ (simSensors s).infoRatio
    let γ : Fin 20 → ℝ := fun s ↦ (simSensors s).compIntensity
    let tU : Fin 4 → ℝ := fun _ ↦ 4 / 1000
    let tD : Fin 4 → ℝ := fun _ ↦ 1 / 1000
    let tC : Fin 4 → ℝ := fun _ ↦ 4 / 1000
    let hUSq : Fin 20 → ℝ := fun _ ↦ (10 : ℝ) ^ (-10 : ℝ)
    let hDSq : Fin 4 → ℝ := fun _ ↦ (10 : ℝ) ^ (-10 : ℝ)
    let N0 : ℝ := (10 : ℝ) ^ (-20 : ℝ)
    let pUMax : Fin 20 → ℝ := fun s ↦ (simSensors s).maxUlPower
    (∀ k : Fin 4, IsPaperDARE (simActuators k).plant.A (simActuators k).plant.B
        (simActuators k).plant.Q (simActuators k).plant.R 1 1) ∧
      (∀ s : Fin 20, 0 < airToGroundBeta urbanAirToGroundChannel (simSensors s).pos) ∧
      (∀ k : Fin 4, 0 < airToGroundBeta urbanAirToGroundChannel (simActuators k).pos) ∧
      IsP3Feasible n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax 4 1000000 1000000000
        simPairingSel simP3Point ∧
      IsP2Feasible n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax 4 1000000 1000000000
        simPairingSel pUMax (fun _ ↦ 250000) (fun _ ↦ 250000000) (fun _ ↦ 1) (fun _ ↦ 10500)
        (fun _ ↦ 105) (fun _ ↦ 105) simP3Point.2.2.2.2.2.2 ∧
      IsP1Feasible n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax 4 1000000 1000000000
        (effectiveSensors simSensors simActuators) (pairingOfMap simPairingSel) pUMax
        (fun _ ↦ 250000) (fun _ ↦ 250000000) (fun _ ↦ 1) (fun _ ↦ 10500) (fun _ ↦ 105)
        (fun _ ↦ 105) simP3Point.2.2.2.2.2.2 ∧
      Convex ℝ
        (p3FeasibleSet n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax 4 1000000
          1000000000 simPairingSel) ∧
      ConvexOn ℝ
        (p3FeasibleSet n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax 4 1000000
          1000000000 simPairingSel) p3Objective := by
  intro n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax
  have hdare : ∀ k : Fin 4, IsPaperDARE (simActuators k).plant.A (simActuators k).plant.B
      (simActuators k).plant.Q (simActuators k).plant.R 1 1 := fun k ↦
    (zeroInputCostBenchmark_sanity (simStateMatrix k) 1 isUnit_one (simActuatorPos k)).1
  have hbetaS : ∀ s : Fin 20, 0 < airToGroundBeta urbanAirToGroundChannel (simSensors s).pos :=
    fun s ↦
      (zeroInputCostBenchmark_sanity (simStateMatrix 0) 1 isUnit_one (simSensors s).pos).2.2
  have hbetaK : ∀ k : Fin 4, 0 < airToGroundBeta urbanAirToGroundChannel (simActuators k).pos :=
    fun k ↦
      (zeroInputCostBenchmark_sanity (simStateMatrix k) 1 isUnit_one (simActuators k).pos).2.2
  have hnv_eq : ∀ k : Fin 4, nv k = 1 / 100 := fun _ ↦
    diffEntropyPower_isotropicGaussianPDF (by norm_num) (by norm_num)
  have hlogA : ∀ k : Fin 4, Real.logb 2 |detA k| = simIntrinsicEntropies k := fun k ↦ by
    have hA_eq : (simActuators k).plant.A = simStateMatrix k := rfl
    simpa [detA, hA_eq, intrinsicEntropy_def] using simIntrinsicEntropy_eq k
  have hstab : ∀ k : Fin 4, Real.logb 2 |detA k| < 105 := by
    intro k
    rw [hlogA k]
    fin_cases k <;> simp [simIntrinsicEntropies] <;> norm_num
  have hul_rate : ∀ k : Fin 4,
      (10500 : ℝ) ≤ ulRateCap (tU k) 250000 (pUMax (simPairingSel k))
        (hUSq (simPairingSel k)) N0 := by
    intro k
    rw [ulRateCap_apply]
    have hpU_eq : pUMax (simPairingSel k) = 1 / 10 := rfl
    rw [hpU_eq]
    have hsnr : (2 : ℝ) ^ (11 : ℝ) ≤
        1 + (1 / 10 : ℝ) * hUSq (simPairingSel k) / (N0 * 250000) := by
      dsimp only [hUSq, N0]
      norm_num
    have hlog_ge : (11 : ℝ) ≤ Real.logb 2
        (1 + (1 / 10 : ℝ) * hUSq (simPairingSel k) / (N0 * 250000)) := by
      have h1 := Real.logb_le_logb_of_le one_lt_two (by positivity) hsnr
      rwa [Real.logb_rpow zero_lt_two (by norm_num)] at h1
    dsimp only [tU]
    nlinarith
  have hdl_rate : ∀ k : Fin 4,
      (105 : ℝ) ≤ dlRateCap (tD k) 250000 1 (hDSq k) N0 := by
    intro k
    rw [dlRateCap_apply]
    have hsnr : (2 : ℝ) ^ (1 : ℝ) ≤ 1 + (1 : ℝ) * hDSq k / (N0 * 250000) := by
      dsimp only [hDSq, N0]
      norm_num
    have hlog_ge : (1 : ℝ) ≤ Real.logb 2 (1 + (1 : ℝ) * hDSq k / (N0 * 250000)) := by
      have h1 := Real.logb_le_logb_of_le one_lt_two (by positivity) hsnr
      rwa [Real.logb_rpow zero_lt_two (by norm_num)] at h1
    dsimp only [tD]
    nlinarith
  have hγ_eq : ∀ s : Fin 20, γ s = simCompIntensity s := fun _ ↦ rfl
  have hpUMax_eq : ∀ s : Fin 20, pUMax s = 1 / 10 := fun _ ↦ rfl
  have hcomp : ∀ k : Fin 4, γ (simPairingSel k) * 10500 ≤ tC k * 250000000 := by
    intro k
    rw [hγ_eq]
    fin_cases k <;> simp [simCompIntensity, simPairingSel, tC] <;> norm_num
  have hp3 : IsP3Feasible n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax 4 1000000
      1000000000 simPairingSel simP3Point := by
    refine ⟨fun _ ↦ ?_, hstab, ?_, hul_rate, hdl_rate, hcomp, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [simP3Point, n, nv, detM, detA, trSigmaS]
      rw [plantLqrCostBound_def]
    · intro k
      have hρ : ρ (simPairingSel k) = 1 / 100 := rfl
      rw [hρ]
      dsimp only [simP3Point]
      norm_num
    · simp [simP3Point]
    · simp [simP3Point]; norm_num
    · simp [simP3Point]; norm_num
    · intro _; dsimp only [simP3Point]; norm_num
    · intro _; dsimp only [simP3Point]; norm_num
    · intro _; dsimp only [simP3Point]; norm_num
  have hp2 : IsP2Feasible n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax 4 1000000
      1000000000 simPairingSel pUMax (fun _ ↦ 250000) (fun _ ↦ 250000000) (fun _ ↦ 1)
      (fun _ ↦ 10500) (fun _ ↦ 105) (fun _ ↦ 105) simP3Point.2.2.2.2.2.2 := by
    refine ⟨fun _ ↦ ?_, hstab, ?_, hul_rate, hdl_rate, ?_, fun _ ↦ le_rfl, ?_, ?_, ?_,
      fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
      fun s ↦ by rw [hpUMax_eq s]; norm_num⟩
    · dsimp only [simP3Point, n, nv, detM, detA, trSigmaS]
      rw [plantLqrCostBound_def]
    · intro k
      have hρ : ρ (simPairingSel k) = 1 / 100 := rfl
      rw [hρ]
      norm_num
    · intro k
      rw [div_le_iff₀ (by norm_num)]
      exact hcomp k
    · simp
    · simp; norm_num
    · simp; norm_num
  have hp1 : IsP1Feasible n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax 4 1000000
      1000000000 (effectiveSensors simSensors simActuators) (pairingOfMap simPairingSel) pUMax
      (fun _ ↦ 250000) (fun _ ↦ 250000000) (fun _ ↦ 1) (fun _ ↦ 10500) (fun _ ↦ 105)
      (fun _ ↦ 105) simP3Point.2.2.2.2.2.2 :=
    (isP1Feasible_pairingOfMap_iff n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax 4
      1000000 1000000000 (effectiveSensors simSensors simActuators) simPairingSel_injective
      simPairingSel_mem_effSets pUMax (fun _ ↦ 250000) (fun _ ↦ 250000000) (fun _ ↦ 1)
      (fun _ ↦ 10500) (fun _ ↦ 105) (fun _ ↦ 105) simP3Point.2.2.2.2.2.2).mpr hp2
  have hconv_set := convex_p3FeasibleSet n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax
    4 1000000 1000000000 simPairingSel (fun _ ↦ by norm_num)
    (fun k ↦ by rw [hnv_eq k]; norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    (fun _ ↦ by dsimp only [hUSq]; positivity) (fun _ ↦ by dsimp only [hDSq]; positivity)
    (fun k ↦ by rw [hpUMax_eq]; norm_num) (by dsimp only [N0]; positivity)
  have hconv_obj := convexOn_p3Objective n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax
    4 1000000 1000000000 simPairingSel (fun _ ↦ by norm_num)
    (fun k ↦ by rw [hnv_eq k]; norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    (fun _ ↦ by dsimp only [hUSq]; positivity) (fun _ ↦ by dsimp only [hDSq]; positivity)
    (fun k ↦ by rw [hpUMax_eq]; norm_num) (by dsimp only [N0]; positivity)
  exact ⟨hdare, hbetaS, hbetaK, hp3, hp2, hp1, hconv_set, hconv_obj⟩

/-- Concrete instantiation of `LoacActorNetwork` on the `S = 20, K = 4` simulation topology,
verifying column-wise probability normalization and zero masking outside `effectiveSensors`. -/
theorem sim_actor_network_normalized (xSensor : Fin 20 → Fin 2 → ℝ)
    (xActuator : Fin 4 → Fin 2 → ℝ) (k : Fin 4) :
    (∀ s : Fin 20, 0 ≤ zeroLoacActorNetwork.pairingProb
      (effectiveSensors simSensors simActuators) xSensor xActuator s k) ∧
    (∀ s : Fin 20, s ∉ effectiveSensors simSensors simActuators k →
      zeroLoacActorNetwork.pairingProb
        (effectiveSensors simSensors simActuators) xSensor xActuator s k = 0) ∧
    ∑ s : Fin 20, zeroLoacActorNetwork.pairingProb
      (effectiveSensors simSensors simActuators) xSensor xActuator s k = 1 := by
  have hk_ne : (effectiveSensors simSensors simActuators k).Nonempty :=
    ⟨simPairingSel k, simPairingSel_mem_effSets k⟩
  exact ⟨fun s ↦ zeroLoacActorNetwork.pairingProb_nonneg _ xSensor xActuator s k,
    fun _ hs ↦ zeroLoacActorNetwork.pairingProb_eq_zero_of_not_mem xSensor xActuator hs,
    zeroLoacActorNetwork.sum_pairingProb_eq_one xSensor xActuator hk_ne⟩

end JointFeasibilityWitness

end Papers.arxiv_2603_23217
