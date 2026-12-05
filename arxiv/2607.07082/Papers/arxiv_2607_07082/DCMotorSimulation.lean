module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadav Barak, Christian Grussler,
   "Model-Free Disturbance Observer with Online Modification: Listening to MFDOOM",
   arXiv:2607.07082 (v1), https://arxiv.org/abs/2607.07082. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_07082/README.md.
-/

public import Papers.arxiv_2607_07082.MFDOOM

import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# DC Motor Simulation, RMSE, Errata Counterexample, and Joint Non-Vacuity (`arXiv:2607.07082v1`)

This module formalizes Section 5 (`\label{sect: simulation}`, Table 1, and
Section 5.1) of Nadav Barak and Christian Grussler, *Model-Free Disturbance Observer with Online
Modification: Listening to MFDOOM* (`arXiv:2607.07082v1`,
`ifacconf_short.tex`, lines 1156–3281), together with the concrete
errata counterexample for Proposition 1 (`simDiff_prop1_continuation_counterexample`) and a joint
intended-domain non-vacuity theorem (`dcMotor_mfdoom_joint_nonvacuity`) under standard Lean axioms:

1. **Tracking error and RMSE metric (Section 5, lines 1171–1173)**:
   - Pointwise tracking error `trackingError` and root-mean-square error `rmse` with nonnegativity,
     zero-horizon/zero-signal behavior, positive-horizon definiteness `rmse_eq_zero_iff`, and
     nonnegative scalar homogeneity `rmse_smul`.
2. **DC motor and harmonic disturbance realizations (`\label{eqn:sim}`, lines 1158–1170, 3280)**:
   - Exact discretized DC motor matrices `dcMotorA`, `dcMotorB`, `dcMotorC`, `dcMotorD`, harmonic
     disturbance matrices `simHarmonicAd`, `simHarmonicCd`, prediction-error difference matrices
     `simDiffA`, `simDiffC`, and Section 5.1 time-varying-amplitude Jordan lift `simJordanLiftAd`,
     `simJordanLiftCd` (`autonomousOutput_simJordanLift`).
   - Exact controllability, observability, minimal order, and system lag:
     `isControllable_dcMotor`, `isBehaviorallyControllable_dcMotor`, `isObservable_dcMotor`,
     `minimalOrder_dcMotor = 1`, `systemLag_dcMotor = 1`; `isObservable_simHarmonic`,
     `minimalOrder_simHarmonic = 2`, `systemLag_simHarmonic = 2`; `isObservable_simDiff`,
     `minimalOrder_simDiff = 3`, `systemLag_simDiff = 3`.
3. **Full-rank prediction-error trajectory and Proposition 1 continuation counterexample**:
   - Physical disturbance-onset trajectory `simErrorData` with `simDiff_hankel_rank_eq_three` for
     all `3 ≤ L` and `L + 2 ≤ T_d`.
   - `simDiff_prop1_continuation_counterexample`: on the Section 5 DC motor + harmonic disturbance
     system at Table 1's `T_ini_d = 2, N = 5` (`L = 7`, `T_d = 9`), all hypotheses stated in
     Proposition 1 hold (`systemLag simDiffA simDiffC = 3 < 7` and `rank(H_7) = 3 = minimalOrder`),
     yet solving `D_p g_d = stackTraj d_ini` fails to uniquely determine `D_f g_d = stackTraj
     d_predict` because `T_ini_d = 2 < 3 = systemLag simDiffA simDiffC`.
4. **Joint intended-domain non-vacuity (`dcMotor_mfdoom_joint_nonvacuity`)**:
   - On the Section 5 DC motor + harmonic disturbance system with Table 1 nominal parameters
     `T_ini = 20, N = 5, Q = 1000, R = 0.1` and repaired error-observer past window `T_ini_d = 3`
     (`T_d = 10`), all hypotheses of Willems' fundamental lemma, unregularized DeePC–MPC
     equivalence, repaired Proposition 1, and `unregularized_mfdoom_eq_disturbed_mpc` hold
     simultaneously on genuine physical trajectories.

## Main declarations

- `Papers.arxiv_2607_07082.trackingError`, `Papers.arxiv_2607_07082.rmse`,
  `Papers.arxiv_2607_07082.rmse_nonneg`, `Papers.arxiv_2607_07082.rmse_eq_zero_iff`,
  `Papers.arxiv_2607_07082.rmse_smul`.
- `Papers.arxiv_2607_07082.dcMotorA`, `Papers.arxiv_2607_07082.dcMotorB`,
  `Papers.arxiv_2607_07082.dcMotorC`, `Papers.arxiv_2607_07082.dcMotorD`,
  `Papers.arxiv_2607_07082.simHarmonicAd`, `Papers.arxiv_2607_07082.simHarmonicCd`,
  `Papers.arxiv_2607_07082.simDiffA`, `Papers.arxiv_2607_07082.simDiffC`.
- `Papers.arxiv_2607_07082.isControllable_dcMotor`, `Papers.arxiv_2607_07082.systemLag_dcMotor`,
  `Papers.arxiv_2607_07082.systemLag_simHarmonic`, `Papers.arxiv_2607_07082.systemLag_simDiff`.
- `Papers.arxiv_2607_07082.simErrorData`,
  `Papers.arxiv_2607_07082.simDiff_hankel_rank_eq_three`,
  `Papers.arxiv_2607_07082.simDiff_prop1_continuation_counterexample`,
  `Papers.arxiv_2607_07082.singlePulseInput`,
  `Papers.arxiv_2607_07082.isPersistentlyExciting_singlePulse`,
  `Papers.arxiv_2607_07082.dcMotor_mfdoom_joint_nonvacuity`.

## Source correspondence

- `ifacconf_short.tex` (`arXiv:2607.07082v1`):
  - Section 5 (`\label{eqn:sim}`, lines 1158–1170): `dcMotorA`–`dcMotorD`, `simHarmonicAd`,
    `simHarmonicCd`, `simDiffA`, `simDiffC`.
  - Section 5 (lines 1171–1173): `trackingError`, `rmse`.
  - Table 1 (`\label{tab:tuning params}`, lines 1177–1205): `simTableQ`, `simTableR`,
    `simDiff_prop1_continuation_counterexample`, `dcMotor_mfdoom_joint_nonvacuity`.
  - Section 5.1 (line 3280): `simJordanLiftAd`, `simJordanLiftCd`, `autonomousOutput_simJordanLift`.
-/

@[expose] public section

namespace Papers.arxiv_2607_07082

open PaperLib
open scoped Matrix

/-! ### 1. Tracking error and RMSE metric (Section 5, lines 1171–1173) -/

section RMSE

/-- Scalar tracking error `e_k := r_k - y_k` at time step `k` (Section 5, line 1171). -/
def trackingError {T : ℕ} (r y : Fin T → ℝ) (k : Fin T) : ℝ :=
  r k - y k

/-- Definitional unfolding of `trackingError`. -/
theorem trackingError_def {T : ℕ} (r y : Fin T → ℝ) :
    trackingError r y = fun k : Fin T ↦ r k - y k := rfl

/-- Pointwise evaluation of `trackingError`. -/
@[simp, grind =]
theorem trackingError_apply {T : ℕ} (r y : Fin T → ℝ) (k : Fin T) :
    trackingError r y k = r k - y k := rfl

/-- Root-mean-square error `RMSE := √((1 / T) ∑_{k=0}^{T-1} e_k^2)` (Section 5, lines 1171–1173).
-/
noncomputable def rmse {T : ℕ} (e : Fin T → ℝ) : ℝ :=
  Real.sqrt ((∑ k : Fin T, (e k) ^ 2) / (T : ℝ))

/-- Definitional unfolding of `rmse`. -/
theorem rmse_def {T : ℕ} (e : Fin T → ℝ) :
    rmse e = Real.sqrt ((∑ k : Fin T, (e k) ^ 2) / (T : ℝ)) := rfl

/-- `rmse e` is nonnegative for every error sequence `e`. -/
theorem rmse_nonneg {T : ℕ} (e : Fin T → ℝ) :
    0 ≤ rmse e :=
  Real.sqrt_nonneg _

/-- Zero error has zero `rmse`. -/
@[simp]
theorem rmse_zero (T : ℕ) :
    rmse (0 : Fin T → ℝ) = 0 := by
  simp [rmse_def]

/-- For a positive horizon `0 < T`, `rmse e = 0` iff `e = 0`. -/
theorem rmse_eq_zero_iff {T : ℕ} (hT : 0 < T) (e : Fin T → ℝ) :
    rmse e = 0 ↔ e = 0 := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hsum_nn : 0 ≤ ∑ k : Fin T, (e k) ^ 2 := Finset.sum_nonneg fun k _ ↦ sq_nonneg (e k)
  rw [rmse_def, Real.sqrt_eq_zero (div_nonneg hsum_nn hTpos.le), div_eq_zero_iff]
  constructor
  · rintro (hsum | hTz)
    · rw [Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (e k)] at hsum
      ext k
      exact sq_eq_zero_iff.mp (hsum k (Finset.mem_univ k))
    · linarith
  · rintro rfl
    left
    simp

/-- Nonnegative scalar homogeneity of `rmse`: for `0 ≤ c`, `rmse (c • e) = c * rmse e`. -/
theorem rmse_smul {T : ℕ} {c : ℝ} (hc : 0 ≤ c) (e : Fin T → ℝ) :
    rmse (c • e) = c * rmse e := by
  rw [rmse_def, rmse_def]
  have hpull : (∑ k : Fin T, ((c • e) k) ^ 2) / (T : ℝ) =
      c ^ 2 * ((∑ k : Fin T, (e k) ^ 2) / (T : ℝ)) := by
    have hsum : ∑ k : Fin T, ((c • e) k) ^ 2 = c ^ 2 * ∑ k : Fin T, (e k) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [Pi.smul_apply, mul_pow]
    rw [hsum, mul_div_assoc]
  rw [hpull, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

end RMSE

/-! ### 2. Section 5 DC motor and harmonic disturbance matrices -/

section SimulationSystem

/-- Discretized DC motor state matrix `A = [[0.010615]]` (`\label{eqn:sim}`, line 1160). -/
def dcMotorA : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (0.010615 : ℝ)

/-- Definitional unfolding of `dcMotorA`. -/
theorem dcMotorA_def : dcMotorA = Matrix.of fun (_ _ : Fin 1) ↦ (0.010615 : ℝ) := rfl

/-- Entrywise evaluation of `dcMotorA`. -/
@[simp, grind =] theorem dcMotorA_apply (i j : Fin 1) : dcMotorA i j = 0.010615 := rfl

/-- Discretized DC motor input matrix `B = [[0.174131]]` (`\label{eqn:sim}`, line 1160). -/
def dcMotorB : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (0.174131 : ℝ)

/-- Definitional unfolding of `dcMotorB`. -/
theorem dcMotorB_def : dcMotorB = Matrix.of fun (_ _ : Fin 1) ↦ (0.174131 : ℝ) := rfl

/-- Entrywise evaluation of `dcMotorB`. -/
@[simp, grind =] theorem dcMotorB_apply (i j : Fin 1) : dcMotorB i j = 0.174131 := rfl

/-- Discretized DC motor output matrix `C = [[26.363636]]` (`\label{eqn:sim}`, line 1161). -/
def dcMotorC : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (26.363636 : ℝ)

/-- Definitional unfolding of `dcMotorC`. -/
theorem dcMotorC_def : dcMotorC = Matrix.of fun (_ _ : Fin 1) ↦ (26.363636 : ℝ) := rfl

/-- Entrywise evaluation of `dcMotorC`. -/
@[simp, grind =] theorem dcMotorC_apply (i j : Fin 1) : dcMotorC i j = 26.363636 := rfl

/-- Discretized DC motor feedthrough matrix `D = [[0]]` (`\label{eqn:sim}`, line 1161). -/
def dcMotorD : Matrix (Fin 1) (Fin 1) ℝ := 0

/-- Definitional unfolding of `dcMotorD`. -/
theorem dcMotorD_def : dcMotorD = (0 : Matrix (Fin 1) (Fin 1) ℝ) := rfl

/-- Entrywise evaluation of `dcMotorD`. -/
@[simp, grind =] theorem dcMotorD_apply (i j : Fin 1) : dcMotorD i j = 0 := rfl

/-- Simulation harmonic disturbance state matrix
`A_d = [[0.951056, 0.309016], [-0.309016, 0.951056]]` (`\label{eqn:sim}`, lines 1162–1165). -/
def simHarmonicAd : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(0.951056 : ℝ), 0.309016], ![-0.309016, 0.951056]]

/-- Definitional unfolding of `simHarmonicAd`. -/
theorem simHarmonicAd_def :
    simHarmonicAd = Matrix.of ![![(0.951056 : ℝ), 0.309016], ![-0.309016, 0.951056]] := rfl

/-- Simulation harmonic disturbance output matrix `C_d = [[1, 0]]` (`\label{eqn:sim}`, lines
1166–1168). -/
def simHarmonicCd : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0

/-- Definitional unfolding of `simHarmonicCd`. -/
theorem simHarmonicCd_def :
    simHarmonicCd = Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (1 : ℝ) else 0 := rfl

/-- Entrywise evaluation of `simHarmonicCd`. -/
@[simp, grind =]
theorem simHarmonicCd_apply (i : Fin 1) (j : Fin 2) : simHarmonicCd i j = if j = 0 then 1 else 0 :=
  rfl

/-- Autonomous prediction-error state matrix `diffA dcMotorA dcMotorB simHarmonicCd simHarmonicAd`
on `Fin 1 ⊕ Fin 2` (`\label{eqn:dist LTI diff}` specialized to `\label{eqn:sim}`). -/
def simDiffA : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ :=
  diffA dcMotorA dcMotorB simHarmonicCd simHarmonicAd

/-- Definitional unfolding of `simDiffA`. -/
theorem simDiffA_def : simDiffA = diffA dcMotorA dcMotorB simHarmonicCd simHarmonicAd := rfl

/-- Autonomous prediction-error output matrix `diffC dcMotorC dcMotorD simHarmonicCd` on
`Fin 1 ⊕ Fin 2`. -/
def simDiffC : Matrix (Fin 1) (Fin 1 ⊕ Fin 2) ℝ := diffC dcMotorC dcMotorD simHarmonicCd

/-- Definitional unfolding of `simDiffC`. -/
theorem simDiffC_def : simDiffC = diffC dcMotorC dcMotorD simHarmonicCd := rfl

/-- Section 5.1 lifted 4-state transition matrix `jordanLiftAd simHarmonicAd` (line 3280). -/
def simJordanLiftAd : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := jordanLiftAd simHarmonicAd

/-- Definitional unfolding of `simJordanLiftAd`. -/
theorem simJordanLiftAd_def : simJordanLiftAd = jordanLiftAd simHarmonicAd := rfl

/-- Section 5.1 lifted output matrix `jordanLiftCd simHarmonicCd` (line 3280). -/
def simJordanLiftCd : Matrix (Fin 1) (Fin 2 ⊕ Fin 2) ℝ := jordanLiftCd simHarmonicCd

/-- Definitional unfolding of `simJordanLiftCd`. -/
theorem simJordanLiftCd_def : simJordanLiftCd = jordanLiftCd simHarmonicCd := rfl

/-- Exact autonomous realization of Section 5.1's time-varying-amplitude disturbance
`\tilde{C}_d(t) w_t = (t / 100) C_d A_d^t w_0` (line 3280). -/
theorem autonomousOutput_simJordanLift (w₀ : Fin 2 → ℝ) (t : ℕ) :
    autonomousOutput simJordanLiftAd simJordanLiftCd (Sum.elim 0 ((1 / 100 : ℝ) • w₀)) t =
      ((t : ℝ) / 100) • autonomousOutput simHarmonicAd simHarmonicCd w₀ t := by
  rw [simJordanLiftAd_def, simJordanLiftCd_def, autonomousOutput_jordanLift]
  simp [div_eq_mul_inv]

/-! ### 3. Controllability, observability, minimal order, and system lag -/

/-- `(dcMotorA, dcMotorB)` is state-controllable. -/
theorem isControllable_dcMotor : Matrix.IsControllable dcMotorA dcMotorB := by
  rw [Matrix.isControllable_iff_forall_exists_control]
  intro x₀ x_f
  refine ⟨1, fun _ _ ↦ (x_f 0 - 0.010615 * x₀ 0) / 0.174131, ?_⟩
  ext i
  fin_cases i
  simp only [Fin.zero_eta, Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero,
    Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, dcMotorA_apply, dcMotorB_apply]
  ring

/-- `(dcMotorA, dcMotorB, dcMotorC)` is behaviorally controllable. -/
theorem isBehaviorallyControllable_dcMotor :
    Matrix.IsBehaviorallyControllable dcMotorA dcMotorB dcMotorC :=
  isControllable_dcMotor.isBehaviorallyControllable dcMotorC

/-- `(dcMotorA, dcMotorC)` is observable. -/
theorem isObservable_dcMotor : Matrix.IsObservable dcMotorA dcMotorC := by
  rw [Matrix.isObservable_iff_forall_eq_zero]
  intro v hv
  have h0 := congrFun (hv 0) 0
  simp only [pow_zero, Matrix.mul_one, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
    dcMotorC_apply, Pi.zero_apply] at h0
  ext i
  fin_cases i
  simp only [Fin.zero_eta, Pi.zero_apply]
  linarith

/-- Minimal behavioral order of `(dcMotorA, dcMotorC)` equals `1`. -/
theorem minimalOrder_dcMotor : Matrix.minimalOrder dcMotorA dcMotorC = 1 := by
  simpa using (Matrix.minimalOrder_eq_card_iff_isObservable dcMotorA dcMotorC).mpr
    isObservable_dcMotor

/-- System lag of `(dcMotorA, dcMotorC)` equals `1`. -/
theorem systemLag_dcMotor : Matrix.systemLag dcMotorA dcMotorC = 1 := by
  have hle1 : Matrix.systemLag dcMotorA dcMotorC ≤ 1 := by
    simpa using Matrix.systemLag_le_card dcMotorA dcMotorC
  have hne0 : ¬ Matrix.systemLag dcMotorA dcMotorC ≤ 0 := fun h0 ↦ by
    have heq := (Matrix.rank_observabilityMatrixUpTo_eq_minimalOrder_iff
      dcMotorA dcMotorC 0).mpr h0
    have h0rank : (Matrix.observabilityMatrixUpTo dcMotorA dcMotorC 0).rank ≤ 0 := by
      simpa using (Matrix.observabilityMatrixUpTo dcMotorA dcMotorC 0).rank_le_card_height
    rw [minimalOrder_dcMotor] at heq
    omega
  omega

/-- `(simHarmonicAd, simHarmonicCd)` is observable. -/
theorem isObservable_simHarmonic : Matrix.IsObservable simHarmonicAd simHarmonicCd := by
  rw [Matrix.isObservable_iff_forall_eq_zero]
  intro v hv
  have hv0 : v 0 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun (hv 0) 0
  have hv1_eq : 0.951056 * v 0 + 0.309016 * v 1 = 0 := by
    simpa [simHarmonicAd_def, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      congrFun (hv 1) 0
  have hv1 : v 1 = 0 := by linarith
  ext i
  fin_cases i <;> assumption

/-- Minimal behavioral order of `(simHarmonicAd, simHarmonicCd)` equals `2`. -/
theorem minimalOrder_simHarmonic : Matrix.minimalOrder simHarmonicAd simHarmonicCd = 2 := by
  simpa using (Matrix.minimalOrder_eq_card_iff_isObservable simHarmonicAd simHarmonicCd).mpr
    isObservable_simHarmonic

/-- System lag of `(simHarmonicAd, simHarmonicCd)` equals `2`. -/
theorem systemLag_simHarmonic : Matrix.systemLag simHarmonicAd simHarmonicCd = 2 := by
  have hle2 : Matrix.systemLag simHarmonicAd simHarmonicCd ≤ 2 := by
    simpa using Matrix.systemLag_le_card simHarmonicAd simHarmonicCd
  have hgt1 : ¬ Matrix.systemLag simHarmonicAd simHarmonicCd ≤ 1 := fun h1 ↦ by
    have heq := (Matrix.rank_observabilityMatrixUpTo_eq_minimalOrder_iff
      simHarmonicAd simHarmonicCd 1).mpr h1
    have h1rank : (Matrix.observabilityMatrixUpTo simHarmonicAd simHarmonicCd 1).rank ≤ 1 := by
      simpa using (Matrix.observabilityMatrixUpTo simHarmonicAd simHarmonicCd 1).rank_le_card_height
    rw [minimalOrder_simHarmonic] at heq
    omega
  omega

/-- The 3-state prediction-error difference pair `(simDiffA, simDiffC)` on `Fin 1 ⊕ Fin 2` is
observable. -/
theorem isObservable_simDiff : Matrix.IsObservable simDiffA simDiffC := by
  rw [Matrix.isObservable_iff_forall_eq_zero]
  intro v hv
  let x : Fin 1 → ℝ := fun i ↦ v (Sum.inl i)
  let w : Fin 2 → ℝ := fun j ↦ v (Sum.inr j)
  have hv_eq : v = Sum.elim x w := by
    ext (i | j) <;> rfl
  have hread : ∀ y : Fin 1 → ℝ, ∀ z : Fin 2 → ℝ,
      (simDiffC *ᵥ Sum.elim y z) 0 = 26.363636 * y 0 := by
    intro y z
    rw [simDiffC_def, diffC_mulVec, dcMotorD_def, Matrix.zero_mul, Matrix.zero_mulVec, sub_zero]
    simp [Matrix.mulVec, dotProduct]
  have hk0 : (simDiffC *ᵥ v) 0 = 0 := by
    simpa using congrFun (hv 0) 0
  rw [hv_eq, hread] at hk0
  have hx0 : x 0 = 0 := by linarith
  have hx_eq : x = 0 := by ext i; fin_cases i; exact hx0
  have hk1 : (simDiffC *ᵥ (simDiffA *ᵥ v)) 0 = 0 := by
    have h1 := congrFun (hv 1) 0
    rwa [pow_one, ← Matrix.mulVec_mulVec] at h1
  have hv1_step : simDiffA *ᵥ v =
      Sum.elim (dcMotorA *ᵥ x - dcMotorB *ᵥ (simHarmonicCd *ᵥ w)) (simHarmonicAd *ᵥ w) := by
    rw [hv_eq, simDiffA_def, diffA_mulVec]
  rw [hv1_step, hread] at hk1
  have hw0_lin : (dcMotorA *ᵥ x - dcMotorB *ᵥ (simHarmonicCd *ᵥ w)) 0 = -0.174131 * w 0 := by
    simp [hx_eq, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hw0_lin] at hk1
  have hw0 : w 0 = 0 := by linarith
  have hk2 : (simDiffC *ᵥ (simDiffA *ᵥ (simDiffA *ᵥ v))) 0 = 0 := by
    have h2 := congrFun (hv 2) 0
    rwa [sq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h2
  have hv2_step : simDiffA *ᵥ (simDiffA *ᵥ v) =
      Sum.elim
        (dcMotorA *ᵥ (dcMotorA *ᵥ x - dcMotorB *ᵥ (simHarmonicCd *ᵥ w)) -
          dcMotorB *ᵥ (simHarmonicCd *ᵥ (simHarmonicAd *ᵥ w)))
        (simHarmonicAd *ᵥ (simHarmonicAd *ᵥ w)) := by
    rw [hv1_step, simDiffA_def, diffA_mulVec]
  rw [hv2_step, hread] at hk2
  have hw1_lin :
      (dcMotorA *ᵥ (dcMotorA *ᵥ x - dcMotorB *ᵥ (simHarmonicCd *ᵥ w)) -
        dcMotorB *ᵥ (simHarmonicCd *ᵥ (simHarmonicAd *ᵥ w))) 0 =
      -0.174131 * (0.309016 * w 1) := by
    simp only [hx_eq, hw0, simHarmonicAd_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_one, Fin.sum_univ_two, Matrix.of_apply, Pi.sub_apply, Pi.zero_apply,
      dcMotorA_apply, dcMotorB_apply, simHarmonicCd_apply, ↓reduceIte, Fin.isValue,
      one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add]
    ring
  rw [hw1_lin] at hk2
  have hw1 : w 1 = 0 := by linarith
  rw [hv_eq, hx_eq]
  ext (i | j)
  · simp
  · fin_cases j <;> simp [w, hw0, hw1]

/-- Minimal behavioral order of `(simDiffA, simDiffC)` equals `3`. -/
theorem minimalOrder_simDiff : Matrix.minimalOrder simDiffA simDiffC = 3 := by
  have hcard : Fintype.card (Fin 1 ⊕ Fin 2) = 3 := by decide
  rw [← hcard]
  exact (Matrix.minimalOrder_eq_card_iff_isObservable simDiffA simDiffC).mpr isObservable_simDiff

/-- System lag of `(simDiffA, simDiffC)` equals `3`. -/
theorem systemLag_simDiff : Matrix.systemLag simDiffA simDiffC = 3 := by
  have hcard : Fintype.card (Fin 1 ⊕ Fin 2) = 3 := by decide
  have hle3 : Matrix.systemLag simDiffA simDiffC ≤ 3 := by
    rw [← hcard]
    exact Matrix.systemLag_le_card simDiffA simDiffC
  have hgt2 : ¬ Matrix.systemLag simDiffA simDiffC ≤ 2 := fun h2 ↦ by
    have heq := (Matrix.rank_observabilityMatrixUpTo_eq_minimalOrder_iff
      simDiffA simDiffC 2).mpr h2
    have h2rank : (Matrix.observabilityMatrixUpTo simDiffA simDiffC 2).rank ≤ 2 := by
      simpa using (Matrix.observabilityMatrixUpTo simDiffA simDiffC 2).rank_le_card_height
    rw [minimalOrder_simDiff] at heq
    omega
  omega

end SimulationSystem

/-! ### 4. Physical prediction-error trajectory and Proposition 1 counterexample -/

section CounterexampleAndNonVacuity

/-- Physical prediction-error trajectory of length `T_d` generated on `(simDiffA, simDiffC)` when
the harmonic disturbance starts at `w₀ = ![1, 0]` with matched initial plant states (`x_tilde₀ =
0`). -/
def simErrorData (T_d : ℕ) : Fin T_d → Fin 1 → ℝ :=
  fun t ↦ autonomousOutput simDiffA simDiffC (Sum.elim 0 ![1, 0]) t

/-- Definitional unfolding of `simErrorData`. -/
theorem simErrorData_def (T_d : ℕ) :
    simErrorData T_d =
      fun t : Fin T_d ↦ autonomousOutput simDiffA simDiffC (Sum.elim 0 ![1, 0]) t := rfl

/-- `simErrorData T_d` belongs to `Matrix.autonomousBehavior simDiffA simDiffC T_d`. -/
theorem simErrorData_mem_autonomousBehavior (T_d : ℕ) :
    Matrix.stackTraj (simErrorData T_d) ∈ Matrix.autonomousBehavior simDiffA simDiffC T_d := by
  rw [simErrorData_def]
  exact stackTraj_autonomousOutput_mem_autonomousBehavior simDiffA simDiffC
    (Sum.elim 0 ![1, 0]) T_d

private lemma simDiff_initial_three_states_linIndep {c₀ c₁ c₂ : ℝ}
    (hcomb : c₀ • (Sum.elim (0 : Fin 1 → ℝ) (![1, 0] : Fin 2 → ℝ)) +
      c₁ • (simDiffA *ᵥ Sum.elim (0 : Fin 1 → ℝ) (![1, 0] : Fin 2 → ℝ)) +
      c₂ • (simDiffA *ᵥ (simDiffA *ᵥ Sum.elim (0 : Fin 1 → ℝ) (![1, 0] : Fin 2 → ℝ))) = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  let z₀ : Fin 1 ⊕ Fin 2 → ℝ := Sum.elim 0 ![1, 0]
  let z₁ : Fin 1 ⊕ Fin 2 → ℝ := simDiffA *ᵥ z₀
  let z₂ : Fin 1 ⊕ Fin 2 → ℝ := simDiffA *ᵥ z₁
  have hz₁ : z₁ =
      Sum.elim (fun _ ↦ (-0.174131 : ℝ)) ![(0.951056 : ℝ), -0.309016] := by
    dsimp only [z₁, z₀]
    rw [simDiffA_def, diffA_mulVec]
    ext (i | j)
    · fin_cases i
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    · fin_cases j <;> simp [simHarmonicAd_def]
  have hz₂ : z₂ =
      Sum.elim (dcMotorA *ᵥ (fun _ ↦ (-0.174131 : ℝ)) -
          dcMotorB *ᵥ (simHarmonicCd *ᵥ ![(0.951056 : ℝ), -0.309016]))
        (simHarmonicAd *ᵥ ![(0.951056 : ℝ), -0.309016]) := by
    dsimp only [z₂]
    rw [hz₁, simDiffA_def, diffA_mulVec]
  change c₀ • z₀ + c₁ • z₁ + c₂ • z₂ = 0 at hcomb
  have eq_inr1 := congrFun hcomb (Sum.inr 1)
  have eq_inl0 := congrFun hcomb (Sum.inl 0)
  have eq_inr0 := congrFun hcomb (Sum.inr 0)
  simp only [z₀, hz₁, hz₂, simHarmonicAd_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul, Sum.elim_inl, Sum.elim_inr, Matrix.of_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_one, Fin.sum_univ_two, dcMotorA_apply, dcMotorB_apply,
    simHarmonicCd_apply, ↓reduceIte, Fin.isValue, one_ne_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one] at eq_inr1 eq_inl0 eq_inr0
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **Full Hankel rank of `simErrorData` (`rank = 3 = minimalOrder`).** For every window `3 ≤ L`
and sample length `L + 2 ≤ T_d`, the order-`L` Hankel matrix of `simErrorData T_d` has rank `3`. -/
theorem simDiff_hankel_rank_eq_three {L T_d : ℕ} (hL : 3 ≤ L) (hTd : L + 2 ≤ T_d) :
    (Matrix.hankelMatrix L (by omega : L ≤ T_d) (simErrorData T_d)).rank = 3 := by
  have h : L ≤ T_d := by omega
  have hmem := simErrorData_mem_autonomousBehavior T_d
  have hlag_le : Matrix.systemLag simDiffA simDiffC ≤ L := by
    rw [systemLag_simDiff]
    exact hL
  have hrank_le : (Matrix.hankelMatrix L h (simErrorData T_d)).rank ≤ 3 := by
    have hsub := Matrix.range_hankelMatrix_le_autonomousBehavior hmem h
    have hfin := Submodule.finrank_mono hsub
    have hobs_rank :
        Module.finrank ℝ (Matrix.autonomousBehavior simDiffA simDiffC L) = 3 := by
      rw [Matrix.autonomousBehavior_def, ← Matrix.rank,
        (Matrix.rank_observabilityMatrixUpTo_eq_minimalOrder_iff simDiffA simDiffC L).mpr hlag_le,
        minimalOrder_simDiff]
    rwa [← Matrix.rank, hobs_rank] at hfin
  let e3 : Fin 3 ↪ Fin (T_d - L + 1) := Fin.castLEEmb (by omega)
  let ι : (Fin 3 → ℝ) →ₗ[ℝ] (Fin (T_d - L + 1) → ℝ) :=
    { toFun := fun c j ↦ if hj : (j : ℕ) < 3 then c ⟨j, hj⟩ else 0
      map_add' := fun c d ↦ by ext j; by_cases hj : (j : ℕ) < 3 <;> simp [hj]
      map_smul' := fun r c ↦ by ext j; by_cases hj : (j : ℕ) < 3 <;> simp [hj] }
  let φ : (Fin 3 → ℝ) →ₗ[ℝ] ((Fin L × Fin 1) → ℝ) :=
    (Matrix.hankelMatrix L h (simErrorData T_d)).mulVecLin.comp ι
  let z₀ : Fin 1 ⊕ Fin 2 → ℝ := Sum.elim 0 ![1, 0]
  have hφ_eq : ∀ c : Fin 3 → ℝ,
      φ c = Matrix.observabilityMatrixUpTo simDiffA simDiffC L *ᵥ
        (c 0 • z₀ + c 1 • (simDiffA *ᵥ z₀) + c 2 • (simDiffA *ᵥ (simDiffA *ᵥ z₀))) := by
    intro c
    ext ⟨i, a⟩
    have hsum : (φ c) (i, a) =
        ∑ m : Fin 3,
          Matrix.hankelMatrix L h (simErrorData T_d) (i, a) (e3 m) * c m := by
      change (Matrix.hankelMatrix L h (simErrorData T_d) *ᵥ ι c) (i, a) = _
      rw [Matrix.mulVec, dotProduct,
        ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e3))]
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hι : ι c (e3 m) = c m := by simp [ι, e3, m.isLt]
        rw [hι]
      · intro j _ hjmem
        have hjge : ¬ (j : ℕ) < 3 := fun hjlt ↦
          hjmem (Finset.mem_map.mpr ⟨⟨j, hjlt⟩, Finset.mem_univ _, rfl⟩)
        have hι0 : ι c j = 0 := by simp [ι, hjge]
        rw [hι0, mul_zero]
    have hcol : ∀ m : Fin 3,
        Matrix.hankelMatrix L h (simErrorData T_d) (i, a) (e3 m) =
          (Matrix.observabilityMatrixUpTo simDiffA simDiffC L *ᵥ
            autonomousState simDiffA z₀ m) (i, a) := by
      intro m
      rw [Matrix.hankelMatrix_apply, simErrorData_def]
      simp only [e3, Fin.castLEEmb_apply, Fin.val_castLE]
      rw [Nat.add_comm (i : ℕ) (m : ℕ), autonomousOutput_add_time,
        Matrix.observabilityMatrixUpTo_mulVec_apply, autonomousOutput_def, autonomousState_def,
        ← Matrix.mulVec_mulVec]
      dsimp only
      rw [autonomousState_def]
    rw [hsum, Fin.sum_univ_three, hcol 0, hcol 1, hcol 2]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    have hs0 : autonomousState simDiffA z₀ 0 = z₀ := autonomousState_zero simDiffA z₀
    have hs1 : autonomousState simDiffA z₀ 1 = simDiffA *ᵥ z₀ := by
      rw [autonomousState_succ, autonomousState_zero]
    have hs2 : autonomousState simDiffA z₀ 2 = simDiffA *ᵥ (simDiffA *ᵥ z₀) := by
      rw [autonomousState_succ, hs1]
    rw [hs0, hs1, hs2, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp [mul_comm]
  have hφ_inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker, hφ_eq c] at hc
    have hker_mem :
        c 0 • z₀ + c 1 • (simDiffA *ᵥ z₀) + c 2 • (simDiffA *ᵥ (simDiffA *ᵥ z₀)) ∈
          LinearMap.ker (Matrix.observabilityMatrixUpTo simDiffA simDiffC L).mulVecLin := hc
    rw [(Matrix.ker_observabilityMatrixUpTo_eq_unobservableSubmodule_iff
        simDiffA simDiffC L).mpr hlag_le,
      Matrix.isObservable_iff.mp isObservable_simDiff, Submodule.mem_bot] at hker_mem
    obtain ⟨hc0, hc1, hc2⟩ := simDiff_initial_three_states_linIndep hker_mem
    ext m
    fin_cases m <;> assumption
  have hrank_ge : 3 ≤ (Matrix.hankelMatrix L h (simErrorData T_d)).rank := by
    have hrange_le : LinearMap.range φ ≤
        LinearMap.range (Matrix.hankelMatrix L h (simErrorData T_d)).mulVecLin :=
      LinearMap.range_comp_le_range _ _
    have hfin := Submodule.finrank_mono hrange_le
    rw [LinearMap.finrank_range_of_inj hφ_inj, Module.finrank_fin_fun] at hfin
    rwa [← Matrix.rank] at hfin
  omega

/-- **Errata counterexample to Proposition 1's unguarded continuation sentence
(`arXiv:2607.07082v1`, line 1068).** On the Section 5 DC
motor + harmonic disturbance difference system `(simDiffA, simDiffC)` with Table 1's horizons
`T_ini_d = 2, N = 5` and Algorithm 3's minimal buffer length `T_d = 9`, both hypotheses of
Proposition 1 hold (`systemLag simDiffA simDiffC = 3 < 2 + 5` and `rank(H_7(simErrorData 9)) = 3 =
minimalOrder simDiffA simDiffC`), yet there exist an admissible trajectory `appendTraj d_ini
d_predict` in `autonomousBehavior simDiffA simDiffC 7` and a coefficient vector `g_d` satisfying
`D_p g_d = stackTraj d_ini` while `D_f g_d ≠ stackTraj d_predict`. -/
theorem simDiff_prop1_continuation_counterexample :
    let h : 2 + 5 ≤ 9 := by omega
    Matrix.stackTraj (simErrorData 9) ∈ Matrix.autonomousBehavior simDiffA simDiffC 9 ∧
      Matrix.systemLag simDiffA simDiffC < 2 + 5 ∧
      (Matrix.hankelMatrix (2 + 5) h (simErrorData 9)).rank =
        Matrix.minimalOrder simDiffA simDiffC ∧
      ∃ (d_ini : Fin 2 → Fin 1 → ℝ) (d_predict : Fin 5 → Fin 1 → ℝ)
        (g_d : Fin (9 - (2 + 5) + 1) → ℝ),
        Matrix.stackTraj (Matrix.appendTraj d_ini d_predict) ∈
          Matrix.autonomousBehavior simDiffA simDiffC (2 + 5) ∧
        Matrix.hankelPast 2 5 h (simErrorData 9) *ᵥ g_d = Matrix.stackTraj d_ini ∧
        Matrix.hankelFuture 2 5 h (simErrorData 9) *ᵥ g_d ≠ Matrix.stackTraj d_predict := by
  intro h
  have hmem := simErrorData_mem_autonomousBehavior 9
  have hlag_lt : Matrix.systemLag simDiffA simDiffC < 2 + 5 := by
    rw [systemLag_simDiff]
    omega
  have hrank : (Matrix.hankelMatrix (2 + 5) h (simErrorData 9)).rank =
      Matrix.minimalOrder simDiffA simDiffC := by
    rw [simDiff_hankel_rank_eq_three (by omega) (by omega), minimalOrder_simDiff]
  refine ⟨hmem, hlag_lt, hrank, ?_⟩
  have hnot_le : ¬ Matrix.systemLag simDiffA simDiffC ≤ 2 := by
    rw [systemLag_simDiff]
    omega
  have hnot_all : ¬ (∀ (d_ini : Fin 2 → Fin 1 → ℝ) (d_predict : Fin 5 → Fin 1 → ℝ),
      Matrix.stackTraj (Matrix.appendTraj d_ini d_predict) ∈
        Matrix.autonomousBehavior simDiffA simDiffC (2 + 5) →
      ∀ g_d : Fin (9 - (2 + 5) + 1) → ℝ,
        Matrix.hankelPast 2 5 h (simErrorData 9) *ᵥ g_d = Matrix.stackTraj d_ini →
          Matrix.hankelFuture 2 5 h (simErrorData 9) *ᵥ g_d = Matrix.stackTraj d_predict) :=
    fun hall ↦ hnot_le
      ((auto_error_prediction_unique_continuation_iff hmem h hlag_lt.le hrank).mp hall)
  push Not at hnot_all
  rcases hnot_all with ⟨d_ini, d_predict, hmem_dp, g_d, hDp, hDf⟩
  exact ⟨d_ini, d_predict, g_d, hmem_dp, hDp, hDf⟩

/-- Single-pulse scalar input signal of length `2 * L - 1` centered at `L - 1`, persistently
exciting of order `L` for every `1 ≤ L`. -/
def singlePulseInput (L : ℕ) : Fin (2 * L - 1) → Fin 1 → ℝ :=
  fun t _ ↦ if (t : ℕ) = L - 1 then 1 else 0

/-- Definitional unfolding of `singlePulseInput`. -/
theorem singlePulseInput_def (L : ℕ) :
    singlePulseInput L = fun (t : Fin (2 * L - 1)) (_ : Fin 1) ↦
      if (t : ℕ) = L - 1 then (1 : ℝ) else 0 := rfl

/-- `singlePulseInput L` is persistently exciting of order `L` for every `1 ≤ L`. -/
theorem isPersistentlyExciting_singlePulse {L : ℕ} (hL : 1 ≤ L) :
    Matrix.IsPersistentlyExciting L (singlePulseInput L) := by
  rw [Matrix.isPersistentlyExciting_iff_surjective_mulVecLin]
  have hbound : L ≤ 2 * L - 1 := by omega
  refine ⟨hbound, fun y ↦ ?_⟩
  let g : Fin ((2 * L - 1) - L + 1) → ℝ :=
    fun j ↦ y (⟨L - 1 - (j : ℕ), by omega⟩, 0)
  refine ⟨g, ?_⟩
  ext ⟨i, a⟩
  fin_cases a
  change (Matrix.hankelMatrix L hbound (singlePulseInput L) *ᵥ g) (i, 0) = y (i, 0)
  rw [Matrix.mulVec, dotProduct]
  let j₀ : Fin ((2 * L - 1) - L + 1) := ⟨L - 1 - (i : ℕ), by omega⟩
  rw [Finset.sum_eq_single j₀]
  · rw [Matrix.hankelMatrix_apply, singlePulseInput_def]
    have hij₀ : (i : ℕ) + (j₀ : ℕ) = L - 1 := by dsimp [j₀]; omega
    simp only [hij₀, ↓reduceIte, one_mul, g]
    have hidx : (⟨L - 1 - (j₀ : ℕ), by omega⟩ : Fin L) = i := by
      ext
      dsimp [j₀]
      omega
    rw [hidx]
  · intro j _ hjne
    rw [Matrix.hankelMatrix_apply, singlePulseInput_def]
    have hij_ne : (i : ℕ) + (j : ℕ) ≠ L - 1 := by
      intro heq
      apply hjne
      ext
      dsimp [j₀]
      omega
    simp [hij_ne]
  · intro hj₀
    exact absurd (Finset.mem_univ j₀) hj₀

/-- Table 1 output-tracking weight `Q = [[1000]]` (`\label{tab:tuning params}`, line 1188). -/
def simTableQ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1000 : ℝ)

/-- Table 1 control-effort weight `R = [[0.1]]` (`\label{tab:tuning params}`, line 1190). -/
def simTableR : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (0.1 : ℝ)

/-- `simTableQ` is positive definite. -/
theorem posDef_simTableQ : simTableQ.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i; fin_cases j; rfl, fun x hx ↦ ?_⟩
  have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i; exact h0)
  have hsq : 0 < x 0 * x 0 := mul_self_pos.mpr hx0
  simp only [simTableQ, star_trivial, Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
  nlinarith

/-- `simTableR` is positive definite. -/
theorem posDef_simTableR : simTableR.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i; fin_cases j; rfl, fun x hx ↦ ?_⟩
  have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i; exact h0)
  have hsq : 0 < x 0 * x 0 := mul_self_pos.mpr hx0
  simp only [simTableR, star_trivial, Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
  nlinarith

/-- **Joint intended-domain non-vacuity on the Section 5 DC motor + harmonic disturbance system.**
At Table 1's nominal horizons `T_ini = 20, N = 5` (`T = 51`), weights `simTableQ`, `simTableR`, and
the sharp repaired error-observer past window `T_ini_d = 3` (`T_d = 10`) with non-degenerate
harmonic disturbance `w_init = ![1, 0]`, all hypotheses of Willems' fundamental lemma,
unregularized DeePC–MPC equivalence, repaired Proposition 1, and
`unregularized_mfdoom_eq_disturbed_mpc` hold simultaneously, and the resulting unregularized
`Γ = 1` MFDOOM equivalence holds for every control candidate `u_opt` and reference `r`. -/
theorem dcMotor_mfdoom_joint_nonvacuity :
    ∃ (u_d : Fin 51 → Fin 1 → ℝ) (y_d : Fin 51 → Fin 1 → ℝ)
      (u_ini : Fin 20 → Fin 1 → ℝ) (y_ini : Fin 20 → Fin 1 → ℝ)
      (d_d : Fin 10 → Fin 1 → ℝ) (d_ini : Fin 3 → Fin 1 → ℝ)
      (x_ini_bar xBreve₀ : Fin 1 → ℝ) (w₀ : Fin 2 → ℝ) (xDiff_ini : Fin 1 ⊕ Fin 2 → ℝ),
      w₀ ≠ 0 ∧ simTableQ.PosDef ∧ simTableR.PosDef ∧
      Matrix.IsBehaviorallyControllable dcMotorA dcMotorB dcMotorC ∧
      (Matrix.stackTraj u_d, Matrix.stackTraj y_d) ∈
        Matrix.ltiBehavior dcMotorA dcMotorB dcMotorC dcMotorD 51 ∧
      Matrix.IsPersistentlyExciting (20 + 5 + Matrix.minimalOrder dcMotorA dcMotorC) u_d ∧
      Matrix.systemLag dcMotorA dcMotorC ≤ 20 ∧
      Matrix.stackTraj d_d ∈ Matrix.autonomousBehavior simDiffA simDiffC 10 ∧
      Matrix.systemLag simDiffA simDiffC ≤ 3 ∧
      (Matrix.hankelMatrix (3 + 5) (by omega) d_d).rank =
        Matrix.minimalOrder simDiffA simDiffC ∧
      ∀ (r : Fin 5 → Fin 1 → ℝ) (u_opt : Fin 5 → Fin 1 → ℝ),
        (∃ g_opt y_opt d_opt gd_opt,
          IsMFDOOMFeasible (by omega : 20 + 5 ≤ 51) u_d y_d u_ini y_ini
            (Matrix.hankelPast 3 5 (by omega) d_d) (Matrix.hankelFuture 3 5 (by omega) d_d)
            d_ini g_opt u_opt y_opt 0 d_opt gd_opt ∧
          ∀ g u y d g_d,
            IsMFDOOMFeasible (by omega : 20 + 5 ≤ 51) u_d y_d u_ini y_ini
              (Matrix.hankelPast 3 5 (by omega) d_d) (Matrix.hankelFuture 3 5 (by omega) d_d)
              d_ini g u y 0 d g_d →
              mfdoomCost simTableQ simTableR 0 0 0 1 r g_opt u_opt y_opt 0 d_opt gd_opt ≤
                mfdoomCost simTableQ simTableR 0 0 0 1 r g u y 0 d g_d) ↔
          (∀ u : Fin 5 → Fin 1 → ℝ,
            trackingCost simTableQ simTableR
              (mpcPredictedOutput (disturbedA dcMotorA dcMotorB simHarmonicCd simHarmonicAd)
                (disturbedB dcMotorB) (disturbedC dcMotorC dcMotorD simHarmonicCd) dcMotorD
                (Sum.elim xBreve₀ w₀) u_opt) u_opt r ≤
            trackingCost simTableQ simTableR
              (mpcPredictedOutput (disturbedA dcMotorA dcMotorB simHarmonicCd simHarmonicAd)
                (disturbedB dcMotorB) (disturbedC dcMotorC dcMotorD simHarmonicCd) dcMotorD
                (Sum.elim xBreve₀ w₀) u) u r) := by
  let u_d : Fin 51 → Fin 1 → ℝ := singlePulseInput 26
  let u_d_nat : ℕ → Fin 1 → ℝ := fun t ↦ if ht : t < 51 then u_d ⟨t, ht⟩ else 0
  let y_d : Fin 51 → Fin 1 → ℝ :=
    fun k ↦ Matrix.ltiOutput dcMotorA dcMotorB dcMotorC dcMotorD 0 u_d_nat k
  let x_ini_bar : Fin 1 → ℝ := 0
  let u_ini : Fin 20 → Fin 1 → ℝ := 0
  let y_ini : Fin 20 → Fin 1 → ℝ :=
    fun k ↦ Matrix.ltiOutput dcMotorA dcMotorB dcMotorC dcMotorD x_ini_bar
      (fun t ↦ if ht : t < 20 then u_ini ⟨t, ht⟩ else 0) k
  let xBar₀ : Fin 1 → ℝ := Matrix.controlTrajectory dcMotorA dcMotorB x_ini_bar
    (fun t ↦ if ht : t < 20 then u_ini ⟨t, ht⟩ else 0) 20
  let xDiff_ini : Fin 1 ⊕ Fin 2 → ℝ := Sum.elim 0 ![1, 0]
  let z_now : Fin 1 ⊕ Fin 2 → ℝ := autonomousState simDiffA xDiff_ini 3
  let xBreve₀ : Fin 1 → ℝ := xBar₀ - fun i ↦ z_now (Sum.inl i)
  let w₀ : Fin 2 → ℝ := fun j ↦ z_now (Sum.inr j)
  let d_d : Fin 10 → Fin 1 → ℝ := simErrorData 10
  let d_ini : Fin 3 → Fin 1 → ℝ := fun k ↦ autonomousOutput simDiffA simDiffC xDiff_ini k
  have hw₀_ne : w₀ ≠ 0 := by
    intro hz
    have h0 := congrFun hz 0
    have hz_inr : ∀ k, ∀ j : Fin 2,
        autonomousState simDiffA xDiff_ini k (Sum.inr j) =
          autonomousState simHarmonicAd ![1, 0] k j := by
      intro k
      induction k with
      | zero => intro j; rw [autonomousState_zero, autonomousState_zero]; rfl
      | succ k ih =>
        intro j
        rw [autonomousState_succ, autonomousState_succ]
        have hprev : autonomousState simDiffA xDiff_ini k =
            Sum.elim (fun i ↦ autonomousState simDiffA xDiff_ini k (Sum.inl i))
              (autonomousState simHarmonicAd ![1, 0] k) := by
          ext (i | l)
          · rfl
          · exact ih l
        rw [hprev, simDiffA_def, diffA_mulVec, Sum.elim_inr]
    have hw3 := hz_inr 3 0
    change w₀ 0 = _ at hw3
    rw [h0] at hw3
    simp only [autonomousState_succ, autonomousState_zero, simHarmonicAd_def, Matrix.of_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      at hw3
    norm_num at hw3
  have hd_io : (Matrix.stackTraj u_d, Matrix.stackTraj y_d) ∈
      Matrix.ltiBehavior dcMotorA dcMotorB dcMotorC dcMotorD 51 := by
    have hu_eq : (fun k : Fin 51 ↦ u_d_nat k) = u_d := by ext k a; simp [u_d_nat, k.isLt]
    rw [← hu_eq]
    exact Matrix.ltiOutput_mem_ltiBehavior dcMotorA dcMotorB dcMotorC dcMotorD 51 0 u_d_nat
  have hPE :
      Matrix.IsPersistentlyExciting (20 + 5 + Matrix.minimalOrder dcMotorA dcMotorC) u_d := by
    rw [minimalOrder_dcMotor]
    exact isPersistentlyExciting_singlePulse (L := 26) (by omega)
  have hlag : Matrix.systemLag dcMotorA dcMotorC ≤ 20 := by rw [systemLag_dcMotor]; omega
  have hd_err : Matrix.stackTraj d_d ∈ Matrix.autonomousBehavior simDiffA simDiffC 10 :=
    simErrorData_mem_autonomousBehavior 10
  have hlag_d : Matrix.systemLag simDiffA simDiffC ≤ 3 := by rw [systemLag_simDiff]
  have hrank_d : (Matrix.hankelMatrix (3 + 5) (by omega) d_d).rank =
      Matrix.minimalOrder simDiffA simDiffC := by
    rw [simDiff_hankel_rank_eq_three (by omega) (by omega), minimalOrder_simDiff]
  have hxDiff : autonomousState simDiffA xDiff_ini 3 = Sum.elim (xBar₀ - xBreve₀) w₀ := by
    ext (i | j)
    · simp [xBreve₀, z_now]
    · rfl
  refine ⟨u_d, y_d, u_ini, y_ini, d_d, d_ini, x_ini_bar, xBreve₀, w₀, xDiff_ini,
    hw₀_ne, posDef_simTableQ, posDef_simTableR, isBehaviorallyControllable_dcMotor,
    hd_io, hPE, hlag, hd_err, hlag_d, hrank_d, fun r u_opt ↦ ?_⟩
  exact unregularized_mfdoom_eq_disturbed_mpc isBehaviorallyControllable_dcMotor hd_io hPE hlag
    (fun _ ↦ rfl) hd_err (by omega) hlag_d hrank_d hxDiff (fun _ ↦ rfl)
    simTableQ simTableR r u_opt

end CounterexampleAndNonVacuity

end Papers.arxiv_2607_07082
