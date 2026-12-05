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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2607_07082.DisturbanceModel

import Mathlib.Tactic.Linarith

/-!
# Canonical Disturbance Generators and Autonomous Error Prediction (`arXiv:2607.07082v1`)

This module formalizes the canonical autonomous disturbance generators of Section 4 & Section 5.1,
the Markovsky–Dörfler finite-horizon rank identifiability specialization, and Proposition 1
(`\label{prop:auto_error_prediction}`, together with its sharp `iff` continuation repair) of Nadav
Barak and Christian Grussler, *Model-Free Disturbance Observer with Online Modification: Listening
to MFDOOM* (`arXiv:2607.07082v1`, `ifacconf_short.tex`, lines
1006–1077, 1104, and 3279–3281), under standard Lean axioms:

1. **Canonical Section 4 & Section 5.1 autonomous disturbance realizations**:
   - Step (`stepAd`, `stepCd`, `stepW0`), ramp (`rampAd`, `rampCd`, `rampW0`), harmonic/sinusoidal
     (`harmonicFreqAngle`, `harmonicAd`, `harmonicCd`, `harmonicW0`), and Jordan-lifted linearly
     growing amplitude (`jordanLiftAd`, `jordanLiftCd`) with closed-form trajectories,
     observability, minimal behavioral orders, and system lags.
2. **Markovsky–Dörfler Corollary 21 over `ℝ` and Proposition 1**:
   - Real behavioral rank identifiability (`markovsky_dorfler_real_lt_iff`,
     `markovsky_dorfler_real_le_iff`).
   - Exact Proposition 1 existence statement (`auto_error_prediction_exists`,
     `auto_error_prediction_exists_of_lag_le`): when `T_ini + N > l(B_d)` (or `≥`) and
     `rank(H_{T_ini + N}(d^d)) = n(B_d)`, every trajectory `col(d_ini, d_predict)` in
     `B_{d, T_ini + N}` admits a representation `[D_p; D_f] g_d = [d_ini; d_predict]`.
   - Sharp continuation repair (`auto_error_prediction_unique_continuation`,
     `auto_error_prediction_unique_continuation_iff`): solving `D_p g_d = d_ini` uniquely
     determines `D_f g_d = d_predict` across all admissible trajectories if and only if
     `Matrix.systemLag A_d C_d ≤ T_ini`.
   - Necessary error-buffer sample-length bound (`error_hankel_sample_length_bound`, Algorithm 3
     line 1104): `T_ini + N + n(B_d) - 1 ≤ T_d`.

## Main declarations

- `Papers.arxiv_2607_07082.stepAd`, `Papers.arxiv_2607_07082.stepCd`,
  `Papers.arxiv_2607_07082.stepW0`, `Papers.arxiv_2607_07082.autonomousOutput_step`,
  `Papers.arxiv_2607_07082.isObservable_step`, `Papers.arxiv_2607_07082.minimalOrder_step`,
  `Papers.arxiv_2607_07082.systemLag_step`.
- `Papers.arxiv_2607_07082.rampAd`, `Papers.arxiv_2607_07082.rampCd`,
  `Papers.arxiv_2607_07082.rampW0`, `Papers.arxiv_2607_07082.autonomousState_ramp`,
  `Papers.arxiv_2607_07082.autonomousOutput_ramp`, `Papers.arxiv_2607_07082.isObservable_ramp`,
  `Papers.arxiv_2607_07082.minimalOrder_ramp`, `Papers.arxiv_2607_07082.systemLag_ramp`.
- `Papers.arxiv_2607_07082.harmonicFreqAngle`, `Papers.arxiv_2607_07082.harmonicAd`,
  `Papers.arxiv_2607_07082.harmonicCd`, `Papers.arxiv_2607_07082.harmonicW0`,
  `Papers.arxiv_2607_07082.autonomousState_harmonic`,
  `Papers.arxiv_2607_07082.autonomousOutput_harmonic`,
  `Papers.arxiv_2607_07082.isObservable_harmonic`,
  `Papers.arxiv_2607_07082.minimalOrder_harmonic`,
  `Papers.arxiv_2607_07082.systemLag_harmonic`.
- `Papers.arxiv_2607_07082.jordanLiftAd`, `Papers.arxiv_2607_07082.jordanLiftCd`,
  `Papers.arxiv_2607_07082.jordanLiftAd_pow`,
  `Papers.arxiv_2607_07082.autonomousOutput_jordanLift`,
  `Papers.arxiv_2607_07082.autonomousOutput_jordanLift_div_hundred`.
- `Papers.arxiv_2607_07082.markovsky_dorfler_real_lt_iff`,
  `Papers.arxiv_2607_07082.markovsky_dorfler_real_le_iff`,
  `Papers.arxiv_2607_07082.auto_error_prediction_exists`,
  `Papers.arxiv_2607_07082.auto_error_prediction_exists_of_lag_le`,
  `Papers.arxiv_2607_07082.auto_error_prediction_unique_continuation`,
  `Papers.arxiv_2607_07082.auto_error_prediction_unique_continuation_iff`,
  `Papers.arxiv_2607_07082.error_hankel_sample_length_bound`.

## Source correspondence

- `ifacconf_short.tex` (`arXiv:2607.07082v1`):
  - Section 4 (`\label{sec:MFDOOM}`, lines 1008–1031): step, ramp, and sinusoidal autonomous
    disturbance realizations.
  - Section 5.1 (lines 3279–3281, `\tilde{C}_d(t) = (t / 100) C_d`): `jordanLiftAd`,
    `jordanLiftCd`, `autonomousOutput_jordanLift_div_hundred`.
  - Section 4 (lines 1032–1037, Markovsky and Dörfler Corollary 21):
    `markovsky_dorfler_real_lt_iff`, `markovsky_dorfler_real_le_iff`.
  - Proposition 1 (`\label{prop:auto_error_prediction}`, lines 1038–1076):
    `auto_error_prediction_exists`, `auto_error_prediction_exists_of_lag_le`,
    `auto_error_prediction_unique_continuation`, `auto_error_prediction_unique_continuation_iff`.
  - Algorithm 3 (`\label{alg: MFDOOM}`, line 1104): `error_hankel_sample_length_bound`.

## Formalization Notes

In `arXiv:2607.07082v1`, Proposition 1 (`\label{prop:auto_error_prediction}`, line 1068) states
that under `T_ini + N > l(B_d)` and `rank(H_{T_ini + N}(d^d)) = n(B_d)`, solving `D_p g_d = d_ini`
yields the future prediction-error trajectory via `D_f g_d`. While existence of a joint solution
`[D_p; D_f] g_d = [d_ini; d_predict]` holds as stated (`auto_error_prediction_exists`), uniqueness
of `D_f g_d` across all solutions `g_d` of `D_p g_d = d_ini` requires the past window itself to
meet the lag bound `l(B_d) ≤ T_ini` (`auto_error_prediction_unique_continuation_iff`). See
`README.md#formalization-notes` and `simDiff_prop1_continuation_counterexample` in
`Papers/arxiv_2607_07082/DCMotorSimulation.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2607_07082

open PaperLib
open scoped Matrix

/-! ### 1. Canonical Section 4 & Section 5.1 autonomous disturbances -/

section CanonicalDisturbances

/-! #### 1.1 Step disturbance (`A_d = 1`, `C_d = 1`, `w_0 = 1`) -/

/-- State-transition matrix `A_d = 1` of the scalar step disturbance on `Fin 1`. -/
def stepAd : Matrix (Fin 1) (Fin 1) ℝ := 1

/-- Definitional unfolding of `stepAd`. -/
theorem stepAd_def : stepAd = (1 : Matrix (Fin 1) (Fin 1) ℝ) := rfl

/-- Output matrix `C_d = 1` of the scalar step disturbance on `Fin 1`. -/
def stepCd : Matrix (Fin 1) (Fin 1) ℝ := 1

/-- Definitional unfolding of `stepCd`. -/
theorem stepCd_def : stepCd = (1 : Matrix (Fin 1) (Fin 1) ℝ) := rfl

/-- Unit initial state `w_0 = 1` of the scalar step disturbance on `Fin 1`. -/
def stepW0 : Fin 1 → ℝ := fun _ ↦ 1

/-- Definitional unfolding of `stepW0`. -/
theorem stepW0_def : stepW0 = fun _ : Fin 1 ↦ (1 : ℝ) := rfl

/-- Pointwise evaluation of `stepW0`. -/
@[simp, grind =]
theorem stepW0_apply (i : Fin 1) : stepW0 i = 1 := rfl

/-- At every step `k`, the step disturbance output equals the constant vector `1`. -/
@[simp]
theorem autonomousOutput_step (k : ℕ) :
    autonomousOutput stepAd stepCd stepW0 k = fun _ ↦ 1 := by
  ext i
  fin_cases i
  simp [stepAd, stepCd]

/-- The scalar step disturbance pair `(stepAd, stepCd)` is observable. -/
theorem isObservable_step : Matrix.IsObservable stepAd stepCd := by
  rw [Matrix.isObservable_iff_forall_eq_zero]
  intro v hv
  simpa [stepAd, stepCd] using hv 0

/-- Minimal behavioral order of the step disturbance equals `1`. -/
theorem minimalOrder_step : Matrix.minimalOrder stepAd stepCd = 1 := by
  simpa using (Matrix.minimalOrder_eq_card_iff_isObservable stepAd stepCd).mpr isObservable_step

/-- System lag of the step disturbance equals `1`. -/
theorem systemLag_step : Matrix.systemLag stepAd stepCd = 1 := by
  have hle1 : Matrix.systemLag stepAd stepCd ≤ 1 := by
    simpa using Matrix.systemLag_le_card stepAd stepCd
  have hne0 : ¬ Matrix.systemLag stepAd stepCd ≤ 0 := fun h0 ↦ by
    have heq := (Matrix.rank_observabilityMatrixUpTo_eq_minimalOrder_iff stepAd stepCd 0).mpr h0
    have h0rank : (Matrix.observabilityMatrixUpTo stepAd stepCd 0).rank ≤ 0 := by
      simpa using (Matrix.observabilityMatrixUpTo stepAd stepCd 0).rank_le_card_height
    rw [minimalOrder_step] at heq
    omega
  omega

/-! #### 1.2 Ramp disturbance (`A_d = [[1, 1], [0, 1]]`, `C_d = [[1, 0]]`, `w_0 = [0, 1]^⊤`) -/

/-- State-transition matrix `[[1, 1], [0, 1]]` of the 2-state ramp disturbance over `ℝ`. -/
def rampAd : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∨ j = 1 then 1 else 0

/-- Definitional unfolding of `rampAd`. -/
theorem rampAd_def :
    rampAd = Matrix.of fun (i j : Fin 2) ↦ if i = 0 ∨ j = 1 then (1 : ℝ) else 0 := rfl

/-- Entrywise evaluation of `rampAd`. -/
@[simp, grind =]
theorem rampAd_apply (i j : Fin 2) :
    rampAd i j = if i = 0 ∨ j = 1 then 1 else 0 := rfl

/-- Output matrix `[[1, 0]]` of the 2-state ramp disturbance over `ℝ`. -/
def rampCd : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then 1 else 0

/-- Definitional unfolding of `rampCd`. -/
theorem rampCd_def :
    rampCd = Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (1 : ℝ) else 0 := rfl

/-- Entrywise evaluation of `rampCd`. -/
@[simp, grind =]
theorem rampCd_apply (i : Fin 1) (j : Fin 2) :
    rampCd i j = if j = 0 then 1 else 0 := rfl

/-- Initial state `![0, 1]` of the canonical unit-slope ramp disturbance over `ℝ`. -/
def rampW0 : Fin 2 → ℝ := ![0, 1]

/-- Definitional unfolding of `rampW0`. -/
theorem rampW0_def : rampW0 = (![0, 1] : Fin 2 → ℝ) := rfl

/-- Closed-form state trajectory `w_k = ![k, 1]` of the ramp disturbance at step `k`. -/
@[simp]
theorem autonomousState_ramp (k : ℕ) :
    autonomousState rampAd rampW0 k = ![(k : ℝ), 1] := by
  induction k with
  | zero =>
    ext i; fin_cases i <;> simp [rampW0]
  | succ k ih =>
    rw [autonomousState_succ, ih]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Closed-form output `v_k(0) = k` of the ramp disturbance at step `k`. -/
theorem autonomousOutput_ramp (k : ℕ) :
    autonomousOutput rampAd rampCd rampW0 k 0 = (k : ℝ) := by
  rw [autonomousOutput_def]
  simp [autonomousState_ramp, Matrix.mulVec, dotProduct]

/-- The 2-state ramp disturbance pair `(rampAd, rampCd)` is observable. -/
theorem isObservable_ramp : Matrix.IsObservable rampAd rampCd := by
  rw [Matrix.isObservable_iff_forall_eq_zero]
  intro v hv
  have hv0 : v 0 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun (hv 0) 0
  have hv1_sum : v 0 + v 1 = 0 := by
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun (hv 1) 0
  have hv1 : v 1 = 0 := by linarith
  ext i
  fin_cases i <;> assumption

/-- Minimal behavioral order of the 2-state ramp disturbance equals `2`. -/
theorem minimalOrder_ramp : Matrix.minimalOrder rampAd rampCd = 2 := by
  simpa using (Matrix.minimalOrder_eq_card_iff_isObservable rampAd rampCd).mpr isObservable_ramp

/-- System lag of the 2-state ramp disturbance equals `2`. -/
theorem systemLag_ramp : Matrix.systemLag rampAd rampCd = 2 := by
  have hle2 : Matrix.systemLag rampAd rampCd ≤ 2 := by
    simpa using Matrix.systemLag_le_card rampAd rampCd
  have hgt1 : ¬ Matrix.systemLag rampAd rampCd ≤ 1 := fun h1 ↦ by
    have heq := (Matrix.rank_observabilityMatrixUpTo_eq_minimalOrder_iff rampAd rampCd 1).mpr h1
    have hle1 : (Matrix.observabilityMatrixUpTo rampAd rampCd 1).rank ≤ 1 := by
      simpa using (Matrix.observabilityMatrixUpTo rampAd rampCd 1).rank_le_card_height
    rw [minimalOrder_ramp] at heq
    omega
  omega

/-! #### 1.3 Harmonic / sinusoidal disturbance (lines 1020–1030) -/

/-- Discrete-time angular step `θ = Ω · 2π · T_s` of a sinusoidal disturbance of frequency `Ω` and
sampling period `Ts`. -/
noncomputable def harmonicFreqAngle (Ω Ts : ℝ) : ℝ :=
  Ω * (2 * Real.pi) * Ts

/-- Definitional unfolding of `harmonicFreqAngle`. -/
theorem harmonicFreqAngle_def (Ω Ts : ℝ) :
    harmonicFreqAngle Ω Ts = Ω * (2 * Real.pi) * Ts := rfl

/-- Evaluation of `harmonicFreqAngle`. -/
@[simp, grind =]
theorem harmonicFreqAngle_apply (Ω Ts : ℝ) :
    harmonicFreqAngle Ω Ts = Ω * (2 * Real.pi) * Ts := rfl

/-- Orthogonal rotation state-transition matrix `[[cos θ, sin θ], [-sin θ, cos θ]]` of the 2-state
harmonic disturbance generator. -/
noncomputable def harmonicAd (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => Real.cos θ
    | 0, 1 => Real.sin θ
    | 1, 0 => -Real.sin θ
    | 1, 1 => Real.cos θ

/-- Definitional unfolding of `harmonicAd`. -/
theorem harmonicAd_def (θ : ℝ) :
    harmonicAd θ = Matrix.of fun (i j : Fin 2) ↦
      match i, j with
      | 0, 0 => Real.cos θ
      | 0, 1 => Real.sin θ
      | 1, 0 => -Real.sin θ
      | 1, 1 => Real.cos θ := rfl

/-- Output matrix `[[1, 0]]` of the 2-state harmonic disturbance generator. -/
def harmonicCd : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then 1 else 0

/-- Definitional unfolding of `harmonicCd`. -/
theorem harmonicCd_def :
    harmonicCd = Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (1 : ℝ) else 0 := rfl

/-- Entrywise evaluation of `harmonicCd`. -/
@[simp, grind =]
theorem harmonicCd_apply (i : Fin 1) (j : Fin 2) :
    harmonicCd i j = if j = 0 then 1 else 0 := rfl

/-- Initial state `![a cos Φ, -a sin Φ]` of the harmonic disturbance of amplitude `a` and phase
`Φ` (Section 4, line 1028). -/
noncomputable def harmonicW0 (a Φ : ℝ) : Fin 2 → ℝ :=
  ![a * Real.cos Φ, -a * Real.sin Φ]

/-- Definitional unfolding of `harmonicW0`. -/
theorem harmonicW0_def (a Φ : ℝ) :
    harmonicW0 a Φ = ![a * Real.cos Φ, -a * Real.sin Φ] := rfl

private lemma harmonicAd_mulVec_angle (θ a α : ℝ) :
    harmonicAd θ *ᵥ ![a * Real.cos α, -a * Real.sin α] =
      ![a * Real.cos (α + θ), -a * Real.sin (α + θ)] := by
  ext i
  fin_cases i
  · change (harmonicAd θ *ᵥ ![a * Real.cos α, -a * Real.sin α]) 0 = a * Real.cos (α + θ)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, harmonicAd,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.cos_add]
    ring
  · change (harmonicAd θ *ᵥ ![a * Real.cos α, -a * Real.sin α]) 1 = -a * Real.sin (α + θ)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, harmonicAd,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.sin_add]
    ring

/-- Closed-form harmonic state rollout `w_k = ![a cos(k θ + Φ), -a sin(k θ + Φ)]`. -/
theorem autonomousState_harmonic (θ a Φ : ℝ) (k : ℕ) :
    autonomousState (harmonicAd θ) (harmonicW0 a Φ) k =
      ![a * Real.cos ((k : ℝ) * θ + Φ), -a * Real.sin ((k : ℝ) * θ + Φ)] := by
  induction k with
  | zero =>
    simp [harmonicW0]
  | succ k ih =>
    rw [autonomousState_succ, ih, harmonicAd_mulVec_angle]
    have hang : (k : ℝ) * θ + Φ + θ = ((k + 1 : ℕ) : ℝ) * θ + Φ := by push_cast; ring
    rw [hang]

/-- Closed-form harmonic output `v_k(0) = a cos(k θ + Φ)`. -/
theorem autonomousOutput_harmonic (θ a Φ : ℝ) (k : ℕ) :
    autonomousOutput (harmonicAd θ) harmonicCd (harmonicW0 a Φ) k 0 =
      a * Real.cos ((k : ℝ) * θ + Φ) := by
  rw [autonomousOutput_def]
  simp [autonomousState_harmonic, Matrix.mulVec, dotProduct]

/-- Whenever `Real.sin θ ≠ 0`, the 2-state harmonic generator `(harmonicAd θ, harmonicCd)` is
observable. -/
theorem isObservable_harmonic {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    Matrix.IsObservable (harmonicAd θ) harmonicCd := by
  rw [Matrix.isObservable_iff_forall_eq_zero]
  intro v hv
  have hv0 : v 0 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun (hv 0) 0
  have hv1_raw : Real.cos θ * v 0 + Real.sin θ * v 1 = 0 := by
    simpa [harmonicAd, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      congrFun (hv 1) 0
  rw [hv0, mul_zero, zero_add] at hv1_raw
  have hv1 : v 1 = 0 := (mul_eq_zero.mp hv1_raw).resolve_left hsin
  ext i
  fin_cases i <;> assumption

/-- Whenever `Real.sin θ ≠ 0`, the minimal behavioral order of `(harmonicAd θ, harmonicCd)` equals
`2`. -/
theorem minimalOrder_harmonic {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    Matrix.minimalOrder (harmonicAd θ) harmonicCd = 2 := by
  simpa using (Matrix.minimalOrder_eq_card_iff_isObservable (harmonicAd θ) harmonicCd).mpr
    (isObservable_harmonic hsin)

/-- Whenever `Real.sin θ ≠ 0`, the system lag of `(harmonicAd θ, harmonicCd)` equals `2`. -/
theorem systemLag_harmonic {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    Matrix.systemLag (harmonicAd θ) harmonicCd = 2 := by
  have hle2 : Matrix.systemLag (harmonicAd θ) harmonicCd ≤ 2 := by
    simpa using Matrix.systemLag_le_card (harmonicAd θ) harmonicCd
  have hgt1 : ¬ Matrix.systemLag (harmonicAd θ) harmonicCd ≤ 1 := fun h1 ↦ by
    have heq :=
      (Matrix.rank_observabilityMatrixUpTo_eq_minimalOrder_iff (harmonicAd θ) harmonicCd 1).mpr h1
    have hle1 : (Matrix.observabilityMatrixUpTo (harmonicAd θ) harmonicCd 1).rank ≤ 1 := by
      simpa using (Matrix.observabilityMatrixUpTo (harmonicAd θ) harmonicCd 1).rank_le_card_height
    rw [minimalOrder_harmonic hsin] at heq
    omega
  omega

/-! #### 1.4 Time-varying-amplitude linear disturbance (`\tilde{C}_d(t) = α t C_d`, Section 5.1) -/

/-- Upper block-Jordan lifted state-transition matrix `[[A_d, A_d], [0, A_d]]` on `n_d ⊕ n_d`
realizing linearly growing amplitude modulation of an autonomous generator `(A_d, C_d)`. -/
def jordanLiftAd {R n_d : Type*} [Zero R] (A_d : Matrix n_d n_d R) :
    Matrix (n_d ⊕ n_d) (n_d ⊕ n_d) R :=
  Matrix.fromBlocks A_d A_d 0 A_d

/-- Definitional unfolding of `jordanLiftAd`. -/
theorem jordanLiftAd_def {R n_d : Type*} [Zero R] (A_d : Matrix n_d n_d R) :
    jordanLiftAd A_d = Matrix.fromBlocks A_d A_d 0 A_d := rfl

/-- Lifted output matrix `[C_d, 0]` extracting the modulated top block of `jordanLiftAd`. -/
def jordanLiftCd {R m n_d : Type*} [Zero R] (C_d : Matrix m n_d R) :
    Matrix m (n_d ⊕ n_d) R :=
  Matrix.of fun i ↦ Sum.elim (fun j ↦ C_d i j) (fun _ ↦ 0)

/-- Definitional unfolding of `jordanLiftCd`. -/
theorem jordanLiftCd_def {R m n_d : Type*} [Zero R] (C_d : Matrix m n_d R) :
    jordanLiftCd C_d = Matrix.of fun i ↦ Sum.elim (fun j ↦ C_d i j) (fun _ ↦ 0) := rfl

/-- Block matrix–vector product of `jordanLiftCd` on `Sum.elim x y`. -/
@[simp]
theorem jordanLiftCd_mulVec {R m n_d : Type*} [CommRing R] [Fintype n_d]
    (C_d : Matrix m n_d R) (x y : n_d → R) :
    jordanLiftCd C_d *ᵥ Sum.elim x y = C_d *ᵥ x := by
  ext i
  simp [jordanLiftCd, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- Exact matrix-power formula `(jordanLiftAd A_d)^k = [[A_d^k, k A_d^k], [0, A_d^k]]`. -/
theorem jordanLiftAd_pow {R n_d : Type*} [CommRing R] [Fintype n_d] [DecidableEq n_d]
    (A_d : Matrix n_d n_d R) (k : ℕ) :
    (jordanLiftAd A_d) ^ k =
      Matrix.fromBlocks (A_d ^ k) ((k : R) • (A_d ^ k)) 0 (A_d ^ k) := by
  induction k with
  | zero =>
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ, ih, jordanLiftAd, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add, ← pow_succ,
      Algebra.smul_mul_assoc, Nat.cast_add, Nat.cast_one, add_smul, one_smul, smul_zero]
    rw [add_comm (A_d ^ (k + 1))]

/-- From initial state `Sum.elim 0 (α • w₀)`, the autonomous LTI pair
`(jordanLiftAd A_d, jordanLiftCd C_d)` generates the linearly growing amplitude output
`((k : R) * α) • C_d A_d^k w₀`. -/
theorem autonomousOutput_jordanLift {R m n_d : Type*} [CommRing R] [Fintype n_d] [DecidableEq n_d]
    (A_d : Matrix n_d n_d R) (C_d : Matrix m n_d R) (α : R) (w₀ : n_d → R) (k : ℕ) :
    autonomousOutput (jordanLiftAd A_d) (jordanLiftCd C_d) (Sum.elim 0 (α • w₀)) k =
      ((k : R) * α) • autonomousOutput A_d C_d w₀ k := by
  rw [autonomousOutput_def, autonomousOutput_def]
  dsimp only
  rw [autonomousState_def, autonomousState_def, jordanLiftAd_pow, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_zero, zero_add,
    Matrix.smul_mulVec, Matrix.mulVec_smul, jordanLiftCd_mulVec, smul_smul, mul_comm α (k : R)]

/-- Specialization at `α = 1 / 100` over `ℝ`, realizing the Section 5.1 time-varying-amplitude
disturbance `C_tilde_d(k) = (k / 100) C_d` as a genuine `2 |n_d|`-state autonomous LTI output. -/
theorem autonomousOutput_jordanLift_div_hundred {m n_d : Type*} [Fintype n_d] [DecidableEq n_d]
    (A_d : Matrix n_d n_d ℝ) (C_d : Matrix m n_d ℝ) (w₀ : n_d → ℝ) (k : ℕ) :
    autonomousOutput (jordanLiftAd A_d) (jordanLiftCd C_d) (Sum.elim 0 ((1 / 100 : ℝ) • w₀)) k =
      ((k : ℝ) / 100) • (C_d *ᵥ ((A_d ^ k) *ᵥ w₀)) := by
  rw [autonomousOutput_jordanLift, autonomousOutput_def]
  dsimp only
  rw [autonomousState_def]
  simp [div_eq_mul_inv]

end CanonicalDisturbances

/-! ### 2. Markovsky–Dörfler identifiability and Proposition 1 -/

section PropositionOne

variable {n_d m p : Type*} [Fintype n_d] [DecidableEq n_d] [Fintype p]

/-- **Markovsky–Dörfler Corollary 21 over `ℝ` (`L > l(B)`, lines 1032–1037).** For any LTI
trajectory `(u, y)` of length `T` and any window `L ≤ T` with `Matrix.systemLag A C < L`, the
order-`L` Hankel column span equals `Matrix.ltiBehavior A B C D L` iff the Hankel rank equals
`L * Fintype.card m + Matrix.minimalOrder A C`. -/
theorem markovsky_dorfler_real_lt_iff [Fintype m]
    {A : Matrix n_d n_d ℝ} {B : Matrix n_d m ℝ} {C : Matrix p n_d ℝ} {D : Matrix p m ℝ}
    {L T : ℕ} {u : Fin T → m → ℝ} {y : Fin T → p → ℝ}
    (hmem : (Matrix.stackTraj u, Matrix.stackTraj y) ∈ Matrix.ltiBehavior A B C D T)
    (hL : L ≤ T) (hlag : Matrix.systemLag A C < L) :
    (Matrix.ioHankelSpan L hL u y = Matrix.ltiBehavior A B C D L ↔
      (Matrix.ioHankelMatrix L hL u y).rank = L * Fintype.card m + Matrix.minimalOrder A C) ∧
    (Submodule.map (Matrix.signalSumStackEquiv ℝ L m p).toLinearMap
        (LinearMap.range (Matrix.hankelMatrix L hL (fun k ↦ Sum.elim (u k) (y k))).mulVecLin) =
      Matrix.ltiBehavior A B C D L ↔
      (Matrix.hankelMatrix L hL (fun k ↦ Sum.elim (u k) (y k))).rank =
        L * Fintype.card m + Matrix.minimalOrder A C) :=
  ⟨Matrix.markovsky_dorfler_io_iff hmem hL hlag.le,
    Matrix.markovsky_dorfler_sumElim_iff hmem hL hlag.le⟩

/-- **Markovsky–Dörfler Corollary 21 over `ℝ` (`L ≥ l(B)`).** Sharp threshold form at
`Matrix.systemLag A C ≤ L`. -/
theorem markovsky_dorfler_real_le_iff [Fintype m]
    {A : Matrix n_d n_d ℝ} {B : Matrix n_d m ℝ} {C : Matrix p n_d ℝ} {D : Matrix p m ℝ}
    {L T : ℕ} {u : Fin T → m → ℝ} {y : Fin T → p → ℝ}
    (hmem : (Matrix.stackTraj u, Matrix.stackTraj y) ∈ Matrix.ltiBehavior A B C D T)
    (hL : L ≤ T) (hlag : Matrix.systemLag A C ≤ L) :
    Matrix.ioHankelSpan L hL u y = Matrix.ltiBehavior A B C D L ↔
      (Matrix.ioHankelMatrix L hL u y).rank = L * Fintype.card m + Matrix.minimalOrder A C :=
  Matrix.markovsky_dorfler_io_iff hmem hL hlag

/-- **Proposition 1 existence (generalized to `l(B_d) ≤ T_ini + N`).** If `d_d` is a trajectory
of an autonomous LTI behavior
`(A_d, C_d)` with `Matrix.systemLag A_d C_d ≤ T_ini + N` and
`rank(H_{T_ini + N}(d_d)) = Matrix.minimalOrder A_d C_d`, then every admissible trajectory
`appendTraj d_ini d_predict` in `Matrix.autonomousBehavior A_d C_d (T_ini + N)` is represented by
some `g_d` satisfying `D_p g_d = d_ini` and `D_f g_d = d_predict`. -/
theorem auto_error_prediction_exists_of_lag_le
    {A_d : Matrix n_d n_d ℝ} {C_d : Matrix p n_d ℝ} {T_ini N T_d : ℕ}
    {d_d : Fin T_d → p → ℝ}
    (hd : Matrix.stackTraj d_d ∈ Matrix.autonomousBehavior A_d C_d T_d)
    (h : T_ini + N ≤ T_d)
    (hlag : Matrix.systemLag A_d C_d ≤ T_ini + N)
    (hrank : (Matrix.hankelMatrix (T_ini + N) h d_d).rank = Matrix.minimalOrder A_d C_d)
    (d_ini : Fin T_ini → p → ℝ) (d_predict : Fin N → p → ℝ)
    (hmem : Matrix.stackTraj (Matrix.appendTraj d_ini d_predict) ∈
      Matrix.autonomousBehavior A_d C_d (T_ini + N)) :
    ∃ g_d : Fin (T_d - (T_ini + N) + 1) → ℝ,
      Matrix.hankelPast T_ini N h d_d *ᵥ g_d = Matrix.stackTraj d_ini ∧
        Matrix.hankelFuture T_ini N h d_d *ᵥ g_d = Matrix.stackTraj d_predict := by
  have hspan : LinearMap.range (Matrix.hankelMatrix (T_ini + N) h d_d).mulVecLin =
      Matrix.autonomousBehavior A_d C_d (T_ini + N) :=
    (Matrix.markovsky_dorfler_autonomous_iff hd h hlag).mpr hrank
  rw [← hspan, LinearMap.mem_range] at hmem
  obtain ⟨g_d, hg_d⟩ := hmem
  rw [Matrix.mulVecLin_apply, Matrix.hankelMatrix_mulVec_eq_stackTraj_appendTraj_iff] at hg_d
  exact ⟨g_d, hg_d⟩

/-- **Proposition 1 existence (`\label{prop:auto_error_prediction}`, lines 1038–1067).** Exact
compiled-source hypothesis form under `Matrix.systemLag A_d C_d < T_ini + N` and
`rank(H_{T_ini + N}(d_d)) = Matrix.minimalOrder A_d C_d`. -/
theorem auto_error_prediction_exists
    {A_d : Matrix n_d n_d ℝ} {C_d : Matrix p n_d ℝ} {T_ini N T_d : ℕ}
    {d_d : Fin T_d → p → ℝ}
    (hd : Matrix.stackTraj d_d ∈ Matrix.autonomousBehavior A_d C_d T_d)
    (h : T_ini + N ≤ T_d)
    (hlag : Matrix.systemLag A_d C_d < T_ini + N)
    (hrank : (Matrix.hankelMatrix (T_ini + N) h d_d).rank = Matrix.minimalOrder A_d C_d)
    (d_ini : Fin T_ini → p → ℝ) (d_predict : Fin N → p → ℝ)
    (hmem : Matrix.stackTraj (Matrix.appendTraj d_ini d_predict) ∈
      Matrix.autonomousBehavior A_d C_d (T_ini + N)) :
    ∃ g_d : Fin (T_d - (T_ini + N) + 1) → ℝ,
      Matrix.hankelPast T_ini N h d_d *ᵥ g_d = Matrix.stackTraj d_ini ∧
        Matrix.hankelFuture T_ini N h d_d *ᵥ g_d = Matrix.stackTraj d_predict :=
  auto_error_prediction_exists_of_lag_le hd h hlag.le hrank d_ini d_predict hmem

/-- **Repaired Proposition 1 future-continuation uniqueness (`\label{prop:auto_error_prediction}`,
line 1068).** Whenever `Matrix.systemLag A_d C_d ≤ T_ini`, any solution `g_d` to
`D_p g_d = stackTraj d_ini` uniquely determines `D_f g_d = stackTraj d_predict` for every
trajectory `appendTraj d_ini d_predict` in `Matrix.autonomousBehavior A_d C_d (T_ini + N)`. -/
theorem auto_error_prediction_unique_continuation
    {A_d : Matrix n_d n_d ℝ} {C_d : Matrix p n_d ℝ} {T_ini N T_d : ℕ}
    {d_d : Fin T_d → p → ℝ}
    (hd : Matrix.stackTraj d_d ∈ Matrix.autonomousBehavior A_d C_d T_d)
    (h : T_ini + N ≤ T_d)
    (hlag_ini : Matrix.systemLag A_d C_d ≤ T_ini)
    {d_ini : Fin T_ini → p → ℝ} {d_predict : Fin N → p → ℝ}
    (hmem : Matrix.stackTraj (Matrix.appendTraj d_ini d_predict) ∈
      Matrix.autonomousBehavior A_d C_d (T_ini + N))
    {g_d : Fin (T_d - (T_ini + N) + 1) → ℝ}
    (hDp : Matrix.hankelPast T_ini N h d_d *ᵥ g_d = Matrix.stackTraj d_ini) :
    Matrix.hankelFuture T_ini N h d_d *ᵥ g_d = Matrix.stackTraj d_predict := by
  let d_g : Fin N → p → ℝ := fun k a ↦ (Matrix.hankelFuture T_ini N h d_d *ᵥ g_d) (k, a)
  have hd_g : Matrix.stackTraj d_g = Matrix.hankelFuture T_ini N h d_d *ᵥ g_d := by
    ext ⟨k, a⟩
    rw [Matrix.stackTraj_apply]
  have hfull : Matrix.hankelMatrix (T_ini + N) h d_d *ᵥ g_d =
      Matrix.stackTraj (Matrix.appendTraj d_ini d_g) :=
    (Matrix.hankelMatrix_mulVec_eq_stackTraj_appendTraj_iff h d_d g_d d_ini d_g).mpr
      ⟨hDp, hd_g.symm⟩
  have hmem_g : Matrix.stackTraj (Matrix.appendTraj d_ini d_g) ∈
      Matrix.autonomousBehavior A_d C_d (T_ini + N) :=
    Matrix.range_hankelMatrix_le_autonomousBehavior hd h ⟨g_d, hfull⟩
  have heq : d_g = d_predict := Matrix.eq_future_autonomous_of_systemLag_le hlag_ini hmem_g hmem
  rw [← hd_g, heq]

/-- **Sharp `iff` characterization of Proposition 1's future-continuation claim.** Under
`Matrix.systemLag A_d C_d ≤ T_ini + N` and `rank(H_{T_ini + N}(d_d)) = Matrix.minimalOrder A_d
C_d`, solving `D_p g_d = stackTraj d_ini` uniquely recovers `D_f g_d = stackTraj d_predict` for all
admissible trajectories if and only if `Matrix.systemLag A_d C_d ≤ T_ini`. -/
theorem auto_error_prediction_unique_continuation_iff
    {A_d : Matrix n_d n_d ℝ} {C_d : Matrix p n_d ℝ} {T_ini N T_d : ℕ}
    {d_d : Fin T_d → p → ℝ}
    (hd : Matrix.stackTraj d_d ∈ Matrix.autonomousBehavior A_d C_d T_d)
    (h : T_ini + N ≤ T_d)
    (hlag : Matrix.systemLag A_d C_d ≤ T_ini + N)
    (hrank : (Matrix.hankelMatrix (T_ini + N) h d_d).rank = Matrix.minimalOrder A_d C_d) :
    (∀ (d_ini : Fin T_ini → p → ℝ) (d_predict : Fin N → p → ℝ),
      Matrix.stackTraj (Matrix.appendTraj d_ini d_predict) ∈
        Matrix.autonomousBehavior A_d C_d (T_ini + N) →
      ∀ g_d : Fin (T_d - (T_ini + N) + 1) → ℝ,
        Matrix.hankelPast T_ini N h d_d *ᵥ g_d = Matrix.stackTraj d_ini →
          Matrix.hankelFuture T_ini N h d_d *ᵥ g_d = Matrix.stackTraj d_predict) ↔
      Matrix.systemLag A_d C_d ≤ T_ini := by
  refine ⟨fun huniq ↦ ?_, fun hlag_ini _ _ hmem _ hDp ↦
    auto_error_prediction_unique_continuation hd h hlag_ini hmem hDp⟩
  by_contra hlt
  have hker_ne : LinearMap.ker (Matrix.observabilityMatrixUpTo A_d C_d T_ini).mulVecLin ≠
      Matrix.unobservableSubmodule A_d C_d := fun heq ↦
    hlt ((Matrix.ker_observabilityMatrixUpTo_eq_unobservableSubmodule_iff A_d C_d T_ini).mp heq)
  have hle_unobs : Matrix.unobservableSubmodule A_d C_d ≤
      LinearMap.ker (Matrix.observabilityMatrixUpTo A_d C_d T_ini).mulVecLin := by
    intro x hx
    rw [Matrix.mem_unobservableSubmodule_iff] at hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext ⟨k, a⟩
    rw [Matrix.observabilityMatrixUpTo_mulVec_apply, hx k, Pi.zero_apply, Pi.zero_apply]
  have hnot_le : ¬ (LinearMap.ker (Matrix.observabilityMatrixUpTo A_d C_d T_ini).mulVecLin ≤
      Matrix.unobservableSubmodule A_d C_d) :=
    fun hle ↦ hker_ne (le_antisymm hle hle_unobs)
  rw [IsConcreteLE.not_le_iff_exists] at hnot_le
  obtain ⟨δ, hδ_ker, hδ_not_unobs⟩ := hnot_le
  have hker_tot : LinearMap.ker (Matrix.observabilityMatrixUpTo A_d C_d (T_ini + N)).mulVecLin =
      Matrix.unobservableSubmodule A_d C_d :=
    (Matrix.ker_observabilityMatrixUpTo_eq_unobservableSubmodule_iff A_d C_d (T_ini + N)).mpr hlag
  have hδ_tot_ne : Matrix.observabilityMatrixUpTo A_d C_d (T_ini + N) *ᵥ δ ≠ 0 := by
    intro hz
    exact hδ_not_unobs (hker_tot ▸ hz)
  let d_full : Fin (T_ini + N) → p → ℝ :=
    fun k a ↦ (Matrix.observabilityMatrixUpTo A_d C_d (T_ini + N) *ᵥ δ) (k, a)
  let d_2 : Fin N → p → ℝ := fun j ↦ d_full (Fin.natAdd T_ini j)
  have happ : Matrix.appendTraj (0 : Fin T_ini → p → ℝ) d_2 = d_full := by
    ext k a
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · rw [Matrix.appendTraj_castAdd, Pi.zero_apply, Pi.zero_apply]
      have hi0 : (Matrix.observabilityMatrixUpTo A_d C_d T_ini *ᵥ δ) (i, a) = 0 :=
        congrFun hδ_ker (i, a)
      dsimp [d_full]
      rw [Matrix.observabilityMatrixUpTo_mulVec_apply]
      rw [Matrix.observabilityMatrixUpTo_mulVec_apply] at hi0
      exact hi0.symm
    · rw [Matrix.appendTraj_natAdd]
  have hstack_eq : Matrix.stackTraj (Matrix.appendTraj (0 : Fin T_ini → p → ℝ) d_2) =
      Matrix.observabilityMatrixUpTo A_d C_d (T_ini + N) *ᵥ δ := by
    rw [happ]
    ext ⟨k, a⟩
    rw [Matrix.stackTraj_apply]
  have hmem_δ : Matrix.stackTraj (Matrix.appendTraj (0 : Fin T_ini → p → ℝ) d_2) ∈
      Matrix.autonomousBehavior A_d C_d (T_ini + N) :=
    Matrix.mem_autonomousBehavior_iff.mpr ⟨δ, hstack_eq.symm⟩
  obtain ⟨g_d, hDp, hDf⟩ := auto_error_prediction_exists_of_lag_le hd h hlag hrank 0 d_2 hmem_δ
  have hmem_zero :
      Matrix.stackTraj (Matrix.appendTraj (0 : Fin T_ini → p → ℝ) (0 : Fin N → p → ℝ)) ∈
        Matrix.autonomousBehavior A_d C_d (T_ini + N) := by
    have hz : Matrix.stackTraj (Matrix.appendTraj (0 : Fin T_ini → p → ℝ) (0 : Fin N → p → ℝ)) =
        0 := by
      ext ⟨k, a⟩
      refine Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) k
    rw [hz]
    exact Submodule.zero_mem _
  have hDf_zero := huniq 0 0 hmem_zero g_d hDp
  rw [hDf] at hDf_zero
  have hd2_zero : d_2 = 0 := Matrix.stackTraj_injective hDf_zero
  rw [hd2_zero] at hstack_eq
  have hz : Matrix.stackTraj (Matrix.appendTraj (0 : Fin T_ini → p → ℝ) (0 : Fin N → p → ℝ)) =
      0 := by
    ext ⟨k, a⟩
    refine Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) k
  exact hδ_tot_ne (hz ▸ hstack_eq).symm

/-- **Algorithm 3 error-buffer sample-length bound (`\label{alg: MFDOOM}`, line 1104).** Whenever
`(hankelMatrix (T_ini + N) h d_d).rank = Matrix.minimalOrder A_d C_d` and
`1 ≤ T_ini + N + Matrix.minimalOrder A_d C_d`, the collected error-buffer length satisfies
`T_ini + N + Matrix.minimalOrder A_d C_d - 1 ≤ T_d`. -/
theorem error_hankel_sample_length_bound
    {A_d : Matrix n_d n_d ℝ} {C_d : Matrix p n_d ℝ} {T_ini N T_d : ℕ}
    {d_d : Fin T_d → p → ℝ} (h : T_ini + N ≤ T_d)
    (hpos : 1 ≤ T_ini + N + Matrix.minimalOrder A_d C_d)
    (hrank : (Matrix.hankelMatrix (T_ini + N) h d_d).rank = Matrix.minimalOrder A_d C_d) :
    T_ini + N + Matrix.minimalOrder A_d C_d - 1 ≤ T_d := by
  have hwidth := (Matrix.hankelMatrix (T_ini + N) h d_d).rank_le_card_width
  rw [Fintype.card_fin, hrank] at hwidth
  omega

end PropositionOne

end Papers.arxiv_2607_07082
