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

public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Topology.Algebra.Order.Field
public import Papers.arxiv_2607_07082.ErrorPrediction
public import Papers.arxiv_2607_07082.PredictiveControl

/-!
# Model-Free Disturbance Observer with Online Modification (`arXiv:2607.07082v1`)

This module formalizes Sections 4.1–4.3 (`\label{MFDOOM}`, Convergence, and Benefits) of Nadav
Barak and Christian Grussler,
*Model-Free Disturbance Observer with Online Modification: Listening to MFDOOM*
(`arXiv:2607.07082v1`, `ifacconf_short.tex`, lines 1079–1155),
under standard Lean axioms:

1. **MFDOOM optimization problem**:
   - Prediction-error Hankel feasibility `IsErrorHankelFeasible`, joint MFDOOM feasibility
     `IsMFDOOMFeasible`, and regularized objective `mfdoomCost` with PSD nonnegativity.
2. **Nominal reversion at `Γ = 0` and Algorithm 3 initialization**:
   - Objective decoupling `mfdoomCost_zero_gain`, separable optimality equivalence
     `mfdoom_zero_gain_separable_opt_iff`, and Algorithm 3 zero-matrix initialization equivalence
     with regularized DeePC `mfdoom_zero_init_opt_iff_deepc_opt`.
3. **Exact disturbance compensation at `Γ = 1` and disturbed-plant MPC equivalence (Section 4.2)**:
   - Exact cancellation of prediction error along any zero-slack MFDOOM-feasible tuple
     (`mfdoom_corrected_output_eq_disturbed_output`) and exact optimality equivalence between
     unregularized zero-slack MFDOOM at `Γ = 1` and oracle MPC on the true disturbed augmented
     plant (`unregularized_mfdoom_eq_disturbed_mpc`).
4. **Online Algorithms 3 & 4**:
   - Measured prediction error `actualPredictionError` (and its exact autonomous-difference formula
     `actualPredictionError_eq_autonomousOutput_diff`), threshold gate `withinNoiseThreshold`,
     initial buffer collection `mfdoomErrorBufferAppend`, sliding error-buffer update
     `mfdoomErrorBufferStep` with autonomous-behavior invariance
     `mfdoomErrorBufferStep_mem_autonomousBehavior`, estimation mismatch `errorEstimationMismatch`,
     and adaptive gain `adaptiveGain` (`Γ = 1 / (1 + K_Γ e_d^2)`) with positivity, unit upper
     bound, exactness at `e_d = 0`, strict monotonicity on `[0, ∞)`, and decay `Γ → 0` as
     `e_d → ∞`.

## Main declarations

- `Papers.arxiv_2607_07082.IsErrorHankelFeasible`, `Papers.arxiv_2607_07082.IsMFDOOMFeasible`,
  `Papers.arxiv_2607_07082.mfdoomCost`, `Papers.arxiv_2607_07082.mfdoomCost_nonneg`.
- `Papers.arxiv_2607_07082.mfdoomCost_zero_gain`,
  `Papers.arxiv_2607_07082.mfdoom_zero_gain_separable_opt_iff`,
  `Papers.arxiv_2607_07082.mfdoom_zero_init_opt_iff_deepc_opt`.
- `Papers.arxiv_2607_07082.mfdoom_corrected_output_eq_disturbed_output`,
  `Papers.arxiv_2607_07082.unregularized_mfdoom_eq_disturbed_mpc`.
- `Papers.arxiv_2607_07082.actualPredictionError`,
  `Papers.arxiv_2607_07082.actualPredictionError_eq_autonomousOutput_diff`,
  `Papers.arxiv_2607_07082.withinNoiseThreshold`,
  `Papers.arxiv_2607_07082.mfdoomErrorBufferAppend`,
  `Papers.arxiv_2607_07082.mfdoomErrorBufferStep`,
  `Papers.arxiv_2607_07082.mfdoomErrorBufferStep_mem_autonomousBehavior`,
  `Papers.arxiv_2607_07082.errorEstimationMismatch`, `Papers.arxiv_2607_07082.adaptiveGain`,
  `Papers.arxiv_2607_07082.adaptiveGain_pos`, `Papers.arxiv_2607_07082.adaptiveGain_le_one`,
  `Papers.arxiv_2607_07082.adaptiveGain_zero_error`,
  `Papers.arxiv_2607_07082.adaptiveGain_strictAntiOn`,
  `Papers.arxiv_2607_07082.tendsto_adaptiveGain_atTop_zero`.

## Source correspondence

- `ifacconf_short.tex` (`arXiv:2607.07082v1`):
  - `\label{MFDOOM}` (lines 1080–1099): `IsErrorHankelFeasible`, `IsMFDOOMFeasible`, `mfdoomCost`,
    `mfdoomCost_zero_gain`, `mfdoom_zero_gain_separable_opt_iff`.
  - `\label{alg: MFDOOM}` (lines 1100–1128): `mfdoom_zero_init_opt_iff_deepc_opt`,
    `actualPredictionError`, `actualPredictionError_eq_autonomousOutput_diff`,
    `withinNoiseThreshold`, `mfdoomErrorBufferAppend`, `mfdoomErrorBufferStep`,
    `mfdoomErrorBufferStep_mem_autonomousBehavior`.
  - `\label{alg: Adaptive MFDOOM}` (lines 1130–1147): `errorEstimationMismatch`, `adaptiveGain`,
    `adaptiveGain_pos`, `adaptiveGain_le_one`, `adaptiveGain_zero_error`,
    `adaptiveGain_eq_one_iff`, `adaptiveGain_strictAntiOn`, `tendsto_adaptiveGain_atTop_zero`.
  - Section 4.2 Convergence (lines 1149–1151): `mfdoom_corrected_output_eq_disturbed_output`,
    `unregularized_mfdoom_eq_disturbed_mpc`.

## Formalization Notes

Exact future prediction-error continuation in `mfdoom_corrected_output_eq_disturbed_output` and
`unregularized_mfdoom_eq_disturbed_mpc` includes the explicit past-window lag hypothesis
`Matrix.systemLag (diffA A B C_d A_d) (diffC C D C_d) ≤ T_ini_d` identified in
`auto_error_prediction_unique_continuation_iff`; see `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2607_07082

open PaperLib
open scoped Matrix

/-! ### 1. MFDOOM optimization problem -/

section OptimizationProblem

/-- Feasibility predicate for the prediction-error observer constraint `[D_p; D_f] g_d =
[d_ini; d]` in `\label{MFDOOM}`. -/
def IsErrorHankelFeasible {T_ini_d N : ℕ} {p col_d : Type*} [Fintype col_d]
    (D_p : Matrix (Fin T_ini_d × p) col_d ℝ) (D_f : Matrix (Fin N × p) col_d ℝ)
    (d_ini : Fin T_ini_d → p → ℝ) (g_d : col_d → ℝ) (d : Fin N → p → ℝ) : Prop :=
  D_p *ᵥ g_d = Matrix.stackTraj d_ini ∧ D_f *ᵥ g_d = Matrix.stackTraj d

/-- Definitional proposition for `IsErrorHankelFeasible`. -/
theorem isErrorHankelFeasible_def {T_ini_d N : ℕ} {p col_d : Type*} [Fintype col_d]
    (D_p : Matrix (Fin T_ini_d × p) col_d ℝ) (D_f : Matrix (Fin N × p) col_d ℝ)
    (d_ini : Fin T_ini_d → p → ℝ) (g_d : col_d → ℝ) (d : Fin N → p → ℝ) :
    IsErrorHankelFeasible D_p D_f d_ini g_d d =
      (D_p *ᵥ g_d = Matrix.stackTraj d_ini ∧ D_f *ᵥ g_d = Matrix.stackTraj d) := rfl

/-- Characterization of `IsErrorHankelFeasible`. -/
@[simp, grind =]
theorem isErrorHankelFeasible_iff {T_ini_d N : ℕ} {p col_d : Type*} [Fintype col_d]
    (D_p : Matrix (Fin T_ini_d × p) col_d ℝ) (D_f : Matrix (Fin N × p) col_d ℝ)
    (d_ini : Fin T_ini_d → p → ℝ) (g_d : col_d → ℝ) (d : Fin N → p → ℝ) :
    IsErrorHankelFeasible D_p D_f d_ini g_d d ↔
      D_p *ᵥ g_d = Matrix.stackTraj d_ini ∧ D_f *ᵥ g_d = Matrix.stackTraj d := Iff.rfl

/-- Joint feasibility predicate for the MFDOOM optimization problem. -/
def IsMFDOOMFeasible {T_ini N T T_ini_d : ℕ} {m p col_d : Type*} [Fintype col_d]
    (h : T_ini + N ≤ T)
    (u_d : Fin T → m → ℝ) (y_d : Fin T → p → ℝ)
    (u_ini : Fin T_ini → m → ℝ) (y_ini : Fin T_ini → p → ℝ)
    (D_p : Matrix (Fin T_ini_d × p) col_d ℝ) (D_f : Matrix (Fin N × p) col_d ℝ)
    (d_ini : Fin T_ini_d → p → ℝ)
    (g : Fin (T - (T_ini + N) + 1) → ℝ) (u : Fin N → m → ℝ) (y : Fin N → p → ℝ)
    (σ_y : (Fin T_ini × p) → ℝ) (d : Fin N → p → ℝ) (g_d : col_d → ℝ) : Prop :=
  IsDeePCFeasible h u_d y_d u_ini y_ini g u y σ_y ∧
    IsErrorHankelFeasible D_p D_f d_ini g_d d

/-- Definitional proposition for `IsMFDOOMFeasible`. -/
theorem isMFDOOMFeasible_def {T_ini N T T_ini_d : ℕ} {m p col_d : Type*} [Fintype col_d]
    (h : T_ini + N ≤ T)
    (u_d : Fin T → m → ℝ) (y_d : Fin T → p → ℝ)
    (u_ini : Fin T_ini → m → ℝ) (y_ini : Fin T_ini → p → ℝ)
    (D_p : Matrix (Fin T_ini_d × p) col_d ℝ) (D_f : Matrix (Fin N × p) col_d ℝ)
    (d_ini : Fin T_ini_d → p → ℝ)
    (g : Fin (T - (T_ini + N) + 1) → ℝ) (u : Fin N → m → ℝ) (y : Fin N → p → ℝ)
    (σ_y : (Fin T_ini × p) → ℝ) (d : Fin N → p → ℝ) (g_d : col_d → ℝ) :
    IsMFDOOMFeasible h u_d y_d u_ini y_ini D_p D_f d_ini g u y σ_y d g_d =
      (IsDeePCFeasible h u_d y_d u_ini y_ini g u y σ_y ∧
        IsErrorHankelFeasible D_p D_f d_ini g_d d) := rfl

/-- Characterization of `IsMFDOOMFeasible`. -/
@[simp, grind =]
theorem isMFDOOMFeasible_iff {T_ini N T T_ini_d : ℕ} {m p col_d : Type*} [Fintype col_d]
    (h : T_ini + N ≤ T)
    (u_d : Fin T → m → ℝ) (y_d : Fin T → p → ℝ)
    (u_ini : Fin T_ini → m → ℝ) (y_ini : Fin T_ini → p → ℝ)
    (D_p : Matrix (Fin T_ini_d × p) col_d ℝ) (D_f : Matrix (Fin N × p) col_d ℝ)
    (d_ini : Fin T_ini_d → p → ℝ)
    (g : Fin (T - (T_ini + N) + 1) → ℝ) (u : Fin N → m → ℝ) (y : Fin N → p → ℝ)
    (σ_y : (Fin T_ini × p) → ℝ) (d : Fin N → p → ℝ) (g_d : col_d → ℝ) :
    IsMFDOOMFeasible h u_d y_d u_ini y_ini D_p D_f d_ini g u y σ_y d g_d ↔
      IsDeePCFeasible h u_d y_d u_ini y_ini g u y σ_y ∧
        IsErrorHankelFeasible D_p D_f d_ini g_d d := Iff.rfl

/-- MFDOOM objective (`\label{MFDOOM}`, lines 1084–1088):
`J_{QR}(y - Γ • d, u, r) + K_g ‖g‖₂ + k_σ ‖σ_y‖₂ + k_{g_d} ‖g_d‖₂`. -/
noncomputable def mfdoomCost {T_ini N T : ℕ} {m p col_d : Type*}
    [Fintype m] [Fintype p] [Fintype col_d]
    (Q : Matrix p p ℝ) (R : Matrix m m ℝ) (K_g k_σ k_gd Γ : ℝ) (r : Fin N → p → ℝ)
    (g : Fin (T - (T_ini + N) + 1) → ℝ) (u : Fin N → m → ℝ) (y : Fin N → p → ℝ)
    (σ_y : (Fin T_ini × p) → ℝ) (d : Fin N → p → ℝ) (g_d : col_d → ℝ) : ℝ :=
  trackingCost Q R (y - Γ • d) u r +
    K_g * ‖WithLp.toLp 2 g‖ + k_σ * ‖WithLp.toLp 2 σ_y‖ + k_gd * ‖WithLp.toLp 2 g_d‖

/-- Definitional unfolding of `mfdoomCost`. -/
theorem mfdoomCost_def {T_ini N T : ℕ} {m p col_d : Type*}
    [Fintype m] [Fintype p] [Fintype col_d]
    (Q : Matrix p p ℝ) (R : Matrix m m ℝ) (K_g k_σ k_gd Γ : ℝ) (r : Fin N → p → ℝ)
    (g : Fin (T - (T_ini + N) + 1) → ℝ) (u : Fin N → m → ℝ) (y : Fin N → p → ℝ)
    (σ_y : (Fin T_ini × p) → ℝ) (d : Fin N → p → ℝ) (g_d : col_d → ℝ) :
    mfdoomCost Q R K_g k_σ k_gd Γ r g u y σ_y d g_d =
      trackingCost Q R (y - Γ • d) u r +
        K_g * ‖WithLp.toLp 2 g‖ + k_σ * ‖WithLp.toLp 2 σ_y‖ + k_gd * ‖WithLp.toLp 2 g_d‖ := rfl

/-- When `Q, R` are positive semidefinite and `0 ≤ K_g, k_σ, k_gd`, `mfdoomCost` is nonnegative. -/
theorem mfdoomCost_nonneg {T_ini N T : ℕ} {m p col_d : Type*}
    [Fintype m] [Fintype p] [Fintype col_d]
    {Q : Matrix p p ℝ} {R : Matrix m m ℝ} {K_g k_σ k_gd : ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (hKg : 0 ≤ K_g) (hkσ : 0 ≤ k_σ) (hkgd : 0 ≤ k_gd) (Γ : ℝ)
    (r : Fin N → p → ℝ) (g : Fin (T - (T_ini + N) + 1) → ℝ)
    (u : Fin N → m → ℝ) (y : Fin N → p → ℝ) (σ_y : (Fin T_ini × p) → ℝ)
    (d : Fin N → p → ℝ) (g_d : col_d → ℝ) :
    0 ≤ mfdoomCost Q R K_g k_σ k_gd Γ r g u y σ_y d g_d := by
  rw [mfdoomCost_def]
  exact add_nonneg
    (add_nonneg
      (add_nonneg (trackingCost_nonneg hQ hR (y - Γ • d) u r) (mul_nonneg hKg (norm_nonneg _)))
      (mul_nonneg hkσ (norm_nonneg _)))
    (mul_nonneg hkgd (norm_nonneg _))

/-- Unregularized unit-gain MFDOOM objective reduces to `trackingCost Q R (y - d) u r`. -/
@[simp]
theorem mfdoomCost_unregularized_one {T_ini N T : ℕ} {m p col_d : Type*}
    [Fintype m] [Fintype p] [Fintype col_d]
    (Q : Matrix p p ℝ) (R : Matrix m m ℝ) (r : Fin N → p → ℝ)
    (g : Fin (T - (T_ini + N) + 1) → ℝ) (u : Fin N → m → ℝ) (y : Fin N → p → ℝ)
    (σ_y : (Fin T_ini × p) → ℝ) (d : Fin N → p → ℝ) (g_d : col_d → ℝ) :
    mfdoomCost Q R 0 0 0 1 r g u y σ_y d g_d = trackingCost Q R (y - d) u r := by
  simp [mfdoomCost_def]

end OptimizationProblem

/-! ### 2. Nominal reversion at `Γ = 0` and Algorithm 3 initialization -/

section ZeroGainReversion

/-- At `Γ = 0`, `mfdoomCost` decouples into `deepcCost` plus `k_gd * ‖g_d‖₂` (Section 4.1, line
1098). -/
@[simp]
theorem mfdoomCost_zero_gain {T_ini N T : ℕ} {m p col_d : Type*}
    [Fintype m] [Fintype p] [Fintype col_d]
    (Q : Matrix p p ℝ) (R : Matrix m m ℝ) (K_g k_σ k_gd : ℝ) (r : Fin N → p → ℝ)
    (g : Fin (T - (T_ini + N) + 1) → ℝ) (u : Fin N → m → ℝ) (y : Fin N → p → ℝ)
    (σ_y : (Fin T_ini × p) → ℝ) (d : Fin N → p → ℝ) (g_d : col_d → ℝ) :
    mfdoomCost Q R K_g k_σ k_gd 0 r g u y σ_y d g_d =
      deepcCost Q R K_g k_σ r g u y σ_y + k_gd * ‖WithLp.toLp 2 g_d‖ := by
  simp [mfdoomCost_def, deepcCost_def]

/-- **Separable optimality equivalence at `Γ = 0`.** When `Γ = 0`, a joint point
`(g_opt, u_opt, y_opt, σ_opt, d_opt, gd_opt)` is feasible and optimal for MFDOOM if and only if
`(g_opt, u_opt, y_opt, σ_opt)` is feasible and optimal for regularized DeePC and `(d_opt, gd_opt)`
is feasible and optimal for `k_gd * ‖g_d‖₂` over `IsErrorHankelFeasible D_p D_f d_ini`. -/
theorem mfdoom_zero_gain_separable_opt_iff {T_ini N T T_ini_d : ℕ} {m p col_d : Type*}
    [Fintype m] [Fintype p] [Fintype col_d]
    (h : T_ini + N ≤ T)
    (u_d : Fin T → m → ℝ) (y_d : Fin T → p → ℝ)
    (u_ini : Fin T_ini → m → ℝ) (y_ini : Fin T_ini → p → ℝ)
    (D_p : Matrix (Fin T_ini_d × p) col_d ℝ) (D_f : Matrix (Fin N × p) col_d ℝ)
    (d_ini : Fin T_ini_d → p → ℝ)
    (Q : Matrix p p ℝ) (R : Matrix m m ℝ) (K_g k_σ k_gd : ℝ) (r : Fin N → p → ℝ)
    (g_opt : Fin (T - (T_ini + N) + 1) → ℝ) (u_opt : Fin N → m → ℝ) (y_opt : Fin N → p → ℝ)
    (σ_opt : (Fin T_ini × p) → ℝ) (d_opt : Fin N → p → ℝ) (gd_opt : col_d → ℝ) :
    (IsMFDOOMFeasible h u_d y_d u_ini y_ini D_p D_f d_ini g_opt u_opt y_opt σ_opt d_opt gd_opt ∧
      ∀ g u y σ_y d g_d,
        IsMFDOOMFeasible h u_d y_d u_ini y_ini D_p D_f d_ini g u y σ_y d g_d →
          mfdoomCost Q R K_g k_σ k_gd 0 r g_opt u_opt y_opt σ_opt d_opt gd_opt ≤
            mfdoomCost Q R K_g k_σ k_gd 0 r g u y σ_y d g_d) ↔
      (IsDeePCFeasible h u_d y_d u_ini y_ini g_opt u_opt y_opt σ_opt ∧
        ∀ g u y σ_y, IsDeePCFeasible h u_d y_d u_ini y_ini g u y σ_y →
          deepcCost Q R K_g k_σ r g_opt u_opt y_opt σ_opt ≤
            deepcCost Q R K_g k_σ r g u y σ_y) ∧
      (IsErrorHankelFeasible D_p D_f d_ini gd_opt d_opt ∧
        ∀ d g_d, IsErrorHankelFeasible D_p D_f d_ini g_d d →
          k_gd * ‖WithLp.toLp 2 gd_opt‖ ≤ k_gd * ‖WithLp.toLp 2 g_d‖) := by
  constructor
  · rintro ⟨⟨hdeepc_opt, herr_opt⟩, hmin⟩
    refine ⟨⟨hdeepc_opt, fun g u y σ_y hfeas ↦ ?_⟩, ⟨herr_opt, fun d g_d herr ↦ ?_⟩⟩
    · have hle := hmin g u y σ_y d_opt gd_opt ⟨hfeas, herr_opt⟩
      simp only [mfdoomCost_zero_gain] at hle
      linarith
    · have hle := hmin g_opt u_opt y_opt σ_opt d g_d ⟨hdeepc_opt, herr⟩
      simp only [mfdoomCost_zero_gain] at hle
      linarith
  · rintro ⟨⟨hdeepc_opt, hmin_d⟩, ⟨herr_opt, hmin_e⟩⟩
    refine ⟨⟨hdeepc_opt, herr_opt⟩, fun g u y σ_y d g_d ⟨hfeas, herr⟩ ↦ ?_⟩
    simp only [mfdoomCost_zero_gain]
    exact add_le_add (hmin_d g u y σ_y hfeas) (hmin_e d g_d herr)

/-- **Algorithm 3 zero-initialization equivalence (`\label{alg: MFDOOM}`, line 1107).** When
`Γ = 0`, `D_p = 0`, `D_f = 0`, `d_ini = 0`, and `0 ≤ k_gd`, `(g_opt, u_opt, y_opt, σ_opt, 0, 0)`
is feasible and optimal for MFDOOM if and only if `(g_opt, u_opt, y_opt, σ_opt)` is feasible and
optimal for regularized DeePC. -/
theorem mfdoom_zero_init_opt_iff_deepc_opt {T_ini N T T_ini_d : ℕ} {m p col_d : Type*}
    [Fintype m] [Fintype p] [Fintype col_d]
    (h : T_ini + N ≤ T)
    (u_d : Fin T → m → ℝ) (y_d : Fin T → p → ℝ)
    (u_ini : Fin T_ini → m → ℝ) (y_ini : Fin T_ini → p → ℝ)
    (Q : Matrix p p ℝ) (R : Matrix m m ℝ) (K_g k_σ : ℝ) {k_gd : ℝ} (hkgd : 0 ≤ k_gd)
    (r : Fin N → p → ℝ)
    (g_opt : Fin (T - (T_ini + N) + 1) → ℝ) (u_opt : Fin N → m → ℝ) (y_opt : Fin N → p → ℝ)
    (σ_opt : (Fin T_ini × p) → ℝ) :
    (IsMFDOOMFeasible h u_d y_d u_ini y_ini
        (0 : Matrix (Fin T_ini_d × p) col_d ℝ) (0 : Matrix (Fin N × p) col_d ℝ) 0
        g_opt u_opt y_opt σ_opt (0 : Fin N → p → ℝ) (0 : col_d → ℝ) ∧
      ∀ g u y σ_y (d : Fin N → p → ℝ) (g_d : col_d → ℝ),
        IsMFDOOMFeasible h u_d y_d u_ini y_ini
          (0 : Matrix (Fin T_ini_d × p) col_d ℝ) (0 : Matrix (Fin N × p) col_d ℝ) 0
          g u y σ_y d g_d →
          mfdoomCost Q R K_g k_σ k_gd 0 r g_opt u_opt y_opt σ_opt
              (0 : Fin N → p → ℝ) (0 : col_d → ℝ) ≤
            mfdoomCost Q R K_g k_σ k_gd 0 r g u y σ_y d g_d) ↔
      (IsDeePCFeasible h u_d y_d u_ini y_ini g_opt u_opt y_opt σ_opt ∧
        ∀ g u y σ_y, IsDeePCFeasible h u_d y_d u_ini y_ini g u y σ_y →
          deepcCost Q R K_g k_σ r g_opt u_opt y_opt σ_opt ≤
            deepcCost Q R K_g k_σ r g u y σ_y) := by
  rw [mfdoom_zero_gain_separable_opt_iff]
  have herr0 : IsErrorHankelFeasible
      (0 : Matrix (Fin T_ini_d × p) col_d ℝ) (0 : Matrix (Fin N × p) col_d ℝ) 0
      (0 : col_d → ℝ) (0 : Fin N → p → ℝ) := by
    rw [isErrorHankelFeasible_iff]
    constructor <;> ext ⟨k, a⟩ <;> simp
  have hmin0 : ∀ (d : Fin N → p → ℝ) (g_d : col_d → ℝ),
      k_gd * ‖WithLp.toLp 2 (0 : col_d → ℝ)‖ ≤ k_gd * ‖WithLp.toLp 2 g_d‖ := by
    intro _ g_d
    simp only [WithLp.toLp_zero, norm_zero, mul_zero]
    exact mul_nonneg hkgd (norm_nonneg _)
  exact ⟨fun h1 ↦ h1.1, fun h1 ↦ ⟨h1, herr0, fun d g_d _ ↦ hmin0 d g_d⟩⟩

end ZeroGainReversion

/-! ### 3. Exact disturbance compensation at `Γ = 1` and disturbed-plant MPC equivalence -/

section ExactCompensation

variable {n m p n_d : Type*} [Fintype n] [DecidableEq n] [Fintype m]
  [Fintype n_d] [DecidableEq n_d]

private lemma appendTraj_diff_mem_autonomousBehavior
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {D : Matrix p m ℝ}
    {C_d : Matrix m n_d ℝ} {A_d : Matrix n_d n_d ℝ}
    {T_ini_d N : ℕ} {xDiff_ini : n ⊕ n_d → ℝ}
    {xBar₀ xBreve₀ : n → ℝ} {w₀ : n_d → ℝ}
    (hxDiff : autonomousState (diffA A B C_d A_d) xDiff_ini T_ini_d =
      Sum.elim (xBar₀ - xBreve₀) w₀)
    {d_ini : Fin T_ini_d → p → ℝ}
    (hd_ini : ∀ k : Fin T_ini_d,
      d_ini k = autonomousOutput (diffA A B C_d A_d) (diffC C D C_d) xDiff_ini k) :
    let d_true : Fin N → p → ℝ := fun k ↦
      autonomousOutput (diffA A B C_d A_d) (diffC C D C_d) (Sum.elim (xBar₀ - xBreve₀) w₀) k
    Matrix.stackTraj (Matrix.appendTraj d_ini d_true) ∈
      Matrix.autonomousBehavior (diffA A B C_d A_d) (diffC C D C_d) (T_ini_d + N) := by
  intro d_true
  have hfun : Matrix.appendTraj d_ini d_true =
      fun k : Fin (T_ini_d + N) ↦
        autonomousOutput (diffA A B C_d A_d) (diffC C D C_d) xDiff_ini k := by
    ext k a
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · rw [Matrix.appendTraj_castAdd, hd_ini i, Fin.val_castAdd]
    · rw [Matrix.appendTraj_natAdd, Fin.val_natAdd, autonomousOutput_add_time, hxDiff]
  rw [hfun]
  exact stackTraj_autonomousOutput_mem_autonomousBehavior _ _ xDiff_ini (T_ini_d + N)

/-- **Exact disturbance compensation at `Γ = 1` (Section 4.2, lines 1149–1151).** Under nominal
DeePC exactness (`Matrix.systemLag A C ≤ T_ini` and PE of order `T_ini + N + minimalOrder A C`) and
repaired Proposition 1 uniqueness (`Matrix.systemLag (diffA ...) (diffC ...) ≤ T_ini_d`), every
zero-slack MFDOOM-feasible tuple satisfies `y - (1 : ℝ) • d = mpcPredictedOutput (disturbedA ...)
... u`, recovering the exact future output of the disturbed plant. -/
theorem mfdoom_corrected_output_eq_disturbed_output [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {D : Matrix p m ℝ}
    {C_d : Matrix m n_d ℝ} {A_d : Matrix n_d n_d ℝ}
    {T_ini N T T_ini_d T_d : ℕ}
    {u_d : Fin T → m → ℝ} {y_d : Fin T → p → ℝ}
    (hbc : Matrix.IsBehaviorallyControllable A B C)
    (hd_io : (Matrix.stackTraj u_d, Matrix.stackTraj y_d) ∈ Matrix.ltiBehavior A B C D T)
    (hPE : Matrix.IsPersistentlyExciting (T_ini + N + Matrix.minimalOrder A C) u_d)
    (hlag : Matrix.systemLag A C ≤ T_ini)
    {x_ini_bar xBreve₀ : n → ℝ} {w₀ : n_d → ℝ}
    {u_ini : Fin T_ini → m → ℝ} {y_ini : Fin T_ini → p → ℝ}
    (hini : ∀ k : Fin T_ini, y_ini k = Matrix.ltiOutput A B C D x_ini_bar
      (fun t ↦ if ht : t < T_ini then u_ini ⟨t, ht⟩ else 0) k)
    {d_d : Fin T_d → p → ℝ}
    (hd_err : Matrix.stackTraj d_d ∈
      Matrix.autonomousBehavior (diffA A B C_d A_d) (diffC C D C_d) T_d)
    (hd_len : T_ini_d + N ≤ T_d)
    (hlag_d : Matrix.systemLag (diffA A B C_d A_d) (diffC C D C_d) ≤ T_ini_d)
    {xDiff_ini : n ⊕ n_d → ℝ} {d_ini : Fin T_ini_d → p → ℝ}
    (hxDiff : autonomousState (diffA A B C_d A_d) xDiff_ini T_ini_d =
      Sum.elim (Matrix.controlTrajectory A B x_ini_bar
        (fun t ↦ if ht : t < T_ini then u_ini ⟨t, ht⟩ else 0) T_ini - xBreve₀) w₀)
    (hd_ini : ∀ k : Fin T_ini_d,
      d_ini k = autonomousOutput (diffA A B C_d A_d) (diffC C D C_d) xDiff_ini k)
    {g : Fin (T - (T_ini + N) + 1) → ℝ} {u : Fin N → m → ℝ} {y d : Fin N → p → ℝ}
    {g_d : Fin (T_d - (T_ini_d + N) + 1) → ℝ}
    (hfeas : IsMFDOOMFeasible ((Nat.le_add_right _ _).trans hPE.le) u_d y_d u_ini y_ini
      (Matrix.hankelPast T_ini_d N hd_len d_d) (Matrix.hankelFuture T_ini_d N hd_len d_d) d_ini
      g u y 0 d g_d) :
    let xBar₀ := Matrix.controlTrajectory A B x_ini_bar
      (fun t ↦ if ht : t < T_ini then u_ini ⟨t, ht⟩ else 0) T_ini
    y = mpcPredictedOutput A B C D xBar₀ u ∧
      d = (fun k : Fin N ↦ autonomousOutput (diffA A B C_d A_d) (diffC C D C_d)
        (Sum.elim (xBar₀ - xBreve₀) w₀) k) ∧
      y - (1 : ℝ) • d =
        mpcPredictedOutput (disturbedA A B C_d A_d) (disturbedB B) (disturbedC C D C_d) D
          (Sum.elim xBreve₀ w₀) u := by
  intro xBar₀
  rw [isMFDOOMFeasible_iff, isErrorHankelFeasible_iff] at hfeas
  obtain ⟨hdeepc, hDp, hDf⟩ := hfeas
  have hy : y = mpcPredictedOutput A B C D xBar₀ u := by
    rw [← isMPCFeasible_iff_eq_mpcPredictedOutput]
    exact (exists_isDeePCFeasible_zero_iff_exists_isMPCFeasible
      hbc hd_io hPE hlag hini u y).mp ⟨g, hdeepc⟩
  let d_true : Fin N → p → ℝ := fun k ↦
    autonomousOutput (diffA A B C_d A_d) (diffC C D C_d) (Sum.elim (xBar₀ - xBreve₀) w₀) k
  have hmem_d : Matrix.stackTraj (Matrix.appendTraj d_ini d_true) ∈
      Matrix.autonomousBehavior (diffA A B C_d A_d) (diffC C D C_d) (T_ini_d + N) :=
    appendTraj_diff_mem_autonomousBehavior hxDiff hd_ini
  have hDf_true : Matrix.hankelFuture T_ini_d N hd_len d_d *ᵥ g_d = Matrix.stackTraj d_true :=
    auto_error_prediction_unique_continuation hd_err hd_len hlag_d hmem_d hDp
  have hd_eq : d = d_true := Matrix.stackTraj_injective (hDf.symm.trans hDf_true)
  refine ⟨hy, hd_eq, ?_⟩
  rw [one_smul, hy, hd_eq]
  ext k a
  rw [Pi.sub_apply, Pi.sub_apply, mpcPredictedOutput_apply, mpcPredictedOutput_apply]
  have hdiff := congrFun (autonomousOutput_diff_eq A B C D C_d A_d xBar₀ xBreve₀ w₀
    (fun t ↦ if ht : t < N then u ⟨t, ht⟩ else 0) k) a
  simp only [Pi.sub_apply] at hdiff
  dsimp only [d_true]
  linarith

/-- **Equivalence between unregularized zero-slack MFDOOM (`Γ = 1`) and oracle disturbed-plant MPC
(Section 4.2, lines 1149–1151).** Under nominal DeePC exactness and repaired Proposition 1
hypotheses (`Matrix.systemLag (diffA ...) (diffC ...) ≤ T_ini_d` and
`rank(H_{T_ini_d + N}(d_d)) = minimalOrder (diffA ...) (diffC ...)`), an input trajectory `u_opt`
is optimal for unregularized zero-slack MFDOOM at `Γ = 1` if and only if it is optimal for oracle
MPC on the true disturbed augmented plant `(disturbedA, disturbedB, disturbedC, D)` initialized at
`Sum.elim xBreve₀ w₀`. -/
theorem unregularized_mfdoom_eq_disturbed_mpc [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {D : Matrix p m ℝ}
    {C_d : Matrix m n_d ℝ} {A_d : Matrix n_d n_d ℝ}
    {T_ini N T T_ini_d T_d : ℕ}
    {u_d : Fin T → m → ℝ} {y_d : Fin T → p → ℝ}
    (hbc : Matrix.IsBehaviorallyControllable A B C)
    (hd_io : (Matrix.stackTraj u_d, Matrix.stackTraj y_d) ∈ Matrix.ltiBehavior A B C D T)
    (hPE : Matrix.IsPersistentlyExciting (T_ini + N + Matrix.minimalOrder A C) u_d)
    (hlag : Matrix.systemLag A C ≤ T_ini)
    {x_ini_bar xBreve₀ : n → ℝ} {w₀ : n_d → ℝ}
    {u_ini : Fin T_ini → m → ℝ} {y_ini : Fin T_ini → p → ℝ}
    (hini : ∀ k : Fin T_ini, y_ini k = Matrix.ltiOutput A B C D x_ini_bar
      (fun t ↦ if ht : t < T_ini then u_ini ⟨t, ht⟩ else 0) k)
    {d_d : Fin T_d → p → ℝ}
    (hd_err : Matrix.stackTraj d_d ∈
      Matrix.autonomousBehavior (diffA A B C_d A_d) (diffC C D C_d) T_d)
    (hd_len : T_ini_d + N ≤ T_d)
    (hlag_d : Matrix.systemLag (diffA A B C_d A_d) (diffC C D C_d) ≤ T_ini_d)
    (hrank_d : (Matrix.hankelMatrix (T_ini_d + N) hd_len d_d).rank =
      Matrix.minimalOrder (diffA A B C_d A_d) (diffC C D C_d))
    {xDiff_ini : n ⊕ n_d → ℝ} {d_ini : Fin T_ini_d → p → ℝ}
    (hxDiff : autonomousState (diffA A B C_d A_d) xDiff_ini T_ini_d =
      Sum.elim (Matrix.controlTrajectory A B x_ini_bar
        (fun t ↦ if ht : t < T_ini then u_ini ⟨t, ht⟩ else 0) T_ini - xBreve₀) w₀)
    (hd_ini : ∀ k : Fin T_ini_d,
      d_ini k = autonomousOutput (diffA A B C_d A_d) (diffC C D C_d) xDiff_ini k)
    (Q : Matrix p p ℝ) (R : Matrix m m ℝ) (r : Fin N → p → ℝ)
    (u_opt : Fin N → m → ℝ) :
    let h : T_ini + N ≤ T := (Nat.le_add_right _ _).trans hPE.le
    let D_p := Matrix.hankelPast T_ini_d N hd_len d_d
    let D_f := Matrix.hankelFuture T_ini_d N hd_len d_d
    (∃ g_opt y_opt d_opt gd_opt,
      IsMFDOOMFeasible h u_d y_d u_ini y_ini D_p D_f d_ini g_opt u_opt y_opt 0 d_opt gd_opt ∧
      ∀ g u y d g_d,
        IsMFDOOMFeasible h u_d y_d u_ini y_ini D_p D_f d_ini g u y 0 d g_d →
          mfdoomCost Q R 0 0 0 1 r g_opt u_opt y_opt 0 d_opt gd_opt ≤
            mfdoomCost Q R 0 0 0 1 r g u y 0 d g_d) ↔
      (∀ u : Fin N → m → ℝ,
        trackingCost Q R
          (mpcPredictedOutput (disturbedA A B C_d A_d) (disturbedB B) (disturbedC C D C_d) D
            (Sum.elim xBreve₀ w₀) u_opt) u_opt r ≤
        trackingCost Q R
          (mpcPredictedOutput (disturbedA A B C_d A_d) (disturbedB B) (disturbedC C D C_d) D
            (Sum.elim xBreve₀ w₀) u) u r) := by
  intro h D_p D_f
  let xBar₀ := Matrix.controlTrajectory A B x_ini_bar
    (fun t ↦ if ht : t < T_ini then u_ini ⟨t, ht⟩ else 0) T_ini
  let d_true : Fin N → p → ℝ := fun k ↦
    autonomousOutput (diffA A B C_d A_d) (diffC C D C_d) (Sum.elim (xBar₀ - xBreve₀) w₀) k
  have hmem_d : Matrix.stackTraj (Matrix.appendTraj d_ini d_true) ∈
      Matrix.autonomousBehavior (diffA A B C_d A_d) (diffC C D C_d) (T_ini_d + N) :=
    appendTraj_diff_mem_autonomousBehavior hxDiff hd_ini
  obtain ⟨gd_true, hDp_true, hDf_true⟩ := auto_error_prediction_exists_of_lag_le hd_err hd_len
    (hlag_d.trans (Nat.le_add_right _ _)) hrank_d d_ini d_true hmem_d
  have herr_true : IsErrorHankelFeasible D_p D_f d_ini gd_true d_true :=
    (isErrorHankelFeasible_iff D_p D_f d_ini gd_true d_true).mpr ⟨hDp_true, hDf_true⟩
  have heq_deepc := exists_isDeePCFeasible_zero_iff_exists_isMPCFeasible
    hbc hd_io hPE hlag hini
  have hcost_eq : ∀ {g u y d g_d},
      IsMFDOOMFeasible h u_d y_d u_ini y_ini D_p D_f d_ini g u y 0 d g_d →
        mfdoomCost Q R 0 0 0 1 r g u y 0 d g_d =
          trackingCost Q R
            (mpcPredictedOutput (disturbedA A B C_d A_d) (disturbedB B) (disturbedC C D C_d) D
              (Sum.elim xBreve₀ w₀) u) u r := by
    intro g u y d g_d hfeas
    have hcorr := (mfdoom_corrected_output_eq_disturbed_output hbc hd_io hPE hlag hini hd_err
      hd_len hlag_d hxDiff hd_ini hfeas).2.2
    rw [one_smul] at hcorr
    rw [mfdoomCost_unregularized_one, hcorr]
  constructor
  · rintro ⟨g_opt, y_opt, d_opt, gd_opt, hfeas_opt, hmin⟩ u
    obtain ⟨g_u, hg_u⟩ := (heq_deepc u (mpcPredictedOutput A B C D xBar₀ u)).mpr
      ((isMPCFeasible_iff_eq_mpcPredictedOutput A B C D xBar₀ u _).mpr rfl)
    have hfeas_u : IsMFDOOMFeasible h u_d y_d u_ini y_ini D_p D_f d_ini
        g_u u (mpcPredictedOutput A B C D xBar₀ u) 0 d_true gd_true :=
      (isMFDOOMFeasible_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr ⟨hg_u, herr_true⟩
    rw [← hcost_eq hfeas_opt, ← hcost_eq hfeas_u]
    exact hmin g_u u (mpcPredictedOutput A B C D xBar₀ u) d_true gd_true hfeas_u
  · intro hmpc
    obtain ⟨g_opt, hg_opt⟩ := (heq_deepc u_opt (mpcPredictedOutput A B C D xBar₀ u_opt)).mpr
      ((isMPCFeasible_iff_eq_mpcPredictedOutput A B C D xBar₀ u_opt _).mpr rfl)
    have hfeas_opt : IsMFDOOMFeasible h u_d y_d u_ini y_ini D_p D_f d_ini
        g_opt u_opt (mpcPredictedOutput A B C D xBar₀ u_opt) 0 d_true gd_true :=
      (isMFDOOMFeasible_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr ⟨hg_opt, herr_true⟩
    refine ⟨g_opt, mpcPredictedOutput A B C D xBar₀ u_opt, d_true, gd_true, hfeas_opt,
      fun g u y d g_d hfeas ↦ ?_⟩
    rw [hcost_eq hfeas_opt, hcost_eq hfeas]
    exact hmpc u

end ExactCompensation

/-! ### 4. Online Algorithms 3 & 4 -/

section OnlineAlgorithms

/-- Measured one-step output prediction error `d_a := y*(0) - y_a` (`\label{alg: MFDOOM}`, line
1111; `\label{alg: Adaptive MFDOOM}`, line 1139). -/
def actualPredictionError {N : ℕ} {p : Type*} (hN : 0 < N) (y_opt : Fin N → p → ℝ)
    (y_a : p → ℝ) : p → ℝ :=
  y_opt ⟨0, hN⟩ - y_a

/-- Definitional unfolding of `actualPredictionError`. -/
theorem actualPredictionError_def {N : ℕ} {p : Type*} (hN : 0 < N) (y_opt : Fin N → p → ℝ)
    (y_a : p → ℝ) :
    actualPredictionError hN y_opt y_a = y_opt ⟨0, hN⟩ - y_a := rfl

/-- Pointwise evaluation of `actualPredictionError`. -/
@[simp, grind =]
theorem actualPredictionError_apply {N : ℕ} {p : Type*} (hN : 0 < N) (y_opt : Fin N → p → ℝ)
    (y_a : p → ℝ) (a : p) :
    actualPredictionError hN y_opt y_a a = y_opt ⟨0, hN⟩ a - y_a a := rfl

/-- When `y_opt = mpcPredictedOutput A B C D xBar₀ u_opt` and `y_a` is the step-`0` output of the
disturbed plant `(disturbedA, disturbedB, disturbedC, D)` under `recedingHorizonInput hN u_opt`,
`actualPredictionError` equals the initial autonomous difference output `autonomousOutput (diffA
...) (diffC ...) (Sum.elim (xBar₀ - xBreve₀) w₀) 0`. -/
theorem actualPredictionError_eq_autonomousOutput_diff {n m p n_d : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [Fintype n_d] [DecidableEq n_d]
    {N : ℕ} (hN : 0 < N)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    (C_d : Matrix m n_d ℝ) (A_d : Matrix n_d n_d ℝ)
    (xBar₀ xBreve₀ : n → ℝ) (w₀ : n_d → ℝ) (u_opt : Fin N → m → ℝ)
    (u_plant : ℕ → m → ℝ) (hu0 : u_plant 0 = recedingHorizonInput hN u_opt) :
    actualPredictionError hN (mpcPredictedOutput A B C D xBar₀ u_opt)
      (Matrix.ltiOutput (disturbedA A B C_d A_d) (disturbedB B) (disturbedC C D C_d) D
        (Sum.elim xBreve₀ w₀) u_plant 0) =
      autonomousOutput (diffA A B C_d A_d) (diffC C D C_d) (Sum.elim (xBar₀ - xBreve₀) w₀) 0 := by
  have hplant :
      Matrix.ltiOutput (disturbedA A B C_d A_d) (disturbedB B) (disturbedC C D C_d) D
        (Sum.elim xBreve₀ w₀) u_plant 0 =
      Matrix.ltiOutput (disturbedA A B C_d A_d) (disturbedB B) (disturbedC C D C_d) D
        (Sum.elim xBreve₀ w₀) (fun t ↦ if ht : t < N then u_opt ⟨t, ht⟩ else 0) 0 := by
    refine Matrix.ltiOutput_congr fun t ht ↦ ?_
    obtain rfl : t = 0 := Nat.le_zero.mp ht
    rw [hu0, recedingHorizonInput_def, dite_eq_left_of_eq_true (eq_true hN)]
  rw [actualPredictionError_def, mpcPredictedOutput_apply, Fin.val_mk, hplant,
    autonomousOutput_diff_eq]

/-- Numerical noise threshold predicate `‖d_a‖₂ < ε` (`\label{alg: MFDOOM}`, line 1112). -/
def withinNoiseThreshold {p : Type*} [Fintype p] (ε : ℝ) (d_a : p → ℝ) : Prop :=
  ‖WithLp.toLp 2 d_a‖ < ε

/-- Definitional proposition for `withinNoiseThreshold`. -/
theorem withinNoiseThreshold_def {p : Type*} [Fintype p] (ε : ℝ) (d_a : p → ℝ) :
    withinNoiseThreshold ε d_a = (‖WithLp.toLp 2 d_a‖ < ε) := rfl

/-- Characterization of `withinNoiseThreshold`. -/
@[simp, grind =]
theorem withinNoiseThreshold_iff {p : Type*} [Fintype p] (ε : ℝ) (d_a : p → ℝ) :
    withinNoiseThreshold ε d_a ↔ ‖WithLp.toLp 2 d_a‖ < ε := Iff.rfl

/-- Zero prediction error lies within the noise threshold iff `0 < ε`. -/
theorem withinNoiseThreshold_zero_iff {p : Type*} [Fintype p] (ε : ℝ) :
    withinNoiseThreshold ε (0 : p → ℝ) ↔ 0 < ε := by
  simp

/-- Initial error-buffer sample append `Fin.snoc d_d d_a` during the warm-up loop `size(d^d) < T_d`
(`\label{alg: MFDOOM}`, lines 1117–1120). -/
def mfdoomErrorBufferAppend {k : ℕ} {p : Type*} (d_d : Fin k → p → ℝ) (d_a : p → ℝ) :
    Fin (k + 1) → p → ℝ :=
  Fin.snoc (α := fun _ ↦ p → ℝ) d_d d_a

/-- Definitional unfolding of `mfdoomErrorBufferAppend`. -/
theorem mfdoomErrorBufferAppend_def {k : ℕ} {p : Type*} (d_d : Fin k → p → ℝ) (d_a : p → ℝ) :
    mfdoomErrorBufferAppend d_d d_a = Fin.snoc (α := fun _ ↦ p → ℝ) d_d d_a := rfl

/-- Prior samples are preserved at `Fin.castSucc` under `mfdoomErrorBufferAppend`. -/
@[simp, grind =]
theorem mfdoomErrorBufferAppend_castSucc {k : ℕ} {p : Type*} (d_d : Fin k → p → ℝ)
    (d_a : p → ℝ) (i : Fin k) :
    mfdoomErrorBufferAppend d_d d_a i.castSucc = d_d i := by
  rw [mfdoomErrorBufferAppend_def, Fin.snoc_castSucc]

/-- Appended sample sits at `Fin.last k` under `mfdoomErrorBufferAppend`. -/
@[simp, grind =]
theorem mfdoomErrorBufferAppend_last {k : ℕ} {p : Type*} (d_d : Fin k → p → ℝ) (d_a : p → ℝ) :
    mfdoomErrorBufferAppend d_d d_a (Fin.last k) = d_a := by
  rw [mfdoomErrorBufferAppend_def, Fin.snoc_last]

/-- Sliding-window prediction-error buffer update `d^d_new = shift(d^d, d_a)` (`\label{alg:
MFDOOM}`, line 1121; `\label{alg: Adaptive MFDOOM}`, line 1142). -/
def mfdoomErrorBufferStep {T_d : ℕ} {p : Type*} (d_d : Fin T_d → p → ℝ) (d_a : p → ℝ) :
    Fin T_d → p → ℝ :=
  Matrix.signalShift d_d d_a

/-- Definitional unfolding of `mfdoomErrorBufferStep`. -/
theorem mfdoomErrorBufferStep_def {T_d : ℕ} {p : Type*} (d_d : Fin T_d → p → ℝ) (d_a : p → ℝ) :
    mfdoomErrorBufferStep d_d d_a = Matrix.signalShift d_d d_a := rfl

/-- **Autonomous-behavior invariance of `mfdoomErrorBufferStep` (Section 4.2, line 1150).** If
`d_ext : Fin (T_d + 1) → p → ℝ` is a `(T_d + 1)`-step trajectory of `Matrix.autonomousBehavior A_d
C_d (T_d + 1)`, shifting `d_ext ∘ Fin.castSucc` by `d_ext (Fin.last T_d)` yields `d_ext ∘ Fin.succ`
and preserves membership in `Matrix.autonomousBehavior A_d C_d T_d`. -/
theorem mfdoomErrorBufferStep_mem_autonomousBehavior {n_d p : Type*} [Fintype n_d]
    [DecidableEq n_d] {A_d : Matrix n_d n_d ℝ} {C_d : Matrix p n_d ℝ} {T_d : ℕ}
    {d_ext : Fin (T_d + 1) → p → ℝ}
    (hmem : Matrix.stackTraj d_ext ∈ Matrix.autonomousBehavior A_d C_d (T_d + 1)) :
    let buf := mfdoomErrorBufferStep (fun k : Fin T_d ↦ d_ext k.castSucc) (d_ext (Fin.last T_d))
    buf = (fun k : Fin T_d ↦ d_ext k.succ) ∧
      Matrix.stackTraj buf ∈ Matrix.autonomousBehavior A_d C_d T_d := by
  intro buf
  have hbuf : buf = fun k : Fin T_d ↦ d_ext k.succ := by
    ext k a
    by_cases hk : (k : ℕ) + 1 < T_d
    · dsimp only [buf]
      rw [mfdoomErrorBufferStep_def, Matrix.signalShift_apply_lt _ _ hk]
      exact congrFun (congrArg d_ext (Fin.ext rfl)) a
    · have hlast : (k : ℕ) + 1 = T_d := by omega
      simp only [buf, mfdoomErrorBufferStep_def, Matrix.signalShift_def, hk, ↓reduceDIte]
      exact congrFun (congrArg d_ext (Fin.ext hlast.symm)) a
  refine ⟨hbuf, ?_⟩
  rw [hbuf]
  obtain ⟨w₀, hw₀⟩ := Matrix.mem_autonomousBehavior_iff.mp hmem
  rw [Matrix.mem_autonomousBehavior_iff]
  refine ⟨A_d *ᵥ w₀, ?_⟩
  ext ⟨k, a⟩
  have hsucc := congrFun hw₀ (k.succ, a)
  rw [Matrix.observabilityMatrixUpTo_mulVec_apply, Matrix.stackTraj_apply] at hsucc ⊢
  rw [Fin.val_succ, pow_add, pow_one, ← Matrix.mul_assoc, ← Matrix.mulVec_mulVec] at hsucc
  exact hsucc

/-- Prediction-error estimation mismatch `e_d := ‖d_a - d*(0)‖₂` (`\label{alg: Adaptive MFDOOM}`,
line 1140). -/
noncomputable def errorEstimationMismatch {N : ℕ} {p : Type*} [Fintype p] (hN : 0 < N)
    (d_a : p → ℝ) (d_opt : Fin N → p → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (d_a - d_opt ⟨0, hN⟩)‖

/-- Definitional unfolding of `errorEstimationMismatch`. -/
theorem errorEstimationMismatch_def {N : ℕ} {p : Type*} [Fintype p] (hN : 0 < N)
    (d_a : p → ℝ) (d_opt : Fin N → p → ℝ) :
    errorEstimationMismatch hN d_a d_opt = ‖WithLp.toLp 2 (d_a - d_opt ⟨0, hN⟩)‖ := rfl

/-- `errorEstimationMismatch` is nonnegative. -/
theorem errorEstimationMismatch_nonneg {N : ℕ} {p : Type*} [Fintype p] (hN : 0 < N)
    (d_a : p → ℝ) (d_opt : Fin N → p → ℝ) :
    0 ≤ errorEstimationMismatch hN d_a d_opt :=
  norm_nonneg _

/-- `errorEstimationMismatch` vanishes iff `d_a = d_opt ⟨0, hN⟩`. -/
@[simp]
theorem errorEstimationMismatch_eq_zero_iff {N : ℕ} {p : Type*} [Fintype p] (hN : 0 < N)
    (d_a : p → ℝ) (d_opt : Fin N → p → ℝ) :
    errorEstimationMismatch hN d_a d_opt = 0 ↔ d_a = d_opt ⟨0, hN⟩ := by
  rw [errorEstimationMismatch_def, norm_eq_zero, WithLp.toLp_eq_zero, sub_eq_zero]

/-- Adaptive disturbance-compensation gain `Γ(K_Γ, e_d) := 1 / (1 + K_Γ * e_d ^ 2)` (`\label{alg:
Adaptive MFDOOM}`, line 1141). -/
noncomputable def adaptiveGain (K_Γ e_d : ℝ) : ℝ :=
  1 / (1 + K_Γ * e_d ^ 2)

/-- Definitional unfolding of `adaptiveGain`. -/
theorem adaptiveGain_def (K_Γ e_d : ℝ) :
    adaptiveGain K_Γ e_d = 1 / (1 + K_Γ * e_d ^ 2) := rfl

/-- When `0 ≤ K_Γ`, `adaptiveGain K_Γ e_d` is strictly positive for all `e_d : ℝ`. -/
theorem adaptiveGain_pos {K_Γ : ℝ} (hK : 0 ≤ K_Γ) (e_d : ℝ) :
    0 < adaptiveGain K_Γ e_d := by
  rw [adaptiveGain_def]
  have hden : 0 < 1 + K_Γ * e_d ^ 2 := by positivity
  exact one_div_pos.mpr hden

/-- When `0 ≤ K_Γ`, `adaptiveGain K_Γ e_d ≤ 1` for all `e_d : ℝ`. -/
theorem adaptiveGain_le_one {K_Γ : ℝ} (hK : 0 ≤ K_Γ) (e_d : ℝ) :
    adaptiveGain K_Γ e_d ≤ 1 := by
  rw [adaptiveGain_def, div_le_one (by positivity)]
  have hnn : 0 ≤ K_Γ * e_d ^ 2 := mul_nonneg hK (sq_nonneg e_d)
  linarith

/-- At zero estimation mismatch `e_d = 0`, `adaptiveGain K_Γ 0 = 1` (full compensation). -/
@[simp]
theorem adaptiveGain_zero_error (K_Γ : ℝ) :
    adaptiveGain K_Γ 0 = 1 := by
  simp [adaptiveGain_def]

/-- When `0 < K_Γ`, `adaptiveGain K_Γ e_d = 1` iff `e_d = 0`. -/
@[simp]
theorem adaptiveGain_eq_one_iff {K_Γ : ℝ} (hK : 0 < K_Γ) (e_d : ℝ) :
    adaptiveGain K_Γ e_d = 1 ↔ e_d = 0 := by
  rw [adaptiveGain_def, div_eq_one_iff_eq (by positivity)]
  constructor
  · intro h
    have hmul : K_Γ * e_d ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hKz | hsq
    · linarith
    · exact sq_eq_zero_iff.mp hsq
  · rintro rfl
    ring

/-- When `0 < K_Γ`, `adaptiveGain K_Γ` is strictly decreasing on `[0, ∞)`. -/
theorem adaptiveGain_strictAntiOn {K_Γ : ℝ} (hK : 0 < K_Γ) :
    StrictAntiOn (adaptiveGain K_Γ) (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [Set.mem_Ici] at hx hy
  rw [adaptiveGain_def, adaptiveGain_def, one_div, one_div]
  refine inv_strictAnti₀ (by positivity) ?_
  have hsq : x ^ 2 < y ^ 2 := sq_lt_sq.mpr (by rw [abs_of_nonneg hx, abs_of_nonneg hy]; exact hxy)
  nlinarith

/-- **Asymptotic nominal reversion (`\label{MFDOOM}`, line 1098; `\label{alg: Adaptive MFDOOM}`,
line 1141).** For `0 < K_Γ`, `adaptiveGain K_Γ e_d → 0` as `e_d → ∞`, suppressing unreliable
prediction-error corrections. -/
theorem tendsto_adaptiveGain_atTop_zero {K_Γ : ℝ} (hK : 0 < K_Γ) :
    Filter.Tendsto (adaptiveGain K_Γ) Filter.atTop (nhds 0) := by
  have hden : Filter.Tendsto (fun e_d : ℝ ↦ 1 + K_Γ * e_d ^ 2) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨max 1 (|b| / K_Γ), fun x hx ↦ ?_⟩
    have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
    have hxb : |b| / K_Γ ≤ x := le_trans (le_max_right _ _) hx
    have hmul : |b| ≤ K_Γ * x := by
      have h' := mul_le_mul_of_nonneg_left hxb hK.le
      rwa [mul_div_cancel₀ |b| hK.ne'] at h'
    have hsq : x ≤ x ^ 2 := by nlinarith
    have hb : b ≤ |b| := le_abs_self b
    nlinarith
  have heq : adaptiveGain K_Γ = fun x : ℝ ↦ (1 + K_Γ * x ^ 2)⁻¹ := by
    ext x
    simp [adaptiveGain_def, one_div]
  rw [heq]
  exact tendsto_inv_atTop_zero.comp hden

end OnlineAlgorithms

end Papers.arxiv_2607_07082
