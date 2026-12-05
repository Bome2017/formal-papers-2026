module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nickson Golooba, Woldegebriel Assefa
   Woldegerima, "Resolving gradient pathology in physics-informed epidemiological models",
   arXiv:2603.23799 (v1), https://arxiv.org/abs/2603.23799v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Papers.arxiv_2603_23799.GradientConflict

import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Conflict-Gated Gradient Scaling (CGGS) and Non-Convex Convergence Analysis

This module formalizes Section 4 (Conflict-Gated Gradient Scaling, CGGS) of Golooba and
Woldegerima, *Resolving gradient pathology in physics-informed epidemiological models*
(`arXiv:2603.23799v1`), under standard Lean axioms over an arbitrary real inner product space `E`:

- **CGGS weights, gates, directions, and Algorithm 1**: `regCosineSim`, `cggsGate`,
  `cggsInstWeight`, `cggsRegInstWeight`, `cggsCoreDir`, `cggsRegCoreDir`, `cggsLogicDir`,
  `cggsEmaWeight`, `cggsEmaWeightSeq`, `cggsCoreTraj`, and `cggsAlgTraj`.
- **Uniform weight boundedness**: upper bound `< G / ε` for bounded `‖g_data‖ ≤ G`, exact
  positivity characterization `0 < cggsInstWeight g_data g_phy κ ε ↔ g_data ≠ 0` (for `0 < ε`),
  unrolled exponential moving average formula, and uniform EMA upper bound `max lam0 B`.
- **Descent constant and sufficient decrease**: `cggsConflictCoeff`, `cggsMaxPenalty` (`M_κ`),
  attainment on `[0, 1]`, global bound `M_κ < 1` for all `κ : ℝ`, `M_κ ≤ 1 / 2` for `0 ≤ κ`,
  sharp numerical bound `M_5 < 3 / 50` (`Real.sigmoid (-5) < 7 / 1000`), and sufficient-descent /
  step-norm bounds for both `cggsCoreDir` and `cggsRegCoreDir`.
- **Non-convex convergence rate**: `cggs_one_step_descent`, `cggs_sum_grad_norm_sq_le`,
  `cggs_convergence_of_four_mul_le`, `cggs_convergence` (`O(1/T)` rate for
  `TauCeti.HasLipschitzGrad` objectives), and `cggs_exists_stationary_point` (`O(1/tol)` bound).
- **Logical-constraint perturbation and PCGrad comparison**: `cggsLogicAlg_one_step_perturbation`,
  `pcgradDir`, `cggs_antiParallel_vs_pcgrad`, and a quadratic convergence witness on
  `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- Weights, gates, and trajectories: `regCosineSim`, `abs_regCosineSim_le_one`,
  `regCosineSim_eq_cosineSim_of_le`, `cggsGate`, `cggsInstWeight`, `cggsRegInstWeight`,
  `cggsCoreDir`, `cggsRegCoreDir`, `cggsLogicDir`, `cggsEmaWeight`, `cggsEmaWeightSeq`,
  `cggsCoreTraj`, `cggsAlgTraj`.
- Boundedness: `cggsInstWeight_bounds`, `cggsRegInstWeight_bounds`, `cggsInstWeight_pos_iff`,
  `cggsEmaWeightSeq_eq_unrolled`, `cggsEmaWeightSeq_le_max`, `cggsAlgTraj_weight_bounds`.
- Descent constant and sufficient descent: `cggsConflictCoeff`, `cggsMaxPenalty`,
  `exists_isMaxOn_cggsConflictCoeff`, `cggsMaxPenalty_nonneg`, `cggsMaxPenalty_lt_one`,
  `cggsMaxPenalty_le_half`, `cggsMaxPenalty_five_lt`, `sigmoid_neg_five_lt`,
  `cggsCoreDir_inner_ge`, `norm_cggsCoreDir_le`, `norm_cggsCoreDir_lt_two_mul`,
  `cggsRegCoreDir_inner_ge_of_le_mul_norms`, `cggsRegCoreDir_inner_ge_half`.
- Convergence: `cggs_one_step_descent`, `cggs_sum_grad_norm_sq_le`,
  `cggs_convergence_of_four_mul_le`, `cggs_convergence`, `cggs_exists_stationary_point`.
- Perturbation, PCGrad, and witness: `cggsLogicAlg_one_step_perturbation`, `pcgradDir`,
  `cggs_antiParallel_vs_pcgrad`, `exists_cggs_quadratic_descent_witness`.

## Source correspondence

Anchored to `Final_work.tex` (`arXiv:2603.23799v1`), Section 4:

- Section 4.1, Eq. `\eqref{eq:cggs_update}`, Algorithm `\ref{alg:cggs}`: `regCosineSim`, `cggsGate`,
  `cggsInstWeight`, `cggsRegInstWeight`, `cggsCoreDir`, `cggsRegCoreDir`, `cggsLogicDir`,
  `cggsEmaWeight`, `cggsEmaWeightSeq`, `cggsCoreTraj`, `cggsAlgTraj`.
- Section 4.2, Eq. `\eqref{eq:lambda_inst}`–`\eqref{eq:core_update}` and Lemma `\ref{lem:bounded}`:
  `cggsInstWeight_bounds`, `cggsInstWeight_pos_iff`, `cggsEmaWeightSeq_eq_unrolled`,
  `cggsEmaWeightSeq_le_max`.
- Lemma `\ref{lem:descent}` and Remark `\ref{rem:Mgamma}`: `cggsConflictCoeff`, `cggsMaxPenalty`,
  `cggsMaxPenalty_lt_one`, `cggsMaxPenalty_le_half`, `cggsMaxPenalty_five_lt`,
  `sigmoid_neg_five_lt`, `cggsCoreDir_inner_ge`, `norm_cggsCoreDir_le`,
  `cggsRegCoreDir_inner_ge_of_le_mul_norms`, `cggsRegCoreDir_inner_ge_half`.
- Theorem `\ref{thm:main}`: `cggs_one_step_descent`, `cggs_sum_grad_norm_sq_le`,
  `cggs_convergence`, `cggs_exists_stationary_point`.
- Remark `\ref{rem:logic}` and PCGrad remark: `cggsLogicAlg_one_step_perturbation`, `pcgradDir`,
  `cggs_antiParallel_vs_pcgrad`.

## Formalization Notes

- In Lemma `\ref{lem:bounded}` (`arXiv:2603.23799v1`), strict positivity `0 < λ(t)` is stated
  under bounded gradients alone; this fails when `g_data = 0`
  (`cggsInstWeight_eq_zero_of_zero_left`). Nonnegativity `0 ≤ λ(t)` holds generally for `0 ≤ ε`,
  and `0 < λ(t) ↔ g_data ≠ 0` holds for `0 < ε` (`cggsInstWeight_pos_iff`).
- Lemma `\ref{lem:descent}` states the `1 - M_κ` descent bound for `cggsCoreDir` while noting the
  cutoff `ε < ‖g_data‖ * ‖g_phy‖` from Algorithm `\ref{alg:cggs}` in its proof. For exact
  `cosineSim`, `1 - M_κ` holds unconditionally (`cggsCoreDir_inner_ge`); for regularized
  `regCosineSim`, `1 - M_κ` holds when `ε ≤ ‖g_data‖ * ‖g_phy‖`, while `1 / 2` holds
  unconditionally for `0 ≤ κ` (`cggsRegCoreDir_inner_ge_half`).
-/

namespace Papers.arxiv_2603_23799

@[expose] public section

open scoped InnerProductSpace

/-! ### CGGS weights, gates, directions, and trajectories -/

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Regularized pairwise cosine similarity `⟪g_data, g_phy⟫_ℝ / max (‖g_data‖ * ‖g_phy‖) ε`,
preventing division by zero when `0 < ε`. -/
noncomputable def regCosineSim (g_data g_phy : E) (ε : ℝ) : ℝ :=
  ⟪g_data, g_phy⟫_ℝ / max (‖g_data‖ * ‖g_phy‖) ε

/-- Definitional unfolding of `regCosineSim`. -/
theorem regCosineSim_def (g_data g_phy : E) (ε : ℝ) :
    regCosineSim g_data g_phy ε = ⟪g_data, g_phy⟫_ℝ / max (‖g_data‖ * ‖g_phy‖) ε :=
  rfl

/-- Cauchy–Schwarz bound for `regCosineSim`: `|regCosineSim g_data g_phy ε| ≤ 1` when `0 ≤ ε`. -/
theorem abs_regCosineSim_le_one {ε : ℝ} (hε : 0 ≤ ε) (g_data g_phy : E) :
    |regCosineSim g_data g_phy ε| ≤ 1 := by
  have hden : 0 ≤ max (‖g_data‖ * ‖g_phy‖) ε := le_max_of_le_right hε
  rw [regCosineSim_def, abs_div, abs_of_nonneg hden]
  exact div_le_one_of_le₀
    ((abs_real_inner_le_norm g_data g_phy).trans (le_max_left _ _)) hden

/-- Whenever `ε ≤ ‖g_data‖ * ‖g_phy‖`, `regCosineSim` coincides with exact `cosineSim`. -/
theorem regCosineSim_eq_cosineSim_of_le {g_data g_phy : E} {ε : ℝ}
    (hle : ε ≤ ‖g_data‖ * ‖g_phy‖) :
    regCosineSim g_data g_phy ε = cosineSim g_data g_phy := by
  rw [regCosineSim_def, cosineSim_def, max_eq_left hle]

/-- Regularized cosine similarity vanishes when the left gradient is zero. -/
@[simp]
theorem regCosineSim_zero_left (g_phy : E) (ε : ℝ) : regCosineSim 0 g_phy ε = 0 := by
  simp [regCosineSim_def]

/-- Regularized cosine similarity vanishes when the right gradient is zero. -/
@[simp]
theorem regCosineSim_zero_right (g_data : E) (ε : ℝ) : regCosineSim g_data 0 ε = 0 := by
  simp [regCosineSim_def]

/-- Smooth sigmoid conflict gate `Real.sigmoid (κ * s)` with sharpness `κ` and alignment `s`. -/
noncomputable def cggsGate (κ s : ℝ) : ℝ :=
  Real.sigmoid (κ * s)

/-- Definitional unfolding of `cggsGate`. -/
theorem cggsGate_def (κ s : ℝ) : cggsGate κ s = Real.sigmoid (κ * s) :=
  rfl

/-- Strict positivity of `cggsGate`. -/
theorem cggsGate_pos (κ s : ℝ) : 0 < cggsGate κ s :=
  Real.sigmoid_pos (κ * s)

/-- Strict upper bound `cggsGate κ s < 1`. -/
theorem cggsGate_lt_one (κ s : ℝ) : cggsGate κ s < 1 :=
  Real.sigmoid_lt_one (κ * s)

/-- Nonnegativity of `cggsGate`. -/
theorem cggsGate_nonneg (κ s : ℝ) : 0 ≤ cggsGate κ s :=
  Real.sigmoid_nonneg (κ * s)

/-- Upper bound `cggsGate κ s ≤ 1`. -/
theorem cggsGate_le_one (κ s : ℝ) : cggsGate κ s ≤ 1 :=
  Real.sigmoid_le_one (κ * s)

/-- Neutral gate value at orthogonal alignment `s = 0`: `cggsGate κ 0 = 2⁻¹`. -/
@[simp]
theorem cggsGate_zero (κ : ℝ) : cggsGate κ 0 = 2⁻¹ := by
  simp [cggsGate_def]

/-- Instantaneous CGGS physics weight `(‖g_data‖ / (‖g_phy‖ + ε)) * Real.sigmoid (κ * cosineSim
g_data g_phy)` using exact cosine similarity. -/
noncomputable def cggsInstWeight (g_data g_phy : E) (κ ε : ℝ) : ℝ :=
  (‖g_data‖ / (‖g_phy‖ + ε)) * Real.sigmoid (κ * cosineSim g_data g_phy)

/-- Definitional unfolding of `cggsInstWeight`. -/
theorem cggsInstWeight_def (g_data g_phy : E) (κ ε : ℝ) :
    cggsInstWeight g_data g_phy κ ε =
      (‖g_data‖ / (‖g_phy‖ + ε)) * Real.sigmoid (κ * cosineSim g_data g_phy) :=
  rfl

/-- Instantaneous CGGS weight vanishes whenever `g_data = 0`. -/
@[simp]
theorem cggsInstWeight_zero_left (g_phy : E) (κ ε : ℝ) :
    cggsInstWeight (0 : E) g_phy κ ε = 0 := by
  simp [cggsInstWeight_def]

/-- Regularized instantaneous CGGS physics weight using `regCosineSim g_data g_phy ε`. -/
noncomputable def cggsRegInstWeight (g_data g_phy : E) (κ ε : ℝ) : ℝ :=
  (‖g_data‖ / (‖g_phy‖ + ε)) * Real.sigmoid (κ * regCosineSim g_data g_phy ε)

/-- Definitional unfolding of `cggsRegInstWeight`. -/
theorem cggsRegInstWeight_def (g_data g_phy : E) (κ ε : ℝ) :
    cggsRegInstWeight g_data g_phy κ ε =
      (‖g_data‖ / (‖g_phy‖ + ε)) * Real.sigmoid (κ * regCosineSim g_data g_phy ε) :=
  rfl

/-- Regularized instantaneous CGGS weight vanishes whenever `g_data = 0`. -/
@[simp]
theorem cggsRegInstWeight_zero_left (g_phy : E) (κ ε : ℝ) :
    cggsRegInstWeight (0 : E) g_phy κ ε = 0 := by
  simp [cggsRegInstWeight_def]

/-- When `ε ≤ ‖g_data‖ * ‖g_phy‖`, `cggsRegInstWeight` equals `cggsInstWeight`. -/
theorem cggsRegInstWeight_eq_cggsInstWeight_of_le {g_data g_phy : E} {κ ε : ℝ}
    (hle : ε ≤ ‖g_data‖ * ‖g_phy‖) :
    cggsRegInstWeight g_data g_phy κ ε = cggsInstWeight g_data g_phy κ ε := by
  rw [cggsRegInstWeight_def, cggsInstWeight_def, regCosineSim_eq_cosineSim_of_le hle]

/-- Core instantaneous CGGS update direction `g_data + cggsInstWeight g_data g_phy κ ε • g_phy`. -/
noncomputable def cggsCoreDir (g_data g_phy : E) (κ ε : ℝ) : E :=
  g_data + cggsInstWeight g_data g_phy κ ε • g_phy

/-- Definitional unfolding of `cggsCoreDir`. -/
theorem cggsCoreDir_def (g_data g_phy : E) (κ ε : ℝ) :
    cggsCoreDir g_data g_phy κ ε = g_data + cggsInstWeight g_data g_phy κ ε • g_phy :=
  rfl

/-- Regularized core CGGS update direction `g_data + cggsRegInstWeight g_data g_phy κ ε • g_phy`. -/
noncomputable def cggsRegCoreDir (g_data g_phy : E) (κ ε : ℝ) : E :=
  g_data + cggsRegInstWeight g_data g_phy κ ε • g_phy

/-- Definitional unfolding of `cggsRegCoreDir`. -/
theorem cggsRegCoreDir_def (g_data g_phy : E) (κ ε : ℝ) :
    cggsRegCoreDir g_data g_phy κ ε = g_data + cggsRegInstWeight g_data g_phy κ ε • g_phy :=
  rfl

/-- When `ε ≤ ‖g_data‖ * ‖g_phy‖`, `cggsRegCoreDir` equals `cggsCoreDir`. -/
theorem cggsRegCoreDir_eq_cggsCoreDir_of_le {g_data g_phy : E} {κ ε : ℝ}
    (hle : ε ≤ ‖g_data‖ * ‖g_phy‖) :
    cggsRegCoreDir g_data g_phy κ ε = cggsCoreDir g_data g_phy κ ε := by
  rw [cggsRegCoreDir_def, cggsCoreDir_def, cggsRegInstWeight_eq_cggsInstWeight_of_le hle]

/-- Full update direction incorporating the logical constraint gradient:
`g_data + lamPhy • g_phy + lamLogic • g_logic`. -/
def cggsLogicDir (g_data g_phy g_logic : E) (lamPhy lamLogic : ℝ) : E :=
  g_data + lamPhy • g_phy + lamLogic • g_logic

/-- Definitional unfolding of `cggsLogicDir`. -/
theorem cggsLogicDir_def (g_data g_phy g_logic : E) (lamPhy lamLogic : ℝ) :
    cggsLogicDir g_data g_phy g_logic lamPhy lamLogic =
      g_data + lamPhy • g_phy + lamLogic • g_logic :=
  rfl

/-- Single exponential moving average (EMA) step `α * lamPrev + (1 - α) * lamInst`. -/
def cggsEmaWeight (α lamPrev lamInst : ℝ) : ℝ :=
  α * lamPrev + (1 - α) * lamInst

/-- Definitional unfolding of `cggsEmaWeight`. -/
theorem cggsEmaWeight_def (α lamPrev lamInst : ℝ) :
    cggsEmaWeight α lamPrev lamInst = α * lamPrev + (1 - α) * lamInst :=
  rfl

/-- EMA weight sequence starting from `lam0` and updating by `cggsEmaWeight α _ (lamInst t)`. -/
def cggsEmaWeightSeq (lamInst : ℕ → ℝ) (α lam0 : ℝ) : ℕ → ℝ
  | 0 => lam0
  | t + 1 => cggsEmaWeight α (cggsEmaWeightSeq lamInst α lam0 t) (lamInst t)

/-- Base case `cggsEmaWeightSeq lamInst α lam0 0 = lam0`. -/
@[simp]
theorem cggsEmaWeightSeq_zero (lamInst : ℕ → ℝ) (α lam0 : ℝ) :
    cggsEmaWeightSeq lamInst α lam0 0 = lam0 :=
  rfl

/-- Recursive step for `cggsEmaWeightSeq`. -/
@[simp]
theorem cggsEmaWeightSeq_succ (lamInst : ℕ → ℝ) (α lam0 : ℝ) (t : ℕ) :
    cggsEmaWeightSeq lamInst α lam0 (t + 1) =
      cggsEmaWeight α (cggsEmaWeightSeq lamInst α lam0 t) (lamInst t) :=
  rfl

/-- Pure instantaneous CGGS optimization trajectory `θ_{t+1} = θ_t - η • cggsCoreDir ...`. -/
noncomputable def cggsCoreTraj (gradData gradPhy : E → E) (η κ ε : ℝ) (θ0 : E) : ℕ → E
  | 0 => θ0
  | t + 1 =>
    let θ := cggsCoreTraj gradData gradPhy η κ ε θ0 t
    θ - η • cggsCoreDir (gradData θ) (gradPhy θ) κ ε

/-- Initial iterate of `cggsCoreTraj`. -/
@[simp]
theorem cggsCoreTraj_zero (gradData gradPhy : E → E) (η κ ε : ℝ) (θ0 : E) :
    cggsCoreTraj gradData gradPhy η κ ε θ0 0 = θ0 :=
  rfl

/-- Step relation for `cggsCoreTraj`. -/
theorem cggsCoreTraj_succ (gradData gradPhy : E → E) (η κ ε : ℝ) (θ0 : E) (t : ℕ) :
    cggsCoreTraj gradData gradPhy η κ ε θ0 (t + 1) =
      cggsCoreTraj gradData gradPhy η κ ε θ0 t -
        η • cggsCoreDir (gradData (cggsCoreTraj gradData gradPhy η κ ε θ0 t))
          (gradPhy (cggsCoreTraj gradData gradPhy η κ ε θ0 t)) κ ε :=
  rfl

/-- Full CGGS optimization trajectory maintaining parameter iterates `θ_t` and EMA weights
`lam_t`, using `regCosineSim` and fixed logical weight `lamLogic`. -/
noncomputable def cggsAlgTraj (gradData gradPhy gradLogic : E → E)
    (η κ α ε lamLogic lam0 : ℝ) (θ0 : E) : ℕ → E × ℝ
  | 0 => (θ0, lam0)
  | t + 1 =>
    let state := cggsAlgTraj gradData gradPhy gradLogic η κ α ε lamLogic lam0 θ0 t
    let lamNext := cggsEmaWeight α state.2
      (cggsRegInstWeight (gradData state.1) (gradPhy state.1) κ ε)
    let dir := cggsLogicDir (gradData state.1) (gradPhy state.1) (gradLogic state.1)
      lamNext lamLogic
    (state.1 - η • dir, lamNext)

/-- Initial state `(θ0, lam0)` of `cggsAlgTraj`. -/
@[simp]
theorem cggsAlgTraj_zero (gradData gradPhy gradLogic : E → E)
    (η κ α ε lamLogic lam0 : ℝ) (θ0 : E) :
    cggsAlgTraj gradData gradPhy gradLogic η κ α ε lamLogic lam0 θ0 0 = (θ0, lam0) :=
  rfl

/-- Step relation for `cggsAlgTraj`. -/
theorem cggsAlgTraj_succ (gradData gradPhy gradLogic : E → E)
    (η κ α ε lamLogic lam0 : ℝ) (θ0 : E) (t : ℕ) :
    cggsAlgTraj gradData gradPhy gradLogic η κ α ε lamLogic lam0 θ0 (t + 1) =
      let state := cggsAlgTraj gradData gradPhy gradLogic η κ α ε lamLogic lam0 θ0 t
      let lamNext := cggsEmaWeight α state.2
        (cggsRegInstWeight (gradData state.1) (gradPhy state.1) κ ε)
      let dir := cggsLogicDir (gradData state.1) (gradPhy state.1) (gradLogic state.1)
        lamNext lamLogic
      (state.1 - η • dir, lamNext) :=
  rfl

/-- The weight component of `cggsAlgTraj` equals `cggsEmaWeightSeq` applied to the regularized
instantaneous weights along the trajectory. -/
theorem cggsAlgTraj_snd_eq_ema (gradData gradPhy gradLogic : E → E)
    (η κ α ε lamLogic lam0 : ℝ) (θ0 : E) (t : ℕ) :
    (cggsAlgTraj gradData gradPhy gradLogic η κ α ε lamLogic lam0 θ0 t).2 =
      cggsEmaWeightSeq
        (fun s ↦
          let θ := (cggsAlgTraj gradData gradPhy gradLogic η κ α ε lamLogic lam0 θ0 s).1
          cggsRegInstWeight (gradData θ) (gradPhy θ) κ ε)
        α lam0 t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [cggsAlgTraj_succ, ih]

/-- When `α = 0`, `lamLogic = 0`, and `ε ≤ ‖gradData θ_t‖ * ‖gradPhy θ_t‖` along the trajectory,
the parameter component of `cggsAlgTraj` coincides with `cggsCoreTraj`. -/
theorem cggsAlgTraj_fst_eq_coreTraj {gradData gradPhy gradLogic : E → E}
    {η κ ε lam0 : ℝ} {θ0 : E}
    (hle : ∀ t : ℕ,
      ε ≤ ‖gradData (cggsCoreTraj gradData gradPhy η κ ε θ0 t)‖ *
        ‖gradPhy (cggsCoreTraj gradData gradPhy η κ ε θ0 t)‖) (t : ℕ) :
    (cggsAlgTraj gradData gradPhy gradLogic η κ 0 ε 0 lam0 θ0 t).1 =
      cggsCoreTraj gradData gradPhy η κ ε θ0 t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [cggsAlgTraj_succ, cggsCoreTraj_succ]
    simp only [ih, cggsEmaWeight_def, zero_mul, sub_zero, one_mul, zero_add, cggsLogicDir_def,
      zero_smul, add_zero]
    rw [cggsRegInstWeight_eq_cggsInstWeight_of_le (hle t), cggsCoreDir_def]

end Definitions

/-! ### Uniform boundedness of instantaneous and EMA weights -/

section Boundedness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Nonnegativity of `cggsInstWeight` whenever `0 ≤ ε`. -/
theorem cggsInstWeight_nonneg {g_data g_phy : E} {κ ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ cggsInstWeight g_data g_phy κ ε := by
  rw [cggsInstWeight_def]
  exact mul_nonneg (div_nonneg (norm_nonneg g_data) (add_nonneg (norm_nonneg g_phy) hε))
    (Real.sigmoid_nonneg _)

/-- Nonnegativity of `cggsRegInstWeight` whenever `0 ≤ ε`. -/
theorem cggsRegInstWeight_nonneg {g_data g_phy : E} {κ ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ cggsRegInstWeight g_data g_phy κ ε := by
  rw [cggsRegInstWeight_def]
  exact mul_nonneg (div_nonneg (norm_nonneg g_data) (add_nonneg (norm_nonneg g_phy) hε))
    (Real.sigmoid_nonneg _)

/-- Uniform boundedness of `cggsInstWeight`: when `0 < ε`, `0 < G`, and `‖g_data‖ ≤ G`,
`0 ≤ cggsInstWeight g_data g_phy κ ε < G / ε`. -/
theorem cggsInstWeight_bounds {g_data g_phy : E} {κ ε G : ℝ} (hε : 0 < ε) (hG : 0 < G)
    (hnorm : ‖g_data‖ ≤ G) :
    0 ≤ cggsInstWeight g_data g_phy κ ε ∧ cggsInstWeight g_data g_phy κ ε < G / ε := by
  refine ⟨cggsInstWeight_nonneg hε.le, ?_⟩
  rw [cggsInstWeight_def]
  have hden : ε ≤ ‖g_phy‖ + ε := le_add_of_nonneg_left (norm_nonneg g_phy)
  have hratio_le : ‖g_data‖ / (‖g_phy‖ + ε) ≤ G / ε :=
    div_le_div₀ hG.le hnorm hε hden
  by_cases hg : g_data = 0
  · subst hg
    simp only [norm_zero, zero_div, zero_mul]
    exact div_pos hG hε
  · have hratio_pos : 0 < ‖g_data‖ / (‖g_phy‖ + ε) :=
      div_pos (norm_pos_iff.mpr hg) (add_pos_of_nonneg_of_pos (norm_nonneg g_phy) hε)
    have hsig_lt : Real.sigmoid (κ * cosineSim g_data g_phy) < 1 := Real.sigmoid_lt_one _
    calc (‖g_data‖ / (‖g_phy‖ + ε)) * Real.sigmoid (κ * cosineSim g_data g_phy)
        < (‖g_data‖ / (‖g_phy‖ + ε)) * 1 := mul_lt_mul_of_pos_left hsig_lt hratio_pos
      _ = ‖g_data‖ / (‖g_phy‖ + ε) := mul_one _
      _ ≤ G / ε := hratio_le

/-- Uniform boundedness of `cggsRegInstWeight`: when `0 < ε`, `0 < G`, and `‖g_data‖ ≤ G`,
`0 ≤ cggsRegInstWeight g_data g_phy κ ε < G / ε`. -/
theorem cggsRegInstWeight_bounds {g_data g_phy : E} {κ ε G : ℝ} (hε : 0 < ε) (hG : 0 < G)
    (hnorm : ‖g_data‖ ≤ G) :
    0 ≤ cggsRegInstWeight g_data g_phy κ ε ∧ cggsRegInstWeight g_data g_phy κ ε < G / ε := by
  refine ⟨cggsRegInstWeight_nonneg hε.le, ?_⟩
  rw [cggsRegInstWeight_def]
  have hden : ε ≤ ‖g_phy‖ + ε := le_add_of_nonneg_left (norm_nonneg g_phy)
  have hratio_le : ‖g_data‖ / (‖g_phy‖ + ε) ≤ G / ε :=
    div_le_div₀ hG.le hnorm hε hden
  by_cases hg : g_data = 0
  · subst hg
    simp only [norm_zero, zero_div, zero_mul]
    exact div_pos hG hε
  · have hratio_pos : 0 < ‖g_data‖ / (‖g_phy‖ + ε) :=
      div_pos (norm_pos_iff.mpr hg) (add_pos_of_nonneg_of_pos (norm_nonneg g_phy) hε)
    have hsig_lt : Real.sigmoid (κ * regCosineSim g_data g_phy ε) < 1 := Real.sigmoid_lt_one _
    calc (‖g_data‖ / (‖g_phy‖ + ε)) * Real.sigmoid (κ * regCosineSim g_data g_phy ε)
        < (‖g_data‖ / (‖g_phy‖ + ε)) * 1 := mul_lt_mul_of_pos_left hsig_lt hratio_pos
      _ = ‖g_data‖ / (‖g_phy‖ + ε) := mul_one _
      _ ≤ G / ε := hratio_le

/-- Instantaneous weight vanishes when `g_data = 0`. -/
theorem cggsInstWeight_eq_zero_of_zero_left {g_data : E} (g_phy : E) (κ ε : ℝ)
    (hg : g_data = 0) :
    cggsInstWeight g_data g_phy κ ε = 0 := by
  subst hg
  exact cggsInstWeight_zero_left g_phy κ ε

/-- Positivity equivalence under positive denominator `0 < ‖g_phy‖ + ε`. -/
theorem cggsInstWeight_pos_iff_of_add_pos {g_data g_phy : E} {κ ε : ℝ}
    (hden : 0 < ‖g_phy‖ + ε) :
    0 < cggsInstWeight g_data g_phy κ ε ↔ g_data ≠ 0 := by
  rw [cggsInstWeight_def, mul_pos_iff_of_pos_right (Real.sigmoid_pos _),
    div_pos_iff_of_pos_right hden, norm_pos_iff]

/-- Exact strict-positivity characterization for `0 < ε`:
`0 < cggsInstWeight g_data g_phy κ ε ↔ g_data ≠ 0`. -/
theorem cggsInstWeight_pos_iff {g_data g_phy : E} {κ ε : ℝ} (hε : 0 < ε) :
    0 < cggsInstWeight g_data g_phy κ ε ↔ g_data ≠ 0 :=
  cggsInstWeight_pos_iff_of_add_pos (add_pos_of_nonneg_of_pos (norm_nonneg g_phy) hε)

/-- Unrolled geometric sum formula for the EMA weight sequence `cggsEmaWeightSeq`. -/
theorem cggsEmaWeightSeq_eq_unrolled (lamInst : ℕ → ℝ) (α lam0 : ℝ) (t : ℕ) :
    cggsEmaWeightSeq lamInst α lam0 t =
      α ^ t * lam0 + (1 - α) * ∑ k ∈ Finset.range t, α ^ (t - 1 - k) * lamInst k := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [cggsEmaWeightSeq_succ, cggsEmaWeight_def, ih, Finset.sum_range_succ]
    have hsum :
        α * ∑ k ∈ Finset.range t, α ^ (t - 1 - k) * lamInst k =
          ∑ k ∈ Finset.range t, α ^ (t - k) * lamInst k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < t := Finset.mem_range.mp hk
      have hpow : t - k = (t - 1 - k) + 1 := by omega
      rw [hpow, pow_succ', mul_assoc]
    have hcongr :
        ∑ k ∈ Finset.range t, α ^ (t + 1 - 1 - k) * lamInst k =
          ∑ k ∈ Finset.range t, α ^ (t - k) * lamInst k :=
      Finset.sum_congr rfl fun k _ ↦ by simp only [Nat.add_sub_cancel]
    have hself : t + 1 - 1 - t = 0 := by omega
    rw [hcongr, hself, pow_zero, one_mul, mul_add, ← mul_assoc, ← pow_succ', ← mul_assoc,
      mul_comm α (1 - α), mul_assoc (1 - α), hsum]
    ring

/-- Closed form of the EMA sequence for a constant input `fun _ ↦ B`. -/
theorem cggsEmaWeightSeq_const (B α lam0 : ℝ) (t : ℕ) :
    cggsEmaWeightSeq (fun _ ↦ B) α lam0 t = α ^ t * lam0 + (1 - α ^ t) * B := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [cggsEmaWeightSeq_succ, cggsEmaWeight_def, ih, pow_succ']
    ring

/-- Monotonicity of `cggsEmaWeightSeq` in the instantaneous weight sequence for `0 ≤ α ≤ 1`. -/
theorem cggsEmaWeightSeq_mono {lamInst₁ lamInst₂ : ℕ → ℝ} {α lam0 : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hle : ∀ t : ℕ, lamInst₁ t ≤ lamInst₂ t) (t : ℕ) :
    cggsEmaWeightSeq lamInst₁ α lam0 t ≤ cggsEmaWeightSeq lamInst₂ α lam0 t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [cggsEmaWeightSeq_succ, cggsEmaWeightSeq_succ, cggsEmaWeight_def, cggsEmaWeight_def]
    exact add_le_add (mul_le_mul_of_nonneg_left ih hα0)
      (mul_le_mul_of_nonneg_left (hle t) (sub_nonneg.mpr hα1))

/-- Geometric interpolation upper bound for `cggsEmaWeightSeq` under `0 ≤ α ≤ 1` and
`∀ t, lamInst t ≤ B`. -/
theorem cggsEmaWeightSeq_le_geom {lamInst : ℕ → ℝ} {α lam0 B : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hB : ∀ t : ℕ, lamInst t ≤ B) (t : ℕ) :
    cggsEmaWeightSeq lamInst α lam0 t ≤ α ^ t * lam0 + (1 - α ^ t) * B := by
  calc cggsEmaWeightSeq lamInst α lam0 t
      ≤ cggsEmaWeightSeq (fun _ ↦ B) α lam0 t := cggsEmaWeightSeq_mono hα0 hα1 hB t
    _ = α ^ t * lam0 + (1 - α ^ t) * B := cggsEmaWeightSeq_const B α lam0 t

/-- Uniform EMA bound: for `0 ≤ α < 1` and `∀ t, lamInst t ≤ B`,
`cggsEmaWeightSeq lamInst α lam0 t ≤ max lam0 B`. -/
theorem cggsEmaWeightSeq_le_max {lamInst : ℕ → ℝ} {α lam0 B : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hB : ∀ t : ℕ, lamInst t ≤ B) (t : ℕ) :
    cggsEmaWeightSeq lamInst α lam0 t ≤ max lam0 B := by
  have hpow0 : 0 ≤ α ^ t := pow_nonneg hα0 t
  have hpow1 : α ^ t ≤ 1 := pow_le_one₀ hα0 hα1.le
  calc cggsEmaWeightSeq lamInst α lam0 t
      ≤ α ^ t * lam0 + (1 - α ^ t) * B := cggsEmaWeightSeq_le_geom hα0 hα1.le hB t
    _ ≤ α ^ t * max lam0 B + (1 - α ^ t) * max lam0 B :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hpow0)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr hpow1))
    _ = max lam0 B := by ring

/-- Nonnegativity of `cggsEmaWeightSeq` when `0 ≤ α ≤ 1`, `0 ≤ lam0`, and `∀ t, 0 ≤ lamInst t`. -/
theorem cggsEmaWeightSeq_nonneg {lamInst : ℕ → ℝ} {α lam0 : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hlam0 : 0 ≤ lam0) (hnn : ∀ t : ℕ, 0 ≤ lamInst t) (t : ℕ) :
    0 ≤ cggsEmaWeightSeq lamInst α lam0 t := by
  induction t with
  | zero => exact hlam0
  | succ t ih =>
    rw [cggsEmaWeightSeq_succ, cggsEmaWeight_def]
    exact add_nonneg (mul_nonneg hα0 ih) (mul_nonneg (sub_nonneg.mpr hα1) (hnn t))

/-- Specialization of uniform EMA boundedness to `cggsAlgTraj` along a trajectory with
`‖gradData θ_t‖ ≤ G`. -/
theorem cggsAlgTraj_weight_bounds {gradData gradPhy gradLogic : E → E}
    {η κ α ε lamLogic lam0 G : ℝ} {θ0 : E}
    (hε : 0 < ε) (hG : 0 < G) (hα0 : 0 ≤ α) (hα1 : α < 1) (hlam0 : 0 ≤ lam0)
    (hgrad : ∀ t : ℕ,
      ‖gradData (cggsAlgTraj gradData gradPhy gradLogic η κ α ε lamLogic lam0 θ0 t).1‖ ≤ G)
    (t : ℕ) :
    0 ≤ (cggsAlgTraj gradData gradPhy gradLogic η κ α ε lamLogic lam0 θ0 t).2 ∧
      (cggsAlgTraj gradData gradPhy gradLogic η κ α ε lamLogic lam0 θ0 t).2 ≤
        max lam0 (G / ε) := by
  rw [cggsAlgTraj_snd_eq_ema]
  refine ⟨cggsEmaWeightSeq_nonneg hα0 hα1.le hlam0 (fun s ↦ cggsRegInstWeight_nonneg hε.le) t, ?_⟩
  exact cggsEmaWeightSeq_le_max hα0 hα1
    (fun s ↦ (cggsRegInstWeight_bounds hε hG (hgrad s)).2.le) t

end Boundedness

/-! ### Descent penalty constant `M_κ` and sufficient descent -/

section DescentConstant

/-- Conflict penalty function `s ↦ s / (1 + Real.exp (κ * s))` for gate sharpness `κ`. -/
noncomputable def cggsConflictCoeff (κ s : ℝ) : ℝ :=
  s / (1 + Real.exp (κ * s))

/-- Definitional unfolding of `cggsConflictCoeff`. -/
theorem cggsConflictCoeff_def (κ s : ℝ) :
    cggsConflictCoeff κ s = s / (1 + Real.exp (κ * s)) :=
  rfl

/-- Equivalence `s * Real.sigmoid (-κ * s) = cggsConflictCoeff κ s`. -/
theorem cggsConflictCoeff_eq_mul_sigmoid (κ s : ℝ) :
    s * Real.sigmoid (-κ * s) = cggsConflictCoeff κ s := by
  rw [cggsConflictCoeff_def, Real.sigmoid_def, neg_mul, neg_neg, div_eq_mul_inv]

/-- Continuity of `s ↦ cggsConflictCoeff κ s`. -/
theorem continuous_cggsConflictCoeff (κ : ℝ) : Continuous (cggsConflictCoeff κ) := by
  rw [show cggsConflictCoeff κ = fun s : ℝ ↦ s / (1 + Real.exp (κ * s)) from rfl]
  refine continuous_id.div (continuous_const.add (Real.continuous_exp.comp
    (continuous_const.mul continuous_id))) fun s ↦ ?_
  positivity

/-- Worst-case conflict penalty constant `M_κ = sSup (cggsConflictCoeff κ '' Set.Icc 0 1)`. -/
noncomputable def cggsMaxPenalty (κ : ℝ) : ℝ :=
  sSup (cggsConflictCoeff κ '' Set.Icc 0 1)

/-- Definitional unfolding of `cggsMaxPenalty`. -/
theorem cggsMaxPenalty_def (κ : ℝ) :
    cggsMaxPenalty κ = sSup (cggsConflictCoeff κ '' Set.Icc 0 1) :=
  rfl

/-- `cggsConflictCoeff κ` attains its maximum on `[0, 1]`. -/
theorem exists_isMaxOn_cggsConflictCoeff (κ : ℝ) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1, IsMaxOn (cggsConflictCoeff κ) (Set.Icc 0 1) s :=
  isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one)
    (continuous_cggsConflictCoeff κ).continuousOn

/-- Upper-boundedness of `cggsConflictCoeff κ '' Set.Icc 0 1`. -/
private lemma bddAbove_cggsConflictCoeff (κ : ℝ) :
    BddAbove (cggsConflictCoeff κ '' Set.Icc 0 1) := by
  obtain ⟨s₀, -, hs₀⟩ := exists_isMaxOn_cggsConflictCoeff κ
  refine ⟨cggsConflictCoeff κ s₀, ?_⟩
  rintro y ⟨s, hs, rfl⟩
  exact hs₀ hs

/-- Pointwise bound `cggsConflictCoeff κ s ≤ cggsMaxPenalty κ` for `s ∈ [0, 1]`. -/
theorem cggsConflictCoeff_le_cggsMaxPenalty {κ s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    cggsConflictCoeff κ s ≤ cggsMaxPenalty κ :=
  le_csSup (bddAbove_cggsConflictCoeff κ) (Set.mem_image_of_mem _ hs)

/-- Nonnegativity `0 ≤ cggsMaxPenalty κ` for all `κ : ℝ`. -/
theorem cggsMaxPenalty_nonneg (κ : ℝ) : 0 ≤ cggsMaxPenalty κ := by
  have h0 : cggsConflictCoeff κ 0 = 0 := by simp [cggsConflictCoeff_def]
  rw [← h0]
  exact cggsConflictCoeff_le_cggsMaxPenalty (Set.left_mem_Icc.mpr zero_le_one)

/-- Strict bound `cggsMaxPenalty κ < 1` for all `κ : ℝ` (including negative `κ`). -/
theorem cggsMaxPenalty_lt_one (κ : ℝ) : cggsMaxPenalty κ < 1 := by
  obtain ⟨s₀, hs₀, hmax⟩ := exists_isMaxOn_cggsConflictCoeff κ
  have hsup : cggsMaxPenalty κ ≤ cggsConflictCoeff κ s₀ := by
    refine csSup_le ((Set.nonempty_Icc.mpr zero_le_one).image _) ?_
    rintro y ⟨s, hs, rfl⟩
    exact hmax hs
  have hexp : 0 < Real.exp (κ * s₀) := Real.exp_pos _
  have hden : 0 < 1 + Real.exp (κ * s₀) := by linarith
  have hlt : cggsConflictCoeff κ s₀ < 1 := by
    rw [cggsConflictCoeff_def, div_lt_one hden]
    linarith [hs₀.2]
  exact hsup.trans_lt hlt

/-- Half-bound `cggsMaxPenalty κ ≤ 1 / 2` whenever `0 ≤ κ`. -/
theorem cggsMaxPenalty_le_half {κ : ℝ} (hκ : 0 ≤ κ) : cggsMaxPenalty κ ≤ 1 / 2 := by
  refine csSup_le ((Set.nonempty_Icc.mpr zero_le_one).image _) ?_
  rintro y ⟨s, hs, rfl⟩
  have hexp : 1 ≤ Real.exp (κ * s) := Real.one_le_exp (mul_nonneg hκ hs.1)
  have hden : (2 : ℝ) ≤ 1 + Real.exp (κ * s) := by linarith
  rw [cggsConflictCoeff_def]
  exact div_le_div₀ zero_le_one hs.2 (by norm_num) hden

/-- Numerical bound for benchmark sharpness `κ = 5`: `cggsMaxPenalty 5 < 3 / 50`. -/
theorem cggsMaxPenalty_five_lt : cggsMaxPenalty 5 < 3 / 50 := by
  obtain ⟨s₀, hs₀, hmax⟩ := exists_isMaxOn_cggsConflictCoeff 5
  have hsup : cggsMaxPenalty 5 ≤ cggsConflictCoeff 5 s₀ := by
    refine csSup_le ((Set.nonempty_Icc.mpr zero_le_one).image _) ?_
    rintro y ⟨s, hs, rfl⟩
    exact hmax hs
  have hlt : cggsConflictCoeff 5 s₀ < 3 / 50 := by
    set x : ℝ := 5 * s₀
    have hx : 0 ≤ x := mul_nonneg (by norm_num) hs₀.1
    have htaylor :
        (∑ i ∈ Finset.range 4, x ^ i / (i.factorial : ℝ)) ≤ Real.exp x :=
      Real.sum_le_exp_of_nonneg hx 4
    have hpoly_sum :
        ∑ i ∈ Finset.range 4, x ^ i / (i.factorial : ℝ) = 1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
      ring
    have hgap :
        0 < 1 + (1 + x + x ^ 2 / 2 + x ^ 3 / 6) - (10 / 3) * x := by
      have hid :
          1 + (1 + x + x ^ 2 / 2 + x ^ 3 / 6) - (10 / 3) * x =
            (x * (x - 4 / 3) ^ 2 + (17 / 3) * (x - 71 / 51) ^ 2 + 467 / 459) / 6 := by
        ring
      rw [hid]
      positivity
    have hexp_gt : (50 / 3) * s₀ < 1 + Real.exp (5 * s₀) := by
      change (50 / 3) * s₀ < 1 + Real.exp x
      have hx_eq : (50 / 3) * s₀ = (10 / 3) * x := by
        dsimp only [x]
        ring
      rw [hx_eq]
      linarith [htaylor, hpoly_sum]
    have hden : 0 < 1 + Real.exp (5 * s₀) := by positivity
    rw [cggsConflictCoeff_def, div_lt_iff₀ hden]
    linarith
  exact hsup.trans_lt hlt

/-- Numerical gate suppression at complete conflict for `κ = 5`:
`Real.sigmoid (-5) < 7 / 1000`. -/
theorem sigmoid_neg_five_lt : Real.sigmoid (-5) < 7 / 1000 := by
  rw [Real.sigmoid_def, neg_neg]
  have hpow : (2.7 : ℝ) ^ 5 < (Real.exp 1) ^ 5 := by
    refine pow_lt_pow_left₀ (lt_trans (by norm_num) Real.exp_one_gt_d9) (by norm_num) (by norm_num)
  have hexp5 : (Real.exp 1) ^ 5 = Real.exp 5 := by
    rw [← Real.exp_nat_mul 1 5]
    norm_num
  have hden_lt : (1000 / 7 : ℝ) < 1 + Real.exp 5 := by
    rw [← hexp5]
    have hnum : (1000 / 7 : ℝ) < 1 + (2.7 : ℝ) ^ 5 := by norm_num
    linarith
  have hden_pos : 0 < 1 + Real.exp 5 := by positivity
  rw [← one_div, div_lt_iff₀ hden_pos]
  linarith

section DescentInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Sufficient descent inner-product inequality for `cggsCoreDir` valid unconditionally for all
`0 ≤ ε` and all `g_data, g_phy : E`:
`(1 - cggsMaxPenalty κ) * ‖g_data‖ ^ 2 ≤ ⟪cggsCoreDir g_data g_phy κ ε, g_data⟫_ℝ`. -/
theorem cggsCoreDir_inner_ge {ε : ℝ} (hε : 0 ≤ ε) (g_data g_phy : E) (κ : ℝ) :
    (1 - cggsMaxPenalty κ) * ‖g_data‖ ^ 2 ≤ ⟪cggsCoreDir g_data g_phy κ ε, g_data⟫_ℝ := by
  rw [cggsCoreDir_def, inner_add_left, real_inner_self_eq_norm_sq, real_inner_smul_left]
  by_cases hinner : 0 ≤ ⟪g_data, g_phy⟫_ℝ
  · have hterm : 0 ≤ cggsInstWeight g_data g_phy κ ε * ⟪g_phy, g_data⟫_ℝ :=
      mul_nonneg (cggsInstWeight_nonneg hε) (by rwa [real_inner_comm])
    have hpen : (1 - cggsMaxPenalty κ) * ‖g_data‖ ^ 2 ≤ ‖g_data‖ ^ 2 := by
      have h1 : 1 - cggsMaxPenalty κ ≤ 1 := sub_le_self 1 (cggsMaxPenalty_nonneg κ)
      simpa using mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖g_data‖)
    linarith
  · push Not at hinner
    have hg_data : g_data ≠ 0 := by
      intro h0
      simp [h0] at hinner
    have hg_phy : g_phy ≠ 0 := by
      intro h0
      simp [h0] at hinner
    have hnorm_phy : 0 < ‖g_phy‖ := norm_pos_iff.mpr hg_phy
    have hden_pos : 0 < ‖g_phy‖ + ε := add_pos_of_pos_of_nonneg hnorm_phy hε
    set s : ℝ := -cosineSim g_data g_phy
    have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := by
      have hneg := (isConflicting_iff_inner_neg.mpr hinner).le
      have hge := neg_one_le_cosineSim g_data g_phy
      exact ⟨neg_nonneg.mpr hneg, by linarith⟩
    have hinner_eq : ⟪g_phy, g_data⟫_ℝ = -s * (‖g_data‖ * ‖g_phy‖) := by
      rw [real_inner_comm, inner_eq_cosineSim_mul_norms]
      simp [s]
    have hprod_eq :
        cggsInstWeight g_data g_phy κ ε * ⟪g_phy, g_data⟫_ℝ =
          -((‖g_phy‖ / (‖g_phy‖ + ε)) * cggsConflictCoeff κ s * ‖g_data‖ ^ 2) := by
      rw [cggsInstWeight_def, hinner_eq, show cosineSim g_data g_phy = -s by simp [s],
        show κ * -s = -κ * s by ring, cggsConflictCoeff_eq_mul_sigmoid κ s |>.symm]
      ring
    have hratio_nn : 0 ≤ ‖g_phy‖ / (‖g_phy‖ + ε) := div_nonneg hnorm_phy.le hden_pos.le
    have hratio_le : ‖g_phy‖ / (‖g_phy‖ + ε) ≤ 1 :=
      div_le_one_of_le₀ (le_add_of_nonneg_right hε) hden_pos.le
    have hcoeff_nn : 0 ≤ cggsConflictCoeff κ s :=
      div_nonneg hs_mem.1 (by positivity)
    have hcoeff_le : cggsConflictCoeff κ s ≤ cggsMaxPenalty κ :=
      cggsConflictCoeff_le_cggsMaxPenalty hs_mem
    have hmul_le : (‖g_phy‖ / (‖g_phy‖ + ε)) * cggsConflictCoeff κ s ≤ cggsMaxPenalty κ := by
      calc (‖g_phy‖ / (‖g_phy‖ + ε)) * cggsConflictCoeff κ s
          ≤ 1 * cggsConflictCoeff κ s := mul_le_mul_of_nonneg_right hratio_le hcoeff_nn
        _ ≤ cggsMaxPenalty κ := by simpa using hcoeff_le
    have hbound :
        (‖g_phy‖ / (‖g_phy‖ + ε)) * cggsConflictCoeff κ s * ‖g_data‖ ^ 2 ≤
          cggsMaxPenalty κ * ‖g_data‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hmul_le (sq_nonneg ‖g_data‖)
    rw [hprod_eq]
    linarith

/-- Step-size norm bound `‖cggsCoreDir g_data g_phy κ ε‖ ≤ 2 * ‖g_data‖` for `0 ≤ ε`. -/
theorem norm_cggsCoreDir_le {ε : ℝ} (hε : 0 ≤ ε) (g_data g_phy : E) (κ : ℝ) :
    ‖cggsCoreDir g_data g_phy κ ε‖ ≤ 2 * ‖g_data‖ := by
  rw [cggsCoreDir_def]
  have hwt_nn : 0 ≤ cggsInstWeight g_data g_phy κ ε := cggsInstWeight_nonneg hε
  have hratio_le : ‖g_phy‖ / (‖g_phy‖ + ε) ≤ 1 :=
    div_le_one_of_le₀ (le_add_of_nonneg_right hε) (add_nonneg (norm_nonneg g_phy) hε)
  have hsig_le : Real.sigmoid (κ * cosineSim g_data g_phy) ≤ 1 := Real.sigmoid_le_one _
  have hwt_mul_le : cggsInstWeight g_data g_phy κ ε * ‖g_phy‖ ≤ ‖g_data‖ := by
    rw [cggsInstWeight_def]
    have hre :
        (‖g_data‖ / (‖g_phy‖ + ε)) * Real.sigmoid (κ * cosineSim g_data g_phy) * ‖g_phy‖ =
          ‖g_data‖ * ((‖g_phy‖ / (‖g_phy‖ + ε)) * Real.sigmoid (κ * cosineSim g_data g_phy)) := by
      ring
    rw [hre]
    have hfac_le :
        (‖g_phy‖ / (‖g_phy‖ + ε)) * Real.sigmoid (κ * cosineSim g_data g_phy) ≤ 1 := by
      calc (‖g_phy‖ / (‖g_phy‖ + ε)) * Real.sigmoid (κ * cosineSim g_data g_phy)
          ≤ 1 * 1 := mul_le_mul hratio_le hsig_le (Real.sigmoid_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    simpa using mul_le_mul_of_nonneg_left hfac_le (norm_nonneg g_data)
  calc ‖g_data + cggsInstWeight g_data g_phy κ ε • g_phy‖
      ≤ ‖g_data‖ + ‖cggsInstWeight g_data g_phy κ ε • g_phy‖ := norm_add_le _ _
    _ = ‖g_data‖ + cggsInstWeight g_data g_phy κ ε * ‖g_phy‖ := by
        rw [norm_smul, Real.norm_of_nonneg hwt_nn]
    _ ≤ ‖g_data‖ + ‖g_data‖ := add_le_add_right hwt_mul_le _
    _ = 2 * ‖g_data‖ := by ring

/-- Strict step-size norm bound `‖cggsCoreDir g_data g_phy κ ε‖ < 2 * ‖g_data‖` whenever
`0 < ε` and `g_data ≠ 0`. -/
theorem norm_cggsCoreDir_lt_two_mul {ε : ℝ} (hε : 0 < ε) {g_data : E} (hg : g_data ≠ 0)
    (g_phy : E) (κ : ℝ) :
    ‖cggsCoreDir g_data g_phy κ ε‖ < 2 * ‖g_data‖ := by
  rw [cggsCoreDir_def]
  have hwt_nn : 0 ≤ cggsInstWeight g_data g_phy κ ε := cggsInstWeight_nonneg hε.le
  have hden_pos : 0 < ‖g_phy‖ + ε := add_pos_of_nonneg_of_pos (norm_nonneg g_phy) hε
  have hratio_nn : 0 ≤ ‖g_phy‖ / (‖g_phy‖ + ε) := div_nonneg (norm_nonneg g_phy) hden_pos.le
  have hratio_le : ‖g_phy‖ / (‖g_phy‖ + ε) ≤ 1 :=
    div_le_one_of_le₀ (le_add_of_nonneg_right hε.le) hden_pos.le
  have hsig_lt : Real.sigmoid (κ * cosineSim g_data g_phy) < 1 := Real.sigmoid_lt_one _
  have hfac_lt : (‖g_phy‖ / (‖g_phy‖ + ε)) * Real.sigmoid (κ * cosineSim g_data g_phy) < 1 := by
    calc (‖g_phy‖ / (‖g_phy‖ + ε)) * Real.sigmoid (κ * cosineSim g_data g_phy)
        ≤ 1 * Real.sigmoid (κ * cosineSim g_data g_phy) :=
          mul_le_mul_of_nonneg_right hratio_le (Real.sigmoid_nonneg _)
      _ = Real.sigmoid (κ * cosineSim g_data g_phy) := one_mul _
      _ < 1 := hsig_lt
  have hwt_mul_lt : cggsInstWeight g_data g_phy κ ε * ‖g_phy‖ < ‖g_data‖ := by
    rw [cggsInstWeight_def]
    have hre :
        (‖g_data‖ / (‖g_phy‖ + ε)) * Real.sigmoid (κ * cosineSim g_data g_phy) * ‖g_phy‖ =
          ‖g_data‖ * ((‖g_phy‖ / (‖g_phy‖ + ε)) * Real.sigmoid (κ * cosineSim g_data g_phy)) := by
      ring
    rw [hre]
    simpa using mul_lt_mul_of_pos_left hfac_lt (norm_pos_iff.mpr hg)
  calc ‖g_data + cggsInstWeight g_data g_phy κ ε • g_phy‖
      ≤ ‖g_data‖ + ‖cggsInstWeight g_data g_phy κ ε • g_phy‖ := norm_add_le _ _
    _ = ‖g_data‖ + cggsInstWeight g_data g_phy κ ε * ‖g_phy‖ := by
        rw [norm_smul, Real.norm_of_nonneg hwt_nn]
    _ < ‖g_data‖ + ‖g_data‖ := add_lt_add_right hwt_mul_lt _
    _ = 2 * ‖g_data‖ := by ring

/-- Sufficient descent inner-product inequality for `cggsRegCoreDir` when `0 ≤ ε` and
`ε ≤ ‖g_data‖ * ‖g_phy‖`. -/
theorem cggsRegCoreDir_inner_ge_of_le_mul_norms {ε : ℝ} (hε : 0 ≤ ε) {g_data g_phy : E}
    (hle : ε ≤ ‖g_data‖ * ‖g_phy‖) (κ : ℝ) :
    (1 - cggsMaxPenalty κ) * ‖g_data‖ ^ 2 ≤ ⟪cggsRegCoreDir g_data g_phy κ ε, g_data⟫_ℝ := by
  rw [cggsRegCoreDir_eq_cggsCoreDir_of_le hle]
  exact cggsCoreDir_inner_ge hε g_data g_phy κ

/-- Unconditional half-descent inequality for `cggsRegCoreDir` when `0 ≤ ε` and `0 ≤ κ`:
`(1 / 2) * ‖g_data‖ ^ 2 ≤ ⟪cggsRegCoreDir g_data g_phy κ ε, g_data⟫_ℝ`. -/
theorem cggsRegCoreDir_inner_ge_half {ε κ : ℝ} (hε : 0 ≤ ε) (hκ : 0 ≤ κ) (g_data g_phy : E) :
    (1 / 2 : ℝ) * ‖g_data‖ ^ 2 ≤ ⟪cggsRegCoreDir g_data g_phy κ ε, g_data⟫_ℝ := by
  rw [cggsRegCoreDir_def, inner_add_left, real_inner_self_eq_norm_sq, real_inner_smul_left]
  by_cases hinner : 0 ≤ ⟪g_data, g_phy⟫_ℝ
  · have hterm : 0 ≤ cggsRegInstWeight g_data g_phy κ ε * ⟪g_phy, g_data⟫_ℝ :=
      mul_nonneg (cggsRegInstWeight_nonneg hε) (by rwa [real_inner_comm])
    have hhalf : (1 / 2 : ℝ) * ‖g_data‖ ^ 2 ≤ ‖g_data‖ ^ 2 := by nlinarith [sq_nonneg ‖g_data‖]
    linarith
  · push Not at hinner
    have hden_pos : 0 ≤ max (‖g_data‖ * ‖g_phy‖) ε := le_max_of_le_right hε
    have hreg_nonpos : regCosineSim g_data g_phy ε ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hinner.le hden_pos
    have hsig_le : Real.sigmoid (κ * regCosineSim g_data g_phy ε) ≤ 1 / 2 := by
      have harg : κ * regCosineSim g_data g_phy ε ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hκ hreg_nonpos
      simpa using Real.sigmoid_le harg
    have hcs : -⟪g_phy, g_data⟫_ℝ ≤ ‖g_phy‖ * ‖g_data‖ := by
      have hle := (abs_le.mp (abs_real_inner_le_norm g_phy g_data)).1
      linarith
    have hratio_nn : 0 ≤ ‖g_data‖ / (‖g_phy‖ + ε) :=
      div_nonneg (norm_nonneg g_data) (add_nonneg (norm_nonneg g_phy) hε)
    have hphy_le : ‖g_phy‖ / (‖g_phy‖ + ε) ≤ 1 :=
      div_le_one_of_le₀ (le_add_of_nonneg_right hε) (add_nonneg (norm_nonneg g_phy) hε)
    have hneg_nn : 0 ≤ -⟪g_phy, g_data⟫_ℝ := by
      rw [real_inner_comm]
      exact neg_nonneg.mpr hinner.le
    have hneg_prod_le :
        -(cggsRegInstWeight g_data g_phy κ ε * ⟪g_phy, g_data⟫_ℝ) ≤ (1 / 2 : ℝ) * ‖g_data‖ ^ 2 := by
      calc -(cggsRegInstWeight g_data g_phy κ ε * ⟪g_phy, g_data⟫_ℝ)
          = (‖g_data‖ / (‖g_phy‖ + ε)) * Real.sigmoid (κ * regCosineSim g_data g_phy ε) *
              (-⟪g_phy, g_data⟫_ℝ) := by
            rw [cggsRegInstWeight_def]
            ring
        _ ≤ (‖g_data‖ / (‖g_phy‖ + ε)) * (1 / 2 : ℝ) * (‖g_phy‖ * ‖g_data‖) := by
            have h1 :
                (‖g_data‖ / (‖g_phy‖ + ε)) * Real.sigmoid (κ * regCosineSim g_data g_phy ε) ≤
                  (‖g_data‖ / (‖g_phy‖ + ε)) * (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_left hsig_le hratio_nn
            exact mul_le_mul h1 hcs hneg_nn (mul_nonneg hratio_nn (by norm_num))
        _ = (1 / 2 : ℝ) * (‖g_phy‖ / (‖g_phy‖ + ε)) * ‖g_data‖ ^ 2 := by ring
        _ ≤ (1 / 2 : ℝ) * 1 * ‖g_data‖ ^ 2 := by
            gcongr
        _ = (1 / 2 : ℝ) * ‖g_data‖ ^ 2 := by ring
    linarith

/-- Step-size norm bound `‖cggsRegCoreDir g_data g_phy κ ε‖ ≤ 2 * ‖g_data‖` for `0 ≤ ε`. -/
theorem norm_cggsRegCoreDir_le {ε : ℝ} (hε : 0 ≤ ε) (g_data g_phy : E) (κ : ℝ) :
    ‖cggsRegCoreDir g_data g_phy κ ε‖ ≤ 2 * ‖g_data‖ := by
  rw [cggsRegCoreDir_def]
  have hwt_nn : 0 ≤ cggsRegInstWeight g_data g_phy κ ε := cggsRegInstWeight_nonneg hε
  have hratio_le : ‖g_phy‖ / (‖g_phy‖ + ε) ≤ 1 :=
    div_le_one_of_le₀ (le_add_of_nonneg_right hε) (add_nonneg (norm_nonneg g_phy) hε)
  have hsig_le : Real.sigmoid (κ * regCosineSim g_data g_phy ε) ≤ 1 := Real.sigmoid_le_one _
  have hwt_mul_le : cggsRegInstWeight g_data g_phy κ ε * ‖g_phy‖ ≤ ‖g_data‖ := by
    rw [cggsRegInstWeight_def]
    have hre :
        (‖g_data‖ / (‖g_phy‖ + ε)) * Real.sigmoid (κ * regCosineSim g_data g_phy ε) * ‖g_phy‖ =
          ‖g_data‖ *
            ((‖g_phy‖ / (‖g_phy‖ + ε)) * Real.sigmoid (κ * regCosineSim g_data g_phy ε)) := by
      ring
    rw [hre]
    have hfac_le :
        (‖g_phy‖ / (‖g_phy‖ + ε)) * Real.sigmoid (κ * regCosineSim g_data g_phy ε) ≤ 1 := by
      calc (‖g_phy‖ / (‖g_phy‖ + ε)) * Real.sigmoid (κ * regCosineSim g_data g_phy ε)
          ≤ 1 * 1 := mul_le_mul hratio_le hsig_le (Real.sigmoid_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    simpa using mul_le_mul_of_nonneg_left hfac_le (norm_nonneg g_data)
  calc ‖g_data + cggsRegInstWeight g_data g_phy κ ε • g_phy‖
      ≤ ‖g_data‖ + ‖cggsRegInstWeight g_data g_phy κ ε • g_phy‖ := norm_add_le _ _
    _ = ‖g_data‖ + cggsRegInstWeight g_data g_phy κ ε * ‖g_phy‖ := by
        rw [norm_smul, Real.norm_of_nonneg hwt_nn]
    _ ≤ ‖g_data‖ + ‖g_data‖ := add_le_add_right hwt_mul_le _
    _ = 2 * ‖g_data‖ := by ring

end DescentInner

end DescentConstant

/-! ### Non-convex convergence rate for CGGS -/

section Convergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One-step descent inequality for pure instantaneous CGGS updates on an `L`-smooth objective
`lData` with `0 ≤ ε`, `0 ≤ η`, and `4 * L * η ≤ 1 - cggsMaxPenalty κ`. -/
theorem cggs_one_step_descent {L η κ ε : ℝ} {lData : E → ℝ} {gradData gradPhy : E → E}
    (hSmooth : TauCeti.HasLipschitzGrad L lData gradData) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hstep : 4 * L * η ≤ 1 - cggsMaxPenalty κ) (θ : E) :
    lData (θ - η • cggsCoreDir (gradData θ) (gradPhy θ) κ ε) ≤
      lData θ - ((1 - cggsMaxPenalty κ) * η / 2) * ‖gradData θ‖ ^ 2 := by
  set d := cggsCoreDir (gradData θ) (gradPhy θ) κ ε
  have hdesc := PaperLib.Optimization.HasLipschitzGrad.apply_sub_smul_le hSmooth θ d η
  have hinner : (1 - cggsMaxPenalty κ) * ‖gradData θ‖ ^ 2 ≤ ⟪gradData θ, d⟫_ℝ := by
    rw [real_inner_comm]
    exact cggsCoreDir_inner_ge hε (gradData θ) (gradPhy θ) κ
  have hnorm_d : ‖d‖ ≤ 2 * ‖gradData θ‖ := norm_cggsCoreDir_le hε (gradData θ) (gradPhy θ) κ
  have hnorm_sq : ‖d‖ ^ 2 ≤ 4 * ‖gradData θ‖ ^ 2 := by
    nlinarith [norm_nonneg d, norm_nonneg (gradData θ)]
  have h1 : -η * ⟪gradData θ, d⟫_ℝ ≤ -η * ((1 - cggsMaxPenalty κ) * ‖gradData θ‖ ^ 2) := by
    nlinarith
  have h2 : L / 2 * η ^ 2 * ‖d‖ ^ 2 ≤ L / 2 * η ^ 2 * (4 * ‖gradData θ‖ ^ 2) := by
    gcongr
    exact mul_nonneg (div_nonneg hSmooth.nonneg (by norm_num)) (sq_nonneg η)
  have hcomb :
      lData (θ - η • d) ≤
        lData θ - η * ((1 - cggsMaxPenalty κ) - 2 * L * η) * ‖gradData θ‖ ^ 2 := by
    linarith
  have hcoef :
      ((1 - cggsMaxPenalty κ) * η / 2) * ‖gradData θ‖ ^ 2 ≤
        η * ((1 - cggsMaxPenalty κ) - 2 * L * η) * ‖gradData θ‖ ^ 2 := by
    have hc : (1 - cggsMaxPenalty κ) / 2 ≤ (1 - cggsMaxPenalty κ) - 2 * L * η := by linarith
    have hc' := mul_le_mul_of_nonneg_left hc hη
    have hsq := mul_le_mul_of_nonneg_right hc' (sq_nonneg ‖gradData θ‖)
    nlinarith
  linarith

/-- Telescoping squared-gradient sum bound along `cggsCoreTraj` over `T` steps. -/
theorem cggs_sum_grad_norm_sq_le {L η κ ε : ℝ} {lData : E → ℝ} {gradData gradPhy : E → E}
    (hSmooth : TauCeti.HasLipschitzGrad L lData gradData) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hstep : 4 * L * η ≤ 1 - cggsMaxPenalty κ) (θ0 : E) (T : ℕ) :
    ((1 - cggsMaxPenalty κ) * η / 2) *
        ∑ t ∈ Finset.range T, ‖gradData (cggsCoreTraj gradData gradPhy η κ ε θ0 t)‖ ^ 2 ≤
      lData θ0 - lData (cggsCoreTraj gradData gradPhy η κ ε θ0 T) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, mul_add, cggsCoreTraj_succ]
    have h1 := cggs_one_step_descent hSmooth hε hη hstep (gradPhy := gradPhy)
      (cggsCoreTraj gradData gradPhy η κ ε θ0 T)
    linarith

/-- Convergence rate of `cggsCoreTraj` under `0 < η`, `4 * L * η ≤ 1 - cggsMaxPenalty κ`,
and `0 < T` (valid including `L = 0`). -/
theorem cggs_convergence_of_four_mul_le {L lStar η κ ε : ℝ} {lData : E → ℝ}
    {gradData gradPhy : E → E} (hSmooth : TauCeti.HasLipschitzGrad L lData gradData)
    (hLow : ∀ θ : E, lStar ≤ lData θ) (hε : 0 ≤ ε) (hη : 0 < η)
    (hstep : 4 * L * η ≤ 1 - cggsMaxPenalty κ) (θ0 : E) {T : ℕ} (hT : 0 < T) :
    (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne')
        (fun t ↦ ‖gradData (cggsCoreTraj gradData gradPhy η κ ε θ0 t)‖ ^ 2) ≤
      2 * (lData θ0 - lStar) / ((1 - cggsMaxPenalty κ) * η * T) := by
  set c : ℝ := 1 - cggsMaxPenalty κ
  have hc : 0 < c := sub_pos.mpr (cggsMaxPenalty_lt_one κ)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hne : (Finset.range T).Nonempty := Finset.nonempty_range_iff.mpr hT.ne'
  have hsum := cggs_sum_grad_norm_sq_le hSmooth hε hη.le hstep (gradPhy := gradPhy) θ0 T
  have hlow_T : lData θ0 - lData (cggsCoreTraj gradData gradPhy η κ ε θ0 T) ≤ lData θ0 - lStar :=
    sub_le_sub_left (hLow _) _
  have hsum_le :
      (c * η / 2) *
          ∑ t ∈ Finset.range T, ‖gradData (cggsCoreTraj gradData gradPhy η κ ε θ0 t)‖ ^ 2 ≤
        lData θ0 - lStar :=
    hsum.trans hlow_T
  have hmin_sum :
      (T : ℝ) *
          (Finset.range T).inf' hne
            (fun t ↦ ‖gradData (cggsCoreTraj gradData gradPhy η κ ε θ0 t)‖ ^ 2) ≤
        ∑ t ∈ Finset.range T, ‖gradData (cggsCoreTraj gradData gradPhy η κ ε θ0 t)‖ ^ 2 := by
    calc (T : ℝ) *
          (Finset.range T).inf' hne
            (fun t ↦ ‖gradData (cggsCoreTraj gradData gradPhy η κ ε θ0 t)‖ ^ 2)
        = ∑ _t ∈ Finset.range T,
            (Finset.range T).inf' hne
              (fun t ↦ ‖gradData (cggsCoreTraj gradData gradPhy η κ ε θ0 t)‖ ^ 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ t ∈ Finset.range T, ‖gradData (cggsCoreTraj gradData gradPhy η κ ε θ0 t)‖ ^ 2 :=
          Finset.sum_le_sum fun t ht ↦ Finset.inf'_le _ ht
  have hcoef_pos : 0 < c * η / 2 := by positivity
  have hmul_le :
      (c * η * T / 2) *
          (Finset.range T).inf' hne
            (fun t ↦ ‖gradData (cggsCoreTraj gradData gradPhy η κ ε θ0 t)‖ ^ 2) ≤
        lData θ0 - lStar := by
    have hre :
        (c * η * T / 2) *
            (Finset.range T).inf' hne
              (fun t ↦ ‖gradData (cggsCoreTraj gradData gradPhy η κ ε θ0 t)‖ ^ 2) =
          (c * η / 2) *
            ((T : ℝ) *
              (Finset.range T).inf' hne
                (fun t ↦ ‖gradData (cggsCoreTraj gradData gradPhy η κ ε θ0 t)‖ ^ 2)) := by
      ring
    rw [hre]
    exact (mul_le_mul_of_nonneg_left hmin_sum hcoef_pos.le).trans hsum_le
  have hden_pos : 0 < c * η * T := by positivity
  rw [le_div_iff₀ hden_pos]
  linarith

/-- Non-convex `O(1/T)` convergence guarantee for `cggsCoreTraj`: under `L`-smoothness (`0 < L`),
global lower bound `lStar`, `0 ≤ ε`, `0 < η`, stepsize `η ≤ (1 - cggsMaxPenalty κ) / (4 * L)`, and
`0 < T`, the minimum squared gradient norm over `0 ≤ t < T` is at most
`2 * (lData θ0 - lStar) / ((1 - cggsMaxPenalty κ) * η * T)`. -/
theorem cggs_convergence {L lStar η κ ε : ℝ} {lData : E → ℝ} {gradData gradPhy : E → E}
    (hSmooth : TauCeti.HasLipschitzGrad L lData gradData) (hLow : ∀ θ : E, lStar ≤ lData θ)
    (hL : 0 < L) (hε : 0 ≤ ε) (hη : 0 < η) (hstep : η ≤ (1 - cggsMaxPenalty κ) / (4 * L))
    (θ0 : E) {T : ℕ} (hT : 0 < T) :
    (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne')
        (fun t ↦ ‖gradData (cggsCoreTraj gradData gradPhy η κ ε θ0 t)‖ ^ 2) ≤
      2 * (lData θ0 - lStar) / ((1 - cggsMaxPenalty κ) * η * T) := by
  have h4L : 0 < 4 * L := by positivity
  have hfour : 4 * L * η ≤ 1 - cggsMaxPenalty κ := by
    rw [mul_comm]
    exact (le_div_iff₀ h4L).mp hstep
  exact cggs_convergence_of_four_mul_le hSmooth hLow hε hη hfour θ0 hT

/-- Stationarity iteration complexity: for any target squared-gradient tolerance `tol > 0`,
`cggsCoreTraj` visits a point `θ_t` with `‖gradData θ_t‖ ^ 2 ≤ tol` within `T` iterations where
`T ≤ 2 * (lData θ0 - lStar) / ((1 - cggsMaxPenalty κ) * η * tol) + 1`. -/
theorem cggs_exists_stationary_point {L lStar η κ ε tol : ℝ} {lData : E → ℝ}
    {gradData gradPhy : E → E} (hSmooth : TauCeti.HasLipschitzGrad L lData gradData)
    (hLow : ∀ θ : E, lStar ≤ lData θ) (hε : 0 ≤ ε) (hη : 0 < η)
    (hstep : 4 * L * η ≤ 1 - cggsMaxPenalty κ) (htol : 0 < tol) (θ0 : E) :
    ∃ T : ℕ, 0 < T ∧
      (T : ℝ) ≤ 2 * (lData θ0 - lStar) / ((1 - cggsMaxPenalty κ) * η * tol) + 1 ∧
      ∃ t < T, ‖gradData (cggsCoreTraj gradData gradPhy η κ ε θ0 t)‖ ^ 2 ≤ tol := by
  set c : ℝ := 1 - cggsMaxPenalty κ
  have hc : 0 < c := sub_pos.mpr (cggsMaxPenalty_lt_one κ)
  set B : ℝ := 2 * (lData θ0 - lStar) / (c * η * tol)
  have hB : 0 ≤ B :=
    div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (hLow θ0))) (by positivity)
  set T : ℕ := Nat.floor B + 1
  have hT_pos : 0 < T := Nat.succ_pos _
  have hT_gt : B < (T : ℝ) := by
    push_cast [T]
    exact Nat.lt_floor_add_one B
  have hT_le : (T : ℝ) ≤ B + 1 := by
    have hfl : (Nat.floor B : ℝ) ≤ B := Nat.floor_le hB
    push_cast [T]
    linarith
  have hne : (Finset.range T).Nonempty := Finset.nonempty_range_iff.mpr hT_pos.ne'
  obtain ⟨t, ht_mem, ht_min⟩ :=
    Finset.exists_mem_eq_inf' hne
      (fun s ↦ ‖gradData (cggsCoreTraj gradData gradPhy η κ ε θ0 s)‖ ^ 2)
  have hconv :=
    cggs_convergence_of_four_mul_le hSmooth hLow hε hη hstep (gradPhy := gradPhy) θ0 hT_pos
  have hT_real : (0 : ℝ) < T := Nat.cast_pos.mpr hT_pos
  have hrate_le_tol : 2 * (lData θ0 - lStar) / (c * η * T) ≤ tol := by
    rw [div_le_iff₀ (by positivity)]
    have hB_le : B * (c * η * tol) ≤ (T : ℝ) * (c * η * tol) :=
      mul_le_mul_of_nonneg_right hT_gt.le (by positivity)
    have hB_eq : B * (c * η * tol) = 2 * (lData θ0 - lStar) := by
      dsimp only [B]
      field_simp [hc.ne', hη.ne', htol.ne']
    linarith
  refine ⟨T, hT_pos, hT_le, t, Finset.mem_range.mp ht_mem, ?_⟩
  rw [← ht_min]
  exact hconv.trans hrate_le_tol

end Convergence

/-! ### Logical-constraint perturbation and comparison with PCGrad -/

section Remarks

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One-step perturbation inequality when the fixed-weight logical constraint term
`lamLogic • g_logic` (`‖g_logic‖ ≤ G`) is added to the core CGGS update direction. -/
theorem cggsLogicAlg_one_step_perturbation {L η κ ε lamLogic G : ℝ} {lData : E → ℝ}
    {gradData gradPhy : E → E} (hSmooth : TauCeti.HasLipschitzGrad L lData gradData)
    (hε : 0 ≤ ε) (hη : 0 ≤ η) (hstep : 4 * L * η ≤ 1 - cggsMaxPenalty κ) (θ g_logic : E)
    (hG : ‖g_logic‖ ≤ G) :
    lData (θ - η • (cggsCoreDir (gradData θ) (gradPhy θ) κ ε + lamLogic • g_logic)) ≤
      lData θ - ((1 - cggsMaxPenalty κ) * η / 2) * ‖gradData θ‖ ^ 2 +
        η * |lamLogic| * G * ‖gradData θ‖ +
        (L * η ^ 2 / 2) * (lamLogic ^ 2 * G ^ 2 + 4 * |lamLogic| * G * ‖gradData θ‖) := by
  set d := cggsCoreDir (gradData θ) (gradPhy θ) κ ε
  set g := gradData θ
  have hdesc := PaperLib.Optimization.HasLipschitzGrad.apply_sub_smul_le
    hSmooth θ (d + lamLogic • g_logic) η
  have hinner_d : (1 - cggsMaxPenalty κ) * ‖g‖ ^ 2 ≤ ⟪g, d⟫_ℝ := by
    rw [real_inner_comm]
    exact cggsCoreDir_inner_ge hε (gradData θ) (gradPhy θ) κ
  have hinner_v : -⟪g, lamLogic • g_logic⟫_ℝ ≤ |lamLogic| * G * ‖g‖ := by
    rw [real_inner_smul_right]
    have hcs : |⟪g, g_logic⟫_ℝ| ≤ ‖g‖ * ‖g_logic‖ := abs_real_inner_le_norm g g_logic
    have hle1 : -(lamLogic * ⟪g, g_logic⟫_ℝ) ≤ |lamLogic| * (‖g‖ * ‖g_logic‖) := by
      calc -(lamLogic * ⟪g, g_logic⟫_ℝ)
          ≤ |lamLogic * ⟪g, g_logic⟫_ℝ| := neg_le_abs _
        _ = |lamLogic| * |⟪g, g_logic⟫_ℝ| := abs_mul _ _
        _ ≤ |lamLogic| * (‖g‖ * ‖g_logic‖) := mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
    calc -(lamLogic * ⟪g, g_logic⟫_ℝ)
        ≤ |lamLogic| * (‖g‖ * ‖g_logic‖) := hle1
      _ ≤ |lamLogic| * (‖g‖ * G) := by gcongr
      _ = |lamLogic| * G * ‖g‖ := by ring
  have hinner_tot :
      -η * ⟪g, d + lamLogic • g_logic⟫_ℝ ≤
        -η * ((1 - cggsMaxPenalty κ) * ‖g‖ ^ 2) + η * |lamLogic| * G * ‖g‖ := by
    rw [inner_add_right]
    nlinarith
  have hnorm_d : ‖d‖ ≤ 2 * ‖g‖ := norm_cggsCoreDir_le hε (gradData θ) (gradPhy θ) κ
  have hnorm_v : ‖lamLogic • g_logic‖ ≤ |lamLogic| * G := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hG (abs_nonneg _)
  have hnorm_sum : ‖d + lamLogic • g_logic‖ ≤ 2 * ‖g‖ + |lamLogic| * G :=
    (norm_add_le d _).trans (add_le_add hnorm_d hnorm_v)
  have hnorm_sq :
      ‖d + lamLogic • g_logic‖ ^ 2 ≤
        4 * ‖g‖ ^ 2 + (lamLogic ^ 2 * G ^ 2 + 4 * |lamLogic| * G * ‖g‖) := by
    have hsq : ‖d + lamLogic • g_logic‖ ^ 2 ≤ (2 * ‖g‖ + |lamLogic| * G) ^ 2 := by
      nlinarith [norm_nonneg (d + lamLogic • g_logic), norm_nonneg g,
        show 0 ≤ |lamLogic| * G from mul_nonneg (abs_nonneg _) ((norm_nonneg g_logic).trans hG)]
    have hexp : (2 * ‖g‖ + |lamLogic| * G) ^ 2 =
        4 * ‖g‖ ^ 2 + (lamLogic ^ 2 * G ^ 2 + 4 * |lamLogic| * G * ‖g‖) := by
      have hsq_abs : |lamLogic| ^ 2 = lamLogic ^ 2 := sq_abs lamLogic
      calc (2 * ‖g‖ + |lamLogic| * G) ^ 2
          = 4 * ‖g‖ ^ 2 + (|lamLogic| ^ 2 * G ^ 2 + 4 * |lamLogic| * G * ‖g‖) := by ring
        _ = 4 * ‖g‖ ^ 2 + (lamLogic ^ 2 * G ^ 2 + 4 * |lamLogic| * G * ‖g‖) := by rw [hsq_abs]
    linarith
  have hquad_le :
      L / 2 * η ^ 2 * ‖d + lamLogic • g_logic‖ ^ 2 ≤
        L / 2 * η ^ 2 * (4 * ‖g‖ ^ 2) +
          (L * η ^ 2 / 2) * (lamLogic ^ 2 * G ^ 2 + 4 * |lamLogic| * G * ‖g‖) := by
    have hcoef : 0 ≤ L / 2 * η ^ 2 :=
      mul_nonneg (div_nonneg hSmooth.nonneg (by norm_num)) (sq_nonneg _)
    nlinarith
  have hmain_coef :
      ((1 - cggsMaxPenalty κ) * η / 2) * ‖g‖ ^ 2 ≤
        η * ((1 - cggsMaxPenalty κ) - 2 * L * η) * ‖g‖ ^ 2 := by
    have hc : (1 - cggsMaxPenalty κ) / 2 ≤ (1 - cggsMaxPenalty κ) - 2 * L * η := by linarith
    have hc' := mul_le_mul_of_nonneg_left hc hη
    have hsq := mul_le_mul_of_nonneg_right hc' (sq_nonneg ‖g‖)
    nlinarith
  linarith

/-- Two-task PCGrad projected direction: when `⟪g₁, g₂⟫_ℝ < 0`, `g₁` is projected onto the
orthogonal complement of `g₂`; otherwise `g₁` is returned unchanged. -/
noncomputable def pcgradDir (g₁ g₂ : E) : E :=
  if ⟪g₁, g₂⟫_ℝ < 0 then g₁ - (⟪g₁, g₂⟫_ℝ / ‖g₂‖ ^ 2) • g₂ else g₁

/-- Definitional unfolding of `pcgradDir`. -/
theorem pcgradDir_def (g₁ g₂ : E) :
    pcgradDir g₁ g₂ =
      if ⟪g₁, g₂⟫_ℝ < 0 then g₁ - (⟪g₁, g₂⟫_ℝ / ‖g₂‖ ^ 2) • g₂ else g₁ :=
  rfl

/-- Anti-parallel conflict comparison between PCGrad and CGGS: when `g_phy ≠ 0`, `0 < c`,
`g_data = (-c) • g_phy`, and `0 ≤ ε`, PCGrad produces the zero update (`pcgradDir g_data g_phy = 0`)
whereas `cggsCoreDir g_data g_phy κ ε` remains nonzero and satisfies the `(1 - cggsMaxPenalty κ)`
sufficient-descent bound. -/
theorem cggs_antiParallel_vs_pcgrad {g_data g_phy : E} {c κ ε : ℝ} (hg_phy : g_phy ≠ 0)
    (hc : 0 < c) (hanti : g_data = (-c) • g_phy) (hε : 0 ≤ ε) :
    pcgradDir g_data g_phy = 0 ∧
      cggsCoreDir g_data g_phy κ ε ≠ 0 ∧
      (1 - cggsMaxPenalty κ) * ‖g_data‖ ^ 2 ≤ ⟪cggsCoreDir g_data g_phy κ ε, g_data⟫_ℝ := by
  have hnorm_sq_pos : 0 < ‖g_phy‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg_phy)
  have hinner_val : ⟪g_data, g_phy⟫_ℝ = (-c) * ‖g_phy‖ ^ 2 := by
    rw [hanti, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hinner_neg : ⟪g_data, g_phy⟫_ℝ < 0 := by
    rw [hinner_val]
    exact mul_neg_of_neg_of_pos (neg_neg_iff_pos.mpr hc) hnorm_sq_pos
  have hpcgrad : pcgradDir g_data g_phy = 0 := by
    rw [pcgradDir_def, ite_eq_left_iff.mpr fun h ↦ absurd hinner_neg h, hinner_val,
      mul_div_cancel_right₀ _ hnorm_sq_pos.ne', ← hanti, sub_self]
  have hg_data : g_data ≠ 0 := by
    rw [hanti]
    exact smul_ne_zero (neg_ne_zero.mpr hc.ne') hg_phy
  have hdesc := cggsCoreDir_inner_ge hε g_data g_phy κ
  have hpos_inner : 0 < ⟪cggsCoreDir g_data g_phy κ ε, g_data⟫_ℝ := by
    have hpen_pos : 0 < 1 - cggsMaxPenalty κ := sub_pos.mpr (cggsMaxPenalty_lt_one κ)
    have hgn_pos : 0 < ‖g_data‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg_data)
    exact lt_of_lt_of_le (mul_pos hpen_pos hgn_pos) hdesc
  have hcggs_ne : cggsCoreDir g_data g_phy κ ε ≠ 0 := by
    intro h0
    simp [h0] at hpos_inner
  exact ⟨hpcgrad, hcggs_ne, hdesc⟩

end Remarks

/-! ### Non-vacuity quadratic convergence witness -/

section Witnesses

/-- Smoothness helper for `y ↦ ‖y - a‖ ^ 2 / 2` with gradient `y ↦ y - a` and `L = 1`. -/
private lemma hasLipschitzGrad_half_norm_sub_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a : E) :
    TauCeti.HasLipschitzGrad 1 (fun y : E ↦ ‖y - a‖ ^ 2 / 2) (fun y ↦ y - a) := by
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hshift : HasFDerivAt (fun y : E ↦ y - a) (ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).sub_const a
    have hsq : HasFDerivAt (fun y : E ↦ ‖y - a‖ ^ 2) (2 • innerSL ℝ (x - a)) x := by
      have hc := (hasStrictFDerivAt_norm_sq (x - a)).hasFDerivAt.comp x hshift
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using hc
    have hhalf := hsq.const_smul (2 : ℝ)⁻¹
    have hfun : (fun y : E ↦ (2 : ℝ)⁻¹ * ‖y - a‖ ^ 2) = (fun y ↦ ‖y - a‖ ^ 2 / 2) := by
      ext y
      simp [div_eq_inv_mul]
    have hmap : (2 : ℝ)⁻¹ • (2 • innerSL ℝ (x - a)) = innerSL ℝ (x - a) := by
      ext v
      simp [nsmul_eq_mul]
    change HasFDerivAt (fun y : E ↦ (2 : ℝ)⁻¹ * ‖y - a‖ ^ 2)
      ((2 : ℝ)⁻¹ • (2 • innerSL ℝ (x - a))) x at hhalf
    rw [hfun, hmap] at hhalf
    exact hhalf
  · rw [one_mul, sub_sub_sub_cancel_right]

/-- Concrete quadratic non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` uniting Pareto deadlock
escape and `O(1/T)` CGGS convergence: for `lData θ = ‖θ - (3, 0)‖² / 2`, `gradPhy θ = θ`,
`θ0 = (1, 0)`, `κ = 5`, `ε = 1`, and `η = 1 / 8`, `lData` is `1`-smooth and nonnegative,
`gradData θ0 = (-2) • gradPhy θ0` triggers `pcgradDir = 0` while `cggsCoreDir ≠ 0`, and
`cggs_convergence` holds for every horizon `0 < T`. -/
theorem exists_cggs_quadratic_descent_witness :
    ∃ (lData : EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradData gradPhy : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (θ0 : EuclideanSpace ℝ (Fin 2)) (L lStar η κ ε : ℝ),
      TauCeti.HasLipschitzGrad L lData gradData ∧
      (∀ θ, lStar ≤ lData θ) ∧
      0 < L ∧ 0 < η ∧ 0 ≤ ε ∧ η ≤ (1 - cggsMaxPenalty κ) / (4 * L) ∧
      pcgradDir (gradData θ0) (gradPhy θ0) = 0 ∧
      cggsCoreDir (gradData θ0) (gradPhy θ0) κ ε ≠ 0 ∧
      ∀ T : ℕ, (hT : 0 < T) →
        (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne')
            (fun t ↦ ‖gradData (cggsCoreTraj gradData gradPhy η κ ε θ0 t)‖ ^ 2) ≤
          2 * (lData θ0 - lStar) / ((1 - cggsMaxPenalty κ) * η * T) := by
  let a₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 : ℝ), 0]
  let lData : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ‖y - a₁‖ ^ 2 / 2
  let gradData : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦ y - a₁
  let gradPhy : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
  let θ0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
  have hSmooth : TauCeti.HasLipschitzGrad 1 lData gradData := hasLipschitzGrad_half_norm_sub_sq a₁
  have hLow : ∀ θ, (0 : ℝ) ≤ lData θ := fun θ ↦ div_nonneg (sq_nonneg _) (by norm_num)
  have hstep : (1 / 8 : ℝ) ≤ (1 - cggsMaxPenalty 5) / (4 * 1) := by
    have hM : cggsMaxPenalty 5 < 3 / 50 := cggsMaxPenalty_five_lt
    linarith
  have hphy_ne : gradPhy θ0 ≠ 0 := by
    intro h0
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [gradPhy, θ0] at hc
  have hanti : gradData θ0 = (-(2 : ℝ)) • gradPhy θ0 := by
    ext k
    fin_cases k <;> simp [gradData, gradPhy, θ0, a₁]; norm_num
  obtain ⟨hpcgrad, hcggs_ne, _⟩ :=
    cggs_antiParallel_vs_pcgrad hphy_ne (by norm_num : (0 : ℝ) < 2) hanti zero_le_one
  refine ⟨lData, gradData, gradPhy, θ0, 1, 0, 1 / 8, 5, 1,
    hSmooth, hLow, one_pos, by norm_num, zero_le_one, hstep, hpcgrad, hcggs_ne, ?_⟩
  intro T hT
  exact cggs_convergence hSmooth hLow one_pos zero_le_one (by norm_num) hstep θ0 hT

end Witnesses

end

end Papers.arxiv_2603_23799
