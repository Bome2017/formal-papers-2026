module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Zakwan, Vaibhav Gupta, Alireza
   Karimi, Efe C. Balta, Giancarlo Ferrari-Trecate, "Controller Design for Structured
   State-space Models via Contraction Theory", arXiv:2604.07069 (v1),
   https://arxiv.org/abs/2604.07069. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2604_07069.ContractionDisturbance
public import Papers.arxiv_2604_07069.FeedbackAndObserver

import PaperLib.Analysis.Matrix.Cholesky
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

/-!
# Separation Principle for Output-Feedback Control of Structured State-Space Models

Formalization of the discrete-time separation principle (`thm:separation_principle`) coupling the
state-feedback controller $u_k = K \hat{x}_k$ (`thm:state_fbk`) and the Luenberger-like state
observer (`eq:proposed_observer`, `thm:observer_design`) via the contraction-with-disturbance
bound (`thm:dt_contraction_disturbance`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2604.07069».outputFeedbackStep`,
  `Papers.«arxiv-2604.07069».outputFeedbackTraj`,
  `Papers.«arxiv-2604.07069».outputFeedbackStateTraj`,
  `Papers.«arxiv-2604.07069».outputFeedbackEstTraj`: closed-loop output-feedback dynamics
  (`content/main_results.tex:501-514`).
- `Papers.«arxiv-2604.07069».outputFeedbackDisturbance`,
  `Papers.«arxiv-2604.07069».outputFeedbackStateTraj_eq_disturbedClosedLoopTraj`: exact rewrite of
  the closed-loop state trajectory as a disturbed state-feedback trajectory with
  $w_k = B (\mathcal{S}_u(K \hat{x}_k) - \mathcal{S}_u(K x_k))$.
- `Papers.«arxiv-2604.07069».separation_principle_incremental`,
  `Papers.«arxiv-2604.07069».separation_principle_origin`,
  `Papers.«arxiv-2604.07069».separation_principle_smooth_riemannian`: global exponential tracking
  and exponential stability of the output-feedback closed-loop system (`thm:separation_principle`).

## Source correspondence

- `content/main_results.tex:492-540`: separation principle (`thm:separation_principle`), coupled
  closed-loop equations, disturbance bound, and discrete convolution decay.
-/

public section

namespace Papers.arxiv_2604_07069

open Matrix
open scoped ContDiff Matrix.Norms.L2Operator Topology

/-! ### Coupled Output-Feedback Closed-Loop System -/

section OutputFeedbackStepDef

variable {ιx ιu ιuBar ιy : Type*}
variable [Fintype ιx] [Fintype ιu] [Fintype ιuBar] [Fintype ιy]
variable [DecidableEq ιx] [DecidableEq ιu] [DecidableEq ιuBar] [DecidableEq ιy]

/-- One-step coupled output-feedback update (`content/main_results.tex:501-514`): given current
plant state `x` and observer estimate `xHat`, forms control input `u = K xHat`, measures plant
output `y = ssm.outputAt x u`, and advances `(x, xHat)` via `stateStep` and `observerStep`. -/
noncomputable def outputFeedbackStep
    (ssm : StructuredStateSpace ιx ιu ιuBar ιy ιy)
    (K : Matrix ιu ιx ℝ) (L : Matrix ιx ιy ℝ)
    (x xHat : EuclideanSpace ℝ ιx) :
    EuclideanSpace ℝ ιx × EuclideanSpace ℝ ιx :=
  let u : EuclideanSpace ℝ ιu := K.toEuclideanLin xHat
  let y : EuclideanSpace ℝ ιy := ssm.outputAt x u
  (ssm.stateStep x u, observerStep ssm L xHat u y)

end OutputFeedbackStepDef

section OutputFeedbackDynamics

variable {ιx ιu ιuBar ιy : Type*}
variable [Fintype ιx] [Fintype ιu] [Fintype ιuBar] [Fintype ιy]
variable [DecidableEq ιx] [DecidableEq ιu] [DecidableEq ιuBar] [DecidableEq ιy]

/-- Joint discrete-time trajectory `k ↦ (x_k, xHat_k)` of the output-feedback closed loop. -/
noncomputable def outputFeedbackTraj
    (ssm : StructuredStateSpace ιx ιu ιuBar ιy ιy)
    (K : Matrix ιu ιx ℝ) (L : Matrix ιx ιy ℝ)
    (x₀ xHat₀ : EuclideanSpace ℝ ιx) :
    ℕ → EuclideanSpace ℝ ιx × EuclideanSpace ℝ ιx :=
  Nat.rec (x₀, xHat₀) fun _ p ↦ outputFeedbackStep ssm K L p.1 p.2

/-- Plant state trajectory `x_k` in the output-feedback closed loop. -/
noncomputable def outputFeedbackStateTraj
    (ssm : StructuredStateSpace ιx ιu ιuBar ιy ιy)
    (K : Matrix ιu ιx ℝ) (L : Matrix ιx ιy ℝ)
    (x₀ xHat₀ : EuclideanSpace ℝ ιx) (k : ℕ) : EuclideanSpace ℝ ιx :=
  (outputFeedbackTraj ssm K L x₀ xHat₀ k).1

/-- Observer state-estimate trajectory `xHat_k` in the output-feedback closed loop. -/
noncomputable def outputFeedbackEstTraj
    (ssm : StructuredStateSpace ιx ιu ιuBar ιy ιy)
    (K : Matrix ιu ιx ℝ) (L : Matrix ιx ιy ℝ)
    (x₀ xHat₀ : EuclideanSpace ℝ ιx) (k : ℕ) : EuclideanSpace ℝ ιx :=
  (outputFeedbackTraj ssm K L x₀ xHat₀ k).2

end OutputFeedbackDynamics

section OutputFeedbackZeroLemmas

variable {ιx ιu ιuBar ιy : Type*}
variable [Fintype ιx] [Fintype ιuBar] [Fintype ιy]
variable [DecidableEq ιx] [DecidableEq ιuBar] [DecidableEq ιy]

/-- Initial condition of `outputFeedbackTraj`. -/
@[simp, grind =]
theorem outputFeedbackTraj_zero
    (ssm : StructuredStateSpace ιx ιu ιuBar ιy ιy)
    (K : Matrix ιu ιx ℝ) (L : Matrix ιx ιy ℝ)
    (x₀ xHat₀ : EuclideanSpace ℝ ιx) :
    outputFeedbackTraj ssm K L x₀ xHat₀ 0 = (x₀, xHat₀) := by
  rfl

/-- One-step recurrence of `outputFeedbackTraj`. -/
@[simp, grind =]
theorem outputFeedbackTraj_succ
    (ssm : StructuredStateSpace ιx ιu ιuBar ιy ιy)
    (K : Matrix ιu ιx ℝ) (L : Matrix ιx ιy ℝ)
    (x₀ xHat₀ : EuclideanSpace ℝ ιx) (k : ℕ) :
    outputFeedbackTraj ssm K L x₀ xHat₀ (k + 1) =
      outputFeedbackStep ssm K L
        (outputFeedbackTraj ssm K L x₀ xHat₀ k).1
        (outputFeedbackTraj ssm K L x₀ xHat₀ k).2 := by
  rfl

/-- Initial plant state of `outputFeedbackStateTraj`. -/
@[simp, grind =]
theorem outputFeedbackStateTraj_zero
    (ssm : StructuredStateSpace ιx ιu ιuBar ιy ιy)
    (K : Matrix ιu ιx ℝ) (L : Matrix ιx ιy ℝ)
    (x₀ xHat₀ : EuclideanSpace ℝ ιx) :
    outputFeedbackStateTraj ssm K L x₀ xHat₀ 0 = x₀ := by
  rfl

/-- Initial estimate of `outputFeedbackEstTraj`. -/
@[simp, grind =]
theorem outputFeedbackEstTraj_zero
    (ssm : StructuredStateSpace ιx ιu ιuBar ιy ιy)
    (K : Matrix ιu ιx ℝ) (L : Matrix ιx ιy ℝ)
    (x₀ xHat₀ : EuclideanSpace ℝ ιx) :
    outputFeedbackEstTraj ssm K L x₀ xHat₀ 0 = xHat₀ := by
  rfl

end OutputFeedbackZeroLemmas

section OutputFeedbackTrajectoryProperties

variable {ιx ιu ιuBar ιy : Type*}
variable [Fintype ιx] [Fintype ιuBar] [Fintype ιy]
variable [DecidableEq ιx] [DecidableEq ιuBar] [DecidableEq ιy]

/-- One-step recurrence for `outputFeedbackStateTraj`. -/
@[simp, grind =]
theorem outputFeedbackStateTraj_succ
    (ssm : StructuredStateSpace ιx ιu ιuBar ιy ιy)
    (K : Matrix ιu ιx ℝ) (L : Matrix ιx ιy ℝ)
    (x₀ xHat₀ : EuclideanSpace ℝ ιx) (k : ℕ) :
    outputFeedbackStateTraj ssm K L x₀ xHat₀ (k + 1) =
      ssm.stateStep (outputFeedbackStateTraj ssm K L x₀ xHat₀ k)
        (K.toEuclideanLin (outputFeedbackEstTraj ssm K L x₀ xHat₀ k)) := by
  rfl

/-- One-step recurrence for `outputFeedbackEstTraj`. -/
@[simp, grind =]
theorem outputFeedbackEstTraj_succ
    (ssm : StructuredStateSpace ιx ιu ιuBar ιy ιy)
    (K : Matrix ιu ιx ℝ) (L : Matrix ιx ιy ℝ)
    (x₀ xHat₀ : EuclideanSpace ℝ ιx) (k : ℕ) :
    outputFeedbackEstTraj ssm K L x₀ xHat₀ (k + 1) =
      observerStep ssm L (outputFeedbackEstTraj ssm K L x₀ xHat₀ k)
        (K.toEuclideanLin (outputFeedbackEstTraj ssm K L x₀ xHat₀ k))
        (ssm.outputAt (outputFeedbackStateTraj ssm K L x₀ xHat₀ k)
          (K.toEuclideanLin (outputFeedbackEstTraj ssm K L x₀ xHat₀ k))) := by
  rfl

/-- Identification of `outputFeedbackStateTraj` as the open-loop plant trajectory driven by the
closed-loop control input `u_k = K xHat_k`. -/
theorem outputFeedbackStateTraj_eq_stateTraj
    (ssm : StructuredStateSpace ιx ιu ιuBar ιy ιy)
    (K : Matrix ιu ιx ℝ) (L : Matrix ιx ιy ℝ)
    (x₀ xHat₀ : EuclideanSpace ℝ ιx) (k : ℕ) :
    outputFeedbackStateTraj ssm K L x₀ xHat₀ k =
      ssm.stateTraj x₀
        (fun j ↦ K.toEuclideanLin (outputFeedbackEstTraj ssm K L x₀ xHat₀ j)) k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [outputFeedbackStateTraj_succ, StructuredStateSpace.stateTraj_succ, ih]

/-- Identification of `outputFeedbackEstTraj` as `observerTraj` driven by the closed-loop control
input `u_k = K xHat_k` and measured output `ssm.outputTraj x₀ u`. -/
theorem outputFeedbackEstTraj_eq_observerTraj
    (ssm : StructuredStateSpace ιx ιu ιuBar ιy ιy)
    (K : Matrix ιu ιx ℝ) (L : Matrix ιx ιy ℝ)
    (x₀ xHat₀ : EuclideanSpace ℝ ιx) (k : ℕ) :
    let u := fun j ↦ K.toEuclideanLin (outputFeedbackEstTraj ssm K L x₀ xHat₀ j)
    outputFeedbackEstTraj ssm K L x₀ xHat₀ k =
      observerTraj ssm L xHat₀ u (ssm.outputTraj x₀ u) k := by
  intro u
  induction k with
  | zero => simp
  | succ m ih =>
    rw [outputFeedbackEstTraj_succ, observerTraj_succ, ih,
      StructuredStateSpace.outputTraj_def, outputFeedbackStateTraj_eq_stateTraj]
    dsimp only [u]
    rw [← ih]

end OutputFeedbackTrajectoryProperties

/-! ### Disturbance Decomposition and Cholesky Metric Helpers -/

section DisturbanceDecomposition

variable {ιx ιu ιy : Type*}
variable [Fintype ιx] [Fintype ιu] [Fintype ιy]
variable [DecidableEq ιx] [DecidableEq ιu] [DecidableEq ιy]

/-- Actuation mismatch disturbance `w_k = B (S_u(K xHat_k) - S_u(K x_k))` induced by feeding the
estimated state `xHat_k` into the state-feedback law (`content/main_results.tex:526-531`). -/
noncomputable def outputFeedbackDisturbance
    (ssm : StructuredStateSpace ιx ιu ιu ιy ιy)
    (K : Matrix ιu ιx ℝ) (L : Matrix ιx ιy ℝ)
    (x₀ xHat₀ : EuclideanSpace ℝ ιx) (k : ℕ) : EuclideanSpace ℝ ιx :=
  ssm.B.toEuclideanLin
    (ssm.Su (K.toEuclideanLin (outputFeedbackEstTraj ssm K L x₀ xHat₀ k)) -
      ssm.Su (K.toEuclideanLin (outputFeedbackStateTraj ssm K L x₀ xHat₀ k)))

/-- Definitional formula for `outputFeedbackDisturbance`. -/
theorem outputFeedbackDisturbance_def
    (ssm : StructuredStateSpace ιx ιu ιu ιy ιy)
    (K : Matrix ιu ιx ℝ) (L : Matrix ιx ιy ℝ)
    (x₀ xHat₀ : EuclideanSpace ℝ ιx) (k : ℕ) :
    outputFeedbackDisturbance ssm K L x₀ xHat₀ k =
      ssm.B.toEuclideanLin
        (ssm.Su (K.toEuclideanLin (outputFeedbackEstTraj ssm K L x₀ xHat₀ k)) -
          ssm.Su (K.toEuclideanLin (outputFeedbackStateTraj ssm K L x₀ xHat₀ k))) := by
  rfl

/-- Exact equivalence (`content/main_results.tex:502-531`): the output-feedback plant state
trajectory `x_k` coincides identically with `ssm.disturbedClosedLoopTraj K x₀ w` where
`w_k = B (S_u(K xHat_k) - S_u(K x_k))`. -/
theorem outputFeedbackStateTraj_eq_disturbedClosedLoopTraj
    (ssm : StructuredStateSpace ιx ιu ιu ιy ιy)
    (K : Matrix ιu ιx ℝ) (L : Matrix ιx ιy ℝ)
    (x₀ xHat₀ : EuclideanSpace ℝ ιx) (k : ℕ) :
    outputFeedbackStateTraj ssm K L x₀ xHat₀ k =
      ssm.disturbedClosedLoopTraj K x₀ (outputFeedbackDisturbance ssm K L x₀ xHat₀) k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [outputFeedbackStateTraj_succ, ssm.disturbedClosedLoopTraj_succ,
      StructuredStateSpace.stateStep_def, outputFeedbackDisturbance_def, map_sub, ← ih]
    abel

end DisturbanceDecomposition

section CholeskyMetricHelpers

/-- Lower-triangular Cholesky factor `Θ` of `P⁻¹` (`Θᵀ * Θ = P⁻¹`) for a positive definite
matrix `P`. -/
noncomputable def invPosDefFactor {ιx : Type*} [Fintype ιx] [LinearOrder ιx]
    {P : Matrix ιx ιx ℝ} (hP : P.PosDef) : Matrix ιx ιx ℝ :=
  hP.inv.posSemidef.choleskyLower

private lemma invPosDefFactor_transpose_mul_self {ιx : Type*} [Fintype ιx] [LinearOrder ιx]
    {P : Matrix ιx ιx ℝ} (hP : P.PosDef) :
    (invPosDefFactor hP)ᵀ * invPosDefFactor hP = P⁻¹ :=
  hP.inv.posSemidef.transpose_choleskyLower_mul_self

/-- Invertibility of the Cholesky factor `Θ = invPosDefFactor hP` of `P⁻¹`. -/
theorem isUnit_invPosDefFactor {ιx : Type*} [Fintype ιx] [LinearOrder ιx]
    {P : Matrix ιx ιx ℝ} (hP : P.PosDef) :
    IsUnit (invPosDefFactor hP) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet : (invPosDefFactor hP).det * (invPosDefFactor hP).det = (P⁻¹).det := by
    have hmul := congrArg Matrix.det (invPosDefFactor_transpose_mul_self hP)
    rwa [Matrix.det_mul, Matrix.det_transpose] at hmul
  have hPinv_det : IsUnit (P⁻¹).det :=
    (Matrix.isUnit_iff_isUnit_det P⁻¹).mp hP.inv.isUnit
  rw [← hdet] at hPinv_det
  exact isUnit_of_mul_isUnit_left hPinv_det

private lemma norm_invPosDefFactor_mulVec_sq {ιx : Type*} [Fintype ιx] [LinearOrder ιx]
    {P : Matrix ιx ιx ℝ} (hP : P.PosDef) (v : EuclideanSpace ℝ ιx) :
    ‖(invPosDefFactor hP).toEuclideanLin v‖ ^ 2 = v.ofLp ⬝ᵥ (P⁻¹ *ᵥ v.ofLp) := by
  have hinner := hP.inv.posSemidef.norm_choleskyLower_toEuclideanLin_sq v
  dsimp only [invPosDefFactor]
  have hreal : ‖hP.inv.posSemidef.choleskyLower.toEuclideanLin v‖ ^ 2 =
      inner ℝ v ((P⁻¹).toEuclideanLin v) := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hinner
  rw [hreal, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rfl

private lemma invPosDefFactor_quad_bounds {ιx : Type*} [Fintype ιx] [LinearOrder ιx]
    {P : Matrix ιx ιx ℝ} (hP : P.PosDef) :
    ∃ cLo cHi : ℝ, 0 < cLo ∧ cLo ≤ cHi ∧
      ∀ v : EuclideanSpace ℝ ιx,
        Real.sqrt cLo * ‖v‖ ≤ ‖(invPosDefFactor hP).toEuclideanLin v‖ ∧
          ‖(invPosDefFactor hP).toEuclideanLin v‖ ≤ Real.sqrt cHi * ‖v‖ := by
  obtain ⟨cLo, cHi, hcLo, hcLo_le, hquad⟩ := exists_posDef_quad_bounds hP.inv
  have hcHi : 0 ≤ cHi := hcLo.le.trans hcLo_le
  refine ⟨cLo, cHi, hcLo, hcLo_le, fun v ↦ ?_⟩
  have hv := hquad v
  rw [← norm_invPosDefFactor_mulVec_sq hP v] at hv
  constructor
  · have h1 : (Real.sqrt cLo * ‖v‖) ^ 2 ≤ ‖(invPosDefFactor hP).toEuclideanLin v‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hcLo.le]
      exact hv.1
    nlinarith [norm_nonneg ((invPosDefFactor hP).toEuclideanLin v),
      mul_nonneg (Real.sqrt_nonneg cLo) (norm_nonneg v)]
  · have h2 : ‖(invPosDefFactor hP).toEuclideanLin v‖ ^ 2 ≤ (Real.sqrt cHi * ‖v‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hcHi]
      exact hv.2
    nlinarith [norm_nonneg ((invPosDefFactor hP).toEuclideanLin v),
      mul_nonneg (Real.sqrt_nonneg cHi) (norm_nonneg v)]

end CholeskyMetricHelpers

/-! ### Separation Principle (`thm:separation_principle`) -/

section SeparationPrincipleTheorems

variable {ιx ιu ιy : Type*}
variable [Fintype ιx] [Fintype ιu] [Fintype ιy]
variable [DecidableEq ιx] [DecidableEq ιu] [DecidableEq ιy]

/-- Bound on the Euclidean norm of the observer-induced input disturbance `w_k` in
`thm:separation_principle` (`content/main_results.tex:486-510`):
`‖w_k‖ ≤ C_w * ‖xHat₀ - x₀‖ * (Real.sqrt (1 - ρ_o)) ^ k`. -/
theorem norm_outputFeedbackDisturbance_le
    {ssm : StructuredStateSpace ιx ιu ιu ιy ιy}
    (K : Matrix ιu ιx ℝ)
    {Q U : Matrix ιx ιx ℝ} {V : Matrix ιx ιy ℝ} {μ_y ν_y η ρ_o : ℝ}
    (hObs : StateObserverLMIFeasible ssm.A ssm.C Q U V μ_y ν_y η ρ_o)
    (hμν_y : μ_y ≤ ν_y)
    (hSy : IncrementalDiskBound ((ν_y + μ_y) / 2) ((ν_y - μ_y) / 2) ssm.Sy)
    {μ_u ν_u : ℝ} (hμ_u : 0 < μ_u) (hμν_u : μ_u ≤ ν_u)
    (hSu_bl : BiLipschitzWith (Real.toNNReal μ_u⁻¹) (Real.toNNReal ν_u) ssm.Su) :
    ∃ C_w : ℝ, 0 ≤ C_w ∧
      ∀ (x₀ xHat₀ : EuclideanSpace ℝ ιx) (k : ℕ),
        ‖outputFeedbackDisturbance ssm K (stateObserverGain U V) x₀ xHat₀ k‖ ≤
          (C_w * ‖xHat₀ - x₀‖) * (Real.sqrt (1 - ρ_o)) ^ k := by
  have hObs' := hObs
  rw [stateObserverLMIFeasible_iff] at hObs'
  obtain ⟨hQ, hη, hρ_o, _⟩ := hObs'
  have hν_u : 0 ≤ ν_u := hμ_u.le.trans hμν_u
  have hLip := (biLipschitzWith_iff_mul_norm_le hμ_u hν_u).mp hSu_bl
  obtain ⟨qLo, qHi, hqLo, hqLo_le, hquad⟩ := exists_posDef_quad_bounds hQ
  have hqHi : 0 ≤ qHi := hqLo.le.trans hqLo_le
  have h1ρ : 0 ≤ 1 - ρ_o := by linarith [hρ_o.2]
  obtain ⟨C_err, hCerr_def⟩ : ∃ C_err : ℝ, C_err = Real.sqrt (qHi / qLo) := ⟨_, rfl⟩
  have hCerr_nn : 0 ≤ C_err := hCerr_def ▸ Real.sqrt_nonneg _
  refine ⟨‖ssm.B‖ * ν_u * ‖K‖ * C_err,
    mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg ssm.B) hν_u) (norm_nonneg K)) hCerr_nn,
    fun x₀ xHat₀ k ↦ ?_⟩
  set L : Matrix ιx ιy ℝ := stateObserverGain U V
  let e : ℕ → EuclideanSpace ℝ ιx :=
    fun j ↦ outputFeedbackEstTraj ssm K L x₀ xHat₀ j - outputFeedbackStateTraj ssm K L x₀ xHat₀ j
  have hstep : ∀ j, (e (j + 1)).ofLp ⬝ᵥ (Q *ᵥ (e (j + 1)).ofLp) ≤
      (1 - ρ_o) * ((e j).ofLp ⬝ᵥ (Q *ᵥ (e j).ofLp)) := by
    intro j
    simpa only [e, outputFeedbackEstTraj_succ, outputFeedbackStateTraj_succ] using
      hObs.error_quad_decay_step hμν_y hSy
        (outputFeedbackStateTraj ssm K L x₀ xHat₀ j)
        (outputFeedbackEstTraj ssm K L x₀ xHat₀ j)
        (K.toEuclideanLin (outputFeedbackEstTraj ssm K L x₀ xHat₀ j))
  have hind : ∀ n, (e n).ofLp ⬝ᵥ (Q *ᵥ (e n).ofLp) ≤
      (1 - ρ_o) ^ n * ((e 0).ofLp ⬝ᵥ (Q *ᵥ (e 0).ofLp)) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      calc
        (e (m + 1)).ofLp ⬝ᵥ (Q *ᵥ (e (m + 1)).ofLp)
          ≤ (1 - ρ_o) * ((e m).ofLp ⬝ᵥ (Q *ᵥ (e m).ofLp)) := hstep m
        _ ≤ (1 - ρ_o) * ((1 - ρ_o) ^ m * ((e 0).ofLp ⬝ᵥ (Q *ᵥ (e 0).ofLp))) :=
            mul_le_mul_of_nonneg_left ih h1ρ
        _ = (1 - ρ_o) ^ (m + 1) * ((e 0).ofLp ⬝ᵥ (Q *ᵥ (e 0).ofLp)) := by
            rw [pow_succ']
            ring
  have herr_norm : ‖e k‖ ≤ C_err * (Real.sqrt (1 - ρ_o)) ^ k * ‖xHat₀ - x₀‖ := by
    have hsq : qLo * ‖e k‖ ^ 2 ≤ (1 - ρ_o) ^ k * (qHi * ‖e 0‖ ^ 2) :=
      (hquad (e k)).1.trans ((hind k).trans
        (mul_le_mul_of_nonneg_left (hquad (e 0)).2 (pow_nonneg h1ρ k)))
    have hdiv : ‖e k‖ ^ 2 ≤ (qHi / qLo) * (1 - ρ_o) ^ k * ‖e 0‖ ^ 2 := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hqLo]
      linarith
    have hrhs_eq : (C_err * (Real.sqrt (1 - ρ_o)) ^ k * ‖e 0‖) ^ 2 =
        (qHi / qLo) * (1 - ρ_o) ^ k * ‖e 0‖ ^ 2 := by
      rw [hCerr_def, mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hqHi hqLo.le), ← pow_mul,
        mul_comm k 2, pow_mul, Real.sq_sqrt h1ρ]
    have hsq2 : ‖e k‖ ^ 2 ≤ (C_err * (Real.sqrt (1 - ρ_o)) ^ k * ‖e 0‖) ^ 2 := by
      rwa [hrhs_eq]
    have he0 : e 0 = xHat₀ - x₀ := by simp [e]
    rw [he0] at hsq2
    have hrhs_nn : 0 ≤ C_err * (Real.sqrt (1 - ρ_o)) ^ k * ‖xHat₀ - x₀‖ := by positivity
    nlinarith [norm_nonneg (e k), hrhs_nn, hsq2]
  rw [outputFeedbackDisturbance_def]
  have hwB : ‖ssm.B.toEuclideanLin
      (ssm.Su (K.toEuclideanLin (outputFeedbackEstTraj ssm K L x₀ xHat₀ k)) -
        ssm.Su (K.toEuclideanLin (outputFeedbackStateTraj ssm K L x₀ xHat₀ k)))‖ ≤
      ‖ssm.B‖ * ‖ssm.Su (K.toEuclideanLin (outputFeedbackEstTraj ssm K L x₀ xHat₀ k)) -
        ssm.Su (K.toEuclideanLin (outputFeedbackStateTraj ssm K L x₀ xHat₀ k))‖ :=
    ssm.B.l2_opNorm_mulVec
      (ssm.Su (K.toEuclideanLin (outputFeedbackEstTraj ssm K L x₀ xHat₀ k)) -
        ssm.Su (K.toEuclideanLin (outputFeedbackStateTraj ssm K L x₀ xHat₀ k)))
  have hSu_diff :
      ‖ssm.Su (K.toEuclideanLin (outputFeedbackEstTraj ssm K L x₀ xHat₀ k)) -
        ssm.Su (K.toEuclideanLin (outputFeedbackStateTraj ssm K L x₀ xHat₀ k))‖ ≤
      ν_u * ‖K.toEuclideanLin (e k)‖ := by
    have hKsub : K.toEuclideanLin (outputFeedbackEstTraj ssm K L x₀ xHat₀ k) -
        K.toEuclideanLin (outputFeedbackStateTraj ssm K L x₀ xHat₀ k) =
        K.toEuclideanLin (e k) := by
      rw [← map_sub]
    simpa only [hKsub] using
      (hLip (K.toEuclideanLin (outputFeedbackEstTraj ssm K L x₀ xHat₀ k))
        (K.toEuclideanLin (outputFeedbackStateTraj ssm K L x₀ xHat₀ k))).2
  have hKe : ‖K.toEuclideanLin (e k)‖ ≤ ‖K‖ * ‖e k‖ := K.l2_opNorm_mulVec (e k)
  calc
    ‖ssm.B.toEuclideanLin
        (ssm.Su (K.toEuclideanLin (outputFeedbackEstTraj ssm K L x₀ xHat₀ k)) -
          ssm.Su (K.toEuclideanLin (outputFeedbackStateTraj ssm K L x₀ xHat₀ k)))‖
      ≤ ‖ssm.B‖ * ‖ssm.Su (K.toEuclideanLin (outputFeedbackEstTraj ssm K L x₀ xHat₀ k)) -
          ssm.Su (K.toEuclideanLin (outputFeedbackStateTraj ssm K L x₀ xHat₀ k))‖ := hwB
    _ ≤ ‖ssm.B‖ * (ν_u * ‖K.toEuclideanLin (e k)‖) :=
        mul_le_mul_of_nonneg_left hSu_diff (norm_nonneg ssm.B)
    _ ≤ ‖ssm.B‖ * (ν_u * (‖K‖ * ‖e k‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hKe hν_u) (norm_nonneg ssm.B)
    _ ≤ ‖ssm.B‖ * (ν_u * (‖K‖ *
          (C_err * (Real.sqrt (1 - ρ_o)) ^ k * ‖xHat₀ - x₀‖))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left herr_norm (norm_nonneg K)) hν_u)
          (norm_nonneg ssm.B)
    _ = (‖ssm.B‖ * ν_u * ‖K‖ * C_err * ‖xHat₀ - x₀‖) * (Real.sqrt (1 - ρ_o)) ^ k := by
        ring

/-- Exponential bound on the weighted actuation mismatch disturbance
`‖Θ w_k‖ = ‖Θ B (S_u(K xHat_k) - S_u(K x_k))‖` (`content/main_results.tex:517-525`):
whenever the observer LMI is feasible and `S_y` satisfies `IncrementalDiskBound`, feeding
`u_k = K xHat_k` into the observer yields exponential decay of `‖xHat_k - x_k‖` at rate
`r_o = √(1 - ρ_o)`, and hence `‖Θ w_k‖ ≤ C_dist * ‖xHat₀ - x₀‖ * (√(1 - ρ_o)) ^ k`. -/
theorem norm_theta_outputFeedbackDisturbance_le
    {ssm : StructuredStateSpace ιx ιu ιu ιy ιy}
    (K : Matrix ιu ιx ℝ)
    {Q U : Matrix ιx ιx ℝ} {V : Matrix ιx ιy ℝ} {μ_y ν_y η ρ_o : ℝ}
    (hObs : StateObserverLMIFeasible ssm.A ssm.C Q U V μ_y ν_y η ρ_o)
    (hμν_y : μ_y ≤ ν_y)
    (hSy : IncrementalDiskBound ((ν_y + μ_y) / 2) ((ν_y - μ_y) / 2) ssm.Sy)
    {μ_u ν_u : ℝ} (hμ_u : 0 < μ_u) (hμν_u : μ_u ≤ ν_u)
    (hSu_bl : BiLipschitzWith (Real.toNNReal μ_u⁻¹) (Real.toNNReal ν_u) ssm.Su)
    (Θ : Matrix ιx ιx ℝ) :
    ∃ C_dist : ℝ, 0 ≤ C_dist ∧
      ∀ (x₀ xHat₀ : EuclideanSpace ℝ ιx) (k : ℕ),
        ‖Θ.toEuclideanLin
            (outputFeedbackDisturbance ssm K (stateObserverGain U V) x₀ xHat₀ k)‖ ≤
          (C_dist * ‖xHat₀ - x₀‖) * (Real.sqrt (1 - ρ_o)) ^ k := by
  obtain ⟨C_w, hCw_nn, hw⟩ :=
    norm_outputFeedbackDisturbance_le K hObs hμν_y hSy hμ_u hμν_u hSu_bl
  refine ⟨‖Θ‖ * C_w, mul_nonneg (norm_nonneg Θ) hCw_nn, fun x₀ xHat₀ k ↦ ?_⟩
  calc
    ‖Θ.toEuclideanLin (outputFeedbackDisturbance ssm K (stateObserverGain U V) x₀ xHat₀ k)‖
      ≤ ‖Θ‖ * ‖outputFeedbackDisturbance ssm K (stateObserverGain U V) x₀ xHat₀ k‖ :=
        Θ.l2_opNorm_mulVec
          (outputFeedbackDisturbance ssm K (stateObserverGain U V) x₀ xHat₀ k)
    _ ≤ ‖Θ‖ * ((C_w * ‖xHat₀ - x₀‖) * (Real.sqrt (1 - ρ_o)) ^ k) :=
        mul_le_mul_of_nonneg_left (hw x₀ xHat₀ k) (norm_nonneg Θ)
    _ = (‖Θ‖ * C_w * ‖xHat₀ - x₀‖) * (Real.sqrt (1 - ρ_o)) ^ k := by
        rw [← mul_assoc, ← mul_assoc]

end SeparationPrincipleTheorems

section MainSeparationTheorems

variable {ιx ιu ιy : Type*}
variable [Fintype ιx] [Fintype ιu] [Fintype ιy]
variable [LinearOrder ιx] [DecidableEq ιu] [DecidableEq ιy]

/-- Theorem 3 (`thm:separation_principle`, general incremental form covering both smooth and
non-differentiable scaffoldings such as leaky ReLU): if the state-feedback LMI (`thm:state_fbk`)
and observer LMI (`thm:observer_design`) are independently feasible with `IncrementalDiskBound`
on `S_u` (`0 < μ_u ≤ ν_u`) and `S_y` (`μ_y ≤ ν_y`), then for
`γ = (max √(1 - ρ_c) √(1 - ρ_o) + 1) / 2 ∈ (0, 1)`, there exists `C > 0` such that for any
initial state `x₀`, initial estimate `xHat₀`, and undisturbed closed-loop reference `xStar₀`,
`‖x_k - x*_k‖ ≤ C * (‖x₀ - xStar₀‖ + ‖xHat₀ - x₀‖) * γ ^ k` for all `k`. -/
theorem separation_principle_incremental
    {ssm : StructuredStateSpace ιx ιu ιu ιy ιy}
    {P Y : Matrix ιx ιx ℝ} {X : Matrix ιu ιx ℝ} {μ_u ν_u σ ρ_c : ℝ}
    (hCtrl : StateFeedbackLMIFeasible ssm.A ssm.B P Y X μ_u ν_u σ ρ_c)
    (hμ_u : 0 < μ_u) (hμν_u : μ_u ≤ ν_u)
    (hSu : IncrementalDiskBound ((ν_u + μ_u) / 2) ((ν_u - μ_u) / 2) ssm.Su)
    {Q U : Matrix ιx ιx ℝ} {V : Matrix ιx ιy ℝ} {μ_y ν_y η ρ_o : ℝ}
    (hObs : StateObserverLMIFeasible ssm.A ssm.C Q U V μ_y ν_y η ρ_o)
    (hμν_y : μ_y ≤ ν_y)
    (hSy : IncrementalDiskBound ((ν_y + μ_y) / 2) ((ν_y - μ_y) / 2) ssm.Sy) :
    let K : Matrix ιu ιx ℝ := stateFeedbackGain Y X
    let L : Matrix ιx ιy ℝ := stateObserverGain U V
    let r_c : ℝ := Real.sqrt (1 - ρ_c)
    let r_o : ℝ := Real.sqrt (1 - ρ_o)
    let γ : ℝ := (max r_c r_o + 1) / 2
    γ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∃ C : ℝ, 0 < C ∧
        ∀ (x₀ xHat₀ xStar₀ : EuclideanSpace ℝ ιx) (k : ℕ),
          ‖outputFeedbackStateTraj ssm K L x₀ xHat₀ k - closedLoopTraj ssm K xStar₀ k‖ ≤
            C * (‖x₀ - xStar₀‖ + ‖xHat₀ - x₀‖) * γ ^ k := by
  intro K L r_c r_o γ
  obtain ⟨hP, hσ, hρ_c, _⟩ := Iff.mp (stateFeedbackLMIFeasible_iff _ _ _ _ _ _ _ _ _) hCtrl
  obtain ⟨hQ, hη, hρ_o, _⟩ := Iff.mp (stateObserverLMIFeasible_iff _ _ _ _ _ _ _ _ _) hObs
  have h1ρc_pos : 0 < 1 - ρ_c := sub_pos.mpr hρ_c.2
  have h1ρc_lt : 1 - ρ_c < 1 := by linarith [hρ_c.1]
  have h1ρo_pos : 0 < 1 - ρ_o := sub_pos.mpr hρ_o.2
  have h1ρo_lt : 1 - ρ_o < 1 := by linarith [hρ_o.1]
  have hrc : r_c ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨Real.sqrt_pos.mpr h1ρc_pos, ?_⟩
    rw [Real.sqrt_lt' zero_lt_one]
    linarith
  have hro : r_o ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨Real.sqrt_pos.mpr h1ρo_pos, ?_⟩
    rw [Real.sqrt_lt' zero_lt_one]
    linarith
  obtain ⟨hγ_mem, K_conv, hK_conv_pos, hconv⟩ :=
    exists_geometric_bound_of_contraction_disturbance hrc hro
  refine ⟨hγ_mem, ?_⟩
  let Θ : Matrix ιx ιx ℝ := invPosDefFactor hP
  obtain ⟨cLo, cHi, hcLo, hcLo_le, hΘ_quad⟩ := invPosDefFactor_quad_bounds hP
  have hSu_bl : BiLipschitzWith (Real.toNNReal μ_u⁻¹) (Real.toNNReal ν_u) ssm.Su := by
    have hβα : (ν_u - μ_u) / 2 < (ν_u + μ_u) / 2 := by linarith
    have hβ_nn : 0 ≤ (ν_u - μ_u) / 2 := by linarith
    have hα_sub : (ν_u + μ_u) / 2 - (ν_u - μ_u) / 2 = μ_u := by ring
    have hα_add : (ν_u + μ_u) / 2 + (ν_u - μ_u) / 2 = ν_u := by ring
    have hbl := biLipschitzWith_of_incrementalDiskBound hβα hβ_nn hSu
    rwa [hα_sub, hα_add] at hbl
  obtain ⟨C_dist, hC_dist_nn, hdist⟩ :=
    norm_theta_outputFeedbackDisturbance_le K hObs hμν_y hSy hμ_u hμν_u hSu_bl Θ
  have hΦ_inc : ∀ x y : EuclideanSpace ℝ ιx,
      ‖Θ.toEuclideanLin (ssm.closedLoopMap K x - ssm.closedLoopMap K y)‖ ≤
        r_c * ‖Θ.toEuclideanLin (x - y)‖ := by
    intro x y
    have hquad_step := hCtrl.quad_decay_step hμν_u hSu x y
    dsimp only at hquad_step
    rw [← norm_invPosDefFactor_mulVec_sq hP, ← norm_invPosDefFactor_mulVec_sq hP]
      at hquad_step
    have hsq : ‖Θ.toEuclideanLin (ssm.closedLoopMap K x - ssm.closedLoopMap K y)‖ ^ 2 ≤
        (r_c * ‖Θ.toEuclideanLin (x - y)‖) ^ 2 := by
      dsimp only [r_c, Θ]
      rw [mul_pow, Real.sq_sqrt h1ρc_pos.le]
      exact hquad_step
    have hrhs_nn : 0 ≤ r_c * ‖Θ.toEuclideanLin (x - y)‖ :=
      mul_nonneg hrc.1.le (norm_nonneg _)
    nlinarith [norm_nonneg (Θ.toEuclideanLin (ssm.closedLoopMap K x - ssm.closedLoopMap K y)),
      hrhs_nn, hsq]
  have hsqrt_cLo : 0 < Real.sqrt cLo := Real.sqrt_pos.mpr hcLo
  have hcHi_pos : 0 < cHi := hcLo.trans_le hcLo_le
  let scale : ℝ := max (Real.sqrt cHi) C_dist
  have hscale_pos : 0 < scale :=
    lt_of_lt_of_le (Real.sqrt_pos.mpr hcHi_pos) (le_max_left _ _)
  refine ⟨(K_conv * scale) / Real.sqrt cLo, by positivity, fun x₀ xHat₀ xStar₀ k ↦ ?_⟩
  let w : ℕ → EuclideanSpace ℝ ιx := outputFeedbackDisturbance ssm K L x₀ xHat₀
  let d : ℕ → ℝ := fun j ↦
    ‖Θ.toEuclideanLin (ssm.disturbedClosedLoopTraj K x₀ w j -
      undisturbedTraj (ssm.closedLoopMap K) xStar₀ j)‖
  have hd_step : ∀ j, d (j + 1) ≤ r_c * d j + (C_dist * ‖xHat₀ - x₀‖) * r_o ^ j := by
    intro j
    have h1 := weightedNorm_contraction_disturbance_of_incremental_exact
      (ssm.closedLoopMap K) Θ hΦ_inc x₀ xStar₀ w j
    rw [← StructuredStateSpace.disturbedClosedLoopTraj_def] at h1
    have h2 := hdist x₀ xHat₀ j
    dsimp only [d, r_o, L] at h1 h2 ⊢
    linarith
  have hd0 : 0 ≤ d 0 := norm_nonneg _
  have hc0 : 0 ≤ C_dist * ‖xHat₀ - x₀‖ := mul_nonneg hC_dist_nn (norm_nonneg _)
  have hdk := hconv d (C_dist * ‖xHat₀ - x₀‖) hd0 hc0 hd_step k
  have hd0_le : d 0 ≤ Real.sqrt cHi * ‖x₀ - xStar₀‖ := by
    dsimp only [d]
    rw [StructuredStateSpace.disturbedClosedLoopTraj_zero, undisturbedTraj_zero]
    exact (hΘ_quad (x₀ - xStar₀)).2
  have h_undist_eq : ∀ j,
      undisturbedTraj (ssm.closedLoopMap K) xStar₀ j = closedLoopTraj ssm K xStar₀ j := by
    intro j
    induction j with
    | zero => simp
    | succ m ih => rw [undisturbedTraj_succ, closedLoopTraj_succ, ih]
  have hlow : Real.sqrt cLo *
      ‖outputFeedbackStateTraj ssm K L x₀ xHat₀ k - closedLoopTraj ssm K xStar₀ k‖ ≤ d k := by
    rw [outputFeedbackStateTraj_eq_disturbedClosedLoopTraj, ← h_undist_eq k]
    exact (hΘ_quad _).1
  have hsum_le : d 0 + C_dist * ‖xHat₀ - x₀‖ ≤ scale * (‖x₀ - xStar₀‖ + ‖xHat₀ - x₀‖) := by
    have h1 : Real.sqrt cHi * ‖x₀ - xStar₀‖ ≤ scale * ‖x₀ - xStar₀‖ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    have h2 : C_dist * ‖xHat₀ - x₀‖ ≤ scale * ‖xHat₀ - x₀‖ :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
    linarith
  have hdk_bound : d k ≤ (K_conv * scale * (‖x₀ - xStar₀‖ + ‖xHat₀ - x₀‖)) * γ ^ k := by
    calc
      d k ≤ K_conv * (d 0 + C_dist * ‖xHat₀ - x₀‖) * γ ^ k := hdk
      _ ≤ K_conv * (scale * (‖x₀ - xStar₀‖ + ‖xHat₀ - x₀‖)) * γ ^ k :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsum_le hK_conv_pos.le) (pow_nonneg hγ_mem.1.le k)
      _ = (K_conv * scale * (‖x₀ - xStar₀‖ + ‖xHat₀ - x₀‖)) * γ ^ k := by ring
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hsqrt_cLo, mul_comm _ (Real.sqrt cLo)]
  exact hlow.trans hdk_bound

/-- Origin-stabilization corollary of `separation_principle_incremental` when `ssm.Su 0 = 0`
(`content/main_results.tex:91, 492-497`): both the plant state `x_k` and the observer estimate
`xHat_k` converge exponentially to `0` at rate `γ = (max √(1 - ρ_c) √(1 - ρ_o) + 1) / 2`. -/
theorem separation_principle_origin
    {ssm : StructuredStateSpace ιx ιu ιu ιy ιy}
    {P Y : Matrix ιx ιx ℝ} {X : Matrix ιu ιx ℝ} {μ_u ν_u σ ρ_c : ℝ}
    (hCtrl : StateFeedbackLMIFeasible ssm.A ssm.B P Y X μ_u ν_u σ ρ_c)
    (hμ_u : 0 < μ_u) (hμν_u : μ_u ≤ ν_u)
    (hSu : IncrementalDiskBound ((ν_u + μ_u) / 2) ((ν_u - μ_u) / 2) ssm.Su)
    (hSu0 : ssm.Su 0 = 0)
    {Q U : Matrix ιx ιx ℝ} {V : Matrix ιx ιy ℝ} {μ_y ν_y η ρ_o : ℝ}
    (hObs : StateObserverLMIFeasible ssm.A ssm.C Q U V μ_y ν_y η ρ_o)
    (hμν_y : μ_y ≤ ν_y)
    (hSy : IncrementalDiskBound ((ν_y + μ_y) / 2) ((ν_y - μ_y) / 2) ssm.Sy) :
    let K : Matrix ιu ιx ℝ := stateFeedbackGain Y X
    let L : Matrix ιx ιy ℝ := stateObserverGain U V
    let r_c : ℝ := Real.sqrt (1 - ρ_c)
    let r_o : ℝ := Real.sqrt (1 - ρ_o)
    let γ : ℝ := (max r_c r_o + 1) / 2
    γ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∃ C_x C_hat : ℝ, 0 < C_x ∧ 0 < C_hat ∧
        ∀ (x₀ xHat₀ : EuclideanSpace ℝ ιx) (k : ℕ),
          ‖outputFeedbackStateTraj ssm K L x₀ xHat₀ k‖ ≤
              C_x * (‖x₀‖ + ‖xHat₀ - x₀‖) * γ ^ k ∧
            ‖outputFeedbackEstTraj ssm K L x₀ xHat₀ k‖ ≤
              C_hat * (‖x₀‖ + ‖xHat₀ - x₀‖) * γ ^ k := by
  intro K L r_c r_o γ
  obtain ⟨hP, hσ, hρ_c, _⟩ := Iff.mp (stateFeedbackLMIFeasible_iff _ _ _ _ _ _ _ _ _) hCtrl
  obtain ⟨hQ, hη, hρ_o, _⟩ := Iff.mp (stateObserverLMIFeasible_iff _ _ _ _ _ _ _ _ _) hObs
  obtain ⟨hγ_mem, C_x, hCx_pos, hstate_raw⟩ :=
    separation_principle_incremental hCtrl hμ_u hμν_u hSu hObs hμν_y hSy
  obtain ⟨qLo, qHi, hqLo, hqLo_le, hquad⟩ := exists_posDef_quad_bounds hQ
  have hqHi : 0 ≤ qHi := hqLo.le.trans hqLo_le
  have h1ρo : 0 ≤ 1 - ρ_o := by linarith [hρ_o.2]
  have hzero : ∀ k, closedLoopTraj ssm K 0 k = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [closedLoopTraj_succ, ih, StructuredStateSpace.closedLoopMap_def,
        StructuredStateSpace.stateStep_def]
      simp [hSu0]
  let C_err : ℝ := Real.sqrt (qHi / qLo)
  refine ⟨hγ_mem, C_x, C_x + C_err, hCx_pos, by positivity, fun x₀ xHat₀ k ↦ ?_⟩
  have hx : ‖outputFeedbackStateTraj ssm K L x₀ xHat₀ k‖ ≤
      C_x * (‖x₀‖ + ‖xHat₀ - x₀‖) * γ ^ k := by
    have h0 := hstate_raw x₀ xHat₀ 0 k
    have hk0 := hzero k
    dsimp only [K, L, γ, r_c, r_o] at hk0 ⊢
    simpa only [hk0, sub_zero] using h0
  refine ⟨hx, ?_⟩
  let e : ℕ → EuclideanSpace ℝ ιx :=
    fun j ↦ outputFeedbackEstTraj ssm K L x₀ xHat₀ j - outputFeedbackStateTraj ssm K L x₀ xHat₀ j
  have hstep : ∀ j, (e (j + 1)).ofLp ⬝ᵥ (Q *ᵥ (e (j + 1)).ofLp) ≤
      (1 - ρ_o) * ((e j).ofLp ⬝ᵥ (Q *ᵥ (e j).ofLp)) := by
    intro j
    simpa only [e, outputFeedbackEstTraj_succ, outputFeedbackStateTraj_succ] using
      hObs.error_quad_decay_step hμν_y hSy
        (outputFeedbackStateTraj ssm K L x₀ xHat₀ j)
        (outputFeedbackEstTraj ssm K L x₀ xHat₀ j)
        (K.toEuclideanLin (outputFeedbackEstTraj ssm K L x₀ xHat₀ j))
  have hind : ∀ n, (e n).ofLp ⬝ᵥ (Q *ᵥ (e n).ofLp) ≤
      (1 - ρ_o) ^ n * ((e 0).ofLp ⬝ᵥ (Q *ᵥ (e 0).ofLp)) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      calc
        (e (m + 1)).ofLp ⬝ᵥ (Q *ᵥ (e (m + 1)).ofLp)
          ≤ (1 - ρ_o) * ((e m).ofLp ⬝ᵥ (Q *ᵥ (e m).ofLp)) := hstep m
        _ ≤ (1 - ρ_o) * ((1 - ρ_o) ^ m * ((e 0).ofLp ⬝ᵥ (Q *ᵥ (e 0).ofLp))) :=
            mul_le_mul_of_nonneg_left ih h1ρo
        _ = (1 - ρ_o) ^ (m + 1) * ((e 0).ofLp ⬝ᵥ (Q *ᵥ (e 0).ofLp)) := by
            rw [pow_succ']
            ring
  have herr_ro : ‖e k‖ ≤ C_err * r_o ^ k * ‖xHat₀ - x₀‖ := by
    have hsq : qLo * ‖e k‖ ^ 2 ≤ (1 - ρ_o) ^ k * (qHi * ‖e 0‖ ^ 2) :=
      (hquad (e k)).1.trans ((hind k).trans
        (mul_le_mul_of_nonneg_left (hquad (e 0)).2 (pow_nonneg h1ρo k)))
    have hdiv : ‖e k‖ ^ 2 ≤ (qHi / qLo) * (1 - ρ_o) ^ k * ‖e 0‖ ^ 2 := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hqLo]
      linarith
    have hrhs_eq : (C_err * r_o ^ k * ‖e 0‖) ^ 2 = (qHi / qLo) * (1 - ρ_o) ^ k * ‖e 0‖ ^ 2 := by
      dsimp only [C_err, r_o]
      rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hqHi hqLo.le), ← pow_mul, mul_comm k 2,
        pow_mul, Real.sq_sqrt h1ρo]
    have hsq2 : ‖e k‖ ^ 2 ≤ (C_err * r_o ^ k * ‖e 0‖) ^ 2 := by rwa [hrhs_eq]
    have he0 : e 0 = xHat₀ - x₀ := rfl
    rw [he0] at hsq2
    have hrhs_nn : 0 ≤ C_err * r_o ^ k * ‖xHat₀ - x₀‖ := by positivity
    nlinarith [norm_nonneg (e k), hrhs_nn, hsq2]
  have hro_le_γ : r_o ≤ γ := by
    dsimp only [γ]
    have h1 : r_o ≤ max r_c r_o := le_max_right r_c r_o
    have h2 : max r_c r_o < 1 := max_lt (by
      rw [Real.sqrt_lt' zero_lt_one]; linarith [hρ_c.1]) (by
      rw [Real.sqrt_lt' zero_lt_one]; linarith [hρ_o.1])
    linarith
  have herr_γ : ‖e k‖ ≤ C_err * (‖x₀‖ + ‖xHat₀ - x₀‖) * γ ^ k := by
    calc
      ‖e k‖ ≤ C_err * r_o ^ k * ‖xHat₀ - x₀‖ := herr_ro
      _ ≤ C_err * γ ^ k * (‖x₀‖ + ‖xHat₀ - x₀‖) := by
          gcongr
          exact le_add_of_nonneg_left (norm_nonneg x₀)
      _ = C_err * (‖x₀‖ + ‖xHat₀ - x₀‖) * γ ^ k := by ring
  have hsplit : outputFeedbackEstTraj ssm K L x₀ xHat₀ k =
      outputFeedbackStateTraj ssm K L x₀ xHat₀ k + e k := by
    dsimp only [e]
    abel
  calc
    ‖outputFeedbackEstTraj ssm K L x₀ xHat₀ k‖
      = ‖outputFeedbackStateTraj ssm K L x₀ xHat₀ k + e k‖ := by rw [hsplit]
    _ ≤ ‖outputFeedbackStateTraj ssm K L x₀ xHat₀ k‖ + ‖e k‖ := norm_add_le _ _
    _ ≤ C_x * (‖x₀‖ + ‖xHat₀ - x₀‖) * γ ^ k + C_err * (‖x₀‖ + ‖xHat₀ - x₀‖) * γ ^ k :=
        add_le_add hx herr_γ
    _ = (C_x + C_err) * (‖x₀‖ + ‖xHat₀ - x₀‖) * γ ^ k := by ring

/-- Smooth Riemannian specialization of `thm:separation_principle`
(`content/main_results.tex:526-539`) directly via `dt_contraction_disturbance`: when `ssm.Su` is
$C^1$ with Jacobian in the operator disk `‖fderivMatrix ssm.Su u - α_u • 1‖ ≤ β_u`, the Riemannian
path distance `d_M(x_k, x*_k)` induced by $M = P^{-1} = \Theta^\top \Theta$ satisfies the discrete
convolution bound
$d_M(x_k, x^*_k) \le r_c^k d_M(x_0, x^*_0) + c \sum_{i=0}^{k-1} r_c^{k-1-i} r_o^i$. -/
theorem separation_principle_smooth_riemannian
    {ssm : StructuredStateSpace ιx ιu ιu ιy ιy}
    {P Y : Matrix ιx ιx ℝ} {X : Matrix ιu ιx ℝ} {μ_u ν_u σ ρ_c : ℝ}
    (hCtrl : StateFeedbackLMIFeasible ssm.A ssm.B P Y X μ_u ν_u σ ρ_c)
    (hμ_u : 0 < μ_u) (hμν_u : μ_u ≤ ν_u)
    (hSu_diff : ContDiff ℝ (1 : ℕ∞) ssm.Su)
    (hSu_jac : ∀ u, ‖fderivMatrix ssm.Su u - ((ν_u + μ_u) / 2) • (1 : Matrix ιu ιu ℝ)‖ ≤
      (ν_u - μ_u) / 2)
    {Q U : Matrix ιx ιx ℝ} {V : Matrix ιx ιy ℝ} {μ_y ν_y η ρ_o : ℝ}
    (hObs : StateObserverLMIFeasible ssm.A ssm.C Q U V μ_y ν_y η ρ_o)
    (hμν_y : μ_y ≤ ν_y)
    (hSy : IncrementalDiskBound ((ν_y + μ_y) / 2) ((ν_y - μ_y) / 2) ssm.Sy) :
    let K : Matrix ιu ιx ℝ := stateFeedbackGain Y X
    let L : Matrix ιx ιy ℝ := stateObserverGain U V
    let hP : P.PosDef := (Iff.mp (stateFeedbackLMIFeasible_iff _ _ _ _ _ _ _ _ _) hCtrl).1
    let Θ : Matrix ιx ιx ℝ := invPosDefFactor hP
    ∃ C_dist : ℝ, 0 ≤ C_dist ∧
      ∀ (x₀ xHat₀ xStar₀ : EuclideanSpace ℝ ιx) (k : ℕ),
        let d : ℕ → ℝ := fun j ↦
          thetaRiemannianDist (fun _ ↦ Θ) contDiff_const
            (fun _ ↦ isUnit_invPosDefFactor hP)
            (outputFeedbackStateTraj ssm K L x₀ xHat₀ j)
            (undisturbedTraj (ssm.closedLoopMap K) xStar₀ j)
        d k ≤ (Real.sqrt (1 - ρ_c)) ^ k * d 0 +
          (C_dist * ‖xHat₀ - x₀‖) *
            ∑ i ∈ Finset.range k,
              (Real.sqrt (1 - ρ_c)) ^ (k - 1 - i) * (Real.sqrt (1 - ρ_o)) ^ i := by
  intro K L hP Θ
  obtain ⟨_, hσ, hρ_c, _⟩ := Iff.mp (stateFeedbackLMIFeasible_iff _ _ _ _ _ _ _ _ _) hCtrl
  have hSu : IncrementalDiskBound ((ν_u + μ_u) / 2) ((ν_u - μ_u) / 2) ssm.Su :=
    incrementalDiskBound_of_fderiv_sub_smul_le
      (fun u ↦ (hSu_diff.contDiffAt (x := u)).differentiableAt one_ne_zero) hSu_jac
  have hSu_bl : BiLipschitzWith (Real.toNNReal μ_u⁻¹) (Real.toNNReal ν_u) ssm.Su := by
    have hβα : (ν_u - μ_u) / 2 < (ν_u + μ_u) / 2 := by linarith
    have hβ_nn : 0 ≤ (ν_u - μ_u) / 2 := by linarith
    have hα_sub : (ν_u + μ_u) / 2 - (ν_u - μ_u) / 2 = μ_u := by ring
    have hα_add : (ν_u + μ_u) / 2 + (ν_u - μ_u) / 2 = ν_u := by ring
    have hbl := biLipschitzWith_of_incrementalDiskBound hβα hβ_nn hSu
    rwa [hα_sub, hα_add] at hbl
  obtain ⟨C_w, hCw_nn, hw⟩ :=
    norm_outputFeedbackDisturbance_le K hObs hμν_y hSy hμ_u hμν_u hSu_bl
  have h1ρc_nn : 0 ≤ 1 - ρ_c := by linarith [hρ_c.2]
  have hF : ∀ x : EuclideanSpace ℝ ιx,
      ‖Θ * fderivMatrix (ssm.closedLoopMap K) x * Θ⁻¹‖ ≤ Real.sqrt (1 - ρ_c) := by
    intro x
    have hΘ_unit : IsUnit Θ := isUnit_invPosDefFactor hP
    have hΘ_inv : Θ⁻¹ * Θ = 1 :=
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det Θ).mp hΘ_unit)
    have hcon := hCtrl.isContractingOn hμν_u
      (fun u ↦ (hSu_diff.contDiffAt (x := u)).differentiableAt one_ne_zero) hSu_jac
    rw [isContractingOn_iff] at hcon
    have hpos := hcon.2.2 x (Set.mem_univ x)
    dsimp only at hpos
    have hA_eq :
        fderivMatrix (fun z ↦ ssm.A.toEuclideanLin z +
          ssm.B.toEuclideanLin (ssm.Su (K.toEuclideanLin x))) x = ssm.A := by
      have hfd : fderiv ℝ (fun z ↦ ssm.A.toEuclideanLin z +
          ssm.B.toEuclideanLin (ssm.Su (K.toEuclideanLin x))) x =
          ssm.A.toEuclideanLin.toContinuousLinearMap := by
        have h1 : HasFDerivAt (fun z ↦ ssm.A.toEuclideanLin z)
            ssm.A.toEuclideanLin.toContinuousLinearMap x :=
          ssm.A.toEuclideanLin.toContinuousLinearMap.hasFDerivAt
        simpa using (h1.add_const (ssm.B.toEuclideanLin (ssm.Su (K.toEuclideanLin x)))).fderiv
      apply Matrix.toEuclideanLin.injective
      rw [toEuclideanLin_fderivMatrix, hfd]
      rfl
    have hK_eq :
        fderivMatrix (fun z ↦ ssm.Su (K.toEuclideanLin z)) x =
          fderivMatrix ssm.Su (K.toEuclideanLin x) * K := by
      have hcomp : HasFDerivAt (fun z ↦ ssm.Su (K.toEuclideanLin z))
          ((fderiv ℝ ssm.Su (K.toEuclideanLin x)).comp
            K.toEuclideanLin.toContinuousLinearMap) x :=
        ((hSu_diff.contDiffAt (x := K.toEuclideanLin x)).differentiableAt
          one_ne_zero).hasFDerivAt.comp x K.toEuclideanLin.toContinuousLinearMap.hasFDerivAt
      apply Matrix.toEuclideanLin.injective
      rw [toEuclideanLin_fderivMatrix, hcomp.fderiv]
      ext v i
      change ((fderiv ℝ ssm.Su (K.toEuclideanLin x)) (K.toEuclideanLin v)).ofLp i =
        ((fderivMatrix ssm.Su (K.toEuclideanLin x) * K).toEuclideanLin v).ofLp i
      rw [← fderivMatrix_mulVec]
      change (fderivMatrix ssm.Su (K.toEuclideanLin x) *ᵥ (K *ᵥ v.ofLp)) i =
        ((fderivMatrix ssm.Su (K.toEuclideanLin x) * K) *ᵥ v.ofLp) i
      rw [mulVec_mulVec]
    have hΦ_jac : fderivMatrix (ssm.closedLoopMap K) x =
        ssm.A + ssm.B * (fderivMatrix ssm.Su (K.toEuclideanLin x) * K) := by
      have hlin := fderivMatrix_controlAffine_eq
        (fun z ↦ ssm.A.toEuclideanLin z) (fun _ ↦ ssm.B)
        (fun z ↦ ssm.Su (K.toEuclideanLin z)) x
        (ssm.A.toEuclideanLin.toContinuousLinearMap.differentiableAt)
        (differentiableAt_const _)
        (((hSu_diff.contDiffAt (x := K.toEuclideanLin x)).differentiableAt one_ne_zero).comp x
          K.toEuclideanLin.toContinuousLinearMap.differentiableAt)
      have hmap : (fun z ↦ ssm.A.toEuclideanLin z +
          ssm.B.toEuclideanLin (ssm.Su (K.toEuclideanLin z))) = ssm.closedLoopMap K := by
        ext z i
        rw [StructuredStateSpace.closedLoopMap_def, StructuredStateSpace.stateStep_def]
      rw [← hmap, hlin, hA_eq, hK_eq]
    rw [hA_eq, hK_eq, ← hΦ_jac] at hpos
    set J := fderivMatrix (ssm.closedLoopMap K) x
    set F := Θ * J * Θ⁻¹
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
    set u : EuclideanSpace ℝ ιx := Θ⁻¹.toEuclideanLin v
    have hΘu : Θ.toEuclideanLin u = v := by
      apply WithLp.ofLp_injective 2
      change Θ *ᵥ (Θ⁻¹ *ᵥ v.ofLp) = v.ofLp
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det Θ).mp hΘ_unit),
        one_mulVec]
    have hFu : F.toEuclideanLin v = Θ.toEuclideanLin (J.toEuclideanLin u) := by
      apply WithLp.ofLp_injective 2
      change (Θ * J * Θ⁻¹) *ᵥ v.ofLp = Θ *ᵥ (J *ᵥ (Θ⁻¹ *ᵥ v.ofLp))
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
    have hnorm_Fu : ‖F.toEuclideanLin v‖ ^ 2 =
        (J.toEuclideanLin u).ofLp ⬝ᵥ (P⁻¹ *ᵥ (J.toEuclideanLin u).ofLp) := by
      rw [hFu]
      exact norm_invPosDefFactor_mulVec_sq hP (J.toEuclideanLin u)
    have hnorm_v : ‖v‖ ^ 2 = u.ofLp ⬝ᵥ (P⁻¹ *ᵥ u.ofLp) := by
      rw [← hΘu]
      exact norm_invPosDefFactor_mulVec_sq hP u
    have hnn := hpos.posSemidef.dotProduct_mulVec_nonneg u.ofLp
    rw [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      sub_nonneg] at hnn
    have hJquad : u.ofLp ⬝ᵥ ((Jᵀ * P⁻¹ * J) *ᵥ u.ofLp) =
        (J.toEuclideanLin u).ofLp ⬝ᵥ (P⁻¹ *ᵥ (J.toEuclideanLin u).ofLp) := by
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec,
        dotProduct_comm]
      rfl
    rw [hJquad, ← hnorm_Fu, ← hnorm_v] at hnn
    have hsq : ‖F.toEuclideanLin v‖ ^ 2 ≤ (Real.sqrt (1 - ρ_c) * ‖v‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1ρc_nn]
      exact hnn
    have hrhs_nn : 0 ≤ Real.sqrt (1 - ρ_c) * ‖v‖ :=
      mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v)
    change ‖F.toEuclideanLin v‖ ≤ Real.sqrt (1 - ρ_c) * ‖v‖
    nlinarith [norm_nonneg (F.toEuclideanLin v), hrhs_nn, hsq]
  refine ⟨‖Θ‖ * C_w, by positivity, fun x₀ xHat₀ xStar₀ k ↦ ?_⟩
  intro d
  refine le_pow_mul_add_geometric_sum_of_one_step (Real.sqrt_nonneg _) (fun j ↦ ?_) k
  have h1 := dt_contraction_disturbance ssm K hSu_diff (isUnit_invPosDefFactor hP)
    (Real.sqrt_nonneg _) hF le_rfl x₀ xStar₀ (outputFeedbackDisturbance ssm K L x₀ xHat₀) j
  have h2 := hw x₀ xHat₀ j
  have h3 : ‖Θ‖ * ‖outputFeedbackDisturbance ssm K L x₀ xHat₀ j‖ ≤
      (‖Θ‖ * C_w * ‖xHat₀ - x₀‖) * (Real.sqrt (1 - ρ_o)) ^ j := by
    calc
      ‖Θ‖ * ‖outputFeedbackDisturbance ssm K L x₀ xHat₀ j‖
        ≤ ‖Θ‖ * ((C_w * ‖xHat₀ - x₀‖) * (Real.sqrt (1 - ρ_o)) ^ j) :=
          mul_le_mul_of_nonneg_left h2 (norm_nonneg Θ)
      _ = (‖Θ‖ * C_w * ‖xHat₀ - x₀‖) * (Real.sqrt (1 - ρ_o)) ^ j := by ring
  dsimp only [d, L, Θ] at h1 h3 ⊢
  rw [outputFeedbackStateTraj_eq_disturbedClosedLoopTraj,
    outputFeedbackStateTraj_eq_disturbedClosedLoopTraj]
  linarith

end MainSeparationTheorems

end Papers.arxiv_2604_07069
