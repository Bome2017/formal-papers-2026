module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anutam Srinivasan, Antoine Leeman, Glen
   Chou, "Safety Beyond the Training Data: Robust Out-of-Distribution MPC via Conformalized
   System Level Synthesis", arXiv:2602.12047 (v1), https://arxiv.org/abs/2602.12047. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12047.ClosedLoopRollout
public import Papers.arxiv_2602_12047.CoverageGap

/-!
# High-Probability Closed-Loop Rollout Safety and Receding-Horizon Replanning

High-probability finite-horizon closed-loop constraint satisfaction under conformalized System
Level Synthesis (SLS) disturbance-feedback controllers (including affine/LTV, separable, CP-Ball
baseline, and general remainder-inflated nonlinear dynamics) and receding-horizon MPC replanning
safety across $R$ online solves for `arXiv:2602.12047v1` under standard Lean axioms. For the
probabilistic statement-discrepancy counterexamples and concrete 4D state / 2D control
intended-domain joint non-vacuity witnesses, see `Papers.arxiv_2602_12047.Witnesses`.

## Main declarations

- `Papers.arxiv_2602_12047.calibScaleSeq`, `Papers.arxiv_2602_12047.rolloutStepScore`,
  `Papers.arxiv_2602_12047.rollout_constraint_prob_ltv`,
  `Papers.arxiv_2602_12047.rollout_constraint_prob_ltv_separable`,
  `Papers.arxiv_2602_12047.rollout_constraint_prob_of_satisfiesNonlinearSLSMPC`,
  `Papers.arxiv_2602_12047.rollout_constraint_prob_of_satisfiesCPBallMPC`,
  `Papers.arxiv_2602_12047.rollout_constraint_prob_nonlinear`: calibrated Cholesky scaling and
  high-probability $T$-step closed-loop feasible-set safety (Theorem 2(a) and Appendix C CP-Ball).
- `Papers.arxiv_2602_12047.replanningState`, `Papers.arxiv_2602_12047.replanningControl`,
  `Papers.arxiv_2602_12047.replanningStepMiscoverage`,
  `Papers.arxiv_2602_12047.replanning_first_step_error_prob`,
  `Papers.arxiv_2602_12047.replanning_first_step_error_random_prob`,
  `Papers.arxiv_2602_12047.replanning_mem_feasibleSet_of_recursive_tube`,
  `Papers.arxiv_2602_12047.replanning_rollout_constraint_prob`: receding-horizon dynamics,
  zero-tube-penalty step-$0$ error coverage, inductive 1-step `SatisfiesNonlinearSLSMPC` tube
  recursive feasibility, and $R$-solve replanning safety (Theorem 2(b)).

## Source correspondence

In `l4dc2026-sample.tex` (`arXiv:2602.12047v1`):
- `\label{sec:sls_plus_cp_bound}`, `\label{cor:rollout_prob}` (a), App. A.3 (line 940), App. C
  (line 1071): `calibScaleSeq`,
  `rollout_constraint_prob_ltv`, `rollout_constraint_prob_ltv_separable`,
  `rollout_constraint_prob_of_satisfiesNonlinearSLSMPC`,
  `rollout_constraint_prob_of_satisfiesCPBallMPC`, `rollout_constraint_prob_nonlinear`.
- `\label{cor:rollout_prob}` (b), App. A.3 (lines 942–946):
  `replanningState`, `replanningControl`, `replanningStepMiscoverage`,
  `replanning_first_step_error_prob`, `replanning_rollout_constraint_prob`.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory Metric ProbabilityTheory Real Set Statistics WithLp
open scoped ENNReal InnerProductSpace Pointwise

namespace Papers.arxiv_2602_12047

/-! ### 1. High-probability finite-horizon closed-loop rollout safety (Theorem 2(a)) -/

/-- Calibrated Cholesky disturbance-scaling matrix sequence
$V_k(\omega) = q_{1-\alpha_k}(z_k, v_k; \omega) L(z_k, v_k)$ along `Fin T`. -/
def calibScaleSeq {T n nx nu : ℕ} {Ω : Type*} (ρ : ℝ) (α : Fin T → ℝ)
    {covSeq : Fin T → Matrix (Fin nx) (Fin nx) ℝ} (hS : ∀ k, (covSeq k).PosDef)
    (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (xCal : Fin n → StateVec nx) (uCal : Fin n → ControlVec nu)
    (yCal : Fin n → Ω → StateVec nx) (z : Fin T → StateVec nx) (v : Fin T → ControlVec nu)
    (ω : Ω) (k : Fin T) : Matrix (Fin nx) (Fin nx) ℝ :=
  errorScaleMatrix (hS k)
    (calibThresholdReal ρ (α k) (covSeq k) fHat xCal uCal (fun i ↦ yCal i ω) (z k) (v k))

theorem calibScaleSeq_def {T n nx nu : ℕ} {Ω : Type*} (ρ : ℝ) (α : Fin T → ℝ)
    {covSeq : Fin T → Matrix (Fin nx) (Fin nx) ℝ} (hS : ∀ k, (covSeq k).PosDef)
    (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (xCal : Fin n → StateVec nx) (uCal : Fin n → ControlVec nu)
    (yCal : Fin n → Ω → StateVec nx) (z : Fin T → StateVec nx) (v : Fin T → ControlVec nu)
    (ω : Ω) (k : Fin T) :
    calibScaleSeq ρ α hS fHat xCal uCal yCal z v ω k = errorScaleMatrix (hS k)
      (calibThresholdReal ρ (α k) (covSeq k) fHat xCal uCal (fun i ↦ yCal i ω) (z k) (v k)) := rfl

/-- Realized closed-loop Mahalanobis nonconformity score at horizon step `k` and sample `ω`. -/
def rolloutStepScore {T nx nu : ℕ} {Ω : Type*} (S : Matrix (Fin nx) (Fin nx) ℝ)
    (fStep : Fin T → Ω → StateVec nx → ControlVec nu → StateVec nx)
    (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (A : Fin T → Matrix (Fin nx) (Fin nx) ℝ) (B : Fin T → Matrix (Fin nx) (Fin nu) ℝ)
    (V : Ω → Fin T → Matrix (Fin nx) (Fin nx) ℝ)
    (x₀ : StateVec nx) (z : Fin T → StateVec nx) (v : Fin T → ControlVec nu)
    (Φu : Ω → Fin T → Fin T → Matrix (Fin nu) (Fin nx) ℝ) (k : Fin T) (ω : Ω) : ℝ :=
  let xk := closedLoopState (fun j ↦ fStep j ω) fHat A B (V ω) x₀ z v (Φu ω) k
  let uk := closedLoopControl (fun j ↦ fStep j ω) fHat A B (V ω) x₀ z v (Φu ω) k
  ellipsoidalScore S fHat xk uk (fStep k ω xk uk)

theorem rolloutStepScore_def {T nx nu : ℕ} {Ω : Type*} (S : Matrix (Fin nx) (Fin nx) ℝ)
    (fStep : Fin T → Ω → StateVec nx → ControlVec nu → StateVec nx)
    (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (A : Fin T → Matrix (Fin nx) (Fin nx) ℝ) (B : Fin T → Matrix (Fin nx) (Fin nu) ℝ)
    (V : Ω → Fin T → Matrix (Fin nx) (Fin nx) ℝ)
    (x₀ : StateVec nx) (z : Fin T → StateVec nx) (v : Fin T → ControlVec nu)
    (Φu : Ω → Fin T → Fin T → Matrix (Fin nu) (Fin nx) ℝ) (k : Fin T) (ω : Ω) :
    rolloutStepScore S fStep fHat A B V x₀ z v Φu k ω =
      let xk := closedLoopState (fun j ↦ fStep j ω) fHat A B (V ω) x₀ z v (Φu ω) k
      let uk := closedLoopControl (fun j ↦ fStep j ω) fHat A B (V ω) x₀ z v (Φu ω) k
      ellipsoidalScore S fHat xk uk (fStep k ω xk uk) := rfl

/-- **High-Probability Closed-Loop Rollout Safety (Affine LTV Learned Dynamics)**: under
`dynamicsLinRemainder = 0`, sufficient calibration mass `1 - α k ≤ ∑ i, w̃_i^k`,
`SatisfiesSLSAffine`, and exact `SatisfiesSummedTightening`, the realized $T$-step closed-loop
trajectory stays in `feasibleSet g b` with probability at least $1 - \sum_{k=0}^{T-1} \sigma_k$. -/
theorem rollout_constraint_prob_ltv {T n nx nu nc : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {ρ : ℝ} {α : Fin T → ℝ} (εHat : Fin T → ℝ)
    (hρ : ρ ∈ Set.Ioc (0 : ℝ) 1) (hα : ∀ k, α k ∈ Set.Ioo (0 : ℝ) 1)
    {covSeq : Fin T → Matrix (Fin nx) (Fin nx) ℝ} (hS : ∀ k, (covSeq k).PosDef)
    (fStep : Fin T → Ω → StateVec nx → ControlVec nu → StateVec nx)
    (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (A : Fin T → Matrix (Fin nx) (Fin nx) ℝ) (B : Fin T → Matrix (Fin nx) (Fin nu) ℝ)
    (xCal : Fin n → StateVec nx) (uCal : Fin n → ControlVec nu) (yCal : Fin n → Ω → StateVec nx)
    (x₀ : StateVec nx) (z : Fin T → StateVec nx) (v : Fin T → ControlVec nu)
    (Φx : Ω → Fin T → Fin T → Matrix (Fin nx) (Fin nx) ℝ)
    (Φu : Ω → Fin T → Fin T → Matrix (Fin nu) (Fin nx) ℝ)
    (g : Fin nc → StateVec nx → ControlVec nu → ℝ) (b : Fin nc → ℝ)
    (gx : Fin nc → Fin T → StateVec nx) (gu : Fin nc → Fin T → ControlVec nu)
    (gLin : Fin nc → StateVec nx → ControlVec nu → ℝ) (R_k : Fin T → Set (JointVec nx nu))
    (hcal : ∀ k, 1 - α k ≤ ∑ i : Fin n, calibNormWeight ρ xCal uCal (z k) (v k) i)
    (hRem : ∀ j x u, dynamicsLinRemainder fHat (A j) (B j) (z j) (v j) x u = 0)
    (hNom : IsNominalTrajectory fHat x₀ z v)
    (hSLS : ∀ ω, SatisfiesSLSAffine A B
      (calibScaleSeq ρ α hS fHat xCal uCal yCal z v ω) (Φx ω) (Φu ω))
    (hTight : ∀ ω, SatisfiesSummedTightening g b gx gu gLin z v (Φx ω) (Φu ω))
    (hLin : ∀ ω i k, ∀ x ∈ slsStateTube z (Φx ω) k, ∀ u ∈ slsControlTube v (Φu ω) k,
      g i x u - g i (z k) (v k) - ⟪gx i k, x - z k⟫_ℝ - ⟪gu i k, u - v k⟫_ℝ ≤ gLin i (z k) (v k))
    (hyCal : ∀ i, Measurable (yCal i))
    (hfz : ∀ k, Measurable (fun ω ↦ fStep k ω (z k) (v k)))
    (hsTest : ∀ k, Measurable (rolloutStepScore (covSeq k) fStep fHat A B
      (calibScaleSeq ρ α hS fHat xCal uCal yCal z v) x₀ z v Φu k))
    (hindep : ∀ k, ProbabilityTheory.iIndepFun (Fin.snoc (α := fun _ ↦ Ω → ℝ)
      (fun i ω ↦ ellipsoidalScore (covSeq k) fHat (xCal i) (uCal i) (yCal i ω))
      (rolloutStepScore (covSeq k) fStep fHat A B
        (calibScaleSeq ρ α hS fHat xCal uCal yCal z v) x₀ z v Φu k)) P)
    (htube : ∀ k, ProbabilityTheory.probTvDist
      (P.map (fun ω ↦ ellipsoidalScore (covSeq k) fHat (z k) (v k) (fStep k ω (z k) (v k))))
      (P.map (rolloutStepScore (covSeq k) fStep fHat A B
        (calibScaleSeq ρ α hS fHat xCal uCal yCal z v) x₀ z v Φu k)) ≤
      εHat k * tubeMaxAxisLength (R_k k)) :
    1 - ∑ k : Fin T, stepTotalMiscoverage P ρ (α k) (εHat k) (covSeq k) (fStep k) fHat
          xCal uCal yCal (z k) (v k) (R_k k) ≤
      P.real (⋂ k : Fin T,
        {ω | (closedLoopState (fun j ↦ fStep j ω) fHat A B
            (calibScaleSeq ρ α hS fHat xCal uCal yCal z v ω) x₀ z v (Φu ω) k,
          closedLoopControl (fun j ↦ fStep j ω) fHat A B
            (calibScaleSeq ρ α hS fHat xCal uCal yCal z v ω) x₀ z v (Φu ω) k) ∈
          feasibleSet g b}) := by
  let VCal := calibScaleSeq ρ α hS fHat xCal uCal yCal z v
  refine (trajectory_total_coverage_random_ge P εHat hρ hα covSeq fStep fHat xCal uCal yCal z v
    (fun k ω ↦ closedLoopState (fun j ↦ fStep j ω) fHat A B (VCal ω) x₀ z v (Φu ω) k)
    (fun k ω ↦ closedLoopControl (fun j ↦ fStep j ω) fHat A B (VCal ω) x₀ z v (Φu ω) k)
    R_k hyCal hfz hsTest hindep htube).trans (MeasureTheory.measureReal_mono fun ω hω ↦
      Set.mem_iInter.mpr fun k ↦ ?_)
  have hω' := Set.mem_iInter.mp hω
  exact closedLoop_mem_feasibleSet_ltv hS
    (q := fun j ↦
      calibThresholdReal ρ (α j) (covSeq j) fHat xCal uCal (fun i ↦ yCal i ω) (z j) (v j))
    (fun j _ ↦ calibThresholdReal_nonneg hρ.1.le (α j) (covSeq j) fHat xCal uCal
      (fun i ↦ yCal i ω) (z j) (v j))
    (fun _ _ ↦ rfl) (fun j _ ↦ hRem j) hNom (hSLS ω) (hTight ω) (fun i ↦ hLin ω i k) fun j _ ↦ by
      rw [coe_calibThresholdReal hρ.1.le (hα j).2 (covSeq j) fHat (fun i ↦ yCal i ω) (hcal j)]
      exact hω' j

/-- **High-Probability Closed-Loop Rollout Safety (Separable Constraints)**: when every constraint
gradient is pure-state or pure-control (`gu i k = 0 ∨ gx i k = 0`), literal
`SatisfiesConcatTightening` yields the same $1 - \sum_{k=0}^{T-1} \sigma_k$ safety lower bound. -/
theorem rollout_constraint_prob_ltv_separable {T n nx nu nc : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {ρ : ℝ} {α : Fin T → ℝ} (εHat : Fin T → ℝ)
    (hρ : ρ ∈ Set.Ioc (0 : ℝ) 1) (hα : ∀ k, α k ∈ Set.Ioo (0 : ℝ) 1)
    {covSeq : Fin T → Matrix (Fin nx) (Fin nx) ℝ} (hS : ∀ k, (covSeq k).PosDef)
    (fStep : Fin T → Ω → StateVec nx → ControlVec nu → StateVec nx)
    (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (A : Fin T → Matrix (Fin nx) (Fin nx) ℝ) (B : Fin T → Matrix (Fin nx) (Fin nu) ℝ)
    (xCal : Fin n → StateVec nx) (uCal : Fin n → ControlVec nu) (yCal : Fin n → Ω → StateVec nx)
    (x₀ : StateVec nx) (z : Fin T → StateVec nx) (v : Fin T → ControlVec nu)
    (Φx : Ω → Fin T → Fin T → Matrix (Fin nx) (Fin nx) ℝ)
    (Φu : Ω → Fin T → Fin T → Matrix (Fin nu) (Fin nx) ℝ)
    (g : Fin nc → StateVec nx → ControlVec nu → ℝ) (b : Fin nc → ℝ)
    (gx : Fin nc → Fin T → StateVec nx) (gu : Fin nc → Fin T → ControlVec nu)
    (gLin : Fin nc → StateVec nx → ControlVec nu → ℝ) (R_k : Fin T → Set (JointVec nx nu))
    (hcal : ∀ k, 1 - α k ≤ ∑ i : Fin n, calibNormWeight ρ xCal uCal (z k) (v k) i)
    (hRem : ∀ j x u, dynamicsLinRemainder fHat (A j) (B j) (z j) (v j) x u = 0)
    (hNom : IsNominalTrajectory fHat x₀ z v)
    (hSLS : ∀ ω, SatisfiesSLSAffine A B
      (calibScaleSeq ρ α hS fHat xCal uCal yCal z v ω) (Φx ω) (Φu ω))
    (hTight : ∀ ω, SatisfiesConcatTightening g b gx gu gLin z v (Φx ω) (Φu ω))
    (hSep : ∀ i k, gu i k = 0 ∨ gx i k = 0)
    (hLin : ∀ ω i k, ∀ x ∈ slsStateTube z (Φx ω) k, ∀ u ∈ slsControlTube v (Φu ω) k,
      g i x u - g i (z k) (v k) - ⟪gx i k, x - z k⟫_ℝ - ⟪gu i k, u - v k⟫_ℝ ≤ gLin i (z k) (v k))
    (hyCal : ∀ i, Measurable (yCal i))
    (hfz : ∀ k, Measurable (fun ω ↦ fStep k ω (z k) (v k)))
    (hsTest : ∀ k, Measurable (rolloutStepScore (covSeq k) fStep fHat A B
      (calibScaleSeq ρ α hS fHat xCal uCal yCal z v) x₀ z v Φu k))
    (hindep : ∀ k, ProbabilityTheory.iIndepFun (Fin.snoc (α := fun _ ↦ Ω → ℝ)
      (fun i ω ↦ ellipsoidalScore (covSeq k) fHat (xCal i) (uCal i) (yCal i ω))
      (rolloutStepScore (covSeq k) fStep fHat A B
        (calibScaleSeq ρ α hS fHat xCal uCal yCal z v) x₀ z v Φu k)) P)
    (htube : ∀ k, ProbabilityTheory.probTvDist
      (P.map (fun ω ↦ ellipsoidalScore (covSeq k) fHat (z k) (v k) (fStep k ω (z k) (v k))))
      (P.map (rolloutStepScore (covSeq k) fStep fHat A B
        (calibScaleSeq ρ α hS fHat xCal uCal yCal z v) x₀ z v Φu k)) ≤
      εHat k * tubeMaxAxisLength (R_k k)) :
    1 - ∑ k : Fin T, stepTotalMiscoverage P ρ (α k) (εHat k) (covSeq k) (fStep k) fHat
          xCal uCal yCal (z k) (v k) (R_k k) ≤
      P.real (⋂ k : Fin T,
        {ω | (closedLoopState (fun j ↦ fStep j ω) fHat A B
            (calibScaleSeq ρ α hS fHat xCal uCal yCal z v ω) x₀ z v (Φu ω) k,
          closedLoopControl (fun j ↦ fStep j ω) fHat A B
            (calibScaleSeq ρ α hS fHat xCal uCal yCal z v ω) x₀ z v (Φu ω) k) ∈
          feasibleSet g b}) := by
  refine rollout_constraint_prob_ltv P εHat hρ hα hS fStep fHat A B xCal uCal yCal x₀ z v Φx Φu
    g b gx gu gLin R_k hcal hRem hNom hSLS (fun ω i k ↦ ?_) hLin hyCal hfz hsTest hindep htube
  have heq := Finset.sum_congr (s₁ := Finset.univ.filter (· < k)) rfl fun j _ ↦
    summedTighteningNorm_eq_concatTighteningNorm_of_separable (Φx ω k j) (Φu ω k j) (hSep i k)
  rw [heq]; exact hTight ω i k

/-- **High-Probability Closed-Loop Rollout Safety for `SatisfiesNonlinearSLSMPC`**: for affine/LTV
learned dynamics and separable constraints, any calibration-indexed solution family satisfying
`SatisfiesNonlinearSLSMPC` achieves closed-loop rollout safety with probability at least
$1 - \sum_{k=0}^{T-1} \sigma_k$. -/
theorem rollout_constraint_prob_of_satisfiesNonlinearSLSMPC {T n nx nu nc : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ρ α₀ : ℝ} (εHat : Fin T → ℝ) (hρ : ρ ∈ Set.Ioc (0 : ℝ) 1) (hα : α₀ ∈ Set.Ioo (0 : ℝ) 1)
    {covMap : StateVec nx → ControlVec nu → Matrix (Fin nx) (Fin nx) ℝ}
    (hS : ∀ x u, (covMap x u).PosDef)
    (fStep : Fin T → Ω → StateVec nx → ControlVec nu → StateVec nx)
    (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (A : Fin T → Matrix (Fin nx) (Fin nx) ℝ) (B : Fin T → Matrix (Fin nx) (Fin nu) ℝ)
    (xCal : Fin n → StateVec nx) (uCal : Fin n → ControlVec nu) (yCal : Fin n → Ω → StateVec nx)
    (x₀ : StateVec nx) (z : Fin T → StateVec nx) (v : Fin T → ControlVec nu)
    (Φx : Ω → Fin T → Fin T → Matrix (Fin nx) (Fin nx) ℝ)
    (Φu : Ω → Fin T → Fin T → Matrix (Fin nu) (Fin nx) ℝ)
    (g : Fin nc → StateVec nx → ControlVec nu → ℝ) (b : Fin nc → ℝ)
    (gx : Fin nc → Fin T → StateVec nx) (gu : Fin nc → Fin T → ControlVec nu)
    (gLin : Fin nc → StateVec nx → ControlVec nu → ℝ) (R_k : Fin T → Set (JointVec nx nu))
    (hcal : ∀ k, 1 - α₀ ≤ ∑ i : Fin n, calibNormWeight ρ xCal uCal (z k) (v k) i)
    (hRem : ∀ j x u, dynamicsLinRemainder fHat (A j) (B j) (z j) (v j) x u = 0)
    (hMPC : ∀ ω, SatisfiesNonlinearSLSMPC fHat A B
      (fun x u ↦ errorScaleMatrix (hS x u)
        (calibThresholdReal ρ α₀ (covMap x u) fHat xCal uCal (fun i ↦ yCal i ω) x u))
      g b gx gu gLin x₀ z v (Φx ω) (Φu ω))
    (hSep : ∀ i k, gu i k = 0 ∨ gx i k = 0)
    (hLin : ∀ ω i k, ∀ x ∈ slsStateTube z (Φx ω) k, ∀ u ∈ slsControlTube v (Φu ω) k,
      g i x u - g i (z k) (v k) - ⟪gx i k, x - z k⟫_ℝ - ⟪gu i k, u - v k⟫_ℝ ≤ gLin i (z k) (v k))
    (hyCal : ∀ i, Measurable (yCal i))
    (hfz : ∀ k, Measurable (fun ω ↦ fStep k ω (z k) (v k)))
    (hsTest : ∀ k, Measurable (rolloutStepScore (covMap (z k) (v k)) fStep fHat A B
      (calibScaleSeq ρ (fun _ ↦ α₀) (fun j ↦ hS (z j) (v j)) fHat xCal uCal yCal z v)
      x₀ z v Φu k))
    (hindep : ∀ k, ProbabilityTheory.iIndepFun (Fin.snoc (α := fun _ ↦ Ω → ℝ)
      (fun i ω ↦ ellipsoidalScore (covMap (z k) (v k)) fHat (xCal i) (uCal i) (yCal i ω))
      (rolloutStepScore (covMap (z k) (v k)) fStep fHat A B
        (calibScaleSeq ρ (fun _ ↦ α₀) (fun j ↦ hS (z j) (v j)) fHat xCal uCal yCal z v)
        x₀ z v Φu k)) P)
    (htube : ∀ k, ProbabilityTheory.probTvDist
      (P.map (fun ω ↦
        ellipsoidalScore (covMap (z k) (v k)) fHat (z k) (v k) (fStep k ω (z k) (v k))))
      (P.map (rolloutStepScore (covMap (z k) (v k)) fStep fHat A B
        (calibScaleSeq ρ (fun _ ↦ α₀) (fun j ↦ hS (z j) (v j)) fHat xCal uCal yCal z v)
        x₀ z v Φu k)) ≤
      εHat k * tubeMaxAxisLength (R_k k)) :
    1 - ∑ k : Fin T, stepTotalMiscoverage P ρ α₀ (εHat k) (covMap (z k) (v k)) (fStep k) fHat
          xCal uCal yCal (z k) (v k) (R_k k) ≤
      P.real (⋂ k : Fin T,
        {ω | (closedLoopState (fun j ↦ fStep j ω) fHat A B
            (calibScaleSeq ρ (fun _ ↦ α₀) (fun j ↦ hS (z j) (v j)) fHat xCal uCal yCal z v ω)
            x₀ z v (Φu ω) k,
          closedLoopControl (fun j ↦ fStep j ω) fHat A B
            (calibScaleSeq ρ (fun _ ↦ α₀) (fun j ↦ hS (z j) (v j)) fHat xCal uCal yCal z v ω)
            x₀ z v (Φu ω) k) ∈
          feasibleSet g b}) := by
  have ⟨ω₀⟩ : Nonempty Ω := by
    by_contra hno
    have hemp : (Set.univ : Set Ω) = ∅ := Set.eq_empty_of_forall_notMem fun ω _ ↦ hno ⟨ω⟩
    have h1 := measure_univ (μ := P)
    rw [hemp, measure_empty] at h1
    exact one_ne_zero h1.symm
  exact rollout_constraint_prob_ltv_separable P εHat hρ (fun _ ↦ hα) (fun j ↦ hS (z j) (v j))
    fStep fHat A B xCal uCal yCal x₀ z v Φx Φu g b gx gu gLin R_k hcal hRem (hMPC ω₀).1
    (fun ω ↦ (hMPC ω).2.1) (fun ω ↦ (hMPC ω).2.2) hSep hLin hyCal hfz hsTest hindep htube

/-- **High-Probability Closed-Loop Rollout Safety (General Nonlinear Learned Dynamics)**: when each
$V_j(\omega)\mathcal{B}^{n_x}$ encloses $\mathcal{E}(S_j, q_j(\omega))$ plus the Taylor remainders
$r_j^{\hat f}$ over `slsJointTube`, the realized $T$-step closed-loop trajectory stays in
`feasibleSet g b` with probability at least $1 - \sum_{k=0}^{T-1} \sigma_k$. -/
theorem rollout_constraint_prob_nonlinear {T n nx nu nc : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {ρ : ℝ} {α : Fin T → ℝ} (εHat : Fin T → ℝ)
    (hρ : ρ ∈ Set.Ioc (0 : ℝ) 1) (hα : ∀ k, α k ∈ Set.Ioo (0 : ℝ) 1)
    (covSeq : Fin T → Matrix (Fin nx) (Fin nx) ℝ)
    (fStep : Fin T → Ω → StateVec nx → ControlVec nu → StateVec nx)
    (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (A : Fin T → Matrix (Fin nx) (Fin nx) ℝ) (B : Fin T → Matrix (Fin nx) (Fin nu) ℝ)
    (V : Ω → Fin T → Matrix (Fin nx) (Fin nx) ℝ)
    (xCal : Fin n → StateVec nx) (uCal : Fin n → ControlVec nu) (yCal : Fin n → Ω → StateVec nx)
    (x₀ : StateVec nx) (z : Fin T → StateVec nx) (v : Fin T → ControlVec nu)
    (Φx : Ω → Fin T → Fin T → Matrix (Fin nx) (Fin nx) ℝ)
    (Φu : Ω → Fin T → Fin T → Matrix (Fin nu) (Fin nx) ℝ)
    (g : Fin nc → StateVec nx → ControlVec nu → ℝ) (b : Fin nc → ℝ)
    (gx : Fin nc → Fin T → StateVec nx) (gu : Fin nc → Fin T → ControlVec nu)
    (gLin : Fin nc → StateVec nx → ControlVec nu → ℝ) (R_k : Fin T → Set (JointVec nx nu))
    (hInfl : ∀ ω j, errorEllipsoid (covSeq j)
        (calibThreshold ρ (α j) (covSeq j) fHat xCal uCal (fun i ↦ yCal i ω) (z j) (v j)) +
      {r | ∃ x u, toJointVec x u ∈ slsJointTube z v (Φx ω) (Φu ω) j ∧
        r = dynamicsLinRemainder fHat (A j) (B j) (z j) (v j) x u} ⊆
      (V ω j).toEuclideanLin '' unitBall nx)
    (hV : ∀ ω j, IsUnit (V ω j).det ∨ V ω j = 0) (hNom : IsNominalTrajectory fHat x₀ z v)
    (hSLS : ∀ ω, SatisfiesSLSAffine A B (V ω) (Φx ω) (Φu ω))
    (hTight : ∀ ω, SatisfiesSummedTightening g b gx gu gLin z v (Φx ω) (Φu ω))
    (hLin : ∀ ω i k, ∀ x ∈ slsStateTube z (Φx ω) k, ∀ u ∈ slsControlTube v (Φu ω) k,
      g i x u - g i (z k) (v k) - ⟪gx i k, x - z k⟫_ℝ - ⟪gu i k, u - v k⟫_ℝ ≤ gLin i (z k) (v k))
    (hyCal : ∀ i, Measurable (yCal i))
    (hfz : ∀ k, Measurable (fun ω ↦ fStep k ω (z k) (v k)))
    (hsTest : ∀ k, Measurable (rolloutStepScore (covSeq k) fStep fHat A B V x₀ z v Φu k))
    (hindep : ∀ k, ProbabilityTheory.iIndepFun (Fin.snoc (α := fun _ ↦ Ω → ℝ)
      (fun i ω ↦ ellipsoidalScore (covSeq k) fHat (xCal i) (uCal i) (yCal i ω))
      (rolloutStepScore (covSeq k) fStep fHat A B V x₀ z v Φu k)) P)
    (htube : ∀ k, ProbabilityTheory.probTvDist
      (P.map (fun ω ↦ ellipsoidalScore (covSeq k) fHat (z k) (v k) (fStep k ω (z k) (v k))))
      (P.map (rolloutStepScore (covSeq k) fStep fHat A B V x₀ z v Φu k)) ≤
      εHat k * tubeMaxAxisLength (R_k k)) :
    1 - ∑ k : Fin T, stepTotalMiscoverage P ρ (α k) (εHat k) (covSeq k) (fStep k) fHat
          xCal uCal yCal (z k) (v k) (R_k k) ≤
      P.real (⋂ k : Fin T,
        {ω | (closedLoopState (fun j ↦ fStep j ω) fHat A B (V ω) x₀ z v (Φu ω) k,
          closedLoopControl (fun j ↦ fStep j ω) fHat A B (V ω) x₀ z v (Φu ω) k) ∈
          feasibleSet g b}) := by
  refine (trajectory_total_coverage_random_ge P εHat hρ hα covSeq fStep fHat xCal uCal yCal z v
    (fun k ω ↦ closedLoopState (fun j ↦ fStep j ω) fHat A B (V ω) x₀ z v (Φu ω) k)
    (fun k ω ↦ closedLoopControl (fun j ↦ fStep j ω) fHat A B (V ω) x₀ z v (Φu ω) k)
    R_k hyCal hfz hsTest hindep htube).trans (MeasureTheory.measureReal_mono fun ω hω ↦
      Set.mem_iInter.mpr fun k ↦ ?_)
  have hω' := Set.mem_iInter.mp hω
  exact (closedLoop_mem_feasibleSet_nonlinear (fun j _ ↦ hInfl ω j) (fun j _ ↦ hV ω j) hNom
    (hSLS ω) (hTight ω) (fun i ↦ hLin ω i k) (fun j _ ↦ hω' j)).2

/-- **High-Probability Closed-Loop Rollout Safety for `SatisfiesCPBallMPC`**: for affine/LTV
learned dynamics, separable constraints, and a step-uniform spherical disturbance scaling
$V(\omega) = q_{\mathrm{ball}}(\omega) L(I_{n_x})$ enclosing every step's Euclidean conformal
threshold $q_{1-\alpha_j}(z_j, v_j; \omega)$, any solution family satisfying `SatisfiesCPBallMPC`
achieves closed-loop rollout safety with probability at least $1 - \sum_{k=0}^{T-1} \sigma_k$. -/
theorem rollout_constraint_prob_of_satisfiesCPBallMPC {T n nx nu nc : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ρ : ℝ} {α : Fin T → ℝ} (εHat : Fin T → ℝ)
    (hρ : ρ ∈ Set.Ioc (0 : ℝ) 1) (hα : ∀ k, α k ∈ Set.Ioo (0 : ℝ) 1)
    (fStep : Fin T → Ω → StateVec nx → ControlVec nu → StateVec nx)
    (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (A : Fin T → Matrix (Fin nx) (Fin nx) ℝ) (B : Fin T → Matrix (Fin nx) (Fin nu) ℝ)
    (qBall : Ω → ℝ)
    (xCal : Fin n → StateVec nx) (uCal : Fin n → ControlVec nu) (yCal : Fin n → Ω → StateVec nx)
    (x₀ : StateVec nx) (z : Fin T → StateVec nx) (v : Fin T → ControlVec nu)
    (Φx : Ω → Fin T → Fin T → Matrix (Fin nx) (Fin nx) ℝ)
    (Φu : Ω → Fin T → Fin T → Matrix (Fin nu) (Fin nx) ℝ)
    (g : Fin nc → StateVec nx → ControlVec nu → ℝ) (b : Fin nc → ℝ)
    (gx : Fin nc → Fin T → StateVec nx) (gu : Fin nc → Fin T → ControlVec nu)
    (gLin : Fin nc → StateVec nx → ControlVec nu → ℝ) (R_k : Fin T → Set (JointVec nx nu))
    (hcal : ∀ k, 1 - α k ≤ ∑ i : Fin n, calibNormWeight ρ xCal uCal (z k) (v k) i)
    (hqBall : ∀ ω j,
      calibThresholdReal ρ (α j) 1 fHat xCal uCal (fun i ↦ yCal i ω) (z j) (v j) ≤ qBall ω)
    (hRem : ∀ j x u, dynamicsLinRemainder fHat (A j) (B j) (z j) (v j) x u = 0)
    (hMPC : ∀ ω, SatisfiesCPBallMPC fHat A B
      (errorScaleMatrix Matrix.PosDef.one (qBall ω)) g b gx gu gLin x₀ z v (Φx ω) (Φu ω))
    (hSep : ∀ i k, gu i k = 0 ∨ gx i k = 0)
    (hLin : ∀ ω i k, ∀ x ∈ slsStateTube z (Φx ω) k, ∀ u ∈ slsControlTube v (Φu ω) k,
      g i x u - g i (z k) (v k) - ⟪gx i k, x - z k⟫_ℝ - ⟪gu i k, u - v k⟫_ℝ ≤ gLin i (z k) (v k))
    (hyCal : ∀ i, Measurable (yCal i))
    (hfz : ∀ k, Measurable (fun ω ↦ fStep k ω (z k) (v k)))
    (hsTest : ∀ k, Measurable (rolloutStepScore 1 fStep fHat A B
      (fun ω _ ↦ errorScaleMatrix Matrix.PosDef.one (qBall ω)) x₀ z v Φu k))
    (hindep : ∀ k, ProbabilityTheory.iIndepFun (Fin.snoc (α := fun _ ↦ Ω → ℝ)
      (fun i ω ↦ ellipsoidalScore 1 fHat (xCal i) (uCal i) (yCal i ω))
      (rolloutStepScore 1 fStep fHat A B
        (fun ω _ ↦ errorScaleMatrix Matrix.PosDef.one (qBall ω)) x₀ z v Φu k)) P)
    (htube : ∀ k, ProbabilityTheory.probTvDist
      (P.map (fun ω ↦ ellipsoidalScore 1 fHat (z k) (v k) (fStep k ω (z k) (v k))))
      (P.map (rolloutStepScore 1 fStep fHat A B
        (fun ω _ ↦ errorScaleMatrix Matrix.PosDef.one (qBall ω)) x₀ z v Φu k)) ≤
      εHat k * tubeMaxAxisLength (R_k k)) :
    1 - ∑ k : Fin T, stepTotalMiscoverage P ρ (α k) (εHat k) 1 (fStep k) fHat
          xCal uCal yCal (z k) (v k) (R_k k) ≤
      P.real (⋂ k : Fin T,
        {ω | (closedLoopState (fun j ↦ fStep j ω) fHat A B
            (fun _ ↦ errorScaleMatrix Matrix.PosDef.one (qBall ω)) x₀ z v (Φu ω) k,
          closedLoopControl (fun j ↦ fStep j ω) fHat A B
            (fun _ ↦ errorScaleMatrix Matrix.PosDef.one (qBall ω)) x₀ z v (Φu ω) k) ∈
          feasibleSet g b}) := by
  have ⟨ω₀⟩ : Nonempty Ω := by
    by_contra hno
    have hemp : (Set.univ : Set Ω) = ∅ := Set.eq_empty_of_forall_notMem fun ω _ ↦ hno ⟨ω⟩
    have h1 := measure_univ (μ := P)
    rw [hemp, measure_empty] at h1
    exact one_ne_zero h1.symm
  refine rollout_constraint_prob_nonlinear P εHat hρ hα (fun _ ↦ 1) fStep fHat A B
    (fun ω _ ↦ errorScaleMatrix Matrix.PosDef.one (qBall ω))
    xCal uCal yCal x₀ z v Φx Φu g b gx gu gLin R_k
    (fun ω j ↦ ?_)
    (fun ω _ ↦ isUnit_det_or_eq_zero_errorScaleMatrix Matrix.PosDef.one (qBall ω))
    (hMPC ω₀).1 (fun ω ↦ (hMPC ω).2.1)
    (fun ω i k ↦ ?_)
    hLin hyCal hfz hsTest hindep htube
  · have hq0 : 0 ≤ qBall ω :=
      (calibThresholdReal_nonneg hρ.1.le (α j) 1 fHat xCal uCal (fun i ↦ yCal i ω) (z j)
        (v j)).trans (hqBall ω j)
    rw [← errorEllipsoid_coe_eq_image_unitBall Matrix.PosDef.one hq0]
    rintro y ⟨e, he, r, hr, rfl⟩
    rcases hr with ⟨x, u, _, rfl⟩
    dsimp only; rw [hRem j, add_zero]
    rw [← coe_calibThresholdReal hρ.1.le (hα j).2 1 fHat (fun i ↦ yCal i ω) (hcal j)] at he
    exact errorEllipsoid_mono 1 (EReal.coe_le_coe_iff.mpr (hqBall ω j)) he
  · have heq := Finset.sum_congr (s₁ := Finset.univ.filter (· < k)) rfl fun j _ ↦
      summedTighteningNorm_eq_concatTighteningNorm_of_separable (Φx ω k j) (Φu ω k j) (hSep i k)
    rw [heq]; exact (hMPC ω).2.2 i k

/-! ### 2. Receding-horizon replanning safety across $R$ MPC solves (Theorem 2(b)) -/

/-- Closed-loop state trajectory $x_0^{(0)}, \dots, x_0^{(R-1)}$ across $R$ receding-horizon MPC
solves driven by $x_0^{(0)} = x_0$ and $x_0^{(q+1)} = f_q(x_0^{(q)}, \pi_q(x_0^{(q)}))$. -/
def replanningState {R nx nu : ℕ} (fReplan : Fin R → StateVec nx → ControlVec nu → StateVec nx)
    (mpcPolicy : Fin R → StateVec nx → ControlVec nu) (x₀ : StateVec nx) : Fin R → StateVec nx
  | ⟨0, _⟩ => x₀
  | ⟨q + 1, hq⟩ =>
    let q' : Fin R := ⟨q, Nat.lt_of_succ_lt hq⟩
    let xq := replanningState fReplan mpcPolicy x₀ q'
    fReplan q' xq (mpcPolicy q' xq)
termination_by q => q.1

/-- Executed first-step MPC control input $u_0^{(q)} = \pi_q(x_0^{(q)})$ at replanning solve `q`.
-/
def replanningControl {R nx nu : ℕ} (fReplan : Fin R → StateVec nx → ControlVec nu → StateVec nx)
    (mpcPolicy : Fin R → StateVec nx → ControlVec nu) (x₀ : StateVec nx) (q : Fin R) :
    ControlVec nu :=
  mpcPolicy q (replanningState fReplan mpcPolicy x₀ q)

theorem replanningControl_def {R nx nu : ℕ}
    (fReplan : Fin R → StateVec nx → ControlVec nu → StateVec nx)
    (mpcPolicy : Fin R → StateVec nx → ControlVec nu) (x₀ : StateVec nx) (q : Fin R) :
    replanningControl fReplan mpcPolicy x₀ q =
      mpcPolicy q (replanningState fReplan mpcPolicy x₀ q) := rfl

@[simp, grind =]
theorem replanningState_zero {R nx nu : ℕ}
    (fReplan : Fin R → StateVec nx → ControlVec nu → StateVec nx)
    (mpcPolicy : Fin R → StateVec nx → ControlVec nu) (x₀ : StateVec nx) (h0 : 0 < R) :
    replanningState fReplan mpcPolicy x₀ ⟨0, h0⟩ = x₀ := by rw [replanningState]

@[simp, grind =]
theorem replanningControl_zero {R nx nu : ℕ}
    (fReplan : Fin R → StateVec nx → ControlVec nu → StateVec nx)
    (mpcPolicy : Fin R → StateVec nx → ControlVec nu) (x₀ : StateVec nx) (h0 : 0 < R) :
    replanningControl fReplan mpcPolicy x₀ ⟨0, h0⟩ = mpcPolicy ⟨0, h0⟩ x₀ := by
  rw [replanningControl, replanningState_zero]

/-- One-step closed-loop transition $x_0^{(q+1)} = f_q(x_0^{(q)}, u_0^{(q)})$ across MPC solves. -/
theorem replanningState_succ {R nx nu : ℕ}
    (fReplan : Fin R → StateVec nx → ControlVec nu → StateVec nx)
    (mpcPolicy : Fin R → StateVec nx → ControlVec nu) (x₀ : StateVec nx) (q : ℕ) (hq : q + 1 < R) :
    replanningState fReplan mpcPolicy x₀ ⟨q + 1, hq⟩ =
      fReplan ⟨q, Nat.lt_of_succ_lt hq⟩
        (replanningState fReplan mpcPolicy x₀ ⟨q, Nat.lt_of_succ_lt hq⟩)
        (replanningControl fReplan mpcPolicy x₀ ⟨q, Nat.lt_of_succ_lt hq⟩) := by
  rw [replanningState, replanningControl]

/-- First-step miscoverage rate $\sigma_0^{(q)} = \alpha_q + 2 \sum_i \tilde w_i^{(q)}
d_{\mathrm{TV}}(S_{i,0}^{(q)}, \tilde S_{0,0}^{(q)})$ at MPC solve `q` (zero tube penalty). -/
def replanningStepMiscoverage {n nx nu : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ρ α : ℝ) (S : Matrix (Fin nx) (Fin nx) ℝ)
    (f : Ω → StateVec nx → ControlVec nu → StateVec nx)
    (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (xCal : Fin n → StateVec nx) (uCal : Fin n → ControlVec nu) (yCal : Fin n → Ω → StateVec nx)
    (z₀ : StateVec nx) (v₀ : ControlVec nu) (x : Ω → StateVec nx) (u : Ω → ControlVec nu) : ℝ :=
  α + 2 * ∑ i : Fin n, calibNormWeight ρ xCal uCal z₀ v₀ i * ProbabilityTheory.probTvDist
    (P.map (fun ω ↦ ellipsoidalScore S fHat (xCal i) (uCal i) (yCal i ω)))
    (P.map (fun ω ↦ ellipsoidalScore S fHat (x ω) (u ω) (f ω (x ω) (u ω))))

theorem replanningStepMiscoverage_def {n nx nu : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ρ α : ℝ) (S : Matrix (Fin nx) (Fin nx) ℝ)
    (f : Ω → StateVec nx → ControlVec nu → StateVec nx)
    (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (xCal : Fin n → StateVec nx) (uCal : Fin n → ControlVec nu) (yCal : Fin n → Ω → StateVec nx)
    (z₀ : StateVec nx) (v₀ : ControlVec nu) (x : Ω → StateVec nx) (u : Ω → ControlVec nu) :
    replanningStepMiscoverage P ρ α S f fHat xCal uCal yCal z₀ v₀ x u =
      α + 2 * ∑ i : Fin n, calibNormWeight ρ xCal uCal z₀ v₀ i * ProbabilityTheory.probTvDist
        (P.map (fun ω ↦ ellipsoidalScore S fHat (xCal i) (uCal i) (yCal i ω)))
        (P.map (fun ω ↦ ellipsoidalScore S fHat (x ω) (u ω) (f ω (x ω) (u ω)))) := rfl

/-- At step `0` of any MPC plan, `slsJointTube` is a singleton, so `stepTotalMiscoverage` drops
`tubePenalty` and equals `replanningStepMiscoverage`. -/
theorem stepTotalMiscoverage_slsJointTube_zero {T n nx nu : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ρ α εHat : ℝ) (S : Matrix (Fin nx) (Fin nx) ℝ)
    (f : Ω → StateVec nx → ControlVec nu → StateVec nx)
    (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (xCal : Fin n → StateVec nx) (uCal : Fin n → ControlVec nu) (yCal : Fin n → Ω → StateVec nx)
    (zPlan : Fin T → StateVec nx) (vPlan : Fin T → ControlVec nu)
    (ΦxPlan : Fin T → Fin T → Matrix (Fin nx) (Fin nx) ℝ)
    (ΦuPlan : Fin T → Fin T → Matrix (Fin nu) (Fin nx) ℝ) (hT : 0 < T) :
    stepTotalMiscoverage P ρ α εHat S f fHat xCal uCal yCal (zPlan ⟨0, hT⟩) (vPlan ⟨0, hT⟩)
        (slsJointTube zPlan vPlan ΦxPlan ΦuPlan ⟨0, hT⟩) =
      replanningStepMiscoverage P ρ α S f fHat xCal uCal yCal (zPlan ⟨0, hT⟩) (vPlan ⟨0, hT⟩)
        (fun _ ↦ zPlan ⟨0, hT⟩) (fun _ ↦ vPlan ⟨0, hT⟩) := by
  rw [slsJointTube_zero, stepTotalMiscoverage_singleton, replanningStepMiscoverage_def]

/-- **Receding-Horizon First-Step Error Coverage (Random Replanned States)**: across $R$ MPC solves
with random replanned pairs `(xReplan q ω, uReplan q ω)`, all $R$ first-step transition errors lie
in their calibrated ellipsoids with probability at least $1 - \sum_{q=0}^{R-1} \sigma_0^{(q)}$. -/
theorem replanning_first_step_error_random_prob {R n nx nu : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {ρ : ℝ} {αReplan : Fin R → ℝ}
    (hρ : ρ ∈ Set.Ioc (0 : ℝ) 1) (hα : ∀ q, αReplan q ∈ Set.Ioo (0 : ℝ) 1)
    (covReplan : Fin R → Matrix (Fin nx) (Fin nx) ℝ)
    (fReplan : Fin R → Ω → StateVec nx → ControlVec nu → StateVec nx)
    (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (xCal : Fin n → StateVec nx) (uCal : Fin n → ControlVec nu) (yCal : Fin n → Ω → StateVec nx)
    (z₀ : Fin R → StateVec nx) (v₀ : Fin R → ControlVec nu)
    (xReplan : Fin R → Ω → StateVec nx) (uReplan : Fin R → Ω → ControlVec nu)
    (hyCal : ∀ i, Measurable (yCal i))
    (hsTest : ∀ q, Measurable (fun ω ↦ ellipsoidalScore (covReplan q) fHat
      (xReplan q ω) (uReplan q ω) (fReplan q ω (xReplan q ω) (uReplan q ω))))
    (hindep : ∀ q, ProbabilityTheory.iIndepFun (Fin.snoc (α := fun _ ↦ Ω → ℝ)
      (fun i ω ↦ ellipsoidalScore (covReplan q) fHat (xCal i) (uCal i) (yCal i ω))
      (fun ω ↦ ellipsoidalScore (covReplan q) fHat (xReplan q ω) (uReplan q ω)
        (fReplan q ω (xReplan q ω) (uReplan q ω)))) P) :
    1 - ∑ q : Fin R, replanningStepMiscoverage P ρ (αReplan q) (covReplan q) (fReplan q) fHat
          xCal uCal yCal (z₀ q) (v₀ q) (xReplan q) (uReplan q) ≤
      P.real (⋂ q : Fin R,
        {ω | dynamicsError (fReplan q ω) fHat (xReplan q ω) (uReplan q ω) ∈
          errorEllipsoid (covReplan q) (calibThreshold ρ (αReplan q) (covReplan q) fHat
            xCal uCal (fun i ↦ yCal i ω) (z₀ q) (v₀ q))}) := by
  refine measureReal_iInter_ge_one_sub_sum P (fun q ↦ ?_) (fun q ↦ ?_)
  · simp only [dynamicsError_mem_errorEllipsoid_iff, calibThreshold_def]
    exact Statistics.measurableSet_le_weightedConformalQuantile
      (calibNormWeight_nonneg xCal uCal (z₀ q) (v₀ q) hρ.1.le) (sub_pos.mpr (hα q).2)
      (fun i ↦ measurable_ellipsoidalScore_comp (covReplan q) fHat (xCal i) (uCal i) (hyCal i))
      (hsTest q)
  · let Svec : Fin (n + 1) → Ω → ℝ := Fin.snoc (α := fun _ ↦ Ω → ℝ)
      (fun i ω ↦ ellipsoidalScore (covReplan q) fHat (xCal i) (uCal i) (yCal i ω))
      (fun ω ↦ ellipsoidalScore (covReplan q) fHat (xReplan q ω) (uReplan q ω)
        (fReplan q ω (xReplan q ω) (uReplan q ω)))
    have hSvec : ∀ j : Fin (n + 1), Measurable (Svec j) := Fin.lastCases
      (by simpa only [Svec, Fin.snoc_last] using hsTest q) fun i ↦ by
        simpa only [Svec, Fin.snoc_castSucc] using
          measurable_ellipsoidalScore_comp (covReplan q) fHat (xCal i) (uCal i) (hyCal i)
    have hcov := Statistics.weighted_conformal_coverage_indep_ge P (hα q)
      (calibNormWeight_nonneg xCal uCal (z₀ q) (v₀ q) hρ.1.le)
      (calibNormWeight_le_calibTestWeight xCal uCal (z₀ q) (v₀ q) hρ.1.le hρ.2)
      (sum_calibNormWeight_add_test_eq_one xCal uCal (z₀ q) (v₀ q) hρ.1.le) (hindep q) hSvec
    simp only [Fin.snoc_last, Fin.snoc_castSucc, ← calibThreshold_def,
      ← dynamicsError_mem_errorEllipsoid_iff] at hcov
    rw [replanningStepMiscoverage_def]; linarith

/-- **Receding-Horizon First-Step Error Coverage**: across $R$ MPC solves with step-$0$ tubes
`slsJointTube (zPlan q) (vPlan q) (ΦxPlan q) (ΦuPlan q) ⟨0, hT⟩`, `tubePenalty` vanishes and joint
first-step error coverage is at least $1 - \sum_{q=0}^{R-1} \sigma_0^{(q)}$. -/
theorem replanning_first_step_error_prob {R T n nx nu : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {ρ : ℝ} {αReplan : Fin R → ℝ} (εHat : Fin R → ℝ)
    (hρ : ρ ∈ Set.Ioc (0 : ℝ) 1) (hα : ∀ q, αReplan q ∈ Set.Ioo (0 : ℝ) 1)
    (covReplan : Fin R → Matrix (Fin nx) (Fin nx) ℝ)
    (fReplan : Fin R → Ω → StateVec nx → ControlVec nu → StateVec nx)
    (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (xCal : Fin n → StateVec nx) (uCal : Fin n → ControlVec nu) (yCal : Fin n → Ω → StateVec nx)
    (zPlan : Fin R → Fin T → StateVec nx) (vPlan : Fin R → Fin T → ControlVec nu)
    (ΦxPlan : Fin R → Fin T → Fin T → Matrix (Fin nx) (Fin nx) ℝ)
    (ΦuPlan : Fin R → Fin T → Fin T → Matrix (Fin nu) (Fin nx) ℝ) (hT : 0 < T)
    (hyCal : ∀ i, Measurable (yCal i))
    (hfz : ∀ q, Measurable (fun ω ↦ fReplan q ω (zPlan q ⟨0, hT⟩) (vPlan q ⟨0, hT⟩)))
    (hindep : ∀ q, ProbabilityTheory.iIndepFun (calibAndTestScores (covReplan q) fHat xCal uCal yCal
      (zPlan q ⟨0, hT⟩) (vPlan q ⟨0, hT⟩)
      (fun ω ↦ fReplan q ω (zPlan q ⟨0, hT⟩) (vPlan q ⟨0, hT⟩))) P) :
    1 - ∑ q : Fin R, stepTotalMiscoverage P ρ (αReplan q) (εHat q) (covReplan q) (fReplan q) fHat
          xCal uCal yCal (zPlan q ⟨0, hT⟩) (vPlan q ⟨0, hT⟩)
          (slsJointTube (zPlan q) (vPlan q) (ΦxPlan q) (ΦuPlan q) ⟨0, hT⟩) ≤
      P.real (⋂ q : Fin R,
        {ω | dynamicsError (fReplan q ω) fHat (zPlan q ⟨0, hT⟩) (vPlan q ⟨0, hT⟩) ∈
          errorEllipsoid (covReplan q) (calibThreshold ρ (αReplan q) (covReplan q) fHat xCal uCal
            (fun i ↦ yCal i ω) (zPlan q ⟨0, hT⟩) (vPlan q ⟨0, hT⟩))}) := by
  simp only [stepTotalMiscoverage_slsJointTube_zero]
  exact replanning_first_step_error_random_prob P hρ hα covReplan fReplan fHat xCal uCal yCal
    (fun q ↦ zPlan q ⟨0, hT⟩) (fun q ↦ vPlan q ⟨0, hT⟩) (fun q _ ↦ zPlan q ⟨0, hT⟩)
    (fun q _ ↦ vPlan q ⟨0, hT⟩) hyCal
    (fun q ↦ measurable_ellipsoidalScore_comp (covReplan q) fHat _ _ (hfz q)) hindep

/-- At step `0`, `SatisfiesConcatTightening` with `0 ≤ gLin i (z 0) (v 0)` enforces
`(z 0, v 0) ∈ feasibleSet g b`. -/
theorem initial_mem_feasibleSet_of_concatTightening {T nx nu nc : ℕ}
    {g : Fin nc → StateVec nx → ControlVec nu → ℝ} {b : Fin nc → ℝ}
    {gx : Fin nc → Fin T → StateVec nx} {gu : Fin nc → Fin T → ControlVec nu}
    {gLin : Fin nc → StateVec nx → ControlVec nu → ℝ} {z : Fin T → StateVec nx}
    {v : Fin T → ControlVec nu} {Φx : Fin T → Fin T → Matrix (Fin nx) (Fin nx) ℝ}
    {Φu : Fin T → Fin T → Matrix (Fin nu) (Fin nx) ℝ} (hT : 0 < T)
    (hTight : SatisfiesConcatTightening g b gx gu gLin z v Φx Φu)
    (hgLin : ∀ i, 0 ≤ gLin i (z ⟨0, hT⟩) (v ⟨0, hT⟩)) :
    (z ⟨0, hT⟩, v ⟨0, hT⟩) ∈ feasibleSet g b := by
  rw [mem_feasibleSet_iff]; intro i
  have ht := hTight i ⟨0, hT⟩
  have hemp : Finset.univ.filter (· < (⟨0, hT⟩ : Fin T)) = ∅ := by ext j; simp [Fin.lt_def]
  rw [hemp, Finset.sum_empty, zero_add] at ht; linarith [hgLin i]

/-- **Inductive 1-Step SLS Tube Recursive Feasibility**: when solve `0` satisfies
`SatisfiesNonlinearSLSMPC` from `x₀`, each solve `m + 1` satisfies `SatisfiesNonlinearSLSMPC` from
`replanningState ... ⟨m + 1, hm⟩` whenever that state lies in the preceding 1-step SLS state tube
`slsStateTube (zPlan m) (ΦxPlan m) ⟨1, hT⟩` (with `0 ≤ gLin` at step `0` and step-`0` disturbance
scaling `errorScaleMatrix`), and all $R$ step-$0$ errors lie in their calibrated ellipsoids, every
executed pair `(replanningState q, replanningControl q)` lies in `feasibleSet g b`. -/
theorem replanning_mem_feasibleSet_of_recursive_tube {R T nx nu nc : ℕ} (hT : 1 < T)
    {covReplan : Fin R → Matrix (Fin nx) (Fin nx) ℝ} (hS : ∀ q, (covReplan q).PosDef)
    {q₀ : Fin R → ℝ} (hq : ∀ q, 0 ≤ q₀ q)
    (fReplan : Fin R → StateVec nx → ControlVec nu → StateVec nx)
    (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (mpcPolicy : Fin R → StateVec nx → ControlVec nu) (x₀ : StateVec nx)
    (APlan : Fin R → Fin T → Matrix (Fin nx) (Fin nx) ℝ)
    (BPlan : Fin R → Fin T → Matrix (Fin nx) (Fin nu) ℝ)
    (VPlan : Fin R → StateVec nx → ControlVec nu → Matrix (Fin nx) (Fin nx) ℝ)
    (zPlan : Fin R → Fin T → StateVec nx) (vPlan : Fin R → Fin T → ControlVec nu)
    (ΦxPlan : Fin R → Fin T → Fin T → Matrix (Fin nx) (Fin nx) ℝ)
    (ΦuPlan : Fin R → Fin T → Fin T → Matrix (Fin nu) (Fin nx) ℝ)
    (g : Fin nc → StateVec nx → ControlVec nu → ℝ) (b : Fin nc → ℝ)
    (gxPlan : Fin R → Fin nc → Fin T → StateVec nx)
    (guPlan : Fin R → Fin nc → Fin T → ControlVec nu)
    (gLin : Fin nc → StateVec nx → ControlVec nu → ℝ)
    (hv₀ : ∀ q, vPlan q ⟨0, zero_lt_one.trans hT⟩ = replanningControl fReplan mpcPolicy x₀ q)
    (hV₀ : ∀ q, VPlan q (zPlan q ⟨0, zero_lt_one.trans hT⟩)
      (vPlan q ⟨0, zero_lt_one.trans hT⟩) = errorScaleMatrix (hS q) (q₀ q))
    (hgLin : ∀ q i, 0 ≤ gLin i (zPlan q ⟨0, zero_lt_one.trans hT⟩)
      (vPlan q ⟨0, zero_lt_one.trans hT⟩))
    (hBase : ∀ h0 : 0 < R, SatisfiesNonlinearSLSMPC fHat (APlan ⟨0, h0⟩) (BPlan ⟨0, h0⟩)
      (VPlan ⟨0, h0⟩) g b (gxPlan ⟨0, h0⟩) (guPlan ⟨0, h0⟩) gLin x₀
      (zPlan ⟨0, h0⟩) (vPlan ⟨0, h0⟩) (ΦxPlan ⟨0, h0⟩) (ΦuPlan ⟨0, h0⟩))
    (hStep : ∀ (m : ℕ) (hm : m + 1 < R),
      replanningState fReplan mpcPolicy x₀ ⟨m + 1, hm⟩ ∈
        slsStateTube (zPlan ⟨m, Nat.lt_of_succ_lt hm⟩) (ΦxPlan ⟨m, Nat.lt_of_succ_lt hm⟩) ⟨1, hT⟩ →
      SatisfiesNonlinearSLSMPC fHat (APlan ⟨m + 1, hm⟩) (BPlan ⟨m + 1, hm⟩) (VPlan ⟨m + 1, hm⟩)
        g b (gxPlan ⟨m + 1, hm⟩) (guPlan ⟨m + 1, hm⟩) gLin
        (replanningState fReplan mpcPolicy x₀ ⟨m + 1, hm⟩)
        (zPlan ⟨m + 1, hm⟩) (vPlan ⟨m + 1, hm⟩) (ΦxPlan ⟨m + 1, hm⟩) (ΦuPlan ⟨m + 1, hm⟩))
    (hErr : ∀ q, dynamicsError (fReplan q) fHat (replanningState fReplan mpcPolicy x₀ q)
      (replanningControl fReplan mpcPolicy x₀ q) ∈ errorEllipsoid (covReplan q) (q₀ q : EReal)) :
    ∀ q : Fin R, (replanningState fReplan mpcPolicy x₀ q,
      replanningControl fReplan mpcPolicy x₀ q) ∈ feasibleSet g b := by
  let t0 : Fin T := ⟨0, zero_lt_one.trans hT⟩; let t1 : Fin T := ⟨1, hT⟩
  have hflt1 : Finset.univ.filter (· < t1) = {t0} := by
    ext j; simp [Fin.lt_def, Fin.ext_iff, t0, t1]
  have hind : ∀ (m : ℕ) (hm : m < R),
      SatisfiesNonlinearSLSMPC fHat (APlan ⟨m, hm⟩) (BPlan ⟨m, hm⟩) (VPlan ⟨m, hm⟩) g b
        (gxPlan ⟨m, hm⟩) (guPlan ⟨m, hm⟩) gLin
        (replanningState fReplan mpcPolicy x₀ ⟨m, hm⟩)
        (zPlan ⟨m, hm⟩) (vPlan ⟨m, hm⟩) (ΦxPlan ⟨m, hm⟩) (ΦuPlan ⟨m, hm⟩) := by
    intro m; induction m with
    | zero =>
      intro hm
      simpa only [replanningState_zero fReplan mpcPolicy x₀ hm] using hBase hm
    | succ r ih =>
      intro hm; let r' : Fin R := ⟨r, Nat.lt_of_succ_lt hm⟩
      obtain ⟨hNom_r, hSLS_r, _⟩ := satisfiesNonlinearSLSMPC_iff.mp (ih r'.2)
      refine hStep r hm ?_
      have hΦ : ΦxPlan r' t1 t0 = errorScaleMatrix (hS r') (q₀ r') :=
        (hSLS_r.1 0 hT).trans (hV₀ r')
      have herr := hErr r'
      rw [errorEllipsoid_coe_eq_image_unitBall (hS r') (hq r')] at herr
      obtain ⟨ξ₀, hξ₀, hVξ⟩ := herr
      refine ⟨fun _ ↦ ξ₀, fun _ _ ↦ hξ₀, ?_⟩
      rw [replanningState_succ, slsStateResponse_def, hflt1, Finset.sum_singleton, hΦ, hVξ,
        (isNominalTrajectory_iff.mp hNom_r).2 0 hT,
        (isNominalTrajectory_iff.mp hNom_r).1 (zero_lt_one.trans hT), hv₀ r', add_dynamicsError]
  rintro ⟨m, hm⟩
  obtain ⟨hNom_m, _, hTight_m⟩ := satisfiesNonlinearSLSMPC_iff.mp (hind m hm)
  rw [← (isNominalTrajectory_iff.mp hNom_m).1 (zero_lt_one.trans hT), ← hv₀ ⟨m, hm⟩]
  exact initial_mem_feasibleSet_of_concatTightening (zero_lt_one.trans hT) hTight_m (hgLin ⟨m, hm⟩)

/-- **Receding-Horizon Closed-Loop Replanning Safety**: across $R$ receding-horizon solves of
`SatisfiesNonlinearSLSMPC` that are initially feasible at $q = 0$ and recursively feasible on each
preceding 1-step SLS state tube, all $R$ executed pairs `(replanningState q, replanningControl q)`
stay in `feasibleSet g b` with probability at least $1 - \sum_{q=0}^{R-1} \sigma_0^{(q)}$. -/
theorem replanning_rollout_constraint_prob {R T n nx nu nc : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (hT : 1 < T) {ρ : ℝ} {αReplan : Fin R → ℝ}
    (hρ : ρ ∈ Set.Ioc (0 : ℝ) 1) (hα : ∀ q, αReplan q ∈ Set.Ioo (0 : ℝ) 1)
    {covReplan : Fin R → Matrix (Fin nx) (Fin nx) ℝ} (hS : ∀ q, (covReplan q).PosDef)
    (fReplan : Fin R → Ω → StateVec nx → ControlVec nu → StateVec nx)
    (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (mpcPolicy : Fin R → Ω → StateVec nx → ControlVec nu)
    (xCal : Fin n → StateVec nx) (uCal : Fin n → ControlVec nu) (yCal : Fin n → Ω → StateVec nx)
    (x₀ : StateVec nx) (z₀ : Fin R → StateVec nx) (v₀ : Fin R → ControlVec nu)
    (APlan : Ω → Fin R → Fin T → Matrix (Fin nx) (Fin nx) ℝ)
    (BPlan : Ω → Fin R → Fin T → Matrix (Fin nx) (Fin nu) ℝ)
    (VPlan : Ω → Fin R → StateVec nx → ControlVec nu → Matrix (Fin nx) (Fin nx) ℝ)
    (zPlan : Ω → Fin R → Fin T → StateVec nx) (vPlan : Ω → Fin R → Fin T → ControlVec nu)
    (ΦxPlan : Ω → Fin R → Fin T → Fin T → Matrix (Fin nx) (Fin nx) ℝ)
    (ΦuPlan : Ω → Fin R → Fin T → Fin T → Matrix (Fin nu) (Fin nx) ℝ)
    (g : Fin nc → StateVec nx → ControlVec nu → ℝ) (b : Fin nc → ℝ)
    (gxPlan : Ω → Fin R → Fin nc → Fin T → StateVec nx)
    (guPlan : Ω → Fin R → Fin nc → Fin T → ControlVec nu)
    (gLin : Fin nc → StateVec nx → ControlVec nu → ℝ)
    (hcal : ∀ q, 1 - αReplan q ≤ ∑ i : Fin n, calibNormWeight ρ xCal uCal (z₀ q) (v₀ q) i)
    (hv₀ : ∀ ω q, vPlan ω q ⟨0, zero_lt_one.trans hT⟩ =
      replanningControl (fun r ↦ fReplan r ω) (fun r ↦ mpcPolicy r ω) x₀ q)
    (hV₀ : ∀ ω q, VPlan ω q (zPlan ω q ⟨0, zero_lt_one.trans hT⟩)
      (vPlan ω q ⟨0, zero_lt_one.trans hT⟩) = errorScaleMatrix (hS q)
        (calibThresholdReal ρ (αReplan q) (covReplan q) fHat xCal uCal
          (fun i ↦ yCal i ω) (z₀ q) (v₀ q)))
    (hgLin : ∀ ω q i, 0 ≤ gLin i (zPlan ω q ⟨0, zero_lt_one.trans hT⟩)
      (vPlan ω q ⟨0, zero_lt_one.trans hT⟩))
    (hBase : ∀ ω (h0 : 0 < R),
      SatisfiesNonlinearSLSMPC fHat (APlan ω ⟨0, h0⟩) (BPlan ω ⟨0, h0⟩) (VPlan ω ⟨0, h0⟩)
        g b (gxPlan ω ⟨0, h0⟩) (guPlan ω ⟨0, h0⟩) gLin x₀
        (zPlan ω ⟨0, h0⟩) (vPlan ω ⟨0, h0⟩) (ΦxPlan ω ⟨0, h0⟩) (ΦuPlan ω ⟨0, h0⟩))
    (hStep : ∀ ω (m : ℕ) (hm : m + 1 < R),
      replanningState (fun r ↦ fReplan r ω) (fun r ↦ mpcPolicy r ω) x₀ ⟨m + 1, hm⟩ ∈
        slsStateTube (zPlan ω ⟨m, Nat.lt_of_succ_lt hm⟩) (ΦxPlan ω ⟨m, Nat.lt_of_succ_lt hm⟩)
          ⟨1, hT⟩ →
      SatisfiesNonlinearSLSMPC fHat (APlan ω ⟨m + 1, hm⟩) (BPlan ω ⟨m + 1, hm⟩)
        (VPlan ω ⟨m + 1, hm⟩) g b (gxPlan ω ⟨m + 1, hm⟩) (guPlan ω ⟨m + 1, hm⟩) gLin
        (replanningState (fun r ↦ fReplan r ω) (fun r ↦ mpcPolicy r ω) x₀ ⟨m + 1, hm⟩)
        (zPlan ω ⟨m + 1, hm⟩) (vPlan ω ⟨m + 1, hm⟩) (ΦxPlan ω ⟨m + 1, hm⟩) (ΦuPlan ω ⟨m + 1, hm⟩))
    (hyCal : ∀ i, Measurable (yCal i))
    (hsTest : ∀ q, Measurable (fun ω ↦
      let xq := replanningState (fun r ↦ fReplan r ω) (fun r ↦ mpcPolicy r ω) x₀ q
      let uq := replanningControl (fun r ↦ fReplan r ω) (fun r ↦ mpcPolicy r ω) x₀ q
      ellipsoidalScore (covReplan q) fHat xq uq (fReplan q ω xq uq)))
    (hindep : ∀ q, ProbabilityTheory.iIndepFun (Fin.snoc (α := fun _ ↦ Ω → ℝ)
      (fun i ω ↦ ellipsoidalScore (covReplan q) fHat (xCal i) (uCal i) (yCal i ω))
      (fun ω ↦
        let xq := replanningState (fun r ↦ fReplan r ω) (fun r ↦ mpcPolicy r ω) x₀ q
        let uq := replanningControl (fun r ↦ fReplan r ω) (fun r ↦ mpcPolicy r ω) x₀ q
        ellipsoidalScore (covReplan q) fHat xq uq (fReplan q ω xq uq))) P) :
    1 - ∑ q : Fin R, replanningStepMiscoverage P ρ (αReplan q) (covReplan q) (fReplan q) fHat
          xCal uCal yCal (z₀ q) (v₀ q)
          (fun ω ↦ replanningState (fun r ↦ fReplan r ω) (fun r ↦ mpcPolicy r ω) x₀ q)
          (fun ω ↦ replanningControl (fun r ↦ fReplan r ω) (fun r ↦ mpcPolicy r ω) x₀ q) ≤
      P.real (⋂ q : Fin R,
        {ω | (replanningState (fun r ↦ fReplan r ω) (fun r ↦ mpcPolicy r ω) x₀ q,
          replanningControl (fun r ↦ fReplan r ω) (fun r ↦ mpcPolicy r ω) x₀ q) ∈
          feasibleSet g b}) := by
  refine (replanning_first_step_error_random_prob P hρ hα covReplan fReplan fHat xCal uCal yCal
    z₀ v₀ (fun q ω ↦ replanningState (fun r ↦ fReplan r ω) (fun r ↦ mpcPolicy r ω) x₀ q)
    (fun q ω ↦ replanningControl (fun r ↦ fReplan r ω) (fun r ↦ mpcPolicy r ω) x₀ q)
    hyCal hsTest hindep).trans (MeasureTheory.measureReal_mono fun ω hω ↦
      Set.mem_iInter.mpr fun q ↦ ?_)
  have hω' := Set.mem_iInter.mp hω
  exact replanning_mem_feasibleSet_of_recursive_tube hT hS
    (q₀ := fun r ↦ calibThresholdReal ρ (αReplan r) (covReplan r) fHat xCal uCal
      (fun i ↦ yCal i ω) (z₀ r) (v₀ r))
    (fun r ↦ calibThresholdReal_nonneg hρ.1.le (αReplan r) (covReplan r) fHat xCal uCal
      (fun i ↦ yCal i ω) (z₀ r) (v₀ r))
    (fun r ↦ fReplan r ω) fHat (fun r ↦ mpcPolicy r ω) x₀
    (APlan ω) (BPlan ω) (VPlan ω) (zPlan ω) (vPlan ω) (ΦxPlan ω) (ΦuPlan ω)
    g b (gxPlan ω) (guPlan ω) gLin (hv₀ ω) (hV₀ ω) (hgLin ω) (hBase ω) (hStep ω)
    (fun r ↦ by
      rw [coe_calibThresholdReal hρ.1.le (hα r).2 (covReplan r) fHat (fun i ↦ yCal i ω) (hcal r)]
      exact hω' r) q

end Papers.arxiv_2602_12047
