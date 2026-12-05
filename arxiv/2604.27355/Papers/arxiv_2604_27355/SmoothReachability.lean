module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brendan Gould, Chih-Yuan Chiu, Antoine P.
   Leeman, Kyriakos G. Vamvoudakis, Samuel Coogan, Glen Chou, "Over-Approximating Minimizer Sets
   of Constrained Convex Programs with Parametric Uncertainty via Reachability Analysis",
   arXiv:2604.27355v1, https://arxiv.org/abs/2604.27355v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_27355.ProblemAndPGD
public import Papers.arxiv_2604_27355.SLSErrorSystem
public import Papers.arxiv_2604_27355.SmoothLinearization

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smooth PGD Robust Steplength Satisfaction and Recursive Tube Bounds

Formalization under standard Lean axioms of the remaining smooth SLS reachability analysis in
Section 5.2 of `5_Methods.tex`, building directly on
`Papers.«arxiv-2604.27355».SmoothLinearization`.

## Main declarations (`namespace Papers.«arxiv-2604.27355»`)

* **Robust steplength & recursive tube conditions**: `constraintBlockRow`, `RobustConstraintCond`,
  `RecursiveTubeCond`, and `RecursiveTubeCond.nonneg`.
* **Theorem 2 & minimizer-set outer approximation**: `pgdIterate_of_isTrueRollout`,
  `robustSteplengthConstraintSatisfaction`, `robust_minimizerSet_overApproximation`, and
  `TubeSynthesisFeasible`.
* **Compiled-source discrepancy counterexamples**: `erratum_tube_index_zero_counterexample`,
  `erratum_robust_constraint_index_zero_counterexample`, `erratum_tube_stray_ap_counterexample`,
  and `erratum_disturbance_inclusion_missing_square_counterexample`.
* **Joint non-vacuity witness**: `smooth_unconstrained_joint_witness`.

## Source correspondence

Read against `5_Methods.tex`:

* `\label{Thm: Robust Steplength Constraint Satisfaction}`,
  `\label{Eqn: Inequality for Robust Constraint Satisfaction}`,
  `\label{Eqn: Inequality for Propagating Recursive Tube Bounds}`:
  `RobustConstraintCond`, `RecursiveTubeCond`, `robustSteplengthConstraintSatisfaction`,
  `robust_minimizerSet_overApproximation`.
* `\label{Eqn: NLP for Tightest Tube Size}`: `TubeSynthesisFeasible`.

## Formalization notes

* In Theorem 2 (Section V-B),
  `\ref{Thm: Robust Steplength Constraint Satisfaction}`:
  1. `\eqref{Eqn: Inequality for Robust Constraint Satisfaction}` and
     `\eqref{Eqn: Inequality for Propagating Recursive Tube Bounds}` write `(Φ_{ζd})_{k,0}` /
     `(Φ_{αd})_{k,0}` inside `\sum_{j=1}^k` instead of `(Φ_{ζd})_{k,j}` / `(Φ_{αd})_{k,j}`.
  2. `\eqref{Eqn: Inequality for Propagating Recursive Tube Bounds}` prepends a stray `a_p^⊤`
     inside the initial-error `‖·‖_∞` term.
  3. `\eqref{Eqn: Applying Disturbance Bound, Stacked}` omits the square on `\tau_j` on its
     right-hand side (`\tau_j M \mathbb{B}_\infty^{n+d}` instead of
     `\tau_j^2 M \mathbb{B}_\infty^{n+d}`).
  Counterexamples `erratum_tube_index_zero_counterexample`,
  `erratum_robust_constraint_index_zero_counterexample`, `erratum_tube_stray_ap_counterexample`,
  and `erratum_disturbance_inclusion_missing_square_counterexample` witness these discrepancies on
  admissible SLS responses and tube radii.
-/

@[expose] public section

noncomputable section

open Filter Matrix Metric Set TauCeti Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2604_27355

section RobustSteplengthAndTube

variable {n d N : ℕ}

/-- Stacked affine-constraint row vector `a_pᵀ Φ_{·,j}` for `p ∈ Fin 2`. -/
def constraintBlockRow {N n d : ℕ}
    (Φ : SystemResponse (N + 1) (StateIdx n d) Unit (Fin n) ℝ) (p : Fin 2)
    (k j : Fin (N + 1)) : StateIdx n d → ℝ :=
  fun l ↦ ∑ idx : StateIdx n d ⊕ Unit, steplengthSlope n d p idx * stateControlBlockAt Φ k j idx l

lemma constraintBlockRow_def {N n d : ℕ}
    (Φ : SystemResponse (N + 1) (StateIdx n d) Unit (Fin n) ℝ) (p : Fin 2)
    (k j : Fin (N + 1)) :
    constraintBlockRow Φ p k j = fun l ↦
      ∑ idx : StateIdx n d ⊕ Unit, steplengthSlope n d p idx * stateControlBlockAt Φ k j idx l :=
  rfl

@[simp, grind =] lemma constraintBlockRow_apply {N n d : ℕ}
    (Φ : SystemResponse (N + 1) (StateIdx n d) Unit (Fin n) ℝ) (p : Fin 2)
    (k j : Fin (N + 1)) (l : StateIdx n d) :
    constraintBlockRow Φ p k j l =
      ∑ idx : StateIdx n d ⊕ Unit, steplengthSlope n d p idx * stateControlBlockAt Φ k j idx l :=
  rfl

lemma constraintBlockRow_dotProduct {N n d : ℕ}
    (Φ : SystemResponse (N + 1) (StateIdx n d) Unit (Fin n) ℝ) (p : Fin 2)
    (k j : Fin (N + 1)) (v : StateIdx n d → ℝ) :
    steplengthSlope n d p ⬝ᵥ (stateControlBlockAt Φ k j *ᵥ v) =
      constraintBlockRow Φ p k j ⬝ᵥ v := by
  simp only [dotProduct, mulVec, constraintBlockRow, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Robust steplength constraint condition
`\eqref{Eqn: Inequality for Robust Constraint Satisfaction}`
(with corrected block index `j` in the sum over `j : Fin k.val`). -/
def RobustConstraintCond {n d N : ℕ}
    (Φ : SystemResponse (N + 1) (StateIdx n d) Unit (Fin n) ℝ)
    (ζHat : Fin (N + 1) → StateIdx n d → ℝ) (αHat : Fin (N + 1) → ℝ)
    (cAlpha CAlpha diamTheta : ℝ) (μ : StateIdx n d → ℝ) (τ : Fin (N + 1) → ℝ) : Prop :=
  ∀ k : Fin (N + 1), ∀ p : Fin 2,
    steplengthSlope n d p ⬝ᵥ Sum.elim (ζHat k) (fun _ : Unit ↦ αHat k) +
      steplengthOffset cAlpha CAlpha p +
      vecL1Norm (constraintBlockRow Φ p k 0) * diamTheta +
      ∑ j : Fin k.val, (τ ⟨j.val, by omega⟩) ^ 2 *
        vecL1Norm (fun l ↦
          constraintBlockRow Φ p k ⟨j.val + 1, by omega⟩ l * μ l) ≤ 0

lemma robustConstraintCond_def {n d N : ℕ}
    (Φ : SystemResponse (N + 1) (StateIdx n d) Unit (Fin n) ℝ)
    (ζHat : Fin (N + 1) → StateIdx n d → ℝ) (αHat : Fin (N + 1) → ℝ)
    (cAlpha CAlpha diamTheta : ℝ) (μ : StateIdx n d → ℝ) (τ : Fin (N + 1) → ℝ) :
    RobustConstraintCond Φ ζHat αHat cAlpha CAlpha diamTheta μ τ =
      (∀ k : Fin (N + 1), ∀ p : Fin 2,
        steplengthSlope n d p ⬝ᵥ Sum.elim (ζHat k) (fun _ : Unit ↦ αHat k) +
          steplengthOffset cAlpha CAlpha p +
          vecL1Norm (constraintBlockRow Φ p k 0) * diamTheta +
          ∑ j : Fin k.val, (τ ⟨j.val, by omega⟩) ^ 2 *
            vecL1Norm (fun l ↦
              constraintBlockRow Φ p k ⟨j.val + 1, by omega⟩ l * μ l) ≤ 0) :=
  rfl

@[simp, grind =] lemma robustConstraintCond_iff {n d N : ℕ}
    (Φ : SystemResponse (N + 1) (StateIdx n d) Unit (Fin n) ℝ)
    (ζHat : Fin (N + 1) → StateIdx n d → ℝ) (αHat : Fin (N + 1) → ℝ)
    (cAlpha CAlpha diamTheta : ℝ) (μ : StateIdx n d → ℝ) (τ : Fin (N + 1) → ℝ) :
    RobustConstraintCond Φ ζHat αHat cAlpha CAlpha diamTheta μ τ ↔
      (∀ k : Fin (N + 1), ∀ p : Fin 2,
        steplengthSlope n d p ⬝ᵥ Sum.elim (ζHat k) (fun _ : Unit ↦ αHat k) +
          steplengthOffset cAlpha CAlpha p +
          vecL1Norm (constraintBlockRow Φ p k 0) * diamTheta +
          ∑ j : Fin k.val, (τ ⟨j.val, by omega⟩) ^ 2 *
            vecL1Norm (fun l ↦
              constraintBlockRow Φ p k ⟨j.val + 1, by omega⟩ l * μ l) ≤ 0) :=
  Iff.rfl

/-- Recursive tube bound condition `\eqref{Eqn: Inequality for Propagating Recursive Tube Bounds}`
(with corrected block index `j` and without the stray `a_p^⊤` in the initial term). -/
def RecursiveTubeCond {n d N : ℕ}
    (Φ : SystemResponse (N + 1) (StateIdx n d) Unit (Fin n) ℝ)
    (diamTheta : ℝ) (μ : StateIdx n d → ℝ) (τ : Fin (N + 1) → ℝ) : Prop :=
  ∀ k : Fin (N + 1),
    matLInfOpNorm (stateControlBlockAt Φ k 0) * diamTheta +
      ∑ j : Fin k.val, (τ ⟨j.val, by omega⟩) ^ 2 *
        matLInfOpNorm (stateControlBlockAt Φ k ⟨j.val + 1, by omega⟩ * Matrix.diagonal μ) ≤ τ k

lemma recursiveTubeCond_def {n d N : ℕ}
    (Φ : SystemResponse (N + 1) (StateIdx n d) Unit (Fin n) ℝ)
    (diamTheta : ℝ) (μ : StateIdx n d → ℝ) (τ : Fin (N + 1) → ℝ) :
    RecursiveTubeCond Φ diamTheta μ τ =
      (∀ k : Fin (N + 1),
        matLInfOpNorm (stateControlBlockAt Φ k 0) * diamTheta +
          ∑ j : Fin k.val, (τ ⟨j.val, by omega⟩) ^ 2 *
            matLInfOpNorm (stateControlBlockAt Φ k ⟨j.val + 1, by omega⟩ *
              Matrix.diagonal μ) ≤ τ k) :=
  rfl

@[simp, grind =] lemma recursiveTubeCond_iff {n d N : ℕ}
    (Φ : SystemResponse (N + 1) (StateIdx n d) Unit (Fin n) ℝ)
    (diamTheta : ℝ) (μ : StateIdx n d → ℝ) (τ : Fin (N + 1) → ℝ) :
    RecursiveTubeCond Φ diamTheta μ τ ↔
      (∀ k : Fin (N + 1),
        matLInfOpNorm (stateControlBlockAt Φ k 0) * diamTheta +
          ∑ j : Fin k.val, (τ ⟨j.val, by omega⟩) ^ 2 *
            matLInfOpNorm (stateControlBlockAt Φ k ⟨j.val + 1, by omega⟩ *
              Matrix.diagonal μ) ≤ τ k) :=
  Iff.rfl

/-- Every tube radius `τ k` satisfying `RecursiveTubeCond` with `0 ≤ diamTheta` is automatically
nonnegative. -/
theorem RecursiveTubeCond.nonneg {n d N : ℕ}
    {Φ : SystemResponse (N + 1) (StateIdx n d) Unit (Fin n) ℝ}
    {diamTheta : ℝ} (hdiam : 0 ≤ diamTheta) {μ : StateIdx n d → ℝ} {τ : Fin (N + 1) → ℝ}
    (hRT : RecursiveTubeCond Φ diamTheta μ τ) (k : Fin (N + 1)) : 0 ≤ τ k := by
  have h0 : 0 ≤ matLInfOpNorm (stateControlBlockAt Φ k 0) * diamTheta :=
    mul_nonneg (matLInfOpNorm_nonneg _) hdiam
  have hsum : 0 ≤ ∑ j : Fin k.val, (τ ⟨j.val, by omega⟩) ^ 2 *
      matLInfOpNorm (stateControlBlockAt Φ k ⟨j.val + 1, by omega⟩ * Matrix.diagonal μ) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (matLInfOpNorm_nonneg _)
  linarith [hRT k]

/-- State rollouts under `IsTrueRollout (pgdStep J C)` coincide at the variable coordinates with
`pgdIterate J C`. -/
theorem pgdIterate_of_isTrueRollout {n d N : ℕ}
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n)))
    {ζ : Fin (N + 1) → StateIdx n d → ℝ} {α : Fin (N + 1) → ℝ}
    (hroll : IsTrueRollout (pgdStep J C) N ζ α)
    (hinitθ : ∀ k : Fin (N + 1), (pairOfStateVec (ζ k)).2 = (pairOfStateVec (ζ 0)).2) :
    ∀ m (hm : m < N + 1),
      (pairOfStateVec (ζ ⟨m, hm⟩)).1 =
        pgdIterate J C (pairOfStateVec (ζ 0)).1 (pairOfStateVec (ζ 0)).2 m
          (fun j : Fin m ↦ α ⟨j.val, by omega⟩) := by
  intro m
  induction m with
  | zero => intro hm; simp [pgdIterate_zero]
  | succ m ih =>
    intro hm
    have hmN : m < N := Nat.lt_of_succ_lt_succ hm
    have hstep := hroll ⟨m, hmN⟩
    rw [pgdIterate_succ]
    have hprev := ih (Nat.lt_of_succ_lt hm)
    have hcast : (⟨m, hmN⟩ : Fin N).castSucc = ⟨m, Nat.lt_of_succ_lt hm⟩ := rfl
    have hsucc : (⟨m, hmN⟩ : Fin N).succ = ⟨m + 1, hm⟩ := rfl
    rw [hsucc, hcast] at hstep
    ext i
    have h1 := congrFun hstep (Sum.inl i)
    rw [fullPgdStep_inl] at h1
    change (pairOfStateVec (ζ ⟨m + 1, hm⟩)).1.ofLp i = _
    rw [pairOfStateVec_fst_apply, h1, hprev, hinitθ ⟨m, Nat.lt_of_succ_lt hm⟩]
    rfl

/-- **Theorem 2 (`Thm: Robust Steplength Constraint Satisfaction`)**:
Under objective, parameter, and affine-constraint assumptions, a gradient Lipschitz constant `μ` on
`trajStateControlDomain`, an admissible SLS response `Φ`, and the recursive tube / robust constraint
inequalities `RobustConstraintCond` & `RecursiveTubeCond`, every true trajectory generated from
`(ξ₀, θ)` with `ξ₀ ∈ S₀`, `θ ∈ Θ` and feedback
`α_k = affineOutputFeedback (gainFromSysResp Φ) αHat y yHat k` satisfies
`‖(ζ_k - ζ̂_k, α_k - α̂_k)‖_∞ ≤ τ_k` and `α_k, α̂_k ∈ [c_α, C_α]` for all `k ∈ Fin (N + 1)`. -/
theorem robustSteplengthConstraintSatisfaction
    {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C S₀ : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {m L cAlpha CAlpha : ℝ}
    (hJ : ObjAssumptions J Θ m L) (hC_ne : C.Nonempty) (haff : IsAffineConstraint C)
    (hΘ : ParamAssumptions Θ)
    {μ : StateIdx n d → ℝ} (hμ_nn : ∀ i, 0 ≤ μ i)
    (hμ : ∀ p ∈ trajStateControlDomain J C S₀ Θ cAlpha CAlpha,
      ∀ q ∈ trajStateControlDomain J C S₀ Θ cAlpha CAlpha,
      ∀ i : StateIdx n d,
        vecL1Norm (gradFullPgdCoord (fullPgdStep (pgdStep J C)) i p.1 p.2 -
          gradFullPgdCoord (fullPgdStep (pgdStep J C)) i q.1 q.2) ≤
          μ i * vecLInfNorm (Sum.elim (p.1 - q.1) (fun _ : Unit ↦ p.2 - q.2)))
    {ζ ζHat : Fin (N + 1) → StateIdx n d → ℝ} {α αHat : Fin (N + 1) → ℝ}
    {ξ₀ : EuclideanSpace ℝ (Fin n)} (hξ₀ : ξ₀ ∈ S₀)
    {θ θHat : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) (hθHat : θHat ∈ Θ)
    (hζ0 : ζ 0 = stateVecOfPair ξ₀ θ) (hζHat0 : ζHat 0 = stateVecOfPair ξ₀ θHat)
    (hζ : IsTrueRollout (pgdStep J C) N ζ α)
    (hζHat : IsNominalRollout (pgdStep J C) N ζHat αHat)
    {Φ : SystemResponse (N + 1) (StateIdx n d) Unit (Fin n) ℝ}
    (hΦ : Φ.IsSLSSystemResponse (downshiftZ (N + 1) (StateIdx n d) ℝ)
      (stackedJacobianState (fullPgdStep (pgdStep J C)) ζHat αHat)
      (stackedJacobianControl (fullPgdStep (pgdStep J C)) ζHat αHat)
      (stackedOutputMatrix N n d))
    (hfb : ∀ k : Fin (N + 1),
      α k = affineOutputFeedback (gainFromSysResp Φ) αHat (trueOutput ζ) (trueOutput ζHat) k)
    {τ : Fin (N + 1) → ℝ}
    (hRC : RobustConstraintCond Φ ζHat αHat cAlpha CAlpha (Metric.diam Θ) μ τ)
    (hRT : RecursiveTubeCond Φ (Metric.diam Θ) μ τ) :
    ∀ k : Fin (N + 1),
      vecLInfNorm (Sum.elim (ζ k - ζHat k) (fun _ : Unit ↦ α k - αHat k)) ≤ τ k ∧
        α k ∈ Set.Icc cAlpha CAlpha ∧ αHat k ∈ Set.Icc cAlpha CAlpha := by
  have hc1 := contDiff_fullPgdStep_of_isAffine hJ hC_ne haff
  have hdom_conv := convex_trajStateControlDomain J C S₀ hΘ.convex cAlpha CAlpha
  let r : Fin N → StateIdx n d → ℝ := fun j ↦
    linearizationError (fullPgdStep (pgdStep J C)) (ζ j.castSucc) (α j.castSucc)
      (ζHat j.castSucc) (αHat j.castSucc)
  have hblock : ∀ k : Fin (N + 1),
      Sum.elim (ζ k - ζHat k) (fun _ : Unit ↦ α k - αHat k) =
        stateControlBlockAt Φ k 0 *ᵥ (ζ 0 - ζHat 0) +
          ∑ j : Fin k.val, stateControlBlockAt Φ k ⟨j.val + 1, by omega⟩ *ᵥ r ⟨j.val, by omega⟩ :=
    pgdClosedLoopBlock_eq_sum (pgdStep J C) hΦ hζ hζHat hfb
  have hΔζ0 : vecLInfNorm (ζ 0 - ζHat 0) ≤ Metric.diam Θ := by
    rw [hζ0, hζHat0, ← stateVecOfPair_sub, sub_self, stateVecOfPair_def]
    rw [show (fun i ↦ (0 : EuclideanSpace ℝ (Fin n)).ofLp i) = (0 : Fin n → ℝ) from rfl,
      vecLInfNorm_sum_elim, show vecLInfNorm (0 : Fin n → ℝ) = 0 from norm_zero,
      max_eq_right (vecLInfNorm_nonneg _)]
    exact vecLInfNorm_sub_param_le_diam hΘ.isCompact hθ hθHat
  have hind : ∀ m (hm : m < N + 1),
      vecLInfNorm (Sum.elim (ζ ⟨m, hm⟩ - ζHat ⟨m, hm⟩) (fun _ : Unit ↦ α ⟨m, hm⟩ - αHat ⟨m, hm⟩)) ≤
        τ ⟨m, hm⟩ ∧
      α ⟨m, hm⟩ ∈ Set.Icc cAlpha CAlpha ∧ αHat ⟨m, hm⟩ ∈ Set.Icc cAlpha CAlpha := by
    intro m
    induction m using Nat.strong_induction_on with | ind m ih =>
      intro hm
      let k : Fin (N + 1) := ⟨m, hm⟩
      have hr_bd : ∀ j : Fin k.val,
          ∃ w : StateIdx n d → ℝ,
            r ⟨j.val, by omega⟩ = Matrix.diagonal μ *ᵥ w ∧
            vecLInfNorm w ≤ (τ ⟨j.val, by omega⟩) ^ 2 := by
        intro j
        have hj_lt : j.val < m := j.isLt
        have hj_bnd : j.val < N + 1 := by omega
        have hih_j := ih j.val hj_lt hj_bnd
        let kj : Fin (N + 1) := ⟨j.val, hj_bnd⟩
        have hjN : j.val < N := by omega
        have hkj_cast : (⟨j.val, hjN⟩ : Fin N).castSucc = kj := rfl
        have hζ_mem : (ζ kj, α kj) ∈ trajStateControlDomain J C S₀ Θ cAlpha CAlpha := by
          refine ⟨?_, ?_, hih_j.2.1⟩
          · have hiter := pgdIterate_of_isTrueRollout J C hζ
              (param_eq_init_of_isTrueRollout hζ) j.val hj_bnd
            rw [hiter, hζ0, pairOfStateVec_stateVecOfPair]
            refine forwardReachableSet_subset_trajConvexHull J C S₀ Θ cAlpha CAlpha hξ₀
              j.val (fun i ↦ (ih i.val (by omega) (by omega)).2.1) ⟨θ, hθ, rfl⟩
          · rw [param_eq_init_of_isTrueRollout hζ kj, hζ0, pairOfStateVec_stateVecOfPair]; exact hθ
        have hζHat_mem : (ζHat kj, αHat kj) ∈ trajStateControlDomain J C S₀ Θ cAlpha CAlpha := by
          refine ⟨?_, ?_, hih_j.2.2⟩
          · have hiter := pgdIterate_of_isTrueRollout J C hζHat
              (param_eq_init_of_isTrueRollout hζHat) j.val hj_bnd
            rw [hiter, hζHat0, pairOfStateVec_stateVecOfPair]
            refine forwardReachableSet_subset_trajConvexHull J C S₀ Θ cAlpha CAlpha hξ₀
              j.val (fun i ↦ (ih i.val (by omega) (by omega)).2.2) ⟨θHat, hθHat, rfl⟩
          · rw [param_eq_init_of_isTrueRollout hζHat kj, hζHat0, pairOfStateVec_stateVecOfPair]
            exact hθHat
        have hlin_abs : ∀ i : StateIdx n d, |r ⟨j.val, hjN⟩ i| ≤ μ i * (τ kj) ^ 2 := fun i ↦ by
          dsimp only [r]; rw [hkj_cast]
          have hle := abs_linearizationError_le hdom_conv hc1 hμ_nn hμ hζ_mem hζHat_mem i
          have hpow : (vecLInfNorm
              (Sum.elim (ζ kj - ζHat kj) (fun _ : Unit ↦ α kj - αHat kj))) ^ 2 ≤ (τ kj) ^ 2 :=
            pow_le_pow_left₀ (vecLInfNorm_nonneg _) hih_j.1 2
          exact hle.trans (mul_le_mul_of_nonneg_left hpow (hμ_nn i))
        let w : StateIdx n d → ℝ := fun i ↦ if μ i = 0 then 0 else r ⟨j.val, hjN⟩ i / μ i
        refine ⟨w, ?_, ?_⟩
        · ext i; simp only [Matrix.mulVec_diagonal, w]
          by_cases hμi : μ i = 0
          · have hr0 : |r ⟨j.val, hjN⟩ i| ≤ 0 := by simpa [hμi] using hlin_abs i
            simp [hμi, abs_nonpos_iff.mp hr0]
          · simp [hμi, mul_div_cancel₀ _ hμi]
        · rw [vecLInfNorm_le_iff (sq_nonneg (τ kj))]; intro i; dsimp only [w]
          by_cases hμi : μ i = 0
          · simp [hμi, sq_nonneg]
          · have hμ_pos : 0 < μ i := lt_of_le_of_ne (hμ_nn i) (Ne.symm hμi)
            simp only [hμi, ↓reduceIte, abs_div, abs_of_pos hμ_pos, div_le_iff₀ hμ_pos]
            simpa [mul_comm] using hlin_abs i
      choose w hw_eq hw_le using hr_bd
      have htube_k :
          vecLInfNorm (Sum.elim (ζ k - ζHat k) (fun _ : Unit ↦ α k - αHat k)) ≤ τ k := by
        rw [hblock k, vecLInfNorm_def]
        have htri : ‖stateControlBlockAt Φ k 0 *ᵥ (ζ 0 - ζHat 0) +
              ∑ j : Fin k.val,
                stateControlBlockAt Φ k ⟨j.val + 1, by omega⟩ *ᵥ r ⟨j.val, by omega⟩‖ ≤
            ‖stateControlBlockAt Φ k 0 *ᵥ (ζ 0 - ζHat 0)‖ +
              ∑ j : Fin k.val,
                ‖stateControlBlockAt Φ k ⟨j.val + 1, by omega⟩ *ᵥ r ⟨j.val, by omega⟩‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
        have h0 : vecLInfNorm (stateControlBlockAt Φ k 0 *ᵥ (ζ 0 - ζHat 0)) ≤
            matLInfOpNorm (stateControlBlockAt Φ k 0) * Metric.diam Θ :=
          (vecLInfNorm_mulVec_le _ _).trans
            (mul_le_mul_of_nonneg_left hΔζ0 (matLInfOpNorm_nonneg _))
        have hj_term : ∀ j : Fin k.val,
            vecLInfNorm (stateControlBlockAt Φ k ⟨j.val + 1, by omega⟩ *ᵥ r ⟨j.val, by omega⟩) ≤
              (τ ⟨j.val, by omega⟩) ^ 2 *
                matLInfOpNorm (stateControlBlockAt Φ k ⟨j.val + 1, by omega⟩ * Matrix.diagonal μ) :=
          fun j ↦ by
            rw [hw_eq j, mulVec_mulVec]
            exact ((vecLInfNorm_mulVec_le _ _).trans (mul_le_mul_of_nonneg_left (hw_le j)
              (matLInfOpNorm_nonneg _))).trans_eq (by ring)
        have hsum_le := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin k.val))) ↦
          hj_term j
        simp only [vecLInfNorm_def] at h0 hsum_le
        exact (htri.trans (add_le_add h0 hsum_le)).trans (hRT k)
      have hα_mem : α k ∈ Set.Icc cAlpha CAlpha := by
        rw [steplength_mem_Icc_iff_affine n d cAlpha CAlpha (ζ k) (α k)]
        intro p
        have hsplit : Sum.elim (ζ k) (fun _ : Unit ↦ α k) =
            Sum.elim (ζHat k) (fun _ : Unit ↦ αHat k) +
              Sum.elim (ζ k - ζHat k) (fun _ : Unit ↦ α k - αHat k) := by
          ext (i | _) <;> simp
        rw [hsplit, dotProduct_add, hblock k, dotProduct_add,
          constraintBlockRow_dotProduct Φ p k 0]
        have hsum_dot :
            steplengthSlope n d p ⬝ᵥ ∑ j : Fin k.val,
                stateControlBlockAt Φ k ⟨j.val + 1, by omega⟩ *ᵥ r ⟨j.val, by omega⟩ =
              ∑ j : Fin k.val,
                constraintBlockRow Φ p k ⟨j.val + 1, by omega⟩ ⬝ᵥ r ⟨j.val, by omega⟩ := by
          rw [dotProduct_sum]
          exact Finset.sum_congr rfl fun j _ ↦
            constraintBlockRow_dotProduct Φ p k ⟨j.val + 1, by omega⟩ (r ⟨j.val, by omega⟩)
        rw [hsum_dot]
        have hbd0 : constraintBlockRow Φ p k 0 ⬝ᵥ (ζ 0 - ζHat 0) ≤
            vecL1Norm (constraintBlockRow Φ p k 0) * Metric.diam Θ :=
          (le_abs_self _).trans ((abs_dotProduct_le_vecL1Norm_mul_vecLInfNorm _ _).trans
            (mul_le_mul_of_nonneg_left hΔζ0 (vecL1Norm_nonneg _)))
        have hbdj : ∀ j : Fin k.val,
            constraintBlockRow Φ p k ⟨j.val + 1, by omega⟩ ⬝ᵥ r ⟨j.val, by omega⟩ ≤
              (τ ⟨j.val, by omega⟩) ^ 2 *
                vecL1Norm (fun l ↦ constraintBlockRow Φ p k ⟨j.val + 1, by omega⟩ l * μ l) := by
          intro j
          rw [hw_eq j, dotProduct_mulVec]
          have h1 := abs_dotProduct_le_vecL1Norm_mul_vecLInfNorm
            (fun l ↦ constraintBlockRow Φ p k ⟨j.val + 1, by omega⟩ l * μ l) (w j)
          have h2 : (fun l ↦ constraintBlockRow Φ p k ⟨j.val + 1, by omega⟩ l * μ l) =
              (constraintBlockRow Φ p k ⟨j.val + 1, by omega⟩) ᵥ* Matrix.diagonal μ := by
            ext l
            simp [vecMul, dotProduct, Matrix.diagonal_apply, mul_comm]
          rw [← h2]
          exact ((le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left (hw_le j)
            (vecL1Norm_nonneg _)))).trans_eq (by ring)
        have hsum_le := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin k.val))) ↦
          hbdj j
        linarith [hRC k p]
      have hαHat_mem : αHat k ∈ Set.Icc cAlpha CAlpha := by
        rw [steplength_mem_Icc_iff_affine n d cAlpha CAlpha (ζHat k) (αHat k)]
        intro p
        have h0_1 : 0 ≤ vecL1Norm (constraintBlockRow Φ p k 0) * Metric.diam Θ :=
          mul_nonneg (vecL1Norm_nonneg _) Metric.diam_nonneg
        have h0_2 : 0 ≤ ∑ j : Fin k.val, (τ ⟨j.val, by omega⟩) ^ 2 *
            vecL1Norm (fun l ↦ constraintBlockRow Φ p k ⟨j.val + 1, by omega⟩ l * μ l) :=
          Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (vecL1Norm_nonneg _)
        linarith [hRC k p]
      exact ⟨htube_k, hα_mem, hαHat_mem⟩
  exact fun k ↦ hind k.val k.isLt

/-- Combined minimizer-set outer approximation: at horizon `N`, under objective, parameter, and
affine-constraint assumptions, `0 < c_α ≤ C_α`, gradient Lipschitz bound `μ` on
`trajStateControlDomain`, and the Theorem 2 tube/constraint inequalities, every true parameter
`θ ∈ Θ` produces an end-of-horizon state `ξ_N` within `ℓ∞`-tube radius `τ_N` of the nominal
iterate `ξ̂_N`, and `minimizerSet J C Θ` lies within Euclidean distance `√n τ_N + β_N(ξ₀)` of
`ξ̂_N`. -/
theorem robust_minimizerSet_overApproximation
    {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C S₀ : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {m L cAlpha CAlpha : ℝ}
    (hJ : ObjAssumptions J Θ m L) (hC_ne : C.Nonempty) (haff : IsAffineConstraint C)
    (hΘ : ParamAssumptions Θ)
    (hcα : 0 < cAlpha) (hcC : cAlpha ≤ CAlpha)
    {μ : StateIdx n d → ℝ} (hμ_nn : ∀ i, 0 ≤ μ i)
    (hμ : ∀ p ∈ trajStateControlDomain J C S₀ Θ cAlpha CAlpha,
      ∀ q ∈ trajStateControlDomain J C S₀ Θ cAlpha CAlpha,
      ∀ i : StateIdx n d,
        vecL1Norm (gradFullPgdCoord (fullPgdStep (pgdStep J C)) i p.1 p.2 -
          gradFullPgdCoord (fullPgdStep (pgdStep J C)) i q.1 q.2) ≤
          μ i * vecLInfNorm (Sum.elim (p.1 - q.1) (fun _ : Unit ↦ p.2 - q.2)))
    {ζHat : Fin (N + 1) → StateIdx n d → ℝ} {αHat : Fin (N + 1) → ℝ}
    {ξ₀ : EuclideanSpace ℝ (Fin n)} (hξ₀ : ξ₀ ∈ S₀)
    {θHat : EuclideanSpace ℝ (Fin d)} (hθHat : θHat ∈ Θ)
    (hζHat0 : ζHat 0 = stateVecOfPair ξ₀ θHat)
    (hζHat : IsNominalRollout (pgdStep J C) N ζHat αHat)
    {Φ : SystemResponse (N + 1) (StateIdx n d) Unit (Fin n) ℝ}
    (hΦ : Φ.IsSLSSystemResponse (downshiftZ (N + 1) (StateIdx n d) ℝ)
      (stackedJacobianState (fullPgdStep (pgdStep J C)) ζHat αHat)
      (stackedJacobianControl (fullPgdStep (pgdStep J C)) ζHat αHat)
      (stackedOutputMatrix N n d))
    {τ : Fin (N + 1) → ℝ}
    (hRC : RobustConstraintCond Φ ζHat αHat cAlpha CAlpha (Metric.diam Θ) μ τ)
    (hRT : RecursiveTubeCond Φ (Metric.diam Θ) μ τ) :
    minimizerSet J C Θ ⊆
      {ξ | ‖ξ - (pairOfStateVec (ζHat (Fin.last N))).1‖ ≤
        Real.sqrt n * τ (Fin.last N) +
          convergenceRadius J C Θ m L cAlpha CAlpha N ξ₀} := by
  have hC := haff.constraintAssumptions hC_ne
  intro ξ hξ
  rw [minimizerSet_eq_image hJ hC] at hξ
  rcases hξ with ⟨θ, hθ, rfl⟩
  let ζ₀ : StateIdx n d → ℝ := stateVecOfPair ξ₀ θ
  obtain ⟨⟨ζ, α⟩, ⟨hinit, hroll, hfb⟩, _⟩ :=
    existsUnique_closedLoopRollout (pgdStep J C) (gainFromSysResp Φ) ζ₀ ζHat αHat
  have hsat := robustSteplengthConstraintSatisfaction hJ hC_ne haff hΘ hμ_nn hμ
    hξ₀ hθ hθHat hinit hζHat0 hroll hζHat hΦ hfb hRC hRT
  have hiter := pgdIterate_of_isTrueRollout J C hroll
    (param_eq_init_of_isTrueRollout hroll) N (Nat.lt_succ_self N)
  have hconv := pgdIterate_norm_sub_xiStar_le_convergenceRadius hJ hC hΘ hcα hcC ξ₀ N
    (fun j ↦ (hsat ⟨j.val, by omega⟩).2.1) hθ
  have hlast_eq : (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)) = Fin.last N := Fin.ext rfl
  have htubeN : vecLInfNorm ((pairOfStateVec (ζ (Fin.last N))).1.ofLp -
      (pairOfStateVec (ζHat (Fin.last N))).1.ofLp) ≤ τ (Fin.last N) := by
    have hle := (hsat (Fin.last N)).1
    rw [vecLInfNorm_sum_elim] at hle
    have hfst : vecLInfNorm ((pairOfStateVec (ζ (Fin.last N))).1.ofLp -
        (pairOfStateVec (ζHat (Fin.last N))).1.ofLp) ≤
        vecLInfNorm (ζ (Fin.last N) - ζHat (Fin.last N)) := by
      rw [vecLInfNorm_le_iff (vecLInfNorm_nonneg _)]
      intro i
      simpa [pairOfStateVec_fst_apply] using
        abs_apply_le_vecLInfNorm (ζ (Fin.last N) - ζHat (Fin.last N)) (Sum.inl i)
    exact hfst.trans ((le_max_left _ _).trans hle)
  have hnorm_tube : ‖(pairOfStateVec (ζ (Fin.last N))).1 -
      (pairOfStateVec (ζHat (Fin.last N))).1‖ ≤ Real.sqrt n * τ (Fin.last N) := by
    have h1 := euclidNorm_le_sqrt_mul_vecLInfNorm
      ((pairOfStateVec (ζ (Fin.last N))).1 - (pairOfStateVec (ζHat (Fin.last N))).1)
    have h2 : Real.sqrt (Fintype.card (Fin n)) * vecLInfNorm
        ((pairOfStateVec (ζ (Fin.last N))).1.ofLp -
          (pairOfStateVec (ζHat (Fin.last N))).1.ofLp) ≤ Real.sqrt n * τ (Fin.last N) := by
      rw [Fintype.card_fin]
      exact mul_le_mul_of_nonneg_left htubeN (Real.sqrt_nonneg _)
    exact h1.trans h2
  rw [hlast_eq, hinit, pairOfStateVec_stateVecOfPair] at hiter
  rw [← hiter] at hconv
  have htri : ‖xiStar J C θ - (pairOfStateVec (ζHat (Fin.last N))).1‖ ≤
      ‖(pairOfStateVec (ζ (Fin.last N))).1 - (pairOfStateVec (ζHat (Fin.last N))).1‖ +
        ‖(pairOfStateVec (ζ (Fin.last N))).1 - xiStar J C θ‖ := by
    have hrew : xiStar J C θ - (pairOfStateVec (ζHat (Fin.last N))).1 =
        ((pairOfStateVec (ζ (Fin.last N))).1 - (pairOfStateVec (ζHat (Fin.last N))).1) -
          ((pairOfStateVec (ζ (Fin.last N))).1 - xiStar J C θ) := by abel
    rw [hrew]
    exact norm_sub_le _ _
  exact htri.trans (add_le_add hnorm_tube hconv)

/-- Feasibility predicate for the tube-synthesis NLP
`\eqref{Eqn: NLP for Tightest Tube Size}`. -/
def TubeSynthesisFeasible {n d N : ℕ}
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n))) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (ξ₀ : EuclideanSpace ℝ (Fin n)) (cAlpha CAlpha : ℝ) (μ : StateIdx n d → ℝ)
    (ζHat : Fin (N + 1) → StateIdx n d → ℝ) (αHat : Fin (N + 1) → ℝ)
    (Φ : SystemResponse (N + 1) (StateIdx n d) Unit (Fin n) ℝ)
    (τ : Fin (N + 1) → ℝ) : Prop :=
  (∃ θHat ∈ Θ, ζHat 0 = stateVecOfPair ξ₀ θHat) ∧
  IsNominalRollout (pgdStep J C) N ζHat αHat ∧
  Φ.IsSLSSystemResponse (downshiftZ (N + 1) (StateIdx n d) ℝ)
    (stackedJacobianState (fullPgdStep (pgdStep J C)) ζHat αHat)
    (stackedJacobianControl (fullPgdStep (pgdStep J C)) ζHat αHat)
    (stackedOutputMatrix N n d) ∧
  RobustConstraintCond Φ ζHat αHat cAlpha CAlpha (Metric.diam Θ) μ τ ∧
  RecursiveTubeCond Φ (Metric.diam Θ) μ τ

lemma tubeSynthesisFeasible_def {n d N : ℕ}
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n))) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (ξ₀ : EuclideanSpace ℝ (Fin n)) (cAlpha CAlpha : ℝ) (μ : StateIdx n d → ℝ)
    (ζHat : Fin (N + 1) → StateIdx n d → ℝ) (αHat : Fin (N + 1) → ℝ)
    (Φ : SystemResponse (N + 1) (StateIdx n d) Unit (Fin n) ℝ)
    (τ : Fin (N + 1) → ℝ) :
    TubeSynthesisFeasible J C Θ ξ₀ cAlpha CAlpha μ ζHat αHat Φ τ =
      ((∃ θHat ∈ Θ, ζHat 0 = stateVecOfPair ξ₀ θHat) ∧
      IsNominalRollout (pgdStep J C) N ζHat αHat ∧
      Φ.IsSLSSystemResponse (downshiftZ (N + 1) (StateIdx n d) ℝ)
        (stackedJacobianState (fullPgdStep (pgdStep J C)) ζHat αHat)
        (stackedJacobianControl (fullPgdStep (pgdStep J C)) ζHat αHat)
        (stackedOutputMatrix N n d) ∧
      RobustConstraintCond Φ ζHat αHat cAlpha CAlpha (Metric.diam Θ) μ τ ∧
      RecursiveTubeCond Φ (Metric.diam Θ) μ τ) :=
  rfl

@[simp, grind =] lemma tubeSynthesisFeasible_iff {n d N : ℕ}
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n))) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (ξ₀ : EuclideanSpace ℝ (Fin n)) (cAlpha CAlpha : ℝ) (μ : StateIdx n d → ℝ)
    (ζHat : Fin (N + 1) → StateIdx n d → ℝ) (αHat : Fin (N + 1) → ℝ)
    (Φ : SystemResponse (N + 1) (StateIdx n d) Unit (Fin n) ℝ)
    (τ : Fin (N + 1) → ℝ) :
    TubeSynthesisFeasible J C Θ ξ₀ cAlpha CAlpha μ ζHat αHat Φ τ ↔
      ((∃ θHat ∈ Θ, ζHat 0 = stateVecOfPair ξ₀ θHat) ∧
      IsNominalRollout (pgdStep J C) N ζHat αHat ∧
      Φ.IsSLSSystemResponse (downshiftZ (N + 1) (StateIdx n d) ℝ)
        (stackedJacobianState (fullPgdStep (pgdStep J C)) ζHat αHat)
        (stackedJacobianControl (fullPgdStep (pgdStep J C)) ζHat αHat)
        (stackedOutputMatrix N n d) ∧
      RobustConstraintCond Φ ζHat αHat cAlpha CAlpha (Metric.diam Θ) μ τ ∧
      RecursiveTubeCond Φ (Metric.diam Θ) μ τ) :=
  Iff.rfl

end RobustSteplengthAndTube

section ErrataAndWitnesses

/-- **Compiled-source erratum counterexample 1 (`Eqn: Inequality for Propagating Recursive Tube
Bounds`)**: if the summation over `j ∈ 1..k` uses `(Φ_{ζd})_{k, 0}` / `(Φ_{αd})_{k, 0}` literally as
printed in `\eqref{Eqn: Inequality for Propagating Recursive Tube Bounds}` instead of `(Φ)_{k, j}`
(and with `a_p^⊤` omitted), there exists an admissible `Φ` with `Φ_{1, 0} = 0`, `μ = 1`,
`diam(Θ) = 1`, `‖Δζ₀‖_∞ ≤ 1`, and a valid quadratic disturbance `r₀` satisfying `|r₀ i| ≤ μ_i τ₀^2`
such that the literal compiled inequality holds with `τ₀ = 1, τ₁ = 0`, yet
`‖(Δζ₁, Δα₁)‖_∞ = 1 > 0 = τ₁`. -/
theorem erratum_tube_index_zero_counterexample :
    ∃ (Φ : SystemResponse 2 (StateIdx 1 1) Unit (Fin 1) ℝ) (τ : Fin 2 → ℝ)
      (μ Δζ₀ r₀ Δζ₁ : StateIdx 1 1 → ℝ) (Δα₁ : ℝ),
      Φ.IsSLSSystemResponse (downshiftZ 2 (StateIdx 1 1) ℝ) 0 0 (stackedOutputMatrix 1 1 1) ∧
      (∀ k, 0 ≤ τ k) ∧
      (∀ i, 0 ≤ μ i) ∧
      vecLInfNorm Δζ₀ ≤ 1 ∧
      (∀ i, |r₀ i| ≤ μ i * (τ 0) ^ 2) ∧
      (matLInfOpNorm (stateControlBlockAt Φ 0 0) * 1 ≤ τ 0) ∧
      (matLInfOpNorm (stateControlBlockAt Φ 1 0) * 1 +
        (τ 0) ^ 2 * matLInfOpNorm (stateControlBlockAt Φ 1 0 * Matrix.diagonal μ) ≤ τ 1) ∧
      Sum.elim Δζ₁ (fun _ : Unit ↦ Δα₁) =
        stateControlBlockAt Φ 1 0 *ᵥ Δζ₀ + stateControlBlockAt Φ 1 1 *ᵥ r₀ ∧
      τ 1 < vecLInfNorm (Sum.elim Δζ₁ (fun _ : Unit ↦ Δα₁)) := by
  let Z := downshiftZ 2 (StateIdx 1 1) ℝ
  let C := stackedOutputMatrix 1 1 1
  let K : Matrix (Fin 2 × Unit) (Fin 2 × Fin 1) ℝ := 0
  let Φ := sysRespFromGain Z 0 0 C K
  have hZ := isStrictBlockLowerTriangular_downshiftZ 2 (StateIdx 1 1) ℝ
  have hC := isBlockLowerTriangular_stackedC 1 (outputMatrix 1 1)
  have hslp := slp_forward hZ isBlockLowerTriangular_zero isBlockLowerTriangular_zero hC
    (isBlockLowerTriangular_zero : K.IsBlockLowerTriangular)
  have hdenom : sysRespClosedLoopDenom Z 0 0 C K = 1 := by
    rw [sysRespClosedLoopDenom_def]
    simp [Z, K]
  have hΦ00 : stateControlBlockAt Φ 0 0 =
      Matrix.fromRows (1 : Matrix (StateIdx 1 1) (StateIdx 1 1) ℝ) 0 := by
    ext (i | u) l
    · rw [stateControlBlockAt_apply_inl, sysRespFromGain_zd, hdenom, inv_one]
      simp only [Matrix.fromRows_apply_inl, Matrix.one_apply, Prod.mk.injEq, true_and]
    · rw [stateControlBlockAt_apply_inr, sysRespFromGain_ad]
      simp [K]
  have hnorm00 : matLInfOpNorm (stateControlBlockAt Φ 0 0) ≤ 1 := by
    rw [hΦ00, matLInfOpNorm_def]
    have hsup : (Finset.univ.sup fun r : StateIdx 1 1 ⊕ Unit ↦ ∑ l : StateIdx 1 1,
        ‖Matrix.fromRows (1 : Matrix (StateIdx 1 1) (StateIdx 1 1) ℝ) 0 r l‖₊) ≤ 1 := by
      refine Finset.sup_le fun r _ ↦ ?_
      rcases r with i | u
      · simp only [Matrix.fromRows_apply_inl, Matrix.one_apply]
        rw [Finset.sum_eq_single i] <;> simp (config := { contextual := true }) [ne_comm]
      · simp
    exact_mod_cast hsup
  have hΦ10 : stateControlBlockAt Φ 1 0 = 0 := by
    ext (i | u) l
    · rw [stateControlBlockAt_apply_inl, sysRespFromGain_zd, hdenom, inv_one]
      simp
    · rw [stateControlBlockAt_apply_inr, sysRespFromGain_ad]
      simp [K]
  have hΦ11 : stateControlBlockAt Φ 1 1 =
      Matrix.fromRows (1 : Matrix (StateIdx 1 1) (StateIdx 1 1) ℝ) 0 := by
    ext (i | u) l
    · rw [stateControlBlockAt_apply_inl, sysRespFromGain_zd, hdenom, inv_one]
      simp only [Matrix.fromRows_apply_inl, Matrix.one_apply, Prod.mk.injEq, true_and]
    · rw [stateControlBlockAt_apply_inr, sysRespFromGain_ad]
      simp [K]
  let Δζ₀ : StateIdx 1 1 → ℝ := Sum.elim 0 (fun _ ↦ 1)
  have hΔζ₀ : vecLInfNorm Δζ₀ ≤ 1 := by
    rw [vecLInfNorm_sum_elim, show vecLInfNorm (0 : Fin 1 → ℝ) = 0 from norm_zero]
    exact max_le zero_le_one ((vecLInfNorm_le_iff zero_le_one).2 fun _ ↦ by norm_num)
  let r₀ : StateIdx 1 1 → ℝ := fun _ ↦ 1
  refine ⟨Φ, fun k ↦ if k = 0 then 1 else 0, fun _ ↦ 1, Δζ₀, r₀, r₀, 0, hslp.1,
    fun k ↦ by dsimp only; split_ifs <;> norm_num, fun _ ↦ zero_le_one, hΔζ₀,
    fun _ ↦ by norm_num [r₀], ?_, ?_, ?_, ?_⟩
  · simpa using hnorm00
  · rw [hΦ10, Matrix.zero_mul]
    have h0 : matLInfOpNorm (0 : Matrix (StateIdx 1 1 ⊕ Unit) (StateIdx 1 1) ℝ) = 0 := by
      rw [matLInfOpNorm_def]
      simp
    rw [h0]
    norm_num
  · rw [hΦ10, zero_mulVec, zero_add, hΦ11]
    ext (i | u)
    · simp [r₀]
    · simp
  · dsimp only
    rw [ite_eq_right (by decide), vecLInfNorm_sum_elim]
    have h1 : vecLInfNorm r₀ = 1 := by
      refine le_antisymm ?_ ?_
      · rw [vecLInfNorm_le_iff zero_le_one]; intro i; simp [r₀]
      · simpa [r₀] using abs_apply_le_vecLInfNorm r₀ (Sum.inl 0)
    rw [h1]
    have h0' : vecLInfNorm (fun _ : Unit ↦ (0 : ℝ)) = 0 := norm_zero
    rw [h0']
    norm_num

/-- **Compiled-source erratum counterexample 2 (`Eqn: Inequality for Robust Constraint
Satisfaction`)**: if the summation over `j ∈ 1..k` in
`\eqref{Eqn: Inequality for Robust Constraint Satisfaction}` uses `(Φ)_{k, 0}` literally as printed
instead of `(Φ)_{k, j}`, then with causal gain `K_{(1,()), (1,0)} = 1`, `A = 0`, `B = 0`,
`diam(Θ) = 1`, `‖Δζ₀‖_∞ ≤ 1`, `α̂ = 1`, `c_α = C_α = 1`, `μ = 1`, `τ = (1, 0)`, and
`r₀ = (1, 0)` satisfying `|r₀ i| ≤ μ_i τ₀^2`, the literal compiled inequality holds for all
`k, p : Fin 2`, yet `α₁ = α̂₁ + (Φ_{αd})_{1,1} r₀ = 2 > 1 = C_α`. -/
theorem erratum_robust_constraint_index_zero_counterexample :
    ∃ (Φ : SystemResponse 2 (StateIdx 1 1) Unit (Fin 1) ℝ) (τ : Fin 2 → ℝ)
      (μ : StateIdx 1 1 → ℝ) (ζHat : Fin 2 → StateIdx 1 1 → ℝ) (αHat : Fin 2 → ℝ)
      (Δζ₀ r₀ Δζ₁ : StateIdx 1 1 → ℝ) (Δα₁ : ℝ),
      Φ.IsSLSSystemResponse (downshiftZ 2 (StateIdx 1 1) ℝ) 0 0 (stackedOutputMatrix 1 1 1) ∧
      vecLInfNorm Δζ₀ ≤ 1 ∧
      (∀ i, |r₀ i| ≤ μ i * (τ 0) ^ 2) ∧
      (∀ k : Fin 2, ∀ p : Fin 2,
        steplengthSlope 1 1 p ⬝ᵥ Sum.elim (ζHat k) (fun _ : Unit ↦ αHat k) +
          steplengthOffset 1 1 p +
          vecL1Norm (constraintBlockRow Φ p k 0) * 1 +
          ∑ j : Fin k.val, (τ ⟨j.val, by omega⟩) ^ 2 *
            vecL1Norm (fun l ↦ constraintBlockRow Φ p k 0 l * μ l) ≤ 0) ∧
      Sum.elim Δζ₁ (fun _ : Unit ↦ Δα₁) =
        stateControlBlockAt Φ 1 0 *ᵥ Δζ₀ + stateControlBlockAt Φ 1 1 *ᵥ r₀ ∧
      1 < αHat 1 + Δα₁ := by
  let Z := downshiftZ 2 (StateIdx 1 1) ℝ
  let C := stackedOutputMatrix 1 1 1
  let K : Matrix (Fin 2 × Unit) (Fin 2 × Fin 1) ℝ :=
    stackedGainMatrix fun k j _ ↦ if k = 1 ∧ j = 1 then (1 : ℝ) else 0
  have hK : K.IsBlockLowerTriangular := isBlockLowerTriangular_stackedGainMatrix _
  let Φ := sysRespFromGain Z 0 0 C K
  have hZ := isStrictBlockLowerTriangular_downshiftZ 2 (StateIdx 1 1) ℝ
  have hC := isBlockLowerTriangular_stackedC 1 (outputMatrix 1 1)
  have hslp := slp_forward hZ isBlockLowerTriangular_zero isBlockLowerTriangular_zero hC hK
  have hdenom : sysRespClosedLoopDenom Z 0 0 C K = 1 := by
    rw [sysRespClosedLoopDenom_def]
    simp [Z]
  have hCeq : C = stackedC 1 (outputMatrix 1 1) := rfl
  have hΦad_zero : ∀ k : Fin 2, ∀ l : StateIdx 1 1, Φ.ad (k, ()) (0, l) = 0 := fun k l ↦ by
    rw [sysRespFromGain_ad, hdenom, inv_one, Matrix.mul_one]
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one]
    rw [hCeq]; simp [K]
  have hΦ11_ad : Φ.ad (1, ()) (1, Sum.inl 0) = 1 := by
    rw [sysRespFromGain_ad, hdenom, inv_one, Matrix.mul_one]
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one]
    rw [hCeq]; simp [K]
  let Δζ₀ : StateIdx 1 1 → ℝ := Sum.elim 0 (fun _ ↦ 1)
  have hΔζ₀ : vecLInfNorm Δζ₀ ≤ 1 := by
    rw [vecLInfNorm_sum_elim, show vecLInfNorm (0 : Fin 1 → ℝ) = 0 from norm_zero]
    exact max_le zero_le_one ((vecLInfNorm_le_iff zero_le_one).2 fun _ ↦ by norm_num)
  let r₀ : StateIdx 1 1 → ℝ := Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ 0)
  refine ⟨Φ, fun k ↦ if k = 0 then 1 else 0, fun _ ↦ 1, fun _ _ ↦ 0, fun _ ↦ 1,
    Δζ₀, r₀, r₀, 1, hslp.1, hΔζ₀, fun i ↦ by rcases i with _ | _ <;> norm_num [r₀],
    ?_, ?_, ?_⟩
  · intro k p
    have hzero : ∀ l, constraintBlockRow Φ p k 0 l = 0 := fun l ↦ by
      rw [constraintBlockRow_apply, Fintype.sum_sum_type]
      have hinl : ∑ i : StateIdx 1 1, steplengthSlope 1 1 p (Sum.inl i) *
          stateControlBlockAt Φ k 0 (Sum.inl i) l = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [steplengthSlope_inl, zero_mul]
      have hinr : ∑ u : Unit, steplengthSlope 1 1 p (Sum.inr u) *
          stateControlBlockAt Φ k 0 (Sum.inr u) l = 0 := by
        rw [Fintype.sum_unique, stateControlBlockAt_apply_inr, hΦad_zero k l, mul_zero]
      rw [hinl, hinr, add_zero]
    have hrow0 : vecL1Norm (constraintBlockRow Φ p k 0) = 0 := by
      rw [vecL1Norm_def]
      exact Finset.sum_eq_zero fun l _ ↦ by rw [hzero l, abs_zero]
    have hsum0 : ∑ j : Fin k.val,
        (if (⟨j.val, by omega⟩ : Fin 2) = 0 then (1 : ℝ) else 0) ^ 2 *
          vecL1Norm (fun l ↦ constraintBlockRow Φ p k 0 l * 1) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        simp_rw [hzero]
        simp [vecL1Norm_def]
    rw [hrow0, zero_mul, add_zero, hsum0, add_zero]
    have hp_cases : p = 0 ∨ p = 1 := by
      obtain ⟨v, hv⟩ := p; match v with | 0 => left; rfl | 1 => right; rfl
    rcases hp_cases with rfl | rfl
    · rw [dotProduct, Fintype.sum_sum_type]
      have hsum : ∑ i : StateIdx 1 1,
          steplengthSlope 1 1 0 (Sum.inl i) * (0 : ℝ) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ mul_zero _
      have hun : ∑ u : Unit,
          steplengthSlope 1 1 0 (Sum.inr u) * (1 : ℝ) = 1 := by
        rw [Fintype.sum_unique, steplengthSlope_inr_zero, one_mul]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [hsum, hun, zero_add, steplengthOffset_zero]
      norm_num
    · rw [dotProduct, Fintype.sum_sum_type]
      have hsum : ∑ i : StateIdx 1 1,
          steplengthSlope 1 1 1 (Sum.inl i) * (0 : ℝ) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ mul_zero _
      have hun : ∑ u : Unit,
          steplengthSlope 1 1 1 (Sum.inr u) * (1 : ℝ) = -1 := by
        rw [Fintype.sum_unique, steplengthSlope_inr_one, neg_one_mul]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [hsum, hun, zero_add, steplengthOffset_one]
      norm_num
  · ext (i | u)
    · have h10 : ∀ l, stateControlBlockAt Φ 1 0 (Sum.inl i) l = 0 := fun l ↦ by
        rw [stateControlBlockAt_apply_inl, sysRespFromGain_zd, hdenom, inv_one]
        simp
      have h11 : ∀ l, stateControlBlockAt Φ 1 1 (Sum.inl i) l = if i = l then 1 else 0 := fun l ↦ by
        rw [stateControlBlockAt_apply_inl, sysRespFromGain_zd, hdenom, inv_one]
        simp only [Matrix.one_apply, Prod.mk.injEq, true_and]
      simp [mulVec, dotProduct, h10, h11]
    · cases u
      have h11 : stateControlBlockAt Φ 1 1 (Sum.inr ()) (Sum.inl 0) = 1 := by
        rw [stateControlBlockAt_apply_inr, hΦ11_ad]
      have h11r : ∀ j : Fin 1, stateControlBlockAt Φ 1 1 (Sum.inr ()) (Sum.inr j) = 0 := fun j ↦ by
        rw [stateControlBlockAt_apply_inr, sysRespFromGain_ad, hdenom, inv_one, Matrix.mul_one]
        simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one]
        rw [hCeq]; simp [K]
      rw [Pi.add_apply, Sum.elim_inr, mulVec, dotProduct, mulVec, dotProduct]
      have hz : ∑ j : StateIdx 1 1,
          stateControlBlockAt Φ 1 0 (Sum.inr ()) j * Δζ₀ j = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          rw [stateControlBlockAt_apply_inr, hΦad_zero 1 j, zero_mul]
      rw [hz, zero_add, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one,
        h11, h11r 0, zero_mul, add_zero]
      simp [r₀]
  · norm_num

/-- **Compiled-source erratum counterexample 3 (stray `a_p^⊤` in `\eqref{Eqn: Inequality for
Propagating Recursive Tube Bounds}`)**: if the initial-error term in
`\eqref{Eqn: Inequality for Propagating Recursive Tube Bounds}` is multiplied by `a_p^⊤ = (0, 1)`
as printed in the compiled TeX, then because `a_p^⊤` annihilates state errors `ζ₀ - ζ̂₀`, the
literal inequality yields `τ₀ = 0` even when `ζ₀ - ζ̂₀ = (0, 1)` has
`‖(Δζ₀, Δα₀)‖_∞ = 1 > 0 = τ₀`. -/
theorem erratum_tube_stray_ap_counterexample :
    ∃ (Φ : SystemResponse 2 (StateIdx 1 1) Unit (Fin 1) ℝ) (Δζ₀ : StateIdx 1 1 → ℝ),
      Φ.IsSLSSystemResponse (downshiftZ 2 (StateIdx 1 1) ℝ) 0 0 (stackedOutputMatrix 1 1 1) ∧
      vecLInfNorm Δζ₀ = 1 ∧
      (∀ p : Fin 2, vecL1Norm (constraintBlockRow Φ p 0 0) * 1 = 0) ∧
      (0 : ℝ) < vecLInfNorm (stateControlBlockAt Φ 0 0 *ᵥ Δζ₀) := by
  let Z := downshiftZ 2 (StateIdx 1 1) ℝ
  let C := stackedOutputMatrix 1 1 1
  let K : Matrix (Fin 2 × Unit) (Fin 2 × Fin 1) ℝ := 0
  let Φ := sysRespFromGain Z 0 0 C K
  have hZ := isStrictBlockLowerTriangular_downshiftZ 2 (StateIdx 1 1) ℝ
  have hC := isBlockLowerTriangular_stackedC 1 (outputMatrix 1 1)
  have hslp := slp_forward hZ isBlockLowerTriangular_zero isBlockLowerTriangular_zero hC
    (isBlockLowerTriangular_zero : K.IsBlockLowerTriangular)
  have hdenom : sysRespClosedLoopDenom Z 0 0 C K = 1 := by
    rw [sysRespClosedLoopDenom_def]
    simp [Z, K]
  let Δζ₀ : StateIdx 1 1 → ℝ := Sum.elim 0 (fun _ ↦ 1)
  refine ⟨Φ, Δζ₀, hslp.1, ?_, ?_, ?_⟩
  · rw [vecLInfNorm_sum_elim]
    have h0 : vecLInfNorm (0 : Fin 1 → ℝ) = 0 := norm_zero
    have h1 : vecLInfNorm (fun _ : Fin 1 ↦ (1 : ℝ)) = 1 := by
      refine le_antisymm ?_ ?_
      · rw [vecLInfNorm_le_iff zero_le_one]; intro _; simp
      · simpa using abs_apply_le_vecLInfNorm (fun _ : Fin 1 ↦ (1 : ℝ)) 0
    rw [h0, h1]; norm_num
  · intro p
    have hrow : constraintBlockRow Φ p 0 0 = 0 := by
      ext l
      rw [constraintBlockRow_apply, Fintype.sum_sum_type]
      have hinl : ∑ i : StateIdx 1 1, steplengthSlope 1 1 p (Sum.inl i) *
          stateControlBlockAt Φ 0 0 (Sum.inl i) l = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [steplengthSlope_inl, zero_mul]
      have hinr : ∑ u : Unit, steplengthSlope 1 1 p (Sum.inr u) *
          stateControlBlockAt Φ 0 0 (Sum.inr u) l = 0 := by
        rw [Fintype.sum_unique, stateControlBlockAt_apply_inr, sysRespFromGain_ad]
        simp [K]
      rw [hinl, hinr, add_zero]
      rfl
    rw [hrow, show vecL1Norm (0 : StateIdx 1 1 → ℝ) = 0 by simp [vecL1Norm_def], zero_mul]
  · have hblk : stateControlBlockAt Φ 0 0 *ᵥ Δζ₀ = Sum.elim Δζ₀ (fun _ : Unit ↦ (0 : ℝ)) := by
      ext (i | u)
      · have h00 : ∀ l, stateControlBlockAt Φ 0 0 (Sum.inl i) l = if i = l then 1 else 0 :=
            fun l ↦ by
          rw [stateControlBlockAt_apply_inl, sysRespFromGain_zd, hdenom, inv_one]
          simp only [Matrix.one_apply, Prod.mk.injEq, true_and]
        simp [mulVec, dotProduct, h00]
      · have h00 : ∀ l, stateControlBlockAt Φ 0 0 (Sum.inr u) l = 0 := fun l ↦ by
          rw [stateControlBlockAt_apply_inr, sysRespFromGain_ad]
          simp [K]
        simp [mulVec, dotProduct, h00]
    rw [hblk, vecLInfNorm_sum_elim]
    have h0 : vecLInfNorm (fun _ : Unit ↦ (0 : ℝ)) = 0 := norm_zero
    rw [h0]
    have hΔ : vecLInfNorm Δζ₀ = 1 := by
      rw [vecLInfNorm_sum_elim]
      have h0' : vecLInfNorm (0 : Fin 1 → ℝ) = 0 := norm_zero
      have h1' : vecLInfNorm (fun _ : Fin 1 ↦ (1 : ℝ)) = 1 := by
        refine le_antisymm ?_ ?_
        · rw [vecLInfNorm_le_iff zero_le_one]; intro _; simp
        · simpa using abs_apply_le_vecLInfNorm (fun _ : Fin 1 ↦ (1 : ℝ)) 0
      rw [h0', h1']; norm_num
    rw [hΔ]; norm_num

/-- **Compiled-source erratum counterexample 4 (missing square on `\tau_j` in
`\eqref{Eqn: Applying Disturbance Bound, Stacked}`)**: for `τ_j = 2`, `μ = 1`, error
`‖(Δζ_j, Δα_j)‖_∞ = 2 ≤ τ_j`, and disturbance `r_j = 4`, the quadratic disturbance bound
`|r_j i| ≤ μ_i ‖(Δζ_j, Δα_j)‖_∞^2` holds (`4 ≤ 4`), yet `τ_j μ_i = 2 < 4 = |r_j i|`, disproving
the printed inclusion `‖(Δζ_j, Δα_j)‖_∞^2 M B_∞ ⊆ τ_j M B_∞`. -/
theorem erratum_disturbance_inclusion_missing_square_counterexample :
    let μ : StateIdx 1 1 → ℝ := fun _ ↦ 1
    let τj : ℝ := 2
    let Δζj : StateIdx 1 1 → ℝ := Sum.elim (fun _ ↦ 2) 0
    let Δαj : ℝ := 0
    let rj : StateIdx 1 1 → ℝ := fun _ ↦ 4
    vecLInfNorm (Sum.elim Δζj (fun _ : Unit ↦ Δαj)) ≤ τj ∧
      (∀ i, |rj i| ≤ μ i * (vecLInfNorm (Sum.elim Δζj (fun _ : Unit ↦ Δαj))) ^ 2) ∧
      ∃ i, τj * μ i < |rj i| := by
  intro μ τj Δζj Δαj rj
  have hΔ : vecLInfNorm (Sum.elim Δζj (fun _ : Unit ↦ Δαj)) = 2 := by
    rw [vecLInfNorm_sum_elim, vecLInfNorm_sum_elim,
      show vecLInfNorm (0 : Fin 1 → ℝ) = 0 from norm_zero,
      show vecLInfNorm (fun _ : Unit ↦ (0 : ℝ)) = 0 from norm_zero]
    have h2 : vecLInfNorm (fun _ : Fin 1 ↦ (2 : ℝ)) = 2 := by
      refine le_antisymm ?_ ?_
      · rw [vecLInfNorm_le_iff (by norm_num)]; intro _; simp
      · simpa using abs_apply_le_vecLInfNorm (fun _ : Fin 1 ↦ (2 : ℝ)) 0
    rw [h2]; norm_num
  refine ⟨hΔ.le, fun _ ↦ by rw [hΔ]; norm_num [μ, rj], ⟨Sum.inl 0, by norm_num [τj, μ, rj]⟩⟩

private lemma toDual_eq_innerSL {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (x : E) : InnerProductSpace.toDual ℝ E x = innerSL ℝ x := by
  ext v; simp

/-- **Joint intended-domain non-vacuity witness for smooth unconstrained PGD (`n = 1`, `d = 1`,
`N = 1`)**: `J(ξ, θ) = (ξ₀ - θ₀)^2` over `C = Set.univ` (affine constraint),
`Θ = [-1/2, 1/2]` (`diam Θ = 1`), `S₀ = {1}`, `c_α = 1/4`, `C_α = 1/2`, with explicit quadratic
error tubes `τ₀, τ₁` satisfying `ObjAssumptions`, `IsAffineConstraint`, `ParamAssumptions`,
`InitialAssumptions`, `RobustConstraintCond`, `RecursiveTubeCond`, `TubeSynthesisFeasible`, and
`robust_minimizerSet_overApproximation`. -/
theorem smooth_unconstrained_joint_witness :
    let J : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun ξ θ ↦ (ξ 0 - θ 0) ^ 2
    let C : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
    let Θ : Set (EuclideanSpace ℝ (Fin 1)) := {θ | θ 0 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)}
    let S₀ : Set (EuclideanSpace ℝ (Fin 1)) := {WithLp.toLp 2 (fun _ ↦ (1 : ℝ))}
    ObjAssumptions J Θ 2 2 ∧
    IsAffineConstraint C ∧
    ParamAssumptions Θ ∧
    InitialAssumptions C S₀ ∧
    ∃ (ζHat : Fin 2 → StateIdx 1 1 → ℝ) (αHat : Fin 2 → ℝ)
      (Φ : SystemResponse 2 (StateIdx 1 1) Unit (Fin 1) ℝ)
      (τ : Fin 2 → ℝ) (μ : StateIdx 1 1 → ℝ),
      TubeSynthesisFeasible J C Θ (WithLp.toLp 2 (fun _ ↦ 1)) (1 / 4) (1 / 2) μ ζHat αHat Φ τ ∧
      minimizerSet J C Θ ⊆
        {ξ | ‖ξ - (pairOfStateVec (ζHat (Fin.last 1))).1‖ ≤
          Real.sqrt 1 * τ (Fin.last 1) +
            convergenceRadius J C Θ 2 2 (1 / 4) (1 / 2) 1 (WithLp.toLp 2 (fun _ ↦ 1))} := by
  intro J C Θ S₀
  have hGrad : ∀ ξ θ : EuclideanSpace ℝ (Fin 1),
      HasGradientAt (fun z ↦ J z θ) ((2 * (ξ 0 - θ 0)) • EuclideanSpace.single 0 (1 : ℝ)) ξ := by
    intro ξ θ
    rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL]
    have hp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0 - θ 0)
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0) ξ := by
      simpa using ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).hasFDerivAt.sub_const (θ 0))
    refine (hp.pow 2).congr_fderiv ?_
    ext1 v
    simp [PiLp.inner_apply, smul_eq_mul]
  have hGradEq : ∀ ξ θ, gradXi J ξ θ =
      (2 * (ξ 0 - θ 0)) • EuclideanSpace.single 0 (1 : ℝ) := fun ξ θ ↦ by
    rw [gradXi_def]; exact (hGrad ξ θ).gradient
  have hC2 : ContDiff ℝ 2 (Function.uncurry J) := by
    have h1 : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        p.1 0 - p.2 0) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).contDiff.comp contDiff_fst).sub
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).contDiff.comp contDiff_snd)
    exact h1.pow 2
  have hLip2 : ∃ L₂ : ℝ≥0, LipschitzWith L₂ (fderiv ℝ (fderiv ℝ (Function.uncurry J))) := by
    let E₁ := EuclideanSpace ℝ (Fin 1)
    let pDiff : (E₁ × E₁) →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).comp (ContinuousLinearMap.fst ℝ E₁ E₁) -
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).comp (ContinuousLinearMap.snd ℝ E₁ E₁)
    let B : (E₁ × E₁) →L[ℝ] ((E₁ × E₁) →L[ℝ] ℝ) := (2 : ℝ) • pDiff.smulRight pDiff
    have hfd : fderiv ℝ (Function.uncurry J) = fun p ↦ B p := by
      ext1 p
      have h1 : HasFDerivAt (Function.uncurry J) (B p) p := by
        have hpDiff : HasFDerivAt (fun q : E₁ × E₁ ↦ q.1 0 - q.2 0) pDiff p := pDiff.hasFDerivAt
        refine (hpDiff.pow 2).congr_fderiv ?_
        apply ContinuousLinearMap.ext
        intro q
        simp [B, pDiff]; ring
      exact h1.fderiv
    have hfd2 : fderiv ℝ (fderiv ℝ (Function.uncurry J)) = fun _ ↦ B := by
      ext1 p; rw [hfd]; exact B.hasFDerivAt.fderiv
    rw [hfd2]; exact ⟨0, LipschitzWith.const _⟩
  have hObj : ObjAssumptions J Θ 2 2 := by
    refine ObjAssumptions.of_strongConvexOn_hasLipschitzGrad
      (by norm_num) le_rfl hC2 hLip2 ?_ ?_
    · intro θ _; refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      simp only [J, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
      have hnorm : ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]; rfl
      rw [hnorm]; obtain rfl : a = 1 - b := eq_sub_of_add_eq hab; ring_nf; rfl
    · intro θ _; refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
      · simpa [hGradEq x θ, ← toDual_eq_innerSL] using (hGrad x θ).hasFDerivAt
      · dsimp only
        rw [hGradEq x θ, hGradEq y θ, ← sub_smul, norm_smul, Real.norm_eq_abs,
          show ‖(EuclideanSpace.single (0 : Fin 1) (1 : ℝ))‖ = 1 by simp]
        have hxy : ‖x - y‖ = |x 0 - y 0| := by
          have hsq : ‖x - y‖ ^ 2 = |x 0 - y 0| ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, sq_abs]; rfl
          nlinarith [norm_nonneg (x - y), abs_nonneg (x 0 - y 0)]
        rw [mul_one, hxy, show (2 : ℝ) * (x 0 - θ 0) - 2 * (y 0 - θ 0) = 2 * (x 0 - y 0) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have haff : IsAffineConstraint C := isAffineConstraint_univ 1
  have hΘ : ParamAssumptions Θ := by
    have hclosed : IsClosed Θ :=
      isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).continuous
    have hbdd : Bornology.IsBounded Θ := by
      refine isBounded_iff_forall_norm_le.mpr ⟨1 / 2, fun θ hθ ↦ ?_⟩
      have hsq : ‖θ‖ ^ 2 = (θ 0) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
      have h1 : (θ 0) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
        sq_le_sq' (by linarith [hθ.1]) (by linarith [hθ.2])
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 (by linarith)
    refine ⟨⟨0, by norm_num [Θ]⟩, fun x hx y hy a b ha hb hab ↦
      convex_Icc (-1 / 2 : ℝ) (1 / 2) hx hy ha hb hab,
      Metric.isCompact_of_isClosed_isBounded hclosed hbdd⟩
  have hS₀ : InitialAssumptions C S₀ :=
    ⟨⟨WithLp.toLp 2 (fun _ ↦ 1), rfl⟩, Set.subset_univ _, Bornology.isBounded_singleton⟩
  have hdiam : Metric.diam Θ = 1 := by
    refine le_antisymm (Metric.diam_le_of_forall_dist_le zero_le_one fun x hx y hy ↦ ?_) ?_
    · rw [dist_eq_norm]
      have hsq : ‖x - y‖ ^ 2 = |x 0 - y 0| ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, sq_abs]; rfl
      have habs : |x 0 - y 0| ≤ 1 := abs_le.2 ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
      exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).1
        (by rw [hsq]; nlinarith [abs_nonneg (x 0 - y 0), habs])
    · have hp : WithLp.toLp 2 ![(1 / 2 : ℝ)] ∈ Θ := by norm_num [Θ]
      have hm : WithLp.toLp 2 ![(-1 / 2 : ℝ)] ∈ Θ := by norm_num [Θ]
      have hdist := Metric.dist_le_diam_of_mem hΘ.isCompact.isBounded hm hp
      have hnorm : dist (WithLp.toLp 2 ![(-1 / 2 : ℝ)] : EuclideanSpace ℝ (Fin 1))
          (WithLp.toLp 2 ![(1 / 2 : ℝ)]) = 1 := by
        rw [dist_eq_norm]
        have hsq : ‖(WithLp.toLp 2 ![(-1 / 2 : ℝ)] : EuclideanSpace ℝ (Fin 1)) -
            WithLp.toLp 2 ![(1 / 2 : ℝ)]‖ ^ 2 = 1 ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]; norm_num
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 hsq
      linarith
  let ξ₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  let θHat : EuclideanSpace ℝ (Fin 1) := 0
  let αHat : Fin 2 → ℝ := fun _ ↦ 3 / 8
  let ζHat₀ : StateIdx 1 1 → ℝ := stateVecOfPair ξ₀ θHat
  let ζHat : Fin 2 → StateIdx 1 1 → ℝ :=
    Fin.cases ζHat₀ (fun _ ↦ fullPgdStep (pgdStep J C) ζHat₀ (3 / 8))
  have hζHat_roll : IsNominalRollout (pgdStep J C) 1 ζHat αHat := fun k ↦ by fin_cases k; rfl
  let K : Matrix (Fin 2 × Unit) (Fin 2 × Fin 1) ℝ := 0
  let Z := downshiftZ 2 (StateIdx 1 1) ℝ
  let A := stackedJacobianState (fullPgdStep (pgdStep J C)) ζHat αHat
  let B := stackedJacobianControl (fullPgdStep (pgdStep J C)) ζHat αHat
  let Cmat := stackedOutputMatrix 1 1 1
  let Φ := sysRespFromGain Z A B Cmat K
  have hslp := slp_forward (isStrictBlockLowerTriangular_downshiftZ 2 (StateIdx 1 1) ℝ)
    (isBlockLowerTriangular_stackedA fun k ↦
      jacobianState (fullPgdStep (pgdStep J C)) (ζHat k.castSucc) (αHat k.castSucc))
    (isBlockLowerTriangular_stackedB fun k ↦
      jacobianControl (fullPgdStep (pgdStep J C)) (ζHat k.castSucc) (αHat k.castSucc))
    (isBlockLowerTriangular_stackedC 1 (outputMatrix 1 1))
    (isBlockLowerTriangular_zero : K.IsBlockLowerTriangular)
  obtain ⟨μ, hμ_pos, hμ_lip⟩ := exists_hessianBound_pgd hObj haff hΘ hS₀
    (cAlpha := 1 / 4) (CAlpha := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  let μ_nn : ∀ i, 0 ≤ μ i := fun i ↦ (hμ_pos i).le
  let τ0 : ℝ := matLInfOpNorm (stateControlBlockAt Φ 0 0) * 1
  let τ1 : ℝ := matLInfOpNorm (stateControlBlockAt Φ 1 0) * 1 +
    τ0 ^ 2 * matLInfOpNorm (stateControlBlockAt Φ 1 1 * Matrix.diagonal μ)
  let τ : Fin 2 → ℝ := fun k ↦ if k = 0 then τ0 else τ1
  have hΦ_row : ∀ k j p, constraintBlockRow Φ p k j = 0 := fun k j p ↦ by
    ext l
    rw [constraintBlockRow_apply, Fintype.sum_sum_type]
    have hinl : ∑ i : StateIdx 1 1, steplengthSlope 1 1 p (Sum.inl i) *
        stateControlBlockAt Φ k j (Sum.inl i) l = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [steplengthSlope_inl, zero_mul]
    have hinr : ∑ u : Unit, steplengthSlope 1 1 p (Sum.inr u) *
        stateControlBlockAt Φ k j (Sum.inr u) l = 0 := by
      rw [Fintype.sum_unique, stateControlBlockAt_apply_inr, sysRespFromGain_ad]
      simp [K]
    rw [hinl, hinr, add_zero]
    rfl
  have hRC : RobustConstraintCond Φ ζHat αHat (1 / 4) (1 / 2) (Metric.diam Θ) μ τ := by
    intro k p; rw [hdiam]
    have hdot : ∀ k' : Fin 2, steplengthSlope 1 1 p ⬝ᵥ Sum.elim (ζHat k')
        (fun _ : Unit ↦ αHat k') + steplengthOffset (1 / 4) (1 / 2) p ≤ 0 := fun k' ↦ by
      rw [dotProduct, Fintype.sum_sum_type]
      have hsum : ∑ i : StateIdx 1 1, steplengthSlope 1 1 p (Sum.inl i) *
          Sum.elim (ζHat k') (fun _ : Unit ↦ αHat k') (Sum.inl i) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [steplengthSlope_inl, zero_mul]
      rw [hsum, zero_add, Fintype.sum_unique, Sum.elim_inr]
      have hp_cases : p = 0 ∨ p = 1 := by
        obtain ⟨v, hv⟩ := p; match v with | 0 => left; rfl | 1 => right; rfl
      rcases hp_cases with rfl | rfl
      · simp only [steplengthOffset_zero, αHat]; norm_num
      · simp only [steplengthOffset_one, αHat]; norm_num
    have hk_cases : k = 0 ∨ k = 1 := by
      obtain ⟨v, hv⟩ := k; match v with | 0 => left; rfl | 1 => right; rfl
    rcases hk_cases with rfl | rfl
    · have h0 : ∑ j : Fin (0 : Fin 2).val, (τ ⟨j.val, by omega⟩) ^ 2 *
          vecL1Norm (fun l ↦ constraintBlockRow Φ p 0 ⟨j.val + 1, by omega⟩ l * μ l) = 0 := by
        simp
      rw [h0, hΦ_row 0 0 p, show vecL1Norm (0 : StateIdx 1 1 → ℝ) = 0 by simp [vecL1Norm_def],
        zero_mul, add_zero, add_zero]
      exact hdot 0
    · have h1 : ∑ j : Fin (1 : Fin 2).val, (τ ⟨j.val, by omega⟩) ^ 2 *
          vecL1Norm (fun l ↦ constraintBlockRow Φ p 1 ⟨j.val + 1, by omega⟩ l * μ l) = 0 := by
        refine (Fin.sum_univ_one (fun j : Fin 1 ↦ (τ ⟨j.val, by omega⟩) ^ 2 *
          vecL1Norm (fun l ↦ constraintBlockRow Φ p 1 ⟨j.val + 1, by omega⟩ l * μ l))).trans ?_
        have heq1 : (⟨(0 : Fin 1).val + 1, by omega⟩ : Fin 2) = 1 := rfl
        rw [heq1, hΦ_row 1 1 p]
        simp [vecL1Norm_def]
      rw [h1, hΦ_row 1 0 p, show vecL1Norm (0 : StateIdx 1 1 → ℝ) = 0 by simp [vecL1Norm_def],
        zero_mul, add_zero, add_zero]
      exact hdot 1
  have hRT : RecursiveTubeCond Φ (Metric.diam Θ) μ τ := by
    intro k; rw [hdiam]
    have hk_cases : k = 0 ∨ k = 1 := by
      obtain ⟨v, hv⟩ := k; match v with | 0 => left; rfl | 1 => right; rfl
    rcases hk_cases with rfl | rfl
    · have h0 : ∑ j : Fin (0 : Fin 2).val, (τ ⟨j.val, by omega⟩) ^ 2 *
          matLInfOpNorm (stateControlBlockAt Φ 0 ⟨j.val + 1, by omega⟩ *
            Matrix.diagonal μ) = 0 := by
        simp
      rw [h0, add_zero]
      simp [τ, τ0]
    · have h1 : ∑ j : Fin (1 : Fin 2).val, (τ ⟨j.val, by omega⟩) ^ 2 *
          matLInfOpNorm (stateControlBlockAt Φ 1 ⟨j.val + 1, by omega⟩ * Matrix.diagonal μ) =
          τ0 ^ 2 * matLInfOpNorm (stateControlBlockAt Φ 1 1 * Matrix.diagonal μ) := by
        refine (Fin.sum_univ_one (fun j : Fin 1 ↦ (τ ⟨j.val, by omega⟩) ^ 2 *
          matLInfOpNorm (stateControlBlockAt Φ 1 ⟨j.val + 1, by omega⟩ *
            Matrix.diagonal μ))).trans ?_
        have heq0 : (⟨(0 : Fin 1).val, by omega⟩ : Fin 2) = 0 := rfl
        have heq1 : (⟨(0 : Fin 1).val + 1, by omega⟩ : Fin 2) = 1 := rfl
        rw [heq0, heq1]
        simp [τ]
      rw [h1]
      simp [τ, τ1]
  have hfeas : TubeSynthesisFeasible J C Θ ξ₀ (1 / 4) (1 / 2) μ ζHat αHat Φ τ :=
    ⟨⟨θHat, by norm_num [Θ, θHat], rfl⟩, hζHat_roll, hslp.1, hRC, hRT⟩
  have hover := robust_minimizerSet_overApproximation hObj Set.univ_nonempty haff hΘ
    (by norm_num) (by norm_num) μ_nn hμ_lip (rfl : ξ₀ ∈ S₀)
    (by norm_num [Θ, θHat] : θHat ∈ Θ) rfl hζHat_roll hslp.1 hRC hRT
  exact ⟨hObj, haff, hΘ, hS₀, ζHat, αHat, Φ, τ, μ, hfeas, by simpa [C] using hover⟩

end ErrataAndWitnesses

end Papers.arxiv_2604_27355

end
