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
public import Papers.arxiv_2604_27355.SmoothReachability
public import Papers.arxiv_2604_27355.SmoothedDynamics

/-!
# Smoothed PGD SLS Reachability and Minimizer-Set Outer Approximation

Formalization under standard Lean axioms of the SLS closed-loop error system, repaired recursive
tube and robust steplength satisfaction conditions, and minimizer-set outer approximation for
general non-affine closed convex constraints `C` (Section 5.3 of
`5_Methods.tex`).

## Main declarations (`namespace Papers.«arxiv-2604.27355»`)

* **Smoothed SLS closed-loop bridge**: `smoothedPgdClosedLoop_eq_sysResp`,
  `smoothedPgdClosedLoopBlock_eq_sum`.
* **Smoothed tube & constraint guarantees**: `SmoothedRobustConstraintCond`,
  `SmoothedRecursiveTubeCond`, `SmoothedRecursiveTubeCond.nonneg`,
  `smoothedRobustSteplengthConstraintSatisfaction`, `smoothed_minimizerSet_overApproximation`,
  `SmoothedTubeSynthesisFeasible`.

## Source correspondence

Read against `5_Methods.tex` (Section 5.3):

* `\label{Eqn: Inequality for Robust Constraint Satisfaction, with Smoothed Dynamics}`,
  `\label{Eqn: Inequality for Propagating Recursive Tube Bounds, with Smoothed Dynamics}`:
  `SmoothedRobustConstraintCond`, `SmoothedRecursiveTubeCond`,
  `smoothedRobustSteplengthConstraintSatisfaction`, `smoothed_minimizerSet_overApproximation`,
  `SmoothedTubeSynthesisFeasible`.

## Formalization notes

* In Section V-C,
  `\eqref{Eqn: Inequality for Robust Constraint Satisfaction, with Smoothed Dynamics}` and
  `\eqref{Eqn: Inequality for Propagating Recursive Tube Bounds, with Smoothed Dynamics}`
  propagate the missing `\delta` factor from `\eqref{Eqn: Disturbance Bound, Stacked, with
  Smoothed Dynamics}`, write `(Φ)_{k,0}` instead of `(Φ)_{k,j}`, write `[2 \ell_{\tilde f}
  I_{n+d} \quad \tau_{j-1}^2 \tilde\mu]` as a juxtaposed block rather than the diagonal sum
  `2 \ell_{\tilde f} \delta I_{n+d} + \tau_{j-1}^2 \tilde\mu`, and
  `\eqref{Eqn: Inequality for Propagating Recursive Tube Bounds, with Smoothed Dynamics}` prepends
  a stray unquantified `a_p^\top` inside the initial-error `‖·‖_\infty` term. Explicit Lean
  counterexamples appear in `Papers.«arxiv-2604.27355».SmoothedErrataWitnesses`.
-/

@[expose] public section

noncomputable section

open Matrix Metric Set TauCeti

namespace Papers.arxiv_2604_27355

section SmoothedClosedLoopAndBounds

variable {n d N : ℕ}

/-- Closed-loop smoothed PGD state and steplength errors under causal affine output feedback equal
the SLS system response applied to `(ζ₀ - ζHat₀, d̃₀, ..., d̃_{N-1})`. -/
theorem smoothedPgdClosedLoop_eq_sysResp
    (fTrue fRef :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin n))
    {K : Matrix (Fin (N + 1) × Unit) (Fin (N + 1) × Fin n) ℝ} (hK : K.IsBlockLowerTriangular)
    {ζ ζHat : Fin (N + 1) → StateIdx n d → ℝ} {α αHat : Fin (N + 1) → ℝ}
    (hζ : IsTrueRollout fTrue N ζ α) (hζHat : IsNominalRollout fTrue N ζHat αHat)
    (hfb : ∀ k : Fin (N + 1),
      α k = affineOutputFeedback K αHat (trueOutput ζ) (trueOutput ζHat) k) :
    let Δζ := ζ - ζHat
    let Δα := α - αHat
    let Z := downshiftZ (N + 1) (StateIdx n d) ℝ
    let A := stackedJacobianState (fullPgdStep fRef) ζHat αHat
    let B := stackedJacobianControl (fullPgdStep fRef) ζHat αHat
    let C := stackedOutputMatrix N n d
    let dTilde : Fin N → StateIdx n d → ℝ := fun k ↦
      smoothedLinearizationDisturbance (fullPgdStep fTrue) (fullPgdStep fRef)
        (ζ k.castSucc) (α k.castSucc) (ζHat k.castSucc) (αHat k.castSucc)
    let w := stackedDisturbance (Δζ 0) dTilde
    let Φ := sysRespFromGain Z A B C K
    Matrix.stackVec Δζ = Φ.zd *ᵥ w ∧ stackScalar Δα = Φ.ad *ᵥ w := by
  intro Δζ Δα Z A B C dTilde w Φ
  have hstep : ∀ k : Fin N, Δζ k.succ =
      jacobianState (fullPgdStep fRef) (ζHat k.castSucc) (αHat k.castSucc) *ᵥ Δζ k.castSucc +
      jacobianControl (fullPgdStep fRef) (ζHat k.castSucc) (αHat k.castSucc) *ᵥ
        (fun _ ↦ Δα k.castSucc) + dTilde k := fun k ↦ by
    simpa [Δζ, Δα, dTilde, hζ k, hζHat k] using stateError_succ_eq_smoothed_ltv
      (fullPgdStep fTrue) (fullPgdStep fRef)
      (ζ k.castSucc) (ζHat k.castSucc) (α k.castSucc) (αHat k.castSucc)
  have hdyn := (stackedStateError_eq_downshift_iff
    (fun k : Fin N ↦ jacobianState (fullPgdStep fRef) (ζHat k.castSucc) (αHat k.castSucc))
    (fun k : Fin N ↦ jacobianControl (fullPgdStep fRef) (ζHat k.castSucc) (αHat k.castSucc))
    Δζ (fun k _ ↦ Δα k) dTilde).mp hstep
  have hctrl := (stackedControlError_eq_stackedGainMatrix_iff hK ζ ζHat α αHat).mp hfb
  have hres := closedLoopError_eq_sysRespFromGain
    (isStrictBlockLowerTriangular_downshiftZ (N + 1) (StateIdx n d) ℝ)
    (isBlockLowerTriangular_stackedA _) (isBlockLowerTriangular_stackedB _)
    (isBlockLowerTriangular_stackedC N (outputMatrix n d)) hK hdyn hctrl
  exact ⟨hres.1, hres.2.1⟩

/-- Blockwise closed-loop error formula for smoothed SLS linearization with disturbance `d̃`. -/
theorem smoothedPgdClosedLoopBlock_eq_sum
    (fTrue fRef :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin n))
    {ζ ζHat : Fin (N + 1) → StateIdx n d → ℝ} {α αHat : Fin (N + 1) → ℝ}
    {Φ : SystemResponse (N + 1) (StateIdx n d) Unit (Fin n) ℝ}
    (hΦ : Φ.IsSLSSystemResponse (downshiftZ (N + 1) (StateIdx n d) ℝ)
      (stackedJacobianState (fullPgdStep fRef) ζHat αHat)
      (stackedJacobianControl (fullPgdStep fRef) ζHat αHat) (stackedOutputMatrix N n d))
    (hζ : IsTrueRollout fTrue N ζ α) (hζHat : IsNominalRollout fTrue N ζHat αHat)
    (hfb : ∀ k : Fin (N + 1),
      α k = affineOutputFeedback (gainFromSysResp Φ) αHat (trueOutput ζ) (trueOutput ζHat) k)
    (k : Fin (N + 1)) :
    let Δζ := ζ - ζHat
    let Δα := α - αHat
    let dTilde : Fin N → StateIdx n d → ℝ := fun j ↦
      smoothedLinearizationDisturbance (fullPgdStep fTrue) (fullPgdStep fRef)
        (ζ j.castSucc) (α j.castSucc) (ζHat j.castSucc) (αHat j.castSucc)
    Sum.elim (Δζ k) (fun _ ↦ Δα k) = stateControlBlockAt Φ k 0 *ᵥ Δζ 0 +
      ∑ j : Fin k.val, stateControlBlockAt Φ k ⟨j.val + 1, by omega⟩ *ᵥ
        dTilde ⟨j.val, by omega⟩ := by
  intro Δζ Δα dTilde
  have hΦ_eq : sysRespFromGain (downshiftZ (N + 1) (StateIdx n d) ℝ)
      (stackedJacobianState (fullPgdStep fRef) ζHat αHat)
      (stackedJacobianControl (fullPgdStep fRef) ζHat αHat)
      (stackedOutputMatrix N n d) (gainFromSysResp Φ) = Φ :=
    (slp_converse
      (isStrictBlockLowerTriangular_downshiftZ (N + 1) (StateIdx n d) ℝ)
      (isBlockLowerTriangular_stackedA _) (isBlockLowerTriangular_stackedB _)
      (isBlockLowerTriangular_stackedC N (outputMatrix n d)) hΦ).2
  have hsol := smoothedPgdClosedLoop_eq_sysResp fTrue fRef
    (slp_converse
      (isStrictBlockLowerTriangular_downshiftZ (N + 1) (StateIdx n d) ℝ)
      (isBlockLowerTriangular_stackedA _) (isBlockLowerTriangular_stackedB _)
      (isBlockLowerTriangular_stackedC N (outputMatrix n d)) hΦ).1 hζ hζHat hfb
  dsimp only at hsol
  rw [hΦ_eq] at hsol
  exact closedLoopBlock_eq_sum_blocks hΦ.2.2 hsol.1 hsol.2 k

/-- Repaired robust steplength constraint condition for smoothed PGD dynamics
`\eqref{Eqn: Inequality for Robust Constraint Satisfaction, with Smoothed Dynamics}` (including
`δ`, block index `j`, and summed disturbance bound `2 ℓ δ + τ_{j-1}^2 μ̃_l`). -/
def SmoothedRobustConstraintCond {n d N : ℕ}
    (Φ : SystemResponse (N + 1) (StateIdx n d) Unit (Fin n) ℝ)
    (ζHat : Fin (N + 1) → StateIdx n d → ℝ) (αHat : Fin (N + 1) → ℝ)
    (cAlpha CAlpha diamTheta δ ℓ : ℝ) (μTilde : StateIdx n d → ℝ) (τ : Fin (N + 1) → ℝ) :
    Prop :=
  ∀ k : Fin (N + 1), ∀ p : Fin 2,
    steplengthSlope n d p ⬝ᵥ Sum.elim (ζHat k) (fun _ : Unit ↦ αHat k) +
      steplengthOffset cAlpha CAlpha p +
      vecL1Norm (constraintBlockRow Φ p k 0) * diamTheta +
      ∑ j : Fin k.val,
        vecL1Norm (fun l ↦
          constraintBlockRow Φ p k ⟨j.val + 1, by omega⟩ l *
            (2 * ℓ * δ + (τ ⟨j.val, by omega⟩) ^ 2 * μTilde l)) ≤ 0

/-- Definitional expansion of `SmoothedRobustConstraintCond`. -/
lemma smoothedRobustConstraintCond_def {n d N : ℕ}
    (Φ : SystemResponse (N + 1) (StateIdx n d) Unit (Fin n) ℝ)
    (ζHat : Fin (N + 1) → StateIdx n d → ℝ) (αHat : Fin (N + 1) → ℝ)
    (cAlpha CAlpha diamTheta δ ℓ : ℝ) (μTilde : StateIdx n d → ℝ) (τ : Fin (N + 1) → ℝ) :
    SmoothedRobustConstraintCond Φ ζHat αHat cAlpha CAlpha diamTheta δ ℓ μTilde τ =
      (∀ k : Fin (N + 1), ∀ p : Fin 2,
        steplengthSlope n d p ⬝ᵥ Sum.elim (ζHat k) (fun _ : Unit ↦ αHat k) +
          steplengthOffset cAlpha CAlpha p +
          vecL1Norm (constraintBlockRow Φ p k 0) * diamTheta +
          ∑ j : Fin k.val,
            vecL1Norm (fun l ↦
              constraintBlockRow Φ p k ⟨j.val + 1, by omega⟩ l *
                (2 * ℓ * δ + (τ ⟨j.val, by omega⟩) ^ 2 * μTilde l)) ≤ 0) :=
  rfl

/-- Iff characterization of `SmoothedRobustConstraintCond`. -/
@[simp, grind =] lemma smoothedRobustConstraintCond_iff {n d N : ℕ}
    (Φ : SystemResponse (N + 1) (StateIdx n d) Unit (Fin n) ℝ)
    (ζHat : Fin (N + 1) → StateIdx n d → ℝ) (αHat : Fin (N + 1) → ℝ)
    (cAlpha CAlpha diamTheta δ ℓ : ℝ) (μTilde : StateIdx n d → ℝ) (τ : Fin (N + 1) → ℝ) :
    SmoothedRobustConstraintCond Φ ζHat αHat cAlpha CAlpha diamTheta δ ℓ μTilde τ ↔
      (∀ k : Fin (N + 1), ∀ p : Fin 2,
        steplengthSlope n d p ⬝ᵥ Sum.elim (ζHat k) (fun _ : Unit ↦ αHat k) +
          steplengthOffset cAlpha CAlpha p +
          vecL1Norm (constraintBlockRow Φ p k 0) * diamTheta +
          ∑ j : Fin k.val,
            vecL1Norm (fun l ↦
              constraintBlockRow Φ p k ⟨j.val + 1, by omega⟩ l *
                (2 * ℓ * δ + (τ ⟨j.val, by omega⟩) ^ 2 * μTilde l)) ≤ 0) :=
  Iff.rfl

/-- Repaired recursive tube bound condition for smoothed PGD dynamics
`\eqref{Eqn: Inequality for Propagating Recursive Tube Bounds, with Smoothed Dynamics}`. -/
def SmoothedRecursiveTubeCond {n d N : ℕ}
    (Φ : SystemResponse (N + 1) (StateIdx n d) Unit (Fin n) ℝ)
    (diamTheta δ ℓ : ℝ) (μTilde : StateIdx n d → ℝ) (τ : Fin (N + 1) → ℝ) : Prop :=
  ∀ k : Fin (N + 1),
    matLInfOpNorm (stateControlBlockAt Φ k 0) * diamTheta +
      ∑ j : Fin k.val,
        matLInfOpNorm (stateControlBlockAt Φ k ⟨j.val + 1, by omega⟩ *
          Matrix.diagonal (fun l ↦ 2 * ℓ * δ + (τ ⟨j.val, by omega⟩) ^ 2 * μTilde l)) ≤ τ k

/-- Definitional expansion of `SmoothedRecursiveTubeCond`. -/
lemma smoothedRecursiveTubeCond_def {n d N : ℕ}
    (Φ : SystemResponse (N + 1) (StateIdx n d) Unit (Fin n) ℝ)
    (diamTheta δ ℓ : ℝ) (μTilde : StateIdx n d → ℝ) (τ : Fin (N + 1) → ℝ) :
    SmoothedRecursiveTubeCond Φ diamTheta δ ℓ μTilde τ =
      (∀ k : Fin (N + 1),
        matLInfOpNorm (stateControlBlockAt Φ k 0) * diamTheta +
          ∑ j : Fin k.val,
            matLInfOpNorm (stateControlBlockAt Φ k ⟨j.val + 1, by omega⟩ *
              Matrix.diagonal (fun l ↦
                2 * ℓ * δ + (τ ⟨j.val, by omega⟩) ^ 2 * μTilde l)) ≤ τ k) :=
  rfl

/-- Iff characterization of `SmoothedRecursiveTubeCond`. -/
@[simp, grind =] lemma smoothedRecursiveTubeCond_iff {n d N : ℕ}
    (Φ : SystemResponse (N + 1) (StateIdx n d) Unit (Fin n) ℝ)
    (diamTheta δ ℓ : ℝ) (μTilde : StateIdx n d → ℝ) (τ : Fin (N + 1) → ℝ) :
    SmoothedRecursiveTubeCond Φ diamTheta δ ℓ μTilde τ ↔
      (∀ k : Fin (N + 1),
        matLInfOpNorm (stateControlBlockAt Φ k 0) * diamTheta +
          ∑ j : Fin k.val,
            matLInfOpNorm (stateControlBlockAt Φ k ⟨j.val + 1, by omega⟩ *
              Matrix.diagonal (fun l ↦
                2 * ℓ * δ + (τ ⟨j.val, by omega⟩) ^ 2 * μTilde l)) ≤ τ k) :=
  Iff.rfl

/-- Every tube radius `τ k` satisfying `SmoothedRecursiveTubeCond` with `0 ≤ diamTheta` is
nonnegative. -/
theorem SmoothedRecursiveTubeCond.nonneg {n d N : ℕ}
    {Φ : SystemResponse (N + 1) (StateIdx n d) Unit (Fin n) ℝ}
    {diamTheta δ ℓ : ℝ} (hdiam : 0 ≤ diamTheta) {μTilde : StateIdx n d → ℝ}
    {τ : Fin (N + 1) → ℝ} (hRT : SmoothedRecursiveTubeCond Φ diamTheta δ ℓ μTilde τ)
    (k : Fin (N + 1)) : 0 ≤ τ k := by
  have h0 : 0 ≤ matLInfOpNorm (stateControlBlockAt Φ k 0) * diamTheta :=
    mul_nonneg (matLInfOpNorm_nonneg _) hdiam
  have hsum : 0 ≤ ∑ j : Fin k.val,
      matLInfOpNorm (stateControlBlockAt Φ k ⟨j.val + 1, by omega⟩ *
        Matrix.diagonal (fun l ↦ 2 * ℓ * δ + (τ ⟨j.val, by omega⟩) ^ 2 * μTilde l)) :=
    Finset.sum_nonneg fun _ _ ↦ matLInfOpNorm_nonneg _
  linarith [hRT k]

/-- **Smoothed Theorem 2 (Robust Steplength Constraint Satisfaction without `IsAffineConstraint`)**:
for any nonempty closed convex constraint set `C`, smoothing radius `δ > 0`, uniform smoothing error
constant `ℓ`, and curvature bound `μ̃ ≥ 0` on `trajStateControlDomain`, every true rollout under the
smoothed SLS feedback controller satisfies `‖(ζ_k - ζ̂_k, α_k - α̂_k)‖_∞ ≤ τ_k` and
`α_k, α̂_k ∈ [c_α, C_α]` for all `k ∈ Fin (N + 1)`. -/
theorem smoothedRobustSteplengthConstraintSatisfaction
    {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C S₀ : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {m L cAlpha CAlpha δ ℓ : ℝ}
    (hJ : ObjAssumptions J Θ m L) (hΘ : ParamAssumptions Θ)
    (hδ : 0 < δ)
    (hℓ : ∀ p ∈ trajStateControlDomain J C S₀ Θ cAlpha CAlpha,
      vecLInfNorm (fullPgdStep (smoothedPgdFun J C δ) p.1 p.2 -
        fullPgdStep (pgdStep J C) p.1 p.2) ≤ ℓ * δ)
    {μTilde : StateIdx n d → ℝ} (hμ_nn : ∀ i, 0 ≤ μTilde i)
    (hμ : ∀ p ∈ trajStateControlDomain J C S₀ Θ cAlpha CAlpha,
      ∀ q ∈ trajStateControlDomain J C S₀ Θ cAlpha CAlpha,
      ∀ i : StateIdx n d,
        vecL1Norm (gradFullPgdCoord (fullPgdStep (smoothedPgdFun J C δ)) i p.1 p.2 -
          gradFullPgdCoord (fullPgdStep (smoothedPgdFun J C δ)) i q.1 q.2) ≤
          μTilde i * vecLInfNorm (Sum.elim (p.1 - q.1) (fun _ : Unit ↦ p.2 - q.2)))
    {ζ ζHat : Fin (N + 1) → StateIdx n d → ℝ} {α αHat : Fin (N + 1) → ℝ}
    {ξ₀ : EuclideanSpace ℝ (Fin n)} (hξ₀ : ξ₀ ∈ S₀)
    {θ θHat : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) (hθHat : θHat ∈ Θ)
    (hζ0 : ζ 0 = stateVecOfPair ξ₀ θ) (hζHat0 : ζHat 0 = stateVecOfPair ξ₀ θHat)
    (hζ : IsTrueRollout (pgdStep J C) N ζ α)
    (hζHat : IsNominalRollout (pgdStep J C) N ζHat αHat)
    {Φ : SystemResponse (N + 1) (StateIdx n d) Unit (Fin n) ℝ}
    (hΦ : Φ.IsSLSSystemResponse (downshiftZ (N + 1) (StateIdx n d) ℝ)
      (stackedJacobianState (fullPgdStep (smoothedPgdFun J C δ)) ζHat αHat)
      (stackedJacobianControl (fullPgdStep (smoothedPgdFun J C δ)) ζHat αHat)
      (stackedOutputMatrix N n d))
    (hfb : ∀ k : Fin (N + 1),
      α k = affineOutputFeedback (gainFromSysResp Φ) αHat (trueOutput ζ) (trueOutput ζHat) k)
    {τ : Fin (N + 1) → ℝ}
    (hRC : SmoothedRobustConstraintCond Φ ζHat αHat cAlpha CAlpha (Metric.diam Θ) δ ℓ μTilde τ)
    (hRT : SmoothedRecursiveTubeCond Φ (Metric.diam Θ) δ ℓ μTilde τ) :
    ∀ k : Fin (N + 1),
      vecLInfNorm (Sum.elim (ζ k - ζHat k) (fun _ : Unit ↦ α k - αHat k)) ≤ τ k ∧
        α k ∈ Set.Icc cAlpha CAlpha ∧ αHat k ∈ Set.Icc cAlpha CAlpha := by
  let dTilde : Fin N → StateIdx n d → ℝ := fun j ↦
    smoothedLinearizationDisturbance (fullPgdStep (pgdStep J C))
      (fullPgdStep (smoothedPgdFun J C δ)) (ζ j.castSucc) (α j.castSucc)
      (ζHat j.castSucc) (αHat j.castSucc)
  have hblock : ∀ k : Fin (N + 1),
      Sum.elim (ζ k - ζHat k) (fun _ : Unit ↦ α k - αHat k) =
        stateControlBlockAt Φ k 0 *ᵥ (ζ 0 - ζHat 0) +
          ∑ j : Fin k.val,
            stateControlBlockAt Φ k ⟨j.val + 1, by omega⟩ *ᵥ dTilde ⟨j.val, by omega⟩ :=
    smoothedPgdClosedLoopBlock_eq_sum (pgdStep J C) (smoothedPgdFun J C δ) hΦ hζ hζHat hfb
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
      have hd_bd : ∀ j : Fin k.val,
          let c : StateIdx n d → ℝ := fun l ↦ 2 * ℓ * δ + (τ ⟨j.val, by omega⟩) ^ 2 * μTilde l
          ∃ w : StateIdx n d → ℝ,
            dTilde ⟨j.val, by omega⟩ = Matrix.diagonal c *ᵥ w ∧ vecLInfNorm w ≤ 1 := by
        intro j c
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
          · rw [param_eq_init_of_isTrueRollout hζ kj, hζ0, pairOfStateVec_stateVecOfPair]
            exact hθ
        have hζHat_mem : (ζHat kj, αHat kj) ∈ trajStateControlDomain J C S₀ Θ cAlpha CAlpha := by
          refine ⟨?_, ?_, hih_j.2.2⟩
          · have hiter := pgdIterate_of_isTrueRollout J C hζHat
              (param_eq_init_of_isTrueRollout hζHat) j.val hj_bnd
            rw [hiter, hζHat0, pairOfStateVec_stateVecOfPair]
            refine forwardReachableSet_subset_trajConvexHull J C S₀ Θ cAlpha CAlpha hξ₀
              j.val (fun i ↦ (ih i.val (by omega) (by omega)).2.2) ⟨θHat, hθHat, rfl⟩
          · rw [param_eq_init_of_isTrueRollout hζHat kj, hζHat0, pairOfStateVec_stateVecOfPair]
            exact hθHat
        have hℓδ_nn : 0 ≤ ℓ * δ :=
          (vecLInfNorm_nonneg _).trans (hℓ (ζ kj, α kj) hζ_mem)
        have hc_nn : ∀ i : StateIdx n d, 0 ≤ c i := fun i ↦
          add_nonneg (by linarith [hℓδ_nn]) (mul_nonneg (sq_nonneg _) (hμ_nn i))
        have hdist_abs : ∀ i : StateIdx n d, |dTilde ⟨j.val, hjN⟩ i| ≤ c i := fun i ↦ by
          dsimp only [dTilde, c]
          rw [hkj_cast]
          have hle := abs_smoothedLinearizationDisturbance_le hJ hΘ hδ hℓ hμ_nn hμ
            hζ_mem hζHat_mem i
          have hpow : (vecLInfNorm
              (Sum.elim (ζ kj - ζHat kj) (fun _ : Unit ↦ α kj - αHat kj))) ^ 2 ≤ (τ kj) ^ 2 :=
            pow_le_pow_left₀ (vecLInfNorm_nonneg _) hih_j.1 2
          exact hle.trans (add_le_add le_rfl
            ((mul_le_mul_of_nonneg_left hpow (hμ_nn i)).trans_eq (mul_comm _ _)))
        let w : StateIdx n d → ℝ := fun i ↦ if c i = 0 then 0 else dTilde ⟨j.val, hjN⟩ i / c i
        refine ⟨w, ?_, ?_⟩
        · ext i
          simp only [Matrix.mulVec_diagonal, w]
          by_cases hci : c i = 0
          · have hd0 : |dTilde ⟨j.val, hjN⟩ i| ≤ 0 := by simpa [hci] using hdist_abs i
            simp [hci, abs_nonpos_iff.mp hd0]
          · simp [hci, mul_div_cancel₀ _ hci]
        · rw [vecLInfNorm_le_iff zero_le_one]
          intro i
          dsimp only [w]
          by_cases hci : c i = 0
          · simp [hci]
          · have hc_pos : 0 < c i := lt_of_le_of_ne (hc_nn i) (Ne.symm hci)
            simp only [hci, ↓reduceIte, abs_div, abs_of_pos hc_pos, div_le_one hc_pos]
            exact hdist_abs i
      choose w hw_eq hw_le using hd_bd
      have htube_k :
          vecLInfNorm (Sum.elim (ζ k - ζHat k) (fun _ : Unit ↦ α k - αHat k)) ≤ τ k := by
        rw [hblock k, vecLInfNorm_def]
        have htri : ‖stateControlBlockAt Φ k 0 *ᵥ (ζ 0 - ζHat 0) +
              ∑ j : Fin k.val,
                stateControlBlockAt Φ k ⟨j.val + 1, by omega⟩ *ᵥ dTilde ⟨j.val, by omega⟩‖ ≤
            ‖stateControlBlockAt Φ k 0 *ᵥ (ζ 0 - ζHat 0)‖ +
              ∑ j : Fin k.val,
                ‖stateControlBlockAt Φ k ⟨j.val + 1, by omega⟩ *ᵥ dTilde ⟨j.val, by omega⟩‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
        have h0 : vecLInfNorm (stateControlBlockAt Φ k 0 *ᵥ (ζ 0 - ζHat 0)) ≤
            matLInfOpNorm (stateControlBlockAt Φ k 0) * Metric.diam Θ :=
          (vecLInfNorm_mulVec_le _ _).trans
            (mul_le_mul_of_nonneg_left hΔζ0 (matLInfOpNorm_nonneg _))
        have hj_term : ∀ j : Fin k.val,
            vecLInfNorm (stateControlBlockAt Φ k ⟨j.val + 1, by omega⟩ *ᵥ
                dTilde ⟨j.val, by omega⟩) ≤
              matLInfOpNorm (stateControlBlockAt Φ k ⟨j.val + 1, by omega⟩ *
                Matrix.diagonal (fun l ↦
                  2 * ℓ * δ + (τ ⟨j.val, by omega⟩) ^ 2 * μTilde l)) := fun j ↦ by
          rw [hw_eq j, mulVec_mulVec]
          exact ((vecLInfNorm_mulVec_le _ _).trans
            (mul_le_mul_of_nonneg_left (hw_le j) (matLInfOpNorm_nonneg _))).trans_eq (mul_one _)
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
                stateControlBlockAt Φ k ⟨j.val + 1, by omega⟩ *ᵥ dTilde ⟨j.val, by omega⟩ =
              ∑ j : Fin k.val,
                constraintBlockRow Φ p k ⟨j.val + 1, by omega⟩ ⬝ᵥ dTilde ⟨j.val, by omega⟩ := by
          rw [dotProduct_sum]
          exact Finset.sum_congr rfl fun j _ ↦
            constraintBlockRow_dotProduct Φ p k ⟨j.val + 1, by omega⟩ (dTilde ⟨j.val, by omega⟩)
        rw [hsum_dot]
        have hbd0 : constraintBlockRow Φ p k 0 ⬝ᵥ (ζ 0 - ζHat 0) ≤
            vecL1Norm (constraintBlockRow Φ p k 0) * Metric.diam Θ :=
          (le_abs_self _).trans ((abs_dotProduct_le_vecL1Norm_mul_vecLInfNorm _ _).trans
            (mul_le_mul_of_nonneg_left hΔζ0 (vecL1Norm_nonneg _)))
        have hbdj : ∀ j : Fin k.val,
            constraintBlockRow Φ p k ⟨j.val + 1, by omega⟩ ⬝ᵥ dTilde ⟨j.val, by omega⟩ ≤
              vecL1Norm (fun l ↦
                constraintBlockRow Φ p k ⟨j.val + 1, by omega⟩ l *
                  (2 * ℓ * δ + (τ ⟨j.val, by omega⟩) ^ 2 * μTilde l)) := by
          intro j
          rw [hw_eq j, dotProduct_mulVec]
          have h1 := abs_dotProduct_le_vecL1Norm_mul_vecLInfNorm
            (fun l ↦ constraintBlockRow Φ p k ⟨j.val + 1, by omega⟩ l *
              (2 * ℓ * δ + (τ ⟨j.val, by omega⟩) ^ 2 * μTilde l)) (w j)
          have h2 :
              (fun l ↦ constraintBlockRow Φ p k ⟨j.val + 1, by omega⟩ l *
                (2 * ℓ * δ + (τ ⟨j.val, by omega⟩) ^ 2 * μTilde l)) =
              (constraintBlockRow Φ p k ⟨j.val + 1, by omega⟩) ᵥ*
                Matrix.diagonal (fun l ↦
                  2 * ℓ * δ + (τ ⟨j.val, by omega⟩) ^ 2 * μTilde l) := by
            ext l
            simp [vecMul, dotProduct, Matrix.diagonal_apply, mul_comm]
          rw [← h2]
          exact ((le_abs_self _).trans
            (h1.trans (mul_le_mul_of_nonneg_left (hw_le j) (vecL1Norm_nonneg _)))).trans_eq
              (mul_one _)
        have hsum_le := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin k.val))) ↦
          hbdj j
        linarith [hRC k p]
      have hαHat_mem : αHat k ∈ Set.Icc cAlpha CAlpha := by
        rw [steplength_mem_Icc_iff_affine n d cAlpha CAlpha (ζHat k) (αHat k)]
        intro p
        have h0_1 : 0 ≤ vecL1Norm (constraintBlockRow Φ p k 0) * Metric.diam Θ :=
          mul_nonneg (vecL1Norm_nonneg _) Metric.diam_nonneg
        have h0_2 : 0 ≤ ∑ j : Fin k.val, vecL1Norm (fun l ↦
            constraintBlockRow Φ p k ⟨j.val + 1, by omega⟩ l *
              (2 * ℓ * δ + (τ ⟨j.val, by omega⟩) ^ 2 * μTilde l)) :=
          Finset.sum_nonneg fun _ _ ↦ vecL1Norm_nonneg _
        linarith [hRC k p]
      exact ⟨htube_k, hα_mem, hαHat_mem⟩
  exact fun k ↦ hind k.val k.isLt

/-- Combined minimizer-set outer approximation via smoothed SLS reachability for arbitrary
nonempty closed convex constraint sets `C` (not necessarily affine). -/
theorem smoothed_minimizerSet_overApproximation
    {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C S₀ : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {m L cAlpha CAlpha δ ℓ : ℝ}
    (hJ : ObjAssumptions J Θ m L) (hC : ConstraintAssumptions C) (hΘ : ParamAssumptions Θ)
    (hcα : 0 < cAlpha) (hcC : cAlpha ≤ CAlpha) (hδ : 0 < δ)
    (hℓ : ∀ p ∈ trajStateControlDomain J C S₀ Θ cAlpha CAlpha,
      vecLInfNorm (fullPgdStep (smoothedPgdFun J C δ) p.1 p.2 -
        fullPgdStep (pgdStep J C) p.1 p.2) ≤ ℓ * δ)
    {μTilde : StateIdx n d → ℝ} (hμ_nn : ∀ i, 0 ≤ μTilde i)
    (hμ : ∀ p ∈ trajStateControlDomain J C S₀ Θ cAlpha CAlpha,
      ∀ q ∈ trajStateControlDomain J C S₀ Θ cAlpha CAlpha,
      ∀ i : StateIdx n d,
        vecL1Norm (gradFullPgdCoord (fullPgdStep (smoothedPgdFun J C δ)) i p.1 p.2 -
          gradFullPgdCoord (fullPgdStep (smoothedPgdFun J C δ)) i q.1 q.2) ≤
          μTilde i * vecLInfNorm (Sum.elim (p.1 - q.1) (fun _ : Unit ↦ p.2 - q.2)))
    {ζHat : Fin (N + 1) → StateIdx n d → ℝ} {αHat : Fin (N + 1) → ℝ}
    {ξ₀ : EuclideanSpace ℝ (Fin n)} (hξ₀ : ξ₀ ∈ S₀)
    {θHat : EuclideanSpace ℝ (Fin d)} (hθHat : θHat ∈ Θ)
    (hζHat0 : ζHat 0 = stateVecOfPair ξ₀ θHat)
    (hζHat : IsNominalRollout (pgdStep J C) N ζHat αHat)
    {Φ : SystemResponse (N + 1) (StateIdx n d) Unit (Fin n) ℝ}
    (hΦ : Φ.IsSLSSystemResponse (downshiftZ (N + 1) (StateIdx n d) ℝ)
      (stackedJacobianState (fullPgdStep (smoothedPgdFun J C δ)) ζHat αHat)
      (stackedJacobianControl (fullPgdStep (smoothedPgdFun J C δ)) ζHat αHat)
      (stackedOutputMatrix N n d))
    {τ : Fin (N + 1) → ℝ}
    (hRC : SmoothedRobustConstraintCond Φ ζHat αHat cAlpha CAlpha (Metric.diam Θ) δ ℓ μTilde τ)
    (hRT : SmoothedRecursiveTubeCond Φ (Metric.diam Θ) δ ℓ μTilde τ) :
    minimizerSet J C Θ ⊆
      {ξ | ‖ξ - (pairOfStateVec (ζHat (Fin.last N))).1‖ ≤
        Real.sqrt n * τ (Fin.last N) +
          convergenceRadius J C Θ m L cAlpha CAlpha N ξ₀} := by
  intro ξ hξ
  rw [minimizerSet_eq_image hJ hC] at hξ
  rcases hξ with ⟨θ, hθ, rfl⟩
  let ζ₀ : StateIdx n d → ℝ := stateVecOfPair ξ₀ θ
  obtain ⟨⟨ζ, α⟩, ⟨hinit, hroll, hfb⟩, _⟩ :=
    existsUnique_closedLoopRollout (pgdStep J C) (gainFromSysResp Φ) ζ₀ ζHat αHat
  have hsat := smoothedRobustSteplengthConstraintSatisfaction hJ hΘ hδ hℓ hμ_nn hμ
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

/-- Feasibility predicate for the smoothed tube-synthesis NLP (Section 5.3 refinement of
`\eqref{Eqn: NLP for Tightest Tube Size}`). -/
def SmoothedTubeSynthesisFeasible {n d N : ℕ}
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n))) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (ξ₀ : EuclideanSpace ℝ (Fin n)) (cAlpha CAlpha δ ℓ : ℝ)
    (μTilde : StateIdx n d → ℝ)
    (ζHat : Fin (N + 1) → StateIdx n d → ℝ) (αHat : Fin (N + 1) → ℝ)
    (Φ : SystemResponse (N + 1) (StateIdx n d) Unit (Fin n) ℝ)
    (τ : Fin (N + 1) → ℝ) : Prop :=
  (∃ θHat ∈ Θ, ζHat 0 = stateVecOfPair ξ₀ θHat) ∧
  IsNominalRollout (pgdStep J C) N ζHat αHat ∧
  Φ.IsSLSSystemResponse (downshiftZ (N + 1) (StateIdx n d) ℝ)
    (stackedJacobianState (fullPgdStep (smoothedPgdFun J C δ)) ζHat αHat)
    (stackedJacobianControl (fullPgdStep (smoothedPgdFun J C δ)) ζHat αHat)
    (stackedOutputMatrix N n d) ∧
  SmoothedRobustConstraintCond Φ ζHat αHat cAlpha CAlpha (Metric.diam Θ) δ ℓ μTilde τ ∧
  SmoothedRecursiveTubeCond Φ (Metric.diam Θ) δ ℓ μTilde τ

/-- Definitional expansion of `SmoothedTubeSynthesisFeasible`. -/
lemma smoothedTubeSynthesisFeasible_def {n d N : ℕ}
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n))) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (ξ₀ : EuclideanSpace ℝ (Fin n)) (cAlpha CAlpha δ ℓ : ℝ)
    (μTilde : StateIdx n d → ℝ)
    (ζHat : Fin (N + 1) → StateIdx n d → ℝ) (αHat : Fin (N + 1) → ℝ)
    (Φ : SystemResponse (N + 1) (StateIdx n d) Unit (Fin n) ℝ)
    (τ : Fin (N + 1) → ℝ) :
    SmoothedTubeSynthesisFeasible J C Θ ξ₀ cAlpha CAlpha δ ℓ μTilde ζHat αHat Φ τ =
      ((∃ θHat ∈ Θ, ζHat 0 = stateVecOfPair ξ₀ θHat) ∧
      IsNominalRollout (pgdStep J C) N ζHat αHat ∧
      Φ.IsSLSSystemResponse (downshiftZ (N + 1) (StateIdx n d) ℝ)
        (stackedJacobianState (fullPgdStep (smoothedPgdFun J C δ)) ζHat αHat)
        (stackedJacobianControl (fullPgdStep (smoothedPgdFun J C δ)) ζHat αHat)
        (stackedOutputMatrix N n d) ∧
      SmoothedRobustConstraintCond Φ ζHat αHat cAlpha CAlpha (Metric.diam Θ) δ ℓ μTilde τ ∧
      SmoothedRecursiveTubeCond Φ (Metric.diam Θ) δ ℓ μTilde τ) :=
  rfl

/-- Iff characterization of `SmoothedTubeSynthesisFeasible`. -/
@[simp, grind =] lemma smoothedTubeSynthesisFeasible_iff {n d N : ℕ}
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n))) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (ξ₀ : EuclideanSpace ℝ (Fin n)) (cAlpha CAlpha δ ℓ : ℝ)
    (μTilde : StateIdx n d → ℝ)
    (ζHat : Fin (N + 1) → StateIdx n d → ℝ) (αHat : Fin (N + 1) → ℝ)
    (Φ : SystemResponse (N + 1) (StateIdx n d) Unit (Fin n) ℝ)
    (τ : Fin (N + 1) → ℝ) :
    SmoothedTubeSynthesisFeasible J C Θ ξ₀ cAlpha CAlpha δ ℓ μTilde ζHat αHat Φ τ ↔
      ((∃ θHat ∈ Θ, ζHat 0 = stateVecOfPair ξ₀ θHat) ∧
      IsNominalRollout (pgdStep J C) N ζHat αHat ∧
      Φ.IsSLSSystemResponse (downshiftZ (N + 1) (StateIdx n d) ℝ)
        (stackedJacobianState (fullPgdStep (smoothedPgdFun J C δ)) ζHat αHat)
        (stackedJacobianControl (fullPgdStep (smoothedPgdFun J C δ)) ζHat αHat)
        (stackedOutputMatrix N n d) ∧
      SmoothedRobustConstraintCond Φ ζHat αHat cAlpha CAlpha (Metric.diam Θ) δ ℓ μTilde τ ∧
      SmoothedRecursiveTubeCond Φ (Metric.diam Θ) δ ℓ μTilde τ) :=
  Iff.rfl

end SmoothedClosedLoopAndBounds

end Papers.arxiv_2604_27355

end
