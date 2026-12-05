module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyu Qiu, Filippos Fotiadis, Xinjie Liu,
   Christian Ellis, Jesse Milzman, Wesley Suttle, Ufuk Topcu, David Fridovich-Keil,
   "Linear-Quadratic Gaussian Games with Distributed Sparse Estimation", arXiv:2603.17202 (v1),
   https://arxiv.org/abs/2603.17202. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2603_17202.Model
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Joint Estimation Error and Covariance Propagation

Formalization of Sections III.A (`\label{sec:err_cov_propgation}`, eqs. (4)–(9), Remark 1) and
III.B (`\label{sec:distributed_est_gain}`, eqs. (10a)–(11)) of Qiu et al. (`arXiv:2603.17202v1`),
deriving coupled estimation error dynamics, augmented joint covariance updates, Joseph posterior
covariance extraction, and stepwise trace-optimal unconstrained Kalman gains.

## Main declarations

* Distributed control (eqs. (4)–(5)): `LQGame.estJointControl`, `controlBlockSelector`,
  `sum_controlBlockSelector`, `LQGame.controlBlockSelector_mulVec_estJointControl`,
  `LQGame.actualJointControl_eq`.
* State & error recurrences (eqs. (6), (7a)–(8b), Remark 1): `LQGame.jointState_update_eq`,
  `LQGame.indPriorEst`, `LQGame.indPostEst`, `LQGame.indPriorError_update_eq`,
  `LQGame.indPostError_update_eq`.
* Augmented propagation (eqs. (9a)–(9d)): `LQGame.augA`, `LQGame.augB`, `LQGame.augKC`,
  `LQGame.augK`, `repNoiseVec`, `repNoiseCov`, `repNoiseCov_posSemidef`,
  `LQGame.jointPriorError_update_eq`, `LQGame.jointPostError_update_eq`,
  `LQGame.jointPriorCovUpdate`, `LQGame.jointPostCovUpdate`,
  `LQGame.jointPriorCovUpdate_posSemidef`, `LQGame.jointPostCovUpdate_posSemidef`.
* Joseph extraction & Kalman gain optimality (eqs. (10a)–(11)): `agentErrorSelector`,
  `indPriorCov`, `indPriorCov_posSemidef`, `indPostCovJoseph`,
  `LQGame.extract_jointPostCov_eq_joseph`, `optimalGain`, `optimalGain_mul_innovation`,
  `trace_indPostCovJoseph_eq_add_excess`, `trace_indPostCovJoseph_eq_add_frobenius_sq`,
  `trace_indPostCovJoseph_eq_add_excess_of_posDef`, `optimalGain_minimizes_trace`,
  `optimalGain_unique_trace_minimizer`, `hasDerivAt_trace_indPostCovJoseph`,
  `deriv_trace_indPostCovJoseph_eq_zero_iff`, `LQGame.optimalIndGain_minimizes_trace`,
  `LQGame.optimalIndGain_unique_trace_minimizer`.
* Section III.A/B counterexamples: `jointErrorDim_ne_sq_witness`,
  `untransposed_kalmanGain_not_trace_optimal`.

## Source correspondence & formalization notes

Corresponds to `sensor_selection.tex`
(`\label{sec:err_cov_propgation}`, `\label{sec:distributed_est_gain}`, eqs. (4)–(11)). Three
typographical discrepancies in `sensor_selection.tex` are corrected (see `README.md`):
1. Eqs. (9b), (9d): identity is `I_{Nn}` on `Fin N × PlayerBlockIdx G.stateDim` vs. `I_{n^2}`
   (`jointErrorDim_ne_sq_witness`).
2. Eqs. (9a), (9c): common process noise lifts via `(1_N ⊗ I_n) w_t` (`repNoiseVec`) and
   `(1_N 1_N^⊤) ⊗ W_t` (`repNoiseCov`).
3. Eq. (11): RHS carries `Σ_t^{i-} C_t^{i⊤}` vs. `Σ_t^{i-} C_t^i`
   (`untransposed_kalmanGain_not_trace_optimal`).
-/

@[expose] public section

namespace Papers.arxiv_2603_17202

open scoped Matrix

/-! ### 1. Estimated and actual joint control (eqs. (4)–(5)) -/

/-- Block-diagonal selector matrix `E^j ∈ ℝ^{m × m}` whose `(j, j)`-th block is the identity
`I_{d j}` and all other blocks are zero (Section III.A). -/
def controlBlockSelector {N : ℕ} (d : Fin N → ℕ) (j : Fin N) :
    Matrix (PlayerBlockIdx d) (PlayerBlockIdx d) ℝ :=
  Matrix.of fun p q ↦ if p = q ∧ p.1 = j then 1 else 0

/-- Entrywise expansion of `controlBlockSelector`. -/
@[simp] theorem controlBlockSelector_apply {N : ℕ} (d : Fin N → ℕ) (j : Fin N)
    (p q : PlayerBlockIdx d) :
    controlBlockSelector d j p q = if p = q ∧ p.1 = j then 1 else 0 := rfl

/-- Applying `controlBlockSelector d j` to a joint vector zeroes all blocks except block `j`. -/
@[simp] theorem controlBlockSelector_mulVec_apply {N : ℕ} (d : Fin N → ℕ) (j : Fin N)
    (v : PlayerBlockIdx d → ℝ) (p : PlayerBlockIdx d) :
    (controlBlockSelector d j *ᵥ v) p = if p.1 = j then v p else 0 := by
  simp only [Matrix.mulVec, dotProduct, controlBlockSelector_apply]
  by_cases hp : p.1 = j <;> simp [hp]

/-- Partition of unity: the block selectors `E^j` sum to the joint identity matrix `I_m`. -/
theorem sum_controlBlockSelector {N : ℕ} (d : Fin N → ℕ) :
    ∑ j : Fin N, controlBlockSelector d j = 1 := by
  ext p q
  simp only [Matrix.sum_apply, controlBlockSelector_apply, Matrix.one_apply]
  by_cases hpq : p = q <;> simp [hpq]

namespace LQGame

variable {N : ℕ} (G : LQGame N)

/-- Agent `i`'s estimated joint control `û_t^i = -Γ_t x̂_t^i - α_t` reconstructed from its local
joint state estimate `x̂_t^i` (eq. (4)). -/
def estJointControl (t : Fin G.horizon) (xHat : PlayerBlockIdx G.stateDim → ℝ) :
    PlayerBlockIdx G.ctrlDim → ℝ := -(G.jointGamma t *ᵥ xHat) - G.jointAlpha t

/-- The `i`-th block of agent `i`'s estimated joint control `û_t^i` equals its actual control
`u_t^i` (eq. (4)). -/
@[simp] theorem playerBlock_estJointControl (t : Fin G.horizon)
    (xHat : PlayerBlockIdx G.stateDim → ℝ) (i : Fin N) :
    playerBlock (G.estJointControl t xHat) i = G.agentControl t i xHat := by
  ext k; simp [estJointControl, agentControl_def, Matrix.mulVec, dotProduct]

/-- Assembling the `j`-th block of each agent `j`'s estimated joint control `û_t^j` via `E^j`
yields the actual concatenated joint control `u_t` (first equality of eq. (5)). -/
theorem controlBlockSelector_mulVec_estJointControl (t : Fin G.horizon)
    (xHat : Fin N → PlayerBlockIdx G.stateDim → ℝ) :
    ∑ j : Fin N, controlBlockSelector G.ctrlDim j *ᵥ G.estJointControl t (xHat j) =
      concatBlocks (fun j ↦ G.agentControl t j (xHat j)) := by
  ext ⟨i, k⟩
  simp only [Finset.sum_apply, controlBlockSelector_mulVec_apply, concatBlocks_apply]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hji ↦ by simp [Ne.symm hji]]
  simp [estJointControl, agentControl_def, Matrix.mulVec, dotProduct]

/-- Expansion of the actual joint control `u_t` in terms of the true state `x_t` and individual
state estimation errors `e_t^j = x_t - x̂_t^j` (eq. (5)). -/
theorem actualJointControl_eq (t : Fin G.horizon) (x : PlayerBlockIdx G.stateDim → ℝ)
    (xHat : Fin N → PlayerBlockIdx G.stateDim → ℝ) :
    concatBlocks (fun j ↦ G.agentControl t j (xHat j)) =
      -G.jointAlpha t - G.jointGamma t *ᵥ x +
        ∑ j : Fin N,
          controlBlockSelector G.ctrlDim j *ᵥ (G.jointGamma t *ᵥ indError x (xHat j)) := by
  rw [← G.controlBlockSelector_mulVec_estJointControl t xHat]
  have hterm : ∀ j : Fin N, controlBlockSelector G.ctrlDim j *ᵥ G.estJointControl t (xHat j) =
      controlBlockSelector G.ctrlDim j *ᵥ (-G.jointAlpha t - G.jointGamma t *ᵥ x) +
        controlBlockSelector G.ctrlDim j *ᵥ (G.jointGamma t *ᵥ indError x (xHat j)) := fun j ↦ by
    simp only [estJointControl, indError_def, Matrix.mulVec_sub, Matrix.mulVec_neg]; abel
  simp_rw [hterm, Finset.sum_add_distrib, ← Matrix.sum_mulVec, sum_controlBlockSelector,
    Matrix.one_mulVec]

/-! ### 2. Joint state and individual error propagation (eqs. (6)–(7b), Remark 1) -/

/-- Closed-loop joint state transition `x_{t+1}` driven by the distributed feedback controllers
and individual estimation errors `e_t^j` (eq. (6)). -/
theorem jointState_update_eq (t : Fin G.horizon) (x : PlayerBlockIdx G.stateDim → ℝ)
    (xHat : Fin N → PlayerBlockIdx G.stateDim → ℝ) (w : PlayerBlockIdx G.stateDim → ℝ) :
    G.jointStep t x (concatBlocks (fun j ↦ G.agentControl t j (xHat j))) w =
      (G.jointA t - G.jointB t * G.jointGamma t) *ᵥ x +
        ∑ j : Fin N,
          (G.jointB t * controlBlockSelector G.ctrlDim j * G.jointGamma t) *ᵥ
            indError x (xHat j) -
        G.jointB t *ᵥ G.jointAlpha t + w := by
  rw [jointStep_def, G.actualJointControl_eq t x xHat, Matrix.mulVec_add, Matrix.mulVec_sub,
    Matrix.mulVec_neg, Matrix.mulVec_sum, Matrix.sub_mulVec]
  simp_rw [← Matrix.mulVec_mulVec]; abel

/-- Agent `i`'s prior state estimate `x̂_{t+1}^{i-} = A_t x̂_t^i + B_t û_t^i` (eq. (7a)). -/
def indPriorEst (t : Fin G.horizon) (xHat : PlayerBlockIdx G.stateDim → ℝ) :
    PlayerBlockIdx G.stateDim → ℝ := G.jointA t *ᵥ xHat + G.jointB t *ᵥ G.estJointControl t xHat

/-- Agent `i`'s posterior state estimate
`x̂_{t+1}^i = x̂_{t+1}^{i-} + K_{t+1}^i (y_{t+1}^i - C_{t+1}^i x̂_{t+1}^{i-})` (eq. (7b)). -/
def indPostEst (tNext : Fin (G.horizon + 1)) (i : Fin N)
    (xHatPrior : PlayerBlockIdx G.stateDim → ℝ)
    (K : Matrix (PlayerBlockIdx G.stateDim) (Fin (G.obsDim i)) ℝ)
    (y : Fin (G.obsDim i) → ℝ) : PlayerBlockIdx G.stateDim → ℝ :=
  xHatPrior + K *ᵥ (y - G.indC tNext i *ᵥ xHatPrior)

/-- Prior estimation error recurrence `e_{t+1}^{i-} = x_{t+1} - x̂_{t+1}^{i-}` showing coupling
across all agents' estimation errors due to control-estimate mismatch (eq. (8a), Remark 1). -/
theorem indPriorError_update_eq (t : Fin G.horizon) (i : Fin N)
    (x : PlayerBlockIdx G.stateDim → ℝ) (xHat : Fin N → PlayerBlockIdx G.stateDim → ℝ)
    (w : PlayerBlockIdx G.stateDim → ℝ) (xNext : PlayerBlockIdx G.stateDim → ℝ)
    (hxNext : xNext = G.jointStep t x (concatBlocks (fun j ↦ G.agentControl t j (xHat j))) w) :
    indError xNext (G.indPriorEst t (xHat i)) =
      G.jointA t *ᵥ indError x (xHat i) +
        G.jointB t *ᵥ ((∑ j : Fin N,
          controlBlockSelector G.ctrlDim j *ᵥ (G.jointGamma t *ᵥ indError x (xHat j))) -
            G.jointGamma t *ᵥ indError x (xHat i)) + w := by
  rw [indError_def, hxNext, jointStep_def, indPriorEst, G.actualJointControl_eq t x xHat,
    estJointControl]
  simp only [indError_def, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_neg]; abel

/-- Posterior estimation error recurrence `e_{t+1}^i = (I - K_{t+1}^i C_{t+1}^i) e_{t+1}^{i-} -
K_{t+1}^i v_{t+1}^i` upon incorporating observation `y_{t+1}^i` (eq. (8b)). -/
theorem indPostError_update_eq (tNext : Fin (G.horizon + 1)) (i : Fin N)
    (xNext xHatPrior : PlayerBlockIdx G.stateDim → ℝ)
    (K : Matrix (PlayerBlockIdx G.stateDim) (Fin (G.obsDim i)) ℝ)
    (v : Fin (G.obsDim i) → ℝ) :
    indError xNext (G.indPostEst tNext i xHatPrior K (G.agentObservation tNext i xNext v)) =
      (1 - K * G.indC tNext i) *ᵥ indError xNext xHatPrior - K *ᵥ v := by
  rw [indError_def, indPostEst, agentObservation_def, Matrix.sub_mulVec, Matrix.one_mulVec]
  simp only [indError_def, Matrix.mulVec_sub, Matrix.mulVec_add, ← Matrix.mulVec_mulVec]; abel

/-! ### 3. Augmented joint error and covariance propagation (eqs. (9a)–(9d)) -/

/-- Augmented block-diagonal state-feedback matrix
`𝒜_t = blockdiag(A_t - B_t Γ_t, ..., A_t - B_t Γ_t)` (eq. (9)). -/
def augA (t : Fin G.horizon) :
    Matrix (Fin N × PlayerBlockIdx G.stateDim) (Fin N × PlayerBlockIdx G.stateDim) ℝ :=
  Matrix.of fun p q ↦
    if p.1 = q.1 then (G.jointA t - G.jointB t * G.jointGamma t) p.2 q.2 else 0

/-- Entrywise expansion of `LQGame.augA`. -/
@[simp] theorem augA_apply (t : Fin G.horizon) (p q : Fin N × PlayerBlockIdx G.stateDim) :
    G.augA t p q =
      if p.1 = q.1 then (G.jointA t - G.jointB t * G.jointGamma t) p.2 q.2 else 0 := rfl

/-- Augmented control-coupling matrix `ℬ_t` whose `(i, j)` block is `B_t E^j Γ_t` for every
`i, j ∈ Fin N` (eq. (9)). -/
def augB (t : Fin G.horizon) :
    Matrix (Fin N × PlayerBlockIdx G.stateDim) (Fin N × PlayerBlockIdx G.stateDim) ℝ :=
  Matrix.of fun p q ↦
    (G.jointB t * controlBlockSelector G.ctrlDim q.1 * G.jointGamma t) p.2 q.2

/-- Entrywise expansion of `LQGame.augB`. -/
@[simp] theorem augB_apply (t : Fin G.horizon) (p q : Fin N × PlayerBlockIdx G.stateDim) :
    G.augB t p q =
      (G.jointB t * controlBlockSelector G.ctrlDim q.1 * G.jointGamma t) p.2 q.2 := rfl

/-- Augmented block-diagonal gain-observation matrix
`𝒦_t = blockdiag(K_t^1 C_t^1, ..., K_t^N C_t^N)` (eq. (9)). -/
def augKC (t : Fin (G.horizon + 1))
    (K : ∀ i : Fin N, Matrix (PlayerBlockIdx G.stateDim) (Fin (G.obsDim i)) ℝ) :
    Matrix (Fin N × PlayerBlockIdx G.stateDim) (Fin N × PlayerBlockIdx G.stateDim) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then (K p.1 * G.indC t p.1) p.2 q.2 else 0

/-- Entrywise expansion of `LQGame.augKC`. -/
@[simp] theorem augKC_apply (t : Fin (G.horizon + 1))
    (K : ∀ i : Fin N, Matrix (PlayerBlockIdx G.stateDim) (Fin (G.obsDim i)) ℝ)
    (p q : Fin N × PlayerBlockIdx G.stateDim) :
    G.augKC t K p q = if p.1 = q.1 then (K p.1 * G.indC t p.1) p.2 q.2 else 0 := rfl

/-- Augmented block-diagonal observer gain matrix `𝕂_t = blockdiag(K_t^1, ..., K_t^N)`
(eq. (9)). -/
def augK (_t : Fin (G.horizon + 1))
    (K : ∀ i : Fin N, Matrix (PlayerBlockIdx G.stateDim) (Fin (G.obsDim i)) ℝ) :
    Matrix (Fin N × PlayerBlockIdx G.stateDim) (PlayerBlockIdx G.obsDim) ℝ :=
  Matrix.of fun p q ↦ if h : p.1 = q.1 then K p.1 p.2 (h ▸ q.2) else 0

/-- Entrywise expansion of `LQGame.augK`. -/
@[simp] theorem augK_apply (t : Fin (G.horizon + 1))
    (K : ∀ i : Fin N, Matrix (PlayerBlockIdx G.stateDim) (Fin (G.obsDim i)) ℝ)
    (p : Fin N × PlayerBlockIdx G.stateDim) (q : PlayerBlockIdx G.obsDim) :
    G.augK t K p q = if h : p.1 = q.1 then K p.1 p.2 (h ▸ q.2) else 0 := rfl

end LQGame

/-- Replicated process noise vector `(1_N ⊗ I_n) w_t` lifting `w_t ∈ ℝ^n` identically across all
`N` agents' estimation error blocks. -/
def repNoiseVec (N : ℕ) {d : Fin N → ℕ} (w : PlayerBlockIdx d → ℝ) :
    Fin N × PlayerBlockIdx d → ℝ := fun p ↦ w p.2

/-- Entrywise expansion of `repNoiseVec`. -/
@[simp] theorem repNoiseVec_apply (N : ℕ) {d : Fin N → ℕ} (w : PlayerBlockIdx d → ℝ)
    (i : Fin N) (r : PlayerBlockIdx d) : repNoiseVec N w (i, r) = w r := rfl

/-- Replicated process noise covariance `(1_N 1_N^⊤) ⊗ W_t` on the `N`-fold stacked state space
`Fin N × PlayerBlockIdx d`. -/
def repNoiseCov (N : ℕ) {d : Fin N → ℕ}
    (W : Matrix (PlayerBlockIdx d) (PlayerBlockIdx d) ℝ) :
    Matrix (Fin N × PlayerBlockIdx d) (Fin N × PlayerBlockIdx d) ℝ := Matrix.of fun p q ↦ W p.2 q.2

/-- Entrywise expansion of `repNoiseCov`. -/
@[simp] theorem repNoiseCov_apply (N : ℕ) {d : Fin N → ℕ}
    (W : Matrix (PlayerBlockIdx d) (PlayerBlockIdx d) ℝ)
    (p q : Fin N × PlayerBlockIdx d) : repNoiseCov N W p q = W p.2 q.2 := rfl

/-- Replicated process noise covariance `(1_N 1_N^⊤) ⊗ W` preserves positive semidefiniteness. -/
theorem repNoiseCov_posSemidef (N : ℕ) {d : Fin N → ℕ}
    {W : Matrix (PlayerBlockIdx d) (PlayerBlockIdx d) ℝ} (hW : W.PosSemidef) :
    (repNoiseCov N W).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun z ↦ ?_⟩
  · ext p q; simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hW.1.eq p.2) q.2
  · let y : PlayerBlockIdx d → ℝ := fun r ↦ ∑ i : Fin N, z (i, r)
    have hquad : z ⬝ᵥ (repNoiseCov N W *ᵥ z) = y ⬝ᵥ (W *ᵥ y) := by
      simp only [y, dotProduct, Matrix.mulVec, repNoiseCov_apply, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp_rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
    simpa [hquad] using (Matrix.posSemidef_iff_dotProduct_mulVec.1 hW).2 y

private lemma sum_prod_fst_ite {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (i : ι) (f : ι × κ → ℝ) :
    (∑ p : ι × κ, if i = p.1 then f p else 0) = ∑ c : κ, f (i, c) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
    fun j _ hji ↦ Finset.sum_eq_zero fun c _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hji]
  simp

namespace LQGame

variable {N : ℕ} (G : LQGame N)

/-- Joint prior estimation error update `e_{t+1}^- = (𝒜_t + ℬ_t) e_t + (1_N ⊗ I_n) w_t`
(eq. (9a)). -/
theorem jointPriorError_update_eq (t : Fin G.horizon)
    (x : PlayerBlockIdx G.stateDim → ℝ) (xHat : Fin N → PlayerBlockIdx G.stateDim → ℝ)
    (w : PlayerBlockIdx G.stateDim → ℝ) (xNext : PlayerBlockIdx G.stateDim → ℝ)
    (hxNext : xNext = G.jointStep t x (concatBlocks (fun j ↦ G.agentControl t j (xHat j))) w) :
    jointError xNext (fun i ↦ G.indPriorEst t (xHat i)) =
      (G.augA t + G.augB t) *ᵥ jointError x xHat + repNoiseVec N w := by
  ext ⟨i, r⟩
  simp only [jointError_apply, Pi.add_apply, repNoiseVec_apply, Matrix.add_mulVec]
  rw [G.indPriorError_update_eq t i x xHat w xNext hxNext]
  have hA : (G.augA t *ᵥ jointError x xHat) (i, r) =
      ((G.jointA t - G.jointB t * G.jointGamma t) *ᵥ indError x (xHat i)) r := by
    simp only [Matrix.mulVec, dotProduct, augA_apply, ite_mul, zero_mul]
    rw [sum_prod_fst_ite]; simp
  have hB : (G.augB t *ᵥ jointError x xHat) (i, r) =
      ∑ j : Fin N, ((G.jointB t * controlBlockSelector G.ctrlDim j * G.jointGamma t) *ᵥ
        indError x (xHat j)) r := by
    simp only [Matrix.mulVec, dotProduct, augB_apply, jointError_apply, Fintype.sum_prod_type]
  rw [hA, hB, Matrix.mulVec_sub, Matrix.mulVec_sum]
  simp only [Matrix.sub_mulVec, Pi.add_apply, Pi.sub_apply, Finset.sum_apply,
    ← Matrix.mulVec_mulVec]; abel

/-- Joint posterior estimation error update
`e_{t+1} = (I_{Nn} - 𝒦_{t+1}) e_{t+1}^- - 𝕂_{t+1} v_{t+1}` (eq. (9b)). -/
theorem jointPostError_update_eq (tNext : Fin (G.horizon + 1))
    (xNext : PlayerBlockIdx G.stateDim → ℝ) (xHatPrior : Fin N → PlayerBlockIdx G.stateDim → ℝ)
    (K : ∀ i : Fin N, Matrix (PlayerBlockIdx G.stateDim) (Fin (G.obsDim i)) ℝ)
    (v : ∀ i : Fin N, Fin (G.obsDim i) → ℝ) :
    jointError xNext
        (fun i ↦
          G.indPostEst tNext i (xHatPrior i) (K i) (G.agentObservation tNext i xNext (v i))) =
      (1 - G.augKC tNext K) *ᵥ jointError xNext xHatPrior - G.augK tNext K *ᵥ concatBlocks v := by
  ext ⟨i, r⟩
  simp only [jointError_apply, Pi.sub_apply, Matrix.sub_mulVec, Matrix.one_mulVec]
  rw [G.indPostError_update_eq tNext i xNext (xHatPrior i) (K i) (v i)]
  have hKC : (G.augKC tNext K *ᵥ jointError xNext xHatPrior) (i, r) =
      ((K i * G.indC tNext i) *ᵥ indError xNext (xHatPrior i)) r := by
    simp only [Matrix.mulVec, dotProduct, augKC_apply, ite_mul, zero_mul]
    rw [sum_prod_fst_ite]; simp
  have hK : (G.augK tNext K *ᵥ concatBlocks v) (i, r) = (K i *ᵥ v i) r := by
    simp only [Matrix.mulVec, dotProduct, augK_apply, concatBlocks_apply, Fintype.sum_sigma]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      fun j _ hji ↦ Finset.sum_eq_zero fun c _ ↦ by simp [Ne.symm hji]]; simp
  rw [hKC, hK, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.sub_apply]

/-- One-step prior joint estimation error covariance update
`Σ_{t+1}^- = (𝒜_t + ℬ_t) Σ_t (𝒜_t + ℬ_t)ᵀ + (1_N 1_Nᵀ) ⊗ W_t` (eq. (9c)). -/
def jointPriorCovUpdate (t : Fin G.horizon)
    (cov : Matrix (Fin N × PlayerBlockIdx G.stateDim) (Fin N × PlayerBlockIdx G.stateDim) ℝ) :
    Matrix (Fin N × PlayerBlockIdx G.stateDim) (Fin N × PlayerBlockIdx G.stateDim) ℝ :=
  (G.augA t + G.augB t) * cov * (G.augA t + G.augB t)ᵀ + repNoiseCov N (G.jointW t)

/-- One-step posterior joint estimation error covariance update
`Σ_{t+1} = (I_{Nn} - 𝒦_{t+1}) Σ_{t+1}^- (I_{Nn} - 𝒦_{t+1})ᵀ + 𝕂_{t+1} V_{t+1} 𝕂_{t+1}ᵀ`
(eq. (9d)). -/
def jointPostCovUpdate (t : Fin (G.horizon + 1))
    (K : ∀ i : Fin N, Matrix (PlayerBlockIdx G.stateDim) (Fin (G.obsDim i)) ℝ)
    (priorCov : Matrix (Fin N × PlayerBlockIdx G.stateDim) (Fin N × PlayerBlockIdx G.stateDim) ℝ) :
    Matrix (Fin N × PlayerBlockIdx G.stateDim) (Fin N × PlayerBlockIdx G.stateDim) ℝ :=
  (1 - G.augKC t K) * priorCov * (1 - G.augKC t K)ᵀ + G.augK t K * G.jointV t * (G.augK t K)ᵀ

/-- Positive semidefiniteness preservation for the prior covariance update (eq. (9c)). -/
theorem jointPriorCovUpdate_posSemidef (t : Fin G.horizon)
    {cov : Matrix (Fin N × PlayerBlockIdx G.stateDim) (Fin N × PlayerBlockIdx G.stateDim) ℝ}
    (hcov : cov.PosSemidef) : (G.jointPriorCovUpdate t cov).PosSemidef := by
  rw [jointPriorCovUpdate, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (hcov.mul_mul_conjTranspose_same (G.augA t + G.augB t)).add
    (repNoiseCov_posSemidef N (G.jointW_posSemidef t))

/-- Positive semidefiniteness preservation for the posterior covariance update (eq. (9d)). -/
theorem jointPostCovUpdate_posSemidef (t : Fin (G.horizon + 1))
    (K : ∀ i : Fin N, Matrix (PlayerBlockIdx G.stateDim) (Fin (G.obsDim i)) ℝ)
    {priorCov : Matrix (Fin N × PlayerBlockIdx G.stateDim) (Fin N × PlayerBlockIdx G.stateDim) ℝ}
    (hcov : priorCov.PosSemidef) : (G.jointPostCovUpdate t K priorCov).PosSemidef := by
  rw [jointPostCovUpdate, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (hcov.mul_mul_conjTranspose_same (1 - G.augKC t K)).add
    ((G.jointV_posSemidef t).mul_mul_conjTranspose_same (G.augK t K))

end LQGame

/-! ### 4. Joseph covariance extraction and optimal Kalman gain (eqs. (10a)–(11)) -/

/-- Block selector matrix `F^i = [0, ..., 0, I_n, 0, ..., 0]` extracting agent `i`'s individual
estimation error block `e_t^i = F^i e_t` from the stacked joint error vector (eq. (10a)). -/
def agentErrorSelector {N : ℕ} (d : Fin N → ℕ) (i : Fin N) :
    Matrix (PlayerBlockIdx d) (Fin N × PlayerBlockIdx d) ℝ :=
  Matrix.of fun r p ↦ if p = (i, r) then 1 else 0

/-- Entrywise expansion of `agentErrorSelector`. -/
@[simp] theorem agentErrorSelector_apply {N : ℕ} (d : Fin N → ℕ) (i : Fin N)
    (r : PlayerBlockIdx d) (p : Fin N × PlayerBlockIdx d) :
    agentErrorSelector d i r p = if p = (i, r) then 1 else 0 := rfl

/-- Applying `agentErrorSelector d i` to `jointError x xHat` recovers agent `i`'s individual
estimation error `indError x (xHat i)`. -/
@[simp] theorem agentErrorSelector_mulVec_jointError {N : ℕ} {d : Fin N → ℕ} (i : Fin N)
    (x : PlayerBlockIdx d → ℝ) (xHat : Fin N → PlayerBlockIdx d → ℝ) :
    agentErrorSelector d i *ᵥ jointError x xHat = indError x (xHat i) := by
  ext r; simp [Matrix.mulVec, dotProduct]

/-- Congruence by `agentErrorSelector d i` extracts the `(i, i)` diagonal block of a joint
matrix `M`. -/
@[simp] theorem agentErrorSelector_mul_mul_transpose_apply {N : ℕ} (d : Fin N → ℕ) (i : Fin N)
    (M : Matrix (Fin N × PlayerBlockIdx d) (Fin N × PlayerBlockIdx d) ℝ)
    (r c : PlayerBlockIdx d) :
    (agentErrorSelector d i * M * (agentErrorSelector d i)ᵀ) r c = M (i, r) (i, c) := by
  simp [Matrix.mul_apply, Matrix.transpose_apply]

/-- Agent `i`'s individual prior estimation error covariance `Σ_t^{i-} = F^i Σ_t^- F^{i⊤}`
extracted from the joint prior covariance `Σ_t^-` (eq. (10a)). -/
def indPriorCov {N : ℕ} {d : Fin N → ℕ} (i : Fin N)
    (priorCov : Matrix (Fin N × PlayerBlockIdx d) (Fin N × PlayerBlockIdx d) ℝ) :
    Matrix (PlayerBlockIdx d) (PlayerBlockIdx d) ℝ :=
  agentErrorSelector d i * priorCov * (agentErrorSelector d i)ᵀ

/-- Entrywise expansion of `indPriorCov`. -/
@[simp] theorem indPriorCov_apply {N : ℕ} {d : Fin N → ℕ} (i : Fin N)
    (priorCov : Matrix (Fin N × PlayerBlockIdx d) (Fin N × PlayerBlockIdx d) ℝ)
    (r c : PlayerBlockIdx d) :
    indPriorCov i priorCov r c = priorCov (i, r) (i, c) :=
  agentErrorSelector_mul_mul_transpose_apply d i priorCov r c

/-- Individual prior covariance extraction preserves positive semidefiniteness. -/
theorem indPriorCov_posSemidef {N : ℕ} {d : Fin N → ℕ} (i : Fin N)
    {priorCov : Matrix (Fin N × PlayerBlockIdx d) (Fin N × PlayerBlockIdx d) ℝ}
    (hcov : priorCov.PosSemidef) : (indPriorCov i priorCov).PosSemidef := by
  rw [indPriorCov, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hcov.mul_mul_conjTranspose_same (agentErrorSelector d i)

/-- Joseph-form posterior estimation error covariance
`Σ^+ = (I - K C) Σ^- (I - K C)ᵀ + K V Kᵀ` (eq. (10b)). -/
def indPostCovJoseph {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (C : Matrix p n ℝ) (V : Matrix p p ℝ) (priorCov : Matrix n n ℝ) (K : Matrix n p ℝ) :
    Matrix n n ℝ := (1 - K * C) * priorCov * (1 - K * C)ᵀ + K * V * Kᵀ

namespace LQGame

variable {N : ℕ} (G : LQGame N)

/-- Because `𝒦_{t+1}` and `𝕂_{t+1}` are block diagonal, extracting agent `i`'s posterior
covariance `F^i Σ_{t+1} F^{i⊤}` yields the local Joseph covariance update (eq. (10b)). -/
theorem extract_jointPostCov_eq_joseph (tNext : Fin (G.horizon + 1)) (i : Fin N)
    (K : ∀ j : Fin N, Matrix (PlayerBlockIdx G.stateDim) (Fin (G.obsDim j)) ℝ)
    (priorCov : Matrix (Fin N × PlayerBlockIdx G.stateDim) (Fin N × PlayerBlockIdx G.stateDim) ℝ) :
    agentErrorSelector G.stateDim i *
        G.jointPostCovUpdate tNext K priorCov * (agentErrorSelector G.stateDim i)ᵀ =
      indPostCovJoseph (G.indC tNext i) (G.indV tNext i) (indPriorCov i priorCov) (K i) := by
  ext r c
  rw [agentErrorSelector_mul_mul_transpose_apply, jointPostCovUpdate, indPostCovJoseph]
  simp only [Matrix.add_apply]
  congr 1
  · simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.transpose_apply,
      augKC_apply, indPriorCov_apply, Fintype.sum_prod_type, Prod.mk.injEq]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      fun j _ hji ↦ Finset.sum_eq_zero fun s _ ↦ by simp [hji.symm]]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      fun j _ hji ↦ Finset.sum_eq_zero fun s' _ ↦ by simp [hji.symm]]; simp
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, augK_apply, jointV_apply,
      Fintype.sum_sigma]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      fun j _ hji ↦ Finset.sum_eq_zero fun a _ ↦ by simp [Ne.symm hji]]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      fun j _ hji ↦ Finset.sum_eq_zero fun b _ ↦ by simp [Ne.symm hji]]; simp

end LQGame

/-- Stepwise optimal unconstrained Kalman estimation gain
`K^\star = \Sigma^- C^\top (C \Sigma^- C^\top + V)^{-1}` minimizing the trace of the Joseph-form
posterior covariance (eq. (11)), reusing `ProbabilityTheory.kalmanFilterGain`. -/
noncomputable abbrev optimalGain {n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (C : Matrix p n ℝ) (priorCov : Matrix n n ℝ) (V : Matrix p p ℝ) : Matrix n p ℝ :=
  ProbabilityTheory.kalmanFilterGain C V priorCov

/-- Definitional expansion of `optimalGain` in terms of `ProbabilityTheory.kalmanFilterGain`. -/
theorem optimalGain_def {n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (C : Matrix p n ℝ) (priorCov : Matrix n n ℝ) (V : Matrix p p ℝ) :
    optimalGain C priorCov V = ProbabilityTheory.kalmanFilterGain C V priorCov := rfl

/-- Normal equation `K^\star (C \Sigma^- C^\top + V) = \Sigma^- C^\top` satisfied by `optimalGain`
whenever the innovation covariance `C \Sigma^- C^\top + V` is positive definite (eq. (11)). -/
theorem optimalGain_mul_innovation {n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (C : Matrix p n ℝ) (priorCov : Matrix n n ℝ) (V : Matrix p p ℝ)
    (hS : (C * priorCov * Cᵀ + V).PosDef) :
    optimalGain C priorCov V * (C * priorCov * Cᵀ + V) = priorCov * Cᵀ :=
  ProbabilityTheory.kalmanFilterGain_mul_kalmanInnovCov C hS.isUnit

/-- Completing-the-square trace decomposition of `indPostCovJoseph` around
`K^\star = optimalGain C priorCov V` with innovation covariance `S = C \Sigma^- C^\top + V`. -/
theorem trace_indPostCovJoseph_eq_add_excess {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] (C : Matrix p n ℝ) (priorCov : Matrix n n ℝ)
    (V : Matrix p p ℝ) (hcov : priorCov.PosSemidef) (hV : V.PosSemidef)
    (hS : (C * priorCov * Cᵀ + V).PosDef) (K : Matrix n p ℝ) :
    (indPostCovJoseph C V priorCov K).trace =
      (indPostCovJoseph C V priorCov (optimalGain C priorCov V)).trace +
        ((K - optimalGain C priorCov V) * (C * priorCov * Cᵀ + V) *
          (K - optimalGain C priorCov V)ᵀ).trace := by
  have hcomp := ProbabilityTheory.joseph_completion_of_squares_of_isUnit C
    hcov.isHermitian.isSymm hV.isHermitian.isSymm hS.isUnit
  have hopt : indPostCovJoseph C V priorCov (optimalGain C priorCov V) =
      ProbabilityTheory.kalmanMeasUpdateCov C V priorCov := by
    simpa [indPostCovJoseph] using hcomp (optimalGain C priorCov V)
  rw [show indPostCovJoseph C V priorCov K = _ from hcomp K, ← hopt, Matrix.trace_add]; rfl

/-- Completing-the-square trace decomposition around `K^\star = optimalGain C priorCov V`,
expressing the excess trace as `\mathrm{tr}((K - K^\star) S (K - K^\star)^\top)` (eq. (11)). -/
theorem trace_indPostCovJoseph_eq_add_frobenius_sq {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] (C : Matrix p n ℝ) (priorCov : Matrix n n ℝ)
    (V : Matrix p p ℝ) (hcov : priorCov.PosSemidef) (hV : V.PosSemidef)
    (hS : (C * priorCov * Cᵀ + V).PosDef) (K : Matrix n p ℝ) :
    (indPostCovJoseph C V priorCov K).trace =
      (indPostCovJoseph C V priorCov (optimalGain C priorCov V)).trace +
        ((K - optimalGain C priorCov V) * (C * priorCov * Cᵀ + V) *
          (K - optimalGain C priorCov V)ᵀ).trace :=
  trace_indPostCovJoseph_eq_add_excess C priorCov V hcov hV hS K

/-- Completing-the-square trace decomposition when `V` is strictly positive definite, derived
directly from `ProbabilityTheory.joseph_completion_of_squares` and
`ProbabilityTheory.kalmanMeasUpdateCov_eq_joseph`. -/
theorem trace_indPostCovJoseph_eq_add_excess_of_posDef {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] (C : Matrix p n ℝ) (priorCov : Matrix n n ℝ)
    (V : Matrix p p ℝ) (hcov : priorCov.PosSemidef) (hV : V.PosDef) (K : Matrix n p ℝ) :
    (indPostCovJoseph C V priorCov K).trace =
      (indPostCovJoseph C V priorCov (optimalGain C priorCov V)).trace +
        ((K - optimalGain C priorCov V) * ProbabilityTheory.kalmanInnovCov C V priorCov *
          (K - optimalGain C priorCov V)ᵀ).trace := by
  rw [show indPostCovJoseph C V priorCov K = _ from
    ProbabilityTheory.joseph_completion_of_squares C hcov hV K,
    ProbabilityTheory.kalmanMeasUpdateCov_eq_joseph C hcov hV, Matrix.trace_add]; rfl

/-- Global trace optimality of the stepwise Kalman gain `optimalGain C priorCov V` over all
linear estimation gains `K` (eq. (11)). -/
theorem optimalGain_minimizes_trace {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] (C : Matrix p n ℝ) (priorCov : Matrix n n ℝ)
    (V : Matrix p p ℝ) (hcov : priorCov.PosSemidef) (hV : V.PosSemidef)
    (hS : (C * priorCov * Cᵀ + V).PosDef) (K : Matrix n p ℝ) :
    (indPostCovJoseph C V priorCov (optimalGain C priorCov V)).trace ≤
      (indPostCovJoseph C V priorCov K).trace := by
  rw [trace_indPostCovJoseph_eq_add_excess C priorCov V hcov hV hS K]
  refine le_add_of_nonneg_right ?_
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (hS.posSemidef.mul_mul_conjTranspose_same (K - optimalGain C priorCov V)).trace_nonneg

/-- Uniqueness of the trace-minimizing Kalman gain `optimalGain C priorCov V` whenever
`C \Sigma^- C^\top + V` is positive definite (eq. (11)). -/
theorem optimalGain_unique_trace_minimizer {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] (C : Matrix p n ℝ) (priorCov : Matrix n n ℝ)
    (V : Matrix p p ℝ) (hcov : priorCov.PosSemidef) (hV : V.PosSemidef)
    (hS : (C * priorCov * Cᵀ + V).PosDef) (K : Matrix n p ℝ) :
    (indPostCovJoseph C V priorCov K).trace =
      (indPostCovJoseph C V priorCov (optimalGain C priorCov V)).trace ↔
        K = optimalGain C priorCov V := by
  set S : Matrix p p ℝ := C * priorCov * Cᵀ + V
  set D : Matrix n p ℝ := K - optimalGain C priorCov V
  refine ⟨fun htr ↦ ?_, fun hK ↦ by rw [hK]⟩
  have hPSD : (D * S * Dᵀ).PosSemidef :=
    Matrix.conjTranspose_eq_transpose_of_trivial (A := D) ▸
      hS.posSemidef.mul_mul_conjTranspose_same D
  have hmat0 : D * S * Dᵀ = 0 := hPSD.trace_eq_zero_iff.mp
    (by linarith [trace_indPostCovJoseph_eq_add_excess C priorCov V hcov hV hS K])
  refine sub_eq_zero.mp (Matrix.ext fun i j ↦ ?_)
  by_contra hij
  have hdiag : (D * S * Dᵀ) i i = (fun k ↦ D i k) ⬝ᵥ (S *ᵥ fun k ↦ D i k) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
      Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]; simp only [mul_comm, mul_left_comm,
        mul_assoc]
  rw [hmat0, Matrix.zero_apply] at hdiag
  linarith [show 0 < (fun k ↦ D i k) ⬝ᵥ (S *ᵥ fun k ↦ D i k) from by
    simpa only [star_trivial] using hS.dotProduct_mulVec_pos (fun h ↦ hij (congrFun h j))]

/-- Directional derivative of the Joseph posterior covariance trace at `K` along `H`:
`\frac{d}{dt}\big|_{t=0} \mathrm{tr}(\Sigma^+(K + t H)) =
2\,\mathrm{tr}((K (C \Sigma^- C^\top + V) - \Sigma^- C^\top) H^\top)` (eq. (11)). -/
theorem hasDerivAt_trace_indPostCovJoseph {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (C : Matrix p n ℝ) (priorCov : Matrix n n ℝ) (V : Matrix p p ℝ)
    (hcov : priorCov.IsSymm) (hV : V.IsSymm) (K H : Matrix n p ℝ) :
    HasDerivAt (fun t : ℝ ↦ (indPostCovJoseph C V priorCov (K + t • H)).trace)
      (2 * ((K * (C * priorCov * Cᵀ + V) - priorCov * Cᵀ) * Hᵀ).trace) 0 := by
  set S : Matrix p p ℝ := C * priorCov * Cᵀ + V
  have hST : Sᵀ = S := by
    simp only [S, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
      hcov.eq, hV.eq, Matrix.mul_assoc]
  have hexpand : ∀ L : Matrix n p ℝ, indPostCovJoseph C V priorCov L =
      priorCov - L * (C * priorCov) - (priorCov * Cᵀ) * Lᵀ + L * S * Lᵀ := fun L ↦ by
    rw [indPostCovJoseph, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_one,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
    simp only [S, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]; abel
  have htr1 : (H * S * Kᵀ).trace = (K * S * Hᵀ).trace := by
    rw [← Matrix.trace_transpose]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
      hST, Matrix.mul_assoc]
  have htr2 : (H * (C * priorCov)).trace = ((priorCov * Cᵀ) * Hᵀ).trace := by
    rw [← Matrix.trace_transpose]; simp only [Matrix.transpose_mul, hcov.eq, Matrix.mul_assoc]
  set c₀ : ℝ := (indPostCovJoseph C V priorCov K).trace
  set c₁ : ℝ := 2 * ((K * S - priorCov * Cᵀ) * Hᵀ).trace
  set c₂ : ℝ := (H * S * Hᵀ).trace
  rw [show (fun t : ℝ ↦ (indPostCovJoseph C V priorCov (K + t • H)).trace) =
      fun t : ℝ ↦ c₀ + t * c₁ + t * t * c₂ from funext fun t ↦ by
    have hm : indPostCovJoseph C V priorCov (K + t • H) = indPostCovJoseph C V priorCov K +
        t • (H * S * Kᵀ + K * S * Hᵀ - H * (C * priorCov) - (priorCov * Cᵀ) * Hᵀ) +
        (t * t) • (H * S * Hᵀ) := by
      rw [hexpand (K + t • H), hexpand K, Matrix.transpose_add, Matrix.transpose_smul]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        smul_add, smul_sub, smul_smul]; abel
    rw [hm, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul]
    simp only [c₀, c₁, c₂, Matrix.trace_add, Matrix.trace_sub, Matrix.sub_mul, htr1, htr2]; ring]
  convert ((hasDerivAt_const (0 : ℝ) c₀).add ((hasDerivAt_id (0 : ℝ)).mul_const c₁)).add
    (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).mul_const c₂) using 1 <;>
    first | (ext t; simp) | simp

/-- First-order stationarity characterization of the unconstrained Kalman gain: all directional
derivatives of `K ↦ \mathrm{tr}(\Sigma^+(K))` vanish at `K` if and only if
`K = optimalGain C priorCov V` (eq. (11)). -/
theorem deriv_trace_indPostCovJoseph_eq_zero_iff {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] (C : Matrix p n ℝ) (priorCov : Matrix n n ℝ)
    (V : Matrix p p ℝ) (hcov : priorCov.PosSemidef) (hV : V.PosSemidef)
    (hS : (C * priorCov * Cᵀ + V).PosDef) (K : Matrix n p ℝ) :
    (∀ H, deriv (fun t : ℝ ↦ (indPostCovJoseph C V priorCov (K + t • H)).trace) 0 = 0) ↔
      K = optimalGain C priorCov V := by
  simp_rw [fun H ↦ (hasDerivAt_trace_indPostCovJoseph C priorCov V
    hcov.isHermitian.isSymm hV.isHermitian.isSymm K H).deriv]
  set S : Matrix p p ℝ := C * priorCov * Cᵀ + V
  refine ⟨fun hzero ↦ ?_, fun hK H ↦ ?_⟩
  · set R : Matrix n p ℝ := K * S - priorCov * Cᵀ
    have hsum : ∑ i : n, ∑ j : p, R i j * R i j = 0 := by
      simpa [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply] using
        (by linarith [hzero R] : (R * Rᵀ).trace = 0)
    have hR0 : R = 0 := Matrix.ext fun i j ↦ mul_self_eq_zero.1 <| congrFun
      ((Fintype.sum_eq_zero_iff_of_nonneg fun _ ↦ mul_self_nonneg _).1 <| congrFun
        ((Fintype.sum_eq_zero_iff_of_nonneg fun _ ↦
          Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _).1 hsum) i) j
    have hdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).1 hS.isUnit
    rw [← Matrix.mul_one K, ← Matrix.mul_nonsing_inv S hdet, ← Matrix.mul_assoc,
      sub_eq_zero.1 hR0]; rfl
  · subst hK; rw [optimalGain_mul_innovation C priorCov V hS, sub_self, Matrix.zero_mul,
      Matrix.trace_zero, mul_zero]

namespace LQGame

variable {N : ℕ} (G : LQGame N)

/-- Trace optimality of agent `i`'s individual Kalman gain in an `LQGame` (eq. (11)). -/
theorem optimalIndGain_minimizes_trace (tNext : Fin (G.horizon + 1)) (i : Fin N)
    {priorCov : Matrix (Fin N × PlayerBlockIdx G.stateDim) (Fin N × PlayerBlockIdx G.stateDim) ℝ}
    (hcov : priorCov.PosSemidef)
    (hS : (G.indC tNext i * indPriorCov i priorCov * (G.indC tNext i)ᵀ + G.indV tNext i).PosDef)
    (K : Matrix (PlayerBlockIdx G.stateDim) (Fin (G.obsDim i)) ℝ) :
    (indPostCovJoseph (G.indC tNext i) (G.indV tNext i) (indPriorCov i priorCov)
        (optimalGain (G.indC tNext i) (indPriorCov i priorCov) (G.indV tNext i))).trace ≤
      (indPostCovJoseph (G.indC tNext i) (G.indV tNext i) (indPriorCov i priorCov) K).trace :=
  optimalGain_minimizes_trace (G.indC tNext i) (indPriorCov i priorCov) (G.indV tNext i)
    (indPriorCov_posSemidef i hcov) (G.indV_posSemidef tNext i) hS K

/-- Uniqueness of agent `i`'s trace-minimizing individual Kalman gain in an `LQGame` (eq. (11)). -/
theorem optimalIndGain_unique_trace_minimizer (tNext : Fin (G.horizon + 1)) (i : Fin N)
    {priorCov : Matrix (Fin N × PlayerBlockIdx G.stateDim) (Fin N × PlayerBlockIdx G.stateDim) ℝ}
    (hcov : priorCov.PosSemidef)
    (hS : (G.indC tNext i * indPriorCov i priorCov * (G.indC tNext i)ᵀ + G.indV tNext i).PosDef)
    (K : Matrix (PlayerBlockIdx G.stateDim) (Fin (G.obsDim i)) ℝ) :
    (indPostCovJoseph (G.indC tNext i) (G.indV tNext i) (indPriorCov i priorCov) K).trace =
      (indPostCovJoseph (G.indC tNext i) (G.indV tNext i) (indPriorCov i priorCov)
        (optimalGain (G.indC tNext i) (indPriorCov i priorCov) (G.indV tNext i))).trace ↔
      K = optimalGain (G.indC tNext i) (indPriorCov i priorCov) (G.indV tNext i) :=
  optimalGain_unique_trace_minimizer (G.indC tNext i) (indPriorCov i priorCov) (G.indV tNext i)
    (indPriorCov_posSemidef i hcov) (G.indV_posSemidef tNext i) hS K

end LQGame

/-! ### 5. Section III.A/B source-typo counterexamples -/

/-- Section IV counterexample (`N = 3`, `n = 12`): `jointErrorDim 3 12 = 36 ≠ 12 ^ 2 = 144`
(eqs. (9b), (9d) source typo `I_{n^2}` vs. `I_{Nn}`). -/
theorem jointErrorDim_ne_sq_witness : jointErrorDim 3 12 ≠ 12 ^ 2 := by decide

/-- Counterexample (`n = p = 2`): omitting `ᵀ` in `Σ^- C (C Σ^- Cᵀ + V)⁻¹` (eq. (11) typo)
yields strictly suboptimal posterior covariance trace (`3 > 3 / 2`). -/
theorem untransposed_kalmanGain_not_trace_optimal :
    let C : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let priorCov : Matrix (Fin 2) (Fin 2) ℝ := 1
    let V : Matrix (Fin 2) (Fin 2) ℝ := 1
    (C * priorCov * Cᵀ + V).PosDef ∧
      (indPostCovJoseph C V priorCov (optimalGain C priorCov V)).trace <
        (indPostCovJoseph C V priorCov (priorCov * C * (C * priorCov * Cᵀ + V)⁻¹)).trace := by
  intro C priorCov V
  have hS_eq : C * priorCov * Cᵀ + V = Matrix.diagonal ![2, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp only [C, priorCov, V, Matrix.add_apply,
      Matrix.mul_apply, Matrix.one_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      Fin.sum_univ_two, Fin.isValue, Matrix.of_apply] <;> norm_num
  have hS_inv : (C * priorCov * Cᵀ + V)⁻¹ = Matrix.diagonal ![(1 / 2 : ℝ), 1] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hS_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply,
      Matrix.diagonal_apply, Matrix.one_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
  refine ⟨by rw [hS_eq]; exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num, ?_⟩
  rw [optimalGain, ProbabilityTheory.kalmanFilterGain_def, hS_inv]
  simp only [indPostCovJoseph, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
    Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply,
    Matrix.transpose_apply, Matrix.diagonal_apply, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, C, priorCov, V]; norm_num

end Papers.arxiv_2603_17202
