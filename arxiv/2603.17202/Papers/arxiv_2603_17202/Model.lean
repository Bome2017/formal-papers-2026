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

public import PaperLib.Probability.LinearQuadraticGaussian.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.DotProduct

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Linear-Quadratic Gaussian Games with Individual Observations

Formalization of the discrete-time finite-horizon $N$-player linear-quadratic Gaussian (LQG) game
with individual observations, block-diagonal joint dynamics, quadratic stage and terminal costs,
distributed feedback Nash control laws, expected quadratic objectives, and the Gaussian noise model
from Section II of Qiu et al. (`arXiv:2603.17202v1`).

## Main declarations

* Index carriers and block operations: `PlayerBlockIdx`, `playerBlock`, `concatBlocks`,
  `jointDim`, `playerBlockFinEquiv`, `jointErrorDim`, `depBlockDiagonal`.
* System & game model: `LQGame`, `LQGame.jointA`, `LQGame.jointB`, `LQGame.jointW`,
  `LQGame.jointV`, `LQGame.jointGamma`, `LQGame.jointAlpha`, `LQGame.jointStep`,
  `LQGame.agentObservation`.
* Quadratic objectives: `LQGame.agentStageCost`, `LQGame.agentTerminalCost`,
  `LQGame.agentQuadraticCost`.
* Control & estimation error: `LQGame.agentControl`, `indError`, `jointError`.
* Expected quadratic objectives & Gaussian noise model: `LQGame.expectedAgentStageCost`,
  `LQGame.expectedAgentTerminalCost`, `LQGame.expectedAgentQuadraticCost`,
  `LQGame.expectedAgentStageCost_eq_trace_add`, `LQGame.expectedAgentTerminalCost_eq_trace_add`,
  `LQGame.expectedAgentQuadraticCost_eq_sum`, `LQGame.IsGaussianNoiseModel`,
  `LQGame.IsGaussianNoiseModel.isSecondOrder`.

## Source correspondence

Corresponds to `lqgg.tex` (`\label{sec:lqgg_ie}`):
`\label{eqn:lqgg_cost}`, `\label{eqn:lqgg_dyn}`, `\label{eqn:lqgg_initial_cond}`,
`\label{eqn:DTLQGG}`, `\label{eqn:ind_obs}`, and `\label{eqn:actual_single_ctrl}`.

## Source notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_17202

open scoped Matrix

/-! ### 1. Block-indexed joint spaces -/

/-- Canonical dependent index type `(i : Fin N) × Fin (d i)` for stacking `N` player vectors of
individual dimensions `d i`. -/
abbrev PlayerBlockIdx {N : ℕ} (d : Fin N → ℕ) :=
  (i : Fin N) × Fin (d i)

/-- Total dimension `∑ i, d i` of a block-indexed joint vector space. -/
def jointDim {N : ℕ} (d : Fin N → ℕ) : ℕ :=
  ∑ i : Fin N, d i

/-- Definitional expansion of `jointDim`. -/
theorem jointDim_def {N : ℕ} (d : Fin N → ℕ) :
    jointDim d = ∑ i : Fin N, d i :=
  rfl

/-- Canonical equivalence between `PlayerBlockIdx d` and `Fin (jointDim d)`. -/
noncomputable def playerBlockFinEquiv {N : ℕ} (d : Fin N → ℕ) :
    PlayerBlockIdx d ≃ Fin (jointDim d) :=
  (Fintype.equivFin (PlayerBlockIdx d)).trans
    (finCongr (Fintype.card_sigma.trans (by simp [jointDim])))

/-- Joint estimation error dimension `N * n` when `N` agents each estimate an `n`-dimensional
joint state. -/
def jointErrorDim (N n : ℕ) : ℕ :=
  N * n

/-- Definitional expansion of `jointErrorDim`. -/
theorem jointErrorDim_def (N n : ℕ) :
    jointErrorDim N n = N * n :=
  rfl

/-- Extract the `i`-th player's `d i`-dimensional block from a joint vector. -/
def playerBlock {N : ℕ} {d : Fin N → ℕ} (x : PlayerBlockIdx d → ℝ) (i : Fin N) :
    Fin (d i) → ℝ :=
  fun k ↦ x ⟨i, k⟩

/-- Definitional expansion of `playerBlock`. -/
theorem playerBlock_def {N : ℕ} {d : Fin N → ℕ} (x : PlayerBlockIdx d → ℝ) (i : Fin N) :
    playerBlock x i = fun k ↦ x ⟨i, k⟩ :=
  rfl

@[simp]
theorem playerBlock_apply {N : ℕ} {d : Fin N → ℕ} (x : PlayerBlockIdx d → ℝ)
    (i : Fin N) (k : Fin (d i)) :
    playerBlock x i k = x ⟨i, k⟩ :=
  rfl

/-- Concatenate `N` individual player vectors `(x i : Fin (d i) → ℝ)` into a joint vector. -/
def concatBlocks {N : ℕ} {d : Fin N → ℕ} (x : ∀ i : Fin N, Fin (d i) → ℝ) :
    PlayerBlockIdx d → ℝ :=
  fun p ↦ x p.1 p.2

/-- Definitional expansion of `concatBlocks`. -/
theorem concatBlocks_def {N : ℕ} {d : Fin N → ℕ} (x : ∀ i : Fin N, Fin (d i) → ℝ) :
    concatBlocks x = fun p ↦ x p.1 p.2 :=
  rfl

@[simp]
theorem concatBlocks_apply {N : ℕ} {d : Fin N → ℕ}
    (x : ∀ i : Fin N, Fin (d i) → ℝ) (i : Fin N) (k : Fin (d i)) :
    concatBlocks x ⟨i, k⟩ = x i k :=
  rfl

@[simp]
theorem playerBlock_concatBlocks {N : ℕ} {d : Fin N → ℕ}
    (x : ∀ i : Fin N, Fin (d i) → ℝ) (i : Fin N) :
    playerBlock (concatBlocks x) i = x i := by
  ext k
  rfl

@[simp]
theorem concatBlocks_playerBlock {N : ℕ} {d : Fin N → ℕ} (x : PlayerBlockIdx d → ℝ) :
    concatBlocks (playerBlock x) = x := by
  ext ⟨i, k⟩
  rfl

/-- Block-diagonal matrix `blockdiag(M_1, ..., M_N)` for dependent block dimensions
`d₁ i × d₂ i`. -/
def depBlockDiagonal {N : ℕ} {d₁ d₂ : Fin N → ℕ}
    (M : ∀ i : Fin N, Matrix (Fin (d₁ i)) (Fin (d₂ i)) ℝ) :
    Matrix (PlayerBlockIdx d₁) (PlayerBlockIdx d₂) ℝ :=
  Matrix.of fun p q ↦ if h : p.1 = q.1 then M p.1 p.2 (h ▸ q.2) else 0

/-- Definitional expansion of `depBlockDiagonal`. -/
theorem depBlockDiagonal_def {N : ℕ} {d₁ d₂ : Fin N → ℕ}
    (M : ∀ i : Fin N, Matrix (Fin (d₁ i)) (Fin (d₂ i)) ℝ) :
    depBlockDiagonal M =
      Matrix.of fun p q ↦ if h : p.1 = q.1 then M p.1 p.2 (h ▸ q.2) else 0 :=
  rfl

@[simp]
theorem depBlockDiagonal_apply {N : ℕ} {d₁ d₂ : Fin N → ℕ}
    (M : ∀ i : Fin N, Matrix (Fin (d₁ i)) (Fin (d₂ i)) ℝ)
    (p : PlayerBlockIdx d₁) (q : PlayerBlockIdx d₂) :
    depBlockDiagonal M p q = if h : p.1 = q.1 then M p.1 p.2 (h ▸ q.2) else 0 :=
  rfl

/-- Transpose of a dependent block-diagonal matrix is the dependent block-diagonal matrix of
transposes. -/
theorem depBlockDiagonal_transpose {N : ℕ} {d₁ d₂ : Fin N → ℕ}
    (M : ∀ i : Fin N, Matrix (Fin (d₁ i)) (Fin (d₂ i)) ℝ) :
    (depBlockDiagonal M)ᵀ = depBlockDiagonal (fun i ↦ (M i)ᵀ) := by
  ext ⟨i, r⟩ ⟨j, c⟩
  simp only [Matrix.transpose_apply, depBlockDiagonal_apply]
  split_ifs with h1 h2 h2
  · subst h1
    rfl
  · exact (h2 h1.symm).elim
  · exact (h1 h2.symm).elim
  · rfl

/-- Dependent block-diagonal matrix of symmetric PSD blocks is symmetric PSD. -/
theorem depBlockDiagonal_posSemidef {N : ℕ} {d : Fin N → ℕ}
    {M : ∀ i : Fin N, Matrix (Fin (d i)) (Fin (d i)) ℝ}
    (hM : ∀ i, (M i).PosSemidef) :
    (depBlockDiagonal M).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      depBlockDiagonal_transpose]
    congr 1
    funext i
    exact (hM i).1.eq
  · simp only [star_trivial]
    have hquad : x ⬝ᵥ (depBlockDiagonal M *ᵥ x) =
        ∑ k : Fin N, playerBlock x k ⬝ᵥ (M k *ᵥ playerBlock x k) := by
      simp only [dotProduct, Matrix.mulVec, depBlockDiagonal_apply, playerBlock_apply]
      have hinner : ∀ p : PlayerBlockIdx d,
          x p * ∑ q : PlayerBlockIdx d,
            (if h : p.1 = q.1 then M p.1 p.2 (h ▸ q.2) else 0) * x q =
            x p * ∑ c : Fin (d p.1), M p.1 p.2 c * x ⟨p.1, c⟩ := by
        intro ⟨k, r⟩
        congr 1
        rw [Fintype.sum_sigma, Finset.sum_eq_single k]
        · simp
        · intro j _ hjk
          exact Finset.sum_eq_zero fun c _ ↦ by simp [Ne.symm hjk]
        · intro hk
          exact (hk (Finset.mem_univ k)).elim
      simp_rw [hinner]
      rw [Fintype.sum_sigma]
    rw [hquad]
    exact Finset.sum_nonneg fun k _ ↦ by
      simpa using (Matrix.posSemidef_iff_dotProduct_mulVec.1 (hM k)).2 (playerBlock x k)

/-! ### 2. Discrete-time finite-horizon LQG game structure -/

/-- Discrete-time finite-horizon `N`-player linear-quadratic Gaussian game with individual
observations and deterministic feedback Nash control gains. -/
structure LQGame (N : ℕ) where
  /-- Time horizon `T` (stages `t : Fin T`, terminal time `T`). -/
  horizon : ℕ
  /-- Individual state dimension `n_i` of agent `i`. -/
  stateDim : Fin N → ℕ
  /-- Individual control dimension `m_i` of agent `i`. -/
  ctrlDim : Fin N → ℕ
  /-- Individual observation dimension `p_i` of agent `i`. -/
  obsDim : Fin N → ℕ
  /-- Individual state transition matrices `A_t^i ∈ ℝ^{n_i × n_i}`. -/
  indA : Fin horizon → ∀ i : Fin N, Matrix (Fin (stateDim i)) (Fin (stateDim i)) ℝ
  /-- Individual control input matrices `B_t^i ∈ ℝ^{n_i × m_i}`. -/
  indB : Fin horizon → ∀ i : Fin N, Matrix (Fin (stateDim i)) (Fin (ctrlDim i)) ℝ
  /-- Individual process noise covariances `W_t^i ∈ ℝ^{n_i × n_i}`. -/
  indW : Fin horizon → ∀ i : Fin N, Matrix (Fin (stateDim i)) (Fin (stateDim i)) ℝ
  /-- Positive semidefiniteness of `W_t^i`. -/
  indW_posSemidef : ∀ t i, (indW t i).PosSemidef
  /-- Prior mean `x̄_1` of the joint initial state. -/
  initMean : PlayerBlockIdx stateDim → ℝ
  /-- Prior covariance `Σ_{x,1}^-` of the joint initial state. -/
  initCov : Matrix (PlayerBlockIdx stateDim) (PlayerBlockIdx stateDim) ℝ
  /-- Positive semidefiniteness of `Σ_{x,1}^-`. -/
  initCov_posSemidef : initCov.PosSemidef
  /-- Quadratic state cost matrices `Q_t^i` for `t = 1, ..., T + 1`. -/
  stateCostMat : Fin (horizon + 1) → Fin N →
    Matrix (PlayerBlockIdx stateDim) (PlayerBlockIdx stateDim) ℝ
  /-- Linear state cost vectors `q_t^i` for `t = 1, ..., T + 1`. -/
  stateCostVec : Fin (horizon + 1) → Fin N → (PlayerBlockIdx stateDim → ℝ)
  /-- Quadratic control cost matrices `R_t^i` for `t = 1, ..., T`. -/
  ctrlCostMat : Fin horizon → Fin N →
    Matrix (PlayerBlockIdx ctrlDim) (PlayerBlockIdx ctrlDim) ℝ
  /-- Linear control cost vectors `r_t^i` for `t = 1, ..., T`. -/
  ctrlCostVec : Fin horizon → Fin N → (PlayerBlockIdx ctrlDim → ℝ)
  /-- Individual observation matrices `C_t^i ∈ ℝ^{p_i × n}` for `t = 1, ..., T + 1`. -/
  indC : Fin (horizon + 1) → ∀ i : Fin N,
    Matrix (Fin (obsDim i)) (PlayerBlockIdx stateDim) ℝ
  /-- Individual observation noise covariances `V_t^i ∈ ℝ^{p_i × p_i}`. -/
  indV : Fin (horizon + 1) → ∀ i : Fin N, Matrix (Fin (obsDim i)) (Fin (obsDim i)) ℝ
  /-- Positive semidefiniteness of `V_t^i`. -/
  indV_posSemidef : ∀ t i, (indV t i).PosSemidef
  /-- Deterministic feedback Nash proportional gains `Γ_t^i ∈ ℝ^{m_i × n}`. -/
  indGamma : Fin horizon → ∀ i : Fin N,
    Matrix (Fin (ctrlDim i)) (PlayerBlockIdx stateDim) ℝ
  /-- Deterministic feedback Nash affine offsets `α_t^i ∈ ℝ^{m_i}`. -/
  indAlpha : Fin horizon → ∀ i : Fin N, Fin (ctrlDim i) → ℝ

namespace LQGame

variable {N : ℕ} (G : LQGame N)

/-- Block-diagonal joint state transition matrix `A_t = blockdiag(A_t^1, ..., A_t^N)`. -/
def jointA (t : Fin G.horizon) :
    Matrix (PlayerBlockIdx G.stateDim) (PlayerBlockIdx G.stateDim) ℝ :=
  depBlockDiagonal (G.indA t)

/-- Definitional expansion of `LQGame.jointA`. -/
theorem jointA_def (t : Fin G.horizon) :
    G.jointA t = depBlockDiagonal (G.indA t) :=
  rfl

@[simp]
theorem jointA_apply (t : Fin G.horizon) (p q : PlayerBlockIdx G.stateDim) :
    G.jointA t p q = if h : p.1 = q.1 then G.indA t p.1 p.2 (h ▸ q.2) else 0 :=
  rfl

/-- Block-diagonal joint control matrix `B_t = blockdiag(B_t^1, ..., B_t^N)`. -/
def jointB (t : Fin G.horizon) :
    Matrix (PlayerBlockIdx G.stateDim) (PlayerBlockIdx G.ctrlDim) ℝ :=
  depBlockDiagonal (G.indB t)

/-- Definitional expansion of `LQGame.jointB`. -/
theorem jointB_def (t : Fin G.horizon) :
    G.jointB t = depBlockDiagonal (G.indB t) :=
  rfl

@[simp]
theorem jointB_apply (t : Fin G.horizon)
    (p : PlayerBlockIdx G.stateDim) (q : PlayerBlockIdx G.ctrlDim) :
    G.jointB t p q = if h : p.1 = q.1 then G.indB t p.1 p.2 (h ▸ q.2) else 0 :=
  rfl

/-- Block-diagonal joint process noise covariance `W_t = blockdiag(W_t^1, ..., W_t^N)`. -/
def jointW (t : Fin G.horizon) :
    Matrix (PlayerBlockIdx G.stateDim) (PlayerBlockIdx G.stateDim) ℝ :=
  depBlockDiagonal (G.indW t)

/-- Definitional expansion of `LQGame.jointW`. -/
theorem jointW_def (t : Fin G.horizon) :
    G.jointW t = depBlockDiagonal (G.indW t) :=
  rfl

@[simp]
theorem jointW_apply (t : Fin G.horizon) (p q : PlayerBlockIdx G.stateDim) :
    G.jointW t p q = if h : p.1 = q.1 then G.indW t p.1 p.2 (h ▸ q.2) else 0 :=
  rfl

/-- Positive semidefiniteness of `W_t = blockdiag(W_t^1, ..., W_t^N)`. -/
theorem jointW_posSemidef (t : Fin G.horizon) :
    (G.jointW t).PosSemidef :=
  depBlockDiagonal_posSemidef (G.indW_posSemidef t)

/-- Block-diagonal joint observation noise covariance `V_t = blockdiag(V_t^1, ..., V_t^N)`. -/
def jointV (t : Fin (G.horizon + 1)) :
    Matrix (PlayerBlockIdx G.obsDim) (PlayerBlockIdx G.obsDim) ℝ :=
  depBlockDiagonal (G.indV t)

/-- Definitional expansion of `LQGame.jointV`. -/
theorem jointV_def (t : Fin (G.horizon + 1)) :
    G.jointV t = depBlockDiagonal (G.indV t) :=
  rfl

@[simp]
theorem jointV_apply (t : Fin (G.horizon + 1)) (p q : PlayerBlockIdx G.obsDim) :
    G.jointV t p q = if h : p.1 = q.1 then G.indV t p.1 p.2 (h ▸ q.2) else 0 :=
  rfl

/-- Positive semidefiniteness of `V_t = blockdiag(V_t^1, ..., V_t^N)`. -/
theorem jointV_posSemidef (t : Fin (G.horizon + 1)) :
    (G.jointV t).PosSemidef :=
  depBlockDiagonal_posSemidef (G.indV_posSemidef t)

/-- Stacked joint feedback Nash gain matrix `Γ_t = [Γ_t^{1⊤}, ..., Γ_t^{N⊤}]^⊤`. -/
def jointGamma (t : Fin G.horizon) :
    Matrix (PlayerBlockIdx G.ctrlDim) (PlayerBlockIdx G.stateDim) ℝ :=
  Matrix.of fun p q ↦ G.indGamma t p.1 p.2 q

/-- Definitional expansion of `LQGame.jointGamma`. -/
theorem jointGamma_def (t : Fin G.horizon) :
    G.jointGamma t = Matrix.of fun p q ↦ G.indGamma t p.1 p.2 q :=
  rfl

@[simp]
theorem jointGamma_apply (t : Fin G.horizon)
    (p : PlayerBlockIdx G.ctrlDim) (q : PlayerBlockIdx G.stateDim) :
    G.jointGamma t p q = G.indGamma t p.1 p.2 q :=
  rfl

/-- Stacked joint feedback Nash affine offset `α_t = [α_t^{1⊤}, ..., α_t^{N⊤}]^⊤`. -/
def jointAlpha (t : Fin G.horizon) : PlayerBlockIdx G.ctrlDim → ℝ :=
  concatBlocks (G.indAlpha t)

/-- Definitional expansion of `LQGame.jointAlpha`. -/
theorem jointAlpha_def (t : Fin G.horizon) :
    G.jointAlpha t = concatBlocks (G.indAlpha t) :=
  rfl

@[simp]
theorem jointAlpha_apply (t : Fin G.horizon) (p : PlayerBlockIdx G.ctrlDim) :
    G.jointAlpha t p = G.indAlpha t p.1 p.2 :=
  rfl

/-! ### 3. Dynamics, costs, observations, and control law -/

/-- One-step joint state transition `x_{t+1} = A_t x_t + B_t u_t + w_t`. -/
def jointStep (t : Fin G.horizon) (x : PlayerBlockIdx G.stateDim → ℝ)
    (u : PlayerBlockIdx G.ctrlDim → ℝ) (w : PlayerBlockIdx G.stateDim → ℝ) :
    PlayerBlockIdx G.stateDim → ℝ :=
  G.jointA t *ᵥ x + G.jointB t *ᵥ u + w

/-- Definitional expansion of `LQGame.jointStep`. -/
theorem jointStep_def (t : Fin G.horizon) (x : PlayerBlockIdx G.stateDim → ℝ)
    (u : PlayerBlockIdx G.ctrlDim → ℝ) (w : PlayerBlockIdx G.stateDim → ℝ) :
    G.jointStep t x u w = G.jointA t *ᵥ x + G.jointB t *ᵥ u + w :=
  rfl

/-- The `i`-th player's block of `G.jointStep t x u w` satisfies the individual linear dynamics
`x_{t+1}^i = A_t^i x_t^i + B_t^i u_t^i + w_t^i` (`lqgg.tex`, Section II.A). -/
theorem playerBlock_jointStep (t : Fin G.horizon) (x : PlayerBlockIdx G.stateDim → ℝ)
    (u : PlayerBlockIdx G.ctrlDim → ℝ) (w : PlayerBlockIdx G.stateDim → ℝ) (i : Fin N) :
    playerBlock (G.jointStep t x u w) i =
      G.indA t i *ᵥ playerBlock x i + G.indB t i *ᵥ playerBlock u i + playerBlock w i := by
  ext r
  simp only [playerBlock_apply, jointStep, Pi.add_apply, Matrix.mulVec, dotProduct,
    jointA_apply, jointB_apply, Fintype.sum_sigma]
  congr 1
  congr 1
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      exact Finset.sum_eq_zero fun c _ ↦ by simp [Ne.symm hji]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      exact Finset.sum_eq_zero fun c _ ↦ by simp [Ne.symm hji]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim

/-- Running stage quadratic cost
`(1/2) * ((x_t^⊤ Q_t^i + 2 q_t^{i⊤}) x_t + (u_t^⊤ R_t^i + 2 r_t^{i⊤}) u_t)` of agent `i`. -/
noncomputable def agentStageCost (t : Fin G.horizon) (i : Fin N)
    (x : PlayerBlockIdx G.stateDim → ℝ) (u : PlayerBlockIdx G.ctrlDim → ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    ((x ⬝ᵥ (G.stateCostMat t.castSucc i *ᵥ x) + 2 * (G.stateCostVec t.castSucc i ⬝ᵥ x)) +
      (u ⬝ᵥ (G.ctrlCostMat t i *ᵥ u) + 2 * (G.ctrlCostVec t i ⬝ᵥ u)))

/-- Definitional expansion of `LQGame.agentStageCost`. -/
theorem agentStageCost_def (t : Fin G.horizon) (i : Fin N)
    (x : PlayerBlockIdx G.stateDim → ℝ) (u : PlayerBlockIdx G.ctrlDim → ℝ) :
    G.agentStageCost t i x u =
      (1 / 2 : ℝ) *
        ((x ⬝ᵥ (G.stateCostMat t.castSucc i *ᵥ x) + 2 * (G.stateCostVec t.castSucc i ⬝ᵥ x)) +
          (u ⬝ᵥ (G.ctrlCostMat t i *ᵥ u) + 2 * (G.ctrlCostVec t i ⬝ᵥ u))) :=
  rfl

/-- Terminal quadratic cost
`(1/2) * ((x_{T+1}^⊤ Q_{T+1}^i + 2 q_{T+1}^{i⊤}) x_{T+1})` of agent `i`. -/
noncomputable def agentTerminalCost (i : Fin N) (x : PlayerBlockIdx G.stateDim → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x ⬝ᵥ (G.stateCostMat (Fin.last G.horizon) i *ᵥ x) +
    2 * (G.stateCostVec (Fin.last G.horizon) i ⬝ᵥ x))

/-- Definitional expansion of `LQGame.agentTerminalCost`. -/
theorem agentTerminalCost_def (i : Fin N) (x : PlayerBlockIdx G.stateDim → ℝ) :
    G.agentTerminalCost i x =
      (1 / 2 : ℝ) * (x ⬝ᵥ (G.stateCostMat (Fin.last G.horizon) i *ᵥ x) +
        2 * (G.stateCostVec (Fin.last G.horizon) i ⬝ᵥ x)) :=
  rfl

/-- Total finite-horizon trajectory quadratic cost of agent `i`. -/
noncomputable def agentQuadraticCost (i : Fin N)
    (x : Fin (G.horizon + 1) → PlayerBlockIdx G.stateDim → ℝ)
    (u : Fin G.horizon → PlayerBlockIdx G.ctrlDim → ℝ) : ℝ :=
  (∑ t : Fin G.horizon, G.agentStageCost t i (x t.castSucc) (u t)) +
    G.agentTerminalCost i (x (Fin.last G.horizon))

/-- Definitional expansion of `LQGame.agentQuadraticCost`. -/
theorem agentQuadraticCost_def (i : Fin N)
    (x : Fin (G.horizon + 1) → PlayerBlockIdx G.stateDim → ℝ)
    (u : Fin G.horizon → PlayerBlockIdx G.ctrlDim → ℝ) :
    G.agentQuadraticCost i x u =
      (∑ t : Fin G.horizon, G.agentStageCost t i (x t.castSucc) (u t)) +
        G.agentTerminalCost i (x (Fin.last G.horizon)) :=
  rfl

/-- Agent `i`'s noisy individual observation `y_t^i = C_t^i x_t + v_t^i`. -/
def agentObservation (t : Fin (G.horizon + 1)) (i : Fin N)
    (x : PlayerBlockIdx G.stateDim → ℝ) (v : Fin (G.obsDim i) → ℝ) : Fin (G.obsDim i) → ℝ :=
  G.indC t i *ᵥ x + v

/-- Definitional expansion of `LQGame.agentObservation`. -/
theorem agentObservation_def (t : Fin (G.horizon + 1)) (i : Fin N)
    (x : PlayerBlockIdx G.stateDim → ℝ) (v : Fin (G.obsDim i) → ℝ) :
    G.agentObservation t i x v = G.indC t i *ᵥ x + v :=
  rfl

/-- Agent `i`'s actual feedback control `u_t^i = -Γ_t^i x̂_t^i - α_t^i`. -/
def agentControl (t : Fin G.horizon) (i : Fin N)
    (xHat : PlayerBlockIdx G.stateDim → ℝ) : Fin (G.ctrlDim i) → ℝ :=
  -(G.indGamma t i *ᵥ xHat) - G.indAlpha t i

/-- Definitional expansion of `LQGame.agentControl`. -/
theorem agentControl_def (t : Fin G.horizon) (i : Fin N)
    (xHat : PlayerBlockIdx G.stateDim → ℝ) :
    G.agentControl t i xHat = -(G.indGamma t i *ᵥ xHat) - G.indAlpha t i :=
  rfl

end LQGame

/-! ### 4. Individual and joint estimation errors -/

/-- Individual state estimation error `e_t^i = x_t - x̂_t^i`. -/
def indError {N : ℕ} {d : Fin N → ℕ}
    (x xHat : PlayerBlockIdx d → ℝ) : PlayerBlockIdx d → ℝ :=
  x - xHat

/-- Definitional expansion of `indError`. -/
theorem indError_def {N : ℕ} {d : Fin N → ℕ}
    (x xHat : PlayerBlockIdx d → ℝ) :
    indError x xHat = x - xHat :=
  rfl

/-- Joint estimation error `e_t = [e_t^{1⊤}, ..., e_t^{N⊤}]^⊤` stacked across all `N` agents. -/
def jointError {N : ℕ} {d : Fin N → ℕ} (x : PlayerBlockIdx d → ℝ)
    (xHat : Fin N → PlayerBlockIdx d → ℝ) :
    Fin N × PlayerBlockIdx d → ℝ :=
  fun p ↦ indError x (xHat p.1) p.2

/-- Definitional expansion of `jointError`. -/
theorem jointError_def {N : ℕ} {d : Fin N → ℕ} (x : PlayerBlockIdx d → ℝ)
    (xHat : Fin N → PlayerBlockIdx d → ℝ) :
    jointError x xHat = fun p ↦ indError x (xHat p.1) p.2 :=
  rfl

@[simp]
theorem jointError_apply {N : ℕ} {d : Fin N → ℕ} (x : PlayerBlockIdx d → ℝ)
    (xHat : Fin N → PlayerBlockIdx d → ℝ)
    (i : Fin N) (q : PlayerBlockIdx d) :
    jointError x xHat (i, q) = indError x (xHat i) q :=
  rfl

/-! ### 5. Expected quadratic objectives and Gaussian noise model (eqs. (1a)–(2)) -/

namespace LQGame

open MeasureTheory ProbabilityTheory

variable {N : ℕ} (G : LQGame N)

/-- Expected running stage quadratic cost of agent `i` at stage `t` (eq. (1a)). -/
noncomputable def expectedAgentStageCost {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (t : Fin G.horizon) (i : Fin N) (x : Ω → PlayerBlockIdx G.stateDim → ℝ)
    (u : Ω → PlayerBlockIdx G.ctrlDim → ℝ) : ℝ := ∫ ω, G.agentStageCost t i (x ω) (u ω) ∂P
/-- Definitional expansion of `LQGame.expectedAgentStageCost`. -/
theorem expectedAgentStageCost_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (t : Fin G.horizon) (i : Fin N) (x : Ω → PlayerBlockIdx G.stateDim → ℝ)
    (u : Ω → PlayerBlockIdx G.ctrlDim → ℝ) :
    G.expectedAgentStageCost P t i x u = ∫ ω, G.agentStageCost t i (x ω) (u ω) ∂P := rfl
/-- Expected terminal quadratic cost of agent `i` (eq. (1a)). -/
noncomputable def expectedAgentTerminalCost {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (i : Fin N) (x : Ω → PlayerBlockIdx G.stateDim → ℝ) : ℝ :=
  ∫ ω, G.agentTerminalCost i (x ω) ∂P
/-- Definitional expansion of `LQGame.expectedAgentTerminalCost`. -/
theorem expectedAgentTerminalCost_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (i : Fin N) (x : Ω → PlayerBlockIdx G.stateDim → ℝ) :
    G.expectedAgentTerminalCost P i x = ∫ ω, G.agentTerminalCost i (x ω) ∂P := rfl
/-- Expected finite-horizon trajectory quadratic cost of agent `i` (eq. (1a)). -/
noncomputable def expectedAgentQuadraticCost {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (i : Fin N) (x : Fin (G.horizon + 1) → Ω → PlayerBlockIdx G.stateDim → ℝ)
    (u : Fin G.horizon → Ω → PlayerBlockIdx G.ctrlDim → ℝ) : ℝ :=
  ∫ ω, G.agentQuadraticCost i (fun s ↦ x s ω) (fun t ↦ u t ω) ∂P
/-- Definitional expansion of `LQGame.expectedAgentQuadraticCost`. -/
theorem expectedAgentQuadraticCost_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (i : Fin N) (x : Fin (G.horizon + 1) → Ω → PlayerBlockIdx G.stateDim → ℝ)
    (u : Fin G.horizon → Ω → PlayerBlockIdx G.ctrlDim → ℝ) :
    G.expectedAgentQuadraticCost P i x u =
      ∫ ω, G.agentQuadraticCost i (fun s ↦ x s ω) (fun t ↦ u t ω) ∂P := rfl

private lemma quadLin_int {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    [IsProbabilityMeasure P] (Q : Matrix ι ι ℝ) (q : ι → ℝ) {x : Ω → ι → ℝ}
    (hx : ∀ p, MemLp (fun ω ↦ x ω p) 2 P) :
    Integrable (fun ω ↦ x ω ⬝ᵥ (Q *ᵥ x ω) + 2 * (q ⬝ᵥ x ω)) P ∧
      ∫ ω, (x ω ⬝ᵥ (Q *ᵥ x ω) + 2 * (q ⬝ᵥ x ω)) ∂P = (Q * vecCov P x).trace +
        (vecMean P x ⬝ᵥ (Q *ᵥ vecMean P x) + 2 * (q ⬝ᵥ vecMean P x)) := by
  have h1 : Integrable (fun ω ↦ x ω ⬝ᵥ (Q *ᵥ x ω)) P := by
    rw [show (fun ω ↦ x ω ⬝ᵥ (Q *ᵥ x ω)) =
        fun ω ↦ ∑ p : ι, ∑ r : ι, Q p r * (x ω r * x ω p) by
      ext ω; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring]
    exact integrable_finsetSum Finset.univ fun p _ ↦
      integrable_finsetSum Finset.univ fun r _ ↦ ((hx r).integrable_mul (hx p)).const_mul (Q p r)
  have h2 : Integrable (fun ω ↦ q ⬝ᵥ x ω) P :=
    integrable_finsetSum Finset.univ fun p _ ↦ ((hx p).integrable one_le_two).const_mul (q p)
  refine ⟨h1.add (h2.const_mul 2), ?_⟩
  have hLin : ∫ ω, q ⬝ᵥ x ω ∂P = q ⬝ᵥ vecMean P x := by
    simp only [dotProduct, vecMean_apply]
    rw [integral_finsetSum Finset.univ fun p _ ↦ ((hx p).integrable one_le_two).const_mul (q p)]
    exact Finset.sum_congr rfl fun p _ ↦ integral_const_mul (q p) _
  rw [integral_add h1 (h2.const_mul 2), integral_dotProduct_mulVec_eq_trace_add Q hx,
    integral_const_mul, hLin]; ring
/-- Trace-plus-mean-quadratic identity for the expected stage cost of agent `i` (eq. (1a)). -/
theorem expectedAgentStageCost_eq_trace_add {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (t : Fin G.horizon) (i : Fin N)
    {x : Ω → PlayerBlockIdx G.stateDim → ℝ} {u : Ω → PlayerBlockIdx G.ctrlDim → ℝ}
    (hx : ∀ p, MemLp (fun ω ↦ x ω p) 2 P) (hu : ∀ q, MemLp (fun ω ↦ u ω q) 2 P) :
    G.expectedAgentStageCost P t i x u = (1 / 2 : ℝ) *
      ((G.stateCostMat t.castSucc i * vecCov P x).trace +
        (G.ctrlCostMat t i * vecCov P u).trace) +
      G.agentStageCost t i (vecMean P x) (vecMean P u) := by
  have hxQ := quadLin_int (G.stateCostMat t.castSucc i) (G.stateCostVec t.castSucc i) hx
  have huR := quadLin_int (G.ctrlCostMat t i) (G.ctrlCostVec t i) hu
  rw [expectedAgentStageCost_def]; simp only [agentStageCost_def]
  rw [integral_const_mul, integral_add hxQ.1 huR.1, hxQ.2, huR.2]; ring
/-- Trace-plus-mean-quadratic identity for the expected terminal cost of agent `i` (eq. (1a)). -/
theorem expectedAgentTerminalCost_eq_trace_add {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (i : Fin N)
    {x : Ω → PlayerBlockIdx G.stateDim → ℝ} (hx : ∀ p, MemLp (fun ω ↦ x ω p) 2 P) :
    G.expectedAgentTerminalCost P i x =
      (1 / 2 : ℝ) * (G.stateCostMat (Fin.last G.horizon) i * vecCov P x).trace +
        G.agentTerminalCost i (vecMean P x) := by
  have hxQ := quadLin_int (G.stateCostMat (Fin.last G.horizon) i)
    (G.stateCostVec (Fin.last G.horizon) i) hx
  rw [expectedAgentTerminalCost_def]; simp only [agentTerminalCost_def]
  rw [integral_const_mul, hxQ.2]; ring
/-- Linearity of the expected finite-horizon quadratic cost over stage and terminal costs. -/
theorem expectedAgentQuadraticCost_eq_sum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (i : Fin N)
    {x : Fin (G.horizon + 1) → Ω → PlayerBlockIdx G.stateDim → ℝ}
    {u : Fin G.horizon → Ω → PlayerBlockIdx G.ctrlDim → ℝ}
    (hx : ∀ s p, MemLp (fun ω ↦ x s ω p) 2 P) (hu : ∀ t q, MemLp (fun ω ↦ u t ω q) 2 P) :
    G.expectedAgentQuadraticCost P i x u =
      (∑ t : Fin G.horizon, G.expectedAgentStageCost P t i (x t.castSucc) (u t)) +
        G.expectedAgentTerminalCost P i (x (Fin.last G.horizon)) := by
  have hS : ∀ t : Fin G.horizon, Integrable (fun ω ↦
      G.agentStageCost t i (x t.castSucc ω) (u t ω)) P := fun t ↦
    ((quadLin_int _ _ (hx t.castSucc)).1.add (quadLin_int _ _ (hu t)).1).const_mul (1 / 2)
  have hT : Integrable (fun ω ↦ G.agentTerminalCost i (x (Fin.last G.horizon) ω)) P :=
    (quadLin_int _ _ (hx (Fin.last G.horizon))).1.const_mul (1 / 2)
  rw [expectedAgentQuadraticCost_def]; simp only [agentQuadraticCost_def]
  rw [integral_add (integrable_finsetSum Finset.univ fun t _ ↦ hS t) hT,
    integral_finsetSum Finset.univ fun t _ ↦ hS t]; rfl
/-- Zero-extension of a finite-horizon sequence `Fin m → α` to `ℕ`. -/
def extendFinSeq {α : Type*} [Zero α] {m : ℕ} (f : Fin m → α) (k : ℕ) : α :=
  if hk : k < m then f ⟨k, hk⟩ else 0
/-- Definitional expansion of `extendFinSeq`. -/
theorem extendFinSeq_def {α : Type*} [Zero α] {m : ℕ} (f : Fin m → α) (k : ℕ) :
    extendFinSeq f k = if hk : k < m then f ⟨k, hk⟩ else 0 := rfl
@[simp] theorem extendFinSeq_of_lt {α : Type*} [Zero α] {m : ℕ} (f : Fin m → α) {k : ℕ}
    (hk : k < m) : extendFinSeq f k = f ⟨k, hk⟩ := dite_eq_left hk
@[simp] theorem extendFinSeq_of_not_lt {α : Type*} [Zero α] {m : ℕ} (f : Fin m → α) {k : ℕ}
    (hk : ¬k < m) : extendFinSeq f k = 0 := dite_eq_right hk
/-- Gaussian initial-state and noise model for `G` (eqs. (1c)–(2)): `x₁ ~ N(x̄₁, Σ_{x,1}^-)`,
`w_t ~ N(0, W_t)`, `v_t ~ N(0, V_t)` mutually independent under `P`. -/
def IsGaussianNoiseModel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (x₁ : Ω → PlayerBlockIdx G.stateDim → ℝ) (w : Fin G.horizon → Ω → PlayerBlockIdx G.stateDim → ℝ)
    (v : Fin (G.horizon + 1) → Ω → PlayerBlockIdx G.obsDim → ℝ) : Prop :=
  IsGaussianRealization G.initMean G.initCov (extendFinSeq G.jointW) (extendFinSeq G.jointV) P
    x₁ (extendFinSeq w) (extendFinSeq v)

private lemma moments_of_hasLaw_gaussian {Ω d : Type*} [MeasurableSpace Ω] [Fintype d]
    [DecidableEq d] {P : Measure Ω} {X : Ω → d → ℝ} {μ : d → ℝ} {S : Matrix d d ℝ}
    (hS : S.PosSemidef)
    (hLaw : HasLaw (fun ω ↦ WithLp.toLp 2 (X ω)) (multivariateGaussian (WithLp.toLp 2 μ) S) P) :
    (∀ i, MemLp (fun ω ↦ X ω i) 2 P) ∧ vecMean P X = μ ∧ vecCov P X = S := by
  have : IsProbabilityMeasure P := hLaw.hasGaussianLaw.isProbabilityMeasure
  have hXi : ∀ i : d, HasLaw (fun ω ↦ X ω i) (gaussianReal (μ i) (S i i).toNNReal) P := fun i ↦
    (measurePreserving_eval_multivariateGaussian (μ := WithLp.toLp 2 μ) hS (i := i)).hasLaw.comp
      hLaw
  refine ⟨fun i ↦ (hXi i).hasGaussianLaw.memLp_two,
    funext fun i ↦ by rw [vecMean_apply, (hXi i).integral_eq, integral_id_gaussianReal], ?_⟩
  ext i j; rw [vecCov_apply]
  simpa [Function.comp_def, hLaw.map_eq, covariance_eval_multivariateGaussian hS] using
    (covariance_map (μ := P) (X := fun z : EuclideanSpace ℝ d ↦ z i)
      (Y := fun z : EuclideanSpace ℝ d ↦ z j) (Z := fun ω ↦ WithLp.toLp 2 (X ω))
      (by fun_prop) (by fun_prop) hLaw.aemeasurable).symm
/-- Every Gaussian noise model for `G` satisfies `IsSecondOrderRealization` (finite `L^2(P)`
moments, means, covariances, and pairwise uncorrelatedness). -/
theorem IsGaussianNoiseModel.isSecondOrder {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {x₁ : Ω → PlayerBlockIdx G.stateDim → ℝ} {w : Fin G.horizon → Ω → PlayerBlockIdx G.stateDim → ℝ}
    {v : Fin (G.horizon + 1) → Ω → PlayerBlockIdx G.obsDim → ℝ}
    (hG : G.IsGaussianNoiseModel P x₁ w v) :
    IsSecondOrderRealization G.initMean G.initCov (extendFinSeq G.jointW) (extendFinSeq G.jointV) P
      x₁ (extendFinSeq w) (extendFinSeq v) := by
  rcases hG with ⟨hx₁_law, hw_law, hv_law, hind⟩
  obtain ⟨hx₁_m, hx₁_μ, hx1_cov⟩ := moments_of_hasLaw_gaussian G.initCov_posSemidef hx₁_law
  have hW_psd : ∀ k : ℕ, (extendFinSeq G.jointW k).PosSemidef := fun k ↦ by
    unfold extendFinSeq
    split_ifs with hk
    · exact G.jointW_posSemidef ⟨k, hk⟩
    · exact .zero
  have hV_psd : ∀ k : ℕ, (extendFinSeq G.jointV k).PosSemidef := fun k ↦ by
    unfold extendFinSeq
    split_ifs with hk
    · exact G.jointV_posSemidef ⟨k, hk⟩
    · exact .zero
  have hw := fun k ↦ moments_of_hasLaw_gaussian (μ := 0) (hW_psd k) (by simpa using hw_law k)
  have hv := fun k ↦ moments_of_hasLaw_gaussian (μ := 0) (hV_psd k) (by simpa using hv_law k)
  have hI := fun {a b} hab ↦ hind.indepFun (i := a) (j := b) hab
  refine ⟨hx₁_m, fun k ↦ (hw k).1, fun k ↦ (hv k).1, hx₁_μ, fun k ↦ (hw k).2.1,
    fun k ↦ (hv k).2.1, hx1_cov, fun k ↦ (hw k).2.2, fun k ↦ (hv k).2.2,
    fun k ↦ (hI (a := Sum.inl ()) (b := Sum.inr (Sum.inl k)) (by simp)).isVecUncorrelated
      hx₁_m (hw k).1,
    fun k ↦ (hI (a := Sum.inl ()) (b := Sum.inr (Sum.inr k)) (by simp)).isVecUncorrelated
      hx₁_m (hv k).1,
    fun j k ↦ (hI (a := Sum.inr (Sum.inl j)) (b := Sum.inr (Sum.inr k))
      (by simp)).isVecUncorrelated (hw j).1 (hv k).1,
    fun j k h ↦ (hI (a := Sum.inr (Sum.inl j)) (b := Sum.inr (Sum.inl k))
      (by simp [h])).isVecUncorrelated (hw j).1 (hw k).1,
    fun j k h ↦ (hI (a := Sum.inr (Sum.inr j)) (b := Sum.inr (Sum.inr k))
      (by simp [h])).isVecUncorrelated (hv j).1 (hv k).1⟩

/-- Every Gaussian noise model for `G` induces a probability measure on `Ω`. -/
theorem IsGaussianNoiseModel.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {x₁ : Ω → PlayerBlockIdx G.stateDim → ℝ} {w : Fin G.horizon → Ω → PlayerBlockIdx G.stateDim → ℝ}
    {v : Fin (G.horizon + 1) → Ω → PlayerBlockIdx G.obsDim → ℝ}
    (hG : G.IsGaussianNoiseModel P x₁ w v) : IsProbabilityMeasure P :=
  hG.1.hasGaussianLaw.isProbabilityMeasure

/-- Individual process noise `w_t^i` has finite `L²(P)` coordinates, zero mean, covariance `W_t^i`,
and is uncorrelated across distinct players `i ≠ j` (eq. (2)). -/
theorem IsGaussianNoiseModel.playerBlock_w_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {x₁ : Ω → PlayerBlockIdx G.stateDim → ℝ} {w : Fin G.horizon → Ω → PlayerBlockIdx G.stateDim → ℝ}
    {v : Fin (G.horizon + 1) → Ω → PlayerBlockIdx G.obsDim → ℝ}
    (hG : G.IsGaussianNoiseModel P x₁ w v) (t : Fin G.horizon) (i : Fin N) :
    (∀ r, MemLp (fun ω ↦ playerBlock (w t ω) i r) 2 P) ∧
      vecMean P (fun ω ↦ playerBlock (w t ω) i) = 0 ∧
      vecCov P (fun ω ↦ playerBlock (w t ω) i) = G.indW t i ∧
      (∀ j ≠ i, IsVecUncorrelated P
        (fun ω ↦ playerBlock (w t ω) i) (fun ω ↦ playerBlock (w t ω) j)) := by
  have : IsProbabilityMeasure P := hG.isProbabilityMeasure
  rcases hG.isSecondOrder with
    ⟨_, hw_m, _, _, hw_μ, _, _, hw_cov, _⟩
  have hwt : ∀ k (r : Fin (G.stateDim k)) (ω : Ω),
      w t ω ⟨k, r⟩ = extendFinSeq w t.1 ω ⟨k, r⟩ := fun k r ω ↦ by
    simp [extendFinSeq, t.isLt]
  refine ⟨fun r ↦ ?_, ?_, ?_, ?_⟩
  · simpa only [playerBlock_apply, hwt i r] using hw_m t.1 ⟨i, r⟩
  · ext r
    simpa only [vecMean_apply, playerBlock_apply, hwt i r, Pi.zero_apply] using
      congrFun (hw_μ t.1) ⟨i, r⟩
  · ext r c
    have hcov_rc := congrFun (congrFun (hw_cov t.1) ⟨i, r⟩) ⟨i, c⟩
    rw [vecCov_apply] at hcov_rc ⊢
    simp only [extendFinSeq, t.isLt, ↓reduceDIte, jointW_apply] at hcov_rc
    exact hcov_rc
  · intro j hji r c
    have hcov_rc := congrFun (congrFun (hw_cov t.1) ⟨i, r⟩) ⟨j, c⟩
    have hneq : (i : Fin N) ≠ j := hji.symm
    rw [vecCov_apply] at hcov_rc
    simp only [extendFinSeq, t.isLt, ↓reduceDIte, jointW_apply, hneq, ↓reduceDIte] at hcov_rc
    exact hcov_rc

/-- Individual observation noise `v_t^i` has finite `L²(P)` coordinates, zero mean, covariance
`V_t^i`, and is uncorrelated across distinct players `i ≠ j` (eq. (2)). -/
theorem IsGaussianNoiseModel.playerBlock_v_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {x₁ : Ω → PlayerBlockIdx G.stateDim → ℝ} {w : Fin G.horizon → Ω → PlayerBlockIdx G.stateDim → ℝ}
    {v : Fin (G.horizon + 1) → Ω → PlayerBlockIdx G.obsDim → ℝ}
    (hG : G.IsGaussianNoiseModel P x₁ w v) (t : Fin (G.horizon + 1)) (i : Fin N) :
    (∀ r, MemLp (fun ω ↦ playerBlock (v t ω) i r) 2 P) ∧
      vecMean P (fun ω ↦ playerBlock (v t ω) i) = 0 ∧
      vecCov P (fun ω ↦ playerBlock (v t ω) i) = G.indV t i ∧
      (∀ j ≠ i, IsVecUncorrelated P
        (fun ω ↦ playerBlock (v t ω) i) (fun ω ↦ playerBlock (v t ω) j)) := by
  have : IsProbabilityMeasure P := hG.isProbabilityMeasure
  rcases hG.isSecondOrder with
    ⟨_, _, hv_m, _, _, hv_μ, _, _, hv_cov, _⟩
  have hvt : ∀ k (r : Fin (G.obsDim k)) (ω : Ω),
      v t ω ⟨k, r⟩ = extendFinSeq v t.1 ω ⟨k, r⟩ := fun k r ω ↦ by
    simp [extendFinSeq, t.isLt]
  refine ⟨fun r ↦ ?_, ?_, ?_, ?_⟩
  · simpa only [playerBlock_apply, hvt i r] using hv_m t.1 ⟨i, r⟩
  · ext r
    simpa only [vecMean_apply, playerBlock_apply, hvt i r, Pi.zero_apply] using
      congrFun (hv_μ t.1) ⟨i, r⟩
  · ext r c
    have hcov_rc := congrFun (congrFun (hv_cov t.1) ⟨i, r⟩) ⟨i, c⟩
    rw [vecCov_apply] at hcov_rc ⊢
    simp only [extendFinSeq, t.isLt, ↓reduceDIte, jointV_apply] at hcov_rc
    exact hcov_rc
  · intro j hji r c
    have hcov_rc := congrFun (congrFun (hv_cov t.1) ⟨i, r⟩) ⟨j, c⟩
    have hneq : (i : Fin N) ≠ j := hji.symm
    rw [vecCov_apply] at hcov_rc
    simp only [extendFinSeq, t.isLt, ↓reduceDIte, jointV_apply, hneq, ↓reduceDIte] at hcov_rc
    exact hcov_rc

end LQGame

end Papers.arxiv_2603_17202
