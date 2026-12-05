module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toluwani Okunola, Mirjeta Pasha, Misha E.
   Kilmer, James G. Nagy, Eric de Sturler, "Nonlinear RMM-GKS for Large-Scale Dynamic and
   Streaming Inverse Problems with Uncertain Forward Operators", arXiv:2605.06336,
   https://arxiv.org/abs/2605.06336. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Papers.arxiv_2605_06336.Majorization
public import Papers.arxiv_2605_06336.ParameterStep
public import Papers.arxiv_2605_06336.KrylovRecycling
public import Papers.arxiv_2605_06336.RecyclingAlgorithms
public import Papers.arxiv_2605_06336.Convergence

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# High-Regularization Stabilization, Streaming NL-RMM-GKS, and Complexity Bounds

Formalization of the optional high-regularization stabilization two-solve architecture
(`alg:nl_rmmgks_two_solves`, Remark 4.2, Remark 4.3), streaming measurement partitioning
(`sec:streaming_setup`, eqs. (213)–(215)), multi-pass streaming NL-RMM-GKS
(`alg:s_nl_rmmgks_final`), bounded Krylov subspace dimension (`sec:complexity`), coarse grid-search
initialization (`sec:experiments`), and concrete non-degenerate witnesses from Okunola, Pasha,
Kilmer, Nagy, and de Sturler, *Nonlinear RMM-GKS for Large-Scale Dynamic and Streaming Inverse
Problems with Uncertain Forward Operators* (`arXiv:2605.06336`, Sections 2.4, 4.3, 5, and 6.1).

## Main declarations

* **High-regularization two-solve architecture and fixed-`p` reductions (`sec:hireg`)**:
  `Papers.arxiv_2605_06336.nlRmmGksTwoSolves_colRange`,
  `Papers.arxiv_2605_06336.nlRmmGksTwoSolves_noHighReg_tendsto_grad_zero`,
  `Papers.arxiv_2605_06336.nlRmmGksTwoSolves_fixedParam_rmmgks`,
  `Papers.arxiv_2605_06336.nlRmmGksTwoSolves_objective_diff_eq`.
* **Streaming block partitioning (`sec:streaming_setup`)**:
  `Papers.arxiv_2605_06336.streamingForwardOp`, `Papers.arxiv_2605_06336.streamingData`,
  `Papers.arxiv_2605_06336.dataMisfit_streaming_eq_sum`,
  `Papers.arxiv_2605_06336.jointObjective_streaming_eq`,
  `Papers.arxiv_2605_06336.partialForwardOp_streaming`,
  `Papers.arxiv_2605_06336.paramMisfitGrad_streaming_eq_sum`,
  `Papers.arxiv_2605_06336.l2_opNorm_streamingForwardOp_le`,
  `Papers.arxiv_2605_06336.hasBoundedSecondDeriv_streaming`,
  `Papers.arxiv_2605_06336.hasBoundedOnBall_streaming`.
* **Streaming NL-RMM-GKS (`alg:s_nl_rmmgks_final`, `sec:complexity`)**:
  `Papers.arxiv_2605_06336.sNlRmmGks_basis_mem`,
  `Papers.arxiv_2605_06336.sNlRmmGks_block_descent`,
  `Papers.arxiv_2605_06336.sNlRmmGks_fixedParam_sRmmgks`,
  `Papers.arxiv_2605_06336.sNlRmmGks_subspace_dim_le`.
* **Coarse grid-search initialization (`sec:experiments`)**:
  `Papers.arxiv_2605_06336.exists_finset_argmin_reducedMisfit`.
* **Concrete non-degenerate streaming witness**:
  `Papers.arxiv_2605_06336.exists_streaming_witness`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2605.06336`):
* Section 2.4 (`\label{sec:streaming_setup}`, eqs. (213)–(215)): `streamingForwardOp`,
  `streamingData`, `dataMisfit_streaming_eq_sum`, `jointObjective_streaming_eq`,
  `paramMisfitGrad_streaming_eq_sum`, `l2_opNorm_streamingForwardOp_le`,
  `hasBoundedSecondDeriv_streaming`, `hasBoundedOnBall_streaming`.
* Section 4.3 (`\label{sec:hireg}`, `\label{alg:nl_rmmgks_two_solves}`, Remark 4.2, Remark 4.3):
  `nlRmmGksTwoSolves_colRange`, `nlRmmGksTwoSolves_noHighReg_tendsto_grad_zero`,
  `nlRmmGksTwoSolves_fixedParam_rmmgks`, `nlRmmGksTwoSolves_objective_diff_eq`.
* Section 5 (`\label{sec:streaming}`, `\label{alg:s_nl_rmmgks_final}`, `\label{sec:complexity}`):
  `sNlRmmGks_basis_mem`, `sNlRmmGks_block_descent`, `sNlRmmGks_fixedParam_sRmmgks`,
  `sNlRmmGks_subspace_dim_le`.
* Section 6.1 (coarse grid-search initialization): `exists_finset_argmin_reducedMisfit`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_06336

open Filter Metric Set
open scoped Topology Matrix Matrix.Norms.L2Operator MatrixOrder InnerProductSpace
  RealInnerProductSpace

/-! ### 1. High-Regularization Two-Solve Stabilization and Fixed-Parameter Reductions -/

section HighRegStabilization

variable {m n d np : ℕ}

/-- **Basis carry-over invariant of `alg:nl_rmmgks_two_solves`**: in each outer iteration, the
primary solve compresses to `V_kmin (k + 1) = compressStep (V_max k) (W k) (u (k + 1))` and appends
the normalized orthogonalized residual `res (k + 1)` to form `V_search (k + 1)`, while the
optional high-regularization solve's basis `V_hat k` is discarded. Consequently, both
`u (k + 1)` and `res (k + 1)` lie in `colSubspace (V_search (k + 1))` regardless of `V_hat k`. -/
theorem nlRmmGksTwoSolves_colRange {kMax r : ℕ}
    (V_max : ℕ → Matrix (Fin n) (Fin kMax) ℝ) (W : ℕ → Matrix (Fin kMax) (Fin r) ℝ)
    (u : ℕ → EuclideanSpace ℝ (Fin n)) (res : ℕ → EuclideanSpace ℝ (Fin n))
    (V_kmin : ℕ → Matrix (Fin n) (Fin (r + 1)) ℝ)
    (V_search : ℕ → Matrix (Fin n) (Fin (r + 2)) ℝ)
    (hV_kmin : ∀ k, V_kmin (k + 1) = compressStep (V_max k) (W k) (u (k + 1)))
    (hV_search : ∀ k, V_search (k + 1) = expandBasisWithResidual (V_kmin (k + 1)) (res (k + 1))) :
    ∀ k, u (k + 1) ∈ colSubspace (V_search (k + 1)) ∧
      res (k + 1) ∈ colSubspace (V_search (k + 1)) := fun k ↦ by
  rw [hV_search k]
  refine ⟨colSubspace_le_expandBasisWithResidual _ _ ?_,
    mem_colSubspace_expandBasisWithResidual _ _⟩
  rw [hV_kmin k]
  exact (compressStep_mem_colSubspace (V_max k) (W k) (u (k + 1))).2

/-- **Unstabilized limit of `alg:nl_rmmgks_two_solves` (Remark 4.3)**: when the optional
high-regularization step is omitted so that `uHat (k + 1) = u (k + 1)`,
`alg:nl_rmmgks_two_solves` satisfies all hypotheses of `nlRmmGks_tendsto_grad_zero` and both
partial gradient norms converge to zero. -/
theorem nlRmmGksTwoSolves_noHighReg_tendsto_grad_zero
    {H : EuclideanSpace ℝ (Fin np) → Matrix (Fin m) (Fin n) ℝ} {Ψ : Matrix (Fin d) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {u uHat : ℕ → EuclideanSpace ℝ (Fin n)}
    {p : ℕ → EuclideanSpace ℝ (Fin np)} {S : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {J_p : ℕ → Matrix (Fin np) (Fin np) ℝ}
    {C_H C_HH R_p C_Hop R_u C_b C_Psi eps lam gammaMin gammaMax alphaBar beta c1 : ℝ}
    (hH : HasBoundedSecondDeriv H C_H C_HH) (hB : HasBoundedOnBall H R_p C_Hop)
    (hCb : 0 < C_b) (hb : ‖b‖ ≤ C_b) (hRu : 0 < R_u) (hΨ : ‖Ψ‖ ≤ C_Psi)
    (heps : 0 < eps) (hlam : 0 ≤ lam) (hiter : ∀ k, ‖u k‖ ≤ R_u ∧ ‖p k‖ ≤ R_p)
    (hJ : HasLoewnerConditioning J_p gammaMin gammaMax) (hAlpha : 0 < alphaBar)
    (hBeta0 : 0 < beta) (hBeta1 : beta < 1) (hc1_0 : 0 < c1) (hc1_1 : c1 < 1)
    (hu_mem : ∀ k, u k ∈ S k) (hr_mem : ∀ k, linearObjectiveGrad (H (p k)) Ψ b eps lam (u k) ∈ S k)
    (hu_min : ∀ k, IsMinOn (quadraticMajorant (H (p k)) Ψ b eps lam (u k)) (S k) (u (k + 1)))
    (hNoHiReg : ∀ k, uHat (k + 1) = u (k + 1))
    (hp_step : ∀ k,
      let g := paramMisfitGrad H b (uHat (k + 1)) (p k); let d := gaussNewtonDir (J_p k) g
      p (k + 1) = p k +
        armijoStepParam (dataMisfit H b (uHat (k + 1))) (p k) d alphaBar beta c1 g • d) :
    Tendsto (fun k ↦ ‖linearObjectiveGrad (H (p k)) Ψ b eps lam (u k)‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖paramMisfitGrad H b (u k) (p k)‖) atTop (𝓝 0) :=
  nlRmmGks_tendsto_grad_zero hH hB hCb hb hRu hΨ heps hlam hiter hJ hAlpha hBeta0 hBeta1
    hc1_0 hc1_1 hu_mem hr_mem hu_min fun k ↦ by
      have hk := hp_step k; dsimp only at hk ⊢; rwa [hNoHiReg k] at hk

/-- **Exact outer-step objective decomposition under high-regularization stabilization
(Remark 4.3)**: when `p (k + 1)` is updated using `uHat (k + 1)` rather than `u (k + 1)`, the
change in `jointObjective` at `u (k + 1)` equals the `dataMisfit` change on `uHat (k + 1)` plus
the cross-discrepancy `(dataMisfit H b (u (k + 1)) (p (k + 1)) - dataMisfit H b (u (k + 1)) (p k)) -
(dataMisfit H b (uHat (k + 1)) (p (k + 1)) - dataMisfit H b (uHat (k + 1)) (p k))`. -/
theorem nlRmmGksTwoSolves_objective_diff_eq
    (H : EuclideanSpace ℝ (Fin np) → Matrix (Fin m) (Fin n) ℝ) (Ψ : Matrix (Fin d) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (eps lam : ℝ) (uNext uHatNext : EuclideanSpace ℝ (Fin n))
    (p_k pNext : EuclideanSpace ℝ (Fin np)) :
    jointObjective H Ψ b eps lam uNext pNext - jointObjective H Ψ b eps lam uNext p_k =
      (dataMisfit H b uHatNext pNext - dataMisfit H b uHatNext p_k) +
        ((dataMisfit H b uNext pNext - dataMisfit H b uNext p_k) -
          (dataMisfit H b uHatNext pNext - dataMisfit H b uHatNext p_k)) := by
  rw [jointObjective_sub_eq_dataMisfit_sub]; ring

/-- **Fixed-parameter reduction of NL-RMM-GKS to linear RMM-GKS (Remark 4.2)**: when the forward
parameter trajectory is constant (`∀ k, p k = p₀`), the concrete RMM-GKS cycle trajectory
`traj := rmmgksRunSeq (fun k ↦ H (p k)) (fun _ ↦ Ψ) b eps lam s u₀ V₀` coincides with the
stationary trajectory `rmmgksRun (H p₀) Ψ b eps lam s u₀ V₀`, preserves basis membership,
produces an `IsEnlargeTrajectory` at every cycle, and decreases `jointObjective` monotonically. -/
theorem nlRmmGksTwoSolves_fixedParam_rmmgks {r : ℕ}
    (H : EuclideanSpace ℝ (Fin np) → Matrix (Fin m) (Fin n) ℝ) (Ψ : Matrix (Fin d) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {eps lam : ℝ} (heps : eps ≠ 0) (hlam : 0 ≤ lam)
    (p₀ : EuclideanSpace ℝ (Fin np)) (p : ℕ → EuclideanSpace ℝ (Fin np)) (hp : ∀ k, p k = p₀)
    (s : ℕ → ℕ) (u₀ : EuclideanSpace ℝ (Fin n)) (V₀ : Matrix (Fin n) (Fin (r + 2)) ℝ)
    (hu₀ : u₀ ∈ colSubspace V₀) :
    let traj := rmmgksRunSeq (fun k ↦ H (p k)) (fun _ ↦ Ψ) b eps lam s u₀ V₀
    traj = rmmgksRun (H p₀) Ψ b eps lam s u₀ V₀ ∧
      (∀ k, (traj k).1 ∈ colSubspace (traj k).2) ∧
      (∀ k, IsEnlargeTrajectory (H (p k)) Ψ b eps lam (colSubspace (traj k).2) (s k)
        (traj k).1 (traj (k + 1)).1) ∧
      (∀ k, jointObjective H Ψ b eps lam (traj k).1 (p k) =
        linearObjective (H p₀) Ψ b eps lam (traj k).1) ∧
      Antitone (fun k ↦ jointObjective H Ψ b eps lam (traj k).1 (p k)) := by
  intro traj
  have htraj_eq : traj = rmmgksRun (H p₀) Ψ b eps lam s u₀ V₀ := by
    rw [rmmgksRun_def]
    funext k
    exact rmmgksRunSeq_congr b eps lam s u₀ V₀ (fun j _ ↦ congrArg H (hp j)) (fun _ _ ↦ rfl)
  have hmem : ∀ k, (traj k).1 ∈ colSubspace (traj k).2 :=
    rmmgksRunSeq_mem_colSubspace (fun k ↦ H (p k)) (fun _ ↦ Ψ) b eps lam s u₀ V₀ hu₀
  have henl : ∀ k, IsEnlargeTrajectory (H (p k)) Ψ b eps lam (colSubspace (traj k).2) (s k)
      (traj k).1 (traj (k + 1)).1 :=
    rmmgksRunSeq_isEnlargeTrajectory (fun k ↦ H (p k)) (fun _ ↦ Ψ) b eps hlam s u₀ V₀ hu₀
  have heq : ∀ k, jointObjective H Ψ b eps lam (traj k).1 (p k) =
      linearObjective (H p₀) Ψ b eps lam (traj k).1 := fun k ↦ by
    rw [jointObjective_def, hp k]
  have hrmm := rmmgks_monotone (H p₀) Ψ b heps hlam s u₀ V₀ hu₀
  refine ⟨htraj_eq, hmem, henl, heq, fun i j hij ↦ ?_⟩
  dsimp only
  rw [heq i, heq j, htraj_eq]
  exact hrmm.2.2 hij

end HighRegStabilization

/-! ### 2. Streaming Measurement Partitioning (`sec:streaming_setup`) -/

section StreamingPartition

open scoped Matrix Matrix.Norms.L2Operator

/-- Full stacked streaming forward operator
$\mathbf{H}(\mathbf{p}) = [\mathbf{H}_1(\mathbf{p}); \ldots; \mathbf{H}_N(\mathbf{p})] \in
\mathbb{R}^{(\sum_j m_j) \times n}$ indexed via `finSigmaFinEquiv` (`sec:streaming_setup`,
eq. (213)). -/
def streamingForwardOp {N n np : ℕ} {m_blk : Fin N → ℕ}
    (H_blk : (j : Fin N) → EuclideanSpace ℝ (Fin np) → Matrix (Fin (m_blk j)) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin np)) : Matrix (Fin (∑ j, m_blk j)) (Fin n) ℝ :=
  Matrix.of fun idx c ↦
    let jb := finSigmaFinEquiv.symm idx
    H_blk jb.1 p jb.2 c

theorem streamingForwardOp_def {N n np : ℕ} {m_blk : Fin N → ℕ}
    (H_blk : (j : Fin N) → EuclideanSpace ℝ (Fin np) → Matrix (Fin (m_blk j)) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin np)) :
    streamingForwardOp H_blk p = Matrix.of fun idx c ↦
      H_blk (finSigmaFinEquiv.symm idx).1 p (finSigmaFinEquiv.symm idx).2 c := rfl

@[simp, grind =] theorem streamingForwardOp_apply_sigma {N n np : ℕ} {m_blk : Fin N → ℕ}
    (H_blk : (j : Fin N) → EuclideanSpace ℝ (Fin np) → Matrix (Fin (m_blk j)) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin np)) (j : Fin N) (i : Fin (m_blk j)) (c : Fin n) :
    streamingForwardOp H_blk p (finSigmaFinEquiv ⟨j, i⟩) c = H_blk j p i c := by
  rw [streamingForwardOp_def, Matrix.of_apply, finSigmaFinEquiv.symm_apply_apply]

/-- Full stacked streaming measurement vector $\mathbf{b} = [\mathbf{b}_1; \ldots; \mathbf{b}_N]
\in \mathbb{R}^{\sum_j m_j}$ (`sec:streaming_setup`, eq. (215)). -/
def streamingData {N : ℕ} {m_blk : Fin N → ℕ}
    (b_blk : (j : Fin N) → EuclideanSpace ℝ (Fin (m_blk j))) :
    EuclideanSpace ℝ (Fin (∑ j, m_blk j)) :=
  WithLp.toLp 2 fun idx ↦
    let jb := finSigmaFinEquiv.symm idx
    b_blk jb.1 jb.2

theorem streamingData_def {N : ℕ} {m_blk : Fin N → ℕ}
    (b_blk : (j : Fin N) → EuclideanSpace ℝ (Fin (m_blk j))) :
    streamingData b_blk = WithLp.toLp 2 fun idx ↦
      b_blk (finSigmaFinEquiv.symm idx).1 (finSigmaFinEquiv.symm idx).2 := rfl

@[simp, grind =] theorem streamingData_apply_sigma {N : ℕ} {m_blk : Fin N → ℕ}
    (b_blk : (j : Fin N) → EuclideanSpace ℝ (Fin (m_blk j))) (j : Fin N) (i : Fin (m_blk j)) :
    streamingData b_blk (finSigmaFinEquiv ⟨j, i⟩) = b_blk j i := by
  change (b_blk (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨j, i⟩)).1).ofLp
    (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨j, i⟩)).2 = (b_blk j).ofLp i
  rw [finSigmaFinEquiv.symm_apply_apply]

/-- Squared Euclidean norm of `streamingData b_blk` equals the sum of block squared norms. -/
theorem norm_streamingData_sq {N : ℕ} {m_blk : Fin N → ℕ}
    (b_blk : (j : Fin N) → EuclideanSpace ℝ (Fin (m_blk j))) :
    ‖streamingData b_blk‖ ^ 2 = ∑ j : Fin N, ‖b_blk j‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, ← finSigmaFinEquiv.sum_comp, ← Finset.univ_sigma_univ,
    Finset.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- Blockwise decomposition of the full data misfit:
$\mathrm{dataMisfit}(\mathbf{H}, \mathbf{b}, \mathbf{u}, \mathbf{p}) =
\sum_{j=1}^N \mathrm{dataMisfit}(\mathbf{H}_j, \mathbf{b}_j, \mathbf{u}, \mathbf{p})$. -/
theorem dataMisfit_streaming_eq_sum {N n np : ℕ} {m_blk : Fin N → ℕ}
    (H_blk : (j : Fin N) → EuclideanSpace ℝ (Fin np) → Matrix (Fin (m_blk j)) (Fin n) ℝ)
    (b_blk : (j : Fin N) → EuclideanSpace ℝ (Fin (m_blk j)))
    (u : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin np)) :
    dataMisfit (streamingForwardOp H_blk) (streamingData b_blk) u p =
      ∑ j : Fin N, dataMisfit (H_blk j) (b_blk j) u p := by
  rw [dataMisfit_apply, EuclideanSpace.real_norm_sq_eq, ← finSigmaFinEquiv.sum_comp,
    ← Finset.univ_sigma_univ, Finset.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [dataMisfit_apply, EuclideanSpace.real_norm_sq_eq]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Decomposition of the full `jointObjective` across streaming measurement blocks. -/
theorem jointObjective_streaming_eq {N n d np : ℕ} {m_blk : Fin N → ℕ}
    (H_blk : (j : Fin N) → EuclideanSpace ℝ (Fin np) → Matrix (Fin (m_blk j)) (Fin n) ℝ)
    (Ψ : Matrix (Fin d) (Fin n) ℝ)
    (b_blk : (j : Fin N) → EuclideanSpace ℝ (Fin (m_blk j)))
    (eps lam : ℝ) (u : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin np)) :
    jointObjective (streamingForwardOp H_blk) Ψ (streamingData b_blk) eps lam u p =
      (∑ j : Fin N, dataMisfit (H_blk j) (b_blk j) u p) +
        lam * smoothedL1Penalty eps (Ψ *ᵥ u.ofLp) := by
  rw [jointObjective_def, linearObjective_def, ← dataMisfit_apply, dataMisfit_streaming_eq_sum]

private noncomputable def assembleStreamingMat {N n : ℕ} {m_blk : Fin N → ℕ}
    (F : (j : Fin N) → Matrix (Fin (m_blk j)) (Fin n) ℝ) :
    Matrix (Fin (∑ j, m_blk j)) (Fin n) ℝ :=
  Matrix.of fun idx c ↦ F (finSigmaFinEquiv.symm idx).1 (finSigmaFinEquiv.symm idx).2 c

@[simp] private lemma assembleStreamingMat_apply_sigma {N n : ℕ} {m_blk : Fin N → ℕ}
    (F : (j : Fin N) → Matrix (Fin (m_blk j)) (Fin n) ℝ)
    (j : Fin N) (i : Fin (m_blk j)) (c : Fin n) :
    assembleStreamingMat F (finSigmaFinEquiv ⟨j, i⟩) c = F j i c := by
  rw [assembleStreamingMat, Matrix.of_apply, finSigmaFinEquiv.symm_apply_apply]

private lemma l2_opNorm_assembleStreamingMat_le {N n : ℕ} {m_blk : Fin N → ℕ}
    (F : (j : Fin N) → Matrix (Fin (m_blk j)) (Fin n) ℝ) {C : Fin N → ℝ}
    (hF : ∀ j, ‖F j‖ ≤ C j) :
    ‖assembleStreamingMat F‖ ≤ Real.sqrt (∑ j : Fin N, (C j) ^ 2) := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))).mp ?_
  have hsplit : ‖(assembleStreamingMat F).toEuclideanLin x‖ ^ 2 =
      ∑ j : Fin N, ‖(F j).toEuclideanLin x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, ← finSigmaFinEquiv.sum_comp, ← Finset.univ_sigma_univ,
      Finset.sum_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  change ‖(assembleStreamingMat F).toEuclideanLin x‖ ^ 2 ≤ _
  calc ‖(assembleStreamingMat F).toEuclideanLin x‖ ^ 2
      = ∑ j : Fin N, ‖(F j).toEuclideanLin x‖ ^ 2 := hsplit
    _ ≤ ∑ j : Fin N, (C j * ‖x‖) ^ 2 := Finset.sum_le_sum fun j _ ↦
          pow_le_pow_left₀ (norm_nonneg _)
            ((Matrix.l2_opNorm_mulVec (F j) x).trans
              (mul_le_mul_of_nonneg_right (hF j) (norm_nonneg x))) 2
    _ = (Real.sqrt (∑ j : Fin N, (C j) ^ 2) * ‖x‖) ^ 2 := by
          simp_rw [mul_pow, ← Finset.sum_mul]
          rw [Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg (C j))]

private noncomputable def assembleStreamingCLM {N n : ℕ} (m_blk : Fin N → ℕ) :
    ((j : Fin N) → Matrix (Fin (m_blk j)) (Fin n) ℝ) →L[ℝ] Matrix (Fin (∑ j, m_blk j)) (Fin n) ℝ :=
  LinearMap.mkContinuous
    { toFun := assembleStreamingMat
      map_add' := fun F G ↦ by ext idx c; simp [assembleStreamingMat]
      map_smul' := fun r F ↦ by ext idx c; simp [assembleStreamingMat] }
    (Real.sqrt N) fun F ↦ by
      refine (l2_opNorm_assembleStreamingMat_le F fun j ↦ norm_le_pi_norm F j).trans_eq ?_
      simp [Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq (norm_nonneg F)]

/-- Spectral norm bound for `streamingForwardOp`: if $\|\mathbf{H}_j(\mathbf{p})\|_2 \le C_j$ for
every block $j$, then $\|\mathbf{H}(\mathbf{p})\|_2 \le \sqrt{\sum_j C_j^2}$. -/
theorem l2_opNorm_streamingForwardOp_le {N n np : ℕ} {m_blk : Fin N → ℕ}
    (H_blk : (j : Fin N) → EuclideanSpace ℝ (Fin np) → Matrix (Fin (m_blk j)) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin np)) {C : Fin N → ℝ}
    (hH : ∀ j, ‖H_blk j p‖ ≤ C j) :
    ‖streamingForwardOp H_blk p‖ ≤ Real.sqrt (∑ j : Fin N, (C j) ^ 2) :=
  l2_opNorm_assembleStreamingMat_le (fun j ↦ H_blk j p) hH

private lemma hasFDerivAt_streamingForwardOp {N n np : ℕ} {m_blk : Fin N → ℕ}
    {H_blk : (j : Fin N) → EuclideanSpace ℝ (Fin np) → Matrix (Fin (m_blk j)) (Fin n) ℝ}
    {DH_blk : (j : Fin N) → EuclideanSpace ℝ (Fin np) →L[ℝ] Matrix (Fin (m_blk j)) (Fin n) ℝ}
    {p : EuclideanSpace ℝ (Fin np)} (hH : ∀ j, HasFDerivAt (H_blk j) (DH_blk j) p) :
    HasFDerivAt (streamingForwardOp H_blk)
      ((assembleStreamingCLM m_blk).comp (ContinuousLinearMap.pi DH_blk)) p :=
  (assembleStreamingCLM m_blk).hasFDerivAt.comp p (hasFDerivAt_pi.mpr hH)

/-- Blockwise formula for `partialForwardOp` of `streamingForwardOp`. -/
theorem partialForwardOp_streaming {N n np : ℕ} {m_blk : Fin N → ℕ}
    {H_blk : (j : Fin N) → EuclideanSpace ℝ (Fin np) → Matrix (Fin (m_blk j)) (Fin n) ℝ}
    {p : EuclideanSpace ℝ (Fin np)} (hH : ∀ j, DifferentiableAt ℝ (H_blk j) p) (k : Fin np) :
    partialForwardOp (streamingForwardOp H_blk) p k =
      streamingForwardOp (fun j _ ↦ partialForwardOp (H_blk j) p k) p := by
  have hfd := hasFDerivAt_streamingForwardOp fun j ↦ (hH j).hasFDerivAt
  rw [partialForwardOp_def, hfd.fderiv]
  ext idx c; rfl

/-- Parameter gradient of the full streaming misfit equals the sum of block parameter gradients:
$\nabla_{\mathbf{p}}\mathrm{dataMisfit}(\mathbf{H}, \mathbf{b}, \mathbf{u}, \mathbf{p}) =
\sum_{j=1}^N \nabla_{\mathbf{p}}\mathrm{dataMisfit}(\mathbf{H}_j, \mathbf{b}_j, \mathbf{u},
\mathbf{p})$. -/
theorem paramMisfitGrad_streaming_eq_sum {N n np : ℕ} {m_blk : Fin N → ℕ}
    {H_blk : (j : Fin N) → EuclideanSpace ℝ (Fin np) → Matrix (Fin (m_blk j)) (Fin n) ℝ}
    (b_blk : (j : Fin N) → EuclideanSpace ℝ (Fin (m_blk j)))
    (u : EuclideanSpace ℝ (Fin n)) {p : EuclideanSpace ℝ (Fin np)}
    (hH : ∀ j, DifferentiableAt ℝ (H_blk j) p) :
    paramMisfitGrad (streamingForwardOp H_blk) (streamingData b_blk) u p =
      ∑ j : Fin N, paramMisfitGrad (H_blk j) (b_blk j) u p := by
  ext k
  rw [paramMisfitGrad_apply_eq_inner, partialForwardOp_streaming hH k, WithLp.ofLp_sum,
    Finset.sum_apply]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [← finSigmaFinEquiv.sum_comp, ← Finset.univ_sigma_univ, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj := paramMisfitGrad_apply_eq_inner (H_blk j) (b_blk j) u p k
  change _ = (paramMisfitGrad (H_blk j) (b_blk j) u p) k
  rw [hj]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Transfer of `HasBoundedSecondDeriv` from individual measurement blocks `H_blk j` to the full
stacked operator `streamingForwardOp H_blk`. -/
theorem hasBoundedSecondDeriv_streaming {N n np : ℕ} [NeZero N] {m_blk : Fin N → ℕ}
    {H_blk : (j : Fin N) → EuclideanSpace ℝ (Fin np) → Matrix (Fin (m_blk j)) (Fin n) ℝ}
    {C_H C_HH : ℝ} (hH : ∀ j, HasBoundedSecondDeriv (H_blk j) C_H C_HH) :
    HasBoundedSecondDeriv (streamingForwardOp H_blk)
      (Real.sqrt N * C_H) (Real.sqrt N * C_HH) := by
  have h0 : Fin N := ⟨0, NeZero.pos N⟩
  obtain ⟨_, hCH, hCHH, _, _⟩ := hasBoundedSecondDeriv_iff.mp (hH h0)
  have hN_pos : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  have hcd : ContDiff ℝ 2 (streamingForwardOp H_blk) :=
    (assembleStreamingCLM m_blk).contDiff.comp
      (contDiff_pi.mpr fun j ↦ (hasBoundedSecondDeriv_iff.mp (hH j)).1)
  have hdiff1 : ∀ j p, DifferentiableAt ℝ (H_blk j) p := fun j p ↦
    ((hasBoundedSecondDeriv_iff.mp (hH j)).1.differentiable (by norm_num)) p
  have hpart2 : ∀ p k l, partial2ForwardOp (streamingForwardOp H_blk) p k l =
      assembleStreamingMat (fun j ↦ partial2ForwardOp (H_blk j) p k l) := fun p k l ↦ by
    have hfun : (fun q ↦ partialForwardOp (streamingForwardOp H_blk) q k) =
        streamingForwardOp (fun j q ↦ partialForwardOp (H_blk j) q k) :=
      funext fun q ↦ partialForwardOp_streaming (fun j ↦ hdiff1 j q) k
    have hdiff_p : ∀ j, DifferentiableAt ℝ (fun q ↦ partialForwardOp (H_blk j) q k) p := fun j ↦ by
      have hcd_j := (hasBoundedSecondDeriv_iff.mp (hH j)).1
      exact (((hcd_j.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero) p).clm_apply
        (differentiableAt_const _)
    have hfd2 := hasFDerivAt_streamingForwardOp fun j ↦ (hdiff_p j).hasFDerivAt
    rw [partial2ForwardOp_def, hfun, hfd2.fderiv]
    ext idx c; rfl
  refine hasBoundedSecondDeriv_iff.mpr ⟨hcd, mul_pos hN_pos hCH, mul_pos hN_pos hCHH,
    fun p k ↦ ?_, fun p k l ↦ ?_⟩
  · have h1 : partialForwardOp (streamingForwardOp H_blk) p k =
        assembleStreamingMat (fun j ↦ partialForwardOp (H_blk j) p k) :=
      partialForwardOp_streaming (fun j ↦ hdiff1 j p) k
    rw [h1]
    refine (l2_opNorm_assembleStreamingMat_le _
      (fun j ↦ (hasBoundedSecondDeriv_iff.mp (hH j)).2.2.2.1 p k)).trans_eq ?_
    simp [Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq hCH.le]
  · rw [hpart2 p k l]
    refine (l2_opNorm_assembleStreamingMat_le _
      (fun j ↦ (hasBoundedSecondDeriv_iff.mp (hH j)).2.2.2.2 p k l)).trans_eq ?_
    simp [Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq hCHH.le]

/-- Transfer of `HasBoundedOnBall` from individual measurement blocks `H_blk j` to the full stacked
operator `streamingForwardOp H_blk`. -/
theorem hasBoundedOnBall_streaming {N n np : ℕ} [NeZero N] {m_blk : Fin N → ℕ}
    {H_blk : (j : Fin N) → EuclideanSpace ℝ (Fin np) → Matrix (Fin (m_blk j)) (Fin n) ℝ}
    {R_p C_Hop : ℝ} (hB : ∀ j, HasBoundedOnBall (H_blk j) R_p C_Hop) :
    HasBoundedOnBall (streamingForwardOp H_blk) R_p (Real.sqrt N * C_Hop) := by
  have h0 : Fin N := ⟨0, NeZero.pos N⟩
  obtain ⟨hRp, hCHop, _⟩ := hasBoundedOnBall_iff.mp (hB h0)
  have hN_pos : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  refine hasBoundedOnBall_iff.mpr ⟨hRp, mul_pos hN_pos hCHop, fun p hp ↦ ?_⟩
  refine (l2_opNorm_streamingForwardOp_le H_blk p
    (fun j ↦ (hasBoundedOnBall_iff.mp (hB j)).2.2 p hp)).trans_eq ?_
  simp [Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq hCHop.le]

end StreamingPartition

/-! ### 3. Streaming NL-RMM-GKS (`alg:s_nl_rmmgks_final`), Memory Bounds, and Grid Search -/

section StreamingAlgorithm

open scoped Matrix Matrix.Norms.L2Operator

/-- **Basis carry-over across blocks and passes in `s-NL-RMM-GKS` (`alg:s_nl_rmmgks_final`)**:
when each block $j \in \{0, \ldots, N - 1\}$ updates the compressed basis via `compressStep` on
`uPass pass (Fin.succ j)` and pass `pass + 1` initializes with the final triple `(u^{(N)}, p^{(N)},
V^{(N)})` of pass `pass`, every carried image iterate lies in its carried compressed basis. -/
theorem sNlRmmGks_basis_mem {P N n kMax r : ℕ}
    (uPass : Fin P → Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (VPass : Fin P → Fin (N + 1) → Matrix (Fin n) (Fin (r + 1)) ℝ)
    (V_max : Fin P → Fin N → Matrix (Fin n) (Fin kMax) ℝ)
    (W : Fin P → Fin N → Matrix (Fin kMax) (Fin r) ℝ)
    (hu0 : ∀ hP : 0 < P, uPass ⟨0, hP⟩ 0 ∈ colSubspace (VPass ⟨0, hP⟩ 0))
    (hBlock : ∀ (s : Fin P) (j : Fin N),
      VPass s (Fin.succ j) = compressStep (V_max s j) (W s j) (uPass s (Fin.succ j)))
    (hCarry : ∀ (s : ℕ) (hs : s + 1 < P),
      uPass ⟨s + 1, hs⟩ 0 = uPass ⟨s, Nat.lt_of_succ_lt hs⟩ (Fin.last N) ∧
        VPass ⟨s + 1, hs⟩ 0 = VPass ⟨s, Nat.lt_of_succ_lt hs⟩ (Fin.last N)) :
    ∀ (s : Fin P) (j : Fin (N + 1)), uPass s j ∈ colSubspace (VPass s j) := by
  have hind : ∀ (s : ℕ) (hs : s < P) (j : Fin (N + 1)),
      uPass ⟨s, hs⟩ j ∈ colSubspace (VPass ⟨s, hs⟩ j) := by
    intro s; induction s with
    | zero =>
      intro hs j
      refine Fin.induction (hu0 hs) (fun k _ ↦ ?_) j
      rw [hBlock ⟨0, hs⟩ k]
      exact (compressStep_mem_colSubspace _ _ _).2
    | succ s ih =>
      intro hs j
      have h0 : uPass ⟨s + 1, hs⟩ 0 ∈ colSubspace (VPass ⟨s + 1, hs⟩ 0) := by
        rw [(hCarry s hs).1, (hCarry s hs).2]
        exact ih (Nat.lt_of_succ_lt hs) (Fin.last N)
      refine Fin.induction h0 (fun k _ ↦ ?_) j
      rw [hBlock ⟨s + 1, hs⟩ k]
      exact (compressStep_mem_colSubspace _ _ _).2
  exact fun ⟨s, hs⟩ j ↦ hind s hs j

/-- **Per-block joint-objective sufficient decrease in unstabilized `s-NL-RMM-GKS`**: within each
block $j$, an MM subspace image update followed by a damped Gauss–Newton Armijo parameter update on
$(\mathbf{H}_j, \mathbf{b}_j)$ strictly decreases the $j$-th block objective
`jointObjective (H_blk j) Ψ (b_blk j) eps (lam j)`. -/
theorem sNlRmmGks_block_descent {N n d np : ℕ} {m_blk : Fin N → ℕ}
    (H_blk : (j : Fin N) → EuclideanSpace ℝ (Fin np) → Matrix (Fin (m_blk j)) (Fin n) ℝ)
    (Ψ : Matrix (Fin d) (Fin n) ℝ)
    (b_blk : (j : Fin N) → EuclideanSpace ℝ (Fin (m_blk j)))
    {eps : ℝ} (heps : 0 < eps) {lam : Fin N → ℝ} (hlam : ∀ j, 0 ≤ lam j)
    (j : Fin N) {S : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {uPrev uCurr : EuclideanSpace ℝ (Fin n)} {pPrev : EuclideanSpace ℝ (Fin np)}
    {J : Matrix (Fin np) (Fin np) ℝ} {muBar gammaMin gammaMax alphaBar beta c1 alphaMin : ℝ}
    (hu_mem : uPrev ∈ S)
    (hr_mem : linearObjectiveGrad (H_blk j pPrev) Ψ (b_blk j) eps (lam j) uPrev ∈ S)
    (hu_min : IsMinOn (quadraticMajorant (H_blk j pPrev) Ψ (b_blk j) eps (lam j) uPrev) S uCurr)
    (hmuBar : 0 < muBar) (hM : ‖majorantHessian (H_blk j pPrev) Ψ eps (lam j) uPrev‖ ≤ muBar)
    (hH : DifferentiableAt ℝ (H_blk j) pPrev)
    (hJ : HasLoewnerConditioning (fun _ ↦ J) gammaMin gammaMax)
    (hAlpha : 0 < alphaBar) (hBeta0 : 0 < beta) (hBeta1 : beta < 1)
    (hc1_0 : 0 ≤ c1) (hc1_1 : c1 < 1) (hAlphaMin0 : 0 < alphaMin)
    (hAlphaMin : alphaMin ≤ armijoStepParam (dataMisfit (H_blk j) (b_blk j) uCurr) pPrev
      (gaussNewtonDir J (paramMisfitGrad (H_blk j) (b_blk j) uCurr pPrev)) alphaBar beta c1
      (paramMisfitGrad (H_blk j) (b_blk j) uCurr pPrev)) :
    let g_u := linearObjectiveGrad (H_blk j pPrev) Ψ (b_blk j) eps (lam j) uPrev
    let g_p := paramMisfitGrad (H_blk j) (b_blk j) uCurr pPrev
    let d_p := gaussNewtonDir J g_p
    let alpha := armijoStepParam (dataMisfit (H_blk j) (b_blk j) uCurr) pPrev d_p alphaBar beta c1
      g_p
    jointObjective (H_blk j) Ψ (b_blk j) eps (lam j) uCurr (pPrev + alpha • d_p) ≤
      jointObjective (H_blk j) Ψ (b_blk j) eps (lam j) uPrev pPrev -
        ‖g_u‖ ^ 2 / (2 * muBar) - (c1 * alphaMin / gammaMax) * ‖g_p‖ ^ 2 := by
  intro g_u g_p d_p alpha
  have hu_desc := jointObjective_u_descent_of_isMinOn (H := H_blk j) hu_mem hr_mem hu_min
    heps (hlam j) hmuBar hM
  have hp_desc := jointObjective_p_descent_of_armijo (H := H_blk j) Ψ (b_blk j) eps (lam j) uCurr
    hH hJ hAlpha hBeta0 hBeta1 hc1_0 hc1_1 hAlphaMin0 hAlphaMin
  dsimp only at hp_desc; linarith

/-- **Fixed-parameter reduction of `s-NL-RMM-GKS` to linear `s-RMM-GKS` (`sec:streaming`)**: when
the parameter sequence across blocks is fixed (`∀ j, pStream j = p₀`), the concrete streaming
trajectory `stream := sRmmgksRun (fun j ↦ H_blk j (pStream (Fin.castSucc j))) ...` coincides with
`sRmmgksRun (fun j ↦ H_blk j p₀) ...`, preserves basis membership across blocks, produces
concrete `IsEnlargeTrajectory` witnesses on every inner cycle, and decreases block objectives. -/
theorem sNlRmmGks_fixedParam_sRmmgks {N n d np r : ℕ} {m_blk : Fin N → ℕ}
    (H_blk : (j : Fin N) → EuclideanSpace ℝ (Fin np) → Matrix (Fin (m_blk j)) (Fin n) ℝ)
    (Ψ : Matrix (Fin d) (Fin n) ℝ)
    (b_blk : (j : Fin N) → EuclideanSpace ℝ (Fin (m_blk j))) {eps : ℝ} (heps : eps ≠ 0)
    {lam : Fin N → ℝ} (hlam : ∀ j, 0 ≤ lam j)
    (p₀ : EuclideanSpace ℝ (Fin np)) (pStream : Fin (N + 1) → EuclideanSpace ℝ (Fin np))
    (hp : ∀ j, pStream j = p₀)
    (c : Fin N → ℕ) (sCycle : Fin N → ℕ → ℕ) (u₀ : EuclideanSpace ℝ (Fin n))
    (V₀ : Matrix (Fin n) (Fin (r + 1)) ℝ) (hu₀ : u₀ ∈ colSubspace V₀) :
    let stream :=
      sRmmgksRun (fun j ↦ H_blk j (pStream (Fin.castSucc j))) Ψ b_blk eps lam c sCycle u₀ V₀
    let cycle := sRmmgksBlockCycle
      (fun j ↦ H_blk j (pStream (Fin.castSucc j))) Ψ b_blk eps lam c sCycle u₀ V₀
    stream = sRmmgksRun (fun j ↦ H_blk j p₀) Ψ b_blk eps lam c sCycle u₀ V₀ ∧
      (∀ j : Fin (N + 1), (stream j).1 ∈ colSubspace (stream j).2) ∧
      (∀ j : Fin N, ∀ i : Fin (c j),
        IsEnlargeTrajectory (H_blk j (pStream (Fin.castSucc j))) Ψ (b_blk j) eps (lam j)
          (colSubspace (cycle j (Fin.castSucc i)).2) (sCycle j i.1)
          (cycle j (Fin.castSucc i)).1 (cycle j (Fin.succ i)).1) ∧
      ∀ j : Fin N,
        jointObjective (H_blk j) Ψ (b_blk j) eps (lam j)
            (stream (Fin.succ j)).1 (pStream (Fin.succ j)) ≤
          jointObjective (H_blk j) Ψ (b_blk j) eps (lam j)
            (stream (Fin.castSucc j)).1 (pStream (Fin.castSucc j)) := by
  intro stream cycle
  have hstream_eq : stream = sRmmgksRun (fun j ↦ H_blk j p₀) Ψ b_blk eps lam c sCycle u₀ V₀ :=
    funext fun j ↦ sRmmgksRun_congr Ψ b_blk eps lam c sCycle u₀ V₀
      fun i _ ↦ congrArg (H_blk i) (hp (Fin.castSucc i))
  have hs := sRmmgks_block_monotone
    (fun j ↦ H_blk j (pStream (Fin.castSucc j))) Ψ b_blk heps hlam c sCycle u₀ V₀ hu₀
  refine ⟨hstream_eq, hs.1, fun j ↦ (hs.2 j).1, fun j ↦ ?_⟩
  rw [jointObjective_def, jointObjective_def, hp (Fin.succ j), ← hp (Fin.castSucc j)]
  exact (hs.2 j).2.2

/-- **Bounded subspace dimension independent of $N$ and pass count (`sec:complexity`)**: for any
basis matrix $V \in \mathbb{R}^{n \times \ell}$ with $\ell \le k_{\max}$,
`Module.finrank ℝ (colSubspace V) ≤ kMax`. -/
theorem sNlRmmGks_subspace_dim_le {n l kMax : ℕ} (V : Matrix (Fin n) (Fin l) ℝ) (hl : l ≤ kMax) :
    Module.finrank ℝ (colSubspace V) ≤ kMax := by
  rw [colSubspace_def]
  exact LinearMap.finrank_range_le V.toEuclideanLin |>.trans
    (by simpa [finrank_euclideanSpace_fin] using hl)

/-- **Coarse grid-search parameter initialization (`sec:experiments`)**: on any nonempty finite
candidate grid $G \subseteq \mathbb{R}^{n_p}$ and initial basis $V_0 \in \mathbb{R}^{n \times
\ell_0}$, there exists a candidate $\mathbf{p}^* \in G$ minimizing the reduced subspace
least-squares residual $\inf_{\mathbf{z}} \|\mathbf{H}(\mathbf{p})\mathbf{V}_0\mathbf{z} -
\mathbf{b}\|_2^2$, and its reduced least-squares problem admits an exact minimizer
$\mathbf{z}^* \in \mathbb{R}^{\ell_0}$. -/
theorem exists_finset_argmin_reducedMisfit {m n l₀ np : ℕ}
    (H : EuclideanSpace ℝ (Fin np) → Matrix (Fin m) (Fin n) ℝ)
    (V₀ : Matrix (Fin n) (Fin l₀) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {G : Finset (EuclideanSpace ℝ (Fin np))} (hG : G.Nonempty) :
    ∃ (pStar : EuclideanSpace ℝ (Fin np)) (zStar : EuclideanSpace ℝ (Fin l₀)),
      pStar ∈ G ∧ (H pStar * V₀).IsLeastSquaresSol b zStar ∧
      ∀ p ∈ G, ∀ z : EuclideanSpace ℝ (Fin l₀),
        ‖(H pStar * V₀).toEuclideanLin zStar - b‖ ≤ ‖(H p * V₀).toEuclideanLin z - b‖ := by
  let zOf : EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin l₀) :=
    fun p ↦ (H p * V₀).pinv.toEuclideanLin b
  have hzOf : ∀ p, (H p * V₀).IsLeastSquaresSol b (zOf p) :=
    fun p ↦ (H p * V₀).isLeastSquaresSol_pinv b
  obtain ⟨pStar, hpStar, hmin⟩ :=
    G.exists_min_image (fun p ↦ ‖(H p * V₀).toEuclideanLin (zOf p) - b‖) hG
  refine ⟨pStar, zOf pStar, hpStar, hzOf pStar, fun p hp z ↦ ?_⟩
  exact (hmin p hp).trans ((Matrix.isLeastSquaresSol_iff.mp (hzOf p)) z)

end StreamingAlgorithm

/-! ### 4. Concrete Non-Degenerate Streaming Witness -/

section StreamingWitness

open scoped Matrix Matrix.Norms.L2Operator

/-- Concrete non-degenerate `N = 2` streaming witness verifying `streamingForwardOp`,
`streamingData`, `dataMisfit_streaming_eq_sum`, `paramMisfitGrad_streaming_eq_sum`,
`hasBoundedSecondDeriv_streaming`, `hasBoundedOnBall_streaming`, `sNlRmmGks_subspace_dim_le`,
`exists_finset_argmin_reducedMisfit`, `nlRmmGksTwoSolves_fixedParam_rmmgks`, and
`sNlRmmGks_fixedParam_sRmmgks` on two distinct $C^2$ trigonometric measurement blocks. -/
theorem exists_streaming_witness :
    ∃ (H_blk : (j : Fin 2) → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 2) ℝ)
      (b_blk : (j : Fin 2) → EuclideanSpace ℝ (Fin 1))
      (u : EuclideanSpace ℝ (Fin 2)) (p₀ : EuclideanSpace ℝ (Fin 1))
      (V₀ : Matrix (Fin 2) (Fin 1) ℝ) (G : Finset (EuclideanSpace ℝ (Fin 1)))
      (Ψ : Matrix (Fin 2) (Fin 2) ℝ) (VInit : Matrix (Fin 2) (Fin 2) ℝ)
      (uInit : EuclideanSpace ℝ (Fin 2)),
      (∀ j, HasBoundedSecondDeriv (H_blk j) 1 1 ∧ HasBoundedOnBall (H_blk j) 1 2) ∧
      HasBoundedSecondDeriv (streamingForwardOp H_blk) (Real.sqrt 2 * 1) (Real.sqrt 2 * 1) ∧
      HasBoundedOnBall (streamingForwardOp H_blk) 1 (Real.sqrt 2 * 2) ∧
      dataMisfit (streamingForwardOp H_blk) (streamingData b_blk) u p₀ =
        ∑ j : Fin 2, dataMisfit (H_blk j) (b_blk j) u p₀ ∧
      paramMisfitGrad (streamingForwardOp H_blk) (streamingData b_blk) u p₀ =
        ∑ j : Fin 2, paramMisfitGrad (H_blk j) (b_blk j) u p₀ ∧
      paramMisfitGrad (streamingForwardOp H_blk) (streamingData b_blk) u p₀ ≠ 0 ∧
      Module.finrank ℝ (colSubspace V₀) ≤ 1 ∧
      (∃ pStar zStar, pStar ∈ G ∧
        (streamingForwardOp H_blk pStar * V₀).IsLeastSquaresSol (streamingData b_blk) zStar) ∧
      (let traj := rmmgksRunSeq (fun _ ↦ streamingForwardOp H_blk p₀) (fun _ ↦ Ψ)
        (streamingData b_blk) 1 1 (fun _ ↦ 1) u VInit
       traj = rmmgksRun (streamingForwardOp H_blk p₀) Ψ (streamingData b_blk) 1 1
         (fun _ ↦ 1) u VInit ∧
         (∀ k, (traj k).1 ∈ colSubspace (traj k).2) ∧
         (∀ k, IsEnlargeTrajectory (streamingForwardOp H_blk p₀) Ψ (streamingData b_blk) 1 1
           (colSubspace (traj k).2) 1 (traj k).1 (traj (k + 1)).1) ∧
         (∀ k, jointObjective (streamingForwardOp H_blk) Ψ (streamingData b_blk) 1 1
             (traj k).1 p₀ =
           linearObjective (streamingForwardOp H_blk p₀) Ψ (streamingData b_blk) 1 1 (traj k).1) ∧
         Antitone (fun k ↦ jointObjective (streamingForwardOp H_blk) Ψ
           (streamingData b_blk) 1 1 (traj k).1 p₀)) ∧
      (let stream := sRmmgksRun (fun j ↦ H_blk j p₀) Ψ b_blk 1 (fun _ ↦ 1)
        (fun _ ↦ 1) (fun _ _ ↦ 1) uInit V₀
       let cycle := sRmmgksBlockCycle (fun j ↦ H_blk j p₀) Ψ b_blk 1 (fun _ ↦ 1)
        (fun _ ↦ 1) (fun _ _ ↦ 1) uInit V₀
       stream = sRmmgksRun (fun j ↦ H_blk j p₀) Ψ b_blk 1 (fun _ ↦ 1)
         (fun _ ↦ 1) (fun _ _ ↦ 1) uInit V₀ ∧
         (∀ j : Fin 3, (stream j).1 ∈ colSubspace (stream j).2) ∧
         (∀ j : Fin 2, ∀ i : Fin 1,
           IsEnlargeTrajectory (H_blk j p₀) Ψ (b_blk j) 1 1
             (colSubspace (cycle j (Fin.castSucc i)).2) 1
             (cycle j (Fin.castSucc i)).1 (cycle j (Fin.succ i)).1) ∧
         ∀ j : Fin 2,
           jointObjective (H_blk j) Ψ (b_blk j) 1 1 (stream (Fin.succ j)).1 p₀ ≤
             jointObjective (H_blk j) Ψ (b_blk j) 1 1 (stream (Fin.castSucc j)).1 p₀) := by
  let erow : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ :=
    fun j ↦ Matrix.of fun _ c ↦ if c = j then (1 : ℝ) else 0
  let H_blk : (j : Fin 2) → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 2) ℝ :=
    fun j p ↦ erow j + Real.sin (p 0) • erow j
  let b_blk : (j : Fin 2) → EuclideanSpace ℝ (Fin 1) :=
    fun _ ↦ WithLp.toLp 2 fun _ ↦ (2 : ℝ)
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let p₀ : EuclideanSpace ℝ (Fin 1) := 0
  let V₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun c _ ↦ if c = 0 then 1 else 0
  let G : Finset (EuclideanSpace ℝ (Fin 1)) := {0, EuclideanSpace.single 0 1}
  let Ψ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let VInit : Matrix (Fin 2) (Fin 2) ℝ := 1
  let uInit : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let proj0 := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0
  have herow_norm : ∀ j : Fin 2, ‖erow j‖ ≤ 1 := fun j ↦ by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (by linarith [norm_nonneg x])).mp ?_
    rw [one_mul, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
    fin_cases j <;> simp [erow, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    · nlinarith [sq_nonneg (x 1)]
    · nlinarith [sq_nonneg (x 0)]
  have hblk_reg : ∀ j : Fin 2,
      HasBoundedSecondDeriv (H_blk j) 1 1 ∧ HasBoundedOnBall (H_blk j) 1 2 ∧
        DifferentiableAt ℝ (H_blk j) p₀ ∧ partialForwardOp (H_blk j) p₀ 0 = erow j := fun j ↦ by
    have hfd : ∀ q : EuclideanSpace ℝ (Fin 1), HasFDerivAt (H_blk j)
        ((Real.cos (q 0) • proj0).smulRight (erow j)) q := fun q ↦ by
      have hsin :=
        ((Real.hasDerivAt_sin (q 0)).comp_hasFDerivAt q proj0.hasFDerivAt).smul_const (erow j)
      exact ((hasFDerivAt_const (erow j) q).add hsin).congr_fderiv (zero_add _)
    have hpart : ∀ q (k : Fin 1), partialForwardOp (H_blk j) q k = Real.cos (q 0) • erow j :=
      fun q k ↦ by
        obtain rfl : k = 0 := Fin.eq_zero k
        rw [partialForwardOp_def, (hfd q).fderiv]; simp [proj0, EuclideanSpace.single]
    have hpart2 : ∀ q (k l : Fin 1),
        partial2ForwardOp (H_blk j) q k l = (-Real.sin (q 0)) • erow j := fun q k l ↦ by
      obtain rfl : k = 0 := Fin.eq_zero k; obtain rfl : l = 0 := Fin.eq_zero l
      rw [partial2ForwardOp_def, show (fun z ↦ partialForwardOp (H_blk j) z 0) =
          fun z ↦ (Real.cos ∘ proj0) z • erow j from funext fun z ↦ hpart z 0,
        (((Real.hasDerivAt_cos (q 0)).comp_hasFDerivAt q proj0.hasFDerivAt).smul_const
          (erow j)).fderiv]
      simp [proj0, EuclideanSpace.single]
    refine ⟨hasBoundedSecondDeriv_iff.mpr
      ⟨contDiff_const.add ((Real.contDiff_sin.comp proj0.contDiff).smul contDiff_const),
       one_pos, one_pos,
       fun q k ↦ by
         rw [hpart q k, norm_smul, Real.norm_eq_abs]
         exact (mul_le_mul (Real.abs_cos_le_one _) (herow_norm j) (norm_nonneg _)
           zero_le_one).trans_eq (one_mul 1),
       fun q k l ↦ by
         rw [hpart2 q k l, norm_smul, Real.norm_eq_abs, abs_neg]
         exact (mul_le_mul (Real.abs_sin_le_one _) (herow_norm j) (norm_nonneg _)
           zero_le_one).trans_eq (one_mul 1)⟩,
      hasBoundedOnBall_iff.mpr ⟨one_pos, by norm_num, fun q _ ↦ ?_⟩,
      (hfd p₀).differentiableAt, by simpa [p₀] using hpart p₀ 0⟩
    calc ‖H_blk j q‖
        ≤ ‖erow j‖ + ‖Real.sin (q 0) • erow j‖ := norm_add_le _ _
      _ ≤ 1 + 1 * 1 := by
          rw [norm_smul, Real.norm_eq_abs]
          exact add_le_add (herow_norm j)
            (mul_le_mul (Real.abs_sin_le_one _) (herow_norm j) (norm_nonneg _) zero_le_one)
      _ = 2 := by norm_num
  have hsd := hasBoundedSecondDeriv_streaming fun j ↦ (hblk_reg j).1
  have hbb := hasBoundedOnBall_streaming fun j ↦ (hblk_reg j).2.1
  have hgrad_sum := paramMisfitGrad_streaming_eq_sum b_blk u fun j ↦ (hblk_reg j).2.2.1
  have hgrad_ne : paramMisfitGrad (streamingForwardOp H_blk) (streamingData b_blk) u p₀ ≠ 0 := by
    intro h0
    have hc := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
    rw [hgrad_sum, WithLp.ofLp_sum, Finset.sum_apply, Fin.sum_univ_two,
      paramMisfitGrad_apply_eq_inner, paramMisfitGrad_apply_eq_inner,
      (hblk_reg 0).2.2.2, (hblk_reg 1).2.2.2] at hc
    simp [H_blk, p₀, erow, u, b_blk, PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct] at hc
    norm_num at hc
  obtain ⟨pStar, zStar, hpStar, hls, _⟩ := exists_finset_argmin_reducedMisfit
    (streamingForwardOp H_blk) V₀ (streamingData b_blk) (G := G) ⟨0, by simp [G]⟩
  have hu_VInit : u ∈ colSubspace VInit := ⟨u, by simp [VInit]⟩
  have huInit : uInit ∈ colSubspace V₀ := ⟨WithLp.toLp 2 fun _ ↦ (1 : ℝ), by
    ext i; fin_cases i <;> simp [V₀, uInit, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]⟩
  have hrmm_fixed := nlRmmGksTwoSolves_fixedParam_rmmgks (r := 0) (streamingForwardOp H_blk) Ψ
    (streamingData b_blk) one_ne_zero zero_le_one p₀ (fun _ ↦ p₀) (fun _ ↦ rfl)
    (fun _ ↦ 1) u VInit hu_VInit
  have hsrmm_fixed := sNlRmmGks_fixedParam_sRmmgks (r := 0) H_blk Ψ b_blk one_ne_zero
    (fun _ ↦ zero_le_one) p₀ (fun _ ↦ p₀) (fun _ ↦ rfl) (fun _ ↦ 1) (fun _ _ ↦ 1)
    uInit V₀ huInit
  exact ⟨H_blk, b_blk, u, p₀, V₀, G, Ψ, VInit, uInit,
    fun j ↦ ⟨(hblk_reg j).1, (hblk_reg j).2.1⟩,
    hsd, hbb, dataMisfit_streaming_eq_sum H_blk b_blk u p₀, hgrad_sum, hgrad_ne,
    sNlRmmGks_subspace_dim_le V₀ le_rfl, ⟨pStar, zStar, hpStar, hls⟩,
    hrmm_fixed, hsrmm_fixed⟩

end StreamingWitness

end Papers.arxiv_2605_06336

end
