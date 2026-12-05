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

public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2605_06336.DynamicOperators
public import Papers.arxiv_2605_06336.KrylovRecycling
public import Papers.arxiv_2605_06336.Convergence
public import Papers.arxiv_2605_06336.Streaming
public import Papers.arxiv_2605_06336.VarPro

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Dynamic NL-RMM-GKS Algorithms, Regularity Transfer, and Stationary Convergence

Formalization of flattened space–time operator representations, dimension-free per-frame regularity
transfer (`HasBoundedSecondDeriv` and `HasBoundedOnBall`), optical-flow velocity subproblem
solvability (`SOLVE-OF`), plug-in dynamic NL-RMM-GKS (`alg:dyn_nl_rmmgks`) with update period
$\tau$, per-step descent for adaptive motion regularizers $\boldsymbol{\Theta}^{(k)}$, full
stationary convergence for dynamic NL-RMM-GKS with ANISO-TV, dynamic streaming (`s-NL-RMM-GKS`,
dynamic), fixed-parameter reductions to dynamic RMM-GKS / MMGKS-OF / dynamic `s-RMM-GKS`, and a
concrete non-degenerate `nt = 2, ns = 2` dynamic convergence witness from Okunola, Pasha, Kilmer,
Nagy, and de Sturler, *Nonlinear RMM-GKS for Large-Scale Dynamic and Streaming Inverse Problems
with Uncertain Forward Operators* (`arXiv:2605.06336`, Section 7.2.2 and Section 7.3).

## Main declarations

* **Isometric space–time vector and matrix flattening (`sec:dyn_setup`, `sec:dyn_aniso`,
  `sec:dyn_of`)**: `Papers.arxiv_2605_06336.flattenDynVec`,
  `Papers.arxiv_2605_06336.unflattenDynVec`, `Papers.arxiv_2605_06336.norm_flattenDynVec`,
  `Papers.arxiv_2605_06336.norm_unflattenDynVec`,
  `Papers.arxiv_2605_06336.flattenDynForwardOp`,
  `Papers.arxiv_2605_06336.flattenAnisoTVOp`,
  `Papers.arxiv_2605_06336.flattenOfRegularizerOp`,
  `Papers.arxiv_2605_06336.l2_opNorm_flattenDynForwardOp_le`,
  `Papers.arxiv_2605_06336.l2_opNorm_flattenAnisoTVOp_le`,
  `Papers.arxiv_2605_06336.l2_opNorm_flattenOfRegularizerOp_le`,
  `Papers.arxiv_2605_06336.dataMisfit_flattenDynForwardOp_eq_sum`,
  `Papers.arxiv_2605_06336.anisoTV_l1_flattenAnisoTVOp`.
* **Dimension-free per-frame regularity transfer (`assump:smoothness`, `assump:bounded`)**:
  `Papers.arxiv_2605_06336.partialForwardOp_flattenDynForwardOp`,
  `Papers.arxiv_2605_06336.hasBoundedSecondDeriv_flattenDynForwardOp`,
  `Papers.arxiv_2605_06336.hasBoundedOnBall_flattenDynForwardOp`.
* **Optical-flow velocity solver (`SOLVE-OF`, `eq:of_forward`)**:
  `Papers.arxiv_2605_06336.exists_isMinOn_ofVelocityObj_two_two`.
* **Dynamic NL-RMM-GKS (`alg:dyn_nl_rmmgks`), streaming, and convergence**:
  `Papers.arxiv_2605_06336.dynPlugInRegSchedule`,
  `Papers.arxiv_2605_06336.dynPlugInReg_step_descent`,
  `Papers.arxiv_2605_06336.dynAnisoTV_tendsto_grad_zero`,
  `Papers.arxiv_2605_06336.dynAnisoTV_stationary_of_mapClusterPt`,
  `Papers.arxiv_2605_06336.dynAnisoTV_exists_stationary_clusterPt`,
  `Papers.arxiv_2605_06336.dynAnisoTV_multiInner_tendsto_grad_zero`,
  `Papers.arxiv_2605_06336.dynFixedParam_anisoTV_rmmgks`,
  `Papers.arxiv_2605_06336.dynFixedParam_of_step_descent`,
  `Papers.arxiv_2605_06336.dynStreaming_block_descent`,
  `Papers.arxiv_2605_06336.dynStreaming_fixedParam_anisoTV_sRmmgks`.
* **Concrete `nt = 2, ns = 2` dynamic convergence witness**:
  `Papers.arxiv_2605_06336.exists_dynNlRmmGks_convergence_witness`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2605.06336`):
* Section 7.1 & 7.2 (`\label{sec:dyn_setup}`, `\eqref{eq:dyn_joint}`, `\label{sec:dyn_aniso}`,
  `\eqref{eq:D1}`, `\label{sec:dyn_of}`, `\eqref{eq:of_forward}`, `\eqref{eq:Theta_OF}`):
  `flattenDynVec`, `unflattenDynVec`, `flattenDynForwardOp`, `flattenAnisoTVOp`,
  `flattenOfRegularizerOp`, `hasBoundedSecondDeriv_flattenDynForwardOp`,
  `hasBoundedOnBall_flattenDynForwardOp`, `exists_isMinOn_ofVelocityObj_two_two`.
* Section 7.3 (`\label{sec:dyn_alg}`, `\label{alg:dyn_nl_rmmgks}`, streaming extension,
  relationship to prior work): `dynPlugInRegSchedule`, `dynPlugInReg_step_descent`,
  `dynAnisoTV_tendsto_grad_zero`, `dynAnisoTV_stationary_of_mapClusterPt`,
  `dynAnisoTV_exists_stationary_clusterPt`, `dynAnisoTV_multiInner_tendsto_grad_zero`,
  `dynFixedParam_anisoTV_rmmgks`, `dynFixedParam_of_step_descent`,
  `dynStreaming_block_descent`, `dynStreaming_fixedParam_anisoTV_sRmmgks`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_06336

open Filter Metric Set
open scoped Topology Matrix Matrix.Norms.L2Operator MatrixOrder InnerProductSpace
  RealInnerProductSpace

/-! ### 1. Space–Time Flattening Isometries and Operator Norm Preservation -/

section SpaceTimeFlattening

/-- Flatten a dynamic vector in `EuclideanSpace ℝ (Fin nt × Fin ns)` into
`EuclideanSpace ℝ (Fin (nt * ns))` along `finProdFinEquiv`. -/
def flattenDynVec {nt ns : ℕ} (u : EuclideanSpace ℝ (Fin nt × Fin ns)) :
    EuclideanSpace ℝ (Fin (nt * ns)) :=
  WithLp.toLp 2 (u.ofLp ∘ finProdFinEquiv.symm)

theorem flattenDynVec_def {nt ns : ℕ} (u : EuclideanSpace ℝ (Fin nt × Fin ns)) :
    flattenDynVec u = WithLp.toLp 2 (u.ofLp ∘ finProdFinEquiv.symm) := rfl

@[simp, grind =] theorem flattenDynVec_apply_prod {nt ns : ℕ}
    (u : EuclideanSpace ℝ (Fin nt × Fin ns)) (t : Fin nt) (x : Fin ns) :
    flattenDynVec u (finProdFinEquiv (t, x)) = u (t, x) := by
  change u.ofLp (finProdFinEquiv.symm (finProdFinEquiv (t, x))) = u.ofLp (t, x)
  rw [finProdFinEquiv.symm_apply_apply]

/-- Unflatten a vector in `EuclideanSpace ℝ (Fin (nt * ns))` back to
`EuclideanSpace ℝ (Fin nt × Fin ns)`. -/
def unflattenDynVec {nt ns : ℕ} (v : EuclideanSpace ℝ (Fin (nt * ns))) :
    EuclideanSpace ℝ (Fin nt × Fin ns) :=
  WithLp.toLp 2 (v.ofLp ∘ finProdFinEquiv)

theorem unflattenDynVec_def {nt ns : ℕ} (v : EuclideanSpace ℝ (Fin (nt * ns))) :
    unflattenDynVec v = WithLp.toLp 2 (v.ofLp ∘ finProdFinEquiv) := rfl

@[simp, grind =] theorem unflattenDynVec_apply {nt ns : ℕ}
    (v : EuclideanSpace ℝ (Fin (nt * ns))) (t : Fin nt) (x : Fin ns) :
    unflattenDynVec v (t, x) = v (finProdFinEquiv (t, x)) := rfl

@[simp, grind =] theorem unflattenDynVec_flattenDynVec {nt ns : ℕ}
    (u : EuclideanSpace ℝ (Fin nt × Fin ns)) :
    unflattenDynVec (flattenDynVec u) = u := by
  ext ⟨t, x⟩; exact flattenDynVec_apply_prod u t x

@[simp, grind =] theorem flattenDynVec_unflattenDynVec {nt ns : ℕ}
    (v : EuclideanSpace ℝ (Fin (nt * ns))) :
    flattenDynVec (unflattenDynVec v) = v := by
  ext idx
  change v.ofLp (finProdFinEquiv (finProdFinEquiv.symm idx)) = v.ofLp idx
  rw [finProdFinEquiv.apply_symm_apply]

@[simp, grind =] theorem flattenDynVec_sub {nt ns : ℕ}
    (u w : EuclideanSpace ℝ (Fin nt × Fin ns)) :
    flattenDynVec (u - w) = flattenDynVec u - flattenDynVec w := by
  ext idx; rfl

/-- `flattenDynVec` is a Euclidean norm isometry. -/
@[simp, grind =] theorem norm_flattenDynVec {nt ns : ℕ}
    (u : EuclideanSpace ℝ (Fin nt × Fin ns)) : ‖flattenDynVec u‖ = ‖u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  exact finProdFinEquiv.symm.sum_comp fun tx ↦ (u tx) ^ 2

/-- `unflattenDynVec` is a Euclidean norm isometry. -/
@[simp, grind =] theorem norm_unflattenDynVec {nt ns : ℕ}
    (v : EuclideanSpace ℝ (Fin (nt * ns))) : ‖unflattenDynVec v‖ = ‖v‖ := by
  conv_rhs => rw [← flattenDynVec_unflattenDynVec v, norm_flattenDynVec]

private lemma l2_opNorm_submatrix_equiv_le {m n m' n' : Type*} [Fintype m] [Fintype n]
    [Fintype m'] [Fintype n'] [DecidableEq n] [DecidableEq n']
    (e₁ : m' ≃ m) (e₂ : n' ≃ n) (A : Matrix m n ℝ) : ‖A.submatrix e₁ e₂‖ ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
  let x' : EuclideanSpace ℝ n := WithLp.toLp 2 (x.ofLp ∘ e₂.symm)
  have hx' : ‖x'‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    exact e₂.symm.sum_comp fun j ↦ x j ^ 2
  have hact : ‖(A.submatrix e₁ e₂).toEuclideanLin x‖ = ‖A.toEuclideanLin x'‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, ← e₁.sum_comp]
      refine Finset.sum_congr rfl fun i _ ↦ congrArg (· ^ 2) ?_
      change (∑ j' : n', A (e₁ i) (e₂ j') * x j') = ∑ j : n, A (e₁ i) j * x' j
      rw [← e₂.sum_comp]; exact Finset.sum_congr rfl fun j' _ ↦ by simp [x']
  have hbound : ‖A.toEuclideanLin x'‖ ≤ ‖A‖ * ‖x'‖ := by
    change ‖((Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans
      LinearMap.toContinuousLinearMap A) x'‖ ≤ _
    rw [Matrix.l2_opNorm_def]
    exact ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans
      LinearMap.toContinuousLinearMap A).le_opNorm x'
  change ‖(A.submatrix e₁ e₂).toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖
  exact hact.trans_le (hbound.trans_eq (by rw [hx']))

/-- Flattened dynamic block-diagonal forward operator in
`Matrix (Fin (nt * ms)) (Fin (nt * ns)) ℝ` (`sec:dyn_setup`, eq. (1165)). -/
def flattenDynForwardOp {nt ms ns np : ℕ}
    (H_t : Fin nt → EuclideanSpace ℝ (Fin np) → Matrix (Fin ms) (Fin ns) ℝ)
    (p : EuclideanSpace ℝ (Fin np)) : Matrix (Fin (nt * ms)) (Fin (nt * ns)) ℝ :=
  (dynForwardOp (fun t ↦ H_t t p)).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

theorem flattenDynForwardOp_def {nt ms ns np : ℕ}
    (H_t : Fin nt → EuclideanSpace ℝ (Fin np) → Matrix (Fin ms) (Fin ns) ℝ)
    (p : EuclideanSpace ℝ (Fin np)) :
    flattenDynForwardOp H_t p =
      (dynForwardOp (fun t ↦ H_t t p)).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := rfl

/-- Equivariance of `flattenDynForwardOp` with `flattenDynVec` and `unflattenDynVec`. -/
theorem toEuclideanLin_flattenDynForwardOp {nt ms ns np : ℕ}
    (H_t : Fin nt → EuclideanSpace ℝ (Fin np) → Matrix (Fin ms) (Fin ns) ℝ)
    (p : EuclideanSpace ℝ (Fin np)) (v : EuclideanSpace ℝ (Fin (nt * ns))) :
    (flattenDynForwardOp H_t p).toEuclideanLin v =
      flattenDynVec ((dynForwardOp (fun t ↦ H_t t p)).toEuclideanLin (unflattenDynVec v)) := by
  ext idx
  change (∑ col : Fin (nt * ns),
      dynForwardOp (fun t ↦ H_t t p) (finProdFinEquiv.symm idx) (finProdFinEquiv.symm col) *
        v col) =
    ∑ tx : Fin nt × Fin ns,
      dynForwardOp (fun t ↦ H_t t p) (finProdFinEquiv.symm idx) tx * v (finProdFinEquiv tx)
  rw [← finProdFinEquiv.sum_comp]
  exact Finset.sum_congr rfl fun tx _ ↦ by rw [finProdFinEquiv.symm_apply_apply]

/-- Dimension-free `ℓ²` operator-norm bound for `flattenDynForwardOp`: if `‖H_t t p‖ ≤ C` for all
frames `t`, then `‖flattenDynForwardOp H_t p‖ ≤ C` (independent of `nt`). -/
theorem l2_opNorm_flattenDynForwardOp_le {nt ms ns np : ℕ}
    (H_t : Fin nt → EuclideanSpace ℝ (Fin np) → Matrix (Fin ms) (Fin ns) ℝ)
    (p : EuclideanSpace ℝ (Fin np)) {C : ℝ} (hC : 0 ≤ C) (hH : ∀ t, ‖H_t t p‖ ≤ C) :
    ‖flattenDynForwardOp H_t p‖ ≤ C :=
  (l2_opNorm_submatrix_equiv_le _ _ _).trans (l2_opNorm_dynForwardOp_le hC hH)

/-- Per-frame decomposition of `dataMisfit` for `flattenDynForwardOp`. -/
theorem dataMisfit_flattenDynForwardOp_eq_sum {nt ms ns np : ℕ}
    (H_t : Fin nt → EuclideanSpace ℝ (Fin np) → Matrix (Fin ms) (Fin ns) ℝ)
    (b : EuclideanSpace ℝ (Fin nt × Fin ms)) (u : EuclideanSpace ℝ (Fin nt × Fin ns))
    (p : EuclideanSpace ℝ (Fin np)) :
    dataMisfit (flattenDynForwardOp H_t) (flattenDynVec b) (flattenDynVec u) p =
      ∑ t : Fin nt, dataMisfit (H_t t) (frameSlice b t) (frameSlice u t) p := by
  rw [dataMisfit_apply, toEuclideanLin_flattenDynForwardOp, unflattenDynVec_flattenDynVec,
    ← flattenDynVec_sub, norm_flattenDynVec, norm_dynForwardOp_sub_sq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ ↦ (dataMisfit_apply (H_t t) _ _ p).symm

/-- Flattened ANISO-TV regularization matrix $\mathbf{D}_1 \in
\mathbb{R}^{(n_t d_s + d_t n_s) \times (n_t n_s)}$ (`sec:dyn_aniso`, `\eqref{eq:D1}`). -/
def flattenAnisoTVOp {nt ns ds dt : ℕ} (L_s : Matrix (Fin ds) (Fin ns) ℝ)
    (L_t : Matrix (Fin dt) (Fin nt) ℝ) :
    Matrix (Fin (nt * ds + dt * ns)) (Fin (nt * ns)) ℝ :=
  (anisoTVOp L_s L_t).submatrix
    (finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm finProdFinEquiv.symm))
    finProdFinEquiv.symm

theorem flattenAnisoTVOp_def {nt ns ds dt : ℕ} (L_s : Matrix (Fin ds) (Fin ns) ℝ)
    (L_t : Matrix (Fin dt) (Fin nt) ℝ) :
    flattenAnisoTVOp L_s L_t =
      (anisoTVOp L_s L_t).submatrix
        (finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm finProdFinEquiv.symm))
        finProdFinEquiv.symm := rfl

/-- Dimension-free spectral-norm bound `‖flattenAnisoTVOp L_s L_t‖ ≤ √(‖L_s‖² + ‖L_t‖²)`. -/
theorem l2_opNorm_flattenAnisoTVOp_le {nt ns ds dt : ℕ} (L_s : Matrix (Fin ds) (Fin ns) ℝ)
    (L_t : Matrix (Fin dt) (Fin nt) ℝ) :
    ‖flattenAnisoTVOp L_s L_t‖ ≤ Real.sqrt (‖L_s‖ ^ 2 + ‖L_t‖ ^ 2) := by
  rw [flattenAnisoTVOp_def]
  exact (l2_opNorm_submatrix_equiv_le
    (finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm finProdFinEquiv.symm))
    finProdFinEquiv.symm (anisoTVOp L_s L_t)).trans (l2_opNorm_anisoTVOp_le L_s L_t)

/-- Exact preservation of the $\ell_1$ ANISO-TV penalty under space–time flattening. -/
theorem anisoTV_l1_flattenAnisoTVOp {nt ns ds dt : ℕ} (L_s : Matrix (Fin ds) (Fin ns) ℝ)
    (L_t : Matrix (Fin dt) (Fin nt) ℝ) (u : EuclideanSpace ℝ (Fin nt × Fin ns)) :
    ∑ k, |(flattenAnisoTVOp L_s L_t *ᵥ (flattenDynVec u).ofLp) k| =
      (∑ t, ∑ j, |(L_s *ᵥ (fun x ↦ u (t, x))) j|) +
        (∑ x, ∑ tau, |(L_t *ᵥ (fun t ↦ u (t, x))) tau|) := by
  let eRow := finSumFinEquiv.symm.trans
    (Equiv.sumCongr (finProdFinEquiv (m := nt) (n := ds)).symm
      (finProdFinEquiv (m := dt) (n := ns)).symm)
  rw [← anisoTV_l1_eq_sum L_s L_t u.ofLp, ← eRow.sum_comp]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg abs ?_
  rw [flattenAnisoTVOp_def]
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, flattenDynVec_def,
    Function.comp_apply]
  exact finProdFinEquiv.symm.sum_comp fun tx ↦ anisoTVOp L_s L_t (eRow k) tx * u.ofLp tx

/-- Flattened optical-flow combined regularizer $\boldsymbol{\Theta}^{(k)} =
[\boldsymbol{\Psi}; \hat{\mathbf{M}}(\mathbf{s}^{(k)}, \mathbf{s}'^{(k)})]$ (`sec:dyn_of`,
`\eqref{eq:Theta_OF}`). -/
def flattenOfRegularizerOp {nt ns dPsi : ℕ}
    (Psi : Matrix (Fin dPsi) (Fin nt × Fin ns) ℝ)
    (M_fwd M_rev : Fin (nt - 1) → Matrix (Fin ns) (Fin ns) ℝ) :
    Matrix (Fin (dPsi + ((nt - 1) * ns + (nt - 1) * ns))) (Fin (nt * ns)) ℝ :=
  (ofRegularizerOp Psi (combinedMotionOp M_fwd M_rev)).submatrix
    (finSumFinEquiv.symm.trans
      (Equiv.sumCongr (Equiv.refl _)
        (finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm finProdFinEquiv.symm))))
    finProdFinEquiv.symm

theorem flattenOfRegularizerOp_def {nt ns dPsi : ℕ}
    (Psi : Matrix (Fin dPsi) (Fin nt × Fin ns) ℝ)
    (M_fwd M_rev : Fin (nt - 1) → Matrix (Fin ns) (Fin ns) ℝ) :
    flattenOfRegularizerOp Psi M_fwd M_rev =
      (ofRegularizerOp Psi (combinedMotionOp M_fwd M_rev)).submatrix
        (finSumFinEquiv.symm.trans
          (Equiv.sumCongr (Equiv.refl _)
            (finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm finProdFinEquiv.symm))))
        finProdFinEquiv.symm := rfl

/-- Spectral-norm bound for `flattenOfRegularizerOp`. -/
theorem l2_opNorm_flattenOfRegularizerOp_le {nt ns dPsi : ℕ}
    (Psi : Matrix (Fin dPsi) (Fin nt × Fin ns) ℝ)
    (M_fwd M_rev : Fin (nt - 1) → Matrix (Fin ns) (Fin ns) ℝ) :
    ‖flattenOfRegularizerOp Psi M_fwd M_rev‖ ≤
      Real.sqrt (‖Psi‖ ^ 2 + ‖combinedMotionOp M_fwd M_rev‖ ^ 2) := by
  rw [flattenOfRegularizerOp_def]
  exact (l2_opNorm_submatrix_equiv_le _ finProdFinEquiv.symm
    (ofRegularizerOp Psi (combinedMotionOp M_fwd M_rev))).trans
      (l2_opNorm_ofRegularizerOp_le Psi (combinedMotionOp M_fwd M_rev))

end SpaceTimeFlattening

/-! ### 2. Dimension-Free Per-Frame Regularity Transfer -/

section RegularityTransfer

private noncomputable def submatrixDynCLM (nt ms ns : ℕ) :
    Matrix (Fin nt × Fin ms) (Fin nt × Fin ns) ℝ →L[ℝ]
      Matrix (Fin (nt * ms)) (Fin (nt * ns)) ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A.submatrix finProdFinEquiv.symm finProdFinEquiv.symm
      map_add' := fun A B ↦ by ext i j; rfl
      map_smul' := fun c A ↦ by ext i j; rfl }
    1 fun A ↦ by
      simpa only [one_mul, LinearMap.coe_mk, AddHom.coe_mk] using
        l2_opNorm_submatrix_equiv_le finProdFinEquiv.symm finProdFinEquiv.symm A

private lemma hasFDerivAt_flattenDynForwardOp {nt ms ns np : ℕ}
    {H_t : Fin nt → EuclideanSpace ℝ (Fin np) → Matrix (Fin ms) (Fin ns) ℝ}
    {DH_t : Fin nt → EuclideanSpace ℝ (Fin np) →L[ℝ] Matrix (Fin ms) (Fin ns) ℝ}
    {p : EuclideanSpace ℝ (Fin np)} (hH : ∀ t, HasFDerivAt (H_t t) (DH_t t) p) :
    HasFDerivAt (flattenDynForwardOp H_t)
      ((submatrixDynCLM nt ms ns).comp
        ((dynForwardOpCLM nt ms ns).comp (ContinuousLinearMap.pi DH_t))) p :=
  (submatrixDynCLM nt ms ns).hasFDerivAt.comp p
    ((dynForwardOpCLM nt ms ns).hasFDerivAt.comp p (hasFDerivAt_pi.mpr hH))

/-- Framewise formula for `partialForwardOp` of `flattenDynForwardOp`. -/
theorem partialForwardOp_flattenDynForwardOp {nt ms ns np : ℕ}
    {H_t : Fin nt → EuclideanSpace ℝ (Fin np) → Matrix (Fin ms) (Fin ns) ℝ}
    {p : EuclideanSpace ℝ (Fin np)} (hH : ∀ t, DifferentiableAt ℝ (H_t t) p) (i : Fin np) :
    partialForwardOp (flattenDynForwardOp H_t) p i =
      flattenDynForwardOp (fun t _ ↦ partialForwardOp (H_t t) p i) p := by
  have hfd := hasFDerivAt_flattenDynForwardOp fun t ↦ (hH t).hasFDerivAt
  rw [partialForwardOp_def, hfd.fderiv]
  ext r c; rfl

/-- **Dimension-free transfer of `HasBoundedSecondDeriv` (`assump:smoothness`)**: if every frame
operator `H_t t` satisfies `HasBoundedSecondDeriv (H_t t) C_H C_HH`, then the stacked dynamic
operator `flattenDynForwardOp H_t` satisfies `HasBoundedSecondDeriv` with the **same** constants
`C_H, C_HH` (independent of `nt`). -/
theorem hasBoundedSecondDeriv_flattenDynForwardOp {nt ms ns np : ℕ} [NeZero nt]
    {H_t : Fin nt → EuclideanSpace ℝ (Fin np) → Matrix (Fin ms) (Fin ns) ℝ}
    {C_H C_HH : ℝ} (hH : ∀ t, HasBoundedSecondDeriv (H_t t) C_H C_HH) :
    HasBoundedSecondDeriv (flattenDynForwardOp H_t) C_H C_HH := by
  have t₀ : Fin nt := ⟨0, NeZero.pos nt⟩
  obtain ⟨_, hCH, hCHH, _, _⟩ := hasBoundedSecondDeriv_iff.mp (hH t₀)
  have hcd : ContDiff ℝ 2 (flattenDynForwardOp H_t) :=
    (submatrixDynCLM nt ms ns).contDiff.comp
      (contDiff_dynForwardOp fun t ↦ (hasBoundedSecondDeriv_iff.mp (hH t)).1)
  have hdiff1 : ∀ t p, DifferentiableAt ℝ (H_t t) p := fun t p ↦
    ((hasBoundedSecondDeriv_iff.mp (hH t)).1.differentiable (by norm_num)) p
  have hpart2 : ∀ p i j, partial2ForwardOp (flattenDynForwardOp H_t) p i j =
      flattenDynForwardOp (fun t _ ↦ partial2ForwardOp (H_t t) p i j) p := fun p i j ↦ by
    have hfun : (fun q ↦ partialForwardOp (flattenDynForwardOp H_t) q i) =
        flattenDynForwardOp (fun t q ↦ partialForwardOp (H_t t) q i) :=
      funext fun q ↦ partialForwardOp_flattenDynForwardOp (fun t ↦ hdiff1 t q) i
    have hdiff_p : ∀ t, DifferentiableAt ℝ (fun q ↦ partialForwardOp (H_t t) q i) p := fun t ↦ by
      have hcd_t := (hasBoundedSecondDeriv_iff.mp (hH t)).1
      exact (((hcd_t.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero) p).clm_apply
        (differentiableAt_const _)
    have hfd2 := hasFDerivAt_flattenDynForwardOp fun t ↦ (hdiff_p t).hasFDerivAt
    rw [partial2ForwardOp_def, hfun, hfd2.fderiv]
    ext r c; rfl
  refine hasBoundedSecondDeriv_iff.mpr ⟨hcd, hCH, hCHH, fun p i ↦ ?_, fun p i j ↦ ?_⟩
  · rw [partialForwardOp_flattenDynForwardOp (fun t ↦ hdiff1 t p) i]
    exact l2_opNorm_flattenDynForwardOp_le _ p hCH.le
      fun t ↦ (hasBoundedSecondDeriv_iff.mp (hH t)).2.2.2.1 p i
  · rw [hpart2 p i j]
    exact l2_opNorm_flattenDynForwardOp_le _ p hCHH.le
      fun t ↦ (hasBoundedSecondDeriv_iff.mp (hH t)).2.2.2.2 p i j

/-- **Dimension-free transfer of `HasBoundedOnBall` (`assump:bounded`)**: if every frame operator
`H_t t` satisfies `HasBoundedOnBall (H_t t) R_p C_Hop`, then `flattenDynForwardOp H_t` satisfies
`HasBoundedOnBall` with the **same** constants `R_p, C_Hop`. -/
theorem hasBoundedOnBall_flattenDynForwardOp {nt ms ns np : ℕ} [NeZero nt]
    {H_t : Fin nt → EuclideanSpace ℝ (Fin np) → Matrix (Fin ms) (Fin ns) ℝ}
    {R_p C_Hop : ℝ} (hB : ∀ t, HasBoundedOnBall (H_t t) R_p C_Hop) :
    HasBoundedOnBall (flattenDynForwardOp H_t) R_p C_Hop := by
  have t₀ : Fin nt := ⟨0, NeZero.pos nt⟩
  obtain ⟨hRp, hCHop, _⟩ := hasBoundedOnBall_iff.mp (hB t₀)
  refine hasBoundedOnBall_iff.mpr ⟨hRp, hCHop, fun p hp ↦ ?_⟩
  exact l2_opNorm_flattenDynForwardOp_le H_t p hCHop.le
    fun t ↦ (hasBoundedOnBall_iff.mp (hB t)).2.2 p hp

end RegularityTransfer

/-! ### 3. Optical-Flow Velocity Subproblem Solvability (`SOLVE-OF`, `eq:of_forward`) -/

section OpticalFlowSolver

/-- **Existence of an exact `SOLVE-OF` velocity minimizer (`eq:of_forward` for `p = q = 2`)**: for
any dynamic image `u`, spatial gradient operators `Dx, Dy`, velocity regularizer `L_hat`, and
`γ ≥ 0`, the optical-flow velocity objective `ofVelocityObj Dx Dy L_hat u γ 2 2` attains its global
minimum over all velocity fields `s : EuclideanSpace ℝ (Fin (nt - 1) × (Fin ns ⊕ Fin ns))`. -/
theorem exists_isMinOn_ofVelocityObj_two_two {nt ns dv : ℕ}
    (Dx Dy : Matrix (Fin ns) (Fin ns) ℝ)
    (L_hat : Matrix (Fin dv) (Fin (nt - 1) × (Fin ns ⊕ Fin ns)) ℝ)
    (u : Fin nt × Fin ns → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ sStar : EuclideanSpace ℝ (Fin (nt - 1) × (Fin ns ⊕ Fin ns)),
      ∀ s : EuclideanSpace ℝ (Fin (nt - 1) × (Fin ns ⊕ Fin ns)),
        ofVelocityObj Dx Dy L_hat u γ 2 2 sStar.ofLp ≤
          ofVelocityObj Dx Dy L_hat u γ 2 2 s.ofLp := by
  let eCol : Fin ((nt - 1) * (ns + ns)) ≃ Fin (nt - 1) × (Fin ns ⊕ Fin ns) :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl (Fin (nt - 1))) finSumFinEquiv.symm)
  let eRow := (finSumFinEquiv.symm : Fin ((nt - 1) * ns + dv) ≃ Fin ((nt - 1) * ns) ⊕ Fin dv).trans
    (Equiv.sumCongr finProdFinEquiv.symm (Equiv.refl (Fin dv)))
  let A_raw : Matrix ((Fin (nt - 1) × Fin ns) ⊕ Fin dv)
      (Fin (nt - 1) × (Fin ns ⊕ Fin ns)) ℝ :=
    Matrix.fromRows (ofConstraintMatrix Dx Dy u) (Real.sqrt γ • L_hat)
  let A : Matrix (Fin ((nt - 1) * ns + dv)) (Fin ((nt - 1) * (ns + ns))) ℝ :=
    A_raw.submatrix eRow eCol
  let rhs_raw : (Fin (nt - 1) × Fin ns) ⊕ Fin dv → ℝ :=
    Sum.elim (-(temporalDiffOp nt ns *ᵥ u)) 0
  let rhs : EuclideanSpace ℝ (Fin ((nt - 1) * ns + dv)) :=
    WithLp.toLp 2 (rhs_raw ∘ eRow)
  let zStar := A.pinv.toEuclideanLin rhs
  have hls : A.IsLeastSquaresSol rhs zStar := A.isLeastSquaresSol_pinv rhs
  let sStar : EuclideanSpace ℝ (Fin (nt - 1) × (Fin ns ⊕ Fin ns)) :=
    WithLp.toLp 2 (zStar.ofLp ∘ eCol.symm)
  have hobj_eq : ∀ s : EuclideanSpace ℝ (Fin (nt - 1) × (Fin ns ⊕ Fin ns)),
      let z : EuclideanSpace ℝ (Fin ((nt - 1) * (ns + ns))) :=
        WithLp.toLp 2 (s.ofLp ∘ eCol)
      ‖A.toEuclideanLin z - rhs‖ ^ 2 = ofVelocityObj Dx Dy L_hat u γ 2 2 s.ofLp := by
    intro s z
    rw [EuclideanSpace.real_norm_sq_eq, ← eRow.symm.sum_comp, Fintype.sum_sum_type,
      ofVelocityObj_def]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hmul : (A *ᵥ z.ofLp) (eRow.symm (Sum.inl k)) =
          (ofConstraintMatrix Dx Dy u *ᵥ s.ofLp) k := by
        simp only [A, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, z, Function.comp_apply,
          eRow.apply_symm_apply]
        exact eCol.sum_comp fun col ↦ A_raw (Sum.inl k) col * s.ofLp col
      change ((A *ᵥ z.ofLp) (eRow.symm (Sum.inl k)) - rhs_raw (eRow (eRow.symm (Sum.inl k)))) ^ 2 =
        |((ofConstraintMatrix Dx Dy u *ᵥ s.ofLp) + (temporalDiffOp nt ns *ᵥ u)) k| ^ 2
      rw [hmul, eRow.apply_symm_apply, sq_abs]
      dsimp [rhs_raw]; ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmul : (A *ᵥ z.ofLp) (eRow.symm (Sum.inr j)) =
          Real.sqrt γ * (L_hat *ᵥ s.ofLp) j := by
        simp only [A, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, z, Function.comp_apply,
          eRow.apply_symm_apply]
        exact (eCol.sum_comp fun col ↦ A_raw (Sum.inr j) col * s.ofLp col).trans
          (by simp [A_raw, Finset.mul_sum, mul_assoc])
      change ((A *ᵥ z.ofLp) (eRow.symm (Sum.inr j)) - rhs_raw (eRow (eRow.symm (Sum.inr j)))) ^ 2 =
        γ * |(L_hat *ᵥ s.ofLp) j| ^ 2
      rw [hmul, eRow.apply_symm_apply, sq_abs]
      dsimp [rhs_raw]
      rw [sub_zero, mul_pow, Real.sq_sqrt hγ]
  refine ⟨sStar, fun s ↦ ?_⟩
  let z : EuclideanSpace ℝ (Fin ((nt - 1) * (ns + ns))) := WithLp.toLp 2 (s.ofLp ∘ eCol)
  have hzStar : (WithLp.toLp 2 (sStar.ofLp ∘ eCol) :
      EuclideanSpace ℝ (Fin ((nt - 1) * (ns + ns)))) = zStar := by
    ext col; change zStar.ofLp (eCol.symm (eCol col)) = zStar.ofLp col
    rw [eCol.symm_apply_apply]
  have h1 := hobj_eq sStar
  dsimp only at h1
  rw [hzStar] at h1
  rw [← h1, ← hobj_eq s]
  exact pow_le_pow_left₀ (norm_nonneg _) (Matrix.isLeastSquaresSol_iff.mp hls z) 2

end OpticalFlowSolver

/-! ### 4. Dynamic NL-RMM-GKS (`alg:dyn_nl_rmmgks`), Convergence, and Reductions -/

section DynamicAlgorithmsAndConvergence

/-- **Plug-in temporal regularization schedule of `alg:dyn_nl_rmmgks`**: starts from `D₁` at
`k = 0`, updates `Θ^{(k)}` to `Theta_OF (k + 1)` when `useOF = true` and `(k + 1) % tau = 0`, holds
`Θ^{(k)}` fixed between OF updates when `useOF = true` and `(k + 1) % tau ≠ 0`, and stays
identically `D₁` when `useOF = false` (ANISO-TV variant). -/
def dynPlugInRegSchedule {d n : ℕ} (useOF : Bool) (tau : ℕ)
    (D₁ : Matrix (Fin d) (Fin n) ℝ) (Theta_OF : ℕ → Matrix (Fin d) (Fin n) ℝ) :
    ℕ → Matrix (Fin d) (Fin n) ℝ
  | 0 => if useOF && decide (0 % tau = 0) then Theta_OF 0 else D₁
  | k + 1 =>
    if useOF then
      if (k + 1) % tau = 0 then Theta_OF (k + 1)
      else dynPlugInRegSchedule useOF tau D₁ Theta_OF k
    else D₁

@[simp, grind =] theorem dynPlugInRegSchedule_anisoTV {d n : ℕ} (tau : ℕ)
    (D₁ : Matrix (Fin d) (Fin n) ℝ) (Theta_OF : ℕ → Matrix (Fin d) (Fin n) ℝ) (k : ℕ) :
    dynPlugInRegSchedule false tau D₁ Theta_OF k = D₁ := by
  cases k <;> simp [dynPlugInRegSchedule]

@[simp, grind =] theorem dynPlugInRegSchedule_of_every_iter {d n : ℕ}
    (D₁ : Matrix (Fin d) (Fin n) ℝ) (Theta_OF : ℕ → Matrix (Fin d) (Fin n) ℝ) (k : ℕ) :
    dynPlugInRegSchedule true 1 D₁ Theta_OF k = Theta_OF k := by
  cases k <;> simp [dynPlugInRegSchedule, Nat.mod_one]

/-- When `useOF = true` and `(k + 1) % tau ≠ 0`, `dynPlugInRegSchedule` reuses the previous motion
operator without re-running `SOLVE-OF`. -/
theorem dynPlugInRegSchedule_of_hold {d n : ℕ} {tau k : ℕ} (hmod : (k + 1) % tau ≠ 0)
    (D₁ : Matrix (Fin d) (Fin n) ℝ) (Theta_OF : ℕ → Matrix (Fin d) (Fin n) ℝ) :
    dynPlugInRegSchedule true tau D₁ Theta_OF (k + 1) =
      dynPlugInRegSchedule true tau D₁ Theta_OF k := by
  simp [dynPlugInRegSchedule, hmod]

/-- **Per-outer-iteration sufficient descent of `alg:dyn_nl_rmmgks` for arbitrary adaptive plug-in
regularizers `Θ^{(k)}`** (covering both OF and ANISO-TV at iteration $k$ when unstabilized):
minimizing the quadratic majorant with `Θ k` over `S k` followed by a damped Gauss–Newton Armijo
parameter step strictly decreases the $k$-th instantaneous dynamic objective
`jointObjective (flattenDynForwardOp H_t) (Θ k) b eps (lam k)`. -/
theorem dynPlugInReg_step_descent {nt ms ns d np : ℕ}
    (H_t : Fin nt → EuclideanSpace ℝ (Fin np) → Matrix (Fin ms) (Fin ns) ℝ)
    (Θ : ℕ → Matrix (Fin d) (Fin (nt * ns)) ℝ)
    (b : EuclideanSpace ℝ (Fin (nt * ms)))
    {eps : ℝ} (heps : 0 < eps) {lam : ℕ → ℝ} (hlam : ∀ k, 0 ≤ lam k)
    (k : ℕ) {S : Submodule ℝ (EuclideanSpace ℝ (Fin (nt * ns)))}
    {uCurr uNext : EuclideanSpace ℝ (Fin (nt * ns))} {pCurr : EuclideanSpace ℝ (Fin np)}
    {J : Matrix (Fin np) (Fin np) ℝ}
    {C_Hop C_Theta gammaMin gammaMax alphaBar beta c1 alphaMin : ℝ}
    (hH_diff : ∀ t, DifferentiableAt ℝ (H_t t) pCurr)
    (hCHop : 0 < C_Hop) (hH_bd : ∀ t, ‖H_t t pCurr‖ ≤ C_Hop) (hTheta : ‖Θ k‖ ≤ C_Theta)
    (hu_mem : uCurr ∈ S)
    (hr_mem : linearObjectiveGrad (flattenDynForwardOp H_t pCurr) (Θ k) b eps (lam k) uCurr ∈ S)
    (hu_min : IsMinOn (quadraticMajorant (flattenDynForwardOp H_t pCurr) (Θ k) b eps (lam k) uCurr)
      S uNext)
    (hJ : HasLoewnerConditioning (fun _ ↦ J) gammaMin gammaMax)
    (hAlpha : 0 < alphaBar) (hBeta0 : 0 < beta) (hBeta1 : beta < 1)
    (hc1_0 : 0 ≤ c1) (hc1_1 : c1 < 1) (hAlphaMin0 : 0 < alphaMin)
    (hAlphaMin : alphaMin ≤ armijoStepParam (dataMisfit (flattenDynForwardOp H_t) b uNext) pCurr
      (gaussNewtonDir J (paramMisfitGrad (flattenDynForwardOp H_t) b uNext pCurr))
      alphaBar beta c1 (paramMisfitGrad (flattenDynForwardOp H_t) b uNext pCurr)) :
    let muBar := C_Hop ^ 2 + (lam k / eps) * C_Theta ^ 2
    let g_u := linearObjectiveGrad (flattenDynForwardOp H_t pCurr) (Θ k) b eps (lam k) uCurr
    let g_p := paramMisfitGrad (flattenDynForwardOp H_t) b uNext pCurr
    let d_p := gaussNewtonDir J g_p
    let alpha := armijoStepParam (dataMisfit (flattenDynForwardOp H_t) b uNext) pCurr d_p
      alphaBar beta c1 g_p
    jointObjective (flattenDynForwardOp H_t) (Θ k) b eps (lam k) uNext (pCurr + alpha • d_p) ≤
      jointObjective (flattenDynForwardOp H_t) (Θ k) b eps (lam k) uCurr pCurr -
        ‖g_u‖ ^ 2 / (2 * muBar) - (c1 * alphaMin / gammaMax) * ‖g_p‖ ^ 2 := by
  intro muBar g_u g_p d_p alpha
  have hmuBar : 0 < muBar := add_pos_of_pos_of_nonneg (sq_pos_of_pos hCHop)
    (mul_nonneg (div_nonneg (hlam k) heps.le) (sq_nonneg _))
  have hH_norm : ‖flattenDynForwardOp H_t pCurr‖ ≤ C_Hop :=
    l2_opNorm_flattenDynForwardOp_le H_t pCurr hCHop.le hH_bd
  have hM : ‖majorantHessian (flattenDynForwardOp H_t pCurr) (Θ k) eps (lam k) uCurr‖ ≤ muBar :=
    l2_opNorm_majorantHessian_le_of_bounds _ (Θ k) heps (hlam k) hH_norm hTheta uCurr
  have hu_desc := jointObjective_u_descent_of_isMinOn (H := flattenDynForwardOp H_t)
    hu_mem hr_mem hu_min heps (hlam k) hmuBar hM
  have hdiff_dyn : DifferentiableAt ℝ (flattenDynForwardOp H_t) pCurr :=
    (hasFDerivAt_flattenDynForwardOp fun t ↦ (hH_diff t).hasFDerivAt).differentiableAt
  have hp_desc := jointObjective_p_descent_of_armijo (H := flattenDynForwardOp H_t) (Θ k) b eps
    (lam k) uNext hdiff_dyn hJ hAlpha hBeta0 hBeta1 hc1_0 hc1_1 hAlphaMin0 hAlphaMin
  dsimp only at hp_desc; linarith

/-- **Global gradient convergence for Dynamic NL-RMM-GKS with ANISO-TV (`alg:dyn_nl_rmmgks`,
`thm:convergence`)**: under per-frame smoothness and ball bounds on `H_t t`, both space–time image
and parameter gradient norms converge to zero as $k \to \infty$. -/
theorem dynAnisoTV_tendsto_grad_zero {nt ms ns ds dt np : ℕ} [NeZero nt]
    {H_t : Fin nt → EuclideanSpace ℝ (Fin np) → Matrix (Fin ms) (Fin ns) ℝ}
    {L_s : Matrix (Fin ds) (Fin ns) ℝ} {L_t : Matrix (Fin dt) (Fin nt) ℝ}
    {b : EuclideanSpace ℝ (Fin (nt * ms))}
    {u : ℕ → EuclideanSpace ℝ (Fin (nt * ns))} {p : ℕ → EuclideanSpace ℝ (Fin np)}
    {S : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin (nt * ns)))}
    {J_p : ℕ → Matrix (Fin np) (Fin np) ℝ}
    {C_H C_HH R_p C_Hop R_u C_b eps lam gammaMin gammaMax alphaBar beta c1 : ℝ}
    (hH : ∀ t, HasBoundedSecondDeriv (H_t t) C_H C_HH)
    (hB : ∀ t, HasBoundedOnBall (H_t t) R_p C_Hop)
    (hCb : 0 < C_b) (hb : ‖b‖ ≤ C_b) (hRu : 0 < R_u)
    (heps : 0 < eps) (hlam : 0 ≤ lam) (hiter : ∀ k, ‖u k‖ ≤ R_u ∧ ‖p k‖ ≤ R_p)
    (hJ : HasLoewnerConditioning J_p gammaMin gammaMax) (hAlpha : 0 < alphaBar)
    (hBeta0 : 0 < beta) (hBeta1 : beta < 1) (hc1_0 : 0 < c1) (hc1_1 : c1 < 1)
    (hu_mem : ∀ k, u k ∈ S k)
    (hr_mem : ∀ k, linearObjectiveGrad (flattenDynForwardOp H_t (p k))
      (flattenAnisoTVOp L_s L_t) b eps lam (u k) ∈ S k)
    (hu_min : ∀ k, IsMinOn (quadraticMajorant (flattenDynForwardOp H_t (p k))
      (flattenAnisoTVOp L_s L_t) b eps lam (u k)) (S k) (u (k + 1)))
    (hp_step : ∀ k,
      let g := paramMisfitGrad (flattenDynForwardOp H_t) b (u (k + 1)) (p k)
      let d := gaussNewtonDir (J_p k) g
      p (k + 1) = p k +
        armijoStepParam (dataMisfit (flattenDynForwardOp H_t) b (u (k + 1)))
          (p k) d alphaBar beta c1 g • d) :
    Tendsto (fun k ↦ ‖linearObjectiveGrad (flattenDynForwardOp H_t (p k))
        (flattenAnisoTVOp L_s L_t) b eps lam (u k)‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖paramMisfitGrad (flattenDynForwardOp H_t) b (u k) (p k)‖) atTop (𝓝 0) :=
  nlRmmGks_tendsto_grad_zero
    (hasBoundedSecondDeriv_flattenDynForwardOp hH)
    (hasBoundedOnBall_flattenDynForwardOp hB)
    hCb hb hRu (l2_opNorm_flattenAnisoTVOp_le L_s L_t) heps hlam hiter hJ
    hAlpha hBeta0 hBeta1 hc1_0 hc1_1 hu_mem hr_mem hu_min hp_step

/-- **Stationarity of every cluster point for Dynamic NL-RMM-GKS with ANISO-TV**. -/
theorem dynAnisoTV_stationary_of_mapClusterPt {nt ms ns ds dt np : ℕ} [NeZero nt]
    {H_t : Fin nt → EuclideanSpace ℝ (Fin np) → Matrix (Fin ms) (Fin ns) ℝ}
    {L_s : Matrix (Fin ds) (Fin ns) ℝ} {L_t : Matrix (Fin dt) (Fin nt) ℝ}
    {b : EuclideanSpace ℝ (Fin (nt * ms))}
    {u : ℕ → EuclideanSpace ℝ (Fin (nt * ns))} {p : ℕ → EuclideanSpace ℝ (Fin np)}
    {S : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin (nt * ns)))}
    {J_p : ℕ → Matrix (Fin np) (Fin np) ℝ}
    {uStar : EuclideanSpace ℝ (Fin (nt * ns))} {pStar : EuclideanSpace ℝ (Fin np)}
    {C_H C_HH R_p C_Hop R_u C_b eps lam gammaMin gammaMax alphaBar beta c1 : ℝ}
    (hH : ∀ t, HasBoundedSecondDeriv (H_t t) C_H C_HH)
    (hB : ∀ t, HasBoundedOnBall (H_t t) R_p C_Hop)
    (hCb : 0 < C_b) (hb : ‖b‖ ≤ C_b) (hRu : 0 < R_u)
    (heps : 0 < eps) (hlam : 0 ≤ lam) (hiter : ∀ k, ‖u k‖ ≤ R_u ∧ ‖p k‖ ≤ R_p)
    (hJ : HasLoewnerConditioning J_p gammaMin gammaMax) (hAlpha : 0 < alphaBar)
    (hBeta0 : 0 < beta) (hBeta1 : beta < 1) (hc1_0 : 0 < c1) (hc1_1 : c1 < 1)
    (hu_mem : ∀ k, u k ∈ S k)
    (hr_mem : ∀ k, linearObjectiveGrad (flattenDynForwardOp H_t (p k))
      (flattenAnisoTVOp L_s L_t) b eps lam (u k) ∈ S k)
    (hu_min : ∀ k, IsMinOn (quadraticMajorant (flattenDynForwardOp H_t (p k))
      (flattenAnisoTVOp L_s L_t) b eps lam (u k)) (S k) (u (k + 1)))
    (hp_step : ∀ k,
      let g := paramMisfitGrad (flattenDynForwardOp H_t) b (u (k + 1)) (p k)
      let d := gaussNewtonDir (J_p k) g
      p (k + 1) = p k +
        armijoStepParam (dataMisfit (flattenDynForwardOp H_t) b (u (k + 1)))
          (p k) d alphaBar beta c1 g • d)
    (hcl : MapClusterPt (uStar, pStar) atTop (fun k ↦ (u k, p k))) :
    linearObjectiveGrad (flattenDynForwardOp H_t pStar)
        (flattenAnisoTVOp L_s L_t) b eps lam uStar = 0 ∧
      paramMisfitGrad (flattenDynForwardOp H_t) b uStar pStar = 0 :=
  nlRmmGks_stationary_of_mapClusterPt
    (hasBoundedSecondDeriv_flattenDynForwardOp hH)
    (hasBoundedOnBall_flattenDynForwardOp hB)
    hCb hb hRu (l2_opNorm_flattenAnisoTVOp_le L_s L_t) heps hlam hiter hJ
    hAlpha hBeta0 hBeta1 hc1_0 hc1_1 hu_mem hr_mem hu_min hp_step hcl

/-- **Existence of a stationary space–time cluster point for Dynamic NL-RMM-GKS with ANISO-TV**. -/
theorem dynAnisoTV_exists_stationary_clusterPt {nt ms ns ds dt np : ℕ} [NeZero nt]
    {H_t : Fin nt → EuclideanSpace ℝ (Fin np) → Matrix (Fin ms) (Fin ns) ℝ}
    {L_s : Matrix (Fin ds) (Fin ns) ℝ} {L_t : Matrix (Fin dt) (Fin nt) ℝ}
    {b : EuclideanSpace ℝ (Fin (nt * ms))}
    {u : ℕ → EuclideanSpace ℝ (Fin (nt * ns))} {p : ℕ → EuclideanSpace ℝ (Fin np)}
    {S : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin (nt * ns)))}
    {J_p : ℕ → Matrix (Fin np) (Fin np) ℝ}
    {C_H C_HH R_p C_Hop R_u C_b eps lam gammaMin gammaMax alphaBar beta c1 : ℝ}
    (hH : ∀ t, HasBoundedSecondDeriv (H_t t) C_H C_HH)
    (hB : ∀ t, HasBoundedOnBall (H_t t) R_p C_Hop)
    (hCb : 0 < C_b) (hb : ‖b‖ ≤ C_b) (hRu : 0 < R_u)
    (heps : 0 < eps) (hlam : 0 ≤ lam) (hiter : ∀ k, ‖u k‖ ≤ R_u ∧ ‖p k‖ ≤ R_p)
    (hJ : HasLoewnerConditioning J_p gammaMin gammaMax) (hAlpha : 0 < alphaBar)
    (hBeta0 : 0 < beta) (hBeta1 : beta < 1) (hc1_0 : 0 < c1) (hc1_1 : c1 < 1)
    (hu_mem : ∀ k, u k ∈ S k)
    (hr_mem : ∀ k, linearObjectiveGrad (flattenDynForwardOp H_t (p k))
      (flattenAnisoTVOp L_s L_t) b eps lam (u k) ∈ S k)
    (hu_min : ∀ k, IsMinOn (quadraticMajorant (flattenDynForwardOp H_t (p k))
      (flattenAnisoTVOp L_s L_t) b eps lam (u k)) (S k) (u (k + 1)))
    (hp_step : ∀ k,
      let g := paramMisfitGrad (flattenDynForwardOp H_t) b (u (k + 1)) (p k)
      let d := gaussNewtonDir (J_p k) g
      p (k + 1) = p k +
        armijoStepParam (dataMisfit (flattenDynForwardOp H_t) b (u (k + 1)))
          (p k) d alphaBar beta c1 g • d) :
    ∃ (uStar : EuclideanSpace ℝ (Fin (nt * ns))) (pStar : EuclideanSpace ℝ (Fin np)),
      ‖uStar‖ ≤ R_u ∧ ‖pStar‖ ≤ R_p ∧
      MapClusterPt (uStar, pStar) atTop (fun k ↦ (u k, p k)) ∧
      linearObjectiveGrad (flattenDynForwardOp H_t pStar)
        (flattenAnisoTVOp L_s L_t) b eps lam uStar = 0 ∧
      paramMisfitGrad (flattenDynForwardOp H_t) b uStar pStar = 0 :=
  nlRmmGks_exists_stationary_clusterPt
    (hasBoundedSecondDeriv_flattenDynForwardOp hH)
    (hasBoundedOnBall_flattenDynForwardOp hB)
    hCb hb hRu (l2_opNorm_flattenAnisoTVOp_le L_s L_t) heps hlam hiter hJ
    hAlpha hBeta0 hBeta1 hc1_0 hc1_1 hu_mem hr_mem hu_min hp_step

/-- **Multi-inner-iteration convergence for Dynamic NL-RMM-GKS with ANISO-TV
(`thm:convergence_multi`)**. -/
theorem dynAnisoTV_multiInner_tendsto_grad_zero {nt ms ns ds dt np maxiter_p : ℕ} [NeZero nt]
    {H_t : Fin nt → EuclideanSpace ℝ (Fin np) → Matrix (Fin ms) (Fin ns) ℝ}
    {L_s : Matrix (Fin ds) (Fin ns) ℝ} {L_t : Matrix (Fin dt) (Fin nt) ℝ}
    {b : EuclideanSpace ℝ (Fin (nt * ms))}
    {u : ℕ → EuclideanSpace ℝ (Fin (nt * ns))} {p : ℕ → EuclideanSpace ℝ (Fin np)}
    {m_k : ℕ → ℕ} {uInner : ℕ → ℕ → EuclideanSpace ℝ (Fin (nt * ns))}
    {SInner : ℕ → ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin (nt * ns)))}
    {pInner : ℕ → ℕ → EuclideanSpace ℝ (Fin np)}
    {JInner : ℕ → ℕ → Matrix (Fin np) (Fin np) ℝ}
    {C_H C_HH R_p C_Hop R_u C_b eps lam gammaMin gammaMax alphaBar beta c1 : ℝ}
    (hH : ∀ t, HasBoundedSecondDeriv (H_t t) C_H C_HH)
    (hB : ∀ t, HasBoundedOnBall (H_t t) R_p C_Hop)
    (hCb : 0 < C_b) (hb : ‖b‖ ≤ C_b) (hRu : 0 < R_u)
    (heps : 0 < eps) (hlam : 0 ≤ lam) (hiter : ∀ k, ‖u k‖ ≤ R_u ∧ ‖p k‖ ≤ R_p)
    (hm_k : ∀ k, 1 ≤ m_k k) (hmaxiter_p : 1 ≤ maxiter_p)
    (hu0 : ∀ k, uInner k 0 = u k) (huLast : ∀ k, uInner k (m_k k) = u (k + 1))
    (hu_mem : ∀ k, ∀ i < m_k k, uInner k i ∈ SInner k i)
    (hr_mem : ∀ k, ∀ i < m_k k, linearObjectiveGrad (flattenDynForwardOp H_t (p k))
      (flattenAnisoTVOp L_s L_t) b eps lam (uInner k i) ∈ SInner k i)
    (hu_min : ∀ k, ∀ i < m_k k,
      IsMinOn (quadraticMajorant (flattenDynForwardOp H_t (p k))
        (flattenAnisoTVOp L_s L_t) b eps lam (uInner k i)) (SInner k i) (uInner k (i + 1)))
    (hp0 : ∀ k, pInner k 0 = p k) (hpLast : ∀ k, pInner k maxiter_p = p (k + 1))
    (hp_bd : ∀ k, ∀ l < maxiter_p, ‖pInner k l‖ ≤ R_p)
    (hJ : ∀ l, HasLoewnerConditioning (fun k ↦ JInner k l) gammaMin gammaMax)
    (hAlpha : 0 < alphaBar) (hBeta0 : 0 < beta) (hBeta1 : beta < 1)
    (hc1_0 : 0 < c1) (hc1_1 : c1 < 1)
    (hp_step : ∀ k, ∀ l < maxiter_p,
      let g := paramMisfitGrad (flattenDynForwardOp H_t) b (u (k + 1)) (pInner k l)
      let d := gaussNewtonDir (JInner k l) g
      pInner k (l + 1) = pInner k l +
        armijoStepParam (dataMisfit (flattenDynForwardOp H_t) b (u (k + 1)))
          (pInner k l) d alphaBar beta c1 g • d) :
    Tendsto (fun k ↦ ‖linearObjectiveGrad (flattenDynForwardOp H_t (p k))
        (flattenAnisoTVOp L_s L_t) b eps lam (u k)‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖paramMisfitGrad (flattenDynForwardOp H_t) b (u k) (p k)‖) atTop (𝓝 0) :=
  nlRmmGks_multiInner_tendsto_grad_zero
    (hasBoundedSecondDeriv_flattenDynForwardOp hH)
    (hasBoundedOnBall_flattenDynForwardOp hB)
    hCb hb hRu (l2_opNorm_flattenAnisoTVOp_le L_s L_t) heps hlam hiter hm_k hmaxiter_p
    hu0 huLast hu_mem hr_mem hu_min hp0 hpLast hp_bd hJ hAlpha hBeta0 hBeta1 hc1_0 hc1_1 hp_step

/-- **Fixed-parameter reduction of Dynamic NL-RMM-GKS with ANISO-TV to dynamic linear RMM-GKS
(`sec:dyn_alg`, relationship to Pasha et al. 2023)**: when `∀ k, p k = p₀` and `useOF = false`,
the concrete `rmmgksRunSeq` trajectory coincides with `rmmgksRun` on
`(flattenDynForwardOp H_t p₀, flattenAnisoTVOp L_s L_t)`, preserves subspace membership, produces
an `IsEnlargeTrajectory` at every cycle, and monotonically decreases `jointObjective`. -/
theorem dynFixedParam_anisoTV_rmmgks {nt ms ns ds dt np r tau : ℕ}
    (H_t : Fin nt → EuclideanSpace ℝ (Fin np) → Matrix (Fin ms) (Fin ns) ℝ)
    (L_s : Matrix (Fin ds) (Fin ns) ℝ) (L_t : Matrix (Fin dt) (Fin nt) ℝ)
    (Theta_OF : ℕ → Matrix (Fin (nt * ds + dt * ns)) (Fin (nt * ns)) ℝ)
    (b : EuclideanSpace ℝ (Fin (nt * ms))) {eps lam : ℝ} (heps : eps ≠ 0) (hlam : 0 ≤ lam)
    (p₀ : EuclideanSpace ℝ (Fin np)) (p : ℕ → EuclideanSpace ℝ (Fin np)) (hp : ∀ k, p k = p₀)
    (s : ℕ → ℕ) (u₀ : EuclideanSpace ℝ (Fin (nt * ns)))
    (V₀ : Matrix (Fin (nt * ns)) (Fin (r + 2)) ℝ) (hu₀ : u₀ ∈ colSubspace V₀) :
    let traj := rmmgksRunSeq (fun k ↦ flattenDynForwardOp H_t (p k))
      (dynPlugInRegSchedule false tau (flattenAnisoTVOp L_s L_t) Theta_OF) b eps lam s u₀ V₀
    traj = rmmgksRun (flattenDynForwardOp H_t p₀) (flattenAnisoTVOp L_s L_t) b eps lam s u₀ V₀ ∧
      (∀ k, (traj k).1 ∈ colSubspace (traj k).2) ∧
      (∀ k, IsEnlargeTrajectory (flattenDynForwardOp H_t (p k))
        (dynPlugInRegSchedule false tau (flattenAnisoTVOp L_s L_t) Theta_OF k)
        b eps lam (colSubspace (traj k).2) (s k) (traj k).1 (traj (k + 1)).1) ∧
      Antitone (fun k ↦ jointObjective (flattenDynForwardOp H_t)
        (flattenAnisoTVOp L_s L_t) b eps lam (traj k).1 (p k)) := by
  intro traj
  have htraj_eq : traj = rmmgksRun (flattenDynForwardOp H_t p₀)
      (flattenAnisoTVOp L_s L_t) b eps lam s u₀ V₀ :=
    funext fun k ↦ rmmgksRunSeq_congr b eps lam s u₀ V₀
      (fun j _ ↦ congrArg (flattenDynForwardOp H_t) (hp j))
      (fun j _ ↦ dynPlugInRegSchedule_anisoTV tau (flattenAnisoTVOp L_s L_t) Theta_OF j)
  have hmem : ∀ k, (traj k).1 ∈ colSubspace (traj k).2 :=
    rmmgksRunSeq_mem_colSubspace _ _ b eps lam s u₀ V₀ hu₀
  have henl : ∀ k, IsEnlargeTrajectory (flattenDynForwardOp H_t (p k))
      (dynPlugInRegSchedule false tau (flattenAnisoTVOp L_s L_t) Theta_OF k)
      b eps lam (colSubspace (traj k).2) (s k) (traj k).1 (traj (k + 1)).1 :=
    rmmgksRunSeq_isEnlargeTrajectory _ _ b eps hlam s u₀ V₀ hu₀
  have hmon := rmmgks_monotone (flattenDynForwardOp H_t p₀)
    (flattenAnisoTVOp L_s L_t) b heps hlam s u₀ V₀ hu₀
  have hanti : Antitone (fun k ↦ jointObjective (flattenDynForwardOp H_t)
      (flattenAnisoTVOp L_s L_t) b eps lam (traj k).1 (p k)) := by
    intro k₁ k₂ hle
    simpa only [jointObjective_def, hp, htraj_eq] using hmon.2.2 hle
  exact ⟨htraj_eq, hmem, henl, hanti⟩

/-- **Fixed-parameter reduction of Dynamic NL-RMM-GKS with Optical Flow to MMGKS-OF
(`sec:dyn_alg`, relationship to Okunola et al. 2025)**: when `p = p₀` is fixed and the OF motion
regularizer `Θ_OF = flattenOfRegularizerOp Psi (M_fwd k) (M_rev k)` is held fixed during the $k$-th
outer `enlargeRun` trajectory, the $s$-step `enlargeRun` produces an `IsEnlargeTrajectory` and
decreases the linear OF objective `linearObjective (flattenDynForwardOp H_t p₀) Θ_OF b eps (lam k)`.
-/
theorem dynFixedParam_of_step_descent {nt ms ns dPsi np l : ℕ}
    (H_t : Fin nt → EuclideanSpace ℝ (Fin np) → Matrix (Fin ms) (Fin ns) ℝ)
    (Psi : Matrix (Fin dPsi) (Fin nt × Fin ns) ℝ)
    (M_fwd M_rev : ℕ → Fin (nt - 1) → Matrix (Fin ns) (Fin ns) ℝ)
    (b : EuclideanSpace ℝ (Fin (nt * ms))) {eps : ℝ} (heps : eps ≠ 0)
    {lam : ℕ → ℝ} (hlam : ∀ k, 0 ≤ lam k) (p₀ : EuclideanSpace ℝ (Fin np))
    (k s : ℕ) (VCurr : Matrix (Fin (nt * ns)) (Fin l) ℝ)
    (uCurr : EuclideanSpace ℝ (Fin (nt * ns))) (huCurr : uCurr ∈ colSubspace VCurr) :
    let en := enlargeRun (flattenDynForwardOp H_t p₀)
      (flattenOfRegularizerOp Psi (M_fwd k) (M_rev k)) b eps (lam k) VCurr uCurr s
    IsEnlargeTrajectory (flattenDynForwardOp H_t p₀)
        (flattenOfRegularizerOp Psi (M_fwd k) (M_rev k)) b eps (lam k)
        (colSubspace VCurr) s uCurr en.1 ∧
      linearObjective (flattenDynForwardOp H_t p₀)
          (flattenOfRegularizerOp Psi (M_fwd k) (M_rev k)) b eps (lam k) en.1 ≤
        linearObjective (flattenDynForwardOp H_t p₀)
          (flattenOfRegularizerOp Psi (M_fwd k) (M_rev k)) b eps (lam k) uCurr := by
  intro en
  have henl := isEnlargeTrajectory_enlargeRun (flattenDynForwardOp H_t p₀)
    (flattenOfRegularizerOp Psi (M_fwd k) (M_rev k)) b eps (hlam k) VCurr uCurr huCurr s
  exact ⟨henl, linearObjective_le_of_isEnlargeTrajectory heps (hlam k) henl⟩

/-- **Dynamic streaming block descent (`s-NL-RMM-GKS`, dynamic, `sec:dyn_alg`)**: in the streaming
dynamic algorithm where each block $j \in \{0, \ldots, N - 1\}$ processes dynamic block operator
`flattenDynForwardOp (H_blk j)` with block-held plug-in regularizer `Θ_blk j` (either `D₁` or
`flattenOfRegularizerOp` estimated at the start of block $j$), an MM subspace image step followed by
a damped Gauss–Newton Armijo parameter step strictly decreases the $j$-th dynamic streaming block
objective. -/
theorem dynStreaming_block_descent {N nt ns d np : ℕ} {ms_blk : Fin N → ℕ}
    (H_blk : (j : Fin N) → Fin nt → EuclideanSpace ℝ (Fin np) → Matrix (Fin (ms_blk j)) (Fin ns) ℝ)
    (Θ_blk : Fin N → Matrix (Fin d) (Fin (nt * ns)) ℝ)
    (b_blk : (j : Fin N) → EuclideanSpace ℝ (Fin (nt * ms_blk j)))
    {eps : ℝ} (heps : 0 < eps) {lam : Fin N → ℝ} (hlam : ∀ j, 0 ≤ lam j)
    (j : Fin N) {S : Submodule ℝ (EuclideanSpace ℝ (Fin (nt * ns)))}
    {uPrev uCurr : EuclideanSpace ℝ (Fin (nt * ns))} {pPrev : EuclideanSpace ℝ (Fin np)}
    {J : Matrix (Fin np) (Fin np) ℝ} {muBar gammaMin gammaMax alphaBar beta c1 alphaMin : ℝ}
    (hu_mem : uPrev ∈ S)
    (hr_mem : linearObjectiveGrad (flattenDynForwardOp (H_blk j) pPrev) (Θ_blk j) (b_blk j)
      eps (lam j) uPrev ∈ S)
    (hu_min : IsMinOn (quadraticMajorant (flattenDynForwardOp (H_blk j) pPrev) (Θ_blk j) (b_blk j)
      eps (lam j) uPrev) S uCurr)
    (hmuBar : 0 < muBar)
    (hM : ‖majorantHessian (flattenDynForwardOp (H_blk j) pPrev) (Θ_blk j) eps (lam j) uPrev‖ ≤
      muBar)
    (hH : ∀ t, DifferentiableAt ℝ (H_blk j t) pPrev)
    (hJ : HasLoewnerConditioning (fun _ ↦ J) gammaMin gammaMax)
    (hAlpha : 0 < alphaBar) (hBeta0 : 0 < beta) (hBeta1 : beta < 1)
    (hc1_0 : 0 ≤ c1) (hc1_1 : c1 < 1) (hAlphaMin0 : 0 < alphaMin)
    (hAlphaMin : alphaMin ≤ armijoStepParam
      (dataMisfit (flattenDynForwardOp (H_blk j)) (b_blk j) uCurr) pPrev
      (gaussNewtonDir J (paramMisfitGrad (flattenDynForwardOp (H_blk j)) (b_blk j) uCurr pPrev))
      alphaBar beta c1 (paramMisfitGrad (flattenDynForwardOp (H_blk j)) (b_blk j) uCurr pPrev)) :
    let g_u := linearObjectiveGrad (flattenDynForwardOp (H_blk j) pPrev) (Θ_blk j) (b_blk j)
      eps (lam j) uPrev
    let g_p := paramMisfitGrad (flattenDynForwardOp (H_blk j)) (b_blk j) uCurr pPrev
    let d_p := gaussNewtonDir J g_p
    let alpha := armijoStepParam (dataMisfit (flattenDynForwardOp (H_blk j)) (b_blk j) uCurr)
      pPrev d_p alphaBar beta c1 g_p
    jointObjective (flattenDynForwardOp (H_blk j)) (Θ_blk j) (b_blk j) eps (lam j) uCurr
        (pPrev + alpha • d_p) ≤
      jointObjective (flattenDynForwardOp (H_blk j)) (Θ_blk j) (b_blk j) eps (lam j) uPrev pPrev -
        ‖g_u‖ ^ 2 / (2 * muBar) - (c1 * alphaMin / gammaMax) * ‖g_p‖ ^ 2 := by
  have hdiff_dyn : DifferentiableAt ℝ (flattenDynForwardOp (H_blk j)) pPrev :=
    (hasFDerivAt_flattenDynForwardOp fun t ↦ (hH t).hasFDerivAt).differentiableAt
  exact sNlRmmGks_block_descent (m_blk := fun j ↦ nt * ms_blk j)
    (fun j ↦ flattenDynForwardOp (H_blk j)) (Θ_blk j) b_blk heps hlam j
    hu_mem hr_mem hu_min hmuBar hM hdiff_dyn hJ hAlpha hBeta0 hBeta1 hc1_0 hc1_1
    hAlphaMin0 hAlphaMin

/-- **Fixed-parameter reduction of dynamic streaming (`s-NL-RMM-GKS`, dynamic) with ANISO-TV to
linear dynamic `s-RMM-GKS` (`sec:dyn_alg`, lines 1413–1416)**: when `p` is fixed at `p₀` and
ANISO-TV (`flattenAnisoTVOp L_s L_t`) is used across all $N$ blocks, the concrete `sRmmgksRun`
trajectory coincides with `sRmmgksRun` at `p₀`, carries subspace membership across blocks,
produces `IsEnlargeTrajectory` steps in each block cycle `sRmmgksBlockCycle`, and decreases the
block `jointObjective`. -/
theorem dynStreaming_fixedParam_anisoTV_sRmmgks {N nt ns ds dt np r : ℕ}
    {ms_blk : Fin N → ℕ}
    (H_blk : (j : Fin N) → Fin nt → EuclideanSpace ℝ (Fin np) → Matrix (Fin (ms_blk j)) (Fin ns) ℝ)
    (L_s : Matrix (Fin ds) (Fin ns) ℝ) (L_t : Matrix (Fin dt) (Fin nt) ℝ)
    (b_blk : (j : Fin N) → EuclideanSpace ℝ (Fin (nt * ms_blk j)))
    {eps : ℝ} (heps : eps ≠ 0) {lam : Fin N → ℝ} (hlam : ∀ j, 0 ≤ lam j)
    (p₀ : EuclideanSpace ℝ (Fin np)) (pStream : Fin (N + 1) → EuclideanSpace ℝ (Fin np))
    (hp : ∀ j, pStream j = p₀)
    (c : Fin N → ℕ) (sCycle : Fin N → ℕ → ℕ)
    (u₀ : EuclideanSpace ℝ (Fin (nt * ns)))
    (V₀ : Matrix (Fin (nt * ns)) (Fin (r + 1)) ℝ) (hu₀ : u₀ ∈ colSubspace V₀) :
    let stream := sRmmgksRun (fun j ↦ flattenDynForwardOp (H_blk j) (pStream (Fin.castSucc j)))
      (flattenAnisoTVOp L_s L_t) b_blk eps lam c sCycle u₀ V₀
    let cycle := sRmmgksBlockCycle
      (fun j ↦ flattenDynForwardOp (H_blk j) (pStream (Fin.castSucc j)))
      (flattenAnisoTVOp L_s L_t) b_blk eps lam c sCycle u₀ V₀
    stream = sRmmgksRun (fun j ↦ flattenDynForwardOp (H_blk j) p₀)
        (flattenAnisoTVOp L_s L_t) b_blk eps lam c sCycle u₀ V₀ ∧
      (∀ j : Fin (N + 1), (stream j).1 ∈ colSubspace (stream j).2) ∧
      (∀ (j : Fin N) (i : Fin (c j)),
        IsEnlargeTrajectory (flattenDynForwardOp (H_blk j) (pStream (Fin.castSucc j)))
          (flattenAnisoTVOp L_s L_t) (b_blk j) eps (lam j)
          (colSubspace (cycle j (Fin.castSucc i)).2) (sCycle j i.1)
          (cycle j (Fin.castSucc i)).1 (cycle j (Fin.succ i)).1) ∧
      ∀ j : Fin N,
        jointObjective (flattenDynForwardOp (H_blk j)) (flattenAnisoTVOp L_s L_t) (b_blk j)
            eps (lam j) (stream (Fin.succ j)).1 (pStream (Fin.succ j)) ≤
          jointObjective (flattenDynForwardOp (H_blk j)) (flattenAnisoTVOp L_s L_t) (b_blk j)
            eps (lam j) (stream (Fin.castSucc j)).1 (pStream (Fin.castSucc j)) := by
  intro stream cycle
  have hstream_eq : stream = sRmmgksRun (fun j ↦ flattenDynForwardOp (H_blk j) p₀)
      (flattenAnisoTVOp L_s L_t) b_blk eps lam c sCycle u₀ V₀ :=
    funext fun j ↦ sRmmgksRun_congr (flattenAnisoTVOp L_s L_t) b_blk eps lam c sCycle u₀ V₀
      fun i _ ↦ congrArg (flattenDynForwardOp (H_blk i)) (hp (Fin.castSucc i))
  have hmon := sRmmgks_block_monotone
    (fun j ↦ flattenDynForwardOp (H_blk j) (pStream (Fin.castSucc j)))
    (flattenAnisoTVOp L_s L_t) b_blk heps hlam c sCycle u₀ V₀ hu₀
  refine ⟨hstream_eq, hmon.1, fun j i ↦ (hmon.2 j).1 i, fun j ↦ ?_⟩
  simpa only [jointObjective_def, hp, hstream_eq] using (hmon.2 j).2.2

end DynamicAlgorithmsAndConvergence

/-! ### 5. Concrete Non-Degenerate `nt = 2, ns = 2` Dynamic Witness -/

section DynamicConvergenceWitness

open scoped Matrix Matrix.Norms.L2Operator

private def skew2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 0 else -1)
    else (if j = 0 then 1 else 0)

private lemma rot2_eq_cos_smul_add_sin_smul (θ : ℝ) :
    rot2 θ = Real.cos θ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sin θ • skew2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rot2_def, skew2]

private noncomputable def dynRot2Deriv (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (-Real.sin θ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.cos θ • skew2

private lemma l2_opNorm_dynRot2Deriv (θ : ℝ) : ‖dynRot2Deriv θ‖ = 1 := by
  have hone : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 :=
    le_antisymm Matrix.l2_opNorm_one_le (by simp)
  have horth : (dynRot2Deriv θ)ᵀ * dynRot2Deriv θ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [dynRot2Deriv, skew2, Matrix.mul_apply, Fin.sum_univ_two, Function.swap] <;>
      nlinarith [Real.sin_sq_add_cos_sq θ]
  have hsq : ‖dynRot2Deriv θ‖ * ‖dynRot2Deriv θ‖ = 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self (dynRot2Deriv θ),
      Matrix.conjTranspose_eq_transpose_of_trivial, horth, hone]
  nlinarith [norm_nonneg (dynRot2Deriv θ)]

private lemma rot2_frame_regularity (c : ℝ) :
    let H_c : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 2) (Fin 2) ℝ := fun p ↦ rot2 (p 0 + c)
    HasBoundedSecondDeriv H_c 1 1 ∧ HasBoundedOnBall H_c 1 1 := by
  intro H_c
  let proj0 := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0
  let θ_fn : EuclideanSpace ℝ (Fin 1) → ℝ := fun q ↦ proj0 q + c
  have hθ_fd : ∀ q, HasFDerivAt θ_fn proj0 q := fun q ↦
    (proj0.hasFDerivAt.add (hasFDerivAt_const c q)).congr_fderiv (add_zero proj0)
  have hH_eq : H_c = fun q ↦
      Real.cos (θ_fn q) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sin (θ_fn q) • skew2 :=
    funext fun q ↦ rot2_eq_cos_smul_add_sin_smul (θ_fn q)
  have hfd1 : ∀ q, HasFDerivAt H_c
      (((-Real.sin (θ_fn q)) • proj0).smulRight (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (Real.cos (θ_fn q) • proj0).smulRight skew2) q := fun q ↦ by
    rw [hH_eq]
    have h1 := ((Real.hasDerivAt_cos (θ_fn q)).comp_hasFDerivAt q (hθ_fd q)).smul_const
      (1 : Matrix (Fin 2) (Fin 2) ℝ)
    have h2 := ((Real.hasDerivAt_sin (θ_fn q)).comp_hasFDerivAt q (hθ_fd q)).smul_const skew2
    exact h1.add h2
  have hpart1 : ∀ q (k : Fin 1),
      partialForwardOp H_c q k = dynRot2Deriv (θ_fn q) := fun q k ↦ by
    obtain rfl : k = 0 := Fin.eq_zero k
    rw [partialForwardOp_def, (hfd1 q).fderiv]
    simp [dynRot2Deriv, proj0, EuclideanSpace.single]
  have hpart2 : ∀ q (k l : Fin 1),
      partial2ForwardOp H_c q k l = -(rot2 (θ_fn q)) := fun q k l ↦ by
    obtain rfl : k = 0 := Fin.eq_zero k; obtain rfl : l = 0 := Fin.eq_zero l
    have hfd2 : HasFDerivAt (fun z ↦ dynRot2Deriv (θ_fn z))
        (((-Real.cos (θ_fn q)) • proj0).smulRight (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          ((-Real.sin (θ_fn q)) • proj0).smulRight skew2) q := by
      have h1 := ((Real.hasDerivAt_sin (θ_fn q)).neg.comp_hasFDerivAt q (hθ_fd q)).smul_const
        (1 : Matrix (Fin 2) (Fin 2) ℝ)
      have h2 := ((Real.hasDerivAt_cos (θ_fn q)).comp_hasFDerivAt q (hθ_fd q)).smul_const skew2
      exact h1.add h2
    rw [partial2ForwardOp_def, show (fun z ↦ partialForwardOp H_c z 0) =
        fun z ↦ dynRot2Deriv (θ_fn z) from funext fun z ↦ hpart1 z 0, hfd2.fderiv,
      rot2_eq_cos_smul_add_sin_smul]
    ext i j; simp [proj0, EuclideanSpace.single]; ring
  have hcd : ContDiff ℝ 2 H_c := by
    rw [hH_eq]
    have haff : ContDiff ℝ 2 θ_fn := proj0.contDiff.add contDiff_const
    exact ((Real.contDiff_cos.comp haff).smul contDiff_const).add
      ((Real.contDiff_sin.comp haff).smul contDiff_const)
  exact ⟨hasBoundedSecondDeriv_iff.mpr ⟨hcd, one_pos, one_pos,
    fun q k ↦ by rw [hpart1 q k, l2_opNorm_dynRot2Deriv],
    fun q k l ↦ by rw [hpart2 q k l, norm_neg, l2_opNorm_rot2]⟩,
    hasBoundedOnBall_iff.mpr ⟨one_pos, one_pos, fun q _ ↦ (l2_opNorm_rot2 _).le⟩⟩

private noncomputable def witnessH_t :
    Fin 2 → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 2) (Fin 2) ℝ :=
  fun t p ↦ rot2 (p 0 + if t = 0 then 0 else 1)

private def witnessL : Matrix (Fin 1) (Fin 2) ℝ := forwardDiffMatrix 2

private noncomputable def witnessUDyn : EuclideanSpace ℝ (Fin 2 × Fin 2) :=
  WithLp.toLp 2 fun tx ↦ (tx.1 : ℝ) + 2 * (tx.2 : ℝ)

private noncomputable def witnessBDyn : EuclideanSpace ℝ (Fin 2 × Fin 2) :=
  WithLp.toLp 2 fun _ ↦ (1 : ℝ)

private def witnessLHat : Matrix (Fin 1) (Fin 1 × (Fin 2 ⊕ Fin 2)) ℝ := 0

private lemma witness_anisoTV_norm_and_l1 :
    ‖flattenAnisoTVOp witnessL witnessL‖ ≤ Real.sqrt 8 ∧
      ∑ k : Fin (2 * 1 + 1 * 2),
        |(flattenAnisoTVOp witnessL witnessL *ᵥ (flattenDynVec witnessUDyn).ofLp) k| = 6 := by
  have hL_norm : ‖witnessL‖ ≤ 2 := l2_opNorm_forwardDiffMatrix_le 2
  have hD₁_norm : ‖flattenAnisoTVOp witnessL witnessL‖ ≤ Real.sqrt 8 :=
    (l2_opNorm_flattenAnisoTVOp_le witnessL witnessL).trans
      (Real.sqrt_le_sqrt (by nlinarith [norm_nonneg witnessL]))
  refine ⟨hD₁_norm, ?_⟩
  rw [anisoTV_l1_flattenAnisoTVOp]
  simp only [witnessL, Fin.sum_univ_one, Fin.sum_univ_two]
  rw [forwardDiffMatrix_mulVec 2, forwardDiffMatrix_mulVec 2,
    forwardDiffMatrix_mulVec 2, forwardDiffMatrix_mulVec 2]
  simp [witnessUDyn]
  norm_num

/-- Concrete `nt = 2, ns = 2` non-degenerate dynamic witness verifying dimension-free per-frame
regularity transfer (`HasBoundedSecondDeriv` and `HasBoundedOnBall` with constants `1, 1` on planar
rotation frames `rot2 (p 0 + offset_t)`), `SOLVE-OF` velocity subproblem solvability
(`exists_isMinOn_ofVelocityObj_two_two`), ANISO-TV operator norm and $\ell_1$ preservation, and
concrete fixed-parameter reduction trajectories (`rmmgksRunSeq`, `enlargeRun`, `sRmmgksRun`). -/
theorem exists_dynNlRmmGks_convergence_witness :
    ∃ (H_t : Fin 2 → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 2) (Fin 2) ℝ)
      (L : Matrix (Fin 1) (Fin 2) ℝ)
      (u_dyn b_dyn : EuclideanSpace ℝ (Fin 2 × Fin 2))
      (L_hat : Matrix (Fin 1) (Fin 1 × (Fin 2 ⊕ Fin 2)) ℝ),
      let V₀ : Matrix (Fin 4) (Fin 2) ℝ :=
        Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0;
      let u₀ : EuclideanSpace ℝ (Fin 4) := V₀.toEuclideanLin (WithLp.toLp 2 ![1, 1]);
      (∀ t, HasBoundedSecondDeriv (H_t t) 1 1 ∧ HasBoundedOnBall (H_t t) 1 1) ∧
      HasBoundedSecondDeriv (flattenDynForwardOp H_t) 1 1 ∧
      HasBoundedOnBall (flattenDynForwardOp H_t) 1 1 ∧
      ‖flattenAnisoTVOp L L‖ ≤ Real.sqrt 8 ∧
      ∑ k, |(flattenAnisoTVOp L L *ᵥ (flattenDynVec u_dyn).ofLp) k| = 6 ∧
      dataMisfit (flattenDynForwardOp H_t) (flattenDynVec b_dyn) (flattenDynVec u_dyn)
          (0 : EuclideanSpace ℝ (Fin 1)) =
        ∑ t : Fin 2, dataMisfit (H_t t) (frameSlice b_dyn t) (frameSlice u_dyn t)
          (0 : EuclideanSpace ℝ (Fin 1)) ∧
      (∃ sStar : EuclideanSpace ℝ (Fin 1 × (Fin 2 ⊕ Fin 2)),
        ∀ s : EuclideanSpace ℝ (Fin 1 × (Fin 2 ⊕ Fin 2)),
          ofVelocityObj (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
              L_hat u_dyn.ofLp 1 2 2 sStar.ofLp ≤
            ofVelocityObj (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
              L_hat u_dyn.ofLp 1 2 2 s.ofLp) ∧
      (let traj := rmmgksRunSeq (fun _ : ℕ ↦ flattenDynForwardOp H_t 0)
          (dynPlugInRegSchedule false 1 (flattenAnisoTVOp L L) (fun _ ↦ 0))
          (flattenDynVec b_dyn) 1 1 (fun _ ↦ 1) u₀ V₀;
        traj = rmmgksRun (flattenDynForwardOp H_t 0) (flattenAnisoTVOp L L)
          (flattenDynVec b_dyn) 1 1 (fun _ ↦ 1) u₀ V₀ ∧
        (∀ k, (traj k).1 ∈ colSubspace (traj k).2) ∧
        (∀ k, IsEnlargeTrajectory (flattenDynForwardOp H_t 0)
          (dynPlugInRegSchedule false 1 (flattenAnisoTVOp L L) (fun _ ↦ 0) k)
          (flattenDynVec b_dyn) 1 1 (colSubspace (traj k).2) 1 (traj k).1 (traj (k + 1)).1) ∧
        Antitone (fun k ↦ jointObjective (flattenDynForwardOp H_t)
          (flattenAnisoTVOp L L) (flattenDynVec b_dyn) 1 1 (traj k).1 0)) ∧
      (let en := enlargeRun (flattenDynForwardOp H_t 0)
          (flattenOfRegularizerOp (0 : Matrix (Fin 1) (Fin 2 × Fin 2) ℝ) (fun _ ↦ 1) (fun _ ↦ 1))
          (flattenDynVec b_dyn) 1 1 V₀ u₀ 1;
        IsEnlargeTrajectory (flattenDynForwardOp H_t 0)
          (flattenOfRegularizerOp (0 : Matrix (Fin 1) (Fin 2 × Fin 2) ℝ) (fun _ ↦ 1) (fun _ ↦ 1))
          (flattenDynVec b_dyn) 1 1 (colSubspace V₀) 1 u₀ en.1 ∧
        linearObjective (flattenDynForwardOp H_t 0)
          (flattenOfRegularizerOp (0 : Matrix (Fin 1) (Fin 2 × Fin 2) ℝ) (fun _ ↦ 1) (fun _ ↦ 1))
          (flattenDynVec b_dyn) 1 1 en.1 ≤
        linearObjective (flattenDynForwardOp H_t 0)
          (flattenOfRegularizerOp (0 : Matrix (Fin 1) (Fin 2 × Fin 2) ℝ) (fun _ ↦ 1) (fun _ ↦ 1))
          (flattenDynVec b_dyn) 1 1 u₀) ∧
      (let stream := sRmmgksRun (fun _ : Fin 2 ↦ flattenDynForwardOp H_t 0)
          (flattenAnisoTVOp L L) (fun _ : Fin 2 ↦ flattenDynVec b_dyn) 1 (fun _ ↦ 1)
          (fun _ ↦ 1) (fun _ _ ↦ 1) u₀ V₀;
        let cycle := sRmmgksBlockCycle (fun _ : Fin 2 ↦ flattenDynForwardOp H_t 0)
          (flattenAnisoTVOp L L) (fun _ : Fin 2 ↦ flattenDynVec b_dyn) 1 (fun _ ↦ 1)
          (fun _ ↦ 1) (fun _ _ ↦ 1) u₀ V₀;
        stream = sRmmgksRun (fun _ : Fin 2 ↦ flattenDynForwardOp H_t 0)
          (flattenAnisoTVOp L L) (fun _ : Fin 2 ↦ flattenDynVec b_dyn) 1 (fun _ ↦ 1)
          (fun _ ↦ 1) (fun _ _ ↦ 1) u₀ V₀ ∧
        (∀ j : Fin 3, (stream j).1 ∈ colSubspace (stream j).2) ∧
        (∀ (j : Fin 2) (i : Fin 1),
          IsEnlargeTrajectory (flattenDynForwardOp H_t 0)
            (flattenAnisoTVOp L L) (flattenDynVec b_dyn) 1 1
            (colSubspace (cycle j (Fin.castSucc i)).2) 1
            (cycle j (Fin.castSucc i)).1 (cycle j (Fin.succ i)).1) ∧
        ∀ j : Fin 2,
          jointObjective (flattenDynForwardOp H_t) (flattenAnisoTVOp L L) (flattenDynVec b_dyn)
            1 1 (stream (Fin.succ j)).1 0 ≤
          jointObjective (flattenDynForwardOp H_t) (flattenAnisoTVOp L L) (flattenDynVec b_dyn)
            1 1 (stream (Fin.castSucc j)).1 0) := by
  have hframe_reg : ∀ t : Fin 2,
      HasBoundedSecondDeriv (witnessH_t t) 1 1 ∧ HasBoundedOnBall (witnessH_t t) 1 1 :=
    fun t ↦ rot2_frame_regularity (if t = 0 then 0 else 1)
  obtain ⟨hD₁_norm, hTV_l1⟩ := witness_anisoTV_norm_and_l1
  have hsd := hasBoundedSecondDeriv_flattenDynForwardOp fun t ↦ (hframe_reg t).1
  have hbb := hasBoundedOnBall_flattenDynForwardOp fun t ↦ (hframe_reg t).2
  have hmis := dataMisfit_flattenDynForwardOp_eq_sum witnessH_t witnessBDyn witnessUDyn 0
  have hof := exists_isMinOn_ofVelocityObj_two_two
    (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
    witnessLHat witnessUDyn.ofLp zero_le_one
  let V₀ : Matrix (Fin 4) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0
  let u₀ : EuclideanSpace ℝ (Fin 4) := V₀.toEuclideanLin (WithLp.toLp 2 ![1, 1])
  have hu₀ : u₀ ∈ colSubspace V₀ := toEuclideanLin_mem_colSubspace V₀ _
  have hrmm_red := dynFixedParam_anisoTV_rmmgks (tau := 1) witnessH_t witnessL witnessL
    (fun _ ↦ 0) (flattenDynVec witnessBDyn) one_ne_zero zero_le_one
    0 (fun _ ↦ 0) (fun _ ↦ rfl) (fun _ ↦ 1) u₀ V₀ hu₀
  have hof_red := dynFixedParam_of_step_descent witnessH_t
    (0 : Matrix (Fin 1) (Fin 2 × Fin 2) ℝ) (fun _ _ ↦ 1) (fun _ _ ↦ 1)
    (flattenDynVec witnessBDyn) one_ne_zero (fun _ ↦ zero_le_one) 0 0 1 V₀ u₀ hu₀
  have hstrm_red := dynStreaming_fixedParam_anisoTV_sRmmgks (r := 1)
    (fun _ : Fin 2 ↦ witnessH_t) witnessL witnessL
    (fun _ : Fin 2 ↦ flattenDynVec witnessBDyn) one_ne_zero (fun _ ↦ zero_le_one)
    0 (fun _ ↦ 0) (fun _ ↦ rfl) (fun _ ↦ 1) (fun _ _ ↦ 1) u₀ V₀ hu₀
  exact ⟨witnessH_t, witnessL, witnessUDyn, witnessBDyn, witnessLHat,
    hframe_reg, hsd, hbb, hD₁_norm, hTV_l1, hmis, hof, hrmm_red, hof_red, hstrm_red⟩

end DynamicConvergenceWitness

end Papers.arxiv_2605_06336

end
