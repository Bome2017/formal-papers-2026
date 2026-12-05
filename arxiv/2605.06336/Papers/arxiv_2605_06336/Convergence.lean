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

public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.ClusterPt
public import Papers.arxiv_2605_06336.Majorization
public import Papers.arxiv_2605_06336.ParameterStep

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Stationarity and Convergence Theory for Alternating Nonlinear RMM-GKS

Formalization of the joint smoothed $\ell_1$-regularized nonlinear inverse-problem objective,
alternating majorization–minimization and damped Gauss–Newton descent analysis, stationary
cluster-point convergence, multiple-inner-iteration extension, and concrete non-degenerate
instantiation from Okunola, Pasha, Kilmer, Nagy, and de Sturler, *Nonlinear RMM-GKS for
Large-Scale Dynamic and Streaming Inverse Problems with Uncertain Forward Operators*
(`arXiv:2605.06336`, Section 4.4 and Appendix A).

## Main declarations

* **Joint objective and partial gradients**: `Papers.arxiv_2605_06336.jointObjective`,
  `Papers.arxiv_2605_06336.jointObjective_zero_lam`,
  `Papers.arxiv_2605_06336.jointObjective_nonneg`,
  `Papers.arxiv_2605_06336.unsmoothedLinearObjective_le_jointObjective`,
  `Papers.arxiv_2605_06336.jointObjective_sub_eq_dataMisfit_sub`,
  `Papers.arxiv_2605_06336.hasGradientAt_jointObjective_u`,
  `Papers.arxiv_2605_06336.hasGradientAt_jointObjective_p`,
  `Papers.arxiv_2605_06336.continuous_jointGrad_u`,
  `Papers.arxiv_2605_06336.continuous_jointGrad_p`.
* **Majorant Hessian iterate bound and image-step descent**:
  `Papers.arxiv_2605_06336.l2_opNorm_majorantHessian_iter_le`,
  `Papers.arxiv_2605_06336.iSup_l2_opNorm_majorantHessian_iter_le`,
  `Papers.arxiv_2605_06336.jointObjective_u_descent_of_isMinOn`,
  `Papers.arxiv_2605_06336.jointObjective_u_descent_of_colRange`,
  `Papers.arxiv_2605_06336.exists_not_u_descent_without_mem`.
* **Parameter-step Armijo descent and uniform step-size bounds**:
  `Papers.arxiv_2605_06336.jointObjective_p_descent_of_armijo`,
  `Papers.arxiv_2605_06336.norm_paramMisfitGrad_le_on_closedBall`,
  `Papers.arxiv_2605_06336.uniformAlphaMin`,
  `Papers.arxiv_2605_06336.uniformAlphaMin_pos_and_le_armijoStepParam`.
* **Outer-iteration convergence and stationary cluster points**:
  `Papers.arxiv_2605_06336.nlRmmGks_global_descent`,
  `Papers.arxiv_2605_06336.nlRmmGks_grad_sq_summable`,
  `Papers.arxiv_2605_06336.nlRmmGks_tendsto_grad_zero`,
  `Papers.arxiv_2605_06336.nlRmmGks_stationary_of_mapClusterPt`,
  `Papers.arxiv_2605_06336.nlRmmGks_exists_stationary_clusterPt`.
* **Multiple inner iterations**: `Papers.arxiv_2605_06336.nlRmmGks_multiInner_u_descent`,
  `Papers.arxiv_2605_06336.nlRmmGks_multiInner_p_descent`,
  `Papers.arxiv_2605_06336.nlRmmGks_multiInner_summable`,
  `Papers.arxiv_2605_06336.nlRmmGks_multiInner_tendsto_grad_zero`,
  `Papers.arxiv_2605_06336.nlRmmGks_multiInner_stationary_of_mapClusterPt`.
* **Concrete non-degenerate convergence witness**:
  `Papers.arxiv_2605_06336.exists_nlRmmGks_convergence_witness`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2605.06336`):
* Section 4 (`\label{eq:nonlinear_joint}`, `\label{sec:convergence}`, `\label{assump:regularity}`,
  `\label{thm:convergence}` and remarks): `jointObjective`,
  `unsmoothedLinearObjective_le_jointObjective`, `nlRmmGks_tendsto_grad_zero`,
  `nlRmmGks_stationary_of_mapClusterPt`, `nlRmmGks_exists_stationary_clusterPt`.
* Appendix A.3 (`\label{lem:Q_bound}`, `\eqref{eq:mu_bound}`, `\label{lem:u_descent}`,
  `\eqref{eq:descent_bound}`, `\label{lem:p_descent}`): `l2_opNorm_majorantHessian_iter_le`,
  `iSup_l2_opNorm_majorantHessian_iter_le`, `jointObjective_u_descent_of_isMinOn`,
  `jointObjective_u_descent_of_colRange`, `exists_not_u_descent_without_mem`,
  `jointObjective_p_descent_of_armijo`.
* Appendix A.4 (`\eqref{eq:global_descent}`, `\eqref{eq:summability}`):
  `norm_paramMisfitGrad_le_on_closedBall`, `uniformAlphaMin_pos_and_le_armijoStepParam`,
  `nlRmmGks_global_descent`, `nlRmmGks_grad_sq_summable`, `nlRmmGks_tendsto_grad_zero`.
* Appendix A.5 (`\label{thm:convergence_multi}`, `\eqref{eq:u_multi}`, `\eqref{eq:p_multi}`):
  `nlRmmGks_multiInner_u_descent`, `nlRmmGks_multiInner_p_descent`, `nlRmmGks_multiInner_summable`,
  `nlRmmGks_multiInner_tendsto_grad_zero`, `nlRmmGks_multiInner_stationary_of_mapClusterPt`.

See `Papers/arxiv_2605_06336/README.md` (`## Formalization Notes`) for notes on standing
invariants in Appendix A.3–A.4.
-/

@[expose] public section

namespace Papers.arxiv_2605_06336

open Filter Metric Set
open scoped Topology Matrix Matrix.Norms.L2Operator MatrixOrder InnerProductSpace
  RealInnerProductSpace

/-! ### 1. Joint Smoothed Objective, Partial Gradients, and Joint Gradient Continuity -/

section JointObjectiveBasic

variable {m n d np : ℕ} (H : EuclideanSpace ℝ (Fin np) → Matrix (Fin m) (Fin n) ℝ)
  (Ψ : Matrix (Fin d) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))

/-- Joint smoothed $\ell_1$-regularized nonlinear inverse-problem objective
$\mathcal{J}_{\varepsilon,\lambda}(\mathbf{u}, \mathbf{p}) =
\frac{1}{2}\|\mathbf{H}(\mathbf{p})\mathbf{u} - \mathbf{b}\|_2^2 +
\lambda \sum_{j=1}^d \phi_\varepsilon((\boldsymbol{\Psi}\mathbf{u})_j)$. -/
noncomputable def jointObjective (eps lam : ℝ) (u : EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin np)) : ℝ := linearObjective (H p) Ψ b eps lam u

lemma jointObjective_def (eps lam : ℝ) (u : EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin np)) :
    jointObjective H Ψ b eps lam u p = linearObjective (H p) Ψ b eps lam u := rfl

@[simp, grind =] lemma jointObjective_zero_lam (eps : ℝ) (u : EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin np)) : jointObjective H Ψ b eps 0 u p = dataMisfit H b u p := by
  rw [jointObjective_def, linearObjective_zero_lam, dataMisfit_apply]

@[simp, grind =] lemma jointObjective_neg_eps (eps lam : ℝ) (u : EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin np)) :
    jointObjective H Ψ b (-eps) lam u p = jointObjective H Ψ b eps lam u p := by
  rw [jointObjective_def, jointObjective_def, linearObjective_neg_eps]

/-- Nonnegativity of `Papers.arxiv_2605_06336.jointObjective` whenever $\lambda \ge 0$. -/
theorem jointObjective_nonneg (eps : ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (u : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin np)) :
    0 ≤ jointObjective H Ψ b eps lam u p := by
  rw [jointObjective_def, linearObjective_def, smoothedL1Penalty_def]
  exact add_nonneg (by positivity)
    (mul_nonneg hlam (Finset.sum_nonneg fun _ _ ↦ smoothedAbs_nonneg eps _))

/-- Dominance of the unsmoothed $\ell_1$ joint objective by
`Papers.arxiv_2605_06336.jointObjective` for $\lambda \ge 0$. -/
theorem unsmoothedLinearObjective_le_jointObjective (eps : ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (u : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin np)) :
    unsmoothedLinearObjective (H p) Ψ b lam u ≤ jointObjective H Ψ b eps lam u p := by
  rw [jointObjective_def]; exact unsmoothedLinearObjective_le_linearObjective (H p) Ψ b eps hlam u

/-- Because the smoothed $\ell_1$ regularizer is independent of $\mathbf{p}$, parameter changes at
fixed $\mathbf{u}$ change `jointObjective` by the exact change in `dataMisfit`. -/
theorem jointObjective_sub_eq_dataMisfit_sub (eps lam : ℝ) (u : EuclideanSpace ℝ (Fin n))
    (p₁ p₂ : EuclideanSpace ℝ (Fin np)) :
    jointObjective H Ψ b eps lam u p₁ - jointObjective H Ψ b eps lam u p₂ =
      dataMisfit H b u p₁ - dataMisfit H b u p₂ := by
  rw [jointObjective_def, jointObjective_def, linearObjective_def, linearObjective_def,
    dataMisfit_apply, dataMisfit_apply]; ring

/-- Partial gradient of `Papers.arxiv_2605_06336.jointObjective` with respect to $\mathbf{u}$
when $\varepsilon \ne 0$. -/
theorem hasGradientAt_jointObjective_u {eps : ℝ} (heps : eps ≠ 0) (lam : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin np)) :
    HasGradientAt (fun v ↦ jointObjective H Ψ b eps lam v p)
      (linearObjectiveGrad (H p) Ψ b eps lam u) u :=
  hasGradientAt_linearObjective (H p) Ψ b heps lam u

end JointObjectiveBasic

section JointObjectiveContinuity

/-- Partial gradient of `Papers.arxiv_2605_06336.jointObjective` with respect to $\mathbf{p}$
whenever $\mathbf{H}$ is Fréchet differentiable at $\mathbf{p}$. -/
theorem hasGradientAt_jointObjective_p {m n d np : ℕ}
    {H : EuclideanSpace ℝ (Fin np) → Matrix (Fin m) (Fin n) ℝ}
    (Ψ : Matrix (Fin d) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (eps lam : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) {p : EuclideanSpace ℝ (Fin np)} (hH : DifferentiableAt ℝ H p) :
    HasGradientAt (fun q ↦ jointObjective H Ψ b eps lam u q) (paramMisfitGrad H b u p) p := by
  have heq : (fun q ↦ jointObjective H Ψ b eps lam u q) =
      fun q ↦ dataMisfit H b u q + lam * smoothedL1Penalty eps (Ψ *ᵥ u.ofLp) := by
    ext q; rw [jointObjective_def, linearObjective_def, dataMisfit_apply]
  rw [heq, hasGradientAt_iff_hasFDerivAt]
  exact ((hasGradientAt_dataMisfit b u hH).hasFDerivAt.add_const _).congr_fderiv (by ext; rfl)

private lemma continuous_sum_univ {X : Type*} [TopologicalSpace X] {n : ℕ} {f : Fin n → X → ℝ}
    (hf : ∀ i, Continuous (f i)) : Continuous (fun x ↦ ∑ i : Fin n, f i x) := by
  classical
  have hind : ∀ s : Finset (Fin n), Continuous (fun x ↦ ∑ i ∈ s, f i x) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s has ih =>
      rw [show (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
        funext fun _ ↦ Finset.sum_insert has]
      exact (hf a).add ih
  exact hind Finset.univ

private lemma continuous_toEuclideanLin_bilin {X : Type*} [TopologicalSpace X] {m n : ℕ}
    {A : X → Matrix (Fin m) (Fin n) ℝ} {u : X → EuclideanSpace ℝ (Fin n)}
    (hA : Continuous A) (hu : Continuous u) : Continuous (fun x ↦ (A x).toEuclideanLin (u x)) := by
  have hentry : ∀ (r : Fin m) (c : Fin n), Continuous (fun x ↦ A x r c) := fun r c ↦
    ({ toFun := fun M : Matrix (Fin m) (Fin n) ℝ ↦ M r c, map_add' := fun _ _ ↦ rfl,
       map_smul' := fun _ _ ↦ rfl } : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] ℝ
      ).continuous_of_finiteDimensional.comp hA
  have hcoord : Continuous (fun x ↦ fun r : Fin m ↦ ((A x) *ᵥ (u x).ofLp) r) :=
    continuous_pi fun r ↦ by
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_sum_univ fun j ↦
        (hentry r j).mul ((EuclideanSpace.proj j).continuous.comp hu)
  exact (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp hcoord

/-- Joint continuity of $(\mathbf{u}, \mathbf{p}) \mapsto
\nabla_{\mathbf{u}}\mathcal{J}_{\varepsilon,\lambda}(\mathbf{u}, \mathbf{p})$ under
`HasBoundedSecondDeriv` and $\varepsilon \ne 0$. -/
theorem continuous_jointGrad_u {m n d np : ℕ}
    {H : EuclideanSpace ℝ (Fin np) → Matrix (Fin m) (Fin n) ℝ}
    (Ψ : Matrix (Fin d) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {C_H C_HH eps : ℝ} (hH : HasBoundedSecondDeriv H C_H C_HH) (heps : eps ≠ 0) (lam : ℝ) :
    Continuous (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin np) ↦
      linearObjectiveGrad (H z.2) Ψ b eps lam z.1) := by
  have hcontH : Continuous (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin np) ↦ H z.2) :=
    (hasBoundedSecondDeriv_iff.mp hH).1.continuous.comp continuous_snd
  let trMap : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin m) ℝ :=
    { toFun := Matrix.transpose
      map_add' := Matrix.transpose_add
      map_smul' := Matrix.transpose_smul }
  have hcontHT : Continuous (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin np) ↦
      (H z.2)ᵀ) := trMap.continuous_of_finiteDimensional.comp hcontH
  have hdata : Continuous (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin np) ↦
      (H z.2)ᵀ.toEuclideanLin ((H z.2).toEuclideanLin z.1 - b)) :=
    continuous_toEuclideanLin_bilin hcontHT
      ((continuous_toEuclideanLin_bilin hcontH continuous_fst).sub continuous_const)
  have hpsi : ∀ j : Fin d, Continuous
      (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin np) ↦ (Ψ *ᵥ z.1.ofLp) j) :=
    fun j ↦ by
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_sum_univ fun k ↦
        continuous_const.mul ((EuclideanSpace.proj k).continuous.comp continuous_fst)
  have hw : ∀ j : Fin d, Continuous (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin np) ↦
      majorantWeightSqDiag Ψ eps z.1 j * (Ψ *ᵥ z.1.ofLp) j) := fun j ↦ by
    have hsq : Continuous (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin np) ↦
        Real.sqrt ((Ψ *ᵥ z.1.ofLp) j ^ 2 + eps ^ 2)) :=
      Real.continuous_sqrt.comp (((hpsi j).pow 2).add continuous_const)
    have hinv : Continuous (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin np) ↦
        majorantWeightSqDiag Ψ eps z.1 j) := by
      rw [show (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin np) ↦
          majorantWeightSqDiag Ψ eps z.1 j) =
        fun z ↦ (Real.sqrt ((Ψ *ᵥ z.1.ofLp) j ^ 2 + eps ^ 2))⁻¹ from
          funext fun z ↦ majorantWeightSqDiag_eq_inv_sqrt Ψ eps z.1 j]
      exact hsq.inv₀ fun _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
    exact hinv.mul (hpsi j)
  have hreg : Continuous (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin np) ↦
      (EuclideanSpace.equiv (Fin n) ℝ).symm
        (lam • (Ψᵀ *ᵥ ((majorantWeights Ψ eps z.1) ^ 2 *ᵥ (Ψ *ᵥ z.1.ofLp))))) := by
    refine (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
    have hsimp : (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin np) ↦
        (lam • (Ψᵀ *ᵥ ((majorantWeights Ψ eps z.1) ^ 2 *ᵥ (Ψ *ᵥ z.1.ofLp)))) i) =
        fun z ↦ lam * ∑ j : Fin d, Ψ j i *
          (majorantWeightSqDiag Ψ eps z.1 j * (Ψ *ᵥ z.1.ofLp) j) := by
      ext z; rw [majorantWeights_sq]
      rw [show Matrix.diagonal (majorantWeightSqDiag Ψ eps z.1) *ᵥ (Ψ *ᵥ z.1.ofLp) =
        fun j ↦ majorantWeightSqDiag Ψ eps z.1 j * (Ψ *ᵥ z.1.ofLp) j from
          funext fun j ↦ Matrix.mulVec_diagonal _ _ j]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [hsimp]; exact continuous_const.mul (continuous_sum_univ fun j ↦ continuous_const.mul (hw j))
  have htot : (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin np) ↦
      linearObjectiveGrad (H z.2) Ψ b eps lam z.1) =
      fun z ↦ (H z.2)ᵀ.toEuclideanLin ((H z.2).toEuclideanLin z.1 - b) +
        (EuclideanSpace.equiv (Fin n) ℝ).symm
          (lam • (Ψᵀ *ᵥ ((majorantWeights Ψ eps z.1) ^ 2 *ᵥ (Ψ *ᵥ z.1.ofLp)))) := by
    ext z i; rw [linearObjectiveGrad_def]; simp [Matrix.toLpLin_apply]
  rw [htot]; exact hdata.add hreg

/-- Joint continuity of $(\mathbf{u}, \mathbf{p}) \mapsto
\nabla_{\mathbf{p}}\mathcal{J}_{\varepsilon,\lambda}(\mathbf{u}, \mathbf{p})$ under
`HasBoundedSecondDeriv`. -/
theorem continuous_jointGrad_p {m n np : ℕ}
    {H : EuclideanSpace ℝ (Fin np) → Matrix (Fin m) (Fin n) ℝ}
    (b : EuclideanSpace ℝ (Fin m)) {C_H C_HH : ℝ} (hH : HasBoundedSecondDeriv H C_H C_HH) :
    Continuous (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin np) ↦
      paramMisfitGrad H b z.1 z.2) := by
  have hcd := (hasBoundedSecondDeriv_iff.mp hH).1
  have hcontH : Continuous (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin np) ↦ H z.2) :=
    hcd.continuous.comp continuous_snd
  have hpart : ∀ i : Fin np, Continuous (fun p ↦ partialForwardOp H p i) := fun i ↦ by
    rw [show (fun p ↦ partialForwardOp H p i) = fun p ↦ fderiv ℝ H p (EuclideanSpace.single i 1)
      from funext fun p ↦ partialForwardOp_def H p i]
    exact (hcd.continuous_fderiv two_ne_zero).clm_apply continuous_const
  have hcoord : Continuous (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin np) ↦
      fun i : Fin np ↦ paramMisfitGrad H b z.1 z.2 i) :=
    continuous_pi fun i ↦ by
      rw [show (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin np) ↦
          paramMisfitGrad H b z.1 z.2 i) =
        fun z ↦ ⟪(partialForwardOp H z.2 i).toEuclideanLin z.1,
          (H z.2).toEuclideanLin z.1 - b⟫_ℝ from
          funext fun z ↦ paramMisfitGrad_apply_eq_inner H b z.1 z.2 i]
      exact Continuous.inner
        (continuous_toEuclideanLin_bilin ((hpart i).comp continuous_snd) continuous_fst)
        ((continuous_toEuclideanLin_bilin hcontH continuous_fst).sub continuous_const)
  exact (EuclideanSpace.equiv (Fin np) ℝ).symm.continuous.comp hcoord

end JointObjectiveContinuity

/-! ### 2. Majorant Hessian Iterate Bound and Subspace Image-Step Descent -/

section ImageStepDescent

/-- Per-iterate spectral norm bound on the majorant Hessian under `HasBoundedOnBall`. -/
theorem l2_opNorm_majorantHessian_iter_le {m n d np : ℕ}
    {H : EuclideanSpace ℝ (Fin np) → Matrix (Fin m) (Fin n) ℝ} {Ψ : Matrix (Fin d) (Fin n) ℝ}
    {u : ℕ → EuclideanSpace ℝ (Fin n)} {p : ℕ → EuclideanSpace ℝ (Fin np)}
    {R_p C_Hop C_Psi eps lam : ℝ} (hB : HasBoundedOnBall H R_p C_Hop) (hΨ : ‖Ψ‖ ≤ C_Psi)
    (heps : 0 < eps) (hlam : 0 ≤ lam) (k : ℕ) (hp : ‖p k‖ ≤ R_p) :
    ‖majorantHessian (H (p k)) Ψ eps lam (u k)‖ ≤ C_Hop ^ 2 + (lam / eps) * C_Psi ^ 2 :=
  l2_opNorm_majorantHessian_le_of_bounds (H (p k)) Ψ heps hlam
    ((hasBoundedOnBall_iff.mp hB).2.2 (p k) hp) hΨ (u k)

/-- Uniform supremum bound $\sup_k \|\mathbf{Q}^{(k)}(\mathbf{p}^{(k)})\|_2 \le C_{\mathbf{H}}^2 +
\frac{\lambda}{\varepsilon} C_{\boldsymbol{\Psi}}^2$ along bounded parameter iterates. -/
theorem iSup_l2_opNorm_majorantHessian_iter_le {m n d np : ℕ}
    {H : EuclideanSpace ℝ (Fin np) → Matrix (Fin m) (Fin n) ℝ} {Ψ : Matrix (Fin d) (Fin n) ℝ}
    (u : ℕ → EuclideanSpace ℝ (Fin n)) {p : ℕ → EuclideanSpace ℝ (Fin np)}
    {R_p C_Hop C_Psi eps lam : ℝ} (hB : HasBoundedOnBall H R_p C_Hop) (hΨ : ‖Ψ‖ ≤ C_Psi)
    (heps : 0 < eps) (hlam : 0 ≤ lam) (hp : ∀ k, ‖p k‖ ≤ R_p) :
    (⨆ k, ‖majorantHessian (H (p k)) Ψ eps lam (u k)‖) ≤ C_Hop ^ 2 + (lam / eps) * C_Psi ^ 2 :=
  iSup_l2_opNorm_majorantHessian_le Ψ (fun k ↦ H (p k)) u heps hlam
    (fun k ↦ (hasBoundedOnBall_iff.mp hB).2.2 (p k) (hp k)) hΨ

/-- Sufficient decrease of `jointObjective` from minimizing the quadratic majorant over any
submodule $S$ containing both $\mathbf{u}_k$ and $\mathbf{r}_k =
\nabla_{\mathbf{u}} \mathcal{J}_{\varepsilon,\lambda}(\mathbf{u}_k, \mathbf{p})$. -/
theorem jointObjective_u_descent_of_isMinOn {m n d np : ℕ}
    {H : EuclideanSpace ℝ (Fin np) → Matrix (Fin m) (Fin n) ℝ}
    {Ψ : Matrix (Fin d) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {u_k uNext : EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin np)} {eps lam muBar : ℝ}
    (hu_mem : u_k ∈ S) (hr_mem : linearObjectiveGrad (H p) Ψ b eps lam u_k ∈ S)
    (hmin : IsMinOn (quadraticMajorant (H p) Ψ b eps lam u_k) S uNext)
    (heps : 0 < eps) (hlam : 0 ≤ lam) (hmuBar : 0 < muBar)
    (hM : ‖majorantHessian (H p) Ψ eps lam u_k‖ ≤ muBar) :
    jointObjective H Ψ b eps lam uNext p ≤
      jointObjective H Ψ b eps lam u_k p -
        ‖linearObjectiveGrad (H p) Ψ b eps lam u_k‖ ^ 2 / (2 * muBar) := by
  rw [jointObjective_def, jointObjective_def]
  set r := linearObjectiveGrad (H p) Ψ b eps lam u_k
  have h2mu : 0 < 2 * muBar := mul_pos two_pos hmuBar
  rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le, div_le_iff₀ h2mu]
  by_cases hr : r = 0
  · have hdesc := linearObjective_le_of_quadraticMajorant_le (H p) Ψ b heps.ne' hlam (hmin hu_mem)
    rw [hr, norm_zero, zero_pow two_ne_zero]; exact mul_nonneg (sub_nonneg.mpr hdesc) h2mu.le
  · let α := ‖r‖ ^ 2 / ⟪r, (majorantHessian (H p) Ψ eps lam u_k).toEuclideanLin r⟫_ℝ
    have hq_min : quadraticMajorant (H p) Ψ b eps lam u_k uNext ≤
        quadraticMajorant (H p) Ψ b eps lam u_k (u_k - α • r) :=
      hmin (S.sub_mem hu_mem (S.smul_mem α hr_mem))
    have hq_ls := quadraticMajorant_exactLineSearch_le (H p) Ψ b eps hlam hM hr
    have hmaj := linearObjective_le_quadraticMajorant (H p) Ψ b heps.ne' hlam u_k uNext
    have hself := quadraticMajorant_self (H p) Ψ b heps.ne' lam u_k
    exact (div_le_iff₀ h2mu).mp (by linarith)

/-- Specialization of `jointObjective_u_descent_of_isMinOn` to the enlarged basis range
$\mathrm{range}[\mathbf{V}, \mathbf{r}_k]$ when $\mathbf{u}_k \in \mathrm{range}(\mathbf{V})$. -/
theorem jointObjective_u_descent_of_colRange {m n d np l : ℕ}
    {H : EuclideanSpace ℝ (Fin np) → Matrix (Fin m) (Fin n) ℝ}
    {Ψ : Matrix (Fin d) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {V : Matrix (Fin n) (Fin l) ℝ}
    {u_k uNext : EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin np)} {eps lam muBar : ℝ}
    (hu_mem : u_k ∈ LinearMap.range V.toEuclideanLin)
    (hmin : IsMinOn (quadraticMajorant (H p) Ψ b eps lam u_k)
      (LinearMap.range V.toEuclideanLin ⊔
        Submodule.span ℝ {linearObjectiveGrad (H p) Ψ b eps lam u_k} :
        Submodule ℝ (EuclideanSpace ℝ (Fin n))) uNext)
    (heps : 0 < eps) (hlam : 0 ≤ lam) (hmuBar : 0 < muBar)
    (hM : ‖majorantHessian (H p) Ψ eps lam u_k‖ ≤ muBar) :
    jointObjective H Ψ b eps lam uNext p ≤
      jointObjective H Ψ b eps lam u_k p -
        ‖linearObjectiveGrad (H p) Ψ b eps lam u_k‖ ^ 2 / (2 * muBar) :=
  jointObjective_u_descent_of_isMinOn (Submodule.mem_sup_left hu_mem)
    (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)) hmin heps hlam hmuBar hM

/-- Concrete `Fin 2` counterexample showing that when $\mathbf{u}_k \notin
\mathrm{range}[\mathbf{V}, \mathbf{r}_k]$, minimizing the quadratic majorant over
$\mathrm{range}[\mathbf{V}, \mathbf{r}_k]$ can strictly increase `jointObjective`. -/
theorem exists_not_u_descent_without_mem :
    ∃ (H : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 2) (Fin 2) ℝ)
      (Ψ : Matrix (Fin 2) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 2)) (V : Matrix (Fin 2) (Fin 1) ℝ)
      (u_k uNext : EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 1)) (eps lam muBar : ℝ),
      let r_k := linearObjectiveGrad (H p) Ψ b eps lam u_k
      let S : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
        LinearMap.range V.toEuclideanLin ⊔ Submodule.span ℝ {r_k}
      Vᵀ * V = 1 ∧ 0 < eps ∧ 0 < lam ∧ 0 < muBar ∧
      ‖majorantHessian (H p) Ψ eps lam u_k‖ ≤ muBar ∧
      r_k ≠ 0 ∧ uNext ∈ S ∧ IsMinOn (quadraticMajorant (H p) Ψ b eps lam u_k) S uNext ∧
      jointObjective H Ψ b eps lam u_k p < jointObjective H Ψ b eps lam uNext p := by
  let H : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let Ψ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(8 : ℝ), -1]
  let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 0 else 1
  let u_k : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(4 : ℝ), 0]
  let uNext : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), -3 / 8]
  let p : EuclideanSpace ℝ (Fin 1) := 0
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1]
  have hsqrt9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt25 : Real.sqrt 25 = 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hP2 : (majorantWeights Ψ 3 u_k) ^ 2 = Matrix.diagonal ![(1 / 5 : ℝ), 1 / 3] := by
    rw [majorantWeights_sq]; congr 1 with j; rw [majorantWeightSqDiag_eq_inv_sqrt]
    fin_cases j <;> simp [Ψ, u_k]; norm_num [hsqrt25]
  have hQ_eq : majorantHessian (H p) Ψ 3 5 u_k = Matrix.diagonal ![(2 : ℝ), 8 / 3] := by
    rw [majorantHessian_def, hP2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [H, Ψ, Matrix.diagonal]; all_goals norm_num
  have hr_eq : linearObjectiveGrad (H p) Ψ b 3 5 u_k = e₁ := by
    ext i; rw [linearObjectiveGrad_eq_majorantHessian_sub, hQ_eq]
    fin_cases i <;> simp [H, b, u_k, e₁, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]; norm_num
  have hV_orth : Vᵀ * V = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [V, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]
  have hV_e1 : V.toEuclideanLin (WithLp.toLp 2 ![(1 : ℝ)]) = e₁ := by
    ext i; fin_cases i <;> simp [V, e₁, Matrix.toLpLin_apply]
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
    LinearMap.range V.toEuclideanLin ⊔ Submodule.span ℝ {linearObjectiveGrad (H p) Ψ b 3 5 u_k}
  have hS_fst : ∀ u ∈ S, u 0 = 0 := fun u hu ↦ by
    rcases Submodule.mem_sup.mp hu with ⟨_, ⟨w, rfl⟩, z, hz, rfl⟩
    rw [hr_eq] at hz; rcases Submodule.mem_span_singleton.mp hz with ⟨c, rfl⟩
    simp [V, e₁, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have huNext_mem : uNext ∈ S := by
    have he1_S : e₁ ∈ S := by
      rw [← hV_e1]; exact Submodule.mem_sup_left ⟨WithLp.toLp 2 ![(1 : ℝ)], rfl⟩
    rw [show uNext = (-3 / 8 : ℝ) • e₁ by ext i; fin_cases i <;> simp [e₁, uNext]]
    exact S.smul_mem (-3 / 8) he1_S
  have hmin : IsMinOn (quadraticMajorant (H p) Ψ b 3 5 u_k) S uNext := fun u hu ↦ by
    change quadraticMajorant (H p) Ψ b 3 5 u_k uNext ≤ quadraticMajorant (H p) Ψ b 3 5 u_k u
    have hu0 : u 0 = 0 := hS_fst u hu
    rw [quadraticMajorant_eq_quad_form, quadraticMajorant_eq_quad_form, hQ_eq]
    have h1 : ⟪u, (Matrix.diagonal ![(2 : ℝ), 8 / 3]).toEuclideanLin u⟫_ℝ =
        (8 / 3 : ℝ) * (u 1) ^ 2 := by
      simp [PiLp.inner_apply, Fin.sum_univ_two, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
        hu0]; ring
    have h2 : ⟪u, (H p)ᵀ.toEuclideanLin b⟫_ℝ = -(u 1) := by
      simp [H, b, PiLp.inner_apply, Fin.sum_univ_two, hu0]
    have h3 : ⟪uNext, (Matrix.diagonal ![(2 : ℝ), 8 / 3]).toEuclideanLin uNext⟫_ℝ =
        (8 / 3 : ℝ) * (-3 / 8 : ℝ) ^ 2 := by
      simp [uNext, PiLp.inner_apply, Fin.sum_univ_two, Matrix.toLpLin_apply,
        Matrix.mulVec_diagonal]; ring
    have h4 : ⟪uNext, (H p)ᵀ.toEuclideanLin b⟫_ℝ = -(-3 / 8 : ℝ) := by
      simp [H, b, uNext, PiLp.inner_apply, Fin.sum_univ_two]
    rw [h1, h2, h3, h4]; nlinarith [sq_nonneg (u 1 + 3 / 8)]
  have hM : ‖majorantHessian (H p) Ψ 3 5 u_k‖ ≤ 3 := by
    rw [hQ_eq, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_; fin_cases i <;> norm_num
  have hJk : jointObjective H Ψ b 3 5 u_k p = 97 / 2 := by
    rw [jointObjective_def, linearObjective_def, smoothedL1Penalty_def, EuclideanSpace.norm_sq_eq]
    simp [H, Ψ, b, u_k, smoothedAbs_def, Fin.sum_univ_two]; norm_num [hsqrt25, hsqrt9]
  have hJnext : (62 : ℝ) ≤ jointObjective H Ψ b 3 5 uNext p := by
    rw [jointObjective_def, linearObjective_def, smoothedL1Penalty_def, EuclideanSpace.norm_sq_eq]
    simp only [H, Ψ, b, uNext, Matrix.one_mulVec, Matrix.toLpLin_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : (3 : ℝ) ≤ smoothedAbs 3 0 := by rw [smoothedAbs_def]; norm_num [hsqrt9]
    have h2 : (3 : ℝ) ≤ smoothedAbs 3 (-3 / 8) := by
      rw [smoothedAbs_def]; exact hsqrt9.symm.trans_le (Real.sqrt_le_sqrt (by norm_num))
    have hd0 : ‖(WithLp.toLp 2 ![(0 : ℝ), -3 / 8] - WithLp.toLp 2 ![(8 : ℝ), -1]) 0‖ ^ 2 = 64 := by
      simp; norm_num
    linarith [sq_nonneg ‖(WithLp.toLp 2 ![(0 : ℝ), -3 / 8] - WithLp.toLp 2 ![(8 : ℝ), -1]) 1‖]
  refine ⟨H, Ψ, b, V, u_k, uNext, p, 3, 5, 3, hV_orth, by norm_num, by norm_num, by norm_num,
    hM, ?_, huNext_mem, hmin, by linarith⟩
  rw [hr_eq]; intro h0; have hc := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
  simp [e₁] at hc

end ImageStepDescent

/-! ### 3. Parameter-Step Armijo Descent and Uniform Step-Size Bounds -/

section ParameterStepDescent

/-- Sufficient decrease of `jointObjective` from one damped Gauss–Newton step with Armijo
backtracking when $0 < \alpha_{\min} \le \alpha^{(k)}$ and $0 \le c_1 < 1$. -/
theorem jointObjective_p_descent_of_armijo {m n d np : ℕ}
    {H : EuclideanSpace ℝ (Fin np) → Matrix (Fin m) (Fin n) ℝ}
    (Ψ : Matrix (Fin d) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (eps lam : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) {p : EuclideanSpace ℝ (Fin np)} {J : Matrix (Fin np) (Fin np) ℝ}
    {gammaMin gammaMax alphaBar beta c1 alphaMin : ℝ} (hH : DifferentiableAt ℝ H p)
    (hJ : HasLoewnerConditioning (fun _ ↦ J) gammaMin gammaMax)
    (hAlpha : 0 < alphaBar) (hBeta0 : 0 < beta) (hBeta1 : beta < 1)
    (hc1_0 : 0 ≤ c1) (hc1_1 : c1 < 1) (hAlphaMin0 : 0 < alphaMin)
    (hAlphaMin : alphaMin ≤ armijoStepParam (dataMisfit H b u) p
      (gaussNewtonDir J (paramMisfitGrad H b u p)) alphaBar beta c1 (paramMisfitGrad H b u p)) :
    let g := paramMisfitGrad H b u p; let d := gaussNewtonDir J g
    let alpha := armijoStepParam (dataMisfit H b u) p d alphaBar beta c1 g
    jointObjective H Ψ b eps lam u (p + alpha • d) ≤
      jointObjective H Ψ b eps lam u p - (c1 * alphaMin / gammaMax) * ‖g‖ ^ 2 := by
  intro g d alpha
  obtain ⟨hMin, hMinMax, hJ0⟩ := hasLoewnerConditioning_iff.mp hJ
  obtain ⟨_, hLo, hHi⟩ := hJ0 0
  have hMax : 0 < gammaMax := hMin.trans_le hMinMax
  have hdesc : ⟪g, d⟫_ℝ < 0 ∨ d = 0 := by
    by_cases hg : g = 0
    · exact Or.inr (by simp [d, hg])
    · exact Or.inl (inner_grad_gaussNewtonDir_lt_zero hMin hMinMax hLo hHi hg)
  obtain ⟨_, _, harm⟩ := armijoStepParam_spec
    (hasGradientAt_dataMisfit b u hH) hAlpha hBeta0 hBeta1 hc1_1 hdesc
  have hAlpha_pos : 0 < alpha := hAlphaMin0.trans_le hAlphaMin
  have h1 : c1 * alpha * ⟪g, d⟫_ℝ ≤ -(c1 * alpha / gammaMax) * ‖g‖ ^ 2 := by
    calc c1 * alpha * ⟪g, d⟫_ℝ
        ≤ c1 * alpha * (-(gammaMax⁻¹) * ‖g‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (inner_grad_gaussNewtonDir_le hMin hMinMax hLo hHi g)
            (mul_nonneg hc1_0 hAlpha_pos.le)
      _ = -(c1 * alpha / gammaMax) * ‖g‖ ^ 2 := by rw [div_eq_mul_inv]; ring
  have h2 : (c1 * alphaMin / gammaMax) * ‖g‖ ^ 2 ≤ (c1 * alpha / gammaMax) * ‖g‖ ^ 2 :=
    mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hAlphaMin hc1_0) hMax.le) (sq_nonneg _)
  linarith [jointObjective_sub_eq_dataMisfit_sub H Ψ b eps lam u (p + alpha • d) p]

/-- Uniform Euclidean norm bound on `paramMisfitGrad` over
$\overline{B}(0, R_u) \times \overline{B}(0, R_p)$. -/
theorem norm_paramMisfitGrad_le_on_closedBall {m n np : ℕ}
    {H : EuclideanSpace ℝ (Fin np) → Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {u : EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin np)} {C_H C_HH R_p C_Hop R_u C_b : ℝ}
    (hH : HasBoundedSecondDeriv H C_H C_HH) (hB : HasBoundedOnBall H R_p C_Hop)
    (hCb : 0 ≤ C_b) (hb : ‖b‖ ≤ C_b) (hRu : 0 ≤ R_u) (hu : ‖u‖ ≤ R_u) (hp : ‖p‖ ≤ R_p) :
    ‖paramMisfitGrad H b u p‖ ≤ Real.sqrt np * C_H * R_u * (C_Hop * R_u + C_b) := by
  obtain ⟨_, hCH, _, hpart, _⟩ := hasBoundedSecondDeriv_iff.mp hH
  obtain ⟨_, hCHop, hHop⟩ := hasBoundedOnBall_iff.mp hB
  let M : ℝ := C_H * R_u * (C_Hop * R_u + C_b)
  have hM_nn : 0 ≤ M :=
    mul_nonneg (mul_nonneg hCH.le hRu) (add_nonneg (mul_nonneg hCHop.le hRu) hCb)
  have hr_bd : ‖(H p).toEuclideanLin u - b‖ ≤ C_Hop * R_u + C_b :=
    (norm_sub_le _ _).trans (add_le_add ((Matrix.l2_opNorm_mulVec _ u).trans
      (mul_le_mul (hHop p hp) hu (norm_nonneg u) hCHop.le)) hb)
  have hcomp : ∀ i : Fin np, |paramMisfitGrad H b u p i| ≤ M := fun i ↦ by
    rw [paramMisfitGrad_apply_eq_inner]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul
      ((Matrix.l2_opNorm_mulVec _ u).trans (mul_le_mul (hpart p i) hu (norm_nonneg u) hCH.le))
      hr_bd (norm_nonneg _) (mul_nonneg hCH.le hRu))
  have hsq : ‖paramMisfitGrad H b u p‖ ^ 2 ≤ (Real.sqrt np * M) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ i : Fin np, (paramMisfitGrad H b u p i) ^ 2
        ≤ ∑ _i : Fin np, M ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hcomp i) 2
      _ = (Real.sqrt np * M) ^ 2 := by simp [mul_pow, Real.sq_sqrt (Nat.cast_nonneg np)]
  exact (le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (Real.sqrt_nonneg _) hM_nn) hsq).trans_eq (by dsimp [M]; ring)

/-- Uniform positive Armijo step-size lower bound across all bounded iterates
$(\mathbf{u}, \mathbf{p}) \in \overline{B}(0, R_u) \times \overline{B}(0, R_p)$ using the widened
trial ball $\overline{B}(0, R_p + \bar{\alpha}\gamma_{\min}^{-1} G_{\max})$. -/
noncomputable def uniformAlphaMin (np : ℕ)
    (C_H C_HH C_Hop R_u C_b gammaMin gammaMax alphaBar beta c1 : ℝ) : ℝ :=
  let G_max := Real.sqrt np * C_H * R_u * (C_Hop * R_u + C_b)
  let delta_max := alphaBar * (gammaMin⁻¹ * G_max)
  let L_p_eff := max (np : ℝ) 1 *
    (C_H ^ 2 * R_u ^ 2 + C_HH * R_u * ((C_Hop + Real.sqrt np * C_H * delta_max) * R_u + C_b))
  min alphaBar (2 * beta * (1 - c1) * gammaMin ^ 2 / (L_p_eff * gammaMax))

lemma uniformAlphaMin_def (np : ℕ)
    (C_H C_HH C_Hop R_u C_b gammaMin gammaMax alphaBar beta c1 : ℝ) :
    uniformAlphaMin np C_H C_HH C_Hop R_u C_b gammaMin gammaMax alphaBar beta c1 =
      min alphaBar (2 * beta * (1 - c1) * gammaMin ^ 2 /
        ((max (np : ℝ) 1 * (C_H ^ 2 * R_u ^ 2 + C_HH * R_u *
          ((C_Hop + Real.sqrt np * C_H * (alphaBar * (gammaMin⁻¹ *
            (Real.sqrt np * C_H * R_u * (C_Hop * R_u + C_b))))) * R_u + C_b))) * gammaMax)) := rfl

@[simp, grind =] lemma uniformAlphaMin_zero_alphaBar (np : ℕ)
    (C_H C_HH C_Hop R_u C_b gammaMin gammaMax beta c1 : ℝ)
    (h : 0 ≤ 2 * beta * (1 - c1) * gammaMin ^ 2 /
      ((max (np : ℝ) 1 * (C_H ^ 2 * R_u ^ 2 + C_HH * R_u * (C_Hop * R_u + C_b))) * gammaMax)) :
    uniformAlphaMin np C_H C_HH C_Hop R_u C_b gammaMin gammaMax 0 beta c1 = 0 := by
  rw [uniformAlphaMin_def]; simp only [zero_mul, mul_zero, add_zero]; exact min_eq_left h

/-- Uniform positivity and iterate-independent lower bound
$0 < \alpha_{\min} \le \alpha(\mathbf{u}, \mathbf{p})$ for all bounded iterates
$\|\mathbf{u}\|_2 \le R_u$, $\|\mathbf{p}\|_2 \le R_p$ (covering both $n_p = 0$ and $n_p > 0$). -/
theorem uniformAlphaMin_pos_and_le_armijoStepParam {m n np : ℕ}
    {H : EuclideanSpace ℝ (Fin np) → Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {u : EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin np)} {J : Matrix (Fin np) (Fin np) ℝ}
    {C_H C_HH R_p C_Hop R_u C_b gammaMin gammaMax alphaBar beta c1 : ℝ}
    (hH : HasBoundedSecondDeriv H C_H C_HH) (hB : HasBoundedOnBall H R_p C_Hop)
    (hCb : 0 < C_b) (hb : ‖b‖ ≤ C_b) (hRu : 0 < R_u) (hu : ‖u‖ ≤ R_u) (hp : ‖p‖ ≤ R_p)
    (hMin : 0 < gammaMin) (hMinMax : gammaMin ≤ gammaMax)
    (hLo : gammaMin • (1 : Matrix (Fin np) (Fin np) ℝ) ≤ J)
    (hHi : J ≤ gammaMax • (1 : Matrix (Fin np) (Fin np) ℝ))
    (hAlpha : 0 < alphaBar) (hBeta0 : 0 < beta) (hBeta1 : beta < 1) (hc1 : c1 < 1) :
    let g := paramMisfitGrad H b u p; let d := gaussNewtonDir J g
    let alphaMin := uniformAlphaMin np C_H C_HH C_Hop R_u C_b gammaMin gammaMax alphaBar beta c1
    0 < alphaMin ∧ alphaMin ≤ armijoStepParam (dataMisfit H b u) p d alphaBar beta c1 g := by
  intro g d alphaMin
  obtain ⟨_, hCH, hCHH, _, _⟩ := hasBoundedSecondDeriv_iff.mp hH
  obtain ⟨_, hCHop, _⟩ := hasBoundedOnBall_iff.mp hB
  have hMax : 0 < gammaMax := hMin.trans_le hMinMax
  let G_max := Real.sqrt np * C_H * R_u * (C_Hop * R_u + C_b)
  let delta_max := alphaBar * (gammaMin⁻¹ * G_max)
  let L_eff := max (np : ℝ) 1 *
    (C_H ^ 2 * R_u ^ 2 + C_HH * R_u * ((C_Hop + Real.sqrt np * C_H * delta_max) * R_u + C_b))
  have hdelta_nn : 0 ≤ delta_max :=
    mul_nonneg hAlpha.le (mul_nonneg (inv_nonneg.mpr hMin.le) (by dsimp [G_max]; positivity))
  have hCHop_eff : 0 < C_Hop + Real.sqrt np * C_H * delta_max :=
    add_pos_of_pos_of_nonneg hCHop (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hCH.le) hdelta_nn)
  have hLp_pos : 0 < L_eff := mul_pos (lt_of_lt_of_le one_pos (le_max_right _ _))
    (add_pos (mul_pos (sq_pos_of_pos hCH) (sq_pos_of_pos hRu))
      (mul_pos (mul_pos hCHH hRu) (add_pos (mul_pos hCHop_eff hRu) hCb)))
  have hnum_pos : 0 < 2 * beta * (1 - c1) * gammaMin ^ 2 :=
    mul_pos (mul_pos (mul_pos two_pos hBeta0) (sub_pos.mpr hc1)) (sq_pos_of_pos hMin)
  refine ⟨lt_min hAlpha (div_pos hnum_pos (mul_pos hLp_pos hMax)), ?_⟩
  rcases Nat.eq_zero_or_pos np with rfl | hnp
  · have hg0 : g = 0 := by ext i; exact Fin.elim0 i
    have hd0 : d = 0 := by dsimp [d]; rw [hg0, gaussNewtonDir_zero]
    rw [armijoStepParam_def, armijoExpParam_def,
      Optimization.backtrackArmijoExp_eq_zero (by simp [hd0]), pow_zero, mul_one]
    exact min_le_left _ _
  · have hstep := armijoStepParam_ge_alphaMin_of_norm_le hnp hH hB hCb hb hRu hu hp
      hMin hMinMax hLo hHi hAlpha hBeta0 hBeta1 hc1
    dsimp only at hstep; refine le_trans ?_ hstep.2
    dsimp only [alphaMin]; rw [uniformAlphaMin_def]; refine min_le_min_left alphaBar ?_
    have hg_bd : ‖g‖ ≤ G_max := norm_paramMisfitGrad_le_on_closedBall hH hB hCb.le hb hRu.le hu hp
    let L_iter := (np : ℝ) * (C_H ^ 2 * R_u ^ 2 + C_HH * R_u *
      ((C_Hop + Real.sqrt np * C_H * (alphaBar * (gammaMin⁻¹ * ‖g‖))) * R_u + C_b))
    have hL_iter_pos : 0 < L_iter := by
      dsimp [L_iter]
      have h1 : 0 ≤ Real.sqrt np * C_H * (alphaBar * (gammaMin⁻¹ * ‖g‖)) :=
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hCH.le)
          (mul_nonneg hAlpha.le (mul_nonneg (inv_nonneg.mpr hMin.le) (norm_nonneg _)))
      exact mul_pos (Nat.cast_pos.mpr hnp)
        (add_pos (mul_pos (sq_pos_of_pos hCH) (sq_pos_of_pos hRu))
          (mul_pos (mul_pos hCHH hRu) (add_pos (mul_pos (by linarith) hRu) hCb)))
    have hLp_ge : L_iter ≤ L_eff := by
      dsimp [L_eff, L_iter, delta_max]; rw [max_eq_left (Nat.one_le_cast.mpr hnp)]; gcongr
    exact div_le_div_of_nonneg_left hnum_pos.le (mul_pos hL_iter_pos hMax)
      (mul_le_mul_of_nonneg_right hLp_ge hMax.le)

end ParameterStepDescent

/-! ### 4. Global Per-Iteration Descent, Summability, and Stationary Cluster Points -/

section ConvergenceHelpers

private lemma eq_of_mapClusterPt_of_tendsto {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {x : X} {y : Y} {z : ℕ → X} {f : X → Y}
    (hf : ContinuousAt f x) (hcl : MapClusterPt x atTop z)
    (ht : Tendsto (fun k ↦ f (z k)) atTop (𝓝 y)) : f x = y := by
  have hne : (𝓝 x ⊓ Filter.map z atTop).NeBot := hcl.neBot
  exact eq_of_nhds_neBot (neBot_of_le (f := Filter.map f (𝓝 x ⊓ Filter.map z atTop))
    (g := 𝓝 (f x) ⊓ 𝓝 y) (Filter.Tendsto.inf hf (tendsto_map' ht)))

private lemma tendsto_norm_zero_of_summable_sq {f : ℕ → ℝ} (hnn : ∀ k, 0 ≤ f k)
    (hsum : Summable (fun k ↦ (f k) ^ 2)) : Tendsto f atTop (𝓝 0) := by
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsum.tendsto_atTop_zero
  rw [Function.comp_def, Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun k ↦ Real.sqrt_sq (hnn k)

private lemma summable_pair_of_descent {Jseq a b : ℕ → ℝ} {ka kb : ℝ}
    (hka : 0 < ka) (hkb : 0 < kb) (hJ : ∀ k, 0 ≤ Jseq k) (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k)
    (hstep : ∀ k, Jseq (k + 1) ≤ Jseq k - ka * a k - kb * b k) : Summable a ∧ Summable b := by
  have htel : ∀ K, (∑ k ∈ Finset.range K, (ka * a k + kb * b k)) ≤ Jseq 0 - Jseq K := fun K ↦ by
    induction K with
    | zero => simp
    | succ K ih => rw [Finset.sum_range_succ]; linarith [hstep K]
  refine ⟨summable_of_sum_range_le (c := Jseq 0 / ka) ha fun K ↦ ?_,
    summable_of_sum_range_le (c := Jseq 0 / kb) hb fun K ↦ ?_⟩
  · rw [le_div_iff₀ hka, mul_comm, Finset.mul_sum]
    exact (Finset.sum_le_sum fun k _ ↦
      le_add_of_nonneg_right (mul_nonneg hkb.le (hb k))).trans ((htel K).trans
        (sub_le_self _ (hJ K)))
  · rw [le_div_iff₀ hkb, mul_comm, Finset.mul_sum]
    exact (Finset.sum_le_sum fun k _ ↦
      le_add_of_nonneg_left (mul_nonneg hka.le (ha k))).trans ((htel K).trans
        (sub_le_self _ (hJ K)))

private lemma norm_paramMisfitGrad_after_step_le {m n np : ℕ}
    {H : EuclideanSpace ℝ (Fin np) → Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {u : EuclideanSpace ℝ (Fin n)} {p pNext : EuclideanSpace ℝ (Fin np)}
    {J : Matrix (Fin np) (Fin np) ℝ} {C_H C_HH R_p C_Hop R_u C_b gammaMin gammaMax alphaBar beta
      c1 : ℝ}
    (hH : HasBoundedSecondDeriv H C_H C_HH) (hB : HasBoundedOnBall H R_p C_Hop)
    (hCb : 0 < C_b) (hb : ‖b‖ ≤ C_b) (hRu : 0 < R_u) (hu : ‖u‖ ≤ R_u)
    (hp : ‖p‖ ≤ R_p) (hpNext : ‖pNext‖ ≤ R_p)
    (hMin : 0 < gammaMin) (hMinMax : gammaMin ≤ gammaMax)
    (hLo : gammaMin • (1 : Matrix (Fin np) (Fin np) ℝ) ≤ J)
    (hHi : J ≤ gammaMax • (1 : Matrix (Fin np) (Fin np) ℝ))
    (hAlpha : 0 < alphaBar) (hBeta0 : 0 < beta) (hBeta1 : beta < 1) (hc1 : c1 < 1)
    (hstep : pNext = p + armijoStepParam (dataMisfit H b u) p
      (gaussNewtonDir J (paramMisfitGrad H b u p)) alphaBar beta c1
      (paramMisfitGrad H b u p) • gaussNewtonDir J (paramMisfitGrad H b u p)) :
    ‖paramMisfitGrad H b u pNext‖ ≤
      ((np : ℝ) * (C_H ^ 2 * R_u ^ 2 + C_HH * R_u * (C_Hop * R_u + C_b)) *
        alphaBar * gammaMin⁻¹ + 1) * ‖paramMisfitGrad H b u p‖ := by
  let g := paramMisfitGrad H b u p; let d := gaussNewtonDir J g
  let L_p := (np : ℝ) * (C_H ^ 2 * R_u ^ 2 + C_HH * R_u * (C_Hop * R_u + C_b))
  have hdesc : ⟪g, d⟫_ℝ < 0 ∨ d = 0 := by
    by_cases hg : g = 0
    · exact Or.inr (by simp [d, hg])
    · exact Or.inl (inner_grad_gaussNewtonDir_lt_zero hMin hMinMax hLo hHi hg)
  obtain ⟨hAlpha_pos, hAlpha_le, _⟩ := armijoStepParam_spec (hasGradientAt_dataMisfit b u
    (((hasBoundedSecondDeriv_iff.mp hH).1.differentiable (by norm_num)) p))
    hAlpha hBeta0 hBeta1 hc1 hdesc
  have hlip := norm_paramMisfitGrad_sub_le_on_closedBall hH hB hCb hb hRu.le hu
    (by simpa [Metric.mem_closedBall] using hpNext) (by simpa [Metric.mem_closedBall] using hp)
  have hstep_norm : ‖pNext - p‖ ≤ alphaBar * (gammaMin⁻¹ * ‖g‖) := by
    rw [hstep, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hAlpha_pos.le]
    exact mul_le_mul hAlpha_le (norm_gaussNewtonDir_le hMin hLo g) (norm_nonneg _) hAlpha.le
  have hLp_nn : 0 ≤ L_p := by
    dsimp [L_p]; obtain ⟨_, hCH, hCHH, _, _⟩ := hasBoundedSecondDeriv_iff.mp hH
    obtain ⟨_, hCHop, _⟩ := hasBoundedOnBall_iff.mp hB; positivity
  calc ‖paramMisfitGrad H b u pNext‖
      ≤ ‖paramMisfitGrad H b u pNext - g‖ + ‖g‖ := norm_le_norm_sub_add _ _
    _ ≤ L_p * (alphaBar * (gammaMin⁻¹ * ‖g‖)) + ‖g‖ :=
        add_le_add (hlip.trans (mul_le_mul_of_nonneg_left hstep_norm hLp_nn)) le_rfl
    _ = (L_p * alphaBar * gammaMin⁻¹ + 1) * ‖g‖ := by ring

end ConvergenceHelpers

section OuterConvergence

variable {m n d np : ℕ} {H : EuclideanSpace ℝ (Fin np) → Matrix (Fin m) (Fin n) ℝ}
  {Ψ : Matrix (Fin d) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
  {u : ℕ → EuclideanSpace ℝ (Fin n)} {p : ℕ → EuclideanSpace ℝ (Fin np)}
  {S : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin n))} {J_p : ℕ → Matrix (Fin np) (Fin np) ℝ}
  {C_H C_HH R_p C_Hop R_u C_b C_Psi eps lam gammaMin gammaMax alphaBar beta c1 : ℝ}

/-- Combined per-outer-iteration sufficient decrease of `jointObjective` across both the subspace
majorization–minimization image update and the Armijo Gauss–Newton parameter update. -/
theorem nlRmmGks_global_descent
    (hH : HasBoundedSecondDeriv H C_H C_HH) (hB : HasBoundedOnBall H R_p C_Hop)
    (hCb : 0 < C_b) (hb : ‖b‖ ≤ C_b) (hRu : 0 < R_u) (hΨ : ‖Ψ‖ ≤ C_Psi)
    (heps : 0 < eps) (hlam : 0 ≤ lam) (hiter : ∀ k, ‖u k‖ ≤ R_u ∧ ‖p k‖ ≤ R_p)
    (hJ : HasLoewnerConditioning J_p gammaMin gammaMax) (hAlpha : 0 < alphaBar)
    (hBeta0 : 0 < beta) (hBeta1 : beta < 1) (hc1_0 : 0 ≤ c1) (hc1_1 : c1 < 1)
    (hu_mem : ∀ k, u k ∈ S k) (hr_mem : ∀ k, linearObjectiveGrad (H (p k)) Ψ b eps lam (u k) ∈ S k)
    (hu_min : ∀ k, IsMinOn (quadraticMajorant (H (p k)) Ψ b eps lam (u k)) (S k) (u (k + 1)))
    (hp_step : ∀ k,
      let g := paramMisfitGrad H b (u (k + 1)) (p k); let d := gaussNewtonDir (J_p k) g
      p (k + 1) = p k +
        armijoStepParam (dataMisfit H b (u (k + 1))) (p k) d alphaBar beta c1 g • d) :
    let muBar := C_Hop ^ 2 + (lam / eps) * C_Psi ^ 2
    let alphaMin := uniformAlphaMin np C_H C_HH C_Hop R_u C_b gammaMin gammaMax alphaBar beta c1
    0 < muBar ∧ 0 < alphaMin ∧
      ∀ k, jointObjective H Ψ b eps lam (u (k + 1)) (p (k + 1)) ≤
        jointObjective H Ψ b eps lam (u k) (p k) -
          ‖linearObjectiveGrad (H (p k)) Ψ b eps lam (u k)‖ ^ 2 / (2 * muBar) -
          (c1 * alphaMin / gammaMax) * ‖paramMisfitGrad H b (u (k + 1)) (p k)‖ ^ 2 := by
  intro muBar alphaMin
  have hmuBar_pos : 0 < muBar := add_pos_of_pos_of_nonneg
    (sq_pos_of_pos (hasBoundedOnBall_iff.mp hB).2.1)
    (mul_nonneg (div_nonneg hlam heps.le) (sq_nonneg _))
  obtain ⟨hMin, hMinMax, hJk⟩ := hasLoewnerConditioning_iff.mp hJ
  have hAlphaMin0 := (uniformAlphaMin_pos_and_le_armijoStepParam (u := u 0) (p := p 0)
    (J := J_p 0) hH hB hCb hb hRu (hiter 0).1 (hiter 0).2 hMin hMinMax
    (hJk 0).2.1 (hJk 0).2.2 hAlpha hBeta0 hBeta1 hc1_1).1
  refine ⟨hmuBar_pos, hAlphaMin0, fun k ↦ ?_⟩
  have hu_desc := jointObjective_u_descent_of_isMinOn (hu_mem k) (hr_mem k) (hu_min k)
    heps hlam hmuBar_pos (l2_opNorm_majorantHessian_iter_le (u := u) hB hΨ heps hlam k (hiter k).2)
  have hAlphaMink := uniformAlphaMin_pos_and_le_armijoStepParam (u := u (k + 1)) (p := p k)
    (J := J_p k) hH hB hCb hb hRu (hiter (k + 1)).1 (hiter k).2 hMin hMinMax
    (hJk k).2.1 (hJk k).2.2 hAlpha hBeta0 hBeta1 hc1_1
  have hp_desc := jointObjective_p_descent_of_armijo Ψ b eps lam (u (k + 1))
    (((hasBoundedSecondDeriv_iff.mp hH).1.differentiable (by norm_num)) (p k))
    (hasLoewnerConditioning_iff.mpr ⟨hMin, hMinMax, fun _ ↦ hJk k⟩)
    hAlpha hBeta0 hBeta1 hc1_0 hc1_1 hAlphaMink.1 hAlphaMink.2
  dsimp only at hp_desc; rw [← hp_step k] at hp_desc; linarith

/-- Square-summability of the image gradients, intermediate parameter gradients, and outer-iterate
parameter gradients along any bounded alternating NL-RMM-GKS trajectory. -/
theorem nlRmmGks_grad_sq_summable
    (hH : HasBoundedSecondDeriv H C_H C_HH) (hB : HasBoundedOnBall H R_p C_Hop)
    (hCb : 0 < C_b) (hb : ‖b‖ ≤ C_b) (hRu : 0 < R_u) (hΨ : ‖Ψ‖ ≤ C_Psi)
    (heps : 0 < eps) (hlam : 0 ≤ lam) (hiter : ∀ k, ‖u k‖ ≤ R_u ∧ ‖p k‖ ≤ R_p)
    (hJ : HasLoewnerConditioning J_p gammaMin gammaMax) (hAlpha : 0 < alphaBar)
    (hBeta0 : 0 < beta) (hBeta1 : beta < 1) (hc1_0 : 0 < c1) (hc1_1 : c1 < 1)
    (hu_mem : ∀ k, u k ∈ S k) (hr_mem : ∀ k, linearObjectiveGrad (H (p k)) Ψ b eps lam (u k) ∈ S k)
    (hu_min : ∀ k, IsMinOn (quadraticMajorant (H (p k)) Ψ b eps lam (u k)) (S k) (u (k + 1)))
    (hp_step : ∀ k,
      let g := paramMisfitGrad H b (u (k + 1)) (p k); let d := gaussNewtonDir (J_p k) g
      p (k + 1) = p k +
        armijoStepParam (dataMisfit H b (u (k + 1))) (p k) d alphaBar beta c1 g • d) :
    Summable (fun k ↦ ‖linearObjectiveGrad (H (p k)) Ψ b eps lam (u k)‖ ^ 2) ∧
      Summable (fun k ↦ ‖paramMisfitGrad H b (u (k + 1)) (p k)‖ ^ 2) ∧
      Summable (fun k ↦ ‖paramMisfitGrad H b (u k) (p k)‖ ^ 2) := by
  obtain ⟨hmuBar, hAlphaMin, hdesc⟩ := nlRmmGks_global_descent hH hB hCb hb hRu hΨ heps hlam
    hiter hJ hAlpha hBeta0 hBeta1 hc1_0.le hc1_1 hu_mem hr_mem hu_min hp_step
  obtain ⟨hMin, hMinMax, hJk⟩ := hasLoewnerConditioning_iff.mp hJ
  obtain ⟨hsum_u, hsum_p⟩ := summable_pair_of_descent
    (ka := (2 * (C_Hop ^ 2 + (lam / eps) * C_Psi ^ 2))⁻¹)
    (kb := c1 * uniformAlphaMin np C_H C_HH C_Hop R_u C_b gammaMin gammaMax alphaBar beta c1 /
      gammaMax)
    (inv_pos.mpr (mul_pos two_pos hmuBar))
    (div_pos (mul_pos hc1_0 hAlphaMin) (hMin.trans_le hMinMax))
    (fun k ↦ jointObjective_nonneg H Ψ b eps hlam (u k) (p k))
    (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _) fun k ↦ by
      have hk := hdesc k; rw [div_eq_inv_mul] at hk; exact hk
  let C_tr := (np : ℝ) * (C_H ^ 2 * R_u ^ 2 + C_HH * R_u * (C_Hop * R_u + C_b)) *
    alphaBar * gammaMin⁻¹ + 1
  have hsum_shift : Summable (fun k ↦ ‖paramMisfitGrad H b (u (k + 1)) (p (k + 1))‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦
      (pow_le_pow_left₀ (norm_nonneg _) (norm_paramMisfitGrad_after_step_le hH hB hCb hb hRu
        (hiter (k + 1)).1 (hiter k).2 (hiter (k + 1)).2 hMin hMinMax (hJk k).2.1 (hJk k).2.2
        hAlpha hBeta0 hBeta1 hc1_1 (hp_step k)) 2).trans_eq (by dsimp [C_tr]; ring))
      (hsum_p.mul_left (C_tr ^ 2))
  exact ⟨hsum_u, hsum_p, (summable_nat_add_iff 1).mp hsum_shift⟩

/-- Convergence of both image and parameter gradient norms to zero along any bounded alternating
NL-RMM-GKS sequence. -/
theorem nlRmmGks_tendsto_grad_zero
    (hH : HasBoundedSecondDeriv H C_H C_HH) (hB : HasBoundedOnBall H R_p C_Hop)
    (hCb : 0 < C_b) (hb : ‖b‖ ≤ C_b) (hRu : 0 < R_u) (hΨ : ‖Ψ‖ ≤ C_Psi)
    (heps : 0 < eps) (hlam : 0 ≤ lam) (hiter : ∀ k, ‖u k‖ ≤ R_u ∧ ‖p k‖ ≤ R_p)
    (hJ : HasLoewnerConditioning J_p gammaMin gammaMax) (hAlpha : 0 < alphaBar)
    (hBeta0 : 0 < beta) (hBeta1 : beta < 1) (hc1_0 : 0 < c1) (hc1_1 : c1 < 1)
    (hu_mem : ∀ k, u k ∈ S k) (hr_mem : ∀ k, linearObjectiveGrad (H (p k)) Ψ b eps lam (u k) ∈ S k)
    (hu_min : ∀ k, IsMinOn (quadraticMajorant (H (p k)) Ψ b eps lam (u k)) (S k) (u (k + 1)))
    (hp_step : ∀ k,
      let g := paramMisfitGrad H b (u (k + 1)) (p k); let d := gaussNewtonDir (J_p k) g
      p (k + 1) = p k +
        armijoStepParam (dataMisfit H b (u (k + 1))) (p k) d alphaBar beta c1 g • d) :
    Tendsto (fun k ↦ ‖linearObjectiveGrad (H (p k)) Ψ b eps lam (u k)‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖paramMisfitGrad H b (u k) (p k)‖) atTop (𝓝 0) := by
  obtain ⟨hsu, _, hsp⟩ := nlRmmGks_grad_sq_summable hH hB hCb hb hRu hΨ heps hlam hiter hJ
    hAlpha hBeta0 hBeta1 hc1_0 hc1_1 hu_mem hr_mem hu_min hp_step
  exact ⟨tendsto_norm_zero_of_summable_sq (fun _ ↦ norm_nonneg _) hsu,
    tendsto_norm_zero_of_summable_sq (fun _ ↦ norm_nonneg _) hsp⟩

/-- Every cluster point $(\mathbf{u}^*, \mathbf{p}^*)$ of a bounded alternating NL-RMM-GKS sequence
is a first-order stationary point of `jointObjective`. -/
theorem nlRmmGks_stationary_of_mapClusterPt {uStar : EuclideanSpace ℝ (Fin n)}
    {pStar : EuclideanSpace ℝ (Fin np)}
    (hH : HasBoundedSecondDeriv H C_H C_HH) (hB : HasBoundedOnBall H R_p C_Hop)
    (hCb : 0 < C_b) (hb : ‖b‖ ≤ C_b) (hRu : 0 < R_u) (hΨ : ‖Ψ‖ ≤ C_Psi)
    (heps : 0 < eps) (hlam : 0 ≤ lam) (hiter : ∀ k, ‖u k‖ ≤ R_u ∧ ‖p k‖ ≤ R_p)
    (hJ : HasLoewnerConditioning J_p gammaMin gammaMax) (hAlpha : 0 < alphaBar)
    (hBeta0 : 0 < beta) (hBeta1 : beta < 1) (hc1_0 : 0 < c1) (hc1_1 : c1 < 1)
    (hu_mem : ∀ k, u k ∈ S k) (hr_mem : ∀ k, linearObjectiveGrad (H (p k)) Ψ b eps lam (u k) ∈ S k)
    (hu_min : ∀ k, IsMinOn (quadraticMajorant (H (p k)) Ψ b eps lam (u k)) (S k) (u (k + 1)))
    (hp_step : ∀ k,
      let g := paramMisfitGrad H b (u (k + 1)) (p k); let d := gaussNewtonDir (J_p k) g
      p (k + 1) = p k +
        armijoStepParam (dataMisfit H b (u (k + 1))) (p k) d alphaBar beta c1 g • d)
    (hcl : MapClusterPt (uStar, pStar) atTop (fun k ↦ (u k, p k))) :
    linearObjectiveGrad (H pStar) Ψ b eps lam uStar = 0 ∧
      paramMisfitGrad H b uStar pStar = 0 := by
  obtain ⟨htu, htp⟩ := nlRmmGks_tendsto_grad_zero hH hB hCb hb hRu hΨ heps hlam hiter hJ
    hAlpha hBeta0 hBeta1 hc1_0 hc1_1 hu_mem hr_mem hu_min hp_step
  let fu := fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin np) ↦
    linearObjectiveGrad (H z.2) Ψ b eps lam z.1
  let fp := fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin np) ↦
    paramMisfitGrad H b z.1 z.2
  exact ⟨eq_of_mapClusterPt_of_tendsto (f := fu) (x := (uStar, pStar))
      (continuous_jointGrad_u Ψ b hH heps.ne' lam).continuousAt hcl
      (tendsto_zero_iff_norm_tendsto_zero.mpr htu),
    eq_of_mapClusterPt_of_tendsto (f := fp) (x := (uStar, pStar))
      (continuous_jointGrad_p b hH).continuousAt hcl
      (tendsto_zero_iff_norm_tendsto_zero.mpr htp)⟩

/-- Existence of at least one stationary cluster point $(\mathbf{u}^*, \mathbf{p}^*)$ in
$\overline{B}(0, R_u) \times \overline{B}(0, R_p)$ for any bounded alternating NL-RMM-GKS
sequence. -/
theorem nlRmmGks_exists_stationary_clusterPt
    (hH : HasBoundedSecondDeriv H C_H C_HH) (hB : HasBoundedOnBall H R_p C_Hop)
    (hCb : 0 < C_b) (hb : ‖b‖ ≤ C_b) (hRu : 0 < R_u) (hΨ : ‖Ψ‖ ≤ C_Psi)
    (heps : 0 < eps) (hlam : 0 ≤ lam) (hiter : ∀ k, ‖u k‖ ≤ R_u ∧ ‖p k‖ ≤ R_p)
    (hJ : HasLoewnerConditioning J_p gammaMin gammaMax) (hAlpha : 0 < alphaBar)
    (hBeta0 : 0 < beta) (hBeta1 : beta < 1) (hc1_0 : 0 < c1) (hc1_1 : c1 < 1)
    (hu_mem : ∀ k, u k ∈ S k) (hr_mem : ∀ k, linearObjectiveGrad (H (p k)) Ψ b eps lam (u k) ∈ S k)
    (hu_min : ∀ k, IsMinOn (quadraticMajorant (H (p k)) Ψ b eps lam (u k)) (S k) (u (k + 1)))
    (hp_step : ∀ k,
      let g := paramMisfitGrad H b (u (k + 1)) (p k); let d := gaussNewtonDir (J_p k) g
      p (k + 1) = p k +
        armijoStepParam (dataMisfit H b (u (k + 1))) (p k) d alphaBar beta c1 g • d) :
    ∃ (uStar : EuclideanSpace ℝ (Fin n)) (pStar : EuclideanSpace ℝ (Fin np)),
      ‖uStar‖ ≤ R_u ∧ ‖pStar‖ ≤ R_p ∧
      MapClusterPt (uStar, pStar) atTop (fun k ↦ (u k, p k)) ∧
      linearObjectiveGrad (H pStar) Ψ b eps lam uStar = 0 ∧
      paramMisfitGrad H b uStar pStar = 0 := by
  let Kset : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin np)) :=
    Metric.closedBall 0 R_u ×ˢ Metric.closedBall 0 R_p
  have hK : IsCompact Kset := (isCompact_closedBall 0 R_u).prod (isCompact_closedBall 0 R_p)
  have hmem : Filter.map (fun k ↦ (u k, p k)) atTop ≤ Filter.principal Kset :=
    Filter.le_principal_iff.mpr <| Filter.mem_map.mpr <| Eventually.of_forall fun k ↦
      ⟨by simpa [Metric.mem_closedBall] using (hiter k).1,
       by simpa [Metric.mem_closedBall] using (hiter k).2⟩
  obtain ⟨⟨uStar, pStar⟩, hStar_mem, hcl⟩ := hK.exists_clusterPt hmem
  obtain ⟨hg_u, hg_p⟩ := nlRmmGks_stationary_of_mapClusterPt hH hB hCb hb hRu hΨ heps hlam
    hiter hJ hAlpha hBeta0 hBeta1 hc1_0 hc1_1 hu_mem hr_mem hu_min hp_step hcl
  exact ⟨uStar, pStar, by simpa [Metric.mem_closedBall] using hStar_mem.1,
    by simpa [Metric.mem_closedBall] using hStar_mem.2, hcl, hg_u, hg_p⟩

end OuterConvergence

/-! ### 5. Extension to Multiple Inner Image and Parameter Iterations -/

section MultipleInnerIterations

variable {m n d np : ℕ} {H : EuclideanSpace ℝ (Fin np) → Matrix (Fin m) (Fin n) ℝ}
  {b : EuclideanSpace ℝ (Fin m)} {u : ℕ → EuclideanSpace ℝ (Fin n)}
  {p : ℕ → EuclideanSpace ℝ (Fin np)} {m_k : ℕ → ℕ} {maxiter_p : ℕ}
  {uInner : ℕ → ℕ → EuclideanSpace ℝ (Fin n)}
  {SInner : ℕ → ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin n))}
  {pInner : ℕ → ℕ → EuclideanSpace ℝ (Fin np)}
  {JInner : ℕ → ℕ → Matrix (Fin np) (Fin np) ℝ}
  {C_H C_HH R_p C_Hop R_u C_b C_Psi eps lam gammaMin gammaMax alphaBar beta c1 : ℝ}

/-- Telescoped decrease of `jointObjective` across $m_k$ inner majorization–minimization image
steps at fixed parameter $\mathbf{p}^{(k)}$. -/
theorem nlRmmGks_multiInner_u_descent {Ψ : Matrix (Fin d) (Fin n) ℝ}
    (hB : HasBoundedOnBall H R_p C_Hop) (hΨ : ‖Ψ‖ ≤ C_Psi) (heps : 0 < eps) (hlam : 0 ≤ lam)
    (k : ℕ) (hp : ‖p k‖ ≤ R_p) (hu0 : uInner k 0 = u k) (huLast : uInner k (m_k k) = u (k + 1))
    (hu_mem : ∀ i < m_k k, uInner k i ∈ SInner k i)
    (hr_mem : ∀ i < m_k k, linearObjectiveGrad (H (p k)) Ψ b eps lam (uInner k i) ∈ SInner k i)
    (hu_min : ∀ i < m_k k,
      IsMinOn (quadraticMajorant (H (p k)) Ψ b eps lam (uInner k i)) (SInner k i)
        (uInner k (i + 1))) :
    let muBar := C_Hop ^ 2 + (lam / eps) * C_Psi ^ 2
    jointObjective H Ψ b eps lam (u (k + 1)) (p k) ≤
      jointObjective H Ψ b eps lam (u k) (p k) -
        (∑ i ∈ Finset.range (m_k k),
          ‖linearObjectiveGrad (H (p k)) Ψ b eps lam (uInner k i)‖ ^ 2) / (2 * muBar) := by
  intro muBar
  have hmuBar : 0 < muBar := add_pos_of_pos_of_nonneg
    (sq_pos_of_pos (hasBoundedOnBall_iff.mp hB).2.1)
    (mul_nonneg (div_nonneg hlam heps.le) (sq_nonneg _))
  have hHk := (hasBoundedOnBall_iff.mp hB).2.2 (p k) hp
  have hind : ∀ t ≤ m_k k,
      jointObjective H Ψ b eps lam (uInner k t) (p k) ≤
        jointObjective H Ψ b eps lam (uInner k 0) (p k) -
          (∑ i ∈ Finset.range t,
            ‖linearObjectiveGrad (H (p k)) Ψ b eps lam (uInner k i)‖ ^ 2) / (2 * muBar) := by
    intro t ht; induction t with
    | zero => simp
    | succ t ih =>
      have ht_lt := Nat.lt_of_succ_le ht
      have hstep := jointObjective_u_descent_of_isMinOn (hu_mem t ht_lt) (hr_mem t ht_lt)
        (hu_min t ht_lt) heps hlam hmuBar
        (l2_opNorm_majorantHessian_le_of_bounds (H (p k)) Ψ heps hlam hHk hΨ (uInner k t))
      rw [Finset.sum_range_succ, add_div]; linarith [ih ht_lt.le]
  simpa only [hu0, huLast] using hind (m_k k) le_rfl

/-- Telescoped decrease of `jointObjective` across $\mathrm{maxiter}_p$ inner damped Gauss–Newton
parameter steps at fixed image $\mathbf{u}^{(k+1)}$. -/
theorem nlRmmGks_multiInner_p_descent (Ψ : Matrix (Fin d) (Fin n) ℝ) (eps lam : ℝ)
    (hH : HasBoundedSecondDeriv H C_H C_HH) (hB : HasBoundedOnBall H R_p C_Hop)
    (hCb : 0 < C_b) (hb : ‖b‖ ≤ C_b) (hRu : 0 < R_u) (k : ℕ) (hu : ‖u (k + 1)‖ ≤ R_u)
    (hp0 : pInner k 0 = p k) (hpLast : pInner k maxiter_p = p (k + 1))
    (hp_bd : ∀ l < maxiter_p, ‖pInner k l‖ ≤ R_p)
    (hJ : ∀ l, HasLoewnerConditioning (fun k' ↦ JInner k' l) gammaMin gammaMax)
    (hAlpha : 0 < alphaBar) (hBeta0 : 0 < beta) (hBeta1 : beta < 1)
    (hc1_0 : 0 ≤ c1) (hc1_1 : c1 < 1)
    (hp_step : ∀ l < maxiter_p,
      let g := paramMisfitGrad H b (u (k + 1)) (pInner k l); let d := gaussNewtonDir (JInner k l) g
      pInner k (l + 1) = pInner k l +
        armijoStepParam (dataMisfit H b (u (k + 1))) (pInner k l) d alphaBar beta c1 g • d) :
    let alphaMin := uniformAlphaMin np C_H C_HH C_Hop R_u C_b gammaMin gammaMax alphaBar beta c1
    jointObjective H Ψ b eps lam (u (k + 1)) (p (k + 1)) ≤
      jointObjective H Ψ b eps lam (u (k + 1)) (p k) - (c1 * alphaMin / gammaMax) *
        ∑ l ∈ Finset.range maxiter_p, ‖paramMisfitGrad H b (u (k + 1)) (pInner k l)‖ ^ 2 := by
  intro alphaMin
  have hind : ∀ t ≤ maxiter_p,
      jointObjective H Ψ b eps lam (u (k + 1)) (pInner k t) ≤
        jointObjective H Ψ b eps lam (u (k + 1)) (pInner k 0) - (c1 * alphaMin / gammaMax) *
          ∑ l ∈ Finset.range t, ‖paramMisfitGrad H b (u (k + 1)) (pInner k l)‖ ^ 2 := by
    intro t ht; induction t with
    | zero => simp
    | succ t ih =>
      have ht_lt := Nat.lt_of_succ_le ht
      obtain ⟨hMin, hMinMax, hJt⟩ := hasLoewnerConditioning_iff.mp (hJ t)
      have hAlphaMin := uniformAlphaMin_pos_and_le_armijoStepParam (u := u (k + 1))
        (p := pInner k t) (J := JInner k t) hH hB hCb hb hRu hu (hp_bd t ht_lt)
        hMin hMinMax (hJt k).2.1 (hJt k).2.2 hAlpha hBeta0 hBeta1 hc1_1
      have hstep := jointObjective_p_descent_of_armijo Ψ b eps lam (u (k + 1))
        (((hasBoundedSecondDeriv_iff.mp hH).1.differentiable (by norm_num)) (pInner k t))
        (hasLoewnerConditioning_iff.mpr ⟨hMin, hMinMax, fun _ ↦ hJt k⟩)
        hAlpha hBeta0 hBeta1 hc1_0 hc1_1 hAlphaMin.1 hAlphaMin.2
      dsimp only at hstep; rw [← hp_step t ht_lt] at hstep
      rw [Finset.sum_range_succ, mul_add]; linarith [ih ht_lt.le]
  simpa only [hp0, hpLast] using hind maxiter_p le_rfl

/-- Double summability of all inner image gradient norms squared and all inner parameter gradient
norms squared across outer iterations for NL-RMM-GKS with multiple inner iterations. -/
theorem nlRmmGks_multiInner_summable {Ψ : Matrix (Fin d) (Fin n) ℝ}
    (hH : HasBoundedSecondDeriv H C_H C_HH) (hB : HasBoundedOnBall H R_p C_Hop)
    (hCb : 0 < C_b) (hb : ‖b‖ ≤ C_b) (hRu : 0 < R_u) (hΨ : ‖Ψ‖ ≤ C_Psi)
    (heps : 0 < eps) (hlam : 0 ≤ lam) (hiter : ∀ k, ‖u k‖ ≤ R_u ∧ ‖p k‖ ≤ R_p)
    (hu0 : ∀ k, uInner k 0 = u k) (huLast : ∀ k, uInner k (m_k k) = u (k + 1))
    (hu_mem : ∀ k, ∀ i < m_k k, uInner k i ∈ SInner k i)
    (hr_mem : ∀ k, ∀ i < m_k k, linearObjectiveGrad (H (p k)) Ψ b eps lam (uInner k i) ∈ SInner k i)
    (hu_min : ∀ k, ∀ i < m_k k,
      IsMinOn (quadraticMajorant (H (p k)) Ψ b eps lam (uInner k i)) (SInner k i)
        (uInner k (i + 1)))
    (hp0 : ∀ k, pInner k 0 = p k) (hpLast : ∀ k, pInner k maxiter_p = p (k + 1))
    (hp_bd : ∀ k, ∀ l < maxiter_p, ‖pInner k l‖ ≤ R_p)
    (hJ : ∀ l, HasLoewnerConditioning (fun k ↦ JInner k l) gammaMin gammaMax)
    (hAlpha : 0 < alphaBar) (hBeta0 : 0 < beta) (hBeta1 : beta < 1)
    (hc1_0 : 0 < c1) (hc1_1 : c1 < 1)
    (hp_step : ∀ k, ∀ l < maxiter_p,
      let g := paramMisfitGrad H b (u (k + 1)) (pInner k l); let d := gaussNewtonDir (JInner k l) g
      pInner k (l + 1) = pInner k l +
        armijoStepParam (dataMisfit H b (u (k + 1))) (pInner k l) d alphaBar beta c1 g • d) :
    Summable (fun k ↦ ∑ i ∈ Finset.range (m_k k),
        ‖linearObjectiveGrad (H (p k)) Ψ b eps lam (uInner k i)‖ ^ 2) ∧
      Summable (fun k ↦ ∑ l ∈ Finset.range maxiter_p,
        ‖paramMisfitGrad H b (u (k + 1)) (pInner k l)‖ ^ 2) := by
  let muBar := C_Hop ^ 2 + (lam / eps) * C_Psi ^ 2
  have hmuBar : 0 < muBar := add_pos_of_pos_of_nonneg
    (sq_pos_of_pos (hasBoundedOnBall_iff.mp hB).2.1)
    (mul_nonneg (div_nonneg hlam heps.le) (sq_nonneg _))
  obtain ⟨hMin, hMinMax, hJ0⟩ := hasLoewnerConditioning_iff.mp (hJ 0)
  let alphaMin := uniformAlphaMin np C_H C_HH C_Hop R_u C_b gammaMin gammaMax alphaBar beta c1
  have hAlphaMin := (uniformAlphaMin_pos_and_le_armijoStepParam (u := u 0) (p := p 0)
    (J := JInner 0 0) hH hB hCb hb hRu (hiter 0).1 (hiter 0).2 hMin hMinMax
    (hJ0 0).2.1 (hJ0 0).2.2 hAlpha hBeta0 hBeta1 hc1_1).1
  exact summable_pair_of_descent (ka := (2 * muBar)⁻¹) (kb := c1 * alphaMin / gammaMax)
    (inv_pos.mpr (mul_pos two_pos hmuBar))
    (div_pos (mul_pos hc1_0 hAlphaMin) (hMin.trans_le hMinMax))
    (fun k ↦ jointObjective_nonneg H Ψ b eps hlam (u k) (p k))
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun k ↦ by
      have hu_d := nlRmmGks_multiInner_u_descent hB hΨ heps hlam k (hiter k).2
        (hu0 k) (huLast k) (hu_mem k) (hr_mem k) (hu_min k)
      have hp_d := nlRmmGks_multiInner_p_descent Ψ eps lam hH hB hCb hb hRu k (hiter (k + 1)).1
        (hp0 k) (hpLast k) (hp_bd k) hJ hAlpha hBeta0 hBeta1 hc1_0.le hc1_1 (hp_step k)
      dsimp only at hu_d hp_d; rw [div_eq_inv_mul] at hu_d; linarith

/-- Convergence of both outer-iterate image and parameter gradient norms to zero when each outer
iteration performs $m_k \ge 1$ inner MM image updates and $\mathrm{maxiter}_p \ge 1$ inner Armijo
Gauss–Newton parameter updates. -/
theorem nlRmmGks_multiInner_tendsto_grad_zero {Ψ : Matrix (Fin d) (Fin n) ℝ}
    (hH : HasBoundedSecondDeriv H C_H C_HH) (hB : HasBoundedOnBall H R_p C_Hop)
    (hCb : 0 < C_b) (hb : ‖b‖ ≤ C_b) (hRu : 0 < R_u) (hΨ : ‖Ψ‖ ≤ C_Psi)
    (heps : 0 < eps) (hlam : 0 ≤ lam) (hiter : ∀ k, ‖u k‖ ≤ R_u ∧ ‖p k‖ ≤ R_p)
    (hm_k : ∀ k, 1 ≤ m_k k) (hmaxiter_p : 1 ≤ maxiter_p)
    (hu0 : ∀ k, uInner k 0 = u k) (huLast : ∀ k, uInner k (m_k k) = u (k + 1))
    (hu_mem : ∀ k, ∀ i < m_k k, uInner k i ∈ SInner k i)
    (hr_mem : ∀ k, ∀ i < m_k k, linearObjectiveGrad (H (p k)) Ψ b eps lam (uInner k i) ∈ SInner k i)
    (hu_min : ∀ k, ∀ i < m_k k,
      IsMinOn (quadraticMajorant (H (p k)) Ψ b eps lam (uInner k i)) (SInner k i)
        (uInner k (i + 1)))
    (hp0 : ∀ k, pInner k 0 = p k) (hpLast : ∀ k, pInner k maxiter_p = p (k + 1))
    (hp_bd : ∀ k, ∀ l < maxiter_p, ‖pInner k l‖ ≤ R_p)
    (hJ : ∀ l, HasLoewnerConditioning (fun k ↦ JInner k l) gammaMin gammaMax)
    (hAlpha : 0 < alphaBar) (hBeta0 : 0 < beta) (hBeta1 : beta < 1)
    (hc1_0 : 0 < c1) (hc1_1 : c1 < 1)
    (hp_step : ∀ k, ∀ l < maxiter_p,
      let g := paramMisfitGrad H b (u (k + 1)) (pInner k l); let d := gaussNewtonDir (JInner k l) g
      pInner k (l + 1) = pInner k l +
        armijoStepParam (dataMisfit H b (u (k + 1))) (pInner k l) d alphaBar beta c1 g • d) :
    Tendsto (fun k ↦ ‖linearObjectiveGrad (H (p k)) Ψ b eps lam (u k)‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖paramMisfitGrad H b (u k) (p k)‖) atTop (𝓝 0) := by
  obtain ⟨hSu, hSp⟩ := nlRmmGks_multiInner_summable hH hB hCb hb hRu hΨ heps hlam hiter
    hu0 huLast hu_mem hr_mem hu_min hp0 hpLast hp_bd hJ hAlpha hBeta0 hBeta1 hc1_0 hc1_1 hp_step
  have hsum_u0 : Summable (fun k ↦ ‖linearObjectiveGrad (H (p k)) Ψ b eps lam (u k)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ by
      rw [← hu0 k]
      exact Finset.single_le_sum
        (f := fun i ↦ ‖linearObjectiveGrad (H (p k)) Ψ b eps lam (uInner k i)‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (hm_k k))) hSu
  let lLast := maxiter_p - 1
  have hlLast_lt : lLast < maxiter_p := Nat.sub_lt hmaxiter_p zero_lt_one
  have hlLast_succ : lLast + 1 = maxiter_p := Nat.sub_add_cancel hmaxiter_p
  have hsum_pLast : Summable (fun k ↦ ‖paramMisfitGrad H b (u (k + 1)) (pInner k lLast)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ Finset.single_le_sum
      (f := fun l ↦ ‖paramMisfitGrad H b (u (k + 1)) (pInner k l)‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr hlLast_lt)) hSp
  obtain ⟨hMin, hMinMax, hJl⟩ := hasLoewnerConditioning_iff.mp (hJ lLast)
  let C_tr := (np : ℝ) * (C_H ^ 2 * R_u ^ 2 + C_HH * R_u * (C_Hop * R_u + C_b)) *
    alphaBar * gammaMin⁻¹ + 1
  have hsum_shift : Summable (fun k ↦ ‖paramMisfitGrad H b (u (k + 1)) (p (k + 1))‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ by
      have hstep_k : p (k + 1) = pInner k lLast +
          armijoStepParam (dataMisfit H b (u (k + 1))) (pInner k lLast)
            (gaussNewtonDir (JInner k lLast) (paramMisfitGrad H b (u (k + 1)) (pInner k lLast)))
            alphaBar beta c1 (paramMisfitGrad H b (u (k + 1)) (pInner k lLast)) •
          gaussNewtonDir (JInner k lLast) (paramMisfitGrad H b (u (k + 1)) (pInner k lLast)) := by
        rw [← hpLast k, ← hlLast_succ, hp_step k lLast hlLast_lt]
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_paramMisfitGrad_after_step_le hH hB hCb hb hRu
        (hiter (k + 1)).1 (hp_bd k lLast hlLast_lt) (hiter (k + 1)).2 hMin hMinMax
        (hJl k).2.1 (hJl k).2.2 hAlpha hBeta0 hBeta1 hc1_1 hstep_k) 2).trans_eq
          (by dsimp [C_tr]; ring))
      (hsum_pLast.mul_left (C_tr ^ 2))
  exact ⟨tendsto_norm_zero_of_summable_sq (fun _ ↦ norm_nonneg _) hsum_u0,
    tendsto_norm_zero_of_summable_sq (fun _ ↦ norm_nonneg _)
      ((summable_nat_add_iff 1).mp hsum_shift)⟩

/-- Stationarity of every cluster point $(\mathbf{u}^*, \mathbf{p}^*)$ of NL-RMM-GKS with
$m_k \ge 1$ inner image iterations and $\mathrm{maxiter}_p \ge 1$ inner parameter iterations. -/
theorem nlRmmGks_multiInner_stationary_of_mapClusterPt {Ψ : Matrix (Fin d) (Fin n) ℝ}
    {uStar : EuclideanSpace ℝ (Fin n)} {pStar : EuclideanSpace ℝ (Fin np)}
    (hH : HasBoundedSecondDeriv H C_H C_HH) (hB : HasBoundedOnBall H R_p C_Hop)
    (hCb : 0 < C_b) (hb : ‖b‖ ≤ C_b) (hRu : 0 < R_u) (hΨ : ‖Ψ‖ ≤ C_Psi)
    (heps : 0 < eps) (hlam : 0 ≤ lam) (hiter : ∀ k, ‖u k‖ ≤ R_u ∧ ‖p k‖ ≤ R_p)
    (hm_k : ∀ k, 1 ≤ m_k k) (hmaxiter_p : 1 ≤ maxiter_p)
    (hu0 : ∀ k, uInner k 0 = u k) (huLast : ∀ k, uInner k (m_k k) = u (k + 1))
    (hu_mem : ∀ k, ∀ i < m_k k, uInner k i ∈ SInner k i)
    (hr_mem : ∀ k, ∀ i < m_k k, linearObjectiveGrad (H (p k)) Ψ b eps lam (uInner k i) ∈ SInner k i)
    (hu_min : ∀ k, ∀ i < m_k k,
      IsMinOn (quadraticMajorant (H (p k)) Ψ b eps lam (uInner k i)) (SInner k i)
        (uInner k (i + 1)))
    (hp0 : ∀ k, pInner k 0 = p k) (hpLast : ∀ k, pInner k maxiter_p = p (k + 1))
    (hp_bd : ∀ k, ∀ l < maxiter_p, ‖pInner k l‖ ≤ R_p)
    (hJ : ∀ l, HasLoewnerConditioning (fun k ↦ JInner k l) gammaMin gammaMax)
    (hAlpha : 0 < alphaBar) (hBeta0 : 0 < beta) (hBeta1 : beta < 1)
    (hc1_0 : 0 < c1) (hc1_1 : c1 < 1)
    (hp_step : ∀ k, ∀ l < maxiter_p,
      let g := paramMisfitGrad H b (u (k + 1)) (pInner k l); let d := gaussNewtonDir (JInner k l) g
      pInner k (l + 1) = pInner k l +
        armijoStepParam (dataMisfit H b (u (k + 1))) (pInner k l) d alphaBar beta c1 g • d)
    (hcl : MapClusterPt (uStar, pStar) atTop (fun k ↦ (u k, p k))) :
    linearObjectiveGrad (H pStar) Ψ b eps lam uStar = 0 ∧
      paramMisfitGrad H b uStar pStar = 0 := by
  obtain ⟨htu, htp⟩ := nlRmmGks_multiInner_tendsto_grad_zero hH hB hCb hb hRu hΨ heps hlam hiter
    hm_k hmaxiter_p hu0 huLast hu_mem hr_mem hu_min hp0 hpLast hp_bd hJ
    hAlpha hBeta0 hBeta1 hc1_0 hc1_1 hp_step
  let fu := fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin np) ↦
    linearObjectiveGrad (H z.2) Ψ b eps lam z.1
  let fp := fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin np) ↦
    paramMisfitGrad H b z.1 z.2
  exact ⟨eq_of_mapClusterPt_of_tendsto (f := fu) (x := (uStar, pStar))
      (continuous_jointGrad_u Ψ b hH heps.ne' lam).continuousAt hcl
      (tendsto_zero_iff_norm_tendsto_zero.mpr htu),
    eq_of_mapClusterPt_of_tendsto (f := fp) (x := (uStar, pStar))
      (continuous_jointGrad_p b hH).continuousAt hcl
      (tendsto_zero_iff_norm_tendsto_zero.mpr htp)⟩

end MultipleInnerIterations

/-! ### 6. Full Joint Non-Degenerate Convergence Witness -/

section ConvergenceWitness

private def witnessDiffDiag : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), -1]

private noncomputable def witnessOp (p : EuclideanSpace ℝ (Fin 1)) : Matrix (Fin 2) (Fin 2) ℝ :=
  (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sin (p 0) • witnessDiffDiag

private def witnessPsi : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else -1

private noncomputable def witnessData : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(2 : ℝ), 2]

private noncomputable def witnessUStep (u_curr : EuclideanSpace ℝ (Fin 2))
    (p_curr : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ((majorantHessian (witnessOp p_curr) witnessPsi 3 5 u_curr)⁻¹ *ᵥ
      ((witnessOp p_curr)ᵀ *ᵥ witnessData.ofLp))

private noncomputable def witnessIter : ℕ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)
  | 0 => (WithLp.toLp 2 ![(4 : ℝ), 0], 0)
  | k + 1 =>
    let uk := (witnessIter k).1; let pk := (witnessIter k).2; let uNext := witnessUStep uk pk
    let g := paramMisfitGrad witnessOp witnessData uNext pk
    let d := gaussNewtonDir (dampedGaussNewtonMat witnessOp uNext pk 1) g
    (uNext, pk + armijoStepParam (dataMisfit witnessOp witnessData uNext) pk d 1 (1 / 2) (1 / 4) g •
      d)

private lemma witnessOp_regularity :
    HasBoundedSecondDeriv witnessOp 1 1 ∧ HasBoundedOnBall witnessOp 1 3 ∧
      (∀ q (i : Fin 1), partialForwardOp witnessOp q i = Real.cos (q 0) • witnessDiffDiag) := by
  let proj0 := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0
  have hD_norm : ‖witnessDiffDiag‖ ≤ 1 := by
    rw [witnessDiffDiag, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_; fin_cases i <;> norm_num
  have h1_norm : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_; fin_cases i <;> norm_num
  have hfd_H : ∀ q : EuclideanSpace ℝ (Fin 1), HasFDerivAt witnessOp
      ((Real.cos (q 0) • proj0).smulRight witnessDiffDiag) q := fun q ↦ by
    have hsin := ((Real.hasDerivAt_sin (q 0)).comp_hasFDerivAt q proj0.hasFDerivAt).smul_const
      witnessDiffDiag
    exact ((hasFDerivAt_const ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) q).add hsin).congr_fderiv
      (zero_add _)
  have hpart : ∀ q (i : Fin 1),
      partialForwardOp witnessOp q i = Real.cos (q 0) • witnessDiffDiag := fun q i ↦ by
    obtain rfl : i = 0 := Fin.eq_zero i
    rw [partialForwardOp_def, (hfd_H q).fderiv]; simp [proj0, EuclideanSpace.single]
  have hpart2 : ∀ q (i j : Fin 1),
      partial2ForwardOp witnessOp q i j = (-Real.sin (q 0)) • witnessDiffDiag := fun q i j ↦ by
    obtain rfl : i = 0 := Fin.eq_zero i; obtain rfl : j = 0 := Fin.eq_zero j
    rw [partial2ForwardOp_def, show (fun z ↦ partialForwardOp witnessOp z 0) =
        fun z ↦ (Real.cos ∘ proj0) z • witnessDiffDiag from funext fun z ↦ hpart z 0,
      (((Real.hasDerivAt_cos (q 0)).comp_hasFDerivAt q proj0.hasFDerivAt).smul_const
        witnessDiffDiag).fderiv]
    simp [proj0, EuclideanSpace.single]
  refine ⟨hasBoundedSecondDeriv_iff.mpr
    ⟨contDiff_const.add ((Real.contDiff_sin.comp proj0.contDiff).smul contDiff_const),
     one_pos, one_pos,
     fun q i ↦ by
       rw [hpart q i, norm_smul, Real.norm_eq_abs]
       exact (mul_le_mul_of_nonneg_left hD_norm (abs_nonneg _)).trans
         (by simpa using Real.abs_cos_le_one (q 0)),
     fun q i j ↦ by
       rw [hpart2 q i j, norm_smul, Real.norm_eq_abs, abs_neg]
       exact (mul_le_mul_of_nonneg_left hD_norm (abs_nonneg _)).trans
         (by simpa using Real.abs_sin_le_one (q 0))⟩,
    hasBoundedOnBall_iff.mpr ⟨one_pos, by norm_num, fun q _ ↦ ?_⟩, hpart⟩
  calc ‖witnessOp q‖
      ≤ ‖(2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ + ‖Real.sin (q 0) • witnessDiffDiag‖ :=
        norm_add_le _ _
    _ ≤ 2 * 1 + 1 * 1 := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact add_le_add (mul_le_mul_of_nonneg_left h1_norm (by norm_num))
          (mul_le_mul (Real.abs_sin_le_one _) hD_norm (norm_nonneg _) zero_le_one)
    _ = 3 := by norm_num

private lemma witnessIter_trajectory :
    let u := fun k ↦ (witnessIter k).1; let p := fun k ↦ (witnessIter k).2
    let u₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 1]
    (∀ k, p k = 0) ∧ (∀ k, u (k + 1) = u₁) ∧ (∀ k, ‖u k‖ ≤ 5 ∧ ‖p k‖ ≤ 1) ∧
      (∀ k, IsMinOn (quadraticMajorant (witnessOp (p k)) witnessPsi witnessData 3 5 (u k))
        (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) (u (k + 1))) ∧
      majorantHessian (witnessOp 0) witnessPsi 3 5 (u 0) =
        (Matrix.of fun i j : Fin 2 ↦ if i = j then 5 else -1) := by
  intro u p u₁
  have hsqrt25 : Real.sqrt 25 = 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hH0 : witnessOp 0 = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by simp [witnessOp]
  have hrhs0 : (witnessOp 0)ᵀ *ᵥ witnessData.ofLp = ![(4 : ℝ), 4] := by
    ext i; fin_cases i <;> simp [hH0, witnessData, Matrix.smul_mulVec] <;> norm_num
  have hQ0 : majorantHessian (witnessOp 0) witnessPsi 3 5 (u 0) =
      Matrix.of fun i j : Fin 2 ↦ if i = j then 5 else -1 := by
    have hP0 : (majorantWeights witnessPsi 3 (u 0)) ^ 2 = Matrix.diagonal ![(1 / 5 : ℝ)] := by
      rw [majorantWeights_sq]; congr 1 with j; fin_cases j; rw [majorantWeightSqDiag_eq_inv_sqrt]
      simp [witnessPsi, u, witnessIter, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      norm_num [hsqrt25]
    rw [majorantHessian_def, hH0, hP0]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [witnessPsi, Matrix.mul_apply, Matrix.diagonal, Function.swap] <;> norm_num
  have hQ1 : majorantHessian (witnessOp 0) witnessPsi 3 5 u₁ =
      Matrix.of fun i j : Fin 2 ↦ if i = j then (17 / 3 : ℝ) else -5 / 3 := by
    have hP1 : (majorantWeights witnessPsi 3 u₁) ^ 2 = Matrix.diagonal ![(1 / 3 : ℝ)] := by
      rw [majorantWeights_sq]; congr 1 with j; fin_cases j; rw [majorantWeightSqDiag_eq_inv_sqrt]
      simp [witnessPsi, u₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [majorantHessian_def, hH0, hP1]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [witnessPsi, Matrix.mul_apply, Matrix.diagonal, Function.swap] <;> norm_num
  have hsolve : ∀ v : EuclideanSpace ℝ (Fin 2),
      IsUnit (majorantHessian (witnessOp 0) witnessPsi 3 5 v).det →
      majorantHessian (witnessOp 0) witnessPsi 3 5 v *ᵥ u₁.ofLp =
        (witnessOp 0)ᵀ *ᵥ witnessData.ofLp →
      witnessUStep v 0 = u₁ := fun v hdet hmul ↦ by
    ext i; change ((majorantHessian (witnessOp 0) witnessPsi 3 5 v)⁻¹ *ᵥ _) i = u₁.ofLp i
    rw [← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hmul0 : majorantHessian (witnessOp 0) witnessPsi 3 5 (u 0) *ᵥ u₁.ofLp =
      (witnessOp 0)ᵀ *ᵥ witnessData.ofLp := by
    rw [hQ0, hrhs0]; ext i; fin_cases i <;>
      simp [u₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hmul1 : majorantHessian (witnessOp 0) witnessPsi 3 5 u₁ *ᵥ u₁.ofLp =
      (witnessOp 0)ᵀ *ᵥ witnessData.ofLp := by
    rw [hQ1, hrhs0]; ext i; fin_cases i <;>
      simp [u₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have huStep0 := hsolve (u 0) (by rw [isUnit_iff_ne_zero, hQ0, Matrix.det_fin_two]; norm_num) hmul0
  have huStep1 := hsolve u₁ (by rw [isUnit_iff_ne_zero, hQ1, Matrix.det_fin_two]; norm_num) hmul1
  have hg_u1 : paramMisfitGrad witnessOp witnessData u₁ 0 = 0 := by
    ext i; rw [paramMisfitGrad_apply]
    rw [show witnessOp 0 *ᵥ u₁.ofLp - witnessData.ofLp = 0 by
      ext r; fin_cases r <;> simp [hH0, u₁, witnessData, Matrix.smul_mulVec],
      Matrix.mulVec_zero]; rfl
  have hIter_step : ∀ uk pk, witnessUStep uk pk = u₁ → pk = 0 →
      (let uNext := witnessUStep uk pk; let g := paramMisfitGrad witnessOp witnessData uNext pk
       let d := gaussNewtonDir (dampedGaussNewtonMat witnessOp uNext pk 1) g
       (uNext, pk + armijoStepParam (dataMisfit witnessOp witnessData uNext) pk d 1 (1 / 2)
         (1 / 4) g • d)) = (u₁, 0) := by
    intro uk pk hu hp; dsimp only; rw [hu, hp, hg_u1, gaussNewtonDir_zero, smul_zero, add_zero]
  have hIter_succ : ∀ k, witnessIter (k + 1) = (u₁, 0) := fun k ↦ by
    induction k with
    | zero => exact hIter_step (u 0) 0 huStep0 rfl
    | succ k ih =>
      exact hIter_step (witnessIter (k + 1)).1 (witnessIter (k + 1)).2
        (by rw [ih]; exact huStep1) (by rw [ih])
  have hp_eq : ∀ k, p k = 0 := fun k ↦ by
    cases k with | zero => rfl | succ k => simp [p, hIter_succ]
  have hu_succ : ∀ k, u (k + 1) = u₁ := fun k ↦ by simp [u, hIter_succ k]
  refine ⟨hp_eq, hu_succ, fun k ↦ ⟨?_, by rw [hp_eq k, norm_zero]; exact zero_le_one⟩, fun k ↦ ?_,
    hQ0⟩
  · cases k with
    | zero =>
      refine le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) ?_
      rw [EuclideanSpace.real_norm_sq_eq]; simp [u, witnessIter, Fin.sum_univ_two]; norm_num
    | succ k =>
      rw [hu_succ k]; refine le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) ?_
      rw [EuclideanSpace.real_norm_sq_eq]; simp [u₁, Fin.sum_univ_two]; norm_num
  · change IsMinOn _ Set.univ (u (k + 1))
    rw [isMinOn_quadraticMajorant_iff_normal_eq _ _ _ 3 (by norm_num), hp_eq k, hu_succ k]
    cases k with | zero => exact hmul0 | succ k => rw [hu_succ k]; exact hmul1

/-- Joint non-degenerate instantiation witness verifying that all hypotheses and conclusions of
`nlRmmGks_tendsto_grad_zero` and `nlRmmGks_exists_stationary_clusterPt` hold simultaneously on a
nonlinear $C^2$ operator $\mathbf{H} : \mathbb{R}^1 \to \mathbb{R}^{2 \times 2}$ with finite-
difference regularizer $\boldsymbol{\Psi} = [1, -1]$, damped Gauss–Newton matrices
$\mathbf{J}_{\mathbf{p}}^{(k)} = \mathbf{J}_{\mathbf{u}}^\top \mathbf{J}_{\mathbf{u}} + \mathbf{I}$,
and non-stationary initial iterate $(\mathbf{u}^{(0)}, \mathbf{p}^{(0)})$ having both initial
partial gradients nonzero. -/
theorem exists_nlRmmGks_convergence_witness :
    ∃ (H : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 2) (Fin 2) ℝ)
      (Ψ : Matrix (Fin 1) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 2))
      (u : ℕ → EuclideanSpace ℝ (Fin 2)) (p : ℕ → EuclideanSpace ℝ (Fin 1))
      (S : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin 2))) (J_p : ℕ → Matrix (Fin 1) (Fin 1) ℝ),
      HasBoundedSecondDeriv H 1 1 ∧ HasBoundedOnBall H 1 3 ∧ ‖b‖ ≤ 3 ∧ ‖Ψ‖ ≤ 2 ∧
      (∀ k, ‖u k‖ ≤ 5 ∧ ‖p k‖ ≤ 1) ∧
      (∀ k, J_p k = dampedGaussNewtonMat H (u (k + 1)) (p k) 1) ∧
      HasLoewnerConditioning J_p 1 4 ∧
      (∀ k, u k ∈ S k) ∧ (∀ k, linearObjectiveGrad (H (p k)) Ψ b 3 5 (u k) ∈ S k) ∧
      (∀ k, IsMinOn (quadraticMajorant (H (p k)) Ψ b 3 5 (u k)) (S k) (u (k + 1))) ∧
      (∀ k,
        let g := paramMisfitGrad H b (u (k + 1)) (p k); let d := gaussNewtonDir (J_p k) g
        p (k + 1) = p k +
          armijoStepParam (dataMisfit H b (u (k + 1))) (p k) d 1 (1 / 2) (1 / 4) g • d) ∧
      u 1 ≠ u 0 ∧ linearObjectiveGrad (H (p 0)) Ψ b 3 5 (u 0) ≠ 0 ∧
      paramMisfitGrad H b (u 0) (p 0) ≠ 0 ∧
      Tendsto (fun k ↦ ‖linearObjectiveGrad (H (p k)) Ψ b 3 5 (u k)‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖paramMisfitGrad H b (u k) (p k)‖) atTop (𝓝 0) ∧
      (∃ uStar pStar, ‖uStar‖ ≤ 5 ∧ ‖pStar‖ ≤ 1 ∧
        MapClusterPt (uStar, pStar) atTop (fun k ↦ (u k, p k)) ∧
        linearObjectiveGrad (H pStar) Ψ b 3 5 uStar = 0 ∧
        paramMisfitGrad H b uStar pStar = 0) := by
  obtain ⟨hH_sd, hB, hpart⟩ := witnessOp_regularity
  let u := fun k ↦ (witnessIter k).1; let p := fun k ↦ (witnessIter k).2
  let u₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 1]
  have htraj : (∀ k, p k = 0) ∧ (∀ k, u (k + 1) = u₁) ∧ (∀ k, ‖u k‖ ≤ 5 ∧ ‖p k‖ ≤ 1) ∧
      (∀ k, IsMinOn (quadraticMajorant (witnessOp (p k)) witnessPsi witnessData 3 5 (u k))
        (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) (u (k + 1))) ∧
      majorantHessian (witnessOp 0) witnessPsi 3 5 (u 0) =
        (Matrix.of fun i j : Fin 2 ↦ if i = j then 5 else -1) := witnessIter_trajectory
  obtain ⟨hp_eq, hu_succ, hiter_bd, hu_min, hQ0⟩ := htraj
  let S : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ ⊤
  let J_p : ℕ → Matrix (Fin 1) (Fin 1) ℝ :=
    fun k ↦ dampedGaussNewtonMat witnessOp (u (k + 1)) (p k) 1
  have hb_norm : ‖witnessData‖ ≤ 3 := le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) (by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [witnessData, Fin.sum_univ_two]; norm_num)
  have hPsi_norm : ‖witnessPsi‖ ≤ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
    have hsq : ‖witnessPsi.toEuclideanLin v‖ ^ 2 ≤ (2 * ‖v‖) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, mul_pow,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      rw [show (witnessPsi.toEuclideanLin v) 0 = v 0 - v 1 by
        simp [witnessPsi, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring]
      nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 0), sq_nonneg (v 1)]
    exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (by norm_num) (norm_nonneg v)) hsq
  have hJac_u1 : paramJacobian witnessOp u₁ 0 =
      Matrix.of fun r _ ↦ if r = 0 then (1 : ℝ) else -1 := by
    ext r c; obtain rfl : c = 0 := Fin.eq_zero c
    rw [paramJacobian_apply, hpart 0 0, PiLp.zero_apply, Real.cos_zero, one_smul]
    fin_cases r <;> simp [witnessDiffDiag, u₁, Matrix.mulVec_diagonal]
  have hJp_eq : ∀ k, J_p k = (3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun k ↦ by
    change dampedGaussNewtonMat witnessOp (u (k + 1)) (p k) 1 = (3 : ℝ) • 1
    rw [hu_succ k, hp_eq k, dampedGaussNewtonMat_apply, hJac_u1]
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_two, Function.swap]; norm_num
  have hJ_cond : HasLoewnerConditioning J_p 1 4 := by
    rw [hasLoewnerConditioning_iff]; refine ⟨one_pos, by norm_num, fun k ↦ ?_⟩; rw [hJp_eq k]
    refine ⟨Matrix.isHermitian_one.smul (IsSelfAdjoint.all 3), ?_, ?_⟩
    · rw [Matrix.le_iff, show (3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) - (1 : ℝ) • 1 =
        Matrix.diagonal ![(2 : ℝ)] by ext i j; fin_cases i; fin_cases j; simp; norm_num]
      exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i; norm_num
    · rw [Matrix.le_iff, show (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) - (3 : ℝ) • 1 =
        Matrix.diagonal ![(1 : ℝ)] by ext i j; fin_cases i; fin_cases j; simp; norm_num]
      exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i; norm_num
  have hp_step : ∀ k,
      let g := paramMisfitGrad witnessOp witnessData (u (k + 1)) (p k)
      let d := gaussNewtonDir (J_p k) g
      p (k + 1) = p k + armijoStepParam (dataMisfit witnessOp witnessData (u (k + 1))) (p k) d
        1 (1 / 2) (1 / 4) g • d := fun _ ↦ rfl
  have hu1_ne : u 1 ≠ u 0 := fun h ↦ by
    have hc := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    rw [hu_succ 0] at hc; simp [u₁, u, witnessIter] at hc
  have hH0 : witnessOp 0 = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by simp [witnessOp]
  have hrhs0 : (witnessOp 0)ᵀ *ᵥ witnessData.ofLp = ![(4 : ℝ), 4] := by
    ext i; fin_cases i <;> simp [hH0, witnessData, Matrix.smul_mulVec] <;> norm_num
  have hgu0_ne : linearObjectiveGrad (witnessOp (p 0)) witnessPsi witnessData 3 5 (u 0) ≠ 0 :=
    fun h ↦ by
      have hc := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      rw [linearObjectiveGrad_eq_majorantHessian_sub, show p 0 = 0 from rfl, hQ0] at hc
      simp only [PiLp.sub_apply, Matrix.toLpLin_apply, hrhs0, PiLp.zero_apply,
        u, witnessIter, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply] at hc
      norm_num at hc
  have hgp0_ne : paramMisfitGrad witnessOp witnessData (u 0) (p 0) ≠ 0 := fun h ↦ by
    have hc := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    rw [paramMisfitGrad_apply_eq_inner, show p 0 = 0 from rfl, hpart 0 0, PiLp.zero_apply,
      Real.cos_zero, one_smul, hH0] at hc
    simp [witnessDiffDiag, witnessData, u, witnessIter, PiLp.inner_apply,
      Matrix.toLpLin_apply, Matrix.mulVec_diagonal, Fin.sum_univ_two] at hc
    norm_num at hc
  have htend := nlRmmGks_tendsto_grad_zero hH_sd hB (by norm_num) hb_norm (by norm_num) hPsi_norm
    (by norm_num) (by norm_num) hiter_bd hJ_cond one_pos (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun _ ↦ Submodule.mem_top) (fun _ ↦ Submodule.mem_top)
    hu_min hp_step
  have hex := nlRmmGks_exists_stationary_clusterPt hH_sd hB (by norm_num) hb_norm (by norm_num)
    hPsi_norm (by norm_num) (by norm_num) hiter_bd hJ_cond one_pos (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun _ ↦ Submodule.mem_top) (fun _ ↦ Submodule.mem_top)
    hu_min hp_step
  exact ⟨witnessOp, witnessPsi, witnessData, u, p, S, J_p, hH_sd, hB, hb_norm, hPsi_norm,
    hiter_bd, fun _ ↦ rfl, hJ_cond, fun _ ↦ Submodule.mem_top, fun _ ↦ Submodule.mem_top,
    hu_min, hp_step, hu1_ne, hgu0_ne, hgp0_ne, htend.1, htend.2, hex⟩

end ConvergenceWitness

end Papers.arxiv_2605_06336
