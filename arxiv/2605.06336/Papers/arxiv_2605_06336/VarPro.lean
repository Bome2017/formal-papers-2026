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

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import PaperLib.Optimization.Convex.WeightedInverse
public import Papers.arxiv_2605_06336.Majorization
public import Papers.arxiv_2605_06336.ParameterStep
public import Papers.arxiv_2605_06336.KrylovRecycling

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Compactness.Compact
import PaperLib.Analysis.Matrix.RayleighBound
import TauCeti.Analysis.InnerProductSpace.Coercive

/-!
# Variable Projection Formulation and Sensitivity Analysis for NL-RMM-GKS

Formalization of the variable projection (VarPro) realization of NL-RMM-GKS: the majorized inner
subproblem, closed-form normal-equation solution, implicit Fréchet differentiability and
sensitivity equation, envelope gradient identity, VarPro Gauss–Newton system, subspace VarPro
parameter update (`alg:update_varpro`), and a concrete non-degenerate instantiation from Okunola,
Pasha, Kilmer, Nagy, and de Sturler, *Nonlinear RMM-GKS for Large-Scale Dynamic and Streaming
Inverse Problems with Uncertain Forward Operators* (`arXiv:2605.06336`, Section 4.2 and Appendix
B.2).

## Main declarations

* **Majorized VarPro inner problem and closed form**:
  `Papers.arxiv_2605_06336.varProNormalMat`,
  `Papers.arxiv_2605_06336.varProNormalMat_eq_majorantHessian`,
  `Papers.arxiv_2605_06336.varProNormalMat_posDef_of_jointKernel`,
  `Papers.arxiv_2605_06336.varProNormalMat_majorant_posDef`,
  `Papers.arxiv_2605_06336.varProInnerObj`, `Papers.arxiv_2605_06336.varProSol`,
  `Papers.arxiv_2605_06336.isMinOn_varProInnerObj_iff_eq_sol`,
  `Papers.arxiv_2605_06336.isMinOn_quadraticMajorant_iff_eq_varProSol`,
  `Papers.arxiv_2605_06336.varProResidual`, `Papers.arxiv_2605_06336.varProRegResidual`,
  `Papers.arxiv_2605_06336.varProObj`, `Papers.arxiv_2605_06336.varProObj_eq_iInf`.
* **Sensitivity equation, envelope gradient, and VarPro Gauss–Newton**:
  `Papers.arxiv_2605_06336.varProStationaryK`,
  `Papers.arxiv_2605_06336.hasFDerivAt_varProSol`,
  `Papers.arxiv_2605_06336.sensitivity_eq`,
  `Papers.arxiv_2605_06336.hasGradientAt_varProObj`,
  `Papers.arxiv_2605_06336.varProResidualJacobian`,
  `Papers.arxiv_2605_06336.varProRegJacobian`,
  `Papers.arxiv_2605_06336.varProGaussNewtonMat`,
  `Papers.arxiv_2605_06336.varProGaussNewtonDir`,
  `Papers.arxiv_2605_06336.varProGaussNewtonRHS_eq_paramMisfitGrad`,
  `Papers.arxiv_2605_06336.varProGaussNewtonMat_posDef`,
  `Papers.arxiv_2605_06336.varProObj_armijo_descent`.
* **Subspace VarPro (`alg:update_varpro`)**:
  `Papers.arxiv_2605_06336.subspaceForwardOp`,
  `Papers.arxiv_2605_06336.subspaceRegMat`,
  `Papers.arxiv_2605_06336.subspaceVarProCoords`,
  `Papers.arxiv_2605_06336.subspaceVarProImage`,
  `Papers.arxiv_2605_06336.isMinOn_subspaceVarProCoords_iff_isLeastSquaresSol`,
  `Papers.arxiv_2605_06336.isMinOn_colSubspace_subspaceVarProImage`,
  `Papers.arxiv_2605_06336.hasGradientAt_subspaceVarProObj`,
  `Papers.arxiv_2605_06336.subspaceVarPro_armijo_descent`.
* **Concrete non-degenerate VarPro witness**:
  `Papers.arxiv_2605_06336.exists_varPro_witness`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2605.06336`):
* Section 4.2 (`\label{sec:varpro}`, `\eqref{eq:majorized_subproblem}`, `\eqref{eq:u_closed_form}`,
  `\eqref{eq:GN_system}`, `\eqref{eq:sensitivity}`): `varProNormalMat`, `varProInnerObj`,
  `varProSol`, `varProObj`, `hasFDerivAt_varProSol`, `sensitivity_eq`, `hasGradientAt_varProObj`,
  `varProResidualJacobian`, `varProRegJacobian`, `varProGaussNewtonMat`,
  `varProGaussNewtonRHS_eq_paramMisfitGrad`, `varProObj_armijo_descent`.
* Appendix B.2 (`\label{alg:update_varpro}`): `subspaceForwardOp`, `subspaceRegMat`,
  `subspaceVarProCoords`, `subspaceVarProImage`,
  `isMinOn_subspaceVarProCoords_iff_isLeastSquaresSol`, `isMinOn_colSubspace_subspaceVarProImage`,
  `hasGradientAt_subspaceVarProObj`, `subspaceVarPro_armijo_descent`.

See `Papers/arxiv_2605_06336/README.md` (`## Formalization Notes`) for notes on invertibility of
$\mathbf{M}_\lambda(\mathbf{p})$ in Section 4.2.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_06336

open Filter Metric Set
open scoped Topology Matrix Matrix.Norms.L2Operator MatrixOrder InnerProductSpace
  RealInnerProductSpace

section Helpers

private lemma inner_toEuclideanLin_left_vp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    ⟪A.toEuclideanLin u, v⟫_ℝ = ⟪u, Aᵀ.toEuclideanLin v⟫_ℝ := by
  simp only [PiLp.inner_apply, Matrix.toLpLin_apply, RCLike.inner_apply, conj_trivial]
  change v.ofLp ⬝ᵥ (A *ᵥ u.ofLp) = (Aᵀ *ᵥ v.ofLp) ⬝ᵥ u.ofLp
  rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

private lemma toEuclideanLin_mul_apply_vp {m k n : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

private lemma l2_opNorm_mulVec_toEuclideanLin {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := by
  change ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (A *ᵥ x.ofLp)‖ ≤ ‖A‖ * ‖x‖
  exact Matrix.l2_opNorm_mulVec A x

private lemma l2_opNorm_transpose_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]

private lemma inner_self_pos_of_posDef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    ∃ c > 0, ∀ v : EuclideanSpace ℝ (Fin n), c * ‖v‖ ^ 2 ≤ ⟪M.toEuclideanLin v, v⟫_ℝ := by
  by_cases hn : n = 0
  · subst hn; exact ⟨1, zero_lt_one, fun v ↦ by rw [Subsingleton.elim v 0]; simp⟩
  · obtain ⟨i₀⟩ : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    let S : Set (EuclideanSpace ℝ (Fin n)) := Metric.sphere 0 1
    have hne : S.Nonempty := ⟨EuclideanSpace.single i₀ (1 : ℝ), by
      rw [Metric.mem_sphere, dist_zero_right]
      exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 i₀⟩
    let q : EuclideanSpace ℝ (Fin n) → ℝ := fun v ↦ ⟪M.toEuclideanLin v, v⟫_ℝ
    have hcont : Continuous q :=
      (M.toEuclideanLin.continuous_of_finiteDimensional).inner continuous_id
    obtain ⟨v₀, hv₀S, hv₀min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMinOn hne hcont.continuousOn
    have hv₀_ne : v₀.ofLp ≠ 0 := fun h0 ↦ by
      have hv : v₀ = 0 := by ext i; exact congr_fun h0 i
      rw [Metric.mem_sphere, hv, dist_self] at hv₀S; norm_num at hv₀S
    have hc_pos : 0 < q v₀ := by
      dsimp only [q]
      have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 hv₀_ne
      simpa [star_trivial, Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct_comm] using hpos
    refine ⟨q v₀, hc_pos, fun v ↦ ?_⟩
    by_cases hv : v = 0
    · subst hv; simp
    · have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let w : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
      have hwS : w ∈ S := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le), inv_mul_cancel₀ hnorm_pos.ne']
      have hle : q v₀ ≤ q w := hv₀min hwS
      have hqw : q w = (‖v‖ ^ 2)⁻¹ * q v := by
        dsimp only [q, w]
        rw [map_smul, real_inner_smul_left, real_inner_smul_right]; ring
      rw [hqw] at hle; rw [mul_comm (q v₀)]
      exact (le_inv_mul_iff₀ (sq_pos_of_pos hnorm_pos)).mp hle

private noncomputable def matrixMulBilin (k m n : ℕ) :
    Matrix (Fin k) (Fin m) ℝ →L[ℝ] Matrix (Fin m) (Fin n) ℝ →L[ℝ] Matrix (Fin k) (Fin n) ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun A ↦
        { toFun := fun B ↦ A * B
          map_add' := Matrix.mul_add A
          map_smul' := Matrix.mul_smul A }
      map_add' := fun A₁ A₂ ↦ by ext B i j; simp [Matrix.add_mul]
      map_smul' := fun c A ↦ by ext B i j; simp [Matrix.smul_mul] }
    1 fun A B ↦ by
      simpa only [one_mul, LinearMap.coe_mk, AddHom.coe_mk] using Matrix.l2_opNorm_mul A B

private noncomputable def transposeMatrixCLM (m n : ℕ) :
    Matrix (Fin m) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin m) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.transpose
      map_add' := Matrix.transpose_add
      map_smul' := Matrix.transpose_smul }

@[simp] private lemma transposeMatrixCLM_apply (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) :
    transposeMatrixCLM m n A = Aᵀ := rfl

private noncomputable def rightMulMatrixCLM {m n l : ℕ} (V : Matrix (Fin n) (Fin l) ℝ) :
    Matrix (Fin m) (Fin n) ℝ →L[ℝ] Matrix (Fin m) (Fin l) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A * V
      map_add' := fun A B ↦ Matrix.add_mul A B V
      map_smul' := fun c A ↦ Matrix.smul_mul c A V }

@[simp] private lemma rightMulMatrixCLM_apply {m n l : ℕ} (V : Matrix (Fin n) (Fin l) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) : rightMulMatrixCLM V A = A * V := rfl

private noncomputable def evalMatrixBilin {m n : ℕ} :
    Matrix (Fin m) (Fin n) ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.mkContinuous₂
    { toFun := fun A ↦
        { toFun := fun u ↦ A.toEuclideanLin u
          map_add' := map_add A.toEuclideanLin
          map_smul' := map_smul A.toEuclideanLin }
      map_add' := fun A B ↦ by ext u i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      map_smul' := fun c A ↦ by ext u i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply] }
    1 fun A u ↦ by
      simpa only [one_mul, LinearMap.coe_mk, AddHom.coe_mk] using
        l2_opNorm_mulVec_toEuclideanLin A u

@[simp] private lemma evalMatrixBilin_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : evalMatrixBilin A u = A.toEuclideanLin u := rfl

private lemma euclideanSpace_eq_sum_single_vp {np : ℕ} (v : EuclideanSpace ℝ (Fin np)) :
    v = ∑ i : Fin np, v i • EuclideanSpace.single i 1 := by
  ext j; simp [EuclideanSpace.single, Pi.single_apply]

end Helpers

/-! ### 1. Variable Projection Normal Matrix, Inner Subproblem, and Closed-Form Solution -/

section VarProCore

open scoped Matrix Matrix.Norms.L2Operator

variable {m n d np : ℕ} (H : EuclideanSpace ℝ (Fin np) → Matrix (Fin m) (Fin n) ℝ)
  (PsiHat : Matrix (Fin d) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))

/-- Normal matrix $\mathbf{M}_\lambda(\mathbf{p}) = \mathbf{H}(\mathbf{p})^\top
\mathbf{H}(\mathbf{p}) + \lambda \hat{\boldsymbol{\Psi}}^\top \hat{\boldsymbol{\Psi}}$ of the
majorized VarPro subproblem. -/
def varProNormalMat (lam : ℝ) (p : EuclideanSpace ℝ (Fin np)) : Matrix (Fin n) (Fin n) ℝ :=
  (H p)ᵀ * H p + lam • (PsiHatᵀ * PsiHat)

theorem varProNormalMat_def (lam : ℝ) (p : EuclideanSpace ℝ (Fin np)) :
    varProNormalMat H PsiHat lam p = (H p)ᵀ * H p + lam • (PsiHatᵀ * PsiHat) := rfl

@[simp, grind =] theorem varProNormalMat_zero_lam (p : EuclideanSpace ℝ (Fin np)) :
    varProNormalMat H PsiHat 0 p = (H p)ᵀ * H p := by simp [varProNormalMat_def]

@[simp, grind =] theorem varProNormalMat_transpose (lam : ℝ) (p : EuclideanSpace ℝ (Fin np)) :
    (varProNormalMat H PsiHat lam p)ᵀ = varProNormalMat H PsiHat lam p := by
  rw [varProNormalMat_def, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Symmetry (`IsHermitian`) of `Papers.arxiv_2605_06336.varProNormalMat`. -/
theorem varProNormalMat_isHermitian (lam : ℝ) (p : EuclideanSpace ℝ (Fin np)) :
    (varProNormalMat H PsiHat lam p).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact varProNormalMat_transpose H PsiHat lam p

/-- Positive semidefiniteness of `Papers.arxiv_2605_06336.varProNormalMat` whenever
$\lambda \ge 0$. -/
theorem varProNormalMat_posSemidef {lam : ℝ} (hlam : 0 ≤ lam) (p : EuclideanSpace ℝ (Fin np)) :
    (varProNormalMat H PsiHat lam p).PosSemidef :=
  (Matrix.posSemidef_transpose_mul_self (H p)).add
    ((Matrix.posSemidef_transpose_mul_self PsiHat).smul hlam)

/-- Identification of `varProNormalMat` with `majorantHessian` when
$\hat{\boldsymbol{\Psi}} = \mathbf{P}_\varepsilon^{(k)} \boldsymbol{\Psi}$. -/
theorem varProNormalMat_eq_majorantHessian (Ψ : Matrix (Fin d) (Fin n) ℝ) (eps lam : ℝ)
    (u_k : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin np)) :
    varProNormalMat H (majorantWeights Ψ eps u_k * Ψ) lam p =
      majorantHessian (H p) Ψ eps lam u_k := by
  rw [varProNormalMat_def, majorantHessian_def, Matrix.transpose_mul, majorantWeights_transpose,
    Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (majorantWeights Ψ eps u_k), ← sq]

/-- Identification of `varProNormalMat` with `Matrix.genTikhonovNormal` for $\lambda \ge 0$. -/
theorem varProNormalMat_eq_genTikhonovNormal {lam : ℝ} (hlam : 0 ≤ lam)
    (p : EuclideanSpace ℝ (Fin np)) :
    varProNormalMat H PsiHat lam p = Matrix.genTikhonovNormal (H p) (Real.sqrt lam • PsiHat) 1 := by
  rw [Matrix.genTikhonovNormal_def, one_smul, Matrix.transpose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hlam, varProNormalMat_def]

/-- Positive definiteness of `varProNormalMat` under $\lambda > 0$ and trivial joint kernel
$\ker(\mathbf{H}(\mathbf{p})) \cap \ker(\hat{\boldsymbol{\Psi}}) = \{\mathbf{0}\}$. -/
theorem varProNormalMat_posDef_of_jointKernel {lam : ℝ} (hlam : 0 < lam)
    {p : EuclideanSpace ℝ (Fin np)} (hker : Matrix.HasJointTrivialKernel (H p) PsiHat) :
    (varProNormalMat H PsiHat lam p).PosDef := by
  rw [varProNormalMat_eq_genTikhonovNormal H PsiHat hlam.le p]
  refine Matrix.genTikhonovNormal_posDef ?_ one_pos
  intro x hHx hPx; refine hker x hHx ?_
  rw [Matrix.smul_mulVec] at hPx
  exact (smul_eq_zero.mp hPx).resolve_left (Real.sqrt_pos.mpr hlam).ne'

/-- Majorant positive definiteness: when $\varepsilon \ne 0$, $\lambda > 0$, and
$\ker(\mathbf{H}(\mathbf{p})) \cap \ker(\boldsymbol{\Psi}) = \{\mathbf{0}\}$,
`majorantHessian (H p) Ψ eps lam u_k` is positive definite. -/
theorem varProNormalMat_majorant_posDef {Ψ : Matrix (Fin d) (Fin n) ℝ} {eps lam : ℝ}
    (heps : eps ≠ 0) (hlam : 0 < lam) (u_k : EuclideanSpace ℝ (Fin n))
    {p : EuclideanSpace ℝ (Fin np)} (hker : Matrix.HasJointTrivialKernel (H p) Ψ) :
    (majorantHessian (H p) Ψ eps lam u_k).PosDef := by
  rw [← varProNormalMat_eq_majorantHessian H Ψ eps lam u_k p]
  refine varProNormalMat_posDef_of_jointKernel H (majorantWeights Ψ eps u_k * Ψ) hlam ?_
  intro x hHx hPx; refine hker x hHx ?_
  rw [← Matrix.mulVec_mulVec, majorantWeights_def] at hPx
  ext j; have hj := congr_fun hPx j; rw [Matrix.mulVec_diagonal] at hj
  have hw_pos : 0 < ((Ψ *ᵥ u_k.ofLp) j ^ 2 + eps ^ 2) ^ (-(1 / 4 : ℝ)) :=
    Real.rpow_pos_of_pos (by positivity) _
  exact (mul_eq_zero.mp hj).resolve_left hw_pos.ne'

/-- Majorized inner VarPro objective
$\frac{1}{2}\|\mathbf{H}(\mathbf{p})\mathbf{u} - \mathbf{b}\|_2^2 +
\frac{\lambda}{2}\|\hat{\boldsymbol{\Psi}}\mathbf{u}\|_2^2$ (`\eqref{eq:majorized_subproblem}`). -/
def varProInnerObj (lam : ℝ) (p : EuclideanSpace ℝ (Fin np)) (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖(H p).toEuclideanLin u - b‖ ^ 2 + (lam / 2) * ‖PsiHat.toEuclideanLin u‖ ^ 2

theorem varProInnerObj_def (lam : ℝ) (p : EuclideanSpace ℝ (Fin np))
    (u : EuclideanSpace ℝ (Fin n)) :
    varProInnerObj H PsiHat b lam p u =
      (1 / 2 : ℝ) * ‖(H p).toEuclideanLin u - b‖ ^ 2 +
        (lam / 2) * ‖PsiHat.toEuclideanLin u‖ ^ 2 := rfl

@[simp, grind =] theorem varProInnerObj_zero_lam (p : EuclideanSpace ℝ (Fin np))
    (u : EuclideanSpace ℝ (Fin n)) :
    varProInnerObj H PsiHat b 0 p u = dataMisfit H b u p := by
  rw [varProInnerObj_def, zero_div, zero_mul, add_zero, dataMisfit_apply]

/-- Relation between `varProInnerObj` and `quadraticMajorant`. -/
theorem varProInnerObj_add_const_eq_quadraticMajorant (Ψ : Matrix (Fin d) (Fin n) ℝ)
    (eps lam : ℝ) (u_k : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin np))
    (u : EuclideanSpace ℝ (Fin n)) :
    varProInnerObj H (majorantWeights Ψ eps u_k * Ψ) b lam p u +
        majorantConst Ψ eps lam u_k =
      quadraticMajorant (H p) Ψ b eps lam u_k u := by
  rw [varProInnerObj_def, quadraticMajorant_def]

/-- Closed-form VarPro image map
$\mathbf{u}(\mathbf{p}) = \mathbf{M}_\lambda(\mathbf{p})^{-1}\mathbf{H}(\mathbf{p})^\top
\mathbf{b}$ (`\eqref{eq:u_closed_form}`). -/
def varProSol (lam : ℝ) (p : EuclideanSpace ℝ (Fin np)) : EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm
    ((varProNormalMat H PsiHat lam p)⁻¹ *ᵥ ((H p)ᵀ *ᵥ b.ofLp))

theorem varProSol_def (lam : ℝ) (p : EuclideanSpace ℝ (Fin np)) :
    varProSol H PsiHat b lam p = (EuclideanSpace.equiv (Fin n) ℝ).symm
      ((varProNormalMat H PsiHat lam p)⁻¹ *ᵥ ((H p)ᵀ *ᵥ b.ofLp)) := rfl

@[simp, grind =] theorem varProSol_zero_rhs (lam : ℝ) (p : EuclideanSpace ℝ (Fin np)) :
    varProSol H PsiHat 0 lam p = 0 := by simp [varProSol_def]

/-- Identification of `varProSol` with `Matrix.genTikhonovSol` when $\lambda \ge 0$. -/
theorem varProSol_eq_genTikhonovSol {lam : ℝ} (hlam : 0 ≤ lam) (p : EuclideanSpace ℝ (Fin np)) :
    (varProSol H PsiHat b lam p).ofLp =
      Matrix.genTikhonovSol (H p) (Real.sqrt lam • PsiHat) b.ofLp 0 1 := by
  rw [varProSol_def, Matrix.genTikhonovSol_def,
    varProNormalMat_eq_genTikhonovNormal H PsiHat hlam p]
  simp [Matrix.genTikhonovRHS_def]

private lemma varProInnerObj_eq_genTikhonovObj {lam : ℝ} (hlam : 0 ≤ lam)
    (p : EuclideanSpace ℝ (Fin np)) (u : EuclideanSpace ℝ (Fin n)) :
    varProInnerObj H PsiHat b lam p u =
      Matrix.genTikhonovObj (H p) (Real.sqrt lam • PsiHat) b.ofLp 0 1 u.ofLp := by
  rw [varProInnerObj_def, Matrix.genTikhonovObj_def, one_div]
  have h1 : ‖(H p).toEuclideanLin u - b‖ ^ 2 =
      PaperLib.Matrix.vecL2NormSq (H p *ᵥ u.ofLp - b.ofLp) := by
    rw [EuclideanSpace.norm_sq_eq, PaperLib.Matrix.vecL2NormSq_def]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.toLpLin_apply, Real.norm_eq_abs, sq_abs]
  have h2 : lam * ‖PsiHat.toEuclideanLin u‖ ^ 2 =
      PaperLib.Matrix.vecL2NormSq ((Real.sqrt lam • PsiHat) *ᵥ u.ofLp - 0) := by
    rw [sub_zero, Matrix.smul_mulVec, EuclideanSpace.norm_sq_eq,
      PaperLib.Matrix.vecL2NormSq_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp [Matrix.toLpLin_apply, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hlam]
  rw [h1, show lam / 2 * ‖PsiHat.toEuclideanLin u‖ ^ 2 =
    2⁻¹ * (lam * ‖PsiHat.toEuclideanLin u‖ ^ 2) by ring, h2]

/-- When `M_λ(p)` is positive definite, `varProSol H PsiHat b lam p` solves the normal equations
$\mathbf{M}_\lambda(\mathbf{p}) \mathbf{u}(\mathbf{p}) = \mathbf{H}(\mathbf{p})^\top \mathbf{b}$.
-/
theorem varProNormalMat_mulVec_varProSol {lam : ℝ}
    {p : EuclideanSpace ℝ (Fin np)} (hM : (varProNormalMat H PsiHat lam p).PosDef) :
    varProNormalMat H PsiHat lam p *ᵥ (varProSol H PsiHat b lam p).ofLp = (H p)ᵀ *ᵥ b.ofLp := by
  have hdet : IsUnit (varProNormalMat H PsiHat lam p).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit
  change varProNormalMat H PsiHat lam p *ᵥ
      ((varProNormalMat H PsiHat lam p)⁻¹ *ᵥ ((H p)ᵀ *ᵥ b.ofLp)) = _
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Euclidean linear-map form of the VarPro normal equations. -/
theorem varProNormalMat_toEuclideanLin_varProSol {lam : ℝ} {p : EuclideanSpace ℝ (Fin np)}
    (hM : (varProNormalMat H PsiHat lam p).PosDef) :
    (varProNormalMat H PsiHat lam p).toEuclideanLin (varProSol H PsiHat b lam p) =
      (H p)ᵀ.toEuclideanLin b := by
  ext i; exact congr_fun (varProNormalMat_mulVec_varProSol H PsiHat b hM) i

/-- **Unique global optimality of `varProSol` for `\eqref{eq:majorized_subproblem}`**:
when `M_λ(p)` is positive definite and $\lambda \ge 0$, `uStar` minimizes `varProInnerObj` if and
only if `uStar = varProSol H PsiHat b lam p`. -/
theorem isMinOn_varProInnerObj_iff_eq_sol {lam : ℝ} (hlam : 0 ≤ lam)
    {p : EuclideanSpace ℝ (Fin np)} (hM : (varProNormalMat H PsiHat lam p).PosDef)
    (uStar : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (varProInnerObj H PsiHat b lam p) Set.univ uStar ↔
      uStar = varProSol H PsiHat b lam p := by
  have hdet : IsUnit (varProNormalMat H PsiHat lam p).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit
  have hmin : IsMinOn (varProInnerObj H PsiHat b lam p) Set.univ uStar ↔
      IsMinOn (Matrix.genTikhonovObj (H p) (Real.sqrt lam • PsiHat) b.ofLp 0 1) Set.univ
        uStar.ofLp := by
    simp only [isMinOn_univ_iff]; refine ⟨fun h x ↦ ?_, fun h u ↦ ?_⟩
    · have h' := h (WithLp.toLp 2 x)
      rw [varProInnerObj_eq_genTikhonovObj H PsiHat b hlam p (WithLp.toLp 2 x),
        varProInnerObj_eq_genTikhonovObj H PsiHat b hlam p uStar] at h'; exact h'
    · rw [varProInnerObj_eq_genTikhonovObj H PsiHat b hlam p u,
        varProInnerObj_eq_genTikhonovObj H PsiHat b hlam p uStar]; exact h u.ofLp
  rw [hmin, Matrix.isMinOn_genTikhonovObj_iff_normal_eq _ _ b.ofLp 0 zero_le_one uStar.ofLp,
    ← varProNormalMat_eq_genTikhonovNormal H PsiHat hlam p]
  simp only [Matrix.genTikhonovRHS_def, one_smul, Matrix.mulVec_zero, add_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, varProNormalMat_mulVec_varProSol H PsiHat b hM]⟩
  ext i
  have h1 : (varProNormalMat H PsiHat lam p)⁻¹ *ᵥ (varProNormalMat H PsiHat lam p *ᵥ uStar.ofLp) =
      (varProNormalMat H PsiHat lam p)⁻¹ *ᵥ ((H p)ᵀ *ᵥ b.ofLp) := congrArg _ h
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at h1
  exact congr_fun h1 i

/-- Specialization to the majorant weights $\hat{\boldsymbol{\Psi}}^{(k)} =
\mathbf{P}_\varepsilon^{(k)}\boldsymbol{\Psi}$: when $\varepsilon \ne 0$, $\lambda > 0$, and
$\ker(\mathbf{H}(\mathbf{p})) \cap \ker(\boldsymbol{\Psi}) = \{\mathbf{0}\}$,
`varProSol H (majorantWeights Ψ eps u_k * Ψ) b lam p` is the unique global minimizer of
`quadraticMajorant (H p) Ψ b eps lam u_k`. -/
theorem isMinOn_quadraticMajorant_iff_eq_varProSol {Ψ : Matrix (Fin d) (Fin n) ℝ}
    {eps lam : ℝ} (heps : eps ≠ 0) (hlam : 0 < lam) (u_k : EuclideanSpace ℝ (Fin n))
    {p : EuclideanSpace ℝ (Fin np)} (hker : Matrix.HasJointTrivialKernel (H p) Ψ)
    (uStar : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (quadraticMajorant (H p) Ψ b eps lam u_k) Set.univ uStar ↔
      uStar = varProSol H (majorantWeights Ψ eps u_k * Ψ) b lam p := by
  have hM : (varProNormalMat H (majorantWeights Ψ eps u_k * Ψ) lam p).PosDef := by
    rw [varProNormalMat_eq_majorantHessian]
    exact varProNormalMat_majorant_posDef H heps hlam u_k hker
  have hshift : IsMinOn (quadraticMajorant (H p) Ψ b eps lam u_k) Set.univ uStar ↔
      IsMinOn (varProInnerObj H (majorantWeights Ψ eps u_k * Ψ) b lam p) Set.univ uStar := by
    simp only [isMinOn_univ_iff]; refine ⟨fun h u ↦ ?_, fun h u ↦ ?_⟩
    · have hu := h u
      rw [← varProInnerObj_add_const_eq_quadraticMajorant,
        ← varProInnerObj_add_const_eq_quadraticMajorant] at hu; linarith
    · rw [← varProInnerObj_add_const_eq_quadraticMajorant,
        ← varProInnerObj_add_const_eq_quadraticMajorant]; linarith [h u]
  rw [hshift, isMinOn_varProInnerObj_iff_eq_sol H _ b hlam.le hM]

/-- VarPro data residual $\mathbf{r}(\mathbf{p}) = \mathbf{H}(\mathbf{p})\mathbf{u}(\mathbf{p}) -
\mathbf{b}$. -/
def varProResidual (lam : ℝ) (p : EuclideanSpace ℝ (Fin np)) : EuclideanSpace ℝ (Fin m) :=
  (H p).toEuclideanLin (varProSol H PsiHat b lam p) - b

theorem varProResidual_def (lam : ℝ) (p : EuclideanSpace ℝ (Fin np)) :
    varProResidual H PsiHat b lam p = (H p).toEuclideanLin (varProSol H PsiHat b lam p) - b := rfl

/-- VarPro regularization residual $\mathbf{s}(\mathbf{p}) =
\hat{\boldsymbol{\Psi}}\mathbf{u}(\mathbf{p})$. -/
def varProRegResidual (lam : ℝ) (p : EuclideanSpace ℝ (Fin np)) : EuclideanSpace ℝ (Fin d) :=
  PsiHat.toEuclideanLin (varProSol H PsiHat b lam p)

theorem varProRegResidual_def (lam : ℝ) (p : EuclideanSpace ℝ (Fin np)) :
    varProRegResidual H PsiHat b lam p = PsiHat.toEuclideanLin (varProSol H PsiHat b lam p) := rfl

/-- Reduced VarPro objective $f(\mathbf{p}) = \frac{1}{2}\|\mathbf{r}(\mathbf{p})\|_2^2 +
\frac{\lambda}{2}\|\mathbf{s}(\mathbf{p})\|_2^2$. -/
def varProObj (lam : ℝ) (p : EuclideanSpace ℝ (Fin np)) : ℝ :=
  varProInnerObj H PsiHat b lam p (varProSol H PsiHat b lam p)

theorem varProObj_def (lam : ℝ) (p : EuclideanSpace ℝ (Fin np)) :
    varProObj H PsiHat b lam p =
      (1 / 2 : ℝ) * ‖varProResidual H PsiHat b lam p‖ ^ 2 +
        (lam / 2) * ‖varProRegResidual H PsiHat b lam p‖ ^ 2 := rfl

@[simp, grind =] theorem varProObj_zero_lam (p : EuclideanSpace ℝ (Fin np)) :
    varProObj H PsiHat b 0 p = dataMisfit H b (varProSol H PsiHat b 0 p) p := by
  rw [varProObj, varProInnerObj_zero_lam]

/-- Nonnegativity of `varProObj` for $\lambda \ge 0$. -/
theorem varProObj_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (p : EuclideanSpace ℝ (Fin np)) :
    0 ≤ varProObj H PsiHat b lam p := by
  rw [varProObj_def]; positivity

/-- Envelope identity $f(\mathbf{p}) = \inf_{\mathbf{u}} \left(\frac{1}{2}\|\mathbf{H}(\mathbf{p})
\mathbf{u} - \mathbf{b}\|_2^2 + \frac{\lambda}{2}\|\hat{\boldsymbol{\Psi}}\mathbf{u}\|_2^2\right)$
whenever `M_λ(p)` is positive definite and $\lambda \ge 0$. -/
theorem varProObj_eq_iInf {lam : ℝ} (hlam : 0 ≤ lam) {p : EuclideanSpace ℝ (Fin np)}
    (hM : (varProNormalMat H PsiHat lam p).PosDef) :
    varProObj H PsiHat b lam p =
      ⨅ u : EuclideanSpace ℝ (Fin n), varProInnerObj H PsiHat b lam p u :=
  (TauCeti.iInf_eq_of_isMinOn
    ((isMinOn_varProInnerObj_iff_eq_sol H PsiHat b hlam hM _).mpr rfl)).symm

end VarProCore

/-! ### 2. Implicit Differentiation, Sensitivity Equation, and Envelope Gradient -/

section VarProSensitivityAndGradient

open scoped Matrix Matrix.Norms.L2Operator

variable {m n d np : ℕ} (H : EuclideanSpace ℝ (Fin np) → Matrix (Fin m) (Fin n) ℝ)
  (PsiHat : Matrix (Fin d) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))

/-- Linearized parameter perturbation operator $\delta \mathbf{p} \mapsto
(\mathrm{DH}(\delta \mathbf{p}))^\top (\mathbf{H}(\mathbf{p}_0)\mathbf{u}_0 - \mathbf{b}) +
\mathbf{H}(\mathbf{p}_0)^\top (\mathrm{DH}(\delta \mathbf{p})\,\mathbf{u}_0)$ appearing in
the implicit sensitivity equation. -/
def varProStationaryK (lam : ℝ) (p₀ : EuclideanSpace ℝ (Fin np))
    (DH : EuclideanSpace ℝ (Fin np) →L[ℝ] Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin np) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  let u₀ := varProSol H PsiHat b lam p₀
  { toFun := fun dp ↦
      (DH dp)ᵀ.toEuclideanLin ((H p₀).toEuclideanLin u₀ - b) +
        (H p₀)ᵀ.toEuclideanLin ((DH dp).toEuclideanLin u₀)
    map_add' := fun dp₁ dp₂ ↦ by
      simp only [map_add, Matrix.transpose_add, LinearMap.add_apply]; abel
    map_smul' := fun r dp ↦ by
      simp only [map_smul, Matrix.transpose_smul, LinearMap.smul_apply, RingHom.id_apply, smul_add]
    cont := by
      have h1 : Continuous (fun dp ↦ (DH dp)ᵀ.toEuclideanLin ((H p₀).toEuclideanLin u₀ - b)) :=
        (((evalMatrixBilin (m := n) (n := m)).flip ((H p₀).toEuclideanLin u₀ - b)).comp
          ((transposeMatrixCLM m n).comp DH)).continuous
      have h2 : Continuous (fun dp ↦ (H p₀)ᵀ.toEuclideanLin ((DH dp).toEuclideanLin u₀)) :=
        ((H p₀)ᵀ.toEuclideanLin.continuous_of_finiteDimensional).comp
          (((evalMatrixBilin (m := m) (n := n)).flip u₀).comp DH).continuous
      exact h1.add h2 }

@[simp, grind =] theorem varProStationaryK_apply (lam : ℝ) (p₀ : EuclideanSpace ℝ (Fin np))
    (DH : EuclideanSpace ℝ (Fin np) →L[ℝ] Matrix (Fin m) (Fin n) ℝ)
    (dp : EuclideanSpace ℝ (Fin np)) :
    varProStationaryK H PsiHat b lam p₀ DH dp =
      (DH dp)ᵀ.toEuclideanLin ((H p₀).toEuclideanLin (varProSol H PsiHat b lam p₀) - b) +
        (H p₀)ᵀ.toEuclideanLin ((DH dp).toEuclideanLin (varProSol H PsiHat b lam p₀)) := rfl

private lemma varPro_implicit_local_data {lam : ℝ}
    {p₀ : EuclideanSpace ℝ (Fin np)} {DH : EuclideanSpace ℝ (Fin np) →L[ℝ] Matrix (Fin m) (Fin n) ℝ}
    (hH : HasFDerivAt H DH p₀) (hM₀ : (varProNormalMat H PsiHat lam p₀).PosDef) :
    ∃ c > 0, (∀ v : EuclideanSpace ℝ (Fin n),
        c * ‖v‖ ^ 2 ≤ ⟪(varProNormalMat H PsiHat lam p₀).toEuclideanLin v, v⟫_ℝ) ∧
      (∀ᶠ p in 𝓝 p₀, (varProNormalMat H PsiHat lam p).PosDef) ∧
      (∃ C ≥ 0, ∀ᶠ p in 𝓝 p₀, ‖varProSol H PsiHat b lam p - varProSol H PsiHat b lam p₀‖ ≤
        C * ‖p - p₀‖) := by
  obtain ⟨c, hc, hcoer0⟩ := inner_self_pos_of_posDef hM₀
  let M₀ := varProNormalMat H PsiHat lam p₀
  have hcontH : ContinuousAt H p₀ := hH.continuousAt
  have hcontM : ContinuousAt (fun p ↦ varProNormalMat H PsiHat lam p) p₀ := by
    have heq : (fun p ↦ varProNormalMat H PsiHat lam p) =
        fun p ↦ (matrixMulBilin n m n (transposeMatrixCLM m n (H p))) (H p) +
          lam • (PsiHatᵀ * PsiHat) := by
      ext p i j; rfl
    rw [heq]
    have hmul : ContinuousAt (fun p ↦ (matrixMulBilin n m n (transposeMatrixCLM m n (H p))) (H p))
        p₀ :=
      ((matrixMulBilin n m n).continuous.continuousAt.comp
        ((transposeMatrixCLM m n).continuous.continuousAt.comp hcontH)).clm_apply hcontH
    exact hmul.add continuousAt_const
  have hM_near : ∀ᶠ p in 𝓝 p₀, ‖varProNormalMat H PsiHat lam p - M₀‖ ≤ c / 2 := by
    have ht : Tendsto (fun p ↦ ‖varProNormalMat H PsiHat lam p - M₀‖) (𝓝 p₀) (𝓝 0) := by
      convert (hcontM.sub continuousAt_const).norm.tendsto using 2
      simp
    exact (ht.eventually (Iio_mem_nhds (half_pos hc))).mono fun _ hp ↦ hp.le
  have hpos_near : ∀ᶠ p in 𝓝 p₀, (varProNormalMat H PsiHat lam p).PosDef := by
    refine hM_near.mono fun p hp ↦ ?_
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨varProNormalMat_isHermitian H PsiHat lam p, fun x hx ↦ ?_⟩
    let xv : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
    have hxv_ne : xv ≠ 0 :=
      fun h0 ↦ hx (funext fun i ↦ congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) h0)
    have hdiff_le : |⟪(varProNormalMat H PsiHat lam p - M₀).toEuclideanLin xv, xv⟫_ℝ| ≤
        (c / 2) * ‖xv‖ ^ 2 := by
      calc |⟪(varProNormalMat H PsiHat lam p - M₀).toEuclideanLin xv, xv⟫_ℝ|
          ≤ ‖(varProNormalMat H PsiHat lam p - M₀).toEuclideanLin xv‖ * ‖xv‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ (‖varProNormalMat H PsiHat lam p - M₀‖ * ‖xv‖) * ‖xv‖ :=
            mul_le_mul_of_nonneg_right (l2_opNorm_mulVec_toEuclideanLin _ xv) (norm_nonneg _)
        _ ≤ (c / 2) * ‖xv‖ ^ 2 := by
            rw [mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_right hp (sq_nonneg _)
    have hlow : (c / 2) * ‖xv‖ ^ 2 ≤
        ⟪(varProNormalMat H PsiHat lam p).toEuclideanLin xv, xv⟫_ℝ := by
      have h1 := hcoer0 xv
      have h2 := (abs_le.mp hdiff_le).1
      rw [map_sub, LinearMap.sub_apply, inner_sub_left] at h2; linarith
    have hpos_in : 0 < ⟪(varProNormalMat H PsiHat lam p).toEuclideanLin xv, xv⟫_ℝ :=
      lt_of_lt_of_le (mul_pos (half_pos hc) (sq_pos_of_pos (norm_pos_iff.mpr hxv_ne))) hlow
    simpa [xv, star_trivial, dotProduct_comm, Matrix.toLpLin_apply,
      EuclideanSpace.inner_eq_star_dotProduct] using hpos_in
  have hcoer_near : ∀ᶠ p in 𝓝 p₀, ∀ v : EuclideanSpace ℝ (Fin n),
      (c / 2) * ‖v‖ ^ 2 ≤ ⟪(varProNormalMat H PsiHat lam p).toEuclideanLin v, v⟫_ℝ :=
    hM_near.mono fun p hp v ↦ by
      have hdiff_le : |⟪(varProNormalMat H PsiHat lam p - M₀).toEuclideanLin v, v⟫_ℝ| ≤
          (c / 2) * ‖v‖ ^ 2 := by
        calc |⟪(varProNormalMat H PsiHat lam p - M₀).toEuclideanLin v, v⟫_ℝ|
            ≤ ‖(varProNormalMat H PsiHat lam p - M₀).toEuclideanLin v‖ * ‖v‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ (‖varProNormalMat H PsiHat lam p - M₀‖ * ‖v‖) * ‖v‖ :=
              mul_le_mul_of_nonneg_right (l2_opNorm_mulVec_toEuclideanLin _ v) (norm_nonneg _)
          _ ≤ (c / 2) * ‖v‖ ^ 2 := by
              rw [mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_right hp (sq_nonneg _)
      have h1 := hcoer0 v
      have h2 := (abs_le.mp hdiff_le).1
      rw [map_sub, LinearMap.sub_apply, inner_sub_left] at h2; linarith
  obtain ⟨C_H, hCH_bigO⟩ := hH.isBigO_sub.bound
  let CH := max C_H 0
  have hH_lip : ∀ᶠ p in 𝓝 p₀, ‖H p - H p₀‖ ≤ CH * ‖p - p₀‖ :=
    hCH_bigO.mono fun _ hp ↦ hp.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hH_bd : ∀ᶠ p in 𝓝 p₀, ‖H p‖ ≤ ‖H p₀‖ + 1 :=
    (hcontH.norm.tendsto.eventually (Iio_mem_nhds (by linarith : ‖H p₀‖ < ‖H p₀‖ + 1))).mono
      fun _ hp ↦ hp.le
  let u₀ := varProSol H PsiHat b lam p₀
  let K_lip : ℝ := (2 / c) * ((‖H p₀‖ + 1) * CH * ‖u₀‖ + ‖H p₀‖ * CH * ‖u₀‖ + CH * ‖b‖)
  refine ⟨c, hc, hcoer0, hpos_near, K_lip, by positivity, ?_⟩
  filter_upwards [hpos_near, hcoer_near, hH_lip, hH_bd] with p hMp hcoerp hHp hHbd
  have hsol_p : (varProNormalMat H PsiHat lam p).toEuclideanLin (varProSol H PsiHat b lam p) =
      (H p)ᵀ.toEuclideanLin b := varProNormalMat_toEuclideanLin_varProSol H PsiHat b hMp
  have hsol_0 : M₀.toEuclideanLin u₀ = (H p₀)ᵀ.toEuclideanLin b :=
    varProNormalMat_toEuclideanLin_varProSol H PsiHat b hM₀
  have hdiff_eq :
      (varProNormalMat H PsiHat lam p).toEuclideanLin (varProSol H PsiHat b lam p - u₀) =
      ((H p)ᵀ - (H p₀)ᵀ).toEuclideanLin b -
        ((H p)ᵀ * H p - (H p₀)ᵀ * H p₀).toEuclideanLin u₀ := by
    have hMsub : (varProNormalMat H PsiHat lam p - M₀).toEuclideanLin u₀ =
        ((H p)ᵀ * H p - (H p₀)ᵀ * H p₀).toEuclideanLin u₀ := by
      congr 1; simp [varProNormalMat_def, M₀]
    ext i
    have hsub1 := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hsol_p
    have hsub0 := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hsol_0
    have hsubm := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hMsub
    simp only [map_sub, LinearMap.sub_apply, PiLp.sub_apply] at hsubm ⊢
    linarith
  have hMdiff : ‖(H p)ᵀ * H p - (H p₀)ᵀ * H p₀‖ ≤ ((‖H p₀‖ + 1) * CH + ‖H p₀‖ * CH) * ‖p - p₀‖ := by
    have hdecomp : (H p)ᵀ * H p - (H p₀)ᵀ * H p₀ =
        (H p - H p₀)ᵀ * H p + (H p₀)ᵀ * (H p - H p₀) := by
      rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
    rw [hdecomp]
    calc ‖(H p - H p₀)ᵀ * H p + (H p₀)ᵀ * (H p - H p₀)‖
        ≤ ‖(H p - H p₀)ᵀ * H p‖ + ‖(H p₀)ᵀ * (H p - H p₀)‖ := norm_add_le _ _
      _ ≤ ‖(H p - H p₀)ᵀ‖ * ‖H p‖ + ‖(H p₀)ᵀ‖ * ‖H p - H p₀‖ :=
          add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
      _ = ‖H p - H p₀‖ * ‖H p‖ + ‖H p₀‖ * ‖H p - H p₀‖ := by
          rw [l2_opNorm_transpose_eq, l2_opNorm_transpose_eq]
      _ ≤ (CH * ‖p - p₀‖) * (‖H p₀‖ + 1) + ‖H p₀‖ * (CH * ‖p - p₀‖) := by gcongr
      _ = ((‖H p₀‖ + 1) * CH + ‖H p₀‖ * CH) * ‖p - p₀‖ := by ring
  have hterm1 : ‖((H p)ᵀ - (H p₀)ᵀ).toEuclideanLin b‖ ≤ CH * ‖b‖ * ‖p - p₀‖ := by
    calc ‖((H p)ᵀ - (H p₀)ᵀ).toEuclideanLin b‖
        ≤ ‖(H p - H p₀)ᵀ‖ * ‖b‖ := by
          rw [← Matrix.transpose_sub]; exact l2_opNorm_mulVec_toEuclideanLin _ b
      _ = ‖H p - H p₀‖ * ‖b‖ := by rw [l2_opNorm_transpose_eq]
      _ ≤ CH * ‖p - p₀‖ * ‖b‖ := mul_le_mul_of_nonneg_right hHp (norm_nonneg b)
      _ = CH * ‖b‖ * ‖p - p₀‖ := by ring
  have hterm2 : ‖((H p)ᵀ * H p - (H p₀)ᵀ * H p₀).toEuclideanLin u₀‖ ≤
      ((‖H p₀‖ + 1) * CH + ‖H p₀‖ * CH) * ‖u₀‖ * ‖p - p₀‖ := by
    calc ‖((H p)ᵀ * H p - (H p₀)ᵀ * H p₀).toEuclideanLin u₀‖
        ≤ ‖(H p)ᵀ * H p - (H p₀)ᵀ * H p₀‖ * ‖u₀‖ := l2_opNorm_mulVec_toEuclideanLin _ u₀
      _ ≤ (((‖H p₀‖ + 1) * CH + ‖H p₀‖ * CH) * ‖p - p₀‖) * ‖u₀‖ :=
          mul_le_mul_of_nonneg_right hMdiff (norm_nonneg u₀)
      _ = ((‖H p₀‖ + 1) * CH + ‖H p₀‖ * CH) * ‖u₀‖ * ‖p - p₀‖ := by ring
  have hrhs_bd :
      ‖(varProNormalMat H PsiHat lam p).toEuclideanLin (varProSol H PsiHat b lam p - u₀)‖ ≤
      ((‖H p₀‖ + 1) * CH * ‖u₀‖ + ‖H p₀‖ * CH * ‖u₀‖ + CH * ‖b‖) * ‖p - p₀‖ := by
    rw [hdiff_eq]
    calc ‖((H p)ᵀ - (H p₀)ᵀ).toEuclideanLin b -
            ((H p)ᵀ * H p - (H p₀)ᵀ * H p₀).toEuclideanLin u₀‖
        ≤ ‖((H p)ᵀ - (H p₀)ᵀ).toEuclideanLin b‖ +
            ‖((H p)ᵀ * H p - (H p₀)ᵀ * H p₀).toEuclideanLin u₀‖ := norm_sub_le _ _
      _ ≤ CH * ‖b‖ * ‖p - p₀‖ + ((‖H p₀‖ + 1) * CH + ‖H p₀‖ * CH) * ‖u₀‖ * ‖p - p₀‖ :=
          add_le_add hterm1 hterm2
      _ = ((‖H p₀‖ + 1) * CH * ‖u₀‖ + ‖H p₀‖ * CH * ‖u₀‖ + CH * ‖b‖) * ‖p - p₀‖ := by ring
  set dvec := varProSol H PsiHat b lam p - u₀
  by_cases hd0 : dvec = 0
  · rw [hd0, norm_zero]; positivity
  · have hdpos : 0 < ‖dvec‖ := norm_pos_iff.mpr hd0
    have hlow : (c / 2) * ‖dvec‖ ^ 2 ≤
        ⟪(varProNormalMat H PsiHat lam p).toEuclideanLin dvec, dvec⟫_ℝ := hcoerp dvec
    have hcs := real_inner_le_norm ((varProNormalMat H PsiHat lam p).toEuclideanLin dvec) dvec
    have hlin : (c / 2) * ‖dvec‖ ≤ ‖(varProNormalMat H PsiHat lam p).toEuclideanLin dvec‖ :=
      le_of_mul_le_mul_right
        (by linarith [show (c / 2) * ‖dvec‖ * ‖dvec‖ = (c / 2) * ‖dvec‖ ^ 2 by ring]) hdpos
    calc ‖dvec‖ = (2 / c) * ((c / 2) * ‖dvec‖) := by field_simp [hc.ne']
      _ ≤ (2 / c) * ‖(varProNormalMat H PsiHat lam p).toEuclideanLin dvec‖ :=
          mul_le_mul_of_nonneg_left hlin (by positivity)
      _ ≤ (2 / c) * (((‖H p₀‖ + 1) * CH * ‖u₀‖ + ‖H p₀‖ * CH * ‖u₀‖ + CH * ‖b‖) * ‖p - p₀‖) :=
          mul_le_mul_of_nonneg_left hrhs_bd (by positivity)
      _ = K_lip * ‖p - p₀‖ := by dsimp [K_lip]; ring

private lemma hasFDerivAt_varProStationary {lam : ℝ} {p₀ : EuclideanSpace ℝ (Fin np)}
    {DH : EuclideanSpace ℝ (Fin np) →L[ℝ] Matrix (Fin m) (Fin n) ℝ} (hH : HasFDerivAt H DH p₀) :
    HasFDerivAt
      (fun pu : EuclideanSpace ℝ (Fin np) × EuclideanSpace ℝ (Fin n) ↦
        (varProNormalMat H PsiHat lam pu.1).toEuclideanLin pu.2 - (H pu.1)ᵀ.toEuclideanLin b)
      ((varProStationaryK H PsiHat b lam p₀ DH).comp (.fst ℝ _ _) +
        (varProNormalMat H PsiHat lam p₀).toEuclideanLin.toContinuousLinearMap.comp (.snd ℝ _ _))
      (p₀, varProSol H PsiHat b lam p₀) := by
  let u₀ := varProSol H PsiHat b lam p₀
  let fstCLM := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin np)) (EuclideanSpace ℝ (Fin n))
  let sndCLM := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin np)) (EuclideanSpace ℝ (Fin n))
  have hH_fst : HasFDerivAt (fun pu : EuclideanSpace ℝ (Fin np) × EuclideanSpace ℝ (Fin n) ↦ H pu.1)
      (DH.comp fstCLM) (p₀, u₀) := hH.comp (p₀, u₀) fstCLM.hasFDerivAt
  have hE1 : HasFDerivAt
      (fun pu : EuclideanSpace ℝ (Fin np) × EuclideanSpace ℝ (Fin n) ↦
        (evalMatrixBilin (m := m) (n := n)) (H pu.1))
      ((evalMatrixBilin (m := m) (n := n)).comp (DH.comp fstCLM)) (p₀, u₀) :=
    (evalMatrixBilin (m := m) (n := n)).hasFDerivAt.comp (p₀, u₀) hH_fst
  have h1 := (hE1.clm_apply sndCLM.hasFDerivAt).sub_const b
  have hHT_fst : HasFDerivAt
      (fun pu : EuclideanSpace ℝ (Fin np) × EuclideanSpace ℝ (Fin n) ↦
        (evalMatrixBilin (m := n) (n := m)) ((H pu.1)ᵀ))
      ((evalMatrixBilin (m := n) (n := m)).comp ((transposeMatrixCLM m n).comp (DH.comp fstCLM)))
      (p₀, u₀) :=
    (evalMatrixBilin (m := n) (n := m)).hasFDerivAt.comp (p₀, u₀)
      ((transposeMatrixCLM m n).hasFDerivAt.comp (p₀, u₀) hH_fst)
  have hdata := hHT_fst.clm_apply h1
  let P_lin : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    lam • (PsiHatᵀ * PsiHat).toEuclideanLin.toContinuousLinearMap
  have hreg : HasFDerivAt
      (fun pu : EuclideanSpace ℝ (Fin np) × EuclideanSpace ℝ (Fin n) ↦ P_lin pu.2)
      (P_lin.comp sndCLM) (p₀, u₀) := P_lin.hasFDerivAt.comp (p₀, u₀) sndCLM.hasFDerivAt
  have htot := hdata.add hreg
  have hgy_eq : ((fun y : EuclideanSpace ℝ (Fin np) × EuclideanSpace ℝ (Fin n) ↦
      evalMatrixBilin ((H y.1)ᵀ) (evalMatrixBilin (H y.1) (sndCLM y) - b)) +
      fun pu ↦ P_lin pu.2) =
      fun pu ↦
        (varProNormalMat H PsiHat lam pu.1).toEuclideanLin pu.2 - (H pu.1)ᵀ.toEuclideanLin b := by
    ext ⟨p, u⟩ i
    simp only [Pi.add_apply, PiLp.add_apply, PiLp.sub_apply, evalMatrixBilin_apply, P_lin,
      varProNormalMat_def, map_add, map_smul, map_sub, LinearMap.add_apply, LinearMap.smul_apply,
      smul_apply, LinearMap.coe_toContinuousLinearMap', toEuclideanLin_mul_apply_vp, sndCLM,
      ContinuousLinearMap.coe_snd', PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hgy_eq] at htot
  refine htot.congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨dp, du⟩
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.flip_apply, evalMatrixBilin_apply,
    transposeMatrixCLM_apply, P_lin, varProStationaryK_apply, LinearMap.coe_toContinuousLinearMap',
    varProNormalMat_def, map_add, map_smul, toEuclideanLin_mul_apply_vp, fstCLM, sndCLM]
  abel

/-- **Implicit Fréchet differentiability of `varProSol`**: if `H` is differentiable at `p₀` with
derivative `DH` and `M_λ(p₀)` is positive definite, then `varProSol` is differentiable at `p₀`
with derivative `-(Ring.inverse M₀ ∘L K)`. -/
theorem hasFDerivAt_varProSol {lam : ℝ} {p₀ : EuclideanSpace ℝ (Fin np)}
    {DH : EuclideanSpace ℝ (Fin np) →L[ℝ] Matrix (Fin m) (Fin n) ℝ} (hH : HasFDerivAt H DH p₀)
    (hM₀ : (varProNormalMat H PsiHat lam p₀).PosDef) :
    let M₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      (varProNormalMat H PsiHat lam p₀).toEuclideanLin.toContinuousLinearMap
    let K := varProStationaryK H PsiHat b lam p₀ DH
    HasFDerivAt (varProSol H PsiHat b lam) (-((Ring.inverse M₀).comp K)) p₀ := by
  intro M₀ K
  obtain ⟨c, hc, hcoer, hpos_near, hlocLip⟩ := varPro_implicit_local_data H PsiHat b hH hM₀
  have hzero : ∀ᶠ p in 𝓝 p₀,
      (varProNormalMat H PsiHat lam p).toEuclideanLin (varProSol H PsiHat b lam p) -
        (H p)ᵀ.toEuclideanLin b = 0 :=
    hpos_near.mono fun _ hMp ↦
      sub_eq_zero.mpr (varProNormalMat_toEuclideanLin_varProSol H PsiHat b hMp)
  have hgy := hasFDerivAt_varProStationary (lam := lam) H PsiHat b hH
  exact TauCeti.hasFDerivAt_implicit_of_coercive hc hcoer hzero hlocLip hgy

/-- **Exact VarPro sensitivity equation (`\eqref{eq:sensitivity}`)**:
$\mathbf{M}_\lambda(\mathbf{p}_0)\, \mathbf{u}_{p_j} = -\left(\mathbf{H}_{p_j}(\mathbf{p}_0)^\top
\mathbf{r}(\mathbf{p}_0) + \mathbf{H}(\mathbf{p}_0)^\top \mathbf{H}_{p_j}(\mathbf{p}_0)\,
\mathbf{u}(\mathbf{p}_0)\right)$ for each parameter coordinate $j$. -/
theorem sensitivity_eq {lam : ℝ} {p₀ : EuclideanSpace ℝ (Fin np)} (hH : DifferentiableAt ℝ H p₀)
    (hM₀ : (varProNormalMat H PsiHat lam p₀).PosDef) (j : Fin np) :
    (varProNormalMat H PsiHat lam p₀).toEuclideanLin
        (fderiv ℝ (varProSol H PsiHat b lam) p₀ (EuclideanSpace.single j 1)) =
      -((partialForwardOp H p₀ j)ᵀ.toEuclideanLin (varProResidual H PsiHat b lam p₀) +
        (H p₀)ᵀ.toEuclideanLin
          ((partialForwardOp H p₀ j).toEuclideanLin (varProSol H PsiHat b lam p₀))) := by
  have hfd := hasFDerivAt_varProSol H PsiHat b hH.hasFDerivAt hM₀
  dsimp only at hfd
  obtain ⟨c, hc, hcoer⟩ := inner_self_pos_of_posDef hM₀
  let M₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (varProNormalMat H PsiHat lam p₀).toEuclideanLin.toContinuousLinearMap
  have hunit : IsUnit M₀ :=
    ContinuousLinearMap.isUnit_of_coercive M₀ hc (by simpa [M₀] using hcoer)
  have hcancel : ∀ w, M₀ (Ring.inverse M₀ w) = w := fun w ↦ by
    have hmul : M₀ * Ring.inverse M₀ = 1 := Ring.mul_inverse_cancel M₀ hunit
    simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def] using
      DFunLike.congr_fun hmul w
  rw [hfd.fderiv]
  simp only [neg_apply, ContinuousLinearMap.comp_apply, map_neg]
  change -(M₀ (Ring.inverse M₀ (varProStationaryK H PsiHat b lam p₀ (fderiv ℝ H p₀)
    (EuclideanSpace.single j 1)))) = _
  rw [hcancel, varProStationaryK_apply, partialForwardOp_def, varProResidual_def]

/-- **VarPro envelope gradient theorem** (`\label{alg:update_varpro}`, Step 4): when `H` is
differentiable at `p₀` and `M_λ(p₀)` is positive definite, the reduced objective `varProObj`
satisfies $\nabla_{\mathbf{p}} f(\mathbf{p}_0) =
\mathrm{paramMisfitGrad}(\mathbf{H}, \mathbf{b}, \mathbf{u}(\mathbf{p}_0), \mathbf{p}_0)$. -/
theorem hasGradientAt_varProObj {lam : ℝ} {p₀ : EuclideanSpace ℝ (Fin np)}
    (hH : DifferentiableAt ℝ H p₀) (hM₀ : (varProNormalMat H PsiHat lam p₀).PosDef) :
    HasGradientAt (varProObj H PsiHat b lam)
      (paramMisfitGrad H b (varProSol H PsiHat b lam p₀) p₀) p₀ := by
  obtain ⟨c, hc, hcoer, hpos_near, hlocLip⟩ :=
    varPro_implicit_local_data H PsiHat b hH.hasFDerivAt hM₀
  let u₀ := varProSol H PsiHat b lam p₀
  let fstCLM := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin np)) (EuclideanSpace ℝ (Fin n))
  let sndCLM := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin np)) (EuclideanSpace ℝ (Fin n))
  let M₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (varProNormalMat H PsiHat lam p₀).toEuclideanLin.toContinuousLinearMap
  have hM₀_adj : M₀.adjoint = M₀ := by
    apply ContinuousLinearMap.ext; intro v; apply ext_inner_right ℝ; intro w
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪v, (varProNormalMat H PsiHat lam p₀).toEuclideanLin w⟫_ℝ =
      ⟪(varProNormalMat H PsiHat lam p₀).toEuclideanLin v, w⟫_ℝ
    rw [inner_toEuclideanLin_left_vp, varProNormalMat_transpose]
  have hzero : ∀ᶠ p in 𝓝 p₀,
      (varProNormalMat H PsiHat lam p).toEuclideanLin (varProSol H PsiHat b lam p) -
        (H p)ᵀ.toEuclideanLin b = 0 :=
    hpos_near.mono fun _ hMp ↦
      sub_eq_zero.mpr (varProNormalMat_toEuclideanLin_varProSol H PsiHat b hMp)
  have hgy := hasFDerivAt_varProStationary (lam := lam) H PsiHat b hH.hasFDerivAt
  let f : EuclideanSpace ℝ (Fin np) × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun pu ↦ varProInnerObj H PsiHat b lam pu.1 pu.2
  have hE1 : HasFDerivAt
      (fun pu : EuclideanSpace ℝ (Fin np) × EuclideanSpace ℝ (Fin n) ↦
        (evalMatrixBilin (m := m) (n := n)) (H pu.1))
      ((evalMatrixBilin (m := m) (n := n)).comp ((fderiv ℝ H p₀).comp fstCLM)) (p₀, u₀) :=
    (evalMatrixBilin (m := m) (n := n)).hasFDerivAt.comp (p₀, u₀)
      (hH.hasFDerivAt.comp (p₀, u₀) fstCLM.hasFDerivAt)
  have hres := (hE1.clm_apply sndCLM.hasFDerivAt).sub_const b
  have hf1 := (hres.norm_sq).const_mul (1 / 2 : ℝ)
  have hf2 :=
    ((PsiHat.toEuclideanLin.toContinuousLinearMap.comp sndCLM).hasFDerivAt
      (x := (p₀, u₀))).norm_sq.const_mul (lam / 2)
  let gx_f := paramMisfitGrad H b u₀ p₀
  let gy_f : EuclideanSpace ℝ (Fin n) := 0
  have hgx_ip : ∀ dp, ⟪gx_f, dp⟫_ℝ =
      ⟪(H p₀).toEuclideanLin u₀ - b, (fderiv ℝ H p₀ dp).toEuclideanLin u₀⟫_ℝ := fun dp ↦ by
    rw [real_inner_comm]
    have hdp : fderiv ℝ H p₀ dp = ∑ j : Fin np, dp j • partialForwardOp H p₀ j := by
      conv_lhs => rw [euclideanSpace_eq_sum_single_vp dp, map_sum]
      simp only [map_smul, partialForwardOp_def]
    rw [hdp, show (∑ j : Fin np, dp j • partialForwardOp H p₀ j).toEuclideanLin u₀ =
        ∑ j : Fin np, dp j • (partialForwardOp H p₀ j).toEuclideanLin u₀ by
      ext r; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum],
      inner_sum]
    rw [show ⟪dp, gx_f⟫_ℝ = ∑ j : Fin np, dp j * gx_f j from by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_right, paramMisfitGrad_apply_eq_inner, real_inner_comm]
  have hf_tot : HasFDerivAt f
      ((innerSL ℝ gx_f).comp fstCLM + (innerSL ℝ gy_f).comp sndCLM) (p₀, u₀) := by
    refine (hf1.add hf2).congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨dp, du⟩
    have hgrad_u := varProNormalMat_toEuclideanLin_varProSol H PsiHat b hM₀
    have hdu : ⟪(H p₀).toEuclideanLin u₀ - b, (H p₀).toEuclideanLin du⟫_ℝ +
        lam * ⟪PsiHat.toEuclideanLin u₀, PsiHat.toEuclideanLin du⟫_ℝ = 0 := by
      rw [real_inner_comm ((H p₀).toEuclideanLin du) _, inner_toEuclideanLin_left_vp (H p₀),
        real_inner_comm (PsiHat.toEuclideanLin du) _, inner_toEuclideanLin_left_vp PsiHat,
        ← real_inner_smul_right, ← inner_add_right]
      have hM_eq2 : (H p₀)ᵀ.toEuclideanLin ((H p₀).toEuclideanLin u₀) +
          lam • PsiHatᵀ.toEuclideanLin (PsiHat.toEuclideanLin u₀) -
            (H p₀)ᵀ.toEuclideanLin b = 0 := by
        have hM_split : (varProNormalMat H PsiHat lam p₀).toEuclideanLin u₀ =
            (H p₀)ᵀ.toEuclideanLin ((H p₀).toEuclideanLin u₀) +
              lam • PsiHatᵀ.toEuclideanLin (PsiHat.toEuclideanLin u₀) := by
          rw [varProNormalMat_def, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
            toEuclideanLin_mul_apply_vp, toEuclideanLin_mul_apply_vp]
        rw [← hM_split, hgrad_u, sub_self]
      have hM_eq : (H p₀)ᵀ.toEuclideanLin ((H p₀).toEuclideanLin u₀ - b) +
          lam • PsiHatᵀ.toEuclideanLin (PsiHat.toEuclideanLin u₀) = 0 := by
        rw [map_sub]; rw [← hM_eq2]; abel
      rw [hM_eq, inner_zero_right]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.flip_apply,
      evalMatrixBilin_apply, LinearMap.coe_toContinuousLinearMap', innerSL_apply_apply,
      nsmul_eq_mul, smul_eq_mul, gy_f, inner_zero_left, add_zero, fstCLM, sndCLM]
    rw [hgx_ip dp, inner_add_right]
    linarith
  have hcomp := TauCeti.hasGradientAt_comp_implicit_of_coercive_selfAdjoint hc hcoer hM₀_adj
    hzero hlocLip hgy hf_tot
  have hfun : (fun x ↦ f (x, varProSol H PsiHat b lam x)) = varProObj H PsiHat b lam := rfl
  have hgx_eq : gx_f - (varProStationaryK H PsiHat b lam p₀ (fderiv ℝ H p₀)).adjoint
      (Ring.inverse M₀ gy_f) = paramMisfitGrad H b (varProSol H PsiHat b lam p₀) p₀ := by
    simp [gy_f, gx_f, u₀]
  rwa [hfun, hgx_eq] at hcomp

end VarProSensitivityAndGradient

/-! ### 3. VarPro Gauss–Newton System (`\eqref{eq:GN_system}`) and Subspace VarPro
(`alg:update_varpro`) -/

section VarProGaussNewtonAndSubspace

open scoped Matrix Matrix.Norms.L2Operator

variable {m n d np : ℕ} (H : EuclideanSpace ℝ (Fin np) → Matrix (Fin m) (Fin n) ℝ)
  (PsiHat : Matrix (Fin d) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))

/-- VarPro residual Jacobian $\mathbf{J}_{\mathbf{r}}(\mathbf{p})$ whose $j$-th column is
$\mathbf{H}_{p_j}(\mathbf{p})\mathbf{u}(\mathbf{p}) + \mathbf{H}(\mathbf{p})\mathbf{u}_{p_j}$.
-/
def varProResidualJacobian (lam : ℝ) (p : EuclideanSpace ℝ (Fin np)) : Matrix (Fin m) (Fin np) ℝ :=
  Matrix.of fun r j ↦
    ((partialForwardOp H p j *ᵥ (varProSol H PsiHat b lam p).ofLp) r +
      (H p *ᵥ (fderiv ℝ (varProSol H PsiHat b lam) p (EuclideanSpace.single j 1)).ofLp) r)

theorem varProResidualJacobian_def (lam : ℝ) (p : EuclideanSpace ℝ (Fin np)) :
    varProResidualJacobian H PsiHat b lam p = Matrix.of fun r j ↦
      ((partialForwardOp H p j *ᵥ (varProSol H PsiHat b lam p).ofLp) r +
        (H p *ᵥ (fderiv ℝ (varProSol H PsiHat b lam) p (EuclideanSpace.single j 1)).ofLp) r) := rfl

@[simp, grind =] theorem varProResidualJacobian_apply (lam : ℝ) (p : EuclideanSpace ℝ (Fin np))
    (r : Fin m) (j : Fin np) :
    varProResidualJacobian H PsiHat b lam p r j =
      ((partialForwardOp H p j *ᵥ (varProSol H PsiHat b lam p).ofLp) r +
        (H p *ᵥ (fderiv ℝ (varProSol H PsiHat b lam) p (EuclideanSpace.single j 1)).ofLp) r) := rfl

/-- VarPro regularization Jacobian $\mathbf{J}_{\mathbf{s}}(\mathbf{p})$ whose $j$-th column is
$\hat{\boldsymbol{\Psi}}\mathbf{u}_{p_j}$. -/
def varProRegJacobian (lam : ℝ) (p : EuclideanSpace ℝ (Fin np)) : Matrix (Fin d) (Fin np) ℝ :=
  Matrix.of fun r j ↦
    (PsiHat *ᵥ (fderiv ℝ (varProSol H PsiHat b lam) p (EuclideanSpace.single j 1)).ofLp) r

theorem varProRegJacobian_def (lam : ℝ) (p : EuclideanSpace ℝ (Fin np)) :
    varProRegJacobian H PsiHat b lam p = Matrix.of fun r j ↦
      (PsiHat *ᵥ (fderiv ℝ (varProSol H PsiHat b lam) p (EuclideanSpace.single j 1)).ofLp) r := rfl

@[simp, grind =] theorem varProRegJacobian_apply (lam : ℝ) (p : EuclideanSpace ℝ (Fin np))
    (r : Fin d) (j : Fin np) :
    varProRegJacobian H PsiHat b lam p r j =
      (PsiHat *ᵥ (fderiv ℝ (varProSol H PsiHat b lam) p (EuclideanSpace.single j 1)).ofLp) r := rfl

/-- VarPro Gauss–Newton matrix $\mathbf{J}_{\mathbf{r}}^\top \mathbf{J}_{\mathbf{r}} +
\lambda \mathbf{J}_{\mathbf{s}}^\top \mathbf{J}_{\mathbf{s}} + \mu \mathbf{I}$
(`\eqref{eq:GN_system}`, with $\mu = 0$ giving the undamped system). -/
def varProGaussNewtonMat (lam : ℝ) (p : EuclideanSpace ℝ (Fin np)) (mu : ℝ) :
    Matrix (Fin np) (Fin np) ℝ :=
  let Jr := varProResidualJacobian H PsiHat b lam p
  let Js := varProRegJacobian H PsiHat b lam p
  Jrᵀ * Jr + lam • (Jsᵀ * Js) + mu • 1

theorem varProGaussNewtonMat_def (lam : ℝ) (p : EuclideanSpace ℝ (Fin np)) (mu : ℝ) :
    varProGaussNewtonMat H PsiHat b lam p mu =
      (varProResidualJacobian H PsiHat b lam p)ᵀ * varProResidualJacobian H PsiHat b lam p +
        lam • ((varProRegJacobian H PsiHat b lam p)ᵀ * varProRegJacobian H PsiHat b lam p) +
        mu • 1 := rfl

/-- Symmetry (`IsHermitian`) of `varProGaussNewtonMat`. -/
theorem varProGaussNewtonMat_isHermitian (lam : ℝ) (p : EuclideanSpace ℝ (Fin np)) (mu : ℝ) :
    (varProGaussNewtonMat H PsiHat b lam p mu).IsHermitian :=
  ((Matrix.posSemidef_transpose_mul_self _).isHermitian.add
    ((Matrix.posSemidef_transpose_mul_self _).isHermitian.smul (IsSelfAdjoint.all lam))).add
    (Matrix.isHermitian_one.smul (IsSelfAdjoint.all mu))

/-- Positive semidefiniteness of `varProGaussNewtonMat` for $\lambda \ge 0$ and $\mu \ge 0$. -/
theorem varProGaussNewtonMat_posSemidef {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (p : EuclideanSpace ℝ (Fin np)) : (varProGaussNewtonMat H PsiHat b lam p mu).PosSemidef :=
  ((Matrix.posSemidef_transpose_mul_self _).add
    ((Matrix.posSemidef_transpose_mul_self _).smul hlam)).add
    (Matrix.PosSemidef.one.smul hmu)

/-- Positive definiteness of damped `varProGaussNewtonMat` for $\lambda \ge 0$ and $\mu > 0$. -/
theorem varProGaussNewtonMat_posDef {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu)
    (p : EuclideanSpace ℝ (Fin np)) : (varProGaussNewtonMat H PsiHat b lam p mu).PosDef :=
  Matrix.PosDef.posSemidef_add
    ((Matrix.posSemidef_transpose_mul_self _).add
      ((Matrix.posSemidef_transpose_mul_self _).smul hlam))
    (Matrix.PosDef.one.smul hmu)

/-- Two-sided Loewner conditioning of `varProGaussNewtonMat` for $\lambda \ge 0$ and $\mu \ge 0$. -/
theorem varProGaussNewtonMat_loewner {lam mu : ℝ} (hlam : 0 ≤ lam)
    (p : EuclideanSpace ℝ (Fin np)) :
    let Jr := varProResidualJacobian H PsiHat b lam p
    let Js := varProRegJacobian H PsiHat b lam p
    mu • (1 : Matrix (Fin np) (Fin np) ℝ) ≤ varProGaussNewtonMat H PsiHat b lam p mu ∧
      varProGaussNewtonMat H PsiHat b lam p mu ≤
        (‖Jr‖ ^ 2 + lam * ‖Js‖ ^ 2 + mu) • (1 : Matrix (Fin np) (Fin np) ℝ) := by
  intro Jr Js
  refine ⟨?_, ?_⟩
  · rw [Matrix.le_iff, varProGaussNewtonMat_def, add_sub_cancel_right]
    exact (Matrix.posSemidef_transpose_mul_self _).add
      ((Matrix.posSemidef_transpose_mul_self _).smul hlam)
  · rw [Matrix.le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      ((Matrix.isHermitian_one.smul (IsSelfAdjoint.all _)).sub
        (varProGaussNewtonMat_isHermitian H PsiHat b lam p mu)) fun x ↦ ?_
    let xe : EuclideanSpace ℝ (Fin np) := (EuclideanSpace.equiv (Fin np) ℝ).symm x
    have hJr : star x ⬝ᵥ (Jrᵀ * Jr) *ᵥ x = ‖Jr.toEuclideanLin xe‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, star_trivial, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]; simp [dotProduct, sq, xe]
    have hJs : star x ⬝ᵥ (Jsᵀ * Js) *ᵥ x = ‖Js.toEuclideanLin xe‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, star_trivial, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]; simp [dotProduct, sq, xe]
    have hI : star x ⬝ᵥ ((1 : Matrix (Fin np) (Fin np) ℝ) *ᵥ x) = ‖xe‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, star_trivial, Matrix.one_mulVec]
      simp [dotProduct, sq, xe]
    have hJr_le : ‖Jr.toEuclideanLin xe‖ ^ 2 ≤ ‖Jr‖ ^ 2 * ‖xe‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_mulVec_toEuclideanLin Jr xe) 2).trans_eq
        (mul_pow _ _ _)
    have hJs_le : ‖Js.toEuclideanLin xe‖ ^ 2 ≤ ‖Js‖ ^ 2 * ‖xe‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_mulVec_toEuclideanLin Js xe) 2).trans_eq
        (mul_pow _ _ _)
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hI,
      varProGaussNewtonMat_def, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add,
      dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul, hJr, hJs, hI]
    nlinarith [mul_le_mul_of_nonneg_left hJs_le hlam]

/-- VarPro Gauss–Newton direction solving
$\mathbf{J}_{\mathrm{GN}}(\mathbf{p}) \Delta\mathbf{p} = -(\mathbf{J}_{\mathbf{r}}^\top
\mathbf{r} + \lambda \mathbf{J}_{\mathbf{s}}^\top \mathbf{s})$ (`\eqref{eq:GN_system}`). -/
def varProGaussNewtonDir (lam : ℝ) (p : EuclideanSpace ℝ (Fin np)) (mu : ℝ) :
    EuclideanSpace ℝ (Fin np) :=
  let rhs : EuclideanSpace ℝ (Fin np) :=
    (EuclideanSpace.equiv (Fin np) ℝ).symm
      ((varProResidualJacobian H PsiHat b lam p)ᵀ *ᵥ (varProResidual H PsiHat b lam p).ofLp +
        lam • ((varProRegJacobian H PsiHat b lam p)ᵀ *ᵥ
          (varProRegResidual H PsiHat b lam p).ofLp))
  gaussNewtonDir (varProGaussNewtonMat H PsiHat b lam p mu) rhs

theorem varProGaussNewtonDir_def (lam : ℝ) (p : EuclideanSpace ℝ (Fin np)) (mu : ℝ) :
    varProGaussNewtonDir H PsiHat b lam p mu =
      gaussNewtonDir (varProGaussNewtonMat H PsiHat b lam p mu)
        ((EuclideanSpace.equiv (Fin np) ℝ).symm
          ((varProResidualJacobian H PsiHat b lam p)ᵀ *ᵥ (varProResidual H PsiHat b lam p).ofLp +
            lam • ((varProRegJacobian H PsiHat b lam p)ᵀ *ᵥ
              (varProRegResidual H PsiHat b lam p).ofLp))) := rfl

/-- Exact identification of the VarPro Gauss–Newton right-hand side
$\mathbf{J}_{\mathbf{r}}^\top \mathbf{r} + \lambda \mathbf{J}_{\mathbf{s}}^\top \mathbf{s}$ with
the parameter misfit gradient `paramMisfitGrad H b (varProSol H PsiHat b lam p) p`. -/
theorem varProGaussNewtonRHS_eq_paramMisfitGrad {lam : ℝ} {p : EuclideanSpace ℝ (Fin np)}
    (hM : (varProNormalMat H PsiHat lam p).PosDef) :
    (varProResidualJacobian H PsiHat b lam p)ᵀ *ᵥ (varProResidual H PsiHat b lam p).ofLp +
        lam • ((varProRegJacobian H PsiHat b lam p)ᵀ *ᵥ
          (varProRegResidual H PsiHat b lam p).ofLp) =
      (paramMisfitGrad H b (varProSol H PsiHat b lam p) p).ofLp := by
  let u := varProSol H PsiHat b lam p
  let r := varProResidual H PsiHat b lam p
  let s := varProRegResidual H PsiHat b lam p
  let du : Fin np → EuclideanSpace ℝ (Fin n) :=
    fun j ↦ fderiv ℝ (varProSol H PsiHat b lam) p (EuclideanSpace.single j 1)
  have hnorm_u : (H p)ᵀ.toEuclideanLin r + lam • PsiHatᵀ.toEuclideanLin s = 0 := by
    have hsol := varProNormalMat_toEuclideanLin_varProSol H PsiHat b hM
    rw [varProNormalMat_def, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      toEuclideanLin_mul_apply_vp, toEuclideanLin_mul_apply_vp] at hsol
    rw [show r = (H p).toEuclideanLin u - b from rfl, show s = PsiHat.toEuclideanLin u from rfl,
      map_sub]
    rw [← hsol]; abel
  ext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, varProResidualJacobian_apply, varProRegJacobian_apply,
    paramMisfitGrad_apply_eq_inner]
  have h1 : (∑ i : Fin m, ((partialForwardOp H p j *ᵥ u.ofLp) i +
      (H p *ᵥ (du j).ofLp) i) * r.ofLp i) =
      ⟪(partialForwardOp H p j).toEuclideanLin u, r⟫_ℝ +
        ⟪(H p).toEuclideanLin (du j), r⟫_ℝ := by
    simp_rw [add_mul, Finset.sum_add_distrib]
    congr 1 <;> [change ∑ i, _ = _; change ∑ i, _ = _] <;>
      simp [PiLp.inner_apply, Matrix.toLpLin_apply, mul_comm]
  have h2 : lam * ∑ k : Fin d, (PsiHat *ᵥ (du j).ofLp) k * s.ofLp k =
      lam * ⟪PsiHat.toEuclideanLin (du j), s⟫_ℝ := by
    congr 1; simp [PiLp.inner_apply, Matrix.toLpLin_apply, mul_comm]
  have hdu0 :
      ⟪(H p).toEuclideanLin (du j), r⟫_ℝ + lam * ⟪PsiHat.toEuclideanLin (du j), s⟫_ℝ = 0 := by
    rw [inner_toEuclideanLin_left_vp (H p), inner_toEuclideanLin_left_vp PsiHat,
      ← real_inner_smul_right, ← inner_add_right, hnorm_u, inner_zero_right]
  change (∑ i : Fin m, ((partialForwardOp H p j *ᵥ u.ofLp) i +
      (H p *ᵥ (du j).ofLp) i) * r.ofLp i) +
      lam * ∑ k : Fin d, (PsiHat *ᵥ (du j).ofLp) k * s.ofLp k =
      ⟪(partialForwardOp H p j).toEuclideanLin u, r⟫_ℝ
  linarith

/-- Armijo line-search descent for `varProObj` using damped `varProGaussNewtonDir`
(or `gaussNewtonDir` on any conditioned matrix $J$ satisfying $\mu I \preceq J \preceq
\gamma_{\max} I$). -/
theorem varProObj_armijo_descent {lam mu gammaMax alphaBar beta c1 : ℝ}
    {p : EuclideanSpace ℝ (Fin np)} (hH : DifferentiableAt ℝ H p)
    (hM : (varProNormalMat H PsiHat lam p).PosDef) (hlam : 0 ≤ lam) (hmu : 0 < mu)
    (hmuMax : mu ≤ gammaMax)
    (hHi : varProGaussNewtonMat H PsiHat b lam p mu ≤
      gammaMax • (1 : Matrix (Fin np) (Fin np) ℝ))
    (hAlpha : 0 < alphaBar) (hBeta0 : 0 < beta) (hBeta1 : beta < 1)
    (hc1_0 : 0 ≤ c1) (hc1_1 : c1 < 1) :
    let g := paramMisfitGrad H b (varProSol H PsiHat b lam p) p
    let J := varProGaussNewtonMat H PsiHat b lam p mu
    let d := varProGaussNewtonDir H PsiHat b lam p mu
    let alpha := armijoStepParam (varProObj H PsiHat b lam) p d alphaBar beta c1 g
    d = gaussNewtonDir J g ∧ 0 < alpha ∧ alpha ≤ alphaBar ∧
      varProObj H PsiHat b lam (p + alpha • d) ≤
        varProObj H PsiHat b lam p - (c1 * alpha / gammaMax) * ‖g‖ ^ 2 := by
  intro g J d alpha
  have hd_eq : d = gaussNewtonDir J g := by
    dsimp only [d, varProGaussNewtonDir]
    rw [varProGaussNewtonRHS_eq_paramMisfitGrad H PsiHat b hM]; rfl
  have hLo : mu • (1 : Matrix (Fin np) (Fin np) ℝ) ≤ J :=
    (varProGaussNewtonMat_loewner H PsiHat b hlam p).1
  have hdesc : ⟪g, d⟫_ℝ < 0 ∨ d = 0 := by
    rw [hd_eq]; by_cases hg : g = 0
    · exact Or.inr (by simp [hg])
    · exact Or.inl (inner_grad_gaussNewtonDir_lt_zero hmu hmuMax hLo hHi hg)
  obtain ⟨hAlpha_pos, hAlpha_le, harm⟩ :=
    armijoStepParam_spec (hasGradientAt_varProObj H PsiHat b hH hM) hAlpha hBeta0 hBeta1 hc1_1 hdesc
  have hgd : ⟪g, d⟫_ℝ ≤ -(gammaMax⁻¹) * ‖g‖ ^ 2 := by
    rw [hd_eq]; exact inner_grad_gaussNewtonDir_le hmu hmuMax hLo hHi g
  have hstep : c1 * alpha * ⟪g, d⟫_ℝ ≤ -(c1 * alpha / gammaMax) * ‖g‖ ^ 2 := by
    calc c1 * alpha * ⟪g, d⟫_ℝ
        ≤ c1 * alpha * (-(gammaMax⁻¹) * ‖g‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hgd (mul_nonneg hc1_0 hAlpha_pos.le)
      _ = -(c1 * alpha / gammaMax) * ‖g‖ ^ 2 := by rw [div_eq_mul_inv]; ring
  exact ⟨hd_eq, hAlpha_pos, hAlpha_le, by linarith⟩

/-! #### Subspace Variable Projection (`alg:update_varpro`) -/

/-- Reduced forward operator $\hat{\mathbf{A}}(\mathbf{p}) = \mathbf{H}(\mathbf{p})\mathbf{V}$. -/
def subspaceForwardOp {l : ℕ} (V : Matrix (Fin n) (Fin l) ℝ) (p : EuclideanSpace ℝ (Fin np)) :
    Matrix (Fin m) (Fin l) ℝ :=
  H p * V

theorem subspaceForwardOp_def {l : ℕ} (V : Matrix (Fin n) (Fin l) ℝ)
    (p : EuclideanSpace ℝ (Fin np)) : subspaceForwardOp H V p = H p * V := rfl

/-- Reduced regularization operator $\hat{\mathbf{B}} = \hat{\boldsymbol{\Psi}}\mathbf{V}$. -/
def subspaceRegMat {l : ℕ} (V : Matrix (Fin n) (Fin l) ℝ) : Matrix (Fin d) (Fin l) ℝ :=
  PsiHat * V

theorem subspaceRegMat_def {l : ℕ} (V : Matrix (Fin n) (Fin l) ℝ) :
    subspaceRegMat PsiHat V = PsiHat * V := rfl

/-- Subspace VarPro coordinate vector $\mathbf{y}(\mathbf{p}) \in \mathbb{R}^\ell$
(`alg:update_varpro`, Step 3). -/
def subspaceVarProCoords {l : ℕ} (V : Matrix (Fin n) (Fin l) ℝ) (lam : ℝ)
    (p : EuclideanSpace ℝ (Fin np)) : EuclideanSpace ℝ (Fin l) :=
  varProSol (subspaceForwardOp H V) (subspaceRegMat PsiHat V) b lam p

theorem subspaceVarProCoords_def {l : ℕ} (V : Matrix (Fin n) (Fin l) ℝ) (lam : ℝ)
    (p : EuclideanSpace ℝ (Fin np)) :
    subspaceVarProCoords H PsiHat b V lam p =
      varProSol (subspaceForwardOp H V) (subspaceRegMat PsiHat V) b lam p := rfl

/-- Subspace VarPro reconstructed image $\hat{\mathbf{u}}(\mathbf{p}) =
\mathbf{V}\mathbf{y}(\mathbf{p}) \in \mathrm{colSubspace}(\mathbf{V})$. -/
def subspaceVarProImage {l : ℕ} (V : Matrix (Fin n) (Fin l) ℝ) (lam : ℝ)
    (p : EuclideanSpace ℝ (Fin np)) : EuclideanSpace ℝ (Fin n) :=
  V.toEuclideanLin (subspaceVarProCoords H PsiHat b V lam p)

theorem subspaceVarProImage_def {l : ℕ} (V : Matrix (Fin n) (Fin l) ℝ) (lam : ℝ)
    (p : EuclideanSpace ℝ (Fin np)) :
    subspaceVarProImage H PsiHat b V lam p =
      V.toEuclideanLin (subspaceVarProCoords H PsiHat b V lam p) := rfl

/-- Every subspace VarPro image $\hat{\mathbf{u}}(\mathbf{p})$ belongs to `colSubspace V`. -/
theorem subspaceVarProImage_mem_colSubspace {l : ℕ} (V : Matrix (Fin n) (Fin l) ℝ) (lam : ℝ)
    (p : EuclideanSpace ℝ (Fin np)) : subspaceVarProImage H PsiHat b V lam p ∈ colSubspace V :=
  toEuclideanLin_mem_colSubspace V _

/-- Galerkin compression identity for the subspace VarPro normal matrix:
`varProNormalMat (subspaceForwardOp H V) (subspaceRegMat PsiHat V) lam p = Vᵀ * M_λ(p) * V`. -/
theorem varProNormalMat_subspace_eq {l : ℕ} (V : Matrix (Fin n) (Fin l) ℝ) (lam : ℝ)
    (p : EuclideanSpace ℝ (Fin np)) :
    varProNormalMat (subspaceForwardOp H V) (subspaceRegMat PsiHat V) lam p =
      Vᵀ * varProNormalMat H PsiHat lam p * V := by
  rw [varProNormalMat_def, subspaceForwardOp_def, subspaceRegMat_def, varProNormalMat_def,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]

/-- Positive definiteness of the subspace VarPro normal matrix whenever `V.IsOrthonormalCols` and
`varProNormalMat H PsiHat lam p` is positive definite. -/
theorem varProNormalMat_subspace_posDef {l : ℕ} {V : Matrix (Fin n) (Fin l) ℝ}
    (hV : V.IsOrthonormalCols) {lam : ℝ} {p : EuclideanSpace ℝ (Fin np)}
    (hM : (varProNormalMat H PsiHat lam p).PosDef) :
    (varProNormalMat (subspaceForwardOp H V) (subspaceRegMat PsiHat V) lam p).PosDef := by
  rw [varProNormalMat_subspace_eq, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun z hz ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, varProNormalMat_transpose, Matrix.mul_assoc]
  · let zv : EuclideanSpace ℝ (Fin l) := WithLp.toLp 2 z
    have hzv : zv ≠ 0 :=
      fun h0 ↦ hz (funext fun i ↦ congr_arg (fun v : EuclideanSpace ℝ (Fin l) ↦ v i) h0)
    have hVz : (V.toEuclideanLin zv).ofLp ≠ 0 := fun h0 ↦
      hzv (isOrthonormalCols_injective_toEuclideanLin hV (by
        rw [map_zero]; ext i; exact congr_fun h0 i))
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 hVz
    have hmul : star z ⬝ᵥ (Vᵀ * varProNormalMat H PsiHat lam p * V) *ᵥ z =
        star (V *ᵥ z) ⬝ᵥ varProNormalMat H PsiHat lam p *ᵥ (V *ᵥ z) := by
      simp only [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose, Matrix.mul_assoc]
    rw [hmul]; simpa [zv, Matrix.toLpLin_apply] using hpos

/-- Equivalence between `subspaceVarProCoords` and the QR-reduced stacked least-squares problem
(`alg:update_varpro`, Step 3). -/
theorem isMinOn_subspaceVarProCoords_iff_isLeastSquaresSol {rA rPsi l : ℕ}
    {V : Matrix (Fin n) (Fin l) ℝ} {Q_A : Matrix (Fin m) (Fin rA) ℝ}
    {R_A : Matrix (Fin rA) (Fin l) ℝ} {Q_Psi : Matrix (Fin d) (Fin rPsi) ℝ}
    {R_Psi : Matrix (Fin rPsi) (Fin l) ℝ} {lam : ℝ} {p : EuclideanSpace ℝ (Fin np)}
    (hQ_A : Q_A.IsOrthonormalCols) (hQR_A : H p * V = Q_A * R_A)
    (hQ_Psi : Q_Psi.IsOrthonormalCols) (hQR_Psi : PsiHat * V = Q_Psi * R_Psi)
    (hlam : 0 ≤ lam) (hM_sub :
      (varProNormalMat (subspaceForwardOp H V) (subspaceRegMat PsiHat V) lam p).PosDef)
    (y : EuclideanSpace ℝ (Fin l)) :
    (reducedStackedMatrix R_A R_Psi lam).IsLeastSquaresSol (reducedStackedRhs Q_A b) y ↔
      y = subspaceVarProCoords H PsiHat b V lam p := by
  rw [isLeastSquaresSol_reducedStacked_iff_normal_eq Q_A R_A R_Psi b hlam y]
  have h1 : Vᵀ * ((H p)ᵀ * H p) * V = R_Aᵀ * R_A := by
    have h := congrArg (fun M ↦ Mᵀ * M) hQR_A
    simpa only [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q_Aᵀ,
      Matrix.isOrthonormalCols_iff.mp hQ_A, Matrix.one_mul] using h
  have h2 : Vᵀ * (PsiHatᵀ * PsiHat) * V = R_Psiᵀ * R_Psi := by
    have h := congrArg (fun M ↦ Mᵀ * M) hQR_Psi
    simpa only [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q_Psiᵀ,
      Matrix.isOrthonormalCols_iff.mp hQ_Psi, Matrix.one_mul] using h
  have hG : R_Aᵀ * R_A + lam • (R_Psiᵀ * R_Psi) =
      varProNormalMat (subspaceForwardOp H V) (subspaceRegMat PsiHat V) lam p := by
    rw [varProNormalMat_subspace_eq, varProNormalMat_def, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, h1, h2]
  have hRhs : R_Aᵀ *ᵥ (Q_Aᵀ *ᵥ b.ofLp) = (subspaceForwardOp H V p)ᵀ *ᵥ b.ofLp := by
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul Q_A R_A, ← hQR_A, subspaceForwardOp_def]
  rw [hG, hRhs]
  have hdet :
      IsUnit (varProNormalMat (subspaceForwardOp H V) (subspaceRegMat PsiHat V) lam p).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hM_sub.isUnit
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · ext i
    have hmul := congrArg (fun v ↦
      (varProNormalMat (subspaceForwardOp H V) (subspaceRegMat PsiHat V) lam p)⁻¹ *ᵥ v) heq
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at hmul
    exact congr_fun hmul i
  · rw [heq, subspaceVarProCoords_def, varProNormalMat_mulVec_varProSol _ _ b hM_sub]

/-- `subspaceVarProImage H PsiHat b V lam p` minimizes `varProInnerObj H PsiHat b lam p` over
`colSubspace V`. -/
theorem isMinOn_colSubspace_subspaceVarProImage {l : ℕ} (V : Matrix (Fin n) (Fin l) ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) {p : EuclideanSpace ℝ (Fin np)}
    (hM_sub : (varProNormalMat (subspaceForwardOp H V) (subspaceRegMat PsiHat V) lam p).PosDef) :
    IsMinOn (varProInnerObj H PsiHat b lam p) (colSubspace V)
      (subspaceVarProImage H PsiHat b V lam p) := by
  rintro _ ⟨y, rfl⟩
  change varProInnerObj H PsiHat b lam p (subspaceVarProImage H PsiHat b V lam p) ≤
    varProInnerObj H PsiHat b lam p (V.toEuclideanLin y)
  have hmin := (isMinOn_varProInnerObj_iff_eq_sol (subspaceForwardOp H V) (subspaceRegMat PsiHat V)
    b hlam hM_sub _).mpr rfl
  have hval : ∀ z : EuclideanSpace ℝ (Fin l),
      varProInnerObj (subspaceForwardOp H V) (subspaceRegMat PsiHat V) b lam p z =
        varProInnerObj H PsiHat b lam p (V.toEuclideanLin z) := fun z ↦ by
    rw [varProInnerObj_def, varProInnerObj_def, subspaceForwardOp_def, subspaceRegMat_def,
      toEuclideanLin_mul_apply_vp, toEuclideanLin_mul_apply_vp]
  rw [subspaceVarProImage_def, subspaceVarProCoords_def, ← hval, ← hval]
  exact hmin (Set.mem_univ y)

/-- Chain rule for `paramMisfitGrad`: evaluating `paramMisfitGrad` on `subspaceForwardOp H V` at
`y` matches evaluating `paramMisfitGrad` on `H` at the lifted image `V y`
(`alg:update_varpro`, Step 4). -/
theorem paramMisfitGrad_subspaceForwardOp {l : ℕ} {V : Matrix (Fin n) (Fin l) ℝ}
    {p : EuclideanSpace ℝ (Fin np)} (hH : DifferentiableAt ℝ H p)
    (y : EuclideanSpace ℝ (Fin l)) :
    paramMisfitGrad (subspaceForwardOp H V) b y p =
      paramMisfitGrad H b (V.toEuclideanLin y) p := by
  have hfd_sub : HasFDerivAt (subspaceForwardOp H V)
      ((rightMulMatrixCLM V).comp (fderiv ℝ H p)) p :=
    (rightMulMatrixCLM V).hasFDerivAt.comp p hH.hasFDerivAt
  ext j
  rw [paramMisfitGrad_apply_eq_inner, paramMisfitGrad_apply_eq_inner]
  have hpart : partialForwardOp (subspaceForwardOp H V) p j = partialForwardOp H p j * V := by
    rw [partialForwardOp_def, hfd_sub.fderiv]; rfl
  rw [hpart, subspaceForwardOp_def, toEuclideanLin_mul_apply_vp, toEuclideanLin_mul_apply_vp]

/-- **Subspace VarPro envelope gradient theorem (`alg:update_varpro`, Step 4)**: under
differentiability of `H` at `p₀` and `V.IsOrthonormalCols` with
`(varProNormalMat H PsiHat lam p₀).PosDef`, the reduced subspace VarPro objective
`varProObj (subspaceForwardOp H V) (subspaceRegMat PsiHat V) b lam` has gradient
`paramMisfitGrad H b (subspaceVarProImage H PsiHat b V lam p₀) p₀` at `p₀`. -/
theorem hasGradientAt_subspaceVarProObj {l : ℕ} {V : Matrix (Fin n) (Fin l) ℝ}
    (hV : V.IsOrthonormalCols) {lam : ℝ} {p₀ : EuclideanSpace ℝ (Fin np)}
    (hH : DifferentiableAt ℝ H p₀) (hM₀ : (varProNormalMat H PsiHat lam p₀).PosDef) :
    HasGradientAt
      (varProObj (subspaceForwardOp H V) (subspaceRegMat PsiHat V) b lam)
      (paramMisfitGrad H b (subspaceVarProImage H PsiHat b V lam p₀) p₀) p₀ := by
  have hH_sub : DifferentiableAt ℝ (subspaceForwardOp H V) p₀ :=
    ((rightMulMatrixCLM V).hasFDerivAt.comp p₀ hH.hasFDerivAt).differentiableAt
  have hM_sub := varProNormalMat_subspace_posDef H PsiHat hV hM₀
  have hgrad := hasGradientAt_varProObj (subspaceForwardOp H V) (subspaceRegMat PsiHat V) b
    hH_sub hM_sub
  rwa [paramMisfitGrad_subspaceForwardOp H b hH, ← subspaceVarProCoords_def,
    ← subspaceVarProImage_def] at hgrad

/-- **Armijo descent for subspace VarPro (`alg:update_varpro`, Steps 4–7)** using the VarPro
gradient `g = paramMisfitGrad H b (subspaceVarProImage H PsiHat b V lam p) p` and any damped
Gauss–Newton matrix `J` satisfying $\mu I \preceq J \preceq \gamma_{\max} I$. -/
theorem subspaceVarPro_armijo_descent {l : ℕ} {V : Matrix (Fin n) (Fin l) ℝ}
    (hV : V.IsOrthonormalCols) {lam mu gammaMax alphaBar beta c1 : ℝ}
    {p : EuclideanSpace ℝ (Fin np)} {J : Matrix (Fin np) (Fin np) ℝ}
    (hH : DifferentiableAt ℝ H p) (hM : (varProNormalMat H PsiHat lam p).PosDef)
    (hMin : 0 < mu) (hMinMax : mu ≤ gammaMax)
    (hLo : mu • (1 : Matrix (Fin np) (Fin np) ℝ) ≤ J)
    (hHi : J ≤ gammaMax • (1 : Matrix (Fin np) (Fin np) ℝ))
    (hAlpha : 0 < alphaBar) (hBeta0 : 0 < beta) (hBeta1 : beta < 1)
    (hc1_0 : 0 ≤ c1) (hc1_1 : c1 < 1) :
    let uHat := subspaceVarProImage H PsiHat b V lam p
    let g := paramMisfitGrad H b uHat p
    let d := gaussNewtonDir J g
    let fSub := varProObj (subspaceForwardOp H V) (subspaceRegMat PsiHat V) b lam
    let alpha := armijoStepParam fSub p d alphaBar beta c1 g
    0 < alpha ∧ alpha ≤ alphaBar ∧
      fSub (p + alpha • d) ≤ fSub p - (c1 * alpha / gammaMax) * ‖g‖ ^ 2 := by
  intro uHat g d fSub alpha
  have hdesc : ⟪g, d⟫_ℝ < 0 ∨ d = 0 := by
    by_cases hg : g = 0
    · exact Or.inr (by simp [d, hg])
    · exact Or.inl (inner_grad_gaussNewtonDir_lt_zero hMin hMinMax hLo hHi hg)
  obtain ⟨hAlpha_pos, hAlpha_le, harm⟩ := armijoStepParam_spec
    (hasGradientAt_subspaceVarProObj H PsiHat b hV hH hM) hAlpha hBeta0 hBeta1 hc1_1 hdesc
  have hgd : ⟪g, d⟫_ℝ ≤ -(gammaMax⁻¹) * ‖g‖ ^ 2 :=
    inner_grad_gaussNewtonDir_le hMin hMinMax hLo hHi g
  have hstep : c1 * alpha * ⟪g, d⟫_ℝ ≤ -(c1 * alpha / gammaMax) * ‖g‖ ^ 2 := by
    calc c1 * alpha * ⟪g, d⟫_ℝ
        ≤ c1 * alpha * (-(gammaMax⁻¹) * ‖g‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hgd (mul_nonneg hc1_0 hAlpha_pos.le)
      _ = -(c1 * alpha / gammaMax) * ‖g‖ ^ 2 := by rw [div_eq_mul_inv]; ring
  exact ⟨hAlpha_pos, hAlpha_le, by linarith⟩

end VarProGaussNewtonAndSubspace

/-! ### 4. Concrete Non-Degenerate VarPro and Subspace VarPro Witness -/

section VarProWitness

open scoped Matrix Matrix.Norms.L2Operator

/-- Concrete non-degenerate `Fin 2` witness instantiating closed-form `varProSol`, positive
definiteness of `majorantHessian` via joint trivial kernel, exact implicit differentiation and
sensitivity equation `sensitivity_eq`, exact envelope gradient `hasGradientAt_varProObj`, and
subspace VarPro envelope gradient `hasGradientAt_subspaceVarProObj` on
`H(p) = 2 • I₂ + sin(p₀) • diag(1, -1)` with `Ψ = [1, -1]`. -/
theorem exists_varPro_witness :
    ∃ (H : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 2) (Fin 2) ℝ)
      (Ψ : Matrix (Fin 1) (Fin 2) ℝ) (b u_k : EuclideanSpace ℝ (Fin 2))
      (V : Matrix (Fin 2) (Fin 1) ℝ),
      let PsiHat := majorantWeights Ψ 3 u_k * Ψ
      let p₀ : EuclideanSpace ℝ (Fin 1) := 0
      Matrix.HasJointTrivialKernel (H p₀) Ψ ∧
      (majorantHessian (H p₀) Ψ 3 5 u_k).PosDef ∧
      varProSol H PsiHat b 5 p₀ = WithLp.toLp 2 ![1, 1] ∧
      IsMinOn (quadraticMajorant (H p₀) Ψ b 3 5 u_k) Set.univ (varProSol H PsiHat b 5 p₀) ∧
      (varProNormalMat H PsiHat 5 p₀).toEuclideanLin
          (fderiv ℝ (varProSol H PsiHat b 5) p₀ (EuclideanSpace.single 0 1)) =
        -((partialForwardOp H p₀ 0)ᵀ.toEuclideanLin (varProResidual H PsiHat b 5 p₀) +
          (H p₀)ᵀ.toEuclideanLin
            ((partialForwardOp H p₀ 0).toEuclideanLin (varProSol H PsiHat b 5 p₀))) ∧
      fderiv ℝ (varProSol H PsiHat b 5) p₀ (EuclideanSpace.single 0 1) ≠ 0 ∧
      HasGradientAt (varProObj H PsiHat b 5)
        (paramMisfitGrad H b (varProSol H PsiHat b 5 p₀) p₀) p₀ ∧
      V.IsOrthonormalCols ∧
      HasGradientAt (varProObj (subspaceForwardOp H V) (subspaceRegMat PsiHat V) b 5)
        (paramMisfitGrad H b (subspaceVarProImage H PsiHat b V 5 p₀) p₀) p₀ := by
  let diagDiff : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), -1]
  let H : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun p ↦ (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sin (p 0) • diagDiff
  let Ψ : Matrix (Fin 1) (Fin 2) ℝ :=
    Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else -1
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(2 : ℝ), 2]
  let u_k : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(4 : ℝ), 0]
  let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let PsiHat := majorantWeights Ψ 3 u_k * Ψ
  let p₀ : EuclideanSpace ℝ (Fin 1) := 0
  have hH0 : H p₀ = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by simp [H, p₀]
  have hker : Matrix.HasJointTrivialKernel (H p₀) Ψ := fun x hx _ ↦ by
    rw [hH0, Matrix.smul_mulVec, Matrix.one_mulVec] at hx
    ext i; have hi := congr_fun hx i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    rw [Pi.zero_apply]; linarith
  have hQ_pos : (majorantHessian (H p₀) Ψ 3 5 u_k).PosDef :=
    varProNormalMat_majorant_posDef H (by norm_num) (by norm_num) u_k hker
  have hM₀ : (varProNormalMat H PsiHat 5 p₀).PosDef := by
    rw [varProNormalMat_eq_majorantHessian]; exact hQ_pos
  have hsqrt25 : Real.sqrt 25 = 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hQ0 : varProNormalMat H PsiHat 5 p₀ =
      Matrix.of fun i j : Fin 2 ↦ if i = j then 5 else -1 := by
    rw [varProNormalMat_eq_majorantHessian]
    have hP0 : (majorantWeights Ψ 3 u_k) ^ 2 = Matrix.diagonal ![(1 / 5 : ℝ)] := by
      rw [majorantWeights_sq]; congr 1 with j; fin_cases j
      rw [majorantWeightSqDiag_eq_inv_sqrt]
      simp [Ψ, u_k, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num [hsqrt25]
    rw [majorantHessian_def, hH0, hP0]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Ψ, Matrix.mul_apply, Matrix.diagonal, Function.swap] <;> norm_num
  let uStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 1]
  have hmul : varProNormalMat H PsiHat 5 p₀ *ᵥ uStar.ofLp = (H p₀)ᵀ *ᵥ b.ofLp := by
    rw [hQ0, hH0]; ext i; fin_cases i <;>
      simp [uStar, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hsol : varProSol H PsiHat b 5 p₀ = uStar := by
    have hdet : IsUnit (varProNormalMat H PsiHat 5 p₀).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hM₀.isUnit
    ext i; change ((varProNormalMat H PsiHat 5 p₀)⁻¹ *ᵥ ((H p₀)ᵀ *ᵥ b.ofLp)) i = uStar.ofLp i
    rw [← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hmin : IsMinOn (quadraticMajorant (H p₀) Ψ b 3 5 u_k) Set.univ (varProSol H PsiHat b 5 p₀) :=
    (isMinOn_quadraticMajorant_iff_eq_varProSol H b (by norm_num) (by norm_num) u_k hker _).mpr rfl
  let proj0 := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0
  have hH_fd : HasFDerivAt H ((Real.cos (p₀ 0) • proj0).smulRight diagDiff) p₀ := by
    have hsin := ((Real.hasDerivAt_sin (p₀ 0)).comp_hasFDerivAt p₀ proj0.hasFDerivAt).smul_const
      diagDiff
    exact ((hasFDerivAt_const ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) p₀).add hsin).congr_fderiv
      (zero_add _)
  have hsens := sensitivity_eq H PsiHat b hH_fd.differentiableAt hM₀ 0
  have hpart0 : partialForwardOp H p₀ 0 = diagDiff := by
    rw [partialForwardOp_def, hH_fd.fderiv]; simp [proj0, p₀, EuclideanSpace.single]
  have hres0 : varProResidual H PsiHat b 5 p₀ = 0 := by
    rw [varProResidual_def, hsol, hH0]; ext i; fin_cases i <;> simp [uStar, b]
  have hfd_ne : fderiv ℝ (varProSol H PsiHat b 5) p₀ (EuclideanSpace.single 0 1) ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero, hpart0, hres0, map_zero, zero_add, hsol, hH0] at hsens
    have hc := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hsens
    simp [diagDiff, uStar, Matrix.toLpLin_apply, Matrix.mulVec_diagonal] at hc
  have hgrad := hasGradientAt_varProObj H PsiHat b hH_fd.differentiableAt hM₀
  have hV : V.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr <| by
    ext i j; fin_cases i; fin_cases j; simp [V, Matrix.mul_apply, Function.swap]
  have hgrad_sub := hasGradientAt_subspaceVarProObj H PsiHat b hV hH_fd.differentiableAt hM₀
  exact ⟨H, Ψ, b, u_k, V, hker, hQ_pos, hsol, hmin, hsens, hfd_ne, hgrad, hV, hgrad_sub⟩

end VarProWitness

end Papers.arxiv_2605_06336

end
