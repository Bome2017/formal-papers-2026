module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Othmane Aboussaad, Adam Miraoui, Boumediene Hamzi, Houman Owhadi, "Adaptive Kernel Selection for
Kernelized Diffusion Maps", arXiv:2604.18402 (v1), https://arxiv.org/abs/2604.18402v1, published in
Physica A: Statistical Mechanics and its Applications 700 (2026) 131853,
https://doi.org/10.1016/j.physa.2026.131853. Original paper copyright (c) 2026 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Matrix.GeneralizedSpectrum
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Analysis.PositiveDefinite.KernelOperations
public import Papers.arxiv_2604_18402.MixtureRKHS

/-!
# Nyström Discretization, Variational Objectives, and Stability for Kernelized Diffusion Maps

Formalization of the Nyström inner-loop discretization, Galerkin coordinate identities,
variational outer-loop objectives, closed-form Rayleigh generator estimation, operator Lipschitz
continuity, and uniform positive definiteness for adaptive Kernelized Diffusion Maps (KDM),
following Othmane Aboussaad, Adam Miraoui, Boumediene Hamzi, and Houman Owhadi,
*Adaptive Kernel Selection for Kernelized Diffusion Maps* (`arXiv:2604.18402v1`).

## Main declarations

- **Probability simplex helpers and $\ell^1$ norm**:
  `KernelizedDiffusionMaps.l1Norm`,
  `KernelizedDiffusionMaps.mem_simplex_le_one`, `KernelizedDiffusionMaps.l1Norm_of_mem_simplex`,
  `KernelizedDiffusionMaps.l1Norm_sub_le_two_of_mem_simplex`,
  `KernelizedDiffusionMaps.uniform_mem_simplex`.
- **Empirical RKHS operators and generalized eigenproblem**:
  `KernelizedDiffusionMaps.rankOneOp`, `KernelizedDiffusionMaps.empCovOp`,
  `KernelizedDiffusionMaps.empDirichletOp`, `KernelizedDiffusionMaps.empRegDirichletOp`,
  `KernelizedDiffusionMaps.empGenEigenpair`,
  `KernelizedDiffusionMaps.empGenEigenpair.eq_rayleigh_div`,
  `KernelizedDiffusionMaps.isSymmetric_empCovOp`,
  `KernelizedDiffusionMaps.isSymmetric_empDirichletOp`,
  `KernelizedDiffusionMaps.isSymmetric_empRegDirichletOp`,
  `KernelizedDiffusionMaps.inner_empCovOp_nonneg`,
  `KernelizedDiffusionMaps.mul_norm_sq_le_inner_empRegDirichletOp`.
- **Nyström kernel matrices and mixture aggregations**:
  `KernelizedDiffusionMaps.nystromC`, `KernelizedDiffusionMaps.nystromW`,
  `KernelizedDiffusionMaps.nystromJ`, `KernelizedDiffusionMaps.mixC`,
  `KernelizedDiffusionMaps.mixW`, `KernelizedDiffusionMaps.mixJ`,
  `KernelizedDiffusionMaps.stabilizeW`, `KernelizedDiffusionMaps.stabilizeW_posDef`,
  `KernelizedDiffusionMaps.nystromSigma`, `KernelizedDiffusionMaps.nystromL`,
  `KernelizedDiffusionMaps.nystromLReg`, `KernelizedDiffusionMaps.mixSigma`,
  `KernelizedDiffusionMaps.mixL`, `KernelizedDiffusionMaps.mixLReg`,
  `KernelizedDiffusionMaps.posSemidef_nystromSigma`,
  `KernelizedDiffusionMaps.posSemidef_nystromL`, `KernelizedDiffusionMaps.posSemidef_mixLReg`.
- **Landmark Galerkin discretization**:
  `KernelizedDiffusionMaps.landmarkElem`, `KernelizedDiffusionMaps.landmarkElem_apply`,
  `KernelizedDiffusionMaps.inner_kerFun_empCovOp_landmarkElem`,
  `KernelizedDiffusionMaps.inner_kerFun_empDirichletOp_landmarkElem`,
  `KernelizedDiffusionMaps.inner_kerFun_empRegDirichletOp_landmarkElem`,
  `KernelizedDiffusionMaps.galerkin_gen_eig_iff`,
  `KernelizedDiffusionMaps.mix_galerkin_gen_eig_iff`.
- **Sample lifting, variational outer-loop losses, and Rayleigh generator estimator**:
  `KernelizedDiffusionMaps.liftSampleVec`, `KernelizedDiffusionMaps.empL2Inner`,
  `KernelizedDiffusionMaps.IsEmpOrthonormal`, `KernelizedDiffusionMaps.eigLoss`,
  `KernelizedDiffusionMaps.subLoss`, `KernelizedDiffusionMaps.subLoss_eq_zero_iff`,
  `KernelizedDiffusionMaps.rkhsLoss`, `KernelizedDiffusionMaps.rkhsLoss_eq_norm_sq_landmarkElem`,
  `KernelizedDiffusionMaps.pdeLoss`, `KernelizedDiffusionMaps.totalObjective`,
  `KernelizedDiffusionMaps.rayleighGeneratorEst`,
  `KernelizedDiffusionMaps.isMinOn_rayleighGeneratorEst`,
  `KernelizedDiffusionMaps.rayleighGeneratorEst_unique_min`,
  `KernelizedDiffusionMaps.isMinOn_pdeLoss_iff_eq_rayleighGeneratorEst`.
- **Lipschitz continuity and uniform positive definiteness of Nyström operators**:
  `KernelizedDiffusionMaps.spectralNorm_mixC_sub_le`,
  `KernelizedDiffusionMaps.spectralNorm_mixJ_sub_le`,
  `KernelizedDiffusionMaps.spectralNorm_mixW_sub_le`,
  `KernelizedDiffusionMaps.lipschitz_mixSigma`, `KernelizedDiffusionMaps.lipschitz_mixL`,
  `KernelizedDiffusionMaps.lipschitz_mixLReg`, `KernelizedDiffusionMaps.uniform_quad_ge_mixLReg`,
  `KernelizedDiffusionMaps.uniform_pd_mixLReg`, `KernelizedDiffusionMaps.exists_sqrt_inv_mixLReg`,
  `KernelizedDiffusionMaps.pencilEigenpair_iff_symmEigenpair`,
  `KernelizedDiffusionMaps.exists_symm_reduction_mixLReg`,
  `KernelizedDiffusionMaps.mixPencilEigenpair_eq_rayleigh_div`.

## Source correspondence

Corresponds to `main_19042026.tex` (`arXiv:2604.18402v1`):
- Subsection `\label{subsec:kdm}` (`\eqref{eq:pv_emp_ops}`): `rankOneOp`, `empCovOp`,
  `empDirichletOp`, `empRegDirichletOp`, `empGenEigenpair`.
- Subsection `\label{subsec:setup}` & `\label{subsec:rayleigh-ritz}` (`\eqref{eq:kbeta}`,
  `\eqref{eq:rayleigh-minmax}`): `simplex`, `mixC_eq_nystromC`, `mixW_eq_nystromW`,
  `empGenEigenpair.eq_rayleigh_div`, `mixPencilEigenpair_eq_rayleigh_div`.
- Subsection `\label{subsec:nystrom}` (`\eqref{eq:CW-ell}`--`\eqref{eq:normalize-orth}`):
  `nystromC`, `nystromW`, `nystromJ`, `mixC`, `mixW`, `mixJ`, `stabilizeW`, `nystromSigma`,
  `nystromL`, `nystromLReg`, `mixSigma`, `mixL`, `mixLReg`, `liftSampleVec`, `empL2Inner`,
  `IsEmpOrthonormal`.
- Subsection `\label{subsec:outer}` & `\label{subsec:opt}`
  (`\eqref{eq:eig-loss}`--`\eqref{eq:total-objective}`):
  `eigLoss`, `subLoss`, `rkhsLoss`, `rkhsLoss_eq_norm_sq_landmarkElem`, `pdeLoss`, `totalObjective`.
- Subsection `\label{subsec:theory-lipschitz}` (`\label{prop:lipschitz-operators}`,
  `\eqref{eq:lip-sigma}`, `\eqref{eq:lip-L}`):
  `lipschitz_mixSigma`, `lipschitz_mixL`, `lipschitz_mixLReg`, `uniform_quad_ge_mixLReg`,
  `uniform_pd_mixLReg`, `exists_sqrt_inv_mixLReg`, `pencilEigenpair_iff_symmEigenpair`,
  `exists_symm_reduction_mixLReg`.
- Appendix `\label{app:spectral}` (`\eqref{eq:app_psi-landmark}`--`\eqref{eq:app_gen_eig_mat}`):
  `landmarkElem`, `landmarkElem_apply`, `inner_kerFun_empCovOp_landmarkElem`,
  `inner_kerFun_empDirichletOp_landmarkElem`, `inner_kerFun_empRegDirichletOp_landmarkElem`,
  `galerkin_gen_eig_iff`, `mix_galerkin_gen_eig_iff`.
- Appendix `\label{app:pde:rayleigh}`
  (`\eqref{eq:app_rayleigh_ls}`, `\eqref{eq:app_rayleigh_closed}`):
  `rayleighGeneratorEst`, `isMinOn_rayleighGeneratorEst`, `rayleighGeneratorEst_unique_min`,
  `isMinOn_pdeLoss_iff_eq_rayleighGeneratorEst`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Matrix

namespace KernelizedDiffusionMaps

/-! ### 1. Probability Simplex and $\ell^1$ Norm -/

section SimplexAndL1

/-- Every coordinate of a weight vector in `simplex L` is bounded above by `1`. -/
theorem mem_simplex_le_one {L : ℕ} {β : Fin L → ℝ} (hβ : β ∈ simplex L) (ℓ : Fin L) :
    β ℓ ≤ 1 :=
  (Finset.single_le_sum (fun m _ ↦ hβ.1 m) (Finset.mem_univ ℓ)).trans_eq hβ.2

/-- The $\ell^1$ norm $\|v\|_1 = \sum_{\ell=1}^L |v_\ell|$ on $\mathbb{R}^L$. -/
def l1Norm {L : ℕ} (v : Fin L → ℝ) : ℝ :=
  ∑ ℓ, |v ℓ|

/-- Unfolding formula for `l1Norm`. -/
theorem l1Norm_def {L : ℕ} (v : Fin L → ℝ) : l1Norm v = ∑ ℓ, |v ℓ| := rfl

/-- `l1Norm` is nonnegative. -/
theorem l1Norm_nonneg {L : ℕ} (v : Fin L → ℝ) : 0 ≤ l1Norm v :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- `l1Norm` of the zero vector is `0`. -/
@[simp]
theorem l1Norm_zero (L : ℕ) : l1Norm (0 : Fin L → ℝ) = 0 := by simp [l1Norm]

/-- `l1Norm` is invariant under negation. -/
@[simp]
theorem l1Norm_neg {L : ℕ} (v : Fin L → ℝ) : l1Norm (-v) = l1Norm v := by simp [l1Norm]

/-- `l1Norm` is positively homogeneous under scalar multiplication. -/
@[simp]
theorem l1Norm_smul {L : ℕ} (c : ℝ) (v : Fin L → ℝ) : l1Norm (c • v) = |c| * l1Norm v := by
  simp only [l1Norm, Pi.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]

/-- Triangle inequality for `l1Norm`. -/
theorem l1Norm_add_le {L : ℕ} (u v : Fin L → ℝ) : l1Norm (u + v) ≤ l1Norm u + l1Norm v := by
  simp only [l1Norm, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun ℓ _ ↦ abs_add_le (u ℓ) (v ℓ)

/-- Every point on `simplex L` has $\ell^1$ norm equal to `1`. -/
theorem l1Norm_of_mem_simplex {L : ℕ} {β : Fin L → ℝ} (hβ : β ∈ simplex L) :
    l1Norm β = 1 := by
  simp only [l1Norm]
  rw [Finset.sum_congr rfl fun ℓ _ ↦ abs_of_nonneg (hβ.1 ℓ), hβ.2]

/-- The $\ell^1$ distance between any two points of `simplex L` is at most `2`. -/
theorem l1Norm_sub_le_two_of_mem_simplex {L : ℕ} {β β' : Fin L → ℝ}
    (hβ : β ∈ simplex L) (hβ' : β' ∈ simplex L) :
    l1Norm (β - β') ≤ 2 := by
  rw [sub_eq_add_neg]
  calc l1Norm (β + -β') ≤ l1Norm β + l1Norm (-β') := l1Norm_add_le β (-β')
    _ = 2 := by rw [l1Norm_neg, l1Norm_of_mem_simplex hβ, l1Norm_of_mem_simplex hβ']; norm_num

/-- Uniform weights belong to `simplex L` whenever `0 < L`. -/
theorem uniform_mem_simplex {L : ℕ} (hL : 0 < L) :
    (fun _ : Fin L ↦ (L : ℝ)⁻¹) ∈ simplex L := by
  refine ⟨fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg L), ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hL.ne')

end SimplexAndL1

/-! ### 2. Empirical RKHS Operators -/

section RankOneAndDirichlet

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Rank-one operator $u \otimes u : \psi \mapsto \langle u, \psi \rangle_{\mathcal{H}}\, u$ on a
real inner product space. -/
def rankOneOp (u : H) : H →L[ℝ] H :=
  ContinuousLinearMap.smulRight (innerSL ℝ u) u

/-- Unfolding formula for `rankOneOp`. -/
theorem rankOneOp_def (u : H) :
    rankOneOp u = ContinuousLinearMap.smulRight (innerSL ℝ u) u := rfl

/-- Evaluation formula for `rankOneOp`. -/
@[simp]
theorem rankOneOp_apply (u v : H) : rankOneOp u v = ⟪u, v⟫_ℝ • u := rfl

/-- Bilinear inner-product identity for `rankOneOp`. -/
theorem inner_rankOneOp (u v w : H) : ⟪v, rankOneOp u w⟫_ℝ = ⟪v, u⟫_ℝ * ⟪u, w⟫_ℝ := by
  rw [rankOneOp_apply, inner_smul_right, mul_comm]

/-- `rankOneOp u` is symmetric. -/
theorem isSymmetric_rankOneOp (u : H) : (rankOneOp u).IsSymmetric := by
  intro v w
  simp only [ContinuousLinearMap.coe_coe]
  rw [real_inner_comm, inner_rankOneOp, inner_rankOneOp,
    real_inner_comm u w, real_inner_comm v u, mul_comm]

/-- Empirical RKHS Dirichlet operator
$\widehat{\mathcal{L}} = \frac{1}{N} \sum_{i=1}^N \sum_{j=1}^d \partial_j K_{x_i} \otimes
\partial_j K_{x_i}$ formed from kernel-derivative vectors `dK i j : H`. -/
def empDirichletOp {N d : ℕ} (dK : Fin N → Fin d → H) : H →L[ℝ] H :=
  ((N : ℝ)⁻¹) • ∑ i : Fin N, ∑ j : Fin d, rankOneOp (dK i j)

/-- Unfolding formula for `empDirichletOp`. -/
theorem empDirichletOp_def {N d : ℕ} (dK : Fin N → Fin d → H) :
    empDirichletOp dK = ((N : ℝ)⁻¹) • ∑ i : Fin N, ∑ j : Fin d, rankOneOp (dK i j) := rfl

/-- Pointwise action of `empDirichletOp`. -/
theorem empDirichletOp_apply {N d : ℕ} (dK : Fin N → Fin d → H) (ψ : H) :
    empDirichletOp dK ψ = ((N : ℝ)⁻¹) • ∑ i : Fin N, ∑ j : Fin d, ⟪dK i j, ψ⟫_ℝ • dK i j := by
  simp only [empDirichletOp_def, FunLike.coe_smul, Pi.smul_apply, sum_apply, rankOneOp_apply]

/-- Bilinear form of `empDirichletOp`. -/
theorem inner_empDirichletOp {N d : ℕ} (dK : Fin N → Fin d → H) (ψ φ : H) :
    ⟪ψ, empDirichletOp dK φ⟫_ℝ =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin d, ⟪ψ, dK i j⟫_ℝ * ⟪dK i j, φ⟫_ℝ := by
  rw [empDirichletOp_apply, inner_smul_right, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [inner_smul_right, mul_comm]

/-- `empDirichletOp` has a nonnegative quadratic form. -/
theorem inner_empDirichletOp_nonneg {N d : ℕ} (dK : Fin N → Fin d → H) (ψ : H) :
    0 ≤ ⟪ψ, empDirichletOp dK ψ⟫_ℝ := by
  rw [inner_empDirichletOp]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  rw [real_inner_comm ψ (dK i j)]
  exact mul_self_nonneg _

/-- `empDirichletOp` is symmetric. -/
theorem isSymmetric_empDirichletOp {N d : ℕ} (dK : Fin N → Fin d → H) :
    (empDirichletOp dK).IsSymmetric := by
  intro ψ φ
  simp only [ContinuousLinearMap.coe_coe]
  rw [real_inner_comm, inner_empDirichletOp, inner_empDirichletOp]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_comm φ (dK i j), real_inner_comm (dK i j) ψ, mul_comm]

/-- Regularized empirical RKHS Dirichlet operator
$\widehat{\mathcal{L}}_\lambda = \widehat{\mathcal{L}} + \lambda \mathrm{Id}$. -/
def empRegDirichletOp {N d : ℕ} (dK : Fin N → Fin d → H) (lam : ℝ) : H →L[ℝ] H :=
  empDirichletOp dK + lam • ContinuousLinearMap.id ℝ H

/-- Unfolding formula for `empRegDirichletOp`. -/
theorem empRegDirichletOp_def {N d : ℕ} (dK : Fin N → Fin d → H) (lam : ℝ) :
    empRegDirichletOp dK lam = empDirichletOp dK + lam • ContinuousLinearMap.id ℝ H := rfl

/-- Pointwise action of `empRegDirichletOp`. -/
theorem empRegDirichletOp_apply {N d : ℕ} (dK : Fin N → Fin d → H) (lam : ℝ) (ψ : H) :
    empRegDirichletOp dK lam ψ = empDirichletOp dK ψ + lam • ψ := rfl

/-- Bilinear form of `empRegDirichletOp`. -/
theorem inner_empRegDirichletOp {N d : ℕ} (dK : Fin N → Fin d → H) (lam : ℝ) (ψ φ : H) :
    ⟪ψ, empRegDirichletOp dK lam φ⟫_ℝ = ⟪ψ, empDirichletOp dK φ⟫_ℝ + lam * ⟪ψ, φ⟫_ℝ := by
  rw [empRegDirichletOp_apply, inner_add_right, inner_smul_right]

/-- Coercive quadratic lower bound $\lambda \|\psi\|^2 \le \langle \psi,
\widehat{\mathcal{L}}_\lambda \psi \rangle_{\mathcal{H}}$. -/
theorem mul_norm_sq_le_inner_empRegDirichletOp {N d : ℕ} (dK : Fin N → Fin d → H)
    (lam : ℝ) (ψ : H) :
    lam * ‖ψ‖ ^ 2 ≤ ⟪ψ, empRegDirichletOp dK lam ψ⟫_ℝ := by
  rw [inner_empRegDirichletOp, real_inner_self_eq_norm_sq]
  linarith [inner_empDirichletOp_nonneg dK ψ]

/-- Strict positivity of the quadratic form of `empRegDirichletOp` for `0 < lam` and `ψ ≠ 0`. -/
theorem inner_empRegDirichletOp_pos {N d : ℕ} (dK : Fin N → Fin d → H)
    {lam : ℝ} (hlam : 0 < lam) {ψ : H} (hψ : ψ ≠ 0) :
    0 < ⟪ψ, empRegDirichletOp dK lam ψ⟫_ℝ :=
  lt_of_lt_of_le (mul_pos hlam (sq_pos_of_pos (norm_pos_iff.mpr hψ)))
    (mul_norm_sq_le_inner_empRegDirichletOp dK lam ψ)

/-- `empRegDirichletOp` is symmetric. -/
theorem isSymmetric_empRegDirichletOp {N d : ℕ} (dK : Fin N → Fin d → H) (lam : ℝ) :
    (empRegDirichletOp dK lam).IsSymmetric := by
  intro ψ φ
  simp only [ContinuousLinearMap.coe_coe, empRegDirichletOp_apply, inner_add_left,
    inner_add_right, inner_smul_left, inner_smul_right, conj_trivial]
  congr 1
  exact isSymmetric_empDirichletOp dK ψ φ

end RankOneAndDirichlet

section CovAndEigenpair

variable {X : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H X ℝ]

variable (H) in
/-- Empirical RKHS covariance operator
$\widehat{\Sigma} = \frac{1}{N} \sum_{i=1}^N K_{x_i} \otimes K_{x_i}$. -/
def empCovOp {N : ℕ} (x : Fin N → X) : H →L[ℝ] H :=
  ((N : ℝ)⁻¹) • ∑ i : Fin N, rankOneOp (RKHS.kerFun H (x i) 1)

/-- Unfolding formula for `empCovOp`. -/
theorem empCovOp_def {N : ℕ} (x : Fin N → X) :
    empCovOp H x = ((N : ℝ)⁻¹) • ∑ i : Fin N, rankOneOp (RKHS.kerFun H (x i) 1) := rfl

/-- Pointwise action of `empCovOp`. -/
theorem empCovOp_apply {N : ℕ} (x : Fin N → X) (ψ : H) :
    empCovOp H x ψ = ((N : ℝ)⁻¹) • ∑ i : Fin N, ψ (x i) • RKHS.kerFun H (x i) 1 := by
  simp only [empCovOp_def, FunLike.coe_smul, Pi.smul_apply, sum_apply, rankOneOp_apply,
    RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one]

/-- Bilinear form of `empCovOp` via reproducing point evaluations. -/
theorem inner_empCovOp {N : ℕ} (x : Fin N → X) (ψ φ : H) :
    ⟪ψ, empCovOp H x φ⟫_ℝ = (N : ℝ)⁻¹ * ∑ i : Fin N, ψ (x i) * φ (x i) := by
  rw [empCovOp_apply, inner_smul_right, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_right, RKHS.inner_kerFun, RCLike.inner_apply, conj_trivial, one_mul, mul_comm]

/-- `empCovOp` has a nonnegative quadratic form. -/
theorem inner_empCovOp_nonneg {N : ℕ} (x : Fin N → X) (ψ : H) :
    0 ≤ ⟪ψ, empCovOp H x ψ⟫_ℝ := by
  rw [inner_empCovOp]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)

/-- `empCovOp` is symmetric. -/
theorem isSymmetric_empCovOp {N : ℕ} (x : Fin N → X) : (empCovOp H x).IsSymmetric := by
  intro ψ φ
  simp only [ContinuousLinearMap.coe_coe]
  rw [real_inner_comm, inner_empCovOp, inner_empCovOp]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

variable (H) in
/-- Empirical RKHS generalized eigenpair $(\mu, \psi)$ satisfying $\psi \ne 0$ and
$\widehat{\Sigma}\psi = \mu\,\widehat{\mathcal{L}}_\lambda\psi$. -/
def empGenEigenpair {N d : ℕ} (x : Fin N → X) (dK : Fin N → Fin d → H)
    (lam μ : ℝ) (ψ : H) : Prop :=
  ψ ≠ 0 ∧ empCovOp H x ψ = μ • empRegDirichletOp dK lam ψ

/-- Unfolding formula for `empGenEigenpair`. -/
theorem empGenEigenpair_def {N d : ℕ} (x : Fin N → X) (dK : Fin N → Fin d → H)
    (lam μ : ℝ) (ψ : H) :
    empGenEigenpair H x dK lam μ ψ = (ψ ≠ 0 ∧ empCovOp H x ψ = μ • empRegDirichletOp dK lam ψ) :=
  rfl

/-- Every empirical RKHS generalized eigenvalue equals its Rayleigh quotient and is nonnegative
when `0 < lam`. -/
theorem empGenEigenpair.eq_rayleigh_div {N d : ℕ} {x : Fin N → X} {dK : Fin N → Fin d → H}
    {lam μ : ℝ} {ψ : H} (h : empGenEigenpair H x dK lam μ ψ) (hlam : 0 < lam) :
    μ = ⟪ψ, empCovOp H x ψ⟫_ℝ / ⟪ψ, empRegDirichletOp dK lam ψ⟫_ℝ ∧ 0 ≤ μ := by
  have hpos : 0 < ⟪ψ, empRegDirichletOp dK lam ψ⟫_ℝ := inner_empRegDirichletOp_pos dK hlam h.1
  have hray : μ = ⟪ψ, empCovOp H x ψ⟫_ℝ / ⟪ψ, empRegDirichletOp dK lam ψ⟫_ℝ := by
    rw [h.2, inner_smul_right, mul_div_cancel_right₀ μ hpos.ne']
  exact ⟨hray, hray ▸ div_nonneg (inner_empCovOp_nonneg x ψ) hpos.le⟩

end CovAndEigenpair

/-! ### 3. Nyström Kernel Matrices and Mixture Aggregations -/

section NystromMatrices

/-- Cross-kernel Nyström matrix $C \in \mathbb{R}^{N \times p}$ with entries
$C_{im} = k(x_i, z_m)$. -/
def nystromC {X : Type*} {N p : ℕ} (k : X → X → ℝ) (x : Fin N → X) (z : Fin p → X) :
    Matrix (Fin N) (Fin p) ℝ :=
  Matrix.of fun i m ↦ k (x i) (z m)

/-- Unfolding formula for `nystromC`. -/
theorem nystromC_def {X : Type*} {N p : ℕ} (k : X → X → ℝ) (x : Fin N → X) (z : Fin p → X) :
    nystromC k x z = Matrix.of fun i m ↦ k (x i) (z m) := rfl

/-- Entry evaluation for `nystromC`. -/
@[simp]
theorem nystromC_apply {X : Type*} {N p : ℕ} (k : X → X → ℝ) (x : Fin N → X) (z : Fin p → X)
    (i : Fin N) (m : Fin p) :
    nystromC k x z i m = k (x i) (z m) := rfl

/-- Landmark Gram matrix $W \in \mathbb{R}^{p \times p}$ with entries $W_{mn} = k(z_m, z_n)$. -/
def nystromW {X : Type*} {p : ℕ} (k : X → X → ℝ) (z : Fin p → X) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun m n ↦ k (z m) (z n)

/-- Unfolding formula for `nystromW`. -/
theorem nystromW_def {X : Type*} {p : ℕ} (k : X → X → ℝ) (z : Fin p → X) :
    nystromW k z = Matrix.of fun m n ↦ k (z m) (z n) := rfl

/-- Entry evaluation for `nystromW`. -/
@[simp]
theorem nystromW_apply {X : Type*} {p : ℕ} (k : X → X → ℝ) (z : Fin p → X)
    (m n : Fin p) :
    nystromW k z m n = k (z m) (z n) := rfl

/-- Symmetry of a kernel `k` implies symmetry of `nystromW k z`. -/
theorem nystromW_transpose {X : Type*} {p : ℕ} {k : X → X → ℝ}
    (hk : ∀ u v, k u v = k v u) (z : Fin p → X) :
    (nystromW k z)ᵀ = nystromW k z := by
  ext m n; simp [hk]

/-- Derivative Nyström cross-matrix $J \in \mathbb{R}^{(Nd) \times p}$ with entries
$J_{(i,j),m} = \partial_{x_j} k(x_i, z_m)$. -/
def nystromJ {N d p : ℕ} (dk : Fin N → Fin d → Fin p → ℝ) :
    Matrix (Fin N × Fin d) (Fin p) ℝ :=
  Matrix.of fun ij m ↦ dk ij.1 ij.2 m

/-- Unfolding formula for `nystromJ`. -/
theorem nystromJ_def {N d p : ℕ} (dk : Fin N → Fin d → Fin p → ℝ) :
    nystromJ dk = Matrix.of fun ij m ↦ dk ij.1 ij.2 m := rfl

/-- Entry evaluation for `nystromJ`. -/
@[simp]
theorem nystromJ_apply {N d p : ℕ} (dk : Fin N → Fin d → Fin p → ℝ)
    (ij : Fin N × Fin d) (m : Fin p) :
    nystromJ dk ij m = dk ij.1 ij.2 m := rfl

/-- Mixture cross-kernel matrix $C_\beta = \sum_{\ell=1}^L \beta_\ell C_\ell$. -/
def mixC {X : Type*} {L N p : ℕ} (k : Fin L → X → X → ℝ) (x : Fin N → X)
    (z : Fin p → X) (β : Fin L → ℝ) : Matrix (Fin N) (Fin p) ℝ :=
  ∑ ℓ, β ℓ • nystromC (k ℓ) x z

/-- Unfolding formula for `mixC`. -/
theorem mixC_def {X : Type*} {L N p : ℕ} (k : Fin L → X → X → ℝ) (x : Fin N → X)
    (z : Fin p → X) (β : Fin L → ℝ) :
    mixC k x z β = ∑ ℓ, β ℓ • nystromC (k ℓ) x z := rfl

/-- `mixC k x z β` equals `nystromC` evaluated at the mixture kernel
$\sum_\ell \beta_\ell k_\ell$. -/
theorem mixC_eq_nystromC {X : Type*} {L N p : ℕ} (k : Fin L → X → X → ℝ) (x : Fin N → X)
    (z : Fin p → X) (β : Fin L → ℝ) :
    mixC k x z β = nystromC (fun u v ↦ ∑ ℓ, β ℓ * k ℓ u v) x z := by
  ext i m; simp [mixC, Matrix.sum_apply]

/-- Mixture landmark Gram matrix $W_\beta = \sum_{\ell=1}^L \beta_\ell W_\ell$. -/
def mixW {X : Type*} {L p : ℕ} (k : Fin L → X → X → ℝ) (z : Fin p → X)
    (β : Fin L → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  ∑ ℓ, β ℓ • nystromW (k ℓ) z

/-- Unfolding formula for `mixW`. -/
theorem mixW_def {X : Type*} {L p : ℕ} (k : Fin L → X → X → ℝ) (z : Fin p → X)
    (β : Fin L → ℝ) :
    mixW k z β = ∑ ℓ, β ℓ • nystromW (k ℓ) z := rfl

/-- `mixW k z β` equals `nystromW` evaluated at the mixture kernel $\sum_\ell \beta_\ell k_\ell$. -/
theorem mixW_eq_nystromW {X : Type*} {L p : ℕ} (k : Fin L → X → X → ℝ) (z : Fin p → X)
    (β : Fin L → ℝ) :
    mixW k z β = nystromW (fun u v ↦ ∑ ℓ, β ℓ * k ℓ u v) z := by
  ext m n; simp [mixW, Matrix.sum_apply]

/-- Symmetry of `mixW` when each constituent Gram matrix `nystromW (k ℓ) z` is symmetric. -/
theorem mixW_transpose {X : Type*} {L p : ℕ} {k : Fin L → X → X → ℝ} {z : Fin p → X}
    (hW : ∀ ℓ, (nystromW (k ℓ) z)ᵀ = nystromW (k ℓ) z) (β : Fin L → ℝ) :
    (mixW k z β)ᵀ = mixW k z β := by
  simp only [mixW, Matrix.transpose_sum, Matrix.transpose_smul]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [hW ℓ]

/-- Positive semidefiniteness of `mixW` on `simplex L` when each `nystromW (k ℓ) z` is PSD. -/
theorem posSemidef_mixW {X : Type*} {L p : ℕ} {k : Fin L → X → X → ℝ} {z : Fin p → X}
    (hW : ∀ ℓ, (nystromW (k ℓ) z).PosSemidef) {β : Fin L → ℝ} (hβ : β ∈ simplex L) :
    (mixW k z β).PosSemidef :=
  Matrix.posSemidef_sum Finset.univ fun ℓ _ ↦ (hW ℓ).smul (hβ.1 ℓ)

/-- Mixture derivative cross-matrix $J_\beta = \sum_{\ell=1}^L \beta_\ell J_\ell$. -/
def mixJ {L N d p : ℕ} (dk : Fin L → Fin N → Fin d → Fin p → ℝ)
    (β : Fin L → ℝ) : Matrix (Fin N × Fin d) (Fin p) ℝ :=
  ∑ ℓ, β ℓ • nystromJ (dk ℓ)

/-- Unfolding formula for `mixJ`. -/
theorem mixJ_def {L N d p : ℕ} (dk : Fin L → Fin N → Fin d → Fin p → ℝ)
    (β : Fin L → ℝ) :
    mixJ dk β = ∑ ℓ, β ℓ • nystromJ (dk ℓ) := rfl

/-- `mixJ dk β` equals `nystromJ` evaluated at the mixture derivatives. -/
theorem mixJ_eq_nystromJ {L N d p : ℕ} (dk : Fin L → Fin N → Fin d → Fin p → ℝ)
    (β : Fin L → ℝ) :
    mixJ dk β = nystromJ (fun i j m ↦ ∑ ℓ, β ℓ * dk ℓ i j m) := by
  ext ij m; simp [mixJ, Matrix.sum_apply]

/-- Symmetrized and jitter-stabilized landmark Gram matrix
$W_{\mathrm{stab}} = \frac{1}{2}(W + W^\top) + \varepsilon_W I_p$. -/
def stabilizeW {p : ℕ} (W : Matrix (Fin p) (Fin p) ℝ) (epsW : ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  ((1 : ℝ) / 2) • (W + Wᵀ) + epsW • 1

/-- Unfolding formula for `stabilizeW`. -/
theorem stabilizeW_def {p : ℕ} (W : Matrix (Fin p) (Fin p) ℝ) (epsW : ℝ) :
    stabilizeW W epsW = ((1 : ℝ) / 2) • (W + Wᵀ) + epsW • 1 := rfl

/-- `stabilizeW W epsW` is always symmetric. -/
@[simp]
theorem stabilizeW_transpose {p : ℕ} (W : Matrix (Fin p) (Fin p) ℝ) (epsW : ℝ) :
    (stabilizeW W epsW)ᵀ = stabilizeW W epsW := by
  simp [stabilizeW, Matrix.transpose_add, add_comm]

/-- `stabilizeW W epsW` is positive definite whenever `W.PosSemidef` and `0 < epsW`. -/
theorem stabilizeW_posDef {p : ℕ} {W : Matrix (Fin p) (Fin p) ℝ}
    (hW : W.PosSemidef) {epsW : ℝ} (heps : 0 < epsW) :
    (stabilizeW W epsW).PosDef :=
  Matrix.PosDef.posSemidef_add
    ((hW.add hW.transpose).smul (by positivity))
    (Matrix.PosDef.one.smul heps)

/-- Quadratic lower bound `epsW * (v ⬝ᵥ v) ≤ v ⬝ᵥ (stabilizeW W epsW *ᵥ v)` for `W.PosSemidef`. -/
theorem dotProduct_mulVec_stabilizeW_ge {p : ℕ} {W : Matrix (Fin p) (Fin p) ℝ}
    (hW : W.PosSemidef) (epsW : ℝ) (v : Fin p → ℝ) :
    epsW * (v ⬝ᵥ v) ≤ v ⬝ᵥ (stabilizeW W epsW *ᵥ v) := by
  have h1 : 0 ≤ v ⬝ᵥ (W *ᵥ v) := by
    simpa only [star_trivial] using hW.dotProduct_mulVec_nonneg v
  have h2 : 0 ≤ v ⬝ᵥ (Wᵀ *ᵥ v) := by
    simpa only [star_trivial] using hW.transpose.dotProduct_mulVec_nonneg v
  rw [stabilizeW_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_add, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  linarith

private lemma posSemidef_scaled_gram {m n : Type*} [Fintype m] [Finite n]
    (N : ℕ) (A : Matrix m n ℝ) : (((N : ℝ)⁻¹) • (Aᵀ * A)).PosSemidef := by
  have hgram : (Aᵀ * A).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A
  exact hgram.smul (inv_nonneg.mpr (Nat.cast_nonneg N))

/-- Nyström empirical covariance matrix $\widehat{\Sigma}^{(p)} = \frac{1}{N} C^\top C$. -/
def nystromSigma (N : ℕ) {p : ℕ} (C : Matrix (Fin N) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  ((N : ℝ)⁻¹) • (Cᵀ * C)

/-- Unfolding formula for `nystromSigma`. -/
theorem nystromSigma_def (N : ℕ) {p : ℕ} (C : Matrix (Fin N) (Fin p) ℝ) :
    nystromSigma N C = ((N : ℝ)⁻¹) • (Cᵀ * C) := rfl

/-- `nystromSigma N C` is symmetric. -/
@[simp]
theorem nystromSigma_transpose (N : ℕ) {p : ℕ} (C : Matrix (Fin N) (Fin p) ℝ) :
    (nystromSigma N C)ᵀ = nystromSigma N C := by
  simp [nystromSigma, Matrix.transpose_mul]

/-- `nystromSigma N C` is positive semidefinite. -/
theorem posSemidef_nystromSigma (N : ℕ) {p : ℕ} (C : Matrix (Fin N) (Fin p) ℝ) :
    (nystromSigma N C).PosSemidef :=
  posSemidef_scaled_gram N C

/-- Nyström empirical Dirichlet matrix $\widehat{L}^{(p)} = \frac{1}{N} J^\top J$. -/
def nystromL (N : ℕ) {d p : ℕ} (J : Matrix (Fin N × Fin d) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  ((N : ℝ)⁻¹) • (Jᵀ * J)

/-- Unfolding formula for `nystromL`. -/
theorem nystromL_def (N : ℕ) {d p : ℕ} (J : Matrix (Fin N × Fin d) (Fin p) ℝ) :
    nystromL N J = ((N : ℝ)⁻¹) • (Jᵀ * J) := rfl

/-- `nystromL N J` is symmetric. -/
@[simp]
theorem nystromL_transpose (N : ℕ) {d p : ℕ} (J : Matrix (Fin N × Fin d) (Fin p) ℝ) :
    (nystromL N J)ᵀ = nystromL N J := by
  simp [nystromL, Matrix.transpose_mul]

/-- `nystromL N J` is positive semidefinite. -/
theorem posSemidef_nystromL (N : ℕ) {d p : ℕ} (J : Matrix (Fin N × Fin d) (Fin p) ℝ) :
    (nystromL N J).PosSemidef :=
  posSemidef_scaled_gram N J

/-- Regularized Nyström Dirichlet matrix
$\widehat{L}_\lambda^{(p)} = \widehat{L}^{(p)} + \lambda W$. -/
def nystromLReg (N : ℕ) {d p : ℕ} (J : Matrix (Fin N × Fin d) (Fin p) ℝ)
    (W : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  nystromL N J + lam • W

/-- Unfolding formula for `nystromLReg`. -/
theorem nystromLReg_def (N : ℕ) {d p : ℕ} (J : Matrix (Fin N × Fin d) (Fin p) ℝ)
    (W : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ) :
    nystromLReg N J W lam = nystromL N J + lam • W := rfl

/-- `nystromLReg N J W lam` is symmetric whenever `W` is symmetric. -/
theorem nystromLReg_transpose (N : ℕ) {d p : ℕ} (J : Matrix (Fin N × Fin d) (Fin p) ℝ)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : Wᵀ = W) (lam : ℝ) :
    (nystromLReg N J W lam)ᵀ = nystromLReg N J W lam := by
  simp [nystromLReg, hW]

/-- `nystromLReg N J W lam` is positive semidefinite when `0 ≤ lam` and `W.PosSemidef`. -/
theorem posSemidef_nystromLReg (N : ℕ) {d p : ℕ} (J : Matrix (Fin N × Fin d) (Fin p) ℝ)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef) {lam : ℝ} (hlam : 0 ≤ lam) :
    (nystromLReg N J W lam).PosSemidef :=
  (posSemidef_nystromL N J).add (hW.smul hlam)

/-- `nystromLReg N J W lam` is positive definite when `0 < lam` and `W.PosDef`. -/
theorem posDef_nystromLReg (N : ℕ) {d p : ℕ} (J : Matrix (Fin N × Fin d) (Fin p) ℝ)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosDef) {lam : ℝ} (hlam : 0 < lam) :
    (nystromLReg N J W lam).PosDef :=
  Matrix.PosDef.posSemidef_add (posSemidef_nystromL N J) (hW.smul hlam)

/-- Mixture Nyström empirical covariance matrix
$\widehat{\Sigma}_\beta^{(p)} = \frac{1}{N} C_\beta^\top C_\beta$. -/
def mixSigma (N : ℕ) {X : Type*} {L p : ℕ} (k : Fin L → X → X → ℝ) (x : Fin N → X)
    (z : Fin p → X) (β : Fin L → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  nystromSigma N (mixC k x z β)

/-- Unfolding formula for `mixSigma`. -/
theorem mixSigma_def (N : ℕ) {X : Type*} {L p : ℕ} (k : Fin L → X → X → ℝ) (x : Fin N → X)
    (z : Fin p → X) (β : Fin L → ℝ) :
    mixSigma N k x z β = nystromSigma N (mixC k x z β) := rfl

/-- `mixSigma N k x z β` is symmetric. -/
@[simp]
theorem mixSigma_transpose (N : ℕ) {X : Type*} {L p : ℕ} (k : Fin L → X → X → ℝ)
    (x : Fin N → X) (z : Fin p → X) (β : Fin L → ℝ) :
    (mixSigma N k x z β)ᵀ = mixSigma N k x z β :=
  nystromSigma_transpose N (mixC k x z β)

/-- `mixSigma N k x z β` is positive semidefinite. -/
theorem posSemidef_mixSigma (N : ℕ) {X : Type*} {L p : ℕ} (k : Fin L → X → X → ℝ)
    (x : Fin N → X) (z : Fin p → X) (β : Fin L → ℝ) :
    (mixSigma N k x z β).PosSemidef :=
  posSemidef_nystromSigma N (mixC k x z β)

/-- Mixture Nyström Dirichlet matrix
$\widehat{L}_\beta^{(p)} = \frac{1}{N} J_\beta^\top J_\beta$. -/
def mixL (N : ℕ) {L d p : ℕ} (dk : Fin L → Fin N → Fin d → Fin p → ℝ)
    (β : Fin L → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  nystromL N (mixJ dk β)

/-- Unfolding formula for `mixL`. -/
theorem mixL_def (N : ℕ) {L d p : ℕ} (dk : Fin L → Fin N → Fin d → Fin p → ℝ)
    (β : Fin L → ℝ) :
    mixL N dk β = nystromL N (mixJ dk β) := rfl

/-- `mixL N dk β` is symmetric. -/
@[simp]
theorem mixL_transpose (N : ℕ) {L d p : ℕ} (dk : Fin L → Fin N → Fin d → Fin p → ℝ)
    (β : Fin L → ℝ) :
    (mixL N dk β)ᵀ = mixL N dk β :=
  nystromL_transpose N (mixJ dk β)

/-- `mixL N dk β` is positive semidefinite. -/
theorem posSemidef_mixL (N : ℕ) {L d p : ℕ} (dk : Fin L → Fin N → Fin d → Fin p → ℝ)
    (β : Fin L → ℝ) :
    (mixL N dk β).PosSemidef :=
  posSemidef_nystromL N (mixJ dk β)

/-- Regularized mixture Nyström Dirichlet matrix
$\widehat{L}_{\beta,\lambda}^{(p)} = \widehat{L}_\beta^{(p)} + \lambda W_\beta$. -/
def mixLReg (N : ℕ) {X : Type*} {L d p : ℕ} (k : Fin L → X → X → ℝ) (z : Fin p → X)
    (dk : Fin L → Fin N → Fin d → Fin p → ℝ) (lam : ℝ) (β : Fin L → ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  nystromLReg N (mixJ dk β) (mixW k z β) lam

/-- Unfolding formula for `mixLReg`. -/
theorem mixLReg_def (N : ℕ) {X : Type*} {L d p : ℕ} (k : Fin L → X → X → ℝ) (z : Fin p → X)
    (dk : Fin L → Fin N → Fin d → Fin p → ℝ) (lam : ℝ) (β : Fin L → ℝ) :
    mixLReg N k z dk lam β = nystromLReg N (mixJ dk β) (mixW k z β) lam := rfl

/-- `mixLReg N k z dk lam β` is symmetric when each constituent Gram matrix is symmetric. -/
theorem mixLReg_transpose (N : ℕ) {X : Type*} {L d p : ℕ} {k : Fin L → X → X → ℝ}
    {z : Fin p → X} (hW : ∀ ℓ, (nystromW (k ℓ) z)ᵀ = nystromW (k ℓ) z)
    (dk : Fin L → Fin N → Fin d → Fin p → ℝ) (lam : ℝ) (β : Fin L → ℝ) :
    (mixLReg N k z dk lam β)ᵀ = mixLReg N k z dk lam β :=
  nystromLReg_transpose N (mixJ dk β) (mixW_transpose hW β) lam

/-- `mixLReg N k z dk lam β` is positive semidefinite when `0 ≤ lam`, `β ∈ simplex L`, and
each constituent Gram matrix `nystromW (k ℓ) z` is positive semidefinite. -/
theorem posSemidef_mixLReg (N : ℕ) {X : Type*} {L d p : ℕ} {k : Fin L → X → X → ℝ}
    {z : Fin p → X} (hW : ∀ ℓ, (nystromW (k ℓ) z).PosSemidef)
    (dk : Fin L → Fin N → Fin d → Fin p → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    {β : Fin L → ℝ} (hβ : β ∈ simplex L) :
    (mixLReg N k z dk lam β).PosSemidef :=
  posSemidef_nystromLReg N (mixJ dk β) (posSemidef_mixW hW hβ) hlam

end NystromMatrices

/-! ### 4. Appendix B: Landmark Subspace and Galerkin Coordinate Identities -/

section GalerkinIdentities

variable {X : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H X ℝ]

variable (H) in
/-- Element $\psi(\cdot) = \sum_{m=1}^p a_m k(z_m, \cdot)$ of the landmark subspace
$\mathcal{H}_p = \mathrm{span}\{K_{z_m}\}_{m=1}^p \subset \mathcal{H}_k$. -/
def landmarkElem {p : ℕ} (z : Fin p → X) (a : Fin p → ℝ) : H :=
  ∑ m, a m • RKHS.kerFun H (z m) 1

/-- Unfolding formula for `landmarkElem`. -/
theorem landmarkElem_def {p : ℕ} (z : Fin p → X) (a : Fin p → ℝ) :
    landmarkElem H z a = ∑ m, a m • RKHS.kerFun H (z m) 1 := rfl

/-- Zero coordinates yield the zero element of `H`. -/
@[simp]
theorem landmarkElem_zero_vec {p : ℕ} (z : Fin p → X) :
    landmarkElem H z 0 = 0 := by
  simp [landmarkElem]

private lemma scalar_kernel_eq_inner (u v : X) :
    RKHS.kernel H u v 1 = ⟪RKHS.kerFun H u 1, RKHS.kerFun H v 1⟫_ℝ := by
  rw [RKHS.kerFun_inner, RKHS.kerFun_apply, RCLike.inner_apply, conj_trivial, mul_one]

private lemma inner_landmarkElem_left {p : ℕ} (z : Fin p → X) (a : Fin p → ℝ) (w : H) :
    ⟪landmarkElem H z a, w⟫_ℝ = ∑ m, a m * ⟪RKHS.kerFun H (z m) 1, w⟫_ℝ := by
  rw [landmarkElem_def, sum_inner]
  simp only [inner_smul_left, conj_trivial]

/-- Sample evaluation $\psi(x_i) = (C a)_i$ of a landmark expansion
$\psi(\cdot) = \sum_{m=1}^p a_m k(z_m, \cdot)$. -/
theorem landmarkElem_apply {N p : ℕ} (x : Fin N → X) (z : Fin p → X) (a : Fin p → ℝ) (i : Fin N) :
    landmarkElem H z a (x i) =
      (nystromC (fun u v ↦ RKHS.kernel H u v 1) x z *ᵥ a) i := by
  have hcoe : (landmarkElem H z a : X → ℝ) (x i) =
      (RKHS.coeCLM ℝ (∑ m, a m • RKHS.kerFun H (z m) 1)) (x i) := rfl
  rw [hcoe, map_sum, Finset.sum_apply]
  simp only [RKHS.coeCLM_apply, RKHS.coe_smul, Pi.smul_apply, RKHS.kerFun_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, nystromC_apply]
  exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _

/-- Landmark Gram coordinate identity $\langle K_{z_m}, \psi \rangle_{\mathcal{H}_k} = (W a)_m$. -/
theorem inner_kerFun_landmarkElem {p : ℕ} (z : Fin p → X) (a : Fin p → ℝ) (m : Fin p) :
    ⟪RKHS.kerFun H (z m) 1, landmarkElem H z a⟫_ℝ =
      (nystromW (fun u v ↦ RKHS.kernel H u v 1) z *ᵥ a) m := by
  rw [landmarkElem_def, inner_sum]
  simp only [inner_smul_right, ← scalar_kernel_eq_inner, Matrix.mulVec, dotProduct, nystromW_apply]
  exact Finset.sum_congr rfl fun n _ ↦ mul_comm _ _

/-- RKHS inner product of two landmark expansions:
$\langle \psi_a, \psi_b \rangle_{\mathcal{H}_k} = a^\top W b$. -/
theorem inner_landmarkElem {p : ℕ} (z : Fin p → X) (a b : Fin p → ℝ) :
    ⟪landmarkElem H z a, landmarkElem H z b⟫_ℝ =
      a ⬝ᵥ (nystromW (fun u v ↦ RKHS.kernel H u v 1) z *ᵥ b) := by
  rw [inner_landmarkElem_left]
  simp only [inner_kerFun_landmarkElem, dotProduct]

/-- Galerkin coordinate identity for the empirical covariance operator:
$\langle K_{z_m}, \widehat{\Sigma}\psi \rangle_{\mathcal{H}_k} = (\widehat{\Sigma}^{(p)} a)_m$. -/
theorem inner_kerFun_empCovOp_landmarkElem {N p : ℕ} (x : Fin N → X) (z : Fin p → X)
    (a : Fin p → ℝ) (m : Fin p) :
    ⟪RKHS.kerFun H (z m) 1, empCovOp H x (landmarkElem H z a)⟫_ℝ =
      (nystromSigma N (nystromC (fun u v ↦ RKHS.kernel H u v 1) x z) *ᵥ a) m := by
  rw [inner_empCovOp]
  simp only [RKHS.kerFun_apply, landmarkElem_apply]
  rw [nystromSigma_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    ← Matrix.mulVec_mulVec a _ _]
  congr 1

/-- Galerkin coordinate identity for the empirical Dirichlet operator:
$\langle K_{z_m}, \widehat{\mathcal{L}}\psi \rangle_{\mathcal{H}_k} = (\widehat{L}^{(p)} a)_m$
when `dk i j m = ⟪dK i j, RKHS.kerFun H (z m) 1⟫_ℝ`. -/
theorem inner_kerFun_empDirichletOp_landmarkElem {N d p : ℕ} (z : Fin p → X)
    (dK : Fin N → Fin d → H) (dk : Fin N → Fin d → Fin p → ℝ)
    (hdk : ∀ i j m, ⟪dK i j, RKHS.kerFun H (z m) 1⟫_ℝ = dk i j m)
    (a : Fin p → ℝ) (m : Fin p) :
    ⟪RKHS.kerFun H (z m) 1, empDirichletOp dK (landmarkElem H z a)⟫_ℝ =
      (nystromL N (nystromJ dk) *ᵥ a) m := by
  rw [inner_empDirichletOp]
  have hL : (nystromL N (nystromJ dk) *ᵥ a) m =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin d, dk i j m * ∑ n : Fin p, dk i j n * a n := by
    rw [nystromL_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
      ← Matrix.mulVec_mulVec a _ _]
    congr 1
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, nystromJ_apply,
      Fintype.sum_prod_type]
  rw [hL]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_comm, hdk i j m]
  congr 1
  rw [landmarkElem_def, inner_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [inner_smul_right, hdk i j n, mul_comm]

/-- Galerkin coordinate identity for the regularized empirical Dirichlet operator:
$\langle K_{z_m}, \widehat{\mathcal{L}}_\lambda\psi \rangle_{\mathcal{H}_k} =
(\widehat{L}_\lambda^{(p)} a)_m$. -/
theorem inner_kerFun_empRegDirichletOp_landmarkElem {N d p : ℕ} (z : Fin p → X)
    (dK : Fin N → Fin d → H) (dk : Fin N → Fin d → Fin p → ℝ)
    (hdk : ∀ i j m, ⟪dK i j, RKHS.kerFun H (z m) 1⟫_ℝ = dk i j m)
    (lam : ℝ) (a : Fin p → ℝ) (m : Fin p) :
    ⟪RKHS.kerFun H (z m) 1, empRegDirichletOp dK lam (landmarkElem H z a)⟫_ℝ =
      (nystromLReg N (nystromJ dk) (nystromW (fun u v ↦ RKHS.kernel H u v 1) z) lam *ᵥ a) m := by
  rw [inner_empRegDirichletOp, inner_kerFun_empDirichletOp_landmarkElem z dK dk hdk a m,
    inner_kerFun_landmarkElem z a m, nystromLReg_def, Matrix.add_mulVec, Matrix.smul_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- Quadratic form of `empCovOp` on the landmark subspace equals
$a^\top \widehat{\Sigma}^{(p)} a$. -/
theorem inner_landmarkElem_empCovOp {N p : ℕ} (x : Fin N → X) (z : Fin p → X) (a : Fin p → ℝ) :
    ⟪landmarkElem H z a, empCovOp H x (landmarkElem H z a)⟫_ℝ =
      a ⬝ᵥ (nystromSigma N (nystromC (fun u v ↦ RKHS.kernel H u v 1) x z) *ᵥ a) := by
  rw [inner_landmarkElem_left]
  simp only [inner_kerFun_empCovOp_landmarkElem, dotProduct]

/-- Quadratic form of `empRegDirichletOp` on the landmark subspace equals
$a^\top \widehat{L}_\lambda^{(p)} a$. -/
theorem inner_landmarkElem_empRegDirichletOp {N d p : ℕ} (z : Fin p → X)
    (dK : Fin N → Fin d → H) (dk : Fin N → Fin d → Fin p → ℝ)
    (hdk : ∀ i j m, ⟪dK i j, RKHS.kerFun H (z m) 1⟫_ℝ = dk i j m)
    (lam : ℝ) (a : Fin p → ℝ) :
    ⟪landmarkElem H z a, empRegDirichletOp dK lam (landmarkElem H z a)⟫_ℝ =
      a ⬝ᵥ (nystromLReg N (nystromJ dk) (nystromW (fun u v ↦ RKHS.kernel H u v 1) z) lam *ᵥ a) := by
  rw [inner_landmarkElem_left]
  simp only [inner_kerFun_empRegDirichletOp_landmarkElem z dK dk hdk lam a, dotProduct]

/-- Galerkin equivalence: testing $\widehat{\Sigma}\psi = \mu\,\widehat{\mathcal{L}}_\lambda\psi$
for $\psi = \sum_{m=1}^p a_m K_{z_m}$ against all landmark generators $\{K_{z_m}\}_{m=1}^p$ is
equivalent to the $p \times p$ generalized matrix eigenproblem
$\widehat{\Sigma}^{(p)} a = \mu\,\widehat{L}_\lambda^{(p)} a$. -/
theorem galerkin_gen_eig_iff {N d p : ℕ} (x : Fin N → X) (z : Fin p → X)
    (dK : Fin N → Fin d → H) (dk : Fin N → Fin d → Fin p → ℝ)
    (hdk : ∀ i j m, ⟪dK i j, RKHS.kerFun H (z m) 1⟫_ℝ = dk i j m)
    (lam μ : ℝ) (a : Fin p → ℝ) :
    (∀ m : Fin p,
      ⟪RKHS.kerFun H (z m) 1, empCovOp H x (landmarkElem H z a)⟫_ℝ =
        ⟪RKHS.kerFun H (z m) 1, μ • empRegDirichletOp dK lam (landmarkElem H z a)⟫_ℝ) ↔
      nystromSigma N (nystromC (fun u v ↦ RKHS.kernel H u v 1) x z) *ᵥ a =
        μ • (nystromLReg N (nystromJ dk)
          (nystromW (fun u v ↦ RKHS.kernel H u v 1) z) lam *ᵥ a) := by
  simp only [inner_smul_right, inner_kerFun_empCovOp_landmarkElem,
    inner_kerFun_empRegDirichletOp_landmarkElem z dK dk hdk lam a, funext_iff, Pi.smul_apply,
    smul_eq_mul]

/-- Mixture Galerkin equivalence: when `H` has scalar kernel $\sum_\ell \beta_\ell k_\ell$,
testing $\widehat{\Sigma}\psi = \mu\,\widehat{\mathcal{L}}_\lambda\psi$ against $\{K_{z_m}\}$ is
equivalent to $\widehat{\Sigma}_\beta^{(p)} a = \mu\,\widehat{L}_{\beta,\lambda}^{(p)} a$. -/
theorem mix_galerkin_gen_eig_iff {L N d p : ℕ} (k : Fin L → X → X → ℝ) (β : Fin L → ℝ)
    (hk : ∀ u v, RKHS.kernel H u v 1 = ∑ ℓ, β ℓ * k ℓ u v)
    (x : Fin N → X) (z : Fin p → X)
    (dK : Fin N → Fin d → H) (dk : Fin L → Fin N → Fin d → Fin p → ℝ)
    (hdk : ∀ i j m, ⟪dK i j, RKHS.kerFun H (z m) 1⟫_ℝ = ∑ ℓ, β ℓ * dk ℓ i j m)
    (lam μ : ℝ) (a : Fin p → ℝ) :
    (∀ m : Fin p,
      ⟪RKHS.kerFun H (z m) 1, empCovOp H x (landmarkElem H z a)⟫_ℝ =
        ⟪RKHS.kerFun H (z m) 1, μ • empRegDirichletOp dK lam (landmarkElem H z a)⟫_ℝ) ↔
      mixSigma N k x z β *ᵥ a = μ • (mixLReg N k z dk lam β *ᵥ a) := by
  have hC : nystromC (fun u v ↦ RKHS.kernel H u v 1) x z = mixC k x z β := by
    rw [mixC_eq_nystromC]; ext i m; exact hk (x i) (z m)
  have hW : nystromW (fun u v ↦ RKHS.kernel H u v 1) z = mixW k z β := by
    rw [mixW_eq_nystromW]; ext m n; exact hk (z m) (z n)
  have hJ : nystromJ (fun i j m ↦ ∑ ℓ, β ℓ * dk ℓ i j m) = mixJ dk β :=
    (mixJ_eq_nystromJ dk β).symm
  rw [galerkin_gen_eig_iff x z dK (fun i j m ↦ ∑ ℓ, β ℓ * dk ℓ i j m) hdk lam μ a,
    mixSigma_def, mixLReg_def, nystromLReg_def, nystromLReg_def, hC, hW, hJ]

end GalerkinIdentities

/-! ### 5. Sample Lifting, Outer-Loop Variational Objectives, and Rayleigh Estimator -/

section ObjectivesAndRayleigh

/-- Nyström lifting $\widehat{\phi} = C a \in \mathbb{R}^N$ of landmark coefficients
$a \in \mathbb{R}^p$ to sample evaluations. -/
def liftSampleVec {N p : ℕ} (C : Matrix (Fin N) (Fin p) ℝ) (a : Fin p → ℝ) : Fin N → ℝ :=
  C *ᵥ a

/-- Unfolding formula for `liftSampleVec`. -/
theorem liftSampleVec_def {N p : ℕ} (C : Matrix (Fin N) (Fin p) ℝ) (a : Fin p → ℝ) :
    liftSampleVec C a = C *ᵥ a := rfl

/-- `liftSampleVec` on the RKHS cross-matrix `nystromC` agrees pointwise with `landmarkElem`. -/
theorem liftSampleVec_eq_landmarkElem {X : Type*} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {N p : ℕ}
    (x : Fin N → X) (z : Fin p → X) (a : Fin p → ℝ) (i : Fin N) :
    liftSampleVec (nystromC (fun u v ↦ RKHS.kernel H u v 1) x z) a i =
      landmarkElem H z a (x i) :=
  (landmarkElem_apply x z a i).symm

/-- Empirical $L^2$ inner product $\langle u, v \rangle_N = \frac{1}{N} \sum_{i=1}^N u_i v_i$. -/
def empL2Inner (N : ℕ) (u v : Fin N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i, u i * v i

/-- Unfolding formula for `empL2Inner`. -/
theorem empL2Inner_def (N : ℕ) (u v : Fin N → ℝ) :
    empL2Inner N u v = (N : ℝ)⁻¹ * ∑ i, u i * v i := rfl

/-- `empL2Inner` is symmetric in `u` and `v`. -/
theorem empL2Inner_comm (N : ℕ) (u v : Fin N → ℝ) :
    empL2Inner N u v = empL2Inner N v u := by
  simp only [empL2Inner, mul_comm]

/-- Empirical centering, unit-norm, and pairwise orthogonality constraints on sample vectors
$\{\widehat{\phi}_k\}_{k=1}^r \subset \mathbb{R}^N$. -/
def IsEmpOrthonormal (N r : ℕ) (Φ : Fin r → Fin N → ℝ) : Prop :=
  (∀ k, empL2Inner N 1 (Φ k) = 0) ∧
    (∀ k, empL2Inner N (Φ k) (Φ k) = 1) ∧
    (∀ k j, k ≠ j → empL2Inner N (Φ k) (Φ j) = 0)

/-- Unfolding formula for `IsEmpOrthonormal`. -/
theorem isEmpOrthonormal_def (N r : ℕ) (Φ : Fin r → Fin N → ℝ) :
    IsEmpOrthonormal N r Φ =
      ((∀ k, empL2Inner N 1 (Φ k) = 0) ∧
        (∀ k, empL2Inner N (Φ k) (Φ k) = 1) ∧
        (∀ k j, k ≠ j → empL2Inner N (Φ k) (Φ j) = 0)) := rfl

/-- Spectral outer-loop loss $\mathcal{L}_{\mathrm{eig}} = -\sum_{k=1}^r \mu_k$. -/
def eigLoss {r : ℕ} (μ : Fin r → ℝ) : ℝ :=
  - ∑ k, μ k

/-- Unfolding formula for `eigLoss`. -/
theorem eigLoss_def {r : ℕ} (μ : Fin r → ℝ) : eigLoss μ = - ∑ k, μ k := rfl

/-- Subspace orthonormality and centering penalty
$\mathcal{L}_{\mathrm{sub}} = \sum_{k=1}^r (\frac{1}{N} \mathbf{1}^\top \widehat{\phi}_k)^2 +
\sum_{k=1}^r (\frac{1}{N} \|\widehat{\phi}_k\|_2^2 - 1)^2 +
\eta \sum_{1 \le k < j \le r} (\frac{1}{N} \widehat{\phi}_k^\top \widehat{\phi}_j)^2$. -/
def subLoss (N r : ℕ) (η : ℝ) (Φ : Fin r → Fin N → ℝ) : ℝ :=
  ∑ k : Fin r, (empL2Inner N 1 (Φ k)) ^ 2 +
    ∑ k : Fin r, (empL2Inner N (Φ k) (Φ k) - 1) ^ 2 +
    η * ∑ k : Fin r, ∑ j : Fin r, if k < j then (empL2Inner N (Φ k) (Φ j)) ^ 2 else 0

/-- Unfolding formula for `subLoss`. -/
theorem subLoss_def (N r : ℕ) (η : ℝ) (Φ : Fin r → Fin N → ℝ) :
    subLoss N r η Φ =
      ∑ k : Fin r, (empL2Inner N 1 (Φ k)) ^ 2 +
        ∑ k : Fin r, (empL2Inner N (Φ k) (Φ k) - 1) ^ 2 +
        η * ∑ k : Fin r, ∑ j : Fin r, if k < j then (empL2Inner N (Φ k) (Φ j)) ^ 2 else 0 := rfl

private lemma upper_tri_sq_nonneg {N r : ℕ} (Φ : Fin r → Fin N → ℝ) (k j : Fin r) :
    0 ≤ if k < j then (empL2Inner N (Φ k) (Φ j)) ^ 2 else 0 := by
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

/-- `subLoss` is nonnegative whenever `0 ≤ η`. -/
theorem subLoss_nonneg (N r : ℕ) {η : ℝ} (hη : 0 ≤ η) (Φ : Fin r → Fin N → ℝ) :
    0 ≤ subLoss N r η Φ := by
  rw [subLoss_def]
  exact add_nonneg
    (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (mul_nonneg hη (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦
      upper_tri_sq_nonneg Φ k j))

/-- `subLoss` vanishes on any empirically orthonormal system `Φ`. -/
theorem subLoss_eq_zero_of_isEmpOrthonormal {N r : ℕ} (η : ℝ) {Φ : Fin r → Fin N → ℝ}
    (hΦ : IsEmpOrthonormal N r Φ) :
    subLoss N r η Φ = 0 := by
  rcases hΦ with ⟨hmean, hnorm, horth⟩
  have h3 : (∑ k : Fin r, ∑ j : Fin r,
      if k < j then (empL2Inner N (Φ k) (Φ j)) ^ 2 else 0) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with hkj
    · rw [horth k j (ne_of_lt hkj), sq, zero_mul]
    · rfl
  simp [subLoss_def, hmean, hnorm, h3]

/-- For `0 < η`, `subLoss N r η Φ = 0` holds if and only if `IsEmpOrthonormal N r Φ`. -/
theorem subLoss_eq_zero_iff {N r : ℕ} {η : ℝ} (hη : 0 < η) (Φ : Fin r → Fin N → ℝ) :
    subLoss N r η Φ = 0 ↔ IsEmpOrthonormal N r Φ := by
  refine ⟨fun h0 ↦ ?_, subLoss_eq_zero_of_isEmpOrthonormal η⟩
  rw [subLoss_def] at h0
  have hs1 : 0 ≤ ∑ k : Fin r, (empL2Inner N 1 (Φ k)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hs2 : 0 ≤ ∑ k : Fin r, (empL2Inner N (Φ k) (Φ k) - 1) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hs3 : 0 ≤ ∑ k : Fin r, ∑ j : Fin r,
      if k < j then (empL2Inner N (Φ k) (Φ j)) ^ 2 else 0 :=
    Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦ upper_tri_sq_nonneg Φ k j
  have hm3 : 0 ≤ η * ∑ k : Fin r, ∑ j : Fin r,
      if k < j then (empL2Inner N (Φ k) (Φ j)) ^ 2 else 0 := mul_nonneg hη.le hs3
  have hz1 : ∑ k : Fin r, (empL2Inner N 1 (Φ k)) ^ 2 = 0 := by linarith
  have hz2 : ∑ k : Fin r, (empL2Inner N (Φ k) (Φ k) - 1) ^ 2 = 0 := by linarith
  have hz3 : (∑ k : Fin r, ∑ j : Fin r,
      if k < j then (empL2Inner N (Φ k) (Φ j)) ^ 2 else 0) = 0 :=
    (mul_eq_zero.mp (by linarith)).resolve_left hη.ne'
  refine ⟨fun k ↦ sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ ↦ sq_nonneg _)).mp hz1 k (Finset.mem_univ k)),
    fun k ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ ↦ sq_nonneg _)).mp hz2 k (Finset.mem_univ k))), fun k j hkj ↦ ?_⟩
  have hpair (a b : Fin r) (hab : a < b) : empL2Inner N (Φ a) (Φ b) = 0 := by
    have ha := (Finset.sum_eq_zero_iff_of_nonneg
      (fun x _ ↦ Finset.sum_nonneg fun y _ ↦ upper_tri_sq_nonneg Φ x y)).mp hz3 a
      (Finset.mem_univ a)
    have hb := (Finset.sum_eq_zero_iff_of_nonneg
      (fun y _ ↦ upper_tri_sq_nonneg Φ a y)).mp ha b (Finset.mem_univ b)
    split_ifs at hb
    exact sq_eq_zero_iff.mp hb
  rcases lt_trichotomy k j with hlt | rfl | hgt
  · exact hpair k j hlt
  · exact (hkj rfl).elim
  · rw [empL2Inner_comm]; exact hpair j k hgt

/-- RKHS norm penalty $\mathcal{L}_{\mathrm{RKHS}}^{(k)} = a_k^\top W_\beta a_k$. -/
def rkhsLoss {p : ℕ} (W : Matrix (Fin p) (Fin p) ℝ) (a : Fin p → ℝ) : ℝ :=
  a ⬝ᵥ (W *ᵥ a)

/-- Unfolding formula for `rkhsLoss`. -/
theorem rkhsLoss_def {p : ℕ} (W : Matrix (Fin p) (Fin p) ℝ) (a : Fin p → ℝ) :
    rkhsLoss W a = a ⬝ᵥ (W *ᵥ a) := rfl

/-- `rkhsLoss W a` is nonnegative whenever `W.PosSemidef`. -/
theorem rkhsLoss_nonneg_of_posSemidef {p : ℕ} {W : Matrix (Fin p) (Fin p) ℝ}
    (hW : W.PosSemidef) (a : Fin p → ℝ) :
    0 ≤ rkhsLoss W a := by
  simpa only [rkhsLoss_def, star_trivial] using hW.dotProduct_mulVec_nonneg a

/-- Exact RKHS squared-norm identity
$a^\top W a = \|\sum_{m=1}^p a_m k(z_m, \cdot)\|_{\mathcal{H}_k}^2$. -/
theorem rkhsLoss_eq_norm_sq_landmarkElem {X : Type*} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {p : ℕ}
    (z : Fin p → X) (a : Fin p → ℝ) :
    rkhsLoss (nystromW (fun u v ↦ RKHS.kernel H u v 1) z) a = ‖landmarkElem H z a‖ ^ 2 := by
  rw [rkhsLoss_def, ← inner_landmarkElem z a a, real_inner_self_eq_norm_sq]

/-- Generator / PDE residual loss
$\mathcal{L}_{\mathrm{PDE}}^{(k)} = \frac{1}{N} \sum_{i=1}^N ((G_h \widehat{\phi}_k)_i +
\widehat{\lambda}_k (\widehat{\phi}_k)_i)^2$. -/
def pdeLoss (N : ℕ) (Gϕ ϕ : Fin N → ℝ) (lamHat : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i, (Gϕ i + lamHat * ϕ i) ^ 2

/-- Unfolding formula for `pdeLoss`. -/
theorem pdeLoss_def (N : ℕ) (Gϕ ϕ : Fin N → ℝ) (lamHat : ℝ) :
    pdeLoss N Gϕ ϕ lamHat = (N : ℝ)⁻¹ * ∑ i, (Gϕ i + lamHat * ϕ i) ^ 2 := rfl

/-- `pdeLoss` is nonnegative. -/
theorem pdeLoss_nonneg (N : ℕ) (Gϕ ϕ : Fin N → ℝ) (lamHat : ℝ) :
    0 ≤ pdeLoss N Gϕ ϕ lamHat := by
  rw [pdeLoss_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Total variational outer-loop objective combining spectral, subspace, RKHS, PDE residual,
and simplex regularization losses. -/
def totalObjective {N r p L : ℕ} (τ α γ ζ ρ η : ℝ)
    (μ : Fin r → ℝ) (Φ : Fin r → Fin N → ℝ)
    (W : Matrix (Fin p) (Fin p) ℝ) (A : Fin r → Fin p → ℝ)
    (GΦ : Fin r → Fin N → ℝ) (lamHat : Fin r → ℝ)
    (Ω : (Fin L → ℝ) → ℝ) (β : Fin L → ℝ) : ℝ :=
  τ * eigLoss μ + α * subLoss N r η Φ +
    γ * ∑ k : Fin r, rkhsLoss W (A k) +
    ζ * ∑ k : Fin r, pdeLoss N (GΦ k) (Φ k) (lamHat k) +
    ρ * Ω β

/-- Unfolding formula for `totalObjective`. -/
theorem totalObjective_def {N r p L : ℕ} (τ α γ ζ ρ η : ℝ)
    (μ : Fin r → ℝ) (Φ : Fin r → Fin N → ℝ)
    (W : Matrix (Fin p) (Fin p) ℝ) (A : Fin r → Fin p → ℝ)
    (GΦ : Fin r → Fin N → ℝ) (lamHat : Fin r → ℝ)
    (Ω : (Fin L → ℝ) → ℝ) (β : Fin L → ℝ) :
    totalObjective τ α γ ζ ρ η μ Φ W A GΦ lamHat Ω β =
      τ * eigLoss μ + α * subLoss N r η Φ +
        γ * ∑ k : Fin r, rkhsLoss W (A k) +
        ζ * ∑ k : Fin r, pdeLoss N (GΦ k) (Φ k) (lamHat k) +
        ρ * Ω β := rfl

/-- Closed-form Rayleigh generator estimate
$\widehat{\lambda} = -\langle \phi, G_h \phi \rangle / \langle \phi, \phi \rangle$. -/
def rayleighGeneratorEst {N : ℕ} (ϕ g : Fin N → ℝ) : ℝ :=
  - ((ϕ ⬝ᵥ g) / (ϕ ⬝ᵥ ϕ))

/-- Unfolding formula for `rayleighGeneratorEst`. -/
theorem rayleighGeneratorEst_def {N : ℕ} (ϕ g : Fin N → ℝ) :
    rayleighGeneratorEst ϕ g = - ((ϕ ⬝ᵥ g) / (ϕ ⬝ᵥ ϕ)) := rfl

/-- Exact completing-the-square decomposition of the empirical PDE residual around
`rayleighGeneratorEst ϕ g`. -/
theorem pdeLoss_eq_min_add_sq (N : ℕ) (ϕ g : Fin N → ℝ) (lam : ℝ) :
    pdeLoss N g ϕ lam =
      pdeLoss N g ϕ (rayleighGeneratorEst ϕ g) +
        (N : ℝ)⁻¹ * (ϕ ⬝ᵥ ϕ) * (lam - rayleighGeneratorEst ϕ g) ^ 2 := by
  by_cases hϕ : ϕ = 0
  · subst hϕ; simp [pdeLoss_def, rayleighGeneratorEst_def]
  · have hpos : 0 < ϕ ⬝ᵥ ϕ := by
      simpa only [star_trivial] using Matrix.dotProduct_star_self_pos_iff.mpr hϕ
    have hne : ϕ ⬝ᵥ ϕ ≠ 0 := hpos.ne'
    set l0 := rayleighGeneratorEst ϕ g
    have horth : ∑ i : Fin N, ϕ i * (g i + l0 * ϕ i) = 0 := by
      have hsum : ∑ i : Fin N, ϕ i * (g i + l0 * ϕ i) = (ϕ ⬝ᵥ g) + l0 * (ϕ ⬝ᵥ ϕ) := by
        simp only [dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsum]; dsimp only [l0]; rw [rayleighGeneratorEst_def]; field_simp [hne]; ring
    have hdiff : ∑ i : Fin N, (g i + lam * ϕ i) ^ 2 =
        ∑ i : Fin N, (g i + l0 * ϕ i) ^ 2 + (ϕ ⬝ᵥ ϕ) * (lam - l0) ^ 2 := by
      have hterm : ∀ i : Fin N, (g i + lam * ϕ i) ^ 2 =
          (g i + l0 * ϕ i) ^ 2 + 2 * (lam - l0) * (ϕ i * (g i + l0 * ϕ i)) +
            (lam - l0) ^ 2 * (ϕ i * ϕ i) := fun i ↦ by ring
      simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, horth, mul_zero, add_zero]
      congr 1; rw [dotProduct, mul_comm]
    rw [pdeLoss_def, pdeLoss_def, hdiff, mul_add, mul_assoc]

/-- `rayleighGeneratorEst ϕ g` is a global minimizer of $\lambda \mapsto \frac{1}{N}
\|g + \lambda \phi\|_2^2$ over $\mathbb{R}$. -/
theorem isMinOn_rayleighGeneratorEst (N : ℕ) (ϕ g : Fin N → ℝ) :
    IsMinOn (fun lam ↦ pdeLoss N g ϕ lam) Set.univ (rayleighGeneratorEst ϕ g) := by
  rw [isMinOn_univ_iff]; intro lam
  rw [pdeLoss_eq_min_add_sq N ϕ g lam]
  have hnn : 0 ≤ ϕ ⬝ᵥ ϕ := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  exact le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) hnn) (sq_nonneg _))

/-- Uniqueness of the global minimizer of $\lambda \mapsto \frac{1}{N}\|g + \lambda \phi\|_2^2$
when `0 < N` and `ϕ ≠ 0`. -/
theorem rayleighGeneratorEst_unique_min {N : ℕ} (hN : 0 < N) {ϕ : Fin N → ℝ} (hϕ : ϕ ≠ 0)
    (g : Fin N → ℝ) {lam : ℝ}
    (hmin : IsMinOn (fun t ↦ pdeLoss N g ϕ t) Set.univ lam) :
    lam = rayleighGeneratorEst ϕ g := by
  have hle : pdeLoss N g ϕ lam ≤ pdeLoss N g ϕ (rayleighGeneratorEst ϕ g) := hmin (Set.mem_univ _)
  rw [pdeLoss_eq_min_add_sq N ϕ g lam] at hle
  have hrem_le : (N : ℝ)⁻¹ * (ϕ ⬝ᵥ ϕ) * (lam - rayleighGeneratorEst ϕ g) ^ 2 ≤ 0 := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hN)
  have hϕ_pos : 0 < ϕ ⬝ᵥ ϕ := by
    simpa only [star_trivial] using Matrix.dotProduct_star_self_pos_iff.mpr hϕ
  have hsq_le : (lam - rayleighGeneratorEst ϕ g) ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right hrem_le (mul_pos hN_pos hϕ_pos)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _)))

/-- Characterization of global minimizers of the empirical PDE residual loss over $\mathbb{R}$
when `0 < N` and `ϕ ≠ 0`. -/
theorem isMinOn_pdeLoss_iff_eq_rayleighGeneratorEst {N : ℕ} (hN : 0 < N)
    {ϕ : Fin N → ℝ} (hϕ : ϕ ≠ 0) (g : Fin N → ℝ) (lam : ℝ) :
    IsMinOn (fun t ↦ pdeLoss N g ϕ t) Set.univ lam ↔ lam = rayleighGeneratorEst ϕ g :=
  ⟨rayleighGeneratorEst_unique_min hN hϕ g, fun h ↦ h ▸ isMinOn_rayleighGeneratorEst N ϕ g⟩

end ObjectivesAndRayleigh

/-! ### 6. Lipschitz Continuity and Uniform Positive Definiteness -/

section StabilityAndPosDef

private lemma spectralNorm_sum_le {ι m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (s : Finset ι) (f : ι → Matrix m n ℝ) :
    Matrix.spectralNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Matrix.spectralNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (Matrix.spectralNorm_add_le _ _).trans (by gcongr)

private lemma spectralNorm_weighted_sum_le {L : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (c : Fin L → ℝ) (A : Fin L → Matrix m n ℝ) {M : ℝ}
    (hA : ∀ ℓ, Matrix.spectralNorm (A ℓ) ≤ M) :
    Matrix.spectralNorm (∑ ℓ, c ℓ • A ℓ) ≤ M * l1Norm c := by
  calc Matrix.spectralNorm (∑ ℓ, c ℓ • A ℓ)
      ≤ ∑ ℓ, Matrix.spectralNorm (c ℓ • A ℓ) := spectralNorm_sum_le Finset.univ _
    _ = ∑ ℓ, |c ℓ| * Matrix.spectralNorm (A ℓ) := by simp only [Matrix.spectralNorm_smul]
    _ ≤ ∑ ℓ, |c ℓ| * M :=
        Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_left (hA ℓ) (abs_nonneg (c ℓ))
    _ = M * l1Norm c := by rw [← Finset.sum_mul, mul_comm, l1Norm_def]

private lemma spectralNorm_gram_sub_le {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] (A B : Matrix m n ℝ) :
    Matrix.spectralNorm (Aᵀ * A - Bᵀ * B) ≤
      (Matrix.spectralNorm A + Matrix.spectralNorm B) * Matrix.spectralNorm (A - B) := by
  classical
  have hsplit : Aᵀ * A - Bᵀ * B = Aᵀ * (A - B) + (A - B)ᵀ * B := by
    rw [Matrix.mul_sub, Matrix.transpose_sub, Matrix.sub_mul]; abel
  rw [hsplit]
  calc Matrix.spectralNorm (Aᵀ * (A - B) + (A - B)ᵀ * B)
      ≤ Matrix.spectralNorm (Aᵀ * (A - B)) + Matrix.spectralNorm ((A - B)ᵀ * B) :=
        Matrix.spectralNorm_add_le _ _
    _ ≤ Matrix.spectralNorm Aᵀ * Matrix.spectralNorm (A - B) +
          Matrix.spectralNorm (A - B)ᵀ * Matrix.spectralNorm B :=
        add_le_add (Matrix.spectralNorm_mul_le _ _) (Matrix.spectralNorm_mul_le _ _)
    _ = (Matrix.spectralNorm A + Matrix.spectralNorm B) * Matrix.spectralNorm (A - B) := by
        rw [Matrix.spectralNorm_transpose, Matrix.spectralNorm_transpose]; ring

private lemma lipschitz_scaled_gram {L N : ℕ} {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] (hN : 0 < N) (A : Fin L → Matrix m n ℝ)
    {β β' : Fin L → ℝ} (hβ : β ∈ simplex L) (hβ' : β' ∈ simplex L)
    {M : ℝ} (hM : 0 ≤ M) (hA : ∀ ℓ, Matrix.spectralNorm (A ℓ) ≤ M) :
    Matrix.spectralNorm
        (((N : ℝ)⁻¹) • ((∑ ℓ, β ℓ • A ℓ)ᵀ * (∑ ℓ, β ℓ • A ℓ)) -
          ((N : ℝ)⁻¹) • ((∑ ℓ, β' ℓ • A ℓ)ᵀ * (∑ ℓ, β' ℓ • A ℓ))) ≤
      (2 * M ^ 2 / (N : ℝ)) * l1Norm (β - β') := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set Sβ := ∑ ℓ, β ℓ • A ℓ
  set Sβ' := ∑ ℓ, β' ℓ • A ℓ
  have hSβ : Matrix.spectralNorm Sβ ≤ M := by
    simpa only [l1Norm_of_mem_simplex hβ, mul_one] using spectralNorm_weighted_sum_le β A hA
  have hSβ' : Matrix.spectralNorm Sβ' ≤ M := by
    simpa only [l1Norm_of_mem_simplex hβ', mul_one] using spectralNorm_weighted_sum_le β' A hA
  have hdiff : Sβ - Sβ' = ∑ ℓ, (β ℓ - β' ℓ) • A ℓ := by
    simp only [Sβ, Sβ', ← Finset.sum_sub_distrib, sub_smul]
  have hSdiff : Matrix.spectralNorm (Sβ - Sβ') ≤ M * l1Norm (β - β') := by
    rw [hdiff]; exact spectralNorm_weighted_sum_le (β - β') A hA
  rw [← smul_sub, Matrix.spectralNorm_smul, abs_of_nonneg (inv_nonneg.mpr hN_pos.le)]
  calc (N : ℝ)⁻¹ * Matrix.spectralNorm (Sβᵀ * Sβ - Sβ'ᵀ * Sβ')
      ≤ (N : ℝ)⁻¹ * ((Matrix.spectralNorm Sβ + Matrix.spectralNorm Sβ') *
          Matrix.spectralNorm (Sβ - Sβ')) :=
        mul_le_mul_of_nonneg_left (spectralNorm_gram_sub_le Sβ Sβ') (inv_nonneg.mpr hN_pos.le)
    _ ≤ (N : ℝ)⁻¹ * ((M + M) * (M * l1Norm (β - β'))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (add_le_add hSβ hSβ') hSdiff
            (Matrix.spectralNorm_nonneg _) (add_nonneg hM hM))
          (inv_nonneg.mpr hN_pos.le)
    _ = (2 * M ^ 2 / (N : ℝ)) * l1Norm (β - β') := by ring

/-- Spectral-norm Lipschitz bound for the mixture cross-kernel matrix `mixC`. -/
theorem spectralNorm_mixC_sub_le {X : Type*} {L N p : ℕ} (k : Fin L → X → X → ℝ)
    (x : Fin N → X) (z : Fin p → X) (β β' : Fin L → ℝ) {M_C : ℝ}
    (hC : ∀ ℓ, Matrix.spectralNorm (nystromC (k ℓ) x z) ≤ M_C) :
    Matrix.spectralNorm (mixC k x z β - mixC k x z β') ≤ M_C * l1Norm (β - β') := by
  have hdiff : mixC k x z β - mixC k x z β' =
      ∑ ℓ, (β ℓ - β' ℓ) • nystromC (k ℓ) x z := by
    simp only [mixC_def, ← Finset.sum_sub_distrib, sub_smul]
  rw [hdiff]; exact spectralNorm_weighted_sum_le (β - β') (fun ℓ ↦ nystromC (k ℓ) x z) hC

/-- Spectral-norm Lipschitz bound for the mixture derivative cross-matrix `mixJ`. -/
theorem spectralNorm_mixJ_sub_le {L N d p : ℕ} (dk : Fin L → Fin N → Fin d → Fin p → ℝ)
    (β β' : Fin L → ℝ) {M_J : ℝ}
    (hJ : ∀ ℓ, Matrix.spectralNorm (nystromJ (dk ℓ)) ≤ M_J) :
    Matrix.spectralNorm (mixJ dk β - mixJ dk β') ≤ M_J * l1Norm (β - β') := by
  have hdiff : mixJ dk β - mixJ dk β' = ∑ ℓ, (β ℓ - β' ℓ) • nystromJ (dk ℓ) := by
    simp only [mixJ_def, ← Finset.sum_sub_distrib, sub_smul]
  rw [hdiff]; exact spectralNorm_weighted_sum_le (β - β') (fun ℓ ↦ nystromJ (dk ℓ)) hJ

/-- Spectral-norm Lipschitz bound for the mixture landmark Gram matrix `mixW`. -/
theorem spectralNorm_mixW_sub_le {X : Type*} {L p : ℕ} (k : Fin L → X → X → ℝ)
    (z : Fin p → X) (β β' : Fin L → ℝ) {M_W : ℝ}
    (hW : ∀ ℓ, Matrix.spectralNorm (nystromW (k ℓ) z) ≤ M_W) :
    Matrix.spectralNorm (mixW k z β - mixW k z β') ≤ M_W * l1Norm (β - β') := by
  have hdiff : mixW k z β - mixW k z β' = ∑ ℓ, (β ℓ - β' ℓ) • nystromW (k ℓ) z := by
    simp only [mixW_def, ← Finset.sum_sub_distrib, sub_smul]
  rw [hdiff]; exact spectralNorm_weighted_sum_le (β - β') (fun ℓ ↦ nystromW (k ℓ) z) hW

/-- Lipschitz continuity of the Nyström empirical covariance matrix $\widehat{\Sigma}_\beta^{(p)}$
on $\Delta_L$:
$\|\widehat{\Sigma}_\beta^{(p)} - \widehat{\Sigma}_{\beta'}^{(p)}\|_2 \le
\frac{2 M_C^2}{N} \|\beta - \beta'\|_1$. -/
theorem lipschitz_mixSigma {X : Type*} {L N p : ℕ} (hN : 0 < N)
    (k : Fin L → X → X → ℝ) (x : Fin N → X) (z : Fin p → X)
    {β β' : Fin L → ℝ} (hβ : β ∈ simplex L) (hβ' : β' ∈ simplex L)
    {M_C : ℝ} (hMC : 0 ≤ M_C) (hC : ∀ ℓ, Matrix.spectralNorm (nystromC (k ℓ) x z) ≤ M_C) :
    Matrix.spectralNorm (mixSigma N k x z β - mixSigma N k x z β') ≤
      (2 * M_C ^ 2 / (N : ℝ)) * l1Norm (β - β') :=
  lipschitz_scaled_gram hN (fun ℓ ↦ nystromC (k ℓ) x z) hβ hβ' hMC hC

/-- Lipschitz continuity of the unregularized Nyström Dirichlet matrix $\widehat{L}_\beta^{(p)}$
on $\Delta_L$:
$\|\widehat{L}_\beta^{(p)} - \widehat{L}_{\beta'}^{(p)}\|_2 \le
\frac{2 M_J^2}{N} \|\beta - \beta'\|_1$. -/
theorem lipschitz_mixL {L N d p : ℕ} (hN : 0 < N)
    (dk : Fin L → Fin N → Fin d → Fin p → ℝ)
    {β β' : Fin L → ℝ} (hβ : β ∈ simplex L) (hβ' : β' ∈ simplex L)
    {M_J : ℝ} (hMJ : 0 ≤ M_J) (hJ : ∀ ℓ, Matrix.spectralNorm (nystromJ (dk ℓ)) ≤ M_J) :
    Matrix.spectralNorm (mixL N dk β - mixL N dk β') ≤
      (2 * M_J ^ 2 / (N : ℝ)) * l1Norm (β - β') :=
  lipschitz_scaled_gram hN (fun ℓ ↦ nystromJ (dk ℓ)) hβ hβ' hMJ hJ

/-- Lipschitz continuity of the regularized Nyström Dirichlet matrix
$\widehat{L}_{\beta,\lambda}^{(p)}$ on $\Delta_L$:
$\|\widehat{L}_{\beta,\lambda}^{(p)} - \widehat{L}_{\beta',\lambda}^{(p)}\|_2 \le
\left(\frac{2 M_J^2}{N} + \lambda M_W\right) \|\beta - \beta'\|_1$. -/
theorem lipschitz_mixLReg {X : Type*} {L N d p : ℕ} (hN : 0 < N)
    (k : Fin L → X → X → ℝ) (z : Fin p → X)
    (dk : Fin L → Fin N → Fin d → Fin p → ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam)
    {β β' : Fin L → ℝ} (hβ : β ∈ simplex L) (hβ' : β' ∈ simplex L)
    {M_J M_W : ℝ} (hMJ : 0 ≤ M_J)
    (hJ : ∀ ℓ, Matrix.spectralNorm (nystromJ (dk ℓ)) ≤ M_J)
    (hW : ∀ ℓ, Matrix.spectralNorm (nystromW (k ℓ) z) ≤ M_W) :
    Matrix.spectralNorm (mixLReg N k z dk lam β - mixLReg N k z dk lam β') ≤
      (2 * M_J ^ 2 / (N : ℝ) + lam * M_W) * l1Norm (β - β') := by
  have hsplit : mixLReg N k z dk lam β - mixLReg N k z dk lam β' =
      (mixL N dk β - mixL N dk β') + lam • (mixW k z β - mixW k z β') := by
    simp only [mixLReg_def, nystromLReg_def, mixL_def, smul_sub]; abel
  rw [hsplit]
  calc Matrix.spectralNorm ((mixL N dk β - mixL N dk β') + lam • (mixW k z β - mixW k z β'))
      ≤ Matrix.spectralNorm (mixL N dk β - mixL N dk β') +
          Matrix.spectralNorm (lam • (mixW k z β - mixW k z β')) :=
        Matrix.spectralNorm_add_le _ _
    _ = Matrix.spectralNorm (mixL N dk β - mixL N dk β') +
          lam * Matrix.spectralNorm (mixW k z β - mixW k z β') := by
        rw [Matrix.spectralNorm_smul, abs_of_nonneg hlam]
    _ ≤ (2 * M_J ^ 2 / (N : ℝ)) * l1Norm (β - β') + lam * (M_W * l1Norm (β - β')) :=
        add_le_add (lipschitz_mixL hN dk hβ hβ' hMJ hJ)
          (mul_le_mul_of_nonneg_left (spectralNorm_mixW_sub_le k z β β' hW) hlam)
    _ = (2 * M_J ^ 2 / (N : ℝ) + lam * M_W) * l1Norm (β - β') := by ring

/-- Uniform quadratic coercivity $\widehat{L}_{\beta,\lambda}^{(p)} \succeq \lambda \gamma I_p$
when $W_\beta \succeq \gamma I_p$ on $\Delta_L$ and $\lambda \ge 0$. -/
theorem uniform_quad_ge_mixLReg {X : Type*} {L N d p : ℕ}
    (k : Fin L → X → X → ℝ) (z : Fin p → X)
    (dk : Fin L → Fin N → Fin d → Fin p → ℝ)
    {lam γ : ℝ} (hlam : 0 ≤ lam)
    (hW : ∀ β ∈ simplex L, ∀ v : Fin p → ℝ, γ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (mixW k z β *ᵥ v))
    {β : Fin L → ℝ} (hβ : β ∈ simplex L) (v : Fin p → ℝ) :
    (lam * γ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (mixLReg N k z dk lam β *ᵥ v) := by
  have hL : 0 ≤ v ⬝ᵥ (mixL N dk β *ᵥ v) := by
    simpa only [star_trivial] using (posSemidef_mixL N dk β).dotProduct_mulVec_nonneg v
  rw [mixLReg_def, nystromLReg_def, ← mixL_def, Matrix.add_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul, mul_assoc]
  exact le_add_of_nonneg_of_le hL (mul_le_mul_of_nonneg_left (hW β hβ v) hlam)

/-- Uniform positive definiteness of $\widehat{L}_{\beta,\lambda}^{(p)}$ across $\Delta_L$
when $\lambda > 0$, $\gamma > 0$, $W_\ell^\top = W_\ell$, and $W_\beta \succeq \gamma I_p$. -/
theorem uniform_pd_mixLReg {X : Type*} {L N d p : ℕ}
    (k : Fin L → X → X → ℝ) (z : Fin p → X)
    (dk : Fin L → Fin N → Fin d → Fin p → ℝ)
    {lam γ : ℝ} (hlam : 0 < lam) (hγ : 0 < γ)
    (hW_symm : ∀ ℓ, (nystromW (k ℓ) z)ᵀ = nystromW (k ℓ) z)
    (hW : ∀ β ∈ simplex L, ∀ v : Fin p → ℝ, γ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (mixW k z β *ᵥ v))
    {β : Fin L → ℝ} (hβ : β ∈ simplex L) :
    (mixLReg N k z dk lam β).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact mixLReg_transpose N hW_symm dk lam β
  · simp only [star_trivial]
    have hv_pos : 0 < v ⬝ᵥ v := by
      simpa only [star_trivial] using Matrix.dotProduct_star_self_pos_iff.mpr hv
    exact lt_of_lt_of_le (mul_pos (mul_pos hlam hγ) hv_pos)
      (uniform_quad_ge_mixLReg k z dk hlam.le hW hβ v)

/-- Symmetric square root, inverse square root, and inverse of $\widehat{L}_{\beta,\lambda}^{(p)}$
with explicit spectral-norm bounds $\|(\widehat{L}_{\beta,\lambda}^{(p)})^{-1/2}\|_2 \le
(\lambda\gamma)^{-1/2}$ and $\|(\widehat{L}_{\beta,\lambda}^{(p)})^{-1}\|_2 \le
(\lambda\gamma)^{-1}$. -/
theorem exists_sqrt_inv_mixLReg {X : Type*} {L N d p : ℕ}
    (k : Fin L → X → X → ℝ) (z : Fin p → X)
    (dk : Fin L → Fin N → Fin d → Fin p → ℝ)
    {lam γ : ℝ} (hlam : 0 < lam) (hγ : 0 < γ)
    (hW_symm : ∀ ℓ, (nystromW (k ℓ) z)ᵀ = nystromW (k ℓ) z)
    (hW : ∀ β ∈ simplex L, ∀ v : Fin p → ℝ, γ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (mixW k z β *ᵥ v))
    {β : Fin L → ℝ} (hβ : β ∈ simplex L) :
    let S := mixLReg N k z dk lam β
    let α := Real.sqrt (lam * γ)
    ∃ S_sqrt S_inv_sqrt S_inv : Matrix (Fin p) (Fin p) ℝ,
      S_sqrtᵀ = S_sqrt ∧ S_inv_sqrtᵀ = S_inv_sqrt ∧ S * S_inv_sqrt = S_sqrt ∧
      S_inv * S_sqrt = S_inv_sqrt ∧ S_sqrt * S_inv_sqrt = 1 ∧ S_inv_sqrt * S_sqrt = 1 ∧
      S_inv_sqrtᵀ * S * S_inv_sqrt = 1 ∧ Matrix.spectralNorm S_inv_sqrt ≤ α⁻¹ ∧
      Matrix.spectralNorm S_inv ≤ α⁻¹ ^ 2 ∧
      (∀ v : EuclideanSpace ℝ (Fin p), α * ‖v‖ ≤ ‖S_sqrt.toEuclideanLin v‖) := by
  have hα : 0 < Real.sqrt (lam * γ) := Real.sqrt_pos.mpr (mul_pos hlam hγ)
  have hS_symm : (mixLReg N k z dk lam β)ᵀ = mixLReg N k z dk lam β :=
    mixLReg_transpose N hW_symm dk lam β
  have hS_quad : ∀ x : EuclideanSpace ℝ (Fin p),
      Real.sqrt (lam * γ) ^ 2 * ‖x‖ ^ 2 ≤ ⟪x, (mixLReg N k z dk lam β).toEuclideanLin x⟫_ℝ := by
    intro x
    rw [Real.sq_sqrt (mul_pos hlam hγ).le]
    have hnorm : ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
    have hinner : ⟪x, (mixLReg N k z dk lam β).toEuclideanLin x⟫_ℝ =
        x.ofLp ⬝ᵥ (mixLReg N k z dk lam β *ᵥ x.ofLp) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hnorm, hinner]
    exact uniform_quad_ge_mixLReg k z dk hlam.le hW hβ x.ofLp
  exact Matrix.exists_sqrt_inv_of_quad_ge hα hS_symm hS_quad

/-- Congruence equivalence between the generalized matrix pencil eigenproblem $A a = \mu S a$
and the standard symmetric eigenproblem $(S^{-1/2} A S^{-1/2}) (S^{1/2} a) = \mu (S^{1/2} a)$. -/
theorem pencilEigenpair_iff_symmEigenpair {p : ℕ}
    {A S S_sqrt S_inv_sqrt : Matrix (Fin p) (Fin p) ℝ}
    (hS_symm : Sᵀ = S) (hSs_symm : S_sqrtᵀ = S_sqrt) (hSis_symm : S_inv_sqrtᵀ = S_inv_sqrt)
    (hS_mul : S * S_inv_sqrt = S_sqrt)
    (hMul1 : S_sqrt * S_inv_sqrt = 1) (hMul2 : S_inv_sqrt * S_sqrt = 1)
    (μ : ℝ) (a : Fin p → ℝ) :
    Matrix.IsPencilEigenpair A S μ a ↔
      Matrix.IsPencilEigenpair (S_inv_sqrt * A * S_inv_sqrt) 1 μ (S_sqrt *ᵥ a) := by
  have hInvS : S_inv_sqrt * S = S_sqrt := by
    rw [← hSs_symm, ← hS_mul, Matrix.transpose_mul, hSis_symm, hS_symm]
  have hSq : S_sqrt * S_sqrt = S := by
    calc S_sqrt * S_sqrt = S_sqrt * (S_inv_sqrt * S) := by rw [hInvS]
      _ = (S_sqrt * S_inv_sqrt) * S := (Matrix.mul_assoc _ _ _).symm
      _ = S := by rw [hMul1, Matrix.one_mul]
  have hconj : (S_inv_sqrt * A * S_inv_sqrt) *ᵥ (S_sqrt *ᵥ a) = S_inv_sqrt *ᵥ (A *ᵥ a) := by
    rw [Matrix.mulVec_mulVec a (S_inv_sqrt * A * S_inv_sqrt) S_sqrt,
      Matrix.mul_assoc (S_inv_sqrt * A) S_inv_sqrt S_sqrt, hMul2, Matrix.mul_one,
      ← Matrix.mulVec_mulVec a S_inv_sqrt A]
  rw [Matrix.isPencilEigenpair_iff, Matrix.isPencilEigenpair_iff, hconj, Matrix.one_mulVec]
  constructor
  · rintro ⟨ha, heig⟩
    refine ⟨fun hzero ↦ ha ?_, ?_⟩
    · calc a = (1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ a := (Matrix.one_mulVec a).symm
        _ = (S_inv_sqrt * S_sqrt) *ᵥ a := by rw [hMul2]
        _ = S_inv_sqrt *ᵥ (S_sqrt *ᵥ a) := (Matrix.mulVec_mulVec a S_inv_sqrt S_sqrt).symm
        _ = 0 := by rw [hzero, Matrix.mulVec_zero]
    · rw [heig, Matrix.mulVec_smul, Matrix.mulVec_mulVec a S_inv_sqrt S, hInvS]
  · rintro ⟨hsa, heig⟩
    refine ⟨fun ha ↦ hsa (by rw [ha, Matrix.mulVec_zero]), ?_⟩
    calc A *ᵥ a = (1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ (A *ᵥ a) := (Matrix.one_mulVec _).symm
      _ = (S_sqrt * S_inv_sqrt) *ᵥ (A *ᵥ a) := by rw [hMul1]
      _ = S_sqrt *ᵥ (S_inv_sqrt *ᵥ (A *ᵥ a)) :=
          (Matrix.mulVec_mulVec (A *ᵥ a) S_sqrt S_inv_sqrt).symm
      _ = S_sqrt *ᵥ (μ • (S_sqrt *ᵥ a)) := by rw [heig]
      _ = μ • ((S_sqrt * S_sqrt) *ᵥ a) := by
          rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec a S_sqrt S_sqrt]
      _ = μ • (S *ᵥ a) := by rw [hSq]

/-- Well-posedness and symmetric reduction of the mixture Nyström generalized eigenproblem
$\widehat{\Sigma}_\beta^{(p)} a = \mu\,\widehat{L}_{\beta,\lambda}^{(p)} a$ across $\Delta_L$. -/
theorem exists_symm_reduction_mixLReg {X : Type*} {L N d p : ℕ}
    (k : Fin L → X → X → ℝ) (x : Fin N → X) (z : Fin p → X)
    (dk : Fin L → Fin N → Fin d → Fin p → ℝ)
    {lam γ : ℝ} (hlam : 0 < lam) (hγ : 0 < γ)
    (hW_symm : ∀ ℓ, (nystromW (k ℓ) z)ᵀ = nystromW (k ℓ) z)
    (hW : ∀ β ∈ simplex L, ∀ v : Fin p → ℝ, γ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (mixW k z β *ᵥ v))
    {β : Fin L → ℝ} (hβ : β ∈ simplex L) :
    let S := mixLReg N k z dk lam β
    ∃ S_sqrt S_inv_sqrt : Matrix (Fin p) (Fin p) ℝ,
      S_sqrtᵀ = S_sqrt ∧ S_inv_sqrtᵀ = S_inv_sqrt ∧
      (S_inv_sqrt * mixSigma N k x z β * S_inv_sqrt)ᵀ =
        S_inv_sqrt * mixSigma N k x z β * S_inv_sqrt ∧
      Matrix.spectralNorm S_inv_sqrt ≤ (Real.sqrt (lam * γ))⁻¹ ∧
      ∀ (μ : ℝ) (a : Fin p → ℝ),
        Matrix.IsPencilEigenpair (mixSigma N k x z β) S μ a ↔
          Matrix.IsPencilEigenpair (S_inv_sqrt * mixSigma N k x z β * S_inv_sqrt) 1 μ
            (S_sqrt *ᵥ a) := by
  obtain ⟨S_sqrt, S_inv_sqrt, _, hSs_symm, hSis_symm, hS_mul, _, hMul1, hMul2, _,
    hNorm, _, _⟩ := exists_sqrt_inv_mixLReg k z dk hlam hγ hW_symm hW hβ
  have hS_symm : (mixLReg N k z dk lam β)ᵀ = mixLReg N k z dk lam β :=
    mixLReg_transpose N hW_symm dk lam β
  refine ⟨S_sqrt, S_inv_sqrt, hSs_symm, hSis_symm, ?_, hNorm, ?_⟩
  · simp [Matrix.transpose_mul, hSis_symm, Matrix.mul_assoc]
  · intro μ a
    exact pencilEigenpair_iff_symmEigenpair hS_symm hSs_symm hSis_symm hS_mul hMul1 hMul2 μ a

/-- Every generalized eigenpair $(\mu, a)$ of $(\widehat{\Sigma}_\beta^{(p)},
\widehat{L}_{\beta,\lambda}^{(p)})$ satisfies the Rayleigh quotient formula and $\mu \ge 0$. -/
theorem mixPencilEigenpair_eq_rayleigh_div {X : Type*} {L N d p : ℕ}
    (k : Fin L → X → X → ℝ) (x : Fin N → X) (z : Fin p → X)
    (dk : Fin L → Fin N → Fin d → Fin p → ℝ)
    {lam γ : ℝ} (hlam : 0 < lam) (hγ : 0 < γ)
    (hW_symm : ∀ ℓ, (nystromW (k ℓ) z)ᵀ = nystromW (k ℓ) z)
    (hW : ∀ β ∈ simplex L, ∀ v : Fin p → ℝ, γ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (mixW k z β *ᵥ v))
    {β : Fin L → ℝ} (hβ : β ∈ simplex L) {μ : ℝ} {a : Fin p → ℝ}
    (heig : Matrix.IsPencilEigenpair (mixSigma N k x z β) (mixLReg N k z dk lam β) μ a) :
    μ = (a ⬝ᵥ (mixSigma N k x z β *ᵥ a)) / (a ⬝ᵥ (mixLReg N k z dk lam β *ᵥ a)) ∧ 0 ≤ μ := by
  have hpd := uniform_pd_mixLReg k z dk hlam hγ hW_symm hW hβ
  have hray := heig.eq_rayleigh_div_of_posDef hpd
  have hden : 0 < a ⬝ᵥ (mixLReg N k z dk lam β *ᵥ a) := by
    simpa only [star_trivial] using hpd.dotProduct_mulVec_pos heig.ne_zero
  have hnum : 0 ≤ a ⬝ᵥ (mixSigma N k x z β *ᵥ a) := by
    simpa only [star_trivial] using (posSemidef_mixSigma N k x z β).dotProduct_mulVec_nonneg a
  exact ⟨hray, hray ▸ div_nonneg hnum hden.le⟩

end StabilityAndPosDef

/-! ### 7. Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete `Fin 2` witness for the closed-form Rayleigh generator minimizer (`λ̂ = 2` with
zero PDE residual) and uniform simplex membership. -/
theorem rayleigh_and_simplex_fin_two_witness :
    (fun _ : Fin 2 ↦ (2 : ℝ)⁻¹) ∈ simplex 2 ∧
      rayleighGeneratorEst (![1, 2] : Fin 2 → ℝ) (![-2, -4] : Fin 2 → ℝ) = 2 ∧
      pdeLoss 2 (![-2, -4] : Fin 2 → ℝ) (![1, 2] : Fin 2 → ℝ) 2 = 0 := by
  refine ⟨uniform_mem_simplex (by omega), ?_, ?_⟩
  · simp only [rayleighGeneratorEst_def, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  · simp only [pdeLoss_def, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num

end Witnesses

end KernelizedDiffusionMaps
