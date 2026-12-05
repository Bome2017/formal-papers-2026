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

public import Papers.arxiv_2604_18402.NystromKDM
public import TauCeti.Analysis.InnerProductSpace.Projection.Gap
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import TauCeti.Analysis.InnerProductSpace.Projection.SinTheta
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Spectral Stability, Existence of Minimizers, and Residual Control for KDM

Formalization of Sections 4.3 and 4.4 of Othmane Aboussaad, Adam Miraoui, Boumediene Hamzi, and
Houman Owhadi, *Adaptive Kernel Selection for Kernelized Diffusion Maps* (`arXiv:2604.18402v1`),
covering:

1. **Lipschitz continuity of the symmetric reduced Nyström operator and spectral projectors**:
   matrix square-root and inverse square-root perturbation bounds via the Sylvester equation,
   explicit Lipschitz constant $C_0$ of $\beta \mapsto A_\beta =
   (\widehat{L}_{\beta,\lambda}^{(p)})^{-1/2} \widehat{\Sigma}_\beta^{(p)}
   (\widehat{L}_{\beta,\lambda}^{(p)})^{-1/2}$ on $\Delta_L$, Davis--Kahan $\sin\Theta$ spectral
   projector stability for leading $r$-dimensional eigenspaces, and Lipschitz continuity of
   $\beta \mapsto P_\beta$ under a uniform spectral gap $\delta > 0$.
2. **Existence of a global minimizer on $\Delta_L$**: Weierstrass attainment of continuous
   outer-loop variational objectives on the compact probability simplex $\Delta_L$ under
   positive definiteness of $\widehat{L}_{\beta,\lambda}^{(p)}$.
3. **Generator residual control**: Hilbert-space eigenspace distance bounds
   $\mathrm{dist}(\phi, \mathrm{span}\{e_m\}) \le \|\mathcal{G}\phi + \lambda_m\phi\| / \gamma_m$
   and cluster generalizations $\mathrm{dist}(\phi, \mathcal{E}_I) \le
   \|(\mathcal{G} + \lambda)\phi\| / \gamma_I$ for self-adjoint generators $\mathcal{G}$ with
   positive spectral gap.

## Main declarations

- **Symmetric reduced Nyström operator and square-root perturbation**:
  `KernelizedDiffusionMaps.symmReducedOp`,
  `KernelizedDiffusionMaps.symmReducedOp_transpose`,
  `KernelizedDiffusionMaps.isHermitian_symmReducedOp`,
  `KernelizedDiffusionMaps.posSemidef_symmReducedOp`,
  `KernelizedDiffusionMaps.quad_ge_of_posSemidef_sq_eq`,
  `KernelizedDiffusionMaps.quad_ge_of_posSemidef_mul_eq_one`,
  `KernelizedDiffusionMaps.spectralNorm_sqrt_sub_le`,
  `KernelizedDiffusionMaps.spectralNorm_inv_sqrt_sub_le`,
  `KernelizedDiffusionMaps.spectralNorm_symmReducedOp_sub_le`,
  `KernelizedDiffusionMaps.lipschitzConstSymmReducedOp`,
  `KernelizedDiffusionMaps.exists_posSemidef_sqrt_inv_mixLReg`,
  `KernelizedDiffusionMaps.lipschitz_symmReducedOp`,
  `KernelizedDiffusionMaps.canonicalSymmReducedOp`,
  `KernelizedDiffusionMaps.lipschitz_canonicalSymmReducedOp`.
- **Leading spectral subspaces and projector continuity**:
  `KernelizedDiffusionMaps.topSpectralSubspace`,
  `KernelizedDiffusionMaps.finrank_topSpectralSubspace_of_le`,
  `KernelizedDiffusionMaps.toEuclideanCLM_mem_topSpectralSubspace`,
  `KernelizedDiffusionMaps.le_inner_topSpectralSubspace`,
  `KernelizedDiffusionMaps.inner_orthogonal_topSpectralSubspace_le`,
  `KernelizedDiffusionMaps.davis_kahan_topSpectralSubspace`,
  `KernelizedDiffusionMaps.projector_continuity_symmReducedOp`,
  `KernelizedDiffusionMaps.projector_continuity_nystrom`.
- **Existence of a global minimizer on $\Delta_L$**:
  `KernelizedDiffusionMaps.exists_isMinOn_simplex`,
  `KernelizedDiffusionMaps.exists_global_minimizer_on_simplex`,
  `KernelizedDiffusionMaps.exists_global_minimizer_on_simplex_of_uniform_pd`,
  `KernelizedDiffusionMaps.exists_global_minimizer_totalObjective`.
- **Generator residual control**:
  `KernelizedDiffusionMaps.subspaceDist`,
  `KernelizedDiffusionMaps.subspaceDist_eq_infDist`,
  `KernelizedDiffusionMaps.subspaceDist_eq_norm_orthogonal`,
  `KernelizedDiffusionMaps.clusterEigenspace`,
  `KernelizedDiffusionMaps.residual_gap_cluster_set`,
  `KernelizedDiffusionMaps.residual_gap_cluster`,
  `KernelizedDiffusionMaps.residual_gap_cluster_at_member`,
  `KernelizedDiffusionMaps.residual_gap_single_mode`,
  `KernelizedDiffusionMaps.residual_gap_single_mode_unit`,
  `KernelizedDiffusionMaps.residual_gap_single_mode_sInf`,
  `KernelizedDiffusionMaps.residual_gap_cluster_sInf`.
- **Non-vacuity witnesses**:
  `KernelizedDiffusionMaps.spectralStability_fin_two_witness`.

## Source correspondence

Corresponds to `main_19042026.tex` (`arXiv:2604.18402v1`):
- Subsection `\label{subsec:theory-stability}` (`\label{thm:projector-continuity}`, lines 715–731):
  `symmReducedOp`, `lipschitzConstSymmReducedOp`, `lipschitz_symmReducedOp`,
  `canonicalSymmReducedOp`, `topSpectralSubspace`, `davis_kahan_topSpectralSubspace`,
  `projector_continuity_symmReducedOp`, `projector_continuity_nystrom`.
- Subsection `\label{subsec:theory-existence}`, Proposition `\label{prop:existence-minimizer}`
  (lines 734–744): `exists_isMinOn_simplex`, `exists_global_minimizer_on_simplex`,
  `exists_global_minimizer_on_simplex_of_uniform_pd`, `exists_global_minimizer_totalObjective`.
- Subsection `\label{subsec:theory-existence}`, Theorem `\label{thm:residual-gap}`
  (`\eqref{eq:residual-gap}`, lines 746–762): `subspaceDist`, `clusterEigenspace`,
  `residual_gap_cluster_set`, `residual_gap_cluster`, `residual_gap_cluster_at_member`,
  `residual_gap_single_mode`, `residual_gap_single_mode_unit`,
  `residual_gap_single_mode_sInf`, `residual_gap_cluster_sInf`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Matrix MatrixOrder

namespace KernelizedDiffusionMaps

/-! ### 1. Symmetric Reduced Nyström Operator and Square-Root Perturbation Bounds -/

section ReducedOperatorAndSqrt

/-- Symmetric reduced Nyström operator $S^{-1/2} \Sigma S^{-1/2}$ formed from a symmetric matrix
$\Sigma$ and an inverse square-root factor $S^{-1/2}$. -/
def symmReducedOp {p : ℕ} (SigmaMat S_inv_sqrt : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  S_inv_sqrt * SigmaMat * S_inv_sqrt

/-- Unfolding formula for `symmReducedOp`. -/
theorem symmReducedOp_def {p : ℕ} (SigmaMat S_inv_sqrt : Matrix (Fin p) (Fin p) ℝ) :
    symmReducedOp SigmaMat S_inv_sqrt = S_inv_sqrt * SigmaMat * S_inv_sqrt := rfl

/-- `symmReducedOp SigmaMat S_inv_sqrt` is symmetric whenever `SigmaMat` and `S_inv_sqrt` are
symmetric. -/
theorem symmReducedOp_transpose {p : ℕ} {SigmaMat S_inv_sqrt : Matrix (Fin p) (Fin p) ℝ}
    (hSigma : SigmaMatᵀ = SigmaMat) (hS : S_inv_sqrtᵀ = S_inv_sqrt) :
    (symmReducedOp SigmaMat S_inv_sqrt)ᵀ = symmReducedOp SigmaMat S_inv_sqrt := by
  simp only [symmReducedOp_def, Matrix.transpose_mul, hSigma, hS, Matrix.mul_assoc]

/-- `symmReducedOp SigmaMat S_inv_sqrt` is Hermitian whenever `SigmaMat` and `S_inv_sqrt` are
symmetric. -/
theorem isHermitian_symmReducedOp {p : ℕ} {SigmaMat S_inv_sqrt : Matrix (Fin p) (Fin p) ℝ}
    (hSigma : SigmaMatᵀ = SigmaMat) (hS : S_inv_sqrtᵀ = S_inv_sqrt) :
    (symmReducedOp SigmaMat S_inv_sqrt).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact symmReducedOp_transpose hSigma hS

/-- `symmReducedOp SigmaMat S_inv_sqrt` is positive semidefinite when `SigmaMat.PosSemidef` and
`S_inv_sqrt` is symmetric. -/
theorem posSemidef_symmReducedOp {p : ℕ} {SigmaMat S_inv_sqrt : Matrix (Fin p) (Fin p) ℝ}
    (hSigma : SigmaMat.PosSemidef) (hS : S_inv_sqrtᵀ = S_inv_sqrt) :
    (symmReducedOp SigmaMat S_inv_sqrt).PosSemidef := by
  have hconj : S_inv_sqrtᴴ = S_inv_sqrt := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hS]
  simpa only [symmReducedOp_def, hconj] using hSigma.conjTranspose_mul_mul_same S_inv_sqrt

/-- Spectral norm bound for `symmReducedOp SigmaMat S_inv_sqrt`. -/
theorem spectralNorm_symmReducedOp_le {p : ℕ} (SigmaMat S_inv_sqrt : Matrix (Fin p) (Fin p) ℝ) :
    Matrix.spectralNorm (symmReducedOp SigmaMat S_inv_sqrt) ≤
      Matrix.spectralNorm S_inv_sqrt ^ 2 * Matrix.spectralNorm SigmaMat := by
  rw [symmReducedOp_def]
  calc Matrix.spectralNorm (S_inv_sqrt * SigmaMat * S_inv_sqrt)
      ≤ Matrix.spectralNorm (S_inv_sqrt * SigmaMat) * Matrix.spectralNorm S_inv_sqrt :=
        Matrix.spectralNorm_mul_le _ _
    _ ≤ (Matrix.spectralNorm S_inv_sqrt * Matrix.spectralNorm SigmaMat) *
          Matrix.spectralNorm S_inv_sqrt :=
        mul_le_mul_of_nonneg_right (Matrix.spectralNorm_mul_le _ _)
          (Matrix.spectralNorm_nonneg _)
    _ = Matrix.spectralNorm S_inv_sqrt ^ 2 * Matrix.spectralNorm SigmaMat := by ring

private lemma inner_toEuclideanLin_symm {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : Mᵀ = M) (u v : EuclideanSpace ℝ (Fin p)) :
    ⟪M.toEuclideanLin u, v⟫_ℝ = ⟪u, M.toEuclideanLin v⟫_ℝ := by
  rw [Matrix.inner_toEuclideanLin_eq_inner_transpose, hM, real_inner_comm]

/-- Any positive-semidefinite square root `Q` (`Q * Q = S`) of a matrix `S` satisfying the
quadratic lower bound `α ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, S v⟫` inherits the linear quadratic lower bound
`α * ‖v‖ ^ 2 ≤ ⟪v, Q v⟫` for `0 ≤ α`. -/
theorem quad_ge_of_posSemidef_sq_eq {p : ℕ} {S Q : Matrix (Fin p) (Fin p) ℝ}
    {α : ℝ} (hα : 0 ≤ α) (hQ : Q.PosSemidef) (hSq : Q * Q = S)
    (hS : ∀ v : EuclideanSpace ℝ (Fin p), α ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, S.toEuclideanLin v⟫_ℝ) :
    ∀ v : EuclideanSpace ℝ (Fin p), α * ‖v‖ ^ 2 ≤ ⟪v, Q.toEuclideanLin v⟫_ℝ := by
  let hQh : Q.IsHermitian := hQ.isHermitian
  let hQs : Q.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hQh
  let b := hQs.eigenvectorBasis finrank_euclideanSpace
  let μ := hQs.eigenvalues finrank_euclideanSpace
  have hμ_nonneg : ∀ i, 0 ≤ μ i := fun i ↦ by
    simpa only [μ, Matrix.IsHermitian.eigenvalues₀] using hQ.eigenvalues₀_nonneg i
  have hμ_ge : ∀ i, α ≤ μ i := fun i ↦ by
    have hbi_norm : ‖b i‖ = 1 := b.orthonormal.1 i
    have hQbi : Q.toEuclideanLin (b i) = μ i • b i :=
      hQs.apply_eigenvectorBasis finrank_euclideanSpace i
    have hSbi : S.toEuclideanLin (b i) = μ i ^ 2 • b i := by
      rw [← hSq, Matrix.mul_toEuclideanLin_apply, hQbi, map_smul, hQbi, smul_smul, sq]
    have hq := hS (b i)
    rw [hSbi, inner_smul_right, real_inner_self_eq_norm_sq, hbi_norm, one_pow, mul_one,
      mul_one] at hq
    exact (sq_le_sq₀ hα (hμ_nonneg i)).mp hq
  intro v
  rw [real_inner_comm]
  have hdiag : RCLike.re ⟪Q.toEuclideanLin v, v⟫_ℝ =
      ∑ i, μ i * ‖b.repr v i‖ ^ 2 :=
    hQs.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace v
  change ⟪Q.toEuclideanLin v, v⟫_ℝ = ∑ i, μ i * ‖b.repr v i‖ ^ 2 at hdiag
  rw [hdiag]
  have hsum_norm : ∑ i, ‖b.repr v i‖ ^ 2 = ‖v‖ ^ 2 := by
    simp_rw [b.repr_apply_apply]
    exact b.sum_sq_norm_inner_right v
  calc α * ‖v‖ ^ 2 = ∑ i, α * ‖b.repr v i‖ ^ 2 := by rw [← Finset.mul_sum, hsum_norm]
    _ ≤ ∑ i, μ i * ‖b.repr v i‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hμ_ge i) (sq_nonneg _)

/-- Any positive-semidefinite matrix `Q` with right inverse `R` (`Q * R = 1`) bounded in spectral
norm by `α⁻¹` (`0 < α`) satisfies `α * ‖v‖ ^ 2 ≤ ⟪v, Q v⟫`. -/
theorem quad_ge_of_posSemidef_mul_eq_one {p : ℕ} {Q R : Matrix (Fin p) (Fin p) ℝ}
    {α : ℝ} (hα : 0 < α) (hQ : Q.PosSemidef) (hQR : Q * R = 1)
    (hR : Matrix.spectralNorm R ≤ α⁻¹) :
    ∀ v : EuclideanSpace ℝ (Fin p), α * ‖v‖ ^ 2 ≤ ⟪v, Q.toEuclideanLin v⟫_ℝ := by
  let hQh : Q.IsHermitian := hQ.isHermitian
  have hQ_symm : Qᵀ = Q := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hQh.eq]
  let hQs : Q.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hQh
  let b := hQs.eigenvectorBasis finrank_euclideanSpace
  let μ := hQs.eigenvalues finrank_euclideanSpace
  have hμ_nonneg : ∀ i, 0 ≤ μ i := fun i ↦ by
    simpa only [μ, Matrix.IsHermitian.eigenvalues₀] using hQ.eigenvalues₀_nonneg i
  have hμ_ge : ∀ i, α ≤ μ i := fun i ↦ by
    have hbi_norm : ‖b i‖ = 1 := b.orthonormal.1 i
    have hQbi : Q.toEuclideanLin (b i) = μ i • b i :=
      hQs.apply_eigenvectorBasis finrank_euclideanSpace i
    have hinner1 : ⟪b i, Q.toEuclideanLin (R.toEuclideanLin (b i))⟫_ℝ = 1 := by
      rw [← Matrix.mul_toEuclideanLin_apply, hQR]
      have h1 : (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin (b i) = b i := by
        ext j
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
      rw [h1, real_inner_self_eq_norm_sq, hbi_norm, one_pow]
    have hinner2 : ⟪b i, Q.toEuclideanLin (R.toEuclideanLin (b i))⟫_ℝ =
        μ i * ⟪b i, R.toEuclideanLin (b i)⟫_ℝ := by
      rw [← inner_toEuclideanLin_symm hQ_symm, hQbi, inner_smul_left, conj_trivial]
    have hcs : ⟪b i, R.toEuclideanLin (b i)⟫_ℝ ≤ α⁻¹ := by
      calc ⟪b i, R.toEuclideanLin (b i)⟫_ℝ
          ≤ ‖b i‖ * ‖R.toEuclideanLin (b i)‖ := real_inner_le_norm _ _
        _ = ‖R.toEuclideanLin (b i)‖ := by rw [hbi_norm, one_mul]
        _ ≤ Matrix.spectralNorm R * ‖b i‖ := Matrix.norm_toEuclideanLin_le_spectralNorm R (b i)
        _ ≤ α⁻¹ * 1 := mul_le_mul hR (by rw [hbi_norm]) (norm_nonneg _) (inv_nonneg.mpr hα.le)
        _ = α⁻¹ := mul_one _
    have hprod : 1 ≤ μ i * α⁻¹ := by
      calc 1 = μ i * ⟪b i, R.toEuclideanLin (b i)⟫_ℝ := hinner1.symm.trans hinner2
        _ ≤ μ i * α⁻¹ := mul_le_mul_of_nonneg_left hcs (hμ_nonneg i)
    calc α = 1 * α := (one_mul α).symm
      _ ≤ (μ i * α⁻¹) * α := mul_le_mul_of_nonneg_right hprod hα.le
      _ = μ i := by field_simp [hα.ne']
  intro v
  rw [real_inner_comm]
  have hdiag : RCLike.re ⟪Q.toEuclideanLin v, v⟫_ℝ =
      ∑ i, μ i * ‖b.repr v i‖ ^ 2 :=
    hQs.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace v
  change ⟪Q.toEuclideanLin v, v⟫_ℝ = ∑ i, μ i * ‖b.repr v i‖ ^ 2 at hdiag
  rw [hdiag]
  have hsum_norm : ∑ i, ‖b.repr v i‖ ^ 2 = ‖v‖ ^ 2 := by
    simp_rw [b.repr_apply_apply]
    exact b.sum_sq_norm_inner_right v
  calc α * ‖v‖ ^ 2 = ∑ i, α * ‖b.repr v i‖ ^ 2 := by rw [← Finset.mul_sum, hsum_norm]
    _ ≤ ∑ i, μ i * ‖b.repr v i‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hμ_ge i) (sq_nonneg _)

/-- **Sylvester perturbation bound for symmetric matrix square roots**: if $Q_1^2 = S_1$ and
$Q_2^2 = S_2$ are symmetric with $Q_1, Q_2 \succeq \alpha I_p$ ($\alpha > 0$), then
$\|Q_1 - Q_2\|_2 \le (2\alpha)^{-1} \|S_1 - S_2\|_2$. -/
theorem spectralNorm_sqrt_sub_le {p : ℕ}
    {S₁ S₂ Q₁ Q₂ : Matrix (Fin p) (Fin p) ℝ}
    (hQ₁_symm : Q₁ᵀ = Q₁) (hQ₂_symm : Q₂ᵀ = Q₂)
    (hQ₁_sq : Q₁ * Q₁ = S₁) (hQ₂_sq : Q₂ * Q₂ = S₂)
    {α : ℝ} (hα : 0 < α)
    (hQ₁_quad : ∀ v : EuclideanSpace ℝ (Fin p), α * ‖v‖ ^ 2 ≤ ⟪v, Q₁.toEuclideanLin v⟫_ℝ)
    (hQ₂_quad : ∀ v : EuclideanSpace ℝ (Fin p), α * ‖v‖ ^ 2 ≤ ⟪v, Q₂.toEuclideanLin v⟫_ℝ) :
    Matrix.spectralNorm (Q₁ - Q₂) ≤ (2 * α)⁻¹ * Matrix.spectralNorm (S₁ - S₂) := by
  let A := LinearMap.toContinuousLinearMap Q₁.toEuclideanLin
  let B := LinearMap.toContinuousLinearMap Q₂.toEuclideanLin
  let X := LinearMap.toContinuousLinearMap (Q₁ - Q₂).toEuclideanLin
  have hA : ∀ v : EuclideanSpace ℝ (Fin p), α * ‖v‖ ^ 2 ≤ RCLike.re ⟪A v, v⟫_ℝ := fun v ↦ by
    change α * ‖v‖ ^ 2 ≤ ⟪Q₁.toEuclideanLin v, v⟫_ℝ
    rw [inner_toEuclideanLin_symm hQ₁_symm]
    exact hQ₁_quad v
  have hB : ∀ v : EuclideanSpace ℝ (Fin p), α * ‖v‖ ^ 2 ≤ RCLike.re ⟪B v, v⟫_ℝ := fun v ↦ by
    change α * ‖v‖ ^ 2 ≤ ⟪Q₂.toEuclideanLin v, v⟫_ℝ
    rw [inner_toEuclideanLin_symm hQ₂_symm]
    exact hQ₂_quad v
  have hsyl : A ∘L X + X ∘L B = LinearMap.toContinuousLinearMap (S₁ - S₂).toEuclideanLin := by
    have hmat : Q₁ * (Q₁ - Q₂) + (Q₁ - Q₂) * Q₂ = S₁ - S₂ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hQ₁_sq, hQ₂_sq, sub_add_sub_cancel]
    ext v : 1
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', A, B, X]
    rw [← Matrix.mul_toEuclideanLin_apply, ← Matrix.mul_toEuclideanLin_apply,
      ← LinearMap.add_apply, ← map_add, hmat]
  have hbound := ContinuousLinearMap.add_mul_norm_le_norm_comp_add_comp hA hB X
  rw [hsyl, ← Matrix.spectralNorm_def, ← Matrix.spectralNorm_def,
    show α + α = 2 * α by ring] at hbound
  calc Matrix.spectralNorm (Q₁ - Q₂)
      = (2 * α)⁻¹ * ((2 * α) * Matrix.spectralNorm (Q₁ - Q₂)) := by
        rw [inv_mul_cancel_left₀ (by positivity)]
    _ ≤ (2 * α)⁻¹ * Matrix.spectralNorm (S₁ - S₂) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)

/-- **Perturbation bound for symmetric inverse square roots**: if $R_1 = Q_1^{-1}$ and
$R_2 = Q_2^{-1}$ with $\|R_i\|_2 \le \alpha^{-1}$ and $Q_i \succeq \alpha I_p$ ($\alpha > 0$), then
$\|R_1 - R_2\|_2 \le (2\alpha^3)^{-1} \|S_1 - S_2\|_2$. -/
theorem spectralNorm_inv_sqrt_sub_le {p : ℕ}
    {S₁ S₂ Q₁ Q₂ R₁ R₂ : Matrix (Fin p) (Fin p) ℝ}
    (hQ₁_symm : Q₁ᵀ = Q₁) (hQ₂_symm : Q₂ᵀ = Q₂)
    (hQ₁_sq : Q₁ * Q₁ = S₁) (hQ₂_sq : Q₂ * Q₂ = S₂)
    (hR₁_mul : R₁ * Q₁ = 1) (hMul_R₂ : Q₂ * R₂ = 1)
    {α : ℝ} (hα : 0 < α)
    (hQ₁_quad : ∀ v : EuclideanSpace ℝ (Fin p), α * ‖v‖ ^ 2 ≤ ⟪v, Q₁.toEuclideanLin v⟫_ℝ)
    (hQ₂_quad : ∀ v : EuclideanSpace ℝ (Fin p), α * ‖v‖ ^ 2 ≤ ⟪v, Q₂.toEuclideanLin v⟫_ℝ)
    (hR₁_norm : Matrix.spectralNorm R₁ ≤ α⁻¹)
    (hR₂_norm : Matrix.spectralNorm R₂ ≤ α⁻¹) :
    Matrix.spectralNorm (R₁ - R₂) ≤ (2 * α ^ 3)⁻¹ * Matrix.spectralNorm (S₁ - S₂) := by
  have hfactor : R₁ - R₂ = R₁ * (Q₂ - Q₁) * R₂ := by
    calc R₁ - R₂ = R₁ * 1 - 1 * R₂ := by rw [Matrix.mul_one, Matrix.one_mul]
      _ = R₁ * (Q₂ * R₂) - (R₁ * Q₁) * R₂ := by rw [hMul_R₂, hR₁_mul]
      _ = R₁ * ((Q₂ - Q₁) * R₂) := by
          rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      _ = R₁ * (Q₂ - Q₁) * R₂ := (Matrix.mul_assoc _ _ _).symm
  have hsqrt := spectralNorm_sqrt_sub_le hQ₁_symm hQ₂_symm hQ₁_sq hQ₂_sq hα hQ₁_quad hQ₂_quad
  rw [hfactor]
  calc Matrix.spectralNorm (R₁ * (Q₂ - Q₁) * R₂)
      ≤ Matrix.spectralNorm (R₁ * (Q₂ - Q₁)) * Matrix.spectralNorm R₂ :=
        Matrix.spectralNorm_mul_le _ _
    _ ≤ (Matrix.spectralNorm R₁ * Matrix.spectralNorm (Q₂ - Q₁)) * Matrix.spectralNorm R₂ :=
        mul_le_mul_of_nonneg_right (Matrix.spectralNorm_mul_le _ _)
          (Matrix.spectralNorm_nonneg _)
    _ = Matrix.spectralNorm R₁ * Matrix.spectralNorm (Q₁ - Q₂) * Matrix.spectralNorm R₂ := by
        rw [Matrix.spectralNorm_sub_rev]
    _ ≤ α⁻¹ * ((2 * α)⁻¹ * Matrix.spectralNorm (S₁ - S₂)) * α⁻¹ := by
        refine mul_le_mul (mul_le_mul hR₁_norm hsqrt (Matrix.spectralNorm_nonneg _)
          (inv_nonneg.mpr hα.le)) hR₂_norm (Matrix.spectralNorm_nonneg _)
          (mul_nonneg (inv_nonneg.mpr hα.le)
            (mul_nonneg (by positivity) (Matrix.spectralNorm_nonneg _)))
    _ = (2 * α ^ 3)⁻¹ * Matrix.spectralNorm (S₁ - S₂) := by
        have hαne : α ≠ 0 := hα.ne'
        field_simp [hαne]

private lemma spectralNorm_mul_sub_mul_le {p : ℕ}
    (A₁ A₂ B₁ B₂ : Matrix (Fin p) (Fin p) ℝ) :
    Matrix.spectralNorm (A₁ * B₁ - A₂ * B₂) ≤
      Matrix.spectralNorm (A₁ - A₂) * Matrix.spectralNorm B₁ +
        Matrix.spectralNorm A₂ * Matrix.spectralNorm (B₁ - B₂) := by
  have h : A₁ * B₁ - A₂ * B₂ = (A₁ - A₂) * B₁ + A₂ * (B₁ - B₂) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel]
  rw [h]
  exact (Matrix.spectralNorm_add_le ((A₁ - A₂) * B₁) (A₂ * (B₁ - B₂))).trans
    (add_le_add (Matrix.spectralNorm_mul_le (A₁ - A₂) B₁)
      (Matrix.spectralNorm_mul_le A₂ (B₁ - B₂)))

/-- Telescoping spectral-norm perturbation bound for
`symmReducedOp SigmaMat R = R * SigmaMat * R`. -/
theorem spectralNorm_symmReducedOp_sub_le {p : ℕ}
    {Sigma₁ Sigma₂ R₁ R₂ : Matrix (Fin p) (Fin p) ℝ}
    {M_Sigma α : ℝ} (hM_Sigma : 0 ≤ M_Sigma) (hα : 0 < α)
    (hSigma₁ : Matrix.spectralNorm Sigma₁ ≤ M_Sigma)
    (hSigma₂ : Matrix.spectralNorm Sigma₂ ≤ M_Sigma)
    (hR₁ : Matrix.spectralNorm R₁ ≤ α⁻¹) (hR₂ : Matrix.spectralNorm R₂ ≤ α⁻¹) :
    Matrix.spectralNorm (symmReducedOp Sigma₁ R₁ - symmReducedOp Sigma₂ R₂) ≤
      α⁻¹ ^ 2 * Matrix.spectralNorm (Sigma₁ - Sigma₂) +
        2 * M_Sigma * α⁻¹ * Matrix.spectralNorm (R₁ - R₂) := by
  have hα_inv : 0 ≤ α⁻¹ := inv_nonneg.mpr hα.le
  have hstep1 := spectralNorm_mul_sub_mul_le (R₁ * Sigma₁) (R₂ * Sigma₂) R₁ R₂
  have hstep2 := spectralNorm_mul_sub_mul_le R₁ R₂ Sigma₁ Sigma₂
  have hR₂Sigma₂ : Matrix.spectralNorm (R₂ * Sigma₂) ≤ α⁻¹ * M_Sigma :=
    (Matrix.spectralNorm_mul_le R₂ Sigma₂).trans
      (mul_le_mul hR₂ hSigma₂ (Matrix.spectralNorm_nonneg Sigma₂) hα_inv)
  have h1 : Matrix.spectralNorm (R₁ * Sigma₁ - R₂ * Sigma₂) ≤
      Matrix.spectralNorm (R₁ - R₂) * M_Sigma + α⁻¹ * Matrix.spectralNorm (Sigma₁ - Sigma₂) :=
    hstep2.trans (add_le_add
      (mul_le_mul_of_nonneg_left hSigma₁ (Matrix.spectralNorm_nonneg (R₁ - R₂)))
      (mul_le_mul_of_nonneg_right hR₂ (Matrix.spectralNorm_nonneg (Sigma₁ - Sigma₂))))
  have h2 : Matrix.spectralNorm (R₁ * Sigma₁ - R₂ * Sigma₂) * Matrix.spectralNorm R₁ ≤
      (Matrix.spectralNorm (R₁ - R₂) * M_Sigma + α⁻¹ * Matrix.spectralNorm (Sigma₁ - Sigma₂)) *
        α⁻¹ :=
    mul_le_mul h1 hR₁ (Matrix.spectralNorm_nonneg R₁)
      (add_nonneg (mul_nonneg (Matrix.spectralNorm_nonneg (R₁ - R₂)) hM_Sigma)
        (mul_nonneg hα_inv (Matrix.spectralNorm_nonneg (Sigma₁ - Sigma₂))))
  have h3 : Matrix.spectralNorm (R₂ * Sigma₂) * Matrix.spectralNorm (R₁ - R₂) ≤
      (α⁻¹ * M_Sigma) * Matrix.spectralNorm (R₁ - R₂) :=
    mul_le_mul_of_nonneg_right hR₂Sigma₂ (Matrix.spectralNorm_nonneg (R₁ - R₂))
  rw [symmReducedOp_def, symmReducedOp_def]
  exact hstep1.trans ((add_le_add h2 h3).trans_eq (by ring))

/-- Explicit Lipschitz constant
$C_0 = \frac{2 M_C^2}{N \lambda \gamma} + \frac{M_C^2}{N (\lambda \gamma)^2}
\left(\frac{2 M_J^2}{N} + \lambda M_W\right)$
of the symmetric reduced Nyström operator $\beta \mapsto A_\beta$ on $\Delta_L$. -/
def lipschitzConstSymmReducedOp (N : ℕ) (lam γ M_C M_J M_W : ℝ) : ℝ :=
  2 * M_C ^ 2 / ((N : ℝ) * lam * γ) +
    M_C ^ 2 / ((N : ℝ) * (lam * γ) ^ 2) * (2 * M_J ^ 2 / (N : ℝ) + lam * M_W)

/-- Unfolding formula for `lipschitzConstSymmReducedOp`. -/
theorem lipschitzConstSymmReducedOp_def (N : ℕ) (lam γ M_C M_J M_W : ℝ) :
    lipschitzConstSymmReducedOp N lam γ M_C M_J M_W =
      2 * M_C ^ 2 / ((N : ℝ) * lam * γ) +
        M_C ^ 2 / ((N : ℝ) * (lam * γ) ^ 2) * (2 * M_J ^ 2 / (N : ℝ) + lam * M_W) := rfl

/-- `lipschitzConstSymmReducedOp` is nonnegative when `0 ≤ lam`, `0 ≤ γ`, and `0 ≤ M_W`. -/
theorem lipschitzConstSymmReducedOp_nonneg (N : ℕ) {lam γ M_W : ℝ}
    (hlam : 0 ≤ lam) (hγ : 0 ≤ γ) (hMW : 0 ≤ M_W) (M_C M_J : ℝ) :
    0 ≤ lipschitzConstSymmReducedOp N lam γ M_C M_J M_W := by
  rw [lipschitzConstSymmReducedOp_def]
  have h1 : 0 ≤ 2 * M_C ^ 2 / ((N : ℝ) * lam * γ) := by positivity
  have h2 : 0 ≤ M_C ^ 2 / ((N : ℝ) * (lam * γ) ^ 2) := by positivity
  have h3 : 0 ≤ 2 * M_J ^ 2 / (N : ℝ) + lam * M_W := by positivity
  exact add_nonneg h1 (mul_nonneg h2 h3)

private lemma spectralNorm_mixC_le {X : Type*} {L N p : ℕ} (k : Fin L → X → X → ℝ)
    (x : Fin N → X) (z : Fin p → X) {β : Fin L → ℝ} (hβ : β ∈ simplex L)
    {M_C : ℝ} (hC : ∀ ℓ, Matrix.spectralNorm (nystromC (k ℓ) x z) ≤ M_C) :
    Matrix.spectralNorm (mixC k x z β) ≤ M_C := by
  have h0 : mixC k x z 0 = 0 := by simp [mixC_def]
  have hsub := spectralNorm_mixC_sub_le k x z β 0 hC
  rw [h0, sub_zero, sub_zero, l1Norm_of_mem_simplex hβ, mul_one] at hsub
  exact hsub

/-- Spectral-norm bound $\|\widehat{\Sigma}_\beta^{(p)}\|_2 \le M_C^2 / N$ for
$\beta \in \Delta_L$. -/
theorem spectralNorm_mixSigma_le {X : Type*} {L N p : ℕ} (hN : 0 < N)
    (k : Fin L → X → X → ℝ) (x : Fin N → X) (z : Fin p → X)
    {β : Fin L → ℝ} (hβ : β ∈ simplex L)
    {M_C : ℝ} (hC : ∀ ℓ, Matrix.spectralNorm (nystromC (k ℓ) x z) ≤ M_C) :
    Matrix.spectralNorm (mixSigma N k x z β) ≤ M_C ^ 2 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hCβ := spectralNorm_mixC_le k x z hβ hC
  rw [mixSigma_def, nystromSigma_def, Matrix.spectralNorm_smul,
    abs_of_nonneg (inv_nonneg.mpr hN_pos.le)]
  calc (N : ℝ)⁻¹ * Matrix.spectralNorm ((mixC k x z β)ᵀ * mixC k x z β)
      ≤ (N : ℝ)⁻¹ * (Matrix.spectralNorm (mixC k x z β)ᵀ *
          Matrix.spectralNorm (mixC k x z β)) :=
        mul_le_mul_of_nonneg_left (Matrix.spectralNorm_mul_le _ _) (inv_nonneg.mpr hN_pos.le)
    _ = (N : ℝ)⁻¹ * Matrix.spectralNorm (mixC k x z β) ^ 2 := by
        rw [Matrix.spectralNorm_transpose, sq]
    _ ≤ (N : ℝ)⁻¹ * M_C ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Matrix.spectralNorm_nonneg _) hCβ 2)
          (inv_nonneg.mpr hN_pos.le)
    _ = M_C ^ 2 / (N : ℝ) := by ring

private lemma cfcSqrt_mixLReg_props {X : Type*} {L N d p : ℕ}
    (k : Fin L → X → X → ℝ) (z : Fin p → X)
    (dk : Fin L → Fin N → Fin d → Fin p → ℝ)
    {lam γ : ℝ} (hlam : 0 < lam) (hγ : 0 < γ)
    (hW_symm : ∀ ℓ, (nystromW (k ℓ) z)ᵀ = nystromW (k ℓ) z)
    (hW : ∀ β ∈ simplex L, ∀ v : Fin p → ℝ, γ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (mixW k z β *ᵥ v))
    {β : Fin L → ℝ} (hβ : β ∈ simplex L) :
    let S := mixLReg N k z dk lam β
    let S_sqrt := CFC.sqrt S
    let S_inv_sqrt := (CFC.sqrt S)⁻¹
    S_sqrtᵀ = S_sqrt ∧ S_inv_sqrtᵀ = S_inv_sqrt ∧
      S_sqrt.PosSemidef ∧ S_inv_sqrt.PosSemidef ∧
      S_sqrt * S_sqrt = S ∧ S_sqrt * S_inv_sqrt = 1 ∧ S_inv_sqrt * S_sqrt = 1 ∧
      Matrix.spectralNorm S_inv_sqrt ≤ (Real.sqrt (lam * γ))⁻¹ := by
  let S := mixLReg N k z dk lam β
  let α := Real.sqrt (lam * γ)
  have hα : 0 < α := Real.sqrt_pos.mpr (mul_pos hlam hγ)
  have hS_pd : S.PosDef := uniform_pd_mixLReg k z dk hlam hγ hW_symm hW hβ
  let S_sqrt : Matrix (Fin p) (Fin p) ℝ := CFC.sqrt S
  let S_inv_sqrt : Matrix (Fin p) (Fin p) ℝ := (CFC.sqrt S)⁻¹
  have hSs_psd : S_sqrt.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
  have hSs_symm : S_sqrtᵀ = S_sqrt := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hSs_psd.isHermitian.eq]
  have hSis_symm : S_inv_sqrtᵀ = S_inv_sqrt := by
    rw [Matrix.transpose_nonsing_inv, hSs_symm]
  have hSq : S_sqrt * S_sqrt = S := CFC.sqrt_mul_sqrt_self S hS_pd.posSemidef.nonneg
  have hDet : IsUnit S_sqrt.det :=
    (Matrix.isUnit_iff_isUnit_det S_sqrt).mp (hS_pd.isStrictlyPositive.isUnit_cfcSqrt S)
  have hMul1 : S_sqrt * S_inv_sqrt = 1 := Matrix.mul_nonsing_inv S_sqrt hDet
  have hMul2 : S_inv_sqrt * S_sqrt = 1 := Matrix.nonsing_inv_mul S_sqrt hDet
  have hSis_psd : S_inv_sqrt.PosSemidef := by
    have hconj : S_inv_sqrtᴴ = S_inv_sqrt := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hSis_symm]
    have heq : S_inv_sqrt = S_inv_sqrtᴴ * S_sqrt * S_inv_sqrt := by
      rw [hconj, Matrix.mul_assoc, hMul1, Matrix.mul_one]
    rw [heq]
    exact hSs_psd.conjTranspose_mul_mul_same S_inv_sqrt
  have hS_quad : ∀ v : EuclideanSpace ℝ (Fin p),
      α ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, S.toEuclideanLin v⟫_ℝ := fun v ↦ by
    rw [Real.sq_sqrt (mul_pos hlam hγ).le]
    have hnorm : ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
    have hinner : ⟪v, S.toEuclideanLin v⟫_ℝ = v.ofLp ⬝ᵥ (S *ᵥ v.ofLp) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hnorm, hinner]
    exact uniform_quad_ge_mixLReg k z dk hlam.le hW hβ v.ofLp
  have hSs_quad := quad_ge_of_posSemidef_sq_eq hα.le hSs_psd hSq hS_quad
  have hSis_norm : Matrix.spectralNorm S_inv_sqrt ≤ α⁻¹ := by
    refine (Matrix.spectralNorm_le_iff (inv_nonneg.mpr hα.le)).mpr fun v ↦ ?_
    let y := S_inv_sqrt.toEuclideanLin v
    have hSy : S_sqrt.toEuclideanLin y = v := by
      rw [← Matrix.mul_toEuclideanLin_apply, hMul1]
      ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
    have hq := hSs_quad y
    rw [hSy] at hq
    have hmul : α * ‖y‖ ^ 2 ≤ ‖y‖ * ‖v‖ := hq.trans (real_inner_le_norm y v)
    rcases (norm_nonneg y).eq_or_lt with hy0 | hy_pos
    · rw [← hy0]; exact mul_nonneg (inv_nonneg.mpr hα.le) (norm_nonneg v)
    · have hle : α * ‖y‖ ≤ ‖v‖ := by nlinarith [sq_nonneg ‖y‖]
      calc ‖y‖ = α⁻¹ * (α * ‖y‖) := by rw [inv_mul_cancel_left₀ hα.ne']
        _ ≤ α⁻¹ * ‖v‖ := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hα.le)
  exact ⟨hSs_symm, hSis_symm, hSs_psd, hSis_psd, hSq, hMul1, hMul2, hSis_norm⟩

/-- Existence of symmetric positive-semidefinite square root $S_\beta^{1/2}$ and inverse square root
$S_\beta^{-1/2}$ of $\widehat{L}_{\beta,\lambda}^{(p)}$ on $\Delta_L$, together with spectral norm
bound $\|S_\beta^{-1/2}\|_2 \le (\lambda\gamma)^{-1/2}$ and generalized eigenproblem equivalence. -/
theorem exists_posSemidef_sqrt_inv_mixLReg {X : Type*} {L N d p : ℕ}
    (k : Fin L → X → X → ℝ) (x : Fin N → X) (z : Fin p → X)
    (dk : Fin L → Fin N → Fin d → Fin p → ℝ)
    {lam γ : ℝ} (hlam : 0 < lam) (hγ : 0 < γ)
    (hW_symm : ∀ ℓ, (nystromW (k ℓ) z)ᵀ = nystromW (k ℓ) z)
    (hW : ∀ β ∈ simplex L, ∀ v : Fin p → ℝ, γ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (mixW k z β *ᵥ v))
    {β : Fin L → ℝ} (hβ : β ∈ simplex L) :
    let S := mixLReg N k z dk lam β
    ∃ S_sqrt S_inv_sqrt : Matrix (Fin p) (Fin p) ℝ,
      S_sqrtᵀ = S_sqrt ∧ S_inv_sqrtᵀ = S_inv_sqrt ∧
      S_sqrt.PosSemidef ∧ S_inv_sqrt.PosSemidef ∧
      S_sqrt * S_sqrt = S ∧ S_sqrt * S_inv_sqrt = 1 ∧ S_inv_sqrt * S_sqrt = 1 ∧
      Matrix.spectralNorm S_inv_sqrt ≤ (Real.sqrt (lam * γ))⁻¹ ∧
      ∀ (μ : ℝ) (a : Fin p → ℝ),
        Matrix.IsPencilEigenpair (mixSigma N k x z β) S μ a ↔
          Matrix.IsPencilEigenpair (symmReducedOp (mixSigma N k x z β) S_inv_sqrt) 1 μ
            (S_sqrt *ᵥ a) := by
  let S := mixLReg N k z dk lam β
  obtain ⟨hSs_symm, hSis_symm, hSs_psd, hSis_psd, hSq, hMul1, hMul2, hSis_norm⟩ :=
    cfcSqrt_mixLReg_props k z dk hlam hγ hW_symm hW hβ
  have hS_symm : Sᵀ = S := mixLReg_transpose N hW_symm dk lam β
  have hS_mul : S * (CFC.sqrt S)⁻¹ = CFC.sqrt S := by
    dsimp only [S]
    nth_rw 1 [← hSq]
    rw [Matrix.mul_assoc, hMul1, Matrix.mul_one]
  refine ⟨CFC.sqrt S, (CFC.sqrt S)⁻¹, hSs_symm, hSis_symm, hSs_psd, hSis_psd,
    hSq, hMul1, hMul2, hSis_norm, fun μ a ↦ ?_⟩
  exact pencilEigenpair_iff_symmEigenpair hS_symm hSs_symm hSis_symm hS_mul hMul1 hMul2 μ a

/-- **Lipschitz continuity of the symmetric reduced Nyström operator** $\beta \mapsto A_\beta =
S_\beta^{-1/2} \widehat{\Sigma}_\beta^{(p)} S_\beta^{-1/2}$ on $\Delta_L$:
$\|A_\beta - A_{\beta'}\|_2 \le C_0 \|\beta - \beta'\|_1$. -/
theorem lipschitz_symmReducedOp {X : Type*} {L N d p : ℕ} (hN : 0 < N)
    (k : Fin L → X → X → ℝ) (x : Fin N → X) (z : Fin p → X)
    (dk : Fin L → Fin N → Fin d → Fin p → ℝ)
    {lam γ M_C M_J M_W : ℝ}
    (hlam : 0 < lam) (hγ : 0 < γ) (hMC : 0 ≤ M_C) (hMJ : 0 ≤ M_J)
    (hC : ∀ ℓ, Matrix.spectralNorm (nystromC (k ℓ) x z) ≤ M_C)
    (hJ : ∀ ℓ, Matrix.spectralNorm (nystromJ (dk ℓ)) ≤ M_J)
    (hW_norm : ∀ ℓ, Matrix.spectralNorm (nystromW (k ℓ) z) ≤ M_W)
    {β β' : Fin L → ℝ} (hβ : β ∈ simplex L) (hβ' : β' ∈ simplex L)
    {Sβ_sqrt Sβ_inv_sqrt Sβ'_sqrt Sβ'_inv_sqrt : Matrix (Fin p) (Fin p) ℝ}
    (hSβ_sqrt_symm : Sβ_sqrtᵀ = Sβ_sqrt)
    (hSβ'_sqrt_symm : Sβ'_sqrtᵀ = Sβ'_sqrt)
    (hSβ_sqrt_psd : Sβ_sqrt.PosSemidef)
    (hSβ'_sqrt_psd : Sβ'_sqrt.PosSemidef)
    (hSβ_sq : Sβ_sqrt * Sβ_sqrt = mixLReg N k z dk lam β)
    (hSβ'_sq : Sβ'_sqrt * Sβ'_sqrt = mixLReg N k z dk lam β')
    (hSβ_mul : Sβ_inv_sqrt * Sβ_sqrt = 1)
    (hSβ'_mul : Sβ'_sqrt * Sβ'_inv_sqrt = 1)
    (hSβ_norm : Matrix.spectralNorm Sβ_inv_sqrt ≤ (Real.sqrt (lam * γ))⁻¹)
    (hSβ'_norm : Matrix.spectralNorm Sβ'_inv_sqrt ≤ (Real.sqrt (lam * γ))⁻¹) :
    Matrix.spectralNorm
        (symmReducedOp (mixSigma N k x z β) Sβ_inv_sqrt -
          symmReducedOp (mixSigma N k x z β') Sβ'_inv_sqrt) ≤
      lipschitzConstSymmReducedOp N lam γ M_C M_J M_W * l1Norm (β - β') := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hlg_pos : 0 < lam * γ := mul_pos hlam hγ
  let α := Real.sqrt (lam * γ)
  have hα : 0 < α := Real.sqrt_pos.mpr hlg_pos
  have hSβ_mul_right : Sβ_sqrt * Sβ_inv_sqrt = 1 := mul_eq_one_comm.mp hSβ_mul
  have hQ₁_quad : ∀ v : EuclideanSpace ℝ (Fin p),
      α * ‖v‖ ^ 2 ≤ ⟪v, Sβ_sqrt.toEuclideanLin v⟫_ℝ :=
    quad_ge_of_posSemidef_mul_eq_one hα hSβ_sqrt_psd hSβ_mul_right hSβ_norm
  have hQ₂_quad : ∀ v : EuclideanSpace ℝ (Fin p),
      α * ‖v‖ ^ 2 ≤ ⟪v, Sβ'_sqrt.toEuclideanLin v⟫_ℝ :=
    quad_ge_of_posSemidef_mul_eq_one hα hSβ'_sqrt_psd hSβ'_mul hSβ'_norm
  have hSigma₁ : Matrix.spectralNorm (mixSigma N k x z β) ≤ M_C ^ 2 / (N : ℝ) :=
    spectralNorm_mixSigma_le hN k x z hβ hC
  have hSigma₂ : Matrix.spectralNorm (mixSigma N k x z β') ≤ M_C ^ 2 / (N : ℝ) :=
    spectralNorm_mixSigma_le hN k x z hβ' hC
  have hM_Sigma : 0 ≤ M_C ^ 2 / (N : ℝ) := by positivity
  have htele := spectralNorm_symmReducedOp_sub_le hM_Sigma hα hSigma₁ hSigma₂ hSβ_norm hSβ'_norm
  have hinv_diff := spectralNorm_inv_sqrt_sub_le hSβ_sqrt_symm hSβ'_sqrt_symm hSβ_sq hSβ'_sq
    hSβ_mul hSβ'_mul hα hQ₁_quad hQ₂_quad hSβ_norm hSβ'_norm
  have hlip_Sigma := lipschitz_mixSigma hN k x z hβ hβ' hMC hC
  have hlip_S := lipschitz_mixLReg hN k z dk hlam.le hβ hβ' hMJ hJ hW_norm
  have hα_sq : α ^ 2 = lam * γ := Real.sq_sqrt hlg_pos.le
  have hα_pow4 : α ^ 4 = (lam * γ) ^ 2 := by
    calc α ^ 4 = (α ^ 2) ^ 2 := by ring
      _ = (lam * γ) ^ 2 := by rw [hα_sq]
  have hconst1 : α⁻¹ ^ 2 * (2 * M_C ^ 2 / (N : ℝ)) = 2 * M_C ^ 2 / ((N : ℝ) * lam * γ) := by
    have h1 : α⁻¹ ^ 2 = (lam * γ)⁻¹ := by rw [inv_pow, hα_sq]
    rw [h1]
    have hNne : (N : ℝ) ≠ 0 := hN_pos.ne'
    have hlamne : lam ≠ 0 := hlam.ne'
    have hγne : γ ≠ 0 := hγ.ne'
    field_simp [hNne, hlamne, hγne]
  have hconst2 : 2 * (M_C ^ 2 / (N : ℝ)) * α⁻¹ * (2 * α ^ 3)⁻¹ =
      M_C ^ 2 / ((N : ℝ) * (lam * γ) ^ 2) := by
    have hαne : α ≠ 0 := hα.ne'
    have hNne : (N : ℝ) ≠ 0 := hN_pos.ne'
    have hstep : 2 * (M_C ^ 2 / (N : ℝ)) * α⁻¹ * (2 * α ^ 3)⁻¹ =
        M_C ^ 2 / ((N : ℝ) * α ^ 4) := by
      field_simp [hαne, hNne]
    rw [hstep, hα_pow4]
  calc Matrix.spectralNorm
        (symmReducedOp (mixSigma N k x z β) Sβ_inv_sqrt -
          symmReducedOp (mixSigma N k x z β') Sβ'_inv_sqrt)
      ≤ α⁻¹ ^ 2 * Matrix.spectralNorm (mixSigma N k x z β - mixSigma N k x z β') +
          2 * (M_C ^ 2 / (N : ℝ)) * α⁻¹ *
            Matrix.spectralNorm (Sβ_inv_sqrt - Sβ'_inv_sqrt) := htele
    _ ≤ α⁻¹ ^ 2 * ((2 * M_C ^ 2 / (N : ℝ)) * l1Norm (β - β')) +
          2 * (M_C ^ 2 / (N : ℝ)) * α⁻¹ *
            ((2 * α ^ 3)⁻¹ *
              ((2 * M_J ^ 2 / (N : ℝ) + lam * M_W) * l1Norm (β - β'))) := by
        refine add_le_add (mul_le_mul_of_nonneg_left hlip_Sigma (sq_nonneg _)) ?_
        refine mul_le_mul_of_nonneg_left (hinv_diff.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left hlip_S (by positivity)
    _ = (α⁻¹ ^ 2 * (2 * M_C ^ 2 / (N : ℝ)) +
          2 * (M_C ^ 2 / (N : ℝ)) * α⁻¹ * (2 * α ^ 3)⁻¹ *
            (2 * M_J ^ 2 / (N : ℝ) + lam * M_W)) * l1Norm (β - β') := by ring
    _ = lipschitzConstSymmReducedOp N lam γ M_C M_J M_W * l1Norm (β - β') := by
        rw [hconst1, hconst2, lipschitzConstSymmReducedOp_def]

/-- Canonical symmetric reduced Nyström operator
$A_\beta = (\widehat{L}_{\beta,\lambda}^{(p)})^{-1/2} \widehat{\Sigma}_\beta^{(p)}
(\widehat{L}_{\beta,\lambda}^{(p)})^{-1/2}$ defined via `CFC.sqrt`. -/
def canonicalSymmReducedOp {X : Type*} {L N d p : ℕ}
    (k : Fin L → X → X → ℝ) (x : Fin N → X) (z : Fin p → X)
    (dk : Fin L → Fin N → Fin d → Fin p → ℝ) (lam : ℝ) (β : Fin L → ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  symmReducedOp (mixSigma N k x z β) (CFC.sqrt (mixLReg N k z dk lam β))⁻¹

/-- Unfolding formula for `canonicalSymmReducedOp`. -/
theorem canonicalSymmReducedOp_def {X : Type*} {L N d p : ℕ}
    (k : Fin L → X → X → ℝ) (x : Fin N → X) (z : Fin p → X)
    (dk : Fin L → Fin N → Fin d → Fin p → ℝ) (lam : ℝ) (β : Fin L → ℝ) :
    canonicalSymmReducedOp k x z dk lam β =
      symmReducedOp (mixSigma N k x z β) (CFC.sqrt (mixLReg N k z dk lam β))⁻¹ := rfl

/-- `canonicalSymmReducedOp k x z dk lam β` is always Hermitian. -/
theorem isHermitian_canonicalSymmReducedOp {X : Type*} {L N d p : ℕ}
    (k : Fin L → X → X → ℝ) (x : Fin N → X) (z : Fin p → X)
    (dk : Fin L → Fin N → Fin d → Fin p → ℝ) (lam : ℝ) (β : Fin L → ℝ) :
    (canonicalSymmReducedOp k x z dk lam β).IsHermitian := by
  let S := mixLReg N k z dk lam β
  have hsqrt_symm : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq]
  have hinv_symm : ((CFC.sqrt S)⁻¹)ᵀ = (CFC.sqrt S)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hsqrt_symm]
  exact isHermitian_symmReducedOp (mixSigma_transpose N k x z β) hinv_symm

/-- Lipschitz continuity of the canonical symmetric reduced Nyström operator
$\beta \mapsto A_\beta$ on $\Delta_L$. -/
theorem lipschitz_canonicalSymmReducedOp {X : Type*} {L N d p : ℕ} (hN : 0 < N)
    (k : Fin L → X → X → ℝ) (x : Fin N → X) (z : Fin p → X)
    (dk : Fin L → Fin N → Fin d → Fin p → ℝ)
    {lam γ M_C M_J M_W : ℝ}
    (hlam : 0 < lam) (hγ : 0 < γ) (hMC : 0 ≤ M_C) (hMJ : 0 ≤ M_J)
    (hW_symm : ∀ ℓ, (nystromW (k ℓ) z)ᵀ = nystromW (k ℓ) z)
    (hW : ∀ β ∈ simplex L, ∀ v : Fin p → ℝ, γ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (mixW k z β *ᵥ v))
    (hC : ∀ ℓ, Matrix.spectralNorm (nystromC (k ℓ) x z) ≤ M_C)
    (hJ : ∀ ℓ, Matrix.spectralNorm (nystromJ (dk ℓ)) ≤ M_J)
    (hW_norm : ∀ ℓ, Matrix.spectralNorm (nystromW (k ℓ) z) ≤ M_W)
    {β β' : Fin L → ℝ} (hβ : β ∈ simplex L) (hβ' : β' ∈ simplex L) :
    Matrix.spectralNorm
        (canonicalSymmReducedOp k x z dk lam β - canonicalSymmReducedOp k x z dk lam β') ≤
      lipschitzConstSymmReducedOp N lam γ M_C M_J M_W * l1Norm (β - β') := by
  obtain ⟨hQ₁_symm, _, hQ₁_psd, _, hQ₁_sq, _, hR₁_mul, hR₁_norm⟩ :=
    cfcSqrt_mixLReg_props k z dk hlam hγ hW_symm hW hβ
  obtain ⟨hQ₂_symm, _, hQ₂_psd, _, hQ₂_sq, hMul_R₂, _, hR₂_norm⟩ :=
    cfcSqrt_mixLReg_props k z dk hlam hγ hW_symm hW hβ'
  exact lipschitz_symmReducedOp hN k x z dk hlam hγ hMC hMJ hC hJ hW_norm hβ hβ'
    hQ₁_symm hQ₂_symm hQ₁_psd hQ₂_psd hQ₁_sq hQ₂_sq hR₁_mul hMul_R₂
    hR₁_norm hR₂_norm

end ReducedOperatorAndSqrt

/-! ### 2. Leading Spectral Subspaces, Davis–Kahan Bound, and Projector Continuity -/

section SpectralProjectorContinuity

/-- Leading `r`-dimensional spectral subspace of a Hermitian matrix `A : Matrix (Fin p) (Fin p) ℝ`,
spanned by the orthonormal eigenvectors associated with its top `r` decreasingly sorted
eigenvalues `hA.eigenvalues₀`. -/
def topSpectralSubspace {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (hA : A.IsHermitian) (r : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin p)) :=
  ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis
    finrank_euclideanSpace).spanIndices
    {i : Fin (Fintype.card (Fin p)) | (i : ℕ) < r}

/-- Unfolding formula for `topSpectralSubspace`. -/
theorem topSpectralSubspace_def {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (hA : A.IsHermitian)
    (r : ℕ) :
    topSpectralSubspace A hA r =
      ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis
        finrank_euclideanSpace).spanIndices
        {i : Fin (Fintype.card (Fin p)) | (i : ℕ) < r} := rfl

/-- When `r ≤ p`, `topSpectralSubspace A hA r` has dimension `r`. -/
theorem finrank_topSpectralSubspace_of_le {p r : ℕ} (hrp : r ≤ p)
    (A : Matrix (Fin p) (Fin p) ℝ) (hA : A.IsHermitian) :
    Module.finrank ℝ (topSpectralSubspace A hA r) = r := by
  let b := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis finrank_euclideanSpace
  have hset : ({i : Fin (Fintype.card (Fin p)) | (i : ℕ) < r} : Set _) =
      ↑({i : Fin (Fintype.card (Fin p)) | (i : ℕ) < r} : Finset _) := by
    ext i
    simp
  rw [topSpectralSubspace_def, hset, b.finrank_spanIndices, Fin.card_filter_val_lt,
    Fintype.card_fin]
  exact min_eq_right hrp

/-- `topSpectralSubspace A hA r` is invariant under `A.toEuclideanLin`. -/
theorem toEuclideanLin_mem_topSpectralSubspace {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (hA : A.IsHermitian) (r : ℕ) {x : EuclideanSpace ℝ (Fin p)}
    (hx : x ∈ topSpectralSubspace A hA r) :
    A.toEuclideanLin x ∈ topSpectralSubspace A hA r := by
  let hAs := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let b := hAs.eigenvectorBasis finrank_euclideanSpace
  rw [topSpectralSubspace_def, b.spanIndices_eq_span] at hx ⊢
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro y ⟨i, hi, rfl⟩
    rw [hAs.apply_eigenvectorBasis finrank_euclideanSpace i]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  · simp
  · intro u v _ _ hu hv
    rw [map_add]
    exact Submodule.add_mem _ hu hv
  · intro c u _ hu
    rw [map_smul]
    exact Submodule.smul_mem _ c hu

/-- `topSpectralSubspace A hA r` is invariant under `Matrix.toEuclideanCLM (𝕜 := ℝ) A`. -/
theorem toEuclideanCLM_mem_topSpectralSubspace {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (hA : A.IsHermitian) (r : ℕ) {x : EuclideanSpace ℝ (Fin p)}
    (hx : x ∈ topSpectralSubspace A hA r) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) A x ∈ topSpectralSubspace A hA r :=
  toEuclideanLin_mem_topSpectralSubspace A hA r hx

/-- On `topSpectralSubspace A hA r`, the Rayleigh quadratic form of `A` is bounded below by the
`r`-th sorted eigenvalue `hA.eigenvalues₀ ⟨r - 1, _⟩` when `0 < r` and `r ≤ p`. -/
theorem le_inner_topSpectralSubspace {p r : ℕ} (hr0 : 0 < r) (hrp : r ≤ p)
    (A : Matrix (Fin p) (Fin p) ℝ) (hA : A.IsHermitian)
    {x : EuclideanSpace ℝ (Fin p)} (hx : x ∈ topSpectralSubspace A hA r) :
    hA.eigenvalues₀ ⟨r - 1, by simp; omega⟩ * ‖x‖ ^ 2 ≤
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) A x, x⟫_ℝ := by
  let hAs := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hle : ∀ i ∈ ({i : Fin (Fintype.card (Fin p)) | (i : ℕ) < r} : Set _),
      hA.eigenvalues₀ ⟨r - 1, by simp; omega⟩ ≤ hAs.eigenvalues finrank_euclideanSpace i := by
    intro i hi
    have hi' : (i : ℕ) < r := hi
    exact hA.eigenvalues₀_antitone (Fin.le_def.mpr (by dsimp; omega))
  simpa only [Matrix.toEuclideanCLM_apply, RCLike.re_to_real] using
    hAs.le_re_inner_apply_self_of_mem_spanIndices finrank_euclideanSpace hle hx

/-- On `(topSpectralSubspace A hA r)ᗮ`, the Rayleigh quadratic form of `A` is bounded above by the
`(r + 1)`-th sorted eigenvalue `hA.eigenvalues₀ ⟨r, _⟩` when `r < p`. -/
theorem inner_orthogonal_topSpectralSubspace_le {p r : ℕ} (hrp : r < p)
    (A : Matrix (Fin p) (Fin p) ℝ) (hA : A.IsHermitian)
    {w : EuclideanSpace ℝ (Fin p)} (hw : w ∈ (topSpectralSubspace A hA r)ᗮ) :
    ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) A w, w⟫_ℝ ≤
      hA.eigenvalues₀ ⟨r, by simp; omega⟩ * ‖w‖ ^ 2 := by
  let hAs := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let b := hAs.eigenvectorBasis finrank_euclideanSpace
  rw [topSpectralSubspace_def, b.orthogonal_spanIndices] at hw
  have hle : ∀ i ∈ ({i : Fin (Fintype.card (Fin p)) | (i : ℕ) < r}ᶜ : Set _),
      hAs.eigenvalues finrank_euclideanSpace i ≤ hA.eigenvalues₀ ⟨r, by simp; omega⟩ := by
    intro i hi
    have hi' : r ≤ (i : ℕ) := by simpa using hi
    exact hA.eigenvalues₀_antitone (Fin.le_def.mpr hi')
  simpa only [Matrix.toEuclideanCLM_apply, RCLike.re_to_real] using
    hAs.re_inner_apply_self_le_of_mem_spanIndices finrank_euclideanSpace hle hw

/-- **Davis–Kahan $\sin\Theta$ spectral projector bound for top-`r` eigenspaces**: if two
Hermitian matrices `A, B : Matrix (Fin p) (Fin p) ℝ` both have spectral gap at least `δ > 0`
between their `r`-th and `(r + 1)`-th sorted eigenvalues, then the orthogonal projectors onto
their leading `r`-dimensional spectral subspaces satisfy
`‖P_A - P_B‖_2 ≤ (2 / δ) ‖A - B‖_2`. -/
theorem davis_kahan_topSpectralSubspace {p r : ℕ} (hr0 : 0 < r) (hrp : r < p)
    {A B : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {δ : ℝ} (hδ : 0 < δ)
    (hgapA : hA.eigenvalues₀ ⟨r, by simp; omega⟩ + δ ≤ hA.eigenvalues₀ ⟨r - 1, by simp; omega⟩)
    (hgapB : hB.eigenvalues₀ ⟨r, by simp; omega⟩ + δ ≤ hB.eigenvalues₀ ⟨r - 1, by simp; omega⟩) :
    Submodule.projectionGap (topSpectralSubspace A hA r) (topSpectralSubspace B hB r) ≤
      (2 / δ) * Matrix.spectralNorm (A - B) := by
  let U := topSpectralSubspace A hA r
  let V := topSpectralSubspace B hB r
  by_cases hlarge : δ / 2 ≤ Matrix.spectralNorm (A - B)
  · have h1 : Submodule.projectionGap U V ≤ 1 := Submodule.projectionGap_le_one U V
    have h2 : 1 ≤ (2 / δ) * Matrix.spectralNorm (A - B) := by
      calc (1 : ℝ) = (2 / δ) * (δ / 2) := by field_simp [hδ.ne']
        _ ≤ (2 / δ) * Matrix.spectralNorm (A - B) :=
          mul_le_mul_of_nonneg_left hlarge (by positivity)
    exact h1.trans h2
  · push Not at hlarge
    let r_idx : Fin (Fintype.card (Fin p)) := ⟨r, by simp; omega⟩
    let r_prev : Fin (Fintype.card (Fin p)) := ⟨r - 1, by simp; omega⟩
    have hweyl := hA.abs_eigenvalues₀_sub_le_norm hB r_idx
    rw [← Matrix.spectralNorm_eq_l2OpNorm] at hweyl
    have hweyl_lt : |hA.eigenvalues₀ r_idx - hB.eigenvalues₀ r_idx| < δ / 2 :=
      hweyl.trans_lt hlarge
    obtain ⟨hweyl_low, hweyl_high⟩ := abs_lt.mp hweyl_lt
    have hAclm : ((Matrix.toEuclideanCLM (𝕜 := ℝ) A : EuclideanSpace ℝ (Fin p) →L[ℝ]
        EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin p)).IsSymmetric := by
      simpa only [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] using
        Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
    have hBclm : ((Matrix.toEuclideanCLM (𝕜 := ℝ) B : EuclideanSpace ℝ (Fin p) →L[ℝ]
        EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin p)).IsSymmetric := by
      simpa only [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] using
        Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
    have hAU : ∀ x ∈ U, (hB.eigenvalues₀ r_idx + δ / 2) * ‖x‖ ^ 2 ≤
        RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) A x, x⟫_ℝ := fun x hx ↦ by
      have h1 := le_inner_topSpectralSubspace hr0 hrp.le A hA hx
      have h2 : hB.eigenvalues₀ r_idx + δ / 2 ≤ hA.eigenvalues₀ r_prev := by linarith
      exact (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)).trans h1
    have hBV : ∀ w ∈ Vᗮ, RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) B w, w⟫_ℝ ≤
        hB.eigenvalues₀ r_idx * ‖w‖ ^ 2 := fun w hw ↦
      inner_orthogonal_topSpectralSubspace_le hrp B hB hw
    have hBV' : ∀ x ∈ V, (hA.eigenvalues₀ r_idx + δ / 2) * ‖x‖ ^ 2 ≤
        RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) B x, x⟫_ℝ := fun x hx ↦ by
      have h1 := le_inner_topSpectralSubspace hr0 hrp.le B hB hx
      have h2 : hA.eigenvalues₀ r_idx + δ / 2 ≤ hB.eigenvalues₀ r_prev := by linarith
      exact (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)).trans h1
    have hAU' : ∀ w ∈ Uᗮ, RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) A w, w⟫_ℝ ≤
        hA.eigenvalues₀ r_idx * ‖w‖ ^ 2 := fun w hw ↦
      inner_orthogonal_topSpectralSubspace_le hrp A hA hw
    have hdk := Submodule.projectionGap_le_norm_sub_div U V hAclm hBclm
      (fun x hx ↦ toEuclideanCLM_mem_topSpectralSubspace A hA r hx)
      (fun x hx ↦ toEuclideanCLM_mem_topSpectralSubspace B hB r hx)
      (half_pos hδ) hAU hBV hBV' hAU'
    have hnorm_eq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B - Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ =
        Matrix.spectralNorm (A - B) := by
      have hsub_clm : Matrix.toEuclideanCLM (𝕜 := ℝ) B - Matrix.toEuclideanCLM (𝕜 := ℝ) A =
          Matrix.toEuclideanCLM (𝕜 := ℝ) (B - A) := by
        ext v i
        simp [Matrix.toEuclideanCLM_apply]
      rw [hsub_clm, Matrix.l2_opNorm_toEuclideanCLM, ← Matrix.spectralNorm_eq_l2OpNorm,
        Matrix.spectralNorm_sub_rev]
    rw [hnorm_eq] at hdk
    calc Submodule.projectionGap U V
        ≤ Matrix.spectralNorm (A - B) / (δ / 2) := hdk
      _ = (2 / δ) * Matrix.spectralNorm (A - B) := by ring

/-- **Continuity of spectral projectors** for arbitrary symmetric positive-semidefinite square roots
$S_\beta^{1/2}, S_\beta^{-1/2}$ of $\widehat{L}_{\beta,\lambda}^{(p)}$. -/
theorem projector_continuity_symmReducedOp {X : Type*} {L N d p r : ℕ}
    (hN : 0 < N) (hr0 : 0 < r) (hrp : r < p)
    (k : Fin L → X → X → ℝ) (x : Fin N → X) (z : Fin p → X)
    (dk : Fin L → Fin N → Fin d → Fin p → ℝ)
    {lam γ δ M_C M_J M_W : ℝ}
    (hlam : 0 < lam) (hγ : 0 < γ) (hδ : 0 < δ) (hMC : 0 ≤ M_C) (hMJ : 0 ≤ M_J)
    (hC : ∀ ℓ, Matrix.spectralNorm (nystromC (k ℓ) x z) ≤ M_C)
    (hJ : ∀ ℓ, Matrix.spectralNorm (nystromJ (dk ℓ)) ≤ M_J)
    (hW_norm : ∀ ℓ, Matrix.spectralNorm (nystromW (k ℓ) z) ≤ M_W)
    {β β' : Fin L → ℝ} (hβ : β ∈ simplex L) (hβ' : β' ∈ simplex L)
    {Sβ_sqrt Sβ_inv_sqrt Sβ'_sqrt Sβ'_inv_sqrt : Matrix (Fin p) (Fin p) ℝ}
    (hSβ_sqrt_symm : Sβ_sqrtᵀ = Sβ_sqrt)
    (hSβ'_sqrt_symm : Sβ'_sqrtᵀ = Sβ'_sqrt)
    (hSβ_inv_symm : Sβ_inv_sqrtᵀ = Sβ_inv_sqrt)
    (hSβ'_inv_symm : Sβ'_inv_sqrtᵀ = Sβ'_inv_sqrt)
    (hSβ_sqrt_psd : Sβ_sqrt.PosSemidef)
    (hSβ'_sqrt_psd : Sβ'_sqrt.PosSemidef)
    (hSβ_sq : Sβ_sqrt * Sβ_sqrt = mixLReg N k z dk lam β)
    (hSβ'_sq : Sβ'_sqrt * Sβ'_sqrt = mixLReg N k z dk lam β')
    (hSβ_mul : Sβ_inv_sqrt * Sβ_sqrt = 1)
    (hSβ'_mul : Sβ'_sqrt * Sβ'_inv_sqrt = 1)
    (hSβ_norm : Matrix.spectralNorm Sβ_inv_sqrt ≤ (Real.sqrt (lam * γ))⁻¹)
    (hSβ'_norm : Matrix.spectralNorm Sβ'_inv_sqrt ≤ (Real.sqrt (lam * γ))⁻¹)
    (hgapβ : (isHermitian_symmReducedOp (mixSigma_transpose N k x z β) hSβ_inv_symm).eigenvalues₀
        ⟨r, by simp; omega⟩ + δ ≤
      (isHermitian_symmReducedOp (mixSigma_transpose N k x z β) hSβ_inv_symm).eigenvalues₀
        ⟨r - 1, by simp; omega⟩)
    (hgapβ' : (isHermitian_symmReducedOp (mixSigma_transpose N k x z β') hSβ'_inv_symm).eigenvalues₀
        ⟨r, by simp; omega⟩ + δ ≤
      (isHermitian_symmReducedOp (mixSigma_transpose N k x z β') hSβ'_inv_symm).eigenvalues₀
        ⟨r - 1, by simp; omega⟩) :
    Submodule.projectionGap
        (topSpectralSubspace (symmReducedOp (mixSigma N k x z β) Sβ_inv_sqrt)
          (isHermitian_symmReducedOp (mixSigma_transpose N k x z β) hSβ_inv_symm) r)
        (topSpectralSubspace (symmReducedOp (mixSigma N k x z β') Sβ'_inv_sqrt)
          (isHermitian_symmReducedOp (mixSigma_transpose N k x z β') hSβ'_inv_symm) r) ≤
      (2 * lipschitzConstSymmReducedOp N lam γ M_C M_J M_W / δ) * l1Norm (β - β') := by
  have hdk := davis_kahan_topSpectralSubspace hr0 hrp
    (isHermitian_symmReducedOp (mixSigma_transpose N k x z β) hSβ_inv_symm)
    (isHermitian_symmReducedOp (mixSigma_transpose N k x z β') hSβ'_inv_symm)
    hδ hgapβ hgapβ'
  have hlip := lipschitz_symmReducedOp hN k x z dk hlam hγ hMC hMJ hC hJ hW_norm hβ hβ'
    hSβ_sqrt_symm hSβ'_sqrt_symm hSβ_sqrt_psd hSβ'_sqrt_psd hSβ_sq hSβ'_sq hSβ_mul hSβ'_mul
    hSβ_norm hSβ'_norm
  calc Submodule.projectionGap
        (topSpectralSubspace (symmReducedOp (mixSigma N k x z β) Sβ_inv_sqrt)
          (isHermitian_symmReducedOp (mixSigma_transpose N k x z β) hSβ_inv_symm) r)
        (topSpectralSubspace (symmReducedOp (mixSigma N k x z β') Sβ'_inv_sqrt)
          (isHermitian_symmReducedOp (mixSigma_transpose N k x z β') hSβ'_inv_symm) r)
      ≤ (2 / δ) * Matrix.spectralNorm
          (symmReducedOp (mixSigma N k x z β) Sβ_inv_sqrt -
            symmReducedOp (mixSigma N k x z β') Sβ'_inv_sqrt) := hdk
    _ ≤ (2 / δ) * (lipschitzConstSymmReducedOp N lam γ M_C M_J M_W * l1Norm (β - β')) :=
        mul_le_mul_of_nonneg_left hlip (by positivity)
    _ = (2 * lipschitzConstSymmReducedOp N lam γ M_C M_J M_W / δ) * l1Norm (β - β') := by ring

/-- **Continuity of spectral projectors** on $U \subseteq \Delta_L$: if the spectral gap at rank
$r$ satisfies $\widehat{\mu}_r(A_\beta) - \widehat{\mu}_{r+1}(A_\beta) \ge \delta > 0$ uniformly
on $U \subseteq \Delta_L$, then the orthogonal spectral projector $P_\beta$ onto the leading
$r$-dimensional eigenspace of $A_\beta$ satisfies
$\|P_\beta - P_{\beta'}\|_2 \le \frac{2 C_0}{\delta} \|\beta - \beta'\|_1$ for all
$\beta, \beta' \in U$. -/
theorem projector_continuity_nystrom {X : Type*} {L N d p r : ℕ}
    (hN : 0 < N) (hr0 : 0 < r) (hrp : r < p)
    (k : Fin L → X → X → ℝ) (x : Fin N → X) (z : Fin p → X)
    (dk : Fin L → Fin N → Fin d → Fin p → ℝ)
    {lam γ δ M_C M_J M_W : ℝ}
    (hlam : 0 < lam) (hγ : 0 < γ) (hδ : 0 < δ) (hMC : 0 ≤ M_C) (hMJ : 0 ≤ M_J)
    (hW_symm : ∀ ℓ, (nystromW (k ℓ) z)ᵀ = nystromW (k ℓ) z)
    (hW : ∀ β ∈ simplex L, ∀ v : Fin p → ℝ, γ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (mixW k z β *ᵥ v))
    (hC : ∀ ℓ, Matrix.spectralNorm (nystromC (k ℓ) x z) ≤ M_C)
    (hJ : ∀ ℓ, Matrix.spectralNorm (nystromJ (dk ℓ)) ≤ M_J)
    (hW_norm : ∀ ℓ, Matrix.spectralNorm (nystromW (k ℓ) z) ≤ M_W)
    {U : Set (Fin L → ℝ)} (hU : U ⊆ simplex L)
    (hgap : ∀ β ∈ U,
      (isHermitian_canonicalSymmReducedOp k x z dk lam β).eigenvalues₀
          ⟨r, by simp; omega⟩ + δ ≤
        (isHermitian_canonicalSymmReducedOp k x z dk lam β).eigenvalues₀
          ⟨r - 1, by simp; omega⟩)
    {β β' : Fin L → ℝ} (hβ : β ∈ U) (hβ' : β' ∈ U) :
    Submodule.projectionGap
        (topSpectralSubspace (canonicalSymmReducedOp k x z dk lam β)
          (isHermitian_canonicalSymmReducedOp k x z dk lam β) r)
        (topSpectralSubspace (canonicalSymmReducedOp k x z dk lam β')
          (isHermitian_canonicalSymmReducedOp k x z dk lam β') r) ≤
      (2 * lipschitzConstSymmReducedOp N lam γ M_C M_J M_W / δ) * l1Norm (β - β') := by
  have hdk := davis_kahan_topSpectralSubspace hr0 hrp
    (isHermitian_canonicalSymmReducedOp k x z dk lam β)
    (isHermitian_canonicalSymmReducedOp k x z dk lam β')
    hδ (hgap β hβ) (hgap β' hβ')
  have hlip := lipschitz_canonicalSymmReducedOp hN k x z dk hlam hγ hMC hMJ hW_symm hW
    hC hJ hW_norm (hU hβ) (hU hβ')
  calc Submodule.projectionGap
        (topSpectralSubspace (canonicalSymmReducedOp k x z dk lam β)
          (isHermitian_canonicalSymmReducedOp k x z dk lam β) r)
        (topSpectralSubspace (canonicalSymmReducedOp k x z dk lam β')
          (isHermitian_canonicalSymmReducedOp k x z dk lam β') r)
      ≤ (2 / δ) * Matrix.spectralNorm
          (canonicalSymmReducedOp k x z dk lam β -
            canonicalSymmReducedOp k x z dk lam β') := hdk
    _ ≤ (2 / δ) * (lipschitzConstSymmReducedOp N lam γ M_C M_J M_W * l1Norm (β - β')) :=
        mul_le_mul_of_nonneg_left hlip (by positivity)
    _ = (2 * lipschitzConstSymmReducedOp N lam γ M_C M_J M_W / δ) * l1Norm (β - β') := by ring

end SpectralProjectorContinuity

/-! ### 3. Existence of a Global Minimizer on the Probability Simplex -/

section ExistenceOfMinimizer

/-- Weierstrass attainment on the probability simplex: every continuous real-valued objective
on `simplex L` attains a global minimum when `Fin L` is nonempty. -/
theorem exists_isMinOn_simplex {L : ℕ} [Nonempty (Fin L)] {F : (Fin L → ℝ) → ℝ}
    (hF : ContinuousOn F (simplex L)) :
    ∃ βStar ∈ simplex L, ∀ β ∈ simplex L, F βStar ≤ F β := by
  obtain ⟨βStar, hβStar, hmin⟩ :=
    (isCompact_simplex L).exists_isMinOn simplex_nonempty hF
  exact ⟨βStar, hβStar, fun β hβ ↦ hmin hβ⟩

/-- **Existence of a global minimizer on $\Delta_L$**: if $\widehat{L}_{\beta,\lambda}^{(p)}$ is
positive definite for every $\beta \in \Delta_L$ and the outer objective $F$ is continuous on
$\Delta_L$, then $F$ attains a global minimum at some $\beta^\star \in \Delta_L$ where the
regularized Nyström pencil is positive definite. -/
theorem exists_global_minimizer_on_simplex {X : Type*} {L N d p : ℕ} [Nonempty (Fin L)]
    (k : Fin L → X → X → ℝ) (z : Fin p → X)
    (dk : Fin L → Fin N → Fin d → Fin p → ℝ) (lam : ℝ)
    (hpd : ∀ β ∈ simplex L, (mixLReg N k z dk lam β).PosDef)
    {F : (Fin L → ℝ) → ℝ} (hF : ContinuousOn F (simplex L)) :
    ∃ βStar ∈ simplex L,
      (mixLReg N k z dk lam βStar).PosDef ∧ ∀ β ∈ simplex L, F βStar ≤ F β := by
  obtain ⟨βStar, hβStar, hmin⟩ := exists_isMinOn_simplex hF
  exact ⟨βStar, hβStar, hpd βStar hβStar, hmin⟩

/-- **Existence of a global minimizer on $\Delta_L$ under uniform landmark coercivity**:
combines uniform positive definiteness of $\widehat{L}_{\beta,\lambda}^{(p)}$ with Weierstrass
attainment on `simplex L`. -/
theorem exists_global_minimizer_on_simplex_of_uniform_pd {X : Type*} {L N d p : ℕ}
    [Nonempty (Fin L)]
    (k : Fin L → X → X → ℝ) (z : Fin p → X)
    (dk : Fin L → Fin N → Fin d → Fin p → ℝ)
    {lam γ : ℝ} (hlam : 0 < lam) (hγ : 0 < γ)
    (hW_symm : ∀ ℓ, (nystromW (k ℓ) z)ᵀ = nystromW (k ℓ) z)
    (hW : ∀ β ∈ simplex L, ∀ v : Fin p → ℝ, γ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (mixW k z β *ᵥ v))
    {F : (Fin L → ℝ) → ℝ} (hF : ContinuousOn F (simplex L)) :
    ∃ βStar ∈ simplex L,
      (mixLReg N k z dk lam βStar).PosDef ∧ ∀ β ∈ simplex L, F βStar ≤ F β :=
  exists_global_minimizer_on_simplex k z dk lam
    (fun _ hβ ↦ uniform_pd_mixLReg k z dk hlam hγ hW_symm hW hβ) hF

/-- Continuity of the mixture landmark Gram matrix `β ↦ mixW k z β`. -/
theorem continuous_mixW {X : Type*} {L p : ℕ} (k : Fin L → X → X → ℝ) (z : Fin p → X) :
    Continuous (mixW k z) := by
  have heq : mixW k z = fun β ↦ ∑ ℓ, β ℓ • nystromW (k ℓ) z := by
    ext β
    rw [mixW_def]
  rw [heq]
  exact continuous_finsetSum Finset.univ fun ℓ _ ↦
    (continuous_apply ℓ).smul continuous_const

/-- Global minimizer attainment for the composite outer-loop variational objective
`totalObjective` on `simplex L` when its inner-loop arguments and regularizer `Ω` vary
continuously on `simplex L`. -/
theorem exists_global_minimizer_totalObjective {X : Type*} {L N d p r : ℕ}
    [Nonempty (Fin L)]
    (k : Fin L → X → X → ℝ) (z : Fin p → X)
    (dk : Fin L → Fin N → Fin d → Fin p → ℝ) (lam : ℝ)
    (hpd : ∀ β ∈ simplex L, (mixLReg N k z dk lam β).PosDef)
    (τ α γ ζ ρ η : ℝ)
    (μ : (Fin L → ℝ) → Fin r → ℝ) (Φ : (Fin L → ℝ) → Fin r → Fin N → ℝ)
    (A : (Fin L → ℝ) → Fin r → Fin p → ℝ) (GΦ : (Fin L → ℝ) → Fin r → Fin N → ℝ)
    (lamHat : (Fin L → ℝ) → Fin r → ℝ) (Ω : (Fin L → ℝ) → ℝ)
    (hμ : ContinuousOn μ (simplex L)) (hΦ : ContinuousOn Φ (simplex L))
    (hA : ContinuousOn A (simplex L)) (hGΦ : ContinuousOn GΦ (simplex L))
    (hlamHat : ContinuousOn lamHat (simplex L)) (hΩ : ContinuousOn Ω (simplex L)) :
    ∃ βStar ∈ simplex L,
      (mixLReg N k z dk lam βStar).PosDef ∧
      ∀ β ∈ simplex L,
        totalObjective τ α γ ζ ρ η (μ βStar) (Φ βStar) (mixW k z βStar)
          (A βStar) (GΦ βStar) (lamHat βStar) Ω βStar ≤
        totalObjective τ α γ ζ ρ η (μ β) (Φ β) (mixW k z β)
          (A β) (GΦ β) (lamHat β) Ω β := by
  have hinner : ∀ (u v : (Fin L → ℝ) → Fin N → ℝ),
      ContinuousOn u (simplex L) → ContinuousOn v (simplex L) →
      ContinuousOn (fun β ↦ empL2Inner N (u β) (v β)) (simplex L) := fun u v hu hv ↦ by
    simp only [empL2Inner_def]
    exact continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun i _ ↦
      ((continuous_apply i).comp_continuousOn hu).mul ((continuous_apply i).comp_continuousOn hv))
  have heig : ContinuousOn (fun β ↦ eigLoss (μ β)) (simplex L) := by
    simp only [eigLoss_def]
    exact (continuousOn_finsetSum Finset.univ fun j _ ↦
      (continuous_apply j).comp_continuousOn hμ).neg
  have hsub : ContinuousOn (fun β ↦ subLoss N r η (Φ β)) (simplex L) := by
    simp only [subLoss_def]
    have hΦj : ∀ j : Fin r, ContinuousOn (fun β ↦ Φ β j) (simplex L) := fun j ↦
      (continuous_apply j).comp_continuousOn hΦ
    refine ((continuousOn_finsetSum Finset.univ fun j _ ↦
        (hinner _ _ continuousOn_const (hΦj j)).pow 2).add
      (continuousOn_finsetSum Finset.univ fun j _ ↦
        ((hinner _ _ (hΦj j) (hΦj j)).sub continuousOn_const).pow 2)).add
      (continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun j _ ↦
        continuousOn_finsetSum Finset.univ fun m _ ↦ ?_))
    by_cases hjm : j < m
    · simp only [hjm, ↓reduceIte]
      exact (hinner _ _ (hΦj j) (hΦj m)).pow 2
    · simp only [hjm, ↓reduceIte]
      exact continuousOn_const
  have hrkhs : ContinuousOn (fun β ↦ ∑ j : Fin r, rkhsLoss (mixW k z β) (A β j)) (simplex L) := by
    refine continuousOn_finsetSum Finset.univ fun j _ ↦ ?_
    simp only [rkhsLoss_def, dotProduct, Matrix.mulVec]
    have hAj : ContinuousOn (fun β ↦ A β j) (simplex L) :=
      (continuous_apply j).comp_continuousOn hA
    refine continuousOn_finsetSum Finset.univ fun m _ ↦
      ((continuous_apply m).comp_continuousOn hAj).mul
        (continuousOn_finsetSum Finset.univ fun n _ ↦ ?_)
    have hWmn : ContinuousOn (fun β ↦ mixW k z β m n) (simplex L) :=
      ((continuous_apply n).comp ((continuous_apply m).comp (continuous_mixW k z))).continuousOn
    exact hWmn.mul ((continuous_apply n).comp_continuousOn hAj)
  have hpde : ContinuousOn (fun β ↦ ∑ j : Fin r, pdeLoss N (GΦ β j) (Φ β j) (lamHat β j))
      (simplex L) := by
    refine continuousOn_finsetSum Finset.univ fun j _ ↦ ?_
    simp only [pdeLoss_def]
    have hGΦj : ContinuousOn (fun β ↦ GΦ β j) (simplex L) :=
      (continuous_apply j).comp_continuousOn hGΦ
    have hΦj : ContinuousOn (fun β ↦ Φ β j) (simplex L) :=
      (continuous_apply j).comp_continuousOn hΦ
    have hlj : ContinuousOn (fun β ↦ lamHat β j) (simplex L) :=
      (continuous_apply j).comp_continuousOn hlamHat
    exact continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun i _ ↦
      (((continuous_apply i).comp_continuousOn hGΦj).add
        (hlj.mul ((continuous_apply i).comp_continuousOn hΦj))).pow 2)
  have htot : ContinuousOn (fun β ↦ totalObjective τ α γ ζ ρ η (μ β) (Φ β) (mixW k z β)
      (A β) (GΦ β) (lamHat β) Ω β) (simplex L) := by
    simp only [totalObjective_def]
    exact ((((continuousOn_const.mul heig).add (continuousOn_const.mul hsub)).add
      (continuousOn_const.mul hrkhs)).add (continuousOn_const.mul hpde)).add
      (continuousOn_const.mul hΩ)
  exact exists_global_minimizer_on_simplex k z dk lam hpd htot

end ExistenceOfMinimizer

/-! ### 4. Generator Residual Control and Spectral Gap Proximity -/

section ResidualControl

/-- Distance $\mathrm{dist}(\phi, S) = \|\phi - P_S \phi\|$ from an element $\phi$ of a real inner
product space to a subspace $S$ admitting an orthogonal projection. -/
def subspaceDist {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ϕ : H) (S : Submodule ℝ H) [S.HasOrthogonalProjection] : ℝ :=
  ‖ϕ - S.starProjection ϕ‖

/-- Unfolding formula for `subspaceDist`. -/
theorem subspaceDist_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ϕ : H) (S : Submodule ℝ H) [S.HasOrthogonalProjection] :
    subspaceDist ϕ S = ‖ϕ - S.starProjection ϕ‖ := rfl

/-- `subspaceDist` is nonnegative. -/
theorem subspaceDist_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ϕ : H) (S : Submodule ℝ H) [S.HasOrthogonalProjection] :
    0 ≤ subspaceDist ϕ S :=
  norm_nonneg _

/-- `subspaceDist ϕ S` coincides with the metric infimal distance `Metric.infDist ϕ S`. -/
theorem subspaceDist_eq_infDist {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ϕ : H) (S : Submodule ℝ H) [S.HasOrthogonalProjection] :
    subspaceDist ϕ S = Metric.infDist ϕ S := by
  rw [subspaceDist_def, ← dist_eq_norm, S.dist_starProjection_eq_infDist ϕ]

/-- `subspaceDist ϕ S` equals the norm of the orthogonal complement projection
`‖Sᗮ.starProjection ϕ‖`. -/
theorem subspaceDist_eq_norm_orthogonal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ϕ : H) (S : Submodule ℝ H) [S.HasOrthogonalProjection] :
    subspaceDist ϕ S = ‖Sᗮ.starProjection ϕ‖ := by
  rw [subspaceDist_def, S.starProjection_orthogonal', sub_apply, one_apply_eq_self]

/-- `subspaceDist ϕ S` is at most `‖ϕ‖`. -/
theorem subspaceDist_le_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ϕ : H) (S : Submodule ℝ H) [S.HasOrthogonalProjection] :
    subspaceDist ϕ S ≤ ‖ϕ‖ := by
  rw [subspaceDist_eq_norm_orthogonal]
  exact Sᗮ.norm_starProjection_apply_le ϕ

/-- `subspaceDist ϕ S = 0` if and only if `ϕ ∈ S`. -/
@[simp]
theorem subspaceDist_eq_zero_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ϕ : H) (S : Submodule ℝ H) [S.HasOrthogonalProjection] :
    subspaceDist ϕ S = 0 ↔ ϕ ∈ S := by
  rw [subspaceDist_def, norm_eq_zero, sub_eq_zero, eq_comm, S.starProjection_eq_self_iff]

/-- Closed spectral subspace $\mathcal{E}_I = \overline{\mathrm{span}}\{e_i : i \in I\}$
spanned by a subset $I$ of a Hilbert basis `e`. -/
def clusterEigenspace {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e : HilbertBasis ι ℝ H) (I : Set ι) : Submodule ℝ H :=
  (Submodule.span ℝ (e '' I)).topologicalClosure

/-- Unfolding formula for `clusterEigenspace`. -/
theorem clusterEigenspace_def {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e : HilbertBasis ι ℝ H) (I : Set ι) :
    clusterEigenspace e I = (Submodule.span ℝ (e '' I)).topologicalClosure := rfl

instance instCompleteSpaceClusterEigenspace {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (e : HilbertBasis ι ℝ H) (I : Set ι) :
    CompleteSpace (clusterEigenspace e I) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- For a finite index cluster `I : Finset ι`, `clusterEigenspace e (I : Set ι)` equals the
algebraic span `Submodule.span ℝ (e '' (I : Set ι))`. -/
theorem clusterEigenspace_finset_eq_span {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (e : HilbertBasis ι ℝ H) (I : Finset ι) :
    clusterEigenspace e (I : Set ι) = Submodule.span ℝ (e '' (I : Set ι)) := by
  have hfin : (e '' (I : Set ι)).Finite := I.finite_toSet.image e
  let : FiniteDimensional ℝ (Submodule.span ℝ (e '' (I : Set ι))) :=
    FiniteDimensional.span_of_finite ℝ hfin
  exact (Submodule.span ℝ (e '' (I : Set ι)))
    |>.isClosed_of_finiteDimensional.submodule_topologicalClosure_eq

/-- For a singleton `{m}`, `clusterEigenspace e {m}` equals `Submodule.span ℝ {e m}`. -/
theorem clusterEigenspace_singleton_eq_span {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (e : HilbertBasis ι ℝ H) (m : ι) :
    clusterEigenspace e {m} = Submodule.span ℝ {e m} := by
  have heq : ({m} : Set ι) = (({m} : Finset ι) : Set ι) := by simp
  rw [heq, clusterEigenspace_finset_eq_span]
  simp

private lemma inner_basis_sub_starProjection_of_mem {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : HilbertBasis ι ℝ H) (I : Set ι) (ϕ : H) {j : ι} (hj : j ∈ I) :
    ⟪e j, ϕ - (clusterEigenspace e I).starProjection ϕ⟫_ℝ = 0 := by
  have hej : e j ∈ clusterEigenspace e I :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨j, hj, rfl⟩)
  rw [real_inner_comm]
  exact (clusterEigenspace e I).starProjection_inner_eq_zero ϕ (e j) hej

private lemma inner_basis_sub_starProjection_of_notMem {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : HilbertBasis ι ℝ H) (I : Set ι) (ϕ : H) {j : ι} (hj : j ∉ I) :
    ⟪e j, ϕ - (clusterEigenspace e I).starProjection ϕ⟫_ℝ = ⟪e j, ϕ⟫_ℝ := by
  classical
  have horth_span : e j ∈ (Submodule.span ℝ (e '' I))ᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro y ⟨i, hi, rfl⟩
      have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
      exact (orthonormal_iff_ite.mp e.orthonormal i j).trans
        (ite_eq_right_iff.mpr fun h ↦ (hij h).elim)
    · exact inner_zero_left _
    · intro u v _ _ hu' hv'
      rw [inner_add_left, hu', hv', add_zero]
    · intro c u _ hu'
      rw [inner_smul_left, conj_trivial, hu', mul_zero]
  have hle : clusterEigenspace e I ≤ (Submodule.span ℝ (e '' I))ᗮᗮ :=
    (Submodule.span ℝ (e '' I)).topologicalClosure_minimal
      (Submodule.le_orthogonal_orthogonal _)
      (Submodule.isClosed_orthogonal _)
  have hp_orth : ⟪e j, (clusterEigenspace e I).starProjection ϕ⟫_ℝ = 0 :=
    hle ((clusterEigenspace e I).starProjection_apply_mem ϕ) (e j) horth_span
  rw [inner_sub_right, hp_orth, sub_zero]

private lemma norm_sq_eq_tsum_inner_sq {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e : HilbertBasis ι ℝ H) (ψ : H) :
    ‖ψ‖ ^ 2 = ∑' j : ι, ⟪e j, ψ⟫_ℝ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← e.tsum_inner_mul_inner ψ ψ]
  refine tsum_congr fun j ↦ ?_
  rw [real_inner_comm ψ (e j), sq]

private lemma summable_inner_sq {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e : HilbertBasis ι ℝ H) (ψ : H) :
    Summable fun j : ι ↦ ⟪e j, ψ⟫_ℝ ^ 2 := by
  have hs := e.summable_inner_mul_inner ψ ψ
  refine hs.congr fun j ↦ ?_
  rw [real_inner_comm ψ (e j), sq]

/-- **Cluster residual gap bound on closed spectral subspaces**: for a symmetric bounded
generator `G` with Hilbert eigenbasis `(e_j)` and eigenvalues `{-eigVal j}`, any cluster
`I : Set ι`, and any `lam, γ_I` with `0 < γ_I` and `∀ j ∉ I, γ_I ≤ |eigVal j - lam|`,
$$\mathrm{dist}(\phi, \mathcal{E}_I) \le \frac{\|(\mathcal{G} + \lambda)\phi\|}{\gamma_I}.$$ -/
theorem residual_gap_cluster_set {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : HilbertBasis ι ℝ H) (G : H →L[ℝ] H) (hG : (G : H →ₗ[ℝ] H).IsSymmetric)
    (eigVal : ι → ℝ) (hGe : ∀ j : ι, G (e j) = (- eigVal j) • e j)
    (I : Set ι) {lam γ_I : ℝ} (hγ : 0 < γ_I)
    (hgap : ∀ j : ι, j ∉ I → γ_I ≤ |eigVal j - lam|) (ϕ : H) :
    subspaceDist ϕ (clusterEigenspace e I) ≤ ‖G ϕ + lam • ϕ‖ / γ_I := by
  classical
  let E_I := clusterEigenspace e I
  let ψ := ϕ - E_I.starProjection ϕ
  let res := G ϕ + lam • ϕ
  have hres_coeff : ∀ j : ι, ⟪e j, res⟫_ℝ = (lam - eigVal j) * ⟪e j, ϕ⟫_ℝ := fun j ↦ by
    have hsym : ⟪e j, G ϕ⟫_ℝ = ⟪G (e j), ϕ⟫_ℝ := by
      rw [real_inner_comm, hG.apply_clm ϕ (e j), real_inner_comm]
    rw [inner_add_right, inner_smul_right, hsym, hGe j, inner_smul_left, conj_trivial]
    ring
  have hterm : ∀ j : ι, γ_I ^ 2 * ⟪e j, ψ⟫_ℝ ^ 2 ≤ ⟪e j, res⟫_ℝ ^ 2 := fun j ↦ by
    rw [hres_coeff j]
    by_cases hj : j ∈ I
    · rw [inner_basis_sub_starProjection_of_mem e I ϕ hj]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      exact sq_nonneg _
    · rw [inner_basis_sub_starProjection_of_notMem e I ϕ hj]
      have hdist_ge : γ_I ^ 2 ≤ (lam - eigVal j) ^ 2 := by
        have h1 : γ_I ≤ |lam - eigVal j| := by
          rw [abs_sub_comm]
          exact hgap j hj
        calc γ_I ^ 2 ≤ |lam - eigVal j| ^ 2 := pow_le_pow_left₀ hγ.le h1 2
          _ = (lam - eigVal j) ^ 2 := sq_abs _
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hdist_ge (sq_nonneg _)
  have hsum_psi : Summable fun j : ι ↦ γ_I ^ 2 * ⟪e j, ψ⟫_ℝ ^ 2 :=
    (summable_inner_sq e ψ).mul_left (γ_I ^ 2)
  have hsum_res : Summable fun j : ι ↦ ⟪e j, res⟫_ℝ ^ 2 := summable_inner_sq e res
  have hsq_le : γ_I ^ 2 * ‖ψ‖ ^ 2 ≤ ‖res‖ ^ 2 := by
    rw [norm_sq_eq_tsum_inner_sq e ψ, norm_sq_eq_tsum_inner_sq e res, ← tsum_mul_left]
    exact hsum_psi.tsum_le_tsum hterm hsum_res
  have hlin_le : γ_I * ‖ψ‖ ≤ ‖res‖ := by
    have hpow : (γ_I * ‖ψ‖) ^ 2 ≤ ‖res‖ ^ 2 := by
      rw [mul_pow]
      exact hsq_le
    exact (sq_le_sq₀ (by positivity) (norm_nonneg res)).mp hpow
  rw [subspaceDist_def]
  exact (le_div_iff₀' hγ).mpr hlin_le

/-- **Cluster residual gap bound for a finite cluster `I : Finset ι`**:
$$\mathrm{dist}(\phi, \mathcal{E}_I) \le \frac{\|(\mathcal{G} + \lambda)\phi\|}{\gamma_I}.$$ -/
theorem residual_gap_cluster {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : HilbertBasis ι ℝ H) (G : H →L[ℝ] H) (hG : (G : H →ₗ[ℝ] H).IsSymmetric)
    (eigVal : ι → ℝ) (hGe : ∀ j : ι, G (e j) = (- eigVal j) • e j)
    (I : Finset ι) {lam γ_I : ℝ} (hγ : 0 < γ_I)
    (hgap : ∀ j : ι, j ∉ I → γ_I ≤ |eigVal j - lam|) (ϕ : H) :
    subspaceDist ϕ (clusterEigenspace e (I : Set ι)) ≤ ‖G ϕ + lam • ϕ‖ / γ_I :=
  residual_gap_cluster_set e G hG eigVal hGe (I : Set ι) hγ
    (fun j hj ↦ hgap j (by simpa using hj)) ϕ

/-- **Cluster residual gap bound evaluated at an eigenvalue `eigVal i` of a cluster member
`i ∈ I`**. -/
theorem residual_gap_cluster_at_member {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : HilbertBasis ι ℝ H) (G : H →L[ℝ] H) (hG : (G : H →ₗ[ℝ] H).IsSymmetric)
    (eigVal : ι → ℝ) (hGe : ∀ j : ι, G (e j) = (- eigVal j) • e j)
    (I : Set ι) {i : ι} (hi : i ∈ I) {γ_I : ℝ} (hγ : 0 < γ_I)
    (hgap : ∀ j : ι, j ∉ I → ∀ k ∈ I, γ_I ≤ |eigVal j - eigVal k|) (ϕ : H) :
    subspaceDist ϕ (clusterEigenspace e I) ≤ ‖G ϕ + eigVal i • ϕ‖ / γ_I :=
  residual_gap_cluster_set e G hG eigVal hGe I hγ (fun j hj ↦ hgap j hj i hi) ϕ

private instance instCompleteSpaceSpanSingleton {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (v : H) :
    CompleteSpace (Submodule.span ℝ ({v} : Set H)) :=
  (Submodule.span ℝ ({v} : Set H)).isClosed_of_finiteDimensional.completeSpace_coe

/-- **Single-mode residual gap bound**: for a symmetric bounded generator $\mathcal{G}$ with
eigenvalues $\{-\lambda_j\}$ and spectral gap $\gamma_m > 0$ at mode $m$
($|\lambda_j - \lambda_m| \ge \gamma_m$ for all $j \ne m$),
$$\mathrm{dist}(\phi, \mathrm{span}\{e_m\}) \le
  \frac{\|\mathcal{G}\phi + \lambda_m\phi\|}{\gamma_m}.$$ -/
theorem residual_gap_single_mode {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : HilbertBasis ι ℝ H) (G : H →L[ℝ] H) (hG : (G : H →ₗ[ℝ] H).IsSymmetric)
    (eigVal : ι → ℝ) (hGe : ∀ j : ι, G (e j) = (- eigVal j) • e j)
    (m : ι) {γ_m : ℝ} (hγ : 0 < γ_m)
    (hgap : ∀ j : ι, j ≠ m → γ_m ≤ |eigVal j - eigVal m|) (ϕ : H) :
    subspaceDist ϕ (Submodule.span ℝ {e m}) ≤ ‖G ϕ + eigVal m • ϕ‖ / γ_m := by
  have hbound := residual_gap_cluster_set e G hG eigVal hGe {m} hγ
    (fun j hj ↦ hgap j (by simpa using hj)) ϕ
  have heq := clusterEigenspace_singleton_eq_span e m
  have hproj : (Submodule.span ℝ {e m}).starProjection ϕ =
      (clusterEigenspace e {m}).starProjection ϕ := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · rw [← heq]
      exact (clusterEigenspace e {m}).starProjection_apply_mem ϕ
    · intro w hw
      rw [← heq] at hw
      exact (clusterEigenspace e {m}).starProjection_inner_eq_zero ϕ w hw
  rw [subspaceDist_def, hproj, ← subspaceDist_def]
  exact hbound

/-- **Single-mode residual gap bound for unit-norm states (`‖ϕ‖ = 1`)**, yielding both the
subspace distance estimate and the squared projection-defect bound
$1 - \|P_{\mathrm{span}\{e_m\}} \phi\|^2 \le (\|\mathcal{G}\phi + \lambda_m\phi\| / \gamma_m)^2$. -/
theorem residual_gap_single_mode_unit {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : HilbertBasis ι ℝ H) (G : H →L[ℝ] H) (hG : (G : H →ₗ[ℝ] H).IsSymmetric)
    (eigVal : ι → ℝ) (hGe : ∀ j : ι, G (e j) = (- eigVal j) • e j)
    (m : ι) {γ_m : ℝ} (hγ : 0 < γ_m)
    (hgap : ∀ j : ι, j ≠ m → γ_m ≤ |eigVal j - eigVal m|)
    {ϕ : H} (hϕ : ‖ϕ‖ = 1) :
    let S := Submodule.span ℝ {e m}
    subspaceDist ϕ S ≤ ‖G ϕ + eigVal m • ϕ‖ / γ_m ∧
      1 - ‖S.starProjection ϕ‖ ^ 2 ≤ (‖G ϕ + eigVal m • ϕ‖ / γ_m) ^ 2 := by
  have hdist := residual_gap_single_mode e G hG eigVal hGe m hγ hgap ϕ
  refine ⟨hdist, ?_⟩
  have hpyth := Submodule.norm_sq_eq_add_norm_sq_starProjection ϕ (Submodule.span ℝ {e m})
  rw [hϕ, one_pow, add_comm] at hpyth
  have hsub : 1 - ‖(Submodule.span ℝ {e m}).starProjection ϕ‖ ^ 2 =
      ‖(Submodule.span ℝ {e m})ᗮ.starProjection ϕ‖ ^ 2 := by linarith
  rw [hsub, ← subspaceDist_eq_norm_orthogonal]
  exact pow_le_pow_left₀ (subspaceDist_nonneg _ _) hdist 2

/-- **Single-mode residual gap bound in infimum form** with
$\gamma_m = \inf_{j \ne m} |\lambda_j - \lambda_m| > 0$. -/
theorem residual_gap_single_mode_sInf {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : HilbertBasis ι ℝ H) (G : H →L[ℝ] H) (hG : (G : H →ₗ[ℝ] H).IsSymmetric)
    (eigVal : ι → ℝ) (hGe : ∀ j : ι, G (e j) = (- eigVal j) • e j)
    (m : ι)
    (hγ : 0 < sInf ((fun j ↦ |eigVal j - eigVal m|) '' {j : ι | j ≠ m})) (ϕ : H) :
    subspaceDist ϕ (Submodule.span ℝ {e m}) ≤
      ‖G ϕ + eigVal m • ϕ‖ /
        sInf ((fun j ↦ |eigVal j - eigVal m|) '' {j : ι | j ≠ m}) := by
  have hbdd : BddBelow ((fun j ↦ |eigVal j - eigVal m|) '' {j : ι | j ≠ m}) :=
    ⟨0, by rintro _ ⟨j, _, rfl⟩; exact abs_nonneg _⟩
  refine residual_gap_single_mode e G hG eigVal hGe m hγ (fun j hj ↦ ?_) ϕ
  exact csInf_le hbdd ⟨j, hj, rfl⟩

/-- **Cluster residual gap bound in infimum form** with
$\gamma_I = \inf_{j \notin I, i \in I} |\lambda_j - \lambda_i| > 0$. -/
theorem residual_gap_cluster_sInf {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : HilbertBasis ι ℝ H) (G : H →L[ℝ] H) (hG : (G : H →ₗ[ℝ] H).IsSymmetric)
    (eigVal : ι → ℝ) (hGe : ∀ j : ι, G (e j) = (- eigVal j) • e j)
    (I : Set ι) {i : ι} (hi : i ∈ I)
    (hγ : 0 < sInf ((fun p : ι × ι ↦ |eigVal p.1 - eigVal p.2|) '' (Iᶜ ×ˢ I))) (ϕ : H) :
    subspaceDist ϕ (clusterEigenspace e I) ≤
      ‖G ϕ + eigVal i • ϕ‖ /
        sInf ((fun p : ι × ι ↦ |eigVal p.1 - eigVal p.2|) '' (Iᶜ ×ˢ I)) := by
  have hbdd : BddBelow ((fun p : ι × ι ↦ |eigVal p.1 - eigVal p.2|) '' (Iᶜ ×ˢ I)) :=
    ⟨0, by rintro _ ⟨p, _, rfl⟩; exact abs_nonneg _⟩
  refine residual_gap_cluster_at_member e G hG eigVal hGe I hi hγ (fun j hj k hk ↦ ?_) ϕ
  exact csInf_le hbdd ⟨(j, k), ⟨hj, hk⟩, rfl⟩

end ResidualControl

/-! ### 5. Non-Vacuity Witnesses -/

section Witnesses

private lemma eigenvalues₀_fin_two_diagonal {a b : ℝ} (hab : b ≤ a)
    (hM : (Matrix.diagonal ![a, b]).IsHermitian) :
    hM.eigenvalues₀ ⟨0, by simp⟩ = a ∧ hM.eigenvalues₀ ⟨1, by simp⟩ = b := by
  have hsort := hM.sort_roots_charpoly_eq_eigenvalues₀
  have hpoly : (Matrix.diagonal ![a, b]).charpoly =
      (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) := by
    rw [Matrix.charpoly_diagonal, Fin.prod_univ_two]
    simp
  have hroots : (Matrix.diagonal ![a, b]).charpoly.roots = a ::ₘ {b} := by
    rw [hpoly, Polynomial.roots_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero a) (Polynomial.X_sub_C_ne_zero b)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    simp
  rw [hroots] at hsort
  have hlist : ((a ::ₘ ({b} : Multiset ℝ)).map RCLike.re).sort (· ≥ ·) = [a, b] := by
    simp only [Multiset.map_cons, Multiset.map_singleton, RCLike.re_to_real]
    rw [Multiset.sort_cons]
    · simp
    · intro x hx
      simp only [Multiset.mem_singleton] at hx
      subst hx
      exact hab
  rw [hlist] at hsort
  have h0 : a = hM.eigenvalues₀ ⟨0, by simp⟩ := by
    simpa using congrArg (fun l : List ℝ ↦ l.getD 0 0) hsort
  have h1 : b = hM.eigenvalues₀ (Fin.cast (Fintype.card_fin 2).symm 1) := by
    simpa using congrArg (fun l : List ℝ ↦ l.getD 1 0) hsort
  exact ⟨h0.symm, h1.symm⟩

/-- Concrete `Fin 2` non-vacuity witness for `symmReducedOp`, `topSpectralSubspace`,
`davis_kahan_topSpectralSubspace`, `exists_isMinOn_simplex`, and `residual_gap_single_mode`. -/
theorem spectralStability_fin_two_witness :
    let SigmaMat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
    let S_inv_sqrt : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 / 2 : ℝ), 1]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 1]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 2]
    let hA : A.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact Matrix.isSymm_diagonal _
    let hB : B.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact Matrix.isSymm_diagonal _
    let e := (EuclideanSpace.basisFun (Fin 2) ℝ).toHilbertBasis
    let G := - Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![1, 4])
    symmReducedOp SigmaMat S_inv_sqrt = 1 ∧
      Module.finrank ℝ (topSpectralSubspace A hA 1) = 1 ∧
      Submodule.projectionGap (topSpectralSubspace A hA 1) (topSpectralSubspace B hB 1) ≤
        (2 / 1) * Matrix.spectralNorm (A - B) ∧
      (∃ βStar ∈ simplex 2, ∀ β ∈ simplex 2, (βStar 0 + 2 * βStar 1) ≤ β 0 + 2 * β 1) ∧
      subspaceDist (e 0) (Submodule.span ℝ {e 0}) ≤ ‖G (e 0) + (1 : ℝ) • e 0‖ / 3 := by
  dsimp only
  have hA : (Matrix.diagonal ![(3 : ℝ), 1]).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.isSymm_diagonal _
  have hB : (Matrix.diagonal ![(3 : ℝ), 2]).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.isSymm_diagonal _
  obtain ⟨hA0, hA1⟩ := eigenvalues₀_fin_two_diagonal (by norm_num) hA
  obtain ⟨hB0, hB1⟩ := eigenvalues₀_fin_two_diagonal (by norm_num) hB
  refine ⟨?_, finrank_topSpectralSubspace_of_le (by omega) _ hA, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [symmReducedOp, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  · refine davis_kahan_topSpectralSubspace (by omega) (by omega) hA hB (by norm_num) ?_ ?_
    · rw [hA0, hA1]; norm_num
    · rw [hB0, hB1]; norm_num
  · refine exists_isMinOn_simplex (L := 2) (F := fun β ↦ β 0 + 2 * β 1) ?_
    exact ((continuous_apply 0).add (continuous_const.mul (continuous_apply 1))).continuousOn
  · let e := (EuclideanSpace.basisFun (Fin 2) ℝ).toHilbertBasis
    let G := - Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![(1 : ℝ), 4])
    have hG_symm : (G : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric := by
      intro u v
      change ⟪- Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![(1 : ℝ), 4]) u, v⟫_ℝ =
        ⟪u, - Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![(1 : ℝ), 4]) v⟫_ℝ
      rw [inner_neg_left, inner_neg_right, Matrix.toEuclideanCLM_apply,
        Matrix.toEuclideanCLM_apply, inner_toEuclideanLin_symm (Matrix.isSymm_diagonal _)]
    have hGe : ∀ j : Fin 2, G (e j) = (- (![(1 : ℝ), 4] j)) • e j := fun j ↦ by
      ext i
      fin_cases j <;> fin_cases i <;>
        simp [e, G, Matrix.toEuclideanCLM_apply, Matrix.mulVec_diagonal]
    refine residual_gap_single_mode e G hG_symm ![(1 : ℝ), 4] hGe 0 (by norm_num) ?_ (e 0)
    intro j hj
    fin_cases j
    · exact (hj rfl).elim
    · simp; norm_num

end Witnesses

end KernelizedDiffusionMaps
