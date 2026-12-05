module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Smee, Fred Roosta, "Primal-Dual
   Inexact Newton-MR for Nonconvex Optimization with Equality Constraints", arXiv:2609.09683,
   https://arxiv.org/abs/2609.09683v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09683.Basic
public import Papers.arxiv_2609_09683.RangeFinder

import PaperLib.NumericalAnalysis.LinearAlgebra.SketchExpectation
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Matrix-Projector Formulation and Warm-Started Krylov Range-Finder

Matrix-projector formulation, warm-started Krylov Range-Finder, and bridge to the factorized basis
predicate `IsNullGradientProjector` from Section 4.1 (`example:Krylov Range-Finder`) of Oscar Smee
and Fred Roosta, *Primal-Dual Inexact Newton-MR for Nonconvex Optimization with Equality
Constraints* (`arXiv:2609.09683v1`), building on `RangeFinder.lean`:

1. **Over-estimating projector matrices (`IsApproxNullProjectorMat`)**: symmetry, idempotence, and
   $\ker(J) \subseteq \mathrm{range}(\hat{P})$, construction of $\hat{P} = I - \Omega \Omega^\top$,
   projection equivalence $\hat{P} = P_{\mathrm{range}(\hat{P})}$, exact orthonormal basis
   factorization $\hat{P} = \hat{Z} \hat{Z}^\top$, overestimation inequality
   $\|P_{\ker(J)} g\|_2 \le \|\hat{P} g\|_2$, and inner-product identity
   $\langle g, \hat{P} g \rangle = \|\hat{P} g\|_2^2$.
2. **Unwarmed and warm-started Krylov Range-Finders (`example:Krylov Range-Finder`)**:
   explicit projector `krylovRangeFinderProjector`, warm-start projector
   `krylovRangeFinderWarmProjector`, geometric Chebyshev residual decay bounds (including the
   warm-started deflated Jacobian $\tilde{J} = J(I - \tilde{\Omega}\tilde{\Omega}^\top)$),
   geometric finite-termination proof `exists_krylovRangeFinderStopsAt`, and bridge lemmas
   `isApproxNullProjectorMat_mul_transpose_iff` and
   `krylovRangeFinder_factors_isNullGradientProjector`.

## Main declarations

- **Matrix projectors**: `IsApproxNullProjectorMat`, `isApproxNullProjectorMat_def`,
  `isApproxNullProjectorMat_iff`, `isApproxNullProjectorMat_one_sub_mul_transpose`,
  `toEuclideanLin_eq_starProjection_of_isApproxNullProjectorMat`,
  `exists_orth_basis_matrix_of_isApproxNullProjectorMat`,
  `norm_kerProjector_le_of_isApproxNullProjectorMat`, `inner_self_of_isApproxNullProjectorMat`.
- **Krylov Range-Finder (unwarmed & warm-started)**: `krylovRangeFinderSubspace`,
  `krylovRangeFinderSubspace_def`, `krylovRangeFinderBasis`, `krylovRangeFinderBasis_def`,
  `krylovRangeFinderProjector`, `krylovRangeFinderProjector_def`,
  `krylovRangeFinderProjector_apply`, `isApproxNullProjectorMat_krylovRangeFinder`,
  `norm_jacobian_krylovRangeFinder_le`, `krylovRangeFinderWarmProjector`,
  `krylovRangeFinderWarmProjector_def`, `isApproxNullProjectorMat_krylovRangeFinderWarm`,
  `norm_jacobian_krylovRangeFinderWarm_le`, `krylovRangeFinderStopsAt`,
  `krylovRangeFinderStopsAt_def`, `krylovRangeFinderStopsAt_iff`,
  `exists_krylovRangeFinderStopsAt`, `krylovRangeFinderSteps`, `krylovRangeFinderSteps_def`,
  `krylovRangeFinder`, `krylovRangeFinder_def`, `krylovRangeFinder_spec`.
- **Factorization bridge**: `isApproxNullProjectorMat_mul_transpose_iff`,
  `krylovRangeFinder_factors_isNullGradientProjector`.

## Source correspondence

- Section 4.1:
  `IsApproxNullProjectorMat`, `krylovRangeFinderProjector`, `krylovRangeFinderWarmProjector`,
  `norm_jacobian_krylovRangeFinderWarm_le`, `krylovRangeFinder_factors_isNullGradientProjector`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Metric Set
open scoped BigOperators Gradient InnerProductSpace Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2609_09683

/-! ### 1. Over-Estimating Null-Space Projector Matrices -/

section ApproxProjectorMatrices

variable {d c_dim : ℕ}

/-- Over-estimating approximate null-space projector $\hat{P} \in \mathbb{R}^{d \times d}$
satisfying symmetry, idempotence, and $\ker(J) \le \mathrm{range}(\hat{P})$. -/
def IsApproxNullProjectorMat (J : Matrix (Fin c_dim) (Fin d) ℝ)
    (Phat : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  Phatᵀ = Phat ∧ Phat * Phat = Phat ∧
    LinearMap.ker J.toEuclideanLin ≤ LinearMap.range Phat.toEuclideanLin

/-- Definitional unfolding of `IsApproxNullProjectorMat`. -/
theorem isApproxNullProjectorMat_def (J : Matrix (Fin c_dim) (Fin d) ℝ)
    (Phat : Matrix (Fin d) (Fin d) ℝ) :
    IsApproxNullProjectorMat J Phat =
      (Phatᵀ = Phat ∧ Phat * Phat = Phat ∧
        LinearMap.ker J.toEuclideanLin ≤ LinearMap.range Phat.toEuclideanLin) := rfl

/-- Characterization of `IsApproxNullProjectorMat`. -/
@[simp, grind =] theorem isApproxNullProjectorMat_iff (J : Matrix (Fin c_dim) (Fin d) ℝ)
    (Phat : Matrix (Fin d) (Fin d) ℝ) :
    IsApproxNullProjectorMat J Phat ↔
      Phatᵀ = Phat ∧ Phat * Phat = Phat ∧
        LinearMap.ker J.toEuclideanLin ≤ LinearMap.range Phat.toEuclideanLin := Iff.rfl

/-- Any orthonormal basis $\Omega$ with $\mathrm{range}(\Omega) \le \mathrm{range}(J^\top)$
induces an over-estimating null-space projector $\hat{P} = I - \Omega \Omega^\top$. -/
theorem isApproxNullProjectorMat_one_sub_mul_transpose {r : ℕ}
    (J : Matrix (Fin c_dim) (Fin d) ℝ) {Omega : Matrix (Fin d) (Fin r) ℝ}
    (hOm : Omegaᵀ * Omega = 1)
    (hRng : LinearMap.range Omega.toEuclideanLin ≤ LinearMap.range Jᵀ.toEuclideanLin) :
    IsApproxNullProjectorMat J (1 - Omega * Omegaᵀ) := by
  let Phat := 1 - Omega * Omegaᵀ
  refine ⟨?_, ?_, ?_⟩
  · simp [Matrix.transpose_sub, Matrix.transpose_mul]
  · calc (1 - Omega * Omegaᵀ) * (1 - Omega * Omegaᵀ)
        = 1 - Omega * Omegaᵀ - Omega * Omegaᵀ + Omega * (Omegaᵀ * Omega) * Omegaᵀ := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            Matrix.mul_assoc]
          abel
      _ = 1 - Omega * Omegaᵀ := by rw [hOm, Matrix.mul_one]; abel
  · intro w hw
    have hw_orth_Jt : w ∈ (LinearMap.range Jᵀ.toEuclideanLin)ᗮ := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial J,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.orthogonal_range,
        LinearMap.adjoint_adjoint]
      exact hw
    have hw_orth_Om : w ∈ (LinearMap.range Omega.toEuclideanLin)ᗮ :=
      Submodule.orthogonal_le hRng hw_orth_Jt
    have hOmTw : Omegaᵀ.toEuclideanLin w = 0 := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial Omega,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← LinearMap.mem_ker,
        ← LinearMap.orthogonal_range]
      exact hw_orth_Om
    refine ⟨w, ?_⟩
    have heq : (Omega * Omegaᵀ).toEuclideanLin w = 0 := by
      have hcomp : (Omega * Omegaᵀ).toEuclideanLin w =
          Omega.toEuclideanLin (Omegaᵀ.toEuclideanLin w) := by
        apply WithLp.ofLp_injective 2
        change (Omega * Omegaᵀ) *ᵥ w.ofLp = Omega *ᵥ (Omegaᵀ *ᵥ w.ofLp)
        rw [← Matrix.mulVec_mulVec]
      rw [hcomp, hOmTw, map_zero]
    change (1 - Omega * Omegaᵀ).toEuclideanLin w = w
    rw [map_sub, LinearMap.sub_apply, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
      heq, sub_zero]

/-- Every over-estimating null-space projector $\hat{P}$ equals orthogonal projection onto
$\mathrm{range}(\hat{P})$. -/
theorem toEuclideanLin_eq_starProjection_of_isApproxNullProjectorMat
    {J : Matrix (Fin c_dim) (Fin d) ℝ} {Phat : Matrix (Fin d) (Fin d) ℝ}
    (hP : IsApproxNullProjectorMat J Phat) (v : EuclideanSpace ℝ (Fin d)) :
    Phat.toEuclideanLin v = (LinearMap.range Phat.toEuclideanLin).starProjection v := by
  obtain ⟨hTsym, hidem, -⟩ := (isApproxNullProjectorMat_iff J Phat).mp hP
  have hmem : Phat.toEuclideanLin v ∈ LinearMap.range Phat.toEuclideanLin := ⟨v, rfl⟩
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem ?_).symm
  rintro _ ⟨u, rfl⟩
  have hP2 : Phat.toEuclideanLin (Phat.toEuclideanLin v) = Phat.toEuclideanLin v := by
    apply WithLp.ofLp_injective 2
    change Phat *ᵥ (Phat *ᵥ v.ofLp) = Phat *ᵥ v.ofLp
    rw [Matrix.mulVec_mulVec, hidem]
  rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial, hTsym, map_sub, hP2, sub_self, inner_zero_left]

/-- Exact basis factorization $\hat{P} = \hat{Z} \hat{Z}^\top$ ($\hat{Z}^\top \hat{Z} = I$) for
any `IsApproxNullProjectorMat J Phat`. -/
theorem exists_orth_basis_matrix_of_isApproxNullProjectorMat {J : Matrix (Fin c_dim) (Fin d) ℝ}
    {Phat : Matrix (Fin d) (Fin d) ℝ} (hP : IsApproxNullProjectorMat J Phat) :
    ∃ (k_hat : ℕ) (Z_hat : Matrix (Fin d) (Fin k_hat) ℝ),
      Z_hatᵀ * Z_hat = 1 ∧ Z_hat * Z_hatᵀ = Phat := by
  let S := LinearMap.range Phat.toEuclideanLin
  refine ⟨Module.finrank ℝ S, orthBasisMatrix S, orthBasisMatrix_orth S, ?_⟩
  apply Matrix.toEuclideanLin.injective
  ext v : 1
  rw [orthBasisMatrix_mul_transpose_toEuclideanLin S v,
    ← toEuclideanLin_eq_starProjection_of_isApproxNullProjectorMat hP v]

/-- Overestimation inequality $\|P_{\ker(J)} g\|_2 \le \|\hat{P} g\|_2$ for any
over-estimating null-space projector $\hat{P}$. -/
theorem norm_kerProjector_le_of_isApproxNullProjectorMat {J : Matrix (Fin c_dim) (Fin d) ℝ}
    {Phat : Matrix (Fin d) (Fin d) ℝ} (hP : IsApproxNullProjectorMat J Phat)
    (g : EuclideanSpace ℝ (Fin d)) :
    ‖(Optimization.kerProjector J).toEuclideanLin g‖ ≤ ‖Phat.toEuclideanLin g‖ := by
  let K := LinearMap.ker J.toEuclideanLin
  let S := LinearMap.range Phat.toEuclideanLin
  have hKS : K ≤ S := ((isApproxNullProjectorMat_iff J Phat).mp hP).2.2
  have hP_proj : Phat.toEuclideanLin g = S.starProjection g :=
    toEuclideanLin_eq_starProjection_of_isApproxNullProjectorMat hP g
  have hK_eq : K.starProjection (S.starProjection g) = K.starProjection g := by
    have horth : g - S.starProjection g ∈ Kᗮ :=
      Submodule.orthogonal_le hKS (Submodule.sub_starProjection_mem_orthogonal g)
    have hsplit : g = S.starProjection g + (g - S.starProjection g) := (add_sub_cancel _ _).symm
    conv_rhs => rw [hsplit, map_add, (Submodule.starProjection_apply_eq_zero_iff K).mpr horth,
      add_zero]
  rw [Optimization.toEuclideanLin_kerProjector_apply, hP_proj, ← hK_eq]
  exact K.norm_starProjection_apply_le (S.starProjection g)

/-- Projector inner-product identity $\langle g, \hat{P} g \rangle = \|\hat{P} g\|_2^2$. -/
theorem inner_self_of_isApproxNullProjectorMat {J : Matrix (Fin c_dim) (Fin d) ℝ}
    {Phat : Matrix (Fin d) (Fin d) ℝ} (hP : IsApproxNullProjectorMat J Phat)
    (g : EuclideanSpace ℝ (Fin d)) :
    ⟪g, Phat.toEuclideanLin g⟫_ℝ = ‖Phat.toEuclideanLin g‖ ^ 2 := by
  have hP_proj : Phat.toEuclideanLin g =
      (LinearMap.range Phat.toEuclideanLin).starProjection g :=
    toEuclideanLin_eq_starProjection_of_isApproxNullProjectorMat hP g
  rw [hP_proj]
  have horth := Submodule.starProjection_inner_eq_zero g
    ((LinearMap.range Phat.toEuclideanLin).starProjection g)
    (Submodule.starProjection_apply_mem _ _)
  have hsub : ⟪g, (LinearMap.range Phat.toEuclideanLin).starProjection g⟫_ℝ =
      ⟪(LinearMap.range Phat.toEuclideanLin).starProjection g,
        (LinearMap.range Phat.toEuclideanLin).starProjection g⟫_ℝ := by
    rw [← sub_eq_zero, ← inner_sub_left]; exact horth
  rwa [real_inner_self_eq_norm_sq] at hsub

end ApproxProjectorMatrices

/-! ### 2. Krylov Range-Finder (Unwarmed and Warm-Started) and Bridge to Basis Form -/

section KrylovRangeFinder

variable {d c_dim : ℕ}

/-- Krylov Range-Finder subspace $\mathcal{K}_t(J^\top J, J^\top J g)$. -/
noncomputable def krylovRangeFinderSubspace (J : Matrix (Fin c_dim) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (t : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  Module.End.krylovSubspace (Jᵀ * J).toEuclideanLin ((Jᵀ * J).toEuclideanLin g) t

/-- Definitional unfolding of `krylovRangeFinderSubspace`. -/
theorem krylovRangeFinderSubspace_def (J : Matrix (Fin c_dim) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    krylovRangeFinderSubspace J g t =
      Module.End.krylovSubspace (Jᵀ * J).toEuclideanLin ((Jᵀ * J).toEuclideanLin g) t := rfl

/-- Orthonormal basis matrix $\hat{\Omega}^{(t)}$ for `krylovRangeFinderSubspace`. -/
noncomputable def krylovRangeFinderBasis (J : Matrix (Fin c_dim) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Matrix (Fin d) (Fin (Module.finrank ℝ (krylovRangeFinderSubspace J g t))) ℝ :=
  orthBasisMatrix (krylovRangeFinderSubspace J g t)

/-- Definitional unfolding of `krylovRangeFinderBasis`. -/
theorem krylovRangeFinderBasis_def (J : Matrix (Fin c_dim) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    krylovRangeFinderBasis J g t = orthBasisMatrix (krylovRangeFinderSubspace J g t) := rfl

/-- Krylov Range-Finder projector
$\hat{P}_t = I - \hat{\Omega}^{(t)}(\hat{\Omega}^{(t)})^\top$. -/
noncomputable def krylovRangeFinderProjector (J : Matrix (Fin c_dim) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (t : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  1 - krylovRangeFinderBasis J g t * (krylovRangeFinderBasis J g t)ᵀ

/-- Definitional unfolding of `krylovRangeFinderProjector`. -/
theorem krylovRangeFinderProjector_def (J : Matrix (Fin c_dim) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    krylovRangeFinderProjector J g t =
      1 - krylovRangeFinderBasis J g t * (krylovRangeFinderBasis J g t)ᵀ := rfl

/-- `krylovRangeFinderProjector` acts as $I - \Pi_{\mathcal{K}_t}$. -/
@[simp, grind =] theorem krylovRangeFinderProjector_apply (J : Matrix (Fin c_dim) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (t : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    (krylovRangeFinderProjector J g t).toEuclideanLin v =
      v - (krylovRangeFinderSubspace J g t).starProjection v := by
  dsimp only [krylovRangeFinderProjector, krylovRangeFinderBasis]
  rw [map_sub, LinearMap.sub_apply, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
    orthBasisMatrix_mul_transpose_toEuclideanLin]

/-- Every Krylov Range-Finder projector is an over-estimating null-space projector. -/
theorem isApproxNullProjectorMat_krylovRangeFinder (J : Matrix (Fin c_dim) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    IsApproxNullProjectorMat J (krylovRangeFinderProjector J g t) := by
  refine isApproxNullProjectorMat_one_sub_mul_transpose J (orthBasisMatrix_orth _) ?_
  rw [krylovRangeFinderBasis_def, orthBasisMatrix_range]
  dsimp only [krylovRangeFinderSubspace]
  rw [Module.End.krylovSubspace_def, Submodule.span_le]
  rintro _ ⟨j, -, rfl⟩
  change ((Jᵀ * J).toEuclideanLin ^ j) ((Jᵀ * J).toEuclideanLin g) ∈ _
  have hcomp : ((Jᵀ * J).toEuclideanLin ^ j) ((Jᵀ * J).toEuclideanLin g) =
      (Jᵀ * J).toEuclideanLin (((Jᵀ * J).toEuclideanLin ^ j) g) :=
    LinearMap.congr_fun ((Commute.refl (Jᵀ * J).toEuclideanLin).pow_left j) g
  rw [hcomp]
  refine ⟨J.toEuclideanLin (((Jᵀ * J).toEuclideanLin ^ j) g), ?_⟩
  apply WithLp.ofLp_injective 2
  change Jᵀ *ᵥ (J *ᵥ _) = (Jᵀ * J) *ᵥ _
  rw [Matrix.mulVec_mulVec]

/-- Geometric Chebyshev convergence of the Krylov Range-Finder projector:
$\|J \hat{P}_t g\|_2 \le 2 \sigma_1 \left(\frac{\sigma_1 / \sigma_c - 1}{\sigma_1 / \sigma_c + 1}
\right)^t \|P_{\mathrm{range}(J^\top)} g\|_2$. -/
theorem norm_jacobian_krylovRangeFinder_le (J : Matrix (Fin c_dim) (Fin d) ℝ)
    {σ_min σ_max : ℝ} (hmin : 0 < σ_min) (hlow : σ_min ≤ J.minPosSingularValue)
    (hhigh : ‖J‖ ≤ σ_max) (g : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ‖J.toEuclideanLin ((krylovRangeFinderProjector J g t).toEuclideanLin g)‖ ≤
      2 * σ_max * ((σ_max / σ_min - 1) / (σ_max / σ_min + 1)) ^ t *
        ‖(LinearMap.range Jᵀ.toEuclideanLin).starProjection g‖ := by
  rw [krylovRangeFinderProjector_apply]
  simpa only [krylovRangeFinderSubspace, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.norm_mul_sub_starProjection_krylovSubspace_le_chebyshev J hmin hlow hhigh g t

/-- Warm-started Krylov Range-Finder projector
$\hat{P}_t = I - \tilde{\Omega}\tilde{\Omega}^\top - \hat{\Omega}^{(t)}(\hat{\Omega}^{(t)})^\top$
where $\tilde{J} = J(I - \tilde{\Omega}\tilde{\Omega}^\top)$. -/
noncomputable def krylovRangeFinderWarmProjector {r : ℕ} (J : Matrix (Fin c_dim) (Fin d) ℝ)
    (Omega_tilde : Matrix (Fin d) (Fin r) ℝ) (g : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Matrix (Fin d) (Fin d) ℝ :=
  let Ptilde := 1 - Omega_tilde * Omega_tildeᵀ
  let Jtilde := J * Ptilde
  let Omega_hat := krylovRangeFinderBasis Jtilde g t
  Ptilde - Omega_hat * Omega_hatᵀ

/-- Definitional unfolding of `krylovRangeFinderWarmProjector`. -/
theorem krylovRangeFinderWarmProjector_def {r : ℕ} (J : Matrix (Fin c_dim) (Fin d) ℝ)
    (Omega_tilde : Matrix (Fin d) (Fin r) ℝ) (g : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    krylovRangeFinderWarmProjector J Omega_tilde g t =
      let Ptilde := 1 - Omega_tilde * Omega_tildeᵀ
      let Jtilde := J * Ptilde
      let Omega_hat := krylovRangeFinderBasis Jtilde g t
      Ptilde - Omega_hat * Omega_hatᵀ := rfl

/-- Warm-started Krylov Range-Finder yields an over-estimating null-space projector with
orthogonal new basis columns $\tilde{\Omega}^\top \hat{\Omega}^{(t)} = 0$. -/
theorem isApproxNullProjectorMat_krylovRangeFinderWarm {r : ℕ} (J : Matrix (Fin c_dim) (Fin d) ℝ)
    {Omega_tilde : Matrix (Fin d) (Fin r) ℝ} (hOm : Omega_tildeᵀ * Omega_tilde = 1)
    (hRng : LinearMap.range Omega_tilde.toEuclideanLin ≤ LinearMap.range Jᵀ.toEuclideanLin)
    (g : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    let Ptilde := 1 - Omega_tilde * Omega_tildeᵀ
    let Jtilde := J * Ptilde
    let Omega_hat := krylovRangeFinderBasis Jtilde g t
    Omega_tildeᵀ * Omega_hat = 0 ∧
      IsApproxNullProjectorMat J (krylovRangeFinderWarmProjector J Omega_tilde g t) := by
  intro Ptilde Jtilde Omega_hat
  have hK_le_range :
      krylovRangeFinderSubspace Jtilde g t ≤ LinearMap.range Jtildeᵀ.toEuclideanLin := by
    dsimp only [krylovRangeFinderSubspace]
    rw [Module.End.krylovSubspace_def, Submodule.span_le]
    rintro _ ⟨j, -, rfl⟩
    change ((Jtildeᵀ * Jtilde).toEuclideanLin ^ j) ((Jtildeᵀ * Jtilde).toEuclideanLin g) ∈ _
    have hcomp : ((Jtildeᵀ * Jtilde).toEuclideanLin ^ j) ((Jtildeᵀ * Jtilde).toEuclideanLin g) =
        (Jtildeᵀ * Jtilde).toEuclideanLin (((Jtildeᵀ * Jtilde).toEuclideanLin ^ j) g) :=
      LinearMap.congr_fun ((Commute.refl (Jtildeᵀ * Jtilde).toEuclideanLin).pow_left j) g
    rw [hcomp]
    refine ⟨Jtilde.toEuclideanLin (((Jtildeᵀ * Jtilde).toEuclideanLin ^ j) g), ?_⟩
    apply WithLp.ofLp_injective 2
    change Jtildeᵀ *ᵥ (Jtilde *ᵥ _) = (Jtildeᵀ * Jtilde) *ᵥ _
    rw [Matrix.mulVec_mulVec]
  have hPtilde_symm : Ptildeᵀ = Ptilde := by
    simp [Ptilde, Matrix.transpose_sub, Matrix.transpose_mul]
  have hPtilde_idem : Ptilde * Ptilde = Ptilde := by
    calc (1 - Omega_tilde * Omega_tildeᵀ) * (1 - Omega_tilde * Omega_tildeᵀ)
        = 1 - Omega_tilde * Omega_tildeᵀ - Omega_tilde * Omega_tildeᵀ +
            Omega_tilde * (Omega_tildeᵀ * Omega_tilde) * Omega_tildeᵀ := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            Matrix.mul_assoc]
          abel
      _ = 1 - Omega_tilde * Omega_tildeᵀ := by rw [hOm, Matrix.mul_one]; abel
  have hJtilde_range_le_Ptilde : LinearMap.range Jtildeᵀ.toEuclideanLin ≤
      LinearMap.range Ptilde.toEuclideanLin := by
    rintro _ ⟨u, rfl⟩
    refine ⟨Jᵀ.toEuclideanLin u, ?_⟩
    apply WithLp.ofLp_injective 2
    change Ptilde *ᵥ (Jᵀ *ᵥ u.ofLp) = (J * Ptilde)ᵀ *ᵥ u.ofLp
    rw [Matrix.transpose_mul, hPtilde_symm, Matrix.mulVec_mulVec]
  have hJtilde_range_le_Jt : LinearMap.range Jtildeᵀ.toEuclideanLin ≤
      LinearMap.range Jᵀ.toEuclideanLin := by
    rintro _ ⟨u, rfl⟩
    have h1 : Jtildeᵀ.toEuclideanLin u =
        Jᵀ.toEuclideanLin u -
          Omega_tilde.toEuclideanLin (Omega_tildeᵀ.toEuclideanLin (Jᵀ.toEuclideanLin u)) := by
      apply WithLp.ofLp_injective 2
      change (J * Ptilde)ᵀ *ᵥ u.ofLp =
        Jᵀ *ᵥ u.ofLp - Omega_tilde *ᵥ (Omega_tildeᵀ *ᵥ (Jᵀ *ᵥ u.ofLp))
      rw [Matrix.transpose_mul, hPtilde_symm]
      dsimp only [Ptilde]
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mulVec, Matrix.mul_assoc,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [h1]
    exact Submodule.sub_mem _ ⟨u, rfl⟩ (hRng ⟨_, rfl⟩)
  have hOmT_Ptilde : Omega_tildeᵀ * Ptilde = 0 := by
    simp [Ptilde, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hOm]
  have hOmT_OmHat : Omega_tildeᵀ * Omega_hat = 0 := by
    apply Matrix.toEuclideanLin.injective
    ext v : 1
    have hv_mem : Omega_hat.toEuclideanLin v ∈ krylovRangeFinderSubspace Jtilde g t := by
      have hmem : (orthBasisMatrix (krylovRangeFinderSubspace Jtilde g t)).toEuclideanLin v ∈
          LinearMap.range (orthBasisMatrix (krylovRangeFinderSubspace Jtilde g t)).toEuclideanLin :=
        ⟨v, rfl⟩
      rw [orthBasisMatrix_range] at hmem
      exact hmem
    obtain ⟨w, hw⟩ := hJtilde_range_le_Ptilde (hK_le_range hv_mem)
    have h1 : (Omega_tildeᵀ * Omega_hat).toEuclideanLin v =
        Omega_tildeᵀ.toEuclideanLin (Omega_hat.toEuclideanLin v) := by
      apply WithLp.ofLp_injective 2
      change (Omega_tildeᵀ * Omega_hat) *ᵥ v.ofLp = Omega_tildeᵀ *ᵥ (Omega_hat *ᵥ v.ofLp)
      rw [← Matrix.mulVec_mulVec]
    rw [h1, ← hw, map_zero, LinearMap.zero_apply]
    apply WithLp.ofLp_injective 2
    change Omega_tildeᵀ *ᵥ (Ptilde *ᵥ w.ofLp) = 0
    rw [Matrix.mulVec_mulVec, hOmT_Ptilde, Matrix.zero_mulVec]
  have hOmHatT_Om : Omega_hatᵀ * Omega_tilde = 0 := by
    calc Omega_hatᵀ * Omega_tilde = (Omega_tildeᵀ * Omega_hat)ᵀ := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = 0 := by rw [hOmT_OmHat, Matrix.transpose_zero]
  have hOmHat_orth : Omega_hatᵀ * Omega_hat = 1 := orthBasisMatrix_orth _
  have hPhat_symm : (krylovRangeFinderWarmProjector J Omega_tilde g t)ᵀ =
      krylovRangeFinderWarmProjector J Omega_tilde g t := by
    dsimp only [krylovRangeFinderWarmProjector]
    simp [Matrix.transpose_sub, Matrix.transpose_mul]
  have hPhat_idem : krylovRangeFinderWarmProjector J Omega_tilde g t *
      krylovRangeFinderWarmProjector J Omega_tilde g t =
      krylovRangeFinderWarmProjector J Omega_tilde g t := by
    dsimp only [krylovRangeFinderWarmProjector]
    have hAB : (Omega_tilde * Omega_tildeᵀ) * (Omega_hat * Omega_hatᵀ) = 0 := by
      calc (Omega_tilde * Omega_tildeᵀ) * (Omega_hat * Omega_hatᵀ)
          = Omega_tilde * (Omega_tildeᵀ * Omega_hat) * Omega_hatᵀ := by
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hOmT_OmHat, Matrix.mul_zero, Matrix.zero_mul]
    have hBA : (Omega_hat * Omega_hatᵀ) * (Omega_tilde * Omega_tildeᵀ) = 0 := by
      calc (Omega_hat * Omega_hatᵀ) * (Omega_tilde * Omega_tildeᵀ)
          = Omega_hat * (Omega_hatᵀ * Omega_tilde) * Omega_tildeᵀ := by
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hOmHatT_Om, Matrix.mul_zero, Matrix.zero_mul]
    have hP_OmHat : Ptilde * (Omega_hat * Omega_hatᵀ) = Omega_hat * Omega_hatᵀ := by
      dsimp only [Ptilde]
      rw [Matrix.sub_mul, Matrix.one_mul, hAB, sub_zero]
    have hOmHat_P : (Omega_hat * Omega_hatᵀ) * Ptilde = Omega_hat * Omega_hatᵀ := by
      dsimp only [Ptilde]
      rw [Matrix.mul_sub, Matrix.mul_one, hBA, sub_zero]
    have hBB : (Omega_hat * Omega_hatᵀ) * (Omega_hat * Omega_hatᵀ) = Omega_hat * Omega_hatᵀ := by
      calc (Omega_hat * Omega_hatᵀ) * (Omega_hat * Omega_hatᵀ)
          = Omega_hat * (Omega_hatᵀ * Omega_hat) * Omega_hatᵀ := by
            simp only [Matrix.mul_assoc]
        _ = Omega_hat * Omega_hatᵀ := by rw [hOmHat_orth, Matrix.mul_one]
    calc (Ptilde - Omega_hat * Omega_hatᵀ) * (Ptilde - Omega_hat * Omega_hatᵀ)
        = Ptilde * Ptilde - Ptilde * (Omega_hat * Omega_hatᵀ) -
            (Omega_hat * Omega_hatᵀ) * Ptilde +
            (Omega_hat * Omega_hatᵀ) * (Omega_hat * Omega_hatᵀ) := by
          simp only [Matrix.sub_mul, Matrix.mul_sub]
          abel
      _ = Ptilde - Omega_hat * Omega_hatᵀ := by
          rw [hPtilde_idem, hP_OmHat, hOmHat_P, hBB]; abel
  have hker_le : LinearMap.ker J.toEuclideanLin ≤
      LinearMap.range (krylovRangeFinderWarmProjector J Omega_tilde g t).toEuclideanLin := by
    intro w hw
    have hw_orth_Jt : w ∈ (LinearMap.range Jᵀ.toEuclideanLin)ᗮ := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial J,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.orthogonal_range,
        LinearMap.adjoint_adjoint]
      exact hw
    have hw_orth_Om : Omega_tildeᵀ.toEuclideanLin w = 0 := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial Omega_tilde,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← LinearMap.mem_ker,
        ← LinearMap.orthogonal_range]
      exact Submodule.orthogonal_le hRng hw_orth_Jt
    have hRng_hat :
        LinearMap.range Omega_hat.toEuclideanLin ≤ LinearMap.range Jᵀ.toEuclideanLin := by
      dsimp only [Omega_hat, krylovRangeFinderBasis]
      rw [orthBasisMatrix_range]
      exact hK_le_range.trans hJtilde_range_le_Jt
    have hw_orth_OmHat : Omega_hatᵀ.toEuclideanLin w = 0 := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial Omega_hat,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← LinearMap.mem_ker,
        ← LinearMap.orthogonal_range]
      exact Submodule.orthogonal_le hRng_hat hw_orth_Jt
    refine ⟨w, ?_⟩
    apply WithLp.ofLp_injective 2
    have h1 : (Omega_tilde * Omega_tildeᵀ) *ᵥ w.ofLp = 0 := by
      rw [← Matrix.mulVec_mulVec]
      simpa using congrArg (Omega_tilde *ᵥ ·) (congrArg WithLp.ofLp hw_orth_Om)
    have h2 : (Omega_hat * Omega_hatᵀ) *ᵥ w.ofLp = 0 := by
      rw [← Matrix.mulVec_mulVec]
      simpa using congrArg (Omega_hat *ᵥ ·) (congrArg WithLp.ofLp hw_orth_OmHat)
    change (Ptilde - Omega_hat * Omega_hatᵀ) *ᵥ w.ofLp = w.ofLp
    dsimp only [Ptilde]
    rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, h1, h2, sub_zero, sub_zero]
  exact ⟨hOmT_OmHat, hPhat_symm, hPhat_idem, hker_le⟩

/-- Geometric Chebyshev convergence of the warm-started Krylov Range-Finder projector. -/
theorem norm_jacobian_krylovRangeFinderWarm_le {r : ℕ} (J : Matrix (Fin c_dim) (Fin d) ℝ)
    {Omega_tilde : Matrix (Fin d) (Fin r) ℝ} (hOm : Omega_tildeᵀ * Omega_tilde = 1)
    (hRng : LinearMap.range Omega_tilde.toEuclideanLin ≤ LinearMap.range Jᵀ.toEuclideanLin)
    {σ_min σ_max : ℝ} (hmin : 0 < σ_min) (hlow : σ_min ≤ J.minPosSingularValue)
    (hhigh : ‖J‖ ≤ σ_max) (g : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    let Jtilde := J * (1 - Omega_tilde * Omega_tildeᵀ)
    ‖J.toEuclideanLin ((krylovRangeFinderWarmProjector J Omega_tilde g t).toEuclideanLin g)‖ ≤
      2 * σ_max * ((σ_max / σ_min - 1) / (σ_max / σ_min + 1)) ^ t *
        ‖(LinearMap.range Jtildeᵀ.toEuclideanLin).starProjection g‖ := by
  intro Jtilde
  let Ptilde := 1 - Omega_tilde * Omega_tildeᵀ
  let Ktilde := krylovRangeFinderSubspace Jtilde g t
  have hP_symm : Ptildeᵀ = Ptilde := by
    simp [Ptilde, Matrix.transpose_sub, Matrix.transpose_mul]
  have hP_idem : Ptilde * Ptilde = Ptilde := by
    calc (1 - Omega_tilde * Omega_tildeᵀ) * (1 - Omega_tilde * Omega_tildeᵀ)
        = 1 - Omega_tilde * Omega_tildeᵀ - Omega_tilde * Omega_tildeᵀ +
            Omega_tilde * (Omega_tildeᵀ * Omega_tilde) * Omega_tildeᵀ := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            Matrix.mul_assoc]; abel
      _ = 1 - Omega_tilde * Omega_tildeᵀ := by rw [hOm, Matrix.mul_one]; abel
  have hPtilde_le : ‖Ptilde‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    have hP2 : Ptilde.toEuclideanLin (Ptilde.toEuclideanLin v) = Ptilde.toEuclideanLin v := by
      apply WithLp.ofLp_injective 2
      change Ptilde *ᵥ (Ptilde *ᵥ v.ofLp) = Ptilde *ᵥ v.ofLp
      rw [Matrix.mulVec_mulVec, hP_idem]
    have horth : ⟪Ptilde.toEuclideanLin v, v - Ptilde.toEuclideanLin v⟫_ℝ = 0 := by
      rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial, hP_symm, map_sub, hP2, sub_self,
        inner_zero_right]
    have hpyth : ‖v‖ ^ 2 = ‖Ptilde.toEuclideanLin v‖ ^ 2 + ‖v - Ptilde.toEuclideanLin v‖ ^ 2 := by
      have hv : v = Ptilde.toEuclideanLin v + (v - Ptilde.toEuclideanLin v) :=
        (add_sub_cancel _ _).symm
      rw [sq, sq, sq]; conv_lhs => rw [hv]
      exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    have hsq : ‖Ptilde.toEuclideanLin v‖ ^ 2 ≤ (1 * ‖v‖) ^ 2 := by
      rw [one_mul]; linarith [sq_nonneg ‖v - Ptilde.toEuclideanLin v‖]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg v))).mp hsq
  have hPhat_lin :
      (krylovRangeFinderWarmProjector J Omega_tilde g t).toEuclideanLin g =
        Ptilde.toEuclideanLin (g - Ktilde.starProjection g) := by
    dsimp only [krylovRangeFinderWarmProjector, Ktilde]
    conv_lhs =>
      rw [map_sub, LinearMap.sub_apply, krylovRangeFinderBasis_def,
        orthBasisMatrix_mul_transpose_toEuclideanLin]
    have hmem : (krylovRangeFinderSubspace Jtilde g t).starProjection g ∈
        LinearMap.range Ptilde.toEuclideanLin := by
      have hK_le :
          krylovRangeFinderSubspace Jtilde g t ≤ LinearMap.range Jtildeᵀ.toEuclideanLin := by
        dsimp only [krylovRangeFinderSubspace]
        rw [Module.End.krylovSubspace_def, Submodule.span_le]
        rintro _ ⟨j, -, rfl⟩
        change ((Jtildeᵀ * Jtilde).toEuclideanLin ^ j) ((Jtildeᵀ * Jtilde).toEuclideanLin g) ∈ _
        have hcomp : ((Jtildeᵀ * Jtilde).toEuclideanLin ^ j) ((Jtildeᵀ * Jtilde).toEuclideanLin g) =
            (Jtildeᵀ * Jtilde).toEuclideanLin (((Jtildeᵀ * Jtilde).toEuclideanLin ^ j) g) :=
          LinearMap.congr_fun ((Commute.refl (Jtildeᵀ * Jtilde).toEuclideanLin).pow_left j) g
        rw [hcomp]
        refine ⟨Jtilde.toEuclideanLin (((Jtildeᵀ * Jtilde).toEuclideanLin ^ j) g), ?_⟩
        apply WithLp.ofLp_injective 2
        change Jtildeᵀ *ᵥ (Jtilde *ᵥ _) = (Jtildeᵀ * Jtilde) *ᵥ _
        rw [Matrix.mulVec_mulVec]
      obtain ⟨u, hu⟩ := hK_le (Submodule.starProjection_apply_mem _ g)
      rw [← hu]
      refine ⟨Jᵀ.toEuclideanLin u, ?_⟩
      apply WithLp.ofLp_injective 2
      change Ptilde *ᵥ (Jᵀ *ᵥ u.ofLp) = (J * Ptilde)ᵀ *ᵥ u.ofLp
      rw [Matrix.transpose_mul, hP_symm, Matrix.mulVec_mulVec]
    obtain ⟨w, hw⟩ := hmem
    have hPproj : Ptilde.toEuclideanLin ((krylovRangeFinderSubspace Jtilde g t).starProjection g) =
        (krylovRangeFinderSubspace Jtilde g t).starProjection g := by
      rw [← hw]
      apply WithLp.ofLp_injective 2
      change Ptilde *ᵥ (Ptilde *ᵥ w.ofLp) = Ptilde *ᵥ w.ofLp
      rw [Matrix.mulVec_mulVec, hP_idem]
    rw [map_sub Ptilde.toEuclideanLin, hPproj]
  have hJPhat_eq :
      J.toEuclideanLin ((krylovRangeFinderWarmProjector J Omega_tilde g t).toEuclideanLin g) =
        Jtilde.toEuclideanLin (g - Ktilde.starProjection g) := by
    rw [hPhat_lin]
    apply WithLp.ofLp_injective 2
    change J *ᵥ (Ptilde *ᵥ (g - Ktilde.starProjection g).ofLp) =
      (J * Ptilde) *ᵥ (g - Ktilde.starProjection g).ofLp
    rw [Matrix.mulVec_mulVec]
  rw [hJPhat_eq]
  by_cases hJtilde0 : Jtilde = 0
  · have h0 : Jtilde.toEuclideanLin (g - Ktilde.starProjection g) = 0 := by
      rw [hJtilde0, map_zero, LinearMap.zero_apply]
    rw [h0, norm_zero]
    have hmin_le : σ_min ≤ σ_max := hlow.trans (J.minPosSingularValue_le_opNorm.trans hhigh)
    have hq_nn : 0 ≤ (σ_max / σ_min - 1) / (σ_max / σ_min + 1) := by
      have h1 : 1 ≤ σ_max / σ_min := (one_le_div hmin).mpr hmin_le
      exact div_nonneg (sub_nonneg.mpr h1) (by positivity)
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hmin.le.trans hmin_le))
      (pow_nonneg hq_nn _)) (norm_nonneg _)
  · have hhigh' : ‖Jtilde‖ ≤ σ_max := by
      calc ‖Jtilde‖ ≤ ‖J‖ * ‖Ptilde‖ := Matrix.l2_opNorm_mul J Ptilde
        _ ≤ σ_max * 1 := mul_le_mul hhigh hPtilde_le (norm_nonneg _) (hmin.le.trans
            (hlow.trans (J.minPosSingularValue_le_opNorm.trans hhigh)))
        _ = σ_max := mul_one _
    have hlow' : σ_min ≤ Jtilde.minPosSingularValue := by
      refine hlow.trans (Matrix.minPosSingularValue_le_of_ker_le_of_norm_le hJtilde0 ?_ ?_)
      · intro w hw
        have hw_orth_Jt : w ∈ (LinearMap.range Jᵀ.toEuclideanLin)ᗮ := by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial J,
            Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.orthogonal_range,
            LinearMap.adjoint_adjoint]
          exact hw
        have hw_orth_Om : Omega_tildeᵀ.toEuclideanLin w = 0 := by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial Omega_tilde,
            Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← LinearMap.mem_ker,
            ← LinearMap.orthogonal_range]
          exact Submodule.orthogonal_le hRng hw_orth_Jt
        have hPtildew : Ptilde.toEuclideanLin w = w := by
          apply WithLp.ofLp_injective 2
          have h1 : (Omega_tilde * Omega_tildeᵀ) *ᵥ w.ofLp = 0 := by
            rw [← Matrix.mulVec_mulVec]
            simpa using congrArg (Omega_tilde *ᵥ ·) (congrArg WithLp.ofLp hw_orth_Om)
          change (1 - Omega_tilde * Omega_tildeᵀ) *ᵥ w.ofLp = w.ofLp
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, h1, sub_zero]
        change Jtilde.toEuclideanLin w = 0
        have hcomp : Jtilde.toEuclideanLin w = J.toEuclideanLin (Ptilde.toEuclideanLin w) := by
          apply WithLp.ofLp_injective 2
          change (J * Ptilde) *ᵥ w.ofLp = J *ᵥ (Ptilde *ᵥ w.ofLp)
          rw [← Matrix.mulVec_mulVec]
        rw [hcomp, hPtildew]
        exact hw
      · intro x hx
        have hker_orth : (LinearMap.ker Jtilde.toEuclideanLin)ᗮ =
            LinearMap.range Jtildeᵀ.toEuclideanLin := by
          have h1 :
              (LinearMap.range Jtildeᵀ.toEuclideanLin)ᗮ = LinearMap.ker Jtilde.toEuclideanLin := by
            rw [← Matrix.conjTranspose_eq_transpose_of_trivial Jtilde,
              Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.orthogonal_range,
              LinearMap.adjoint_adjoint]
          rw [← h1, Submodule.orthogonal_orthogonal]
        rw [hker_orth] at hx
        obtain ⟨u, rfl⟩ := hx
        have hP_x :
            Ptilde.toEuclideanLin (Jtildeᵀ.toEuclideanLin u) = Jtildeᵀ.toEuclideanLin u := by
          apply WithLp.ofLp_injective 2
          change Ptilde *ᵥ ((J * Ptilde)ᵀ *ᵥ u.ofLp) = (J * Ptilde)ᵀ *ᵥ u.ofLp
          rw [Matrix.transpose_mul, hP_symm, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hP_idem]
        have hcomp : Jtilde.toEuclideanLin (Jtildeᵀ.toEuclideanLin u) =
            J.toEuclideanLin (Ptilde.toEuclideanLin (Jtildeᵀ.toEuclideanLin u)) := by
          apply WithLp.ofLp_injective 2
          change (J * Ptilde) *ᵥ (Jtildeᵀ.toEuclideanLin u).ofLp =
            J *ᵥ (Ptilde *ᵥ (Jtildeᵀ.toEuclideanLin u).ofLp)
          rw [← Matrix.mulVec_mulVec]
        rw [hcomp, hP_x]
    simpa only [Ktilde, krylovRangeFinderSubspace,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.norm_mul_sub_starProjection_krylovSubspace_le_chebyshev Jtilde hmin hlow' hhigh' g t

/-- Stopping predicate for the matrix-projector Krylov Range-Finder: either
$\|\hat{P}_t g\|_2 \le \varepsilon_p$ or
$\|J \hat{P}_t g\|_2 \le \frac{\tau_{\mathrm{null}}}{\pi} \langle g, \hat{P}_t g \rangle$. -/
def krylovRangeFinderStopsAt (J : Matrix (Fin c_dim) (Fin d) ℝ) (g : EuclideanSpace ℝ (Fin d))
    (eps_p tau_null pi : ℝ) (t : ℕ) : Prop :=
  let P := krylovRangeFinderProjector J g t
  ‖P.toEuclideanLin g‖ ≤ eps_p ∨
    ‖J.toEuclideanLin (P.toEuclideanLin g)‖ ≤ (tau_null / pi) * ⟪g, P.toEuclideanLin g⟫_ℝ

/-- Definitional unfolding of `krylovRangeFinderStopsAt`. -/
theorem krylovRangeFinderStopsAt_def (J : Matrix (Fin c_dim) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (eps_p tau_null pi : ℝ) (t : ℕ) :
    krylovRangeFinderStopsAt J g eps_p tau_null pi t =
      (let P := krylovRangeFinderProjector J g t
      ‖P.toEuclideanLin g‖ ≤ eps_p ∨
        ‖J.toEuclideanLin (P.toEuclideanLin g)‖ ≤
          (tau_null / pi) * ⟪g, P.toEuclideanLin g⟫_ℝ) := rfl

/-- Characterization of `krylovRangeFinderStopsAt`. -/
@[simp, grind =] theorem krylovRangeFinderStopsAt_iff (J : Matrix (Fin c_dim) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (eps_p tau_null pi : ℝ) (t : ℕ) :
    krylovRangeFinderStopsAt J g eps_p tau_null pi t ↔
      (let P := krylovRangeFinderProjector J g t
      ‖P.toEuclideanLin g‖ ≤ eps_p ∨
        ‖J.toEuclideanLin (P.toEuclideanLin g)‖ ≤ (tau_null / pi) * ⟪g, P.toEuclideanLin g⟫_ℝ) :=
  Iff.rfl

/-- Finite existence of a stopping step for `krylovRangeFinderStopsAt` for any matrix `J` and
positive tolerances `eps_p, tau_null, pi > 0`. -/
theorem exists_krylovRangeFinderStopsAt (J : Matrix (Fin c_dim) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) {eps_p tau_null pi : ℝ} (hε : 0 < eps_p)
    (hτ : 0 < tau_null) (hpi : 0 < pi) :
    ∃ t : ℕ, krylovRangeFinderStopsAt J g eps_p tau_null pi t := by
  by_cases hJ0 : J = 0
  · refine ⟨0, Or.inr ?_⟩
    have hP := isApproxNullProjectorMat_krylovRangeFinder J g 0
    rw [inner_self_of_isApproxNullProjectorMat hP, hJ0, map_zero, LinearMap.zero_apply, norm_zero]
    exact mul_nonneg (div_nonneg hτ.le hpi.le) (sq_nonneg _)
  · have hσ_min_pos : 0 < J.minPosSingularValue := Matrix.minPosSingularValue_pos_iff.mpr hJ0
    have hle := J.minPosSingularValue_le_opNorm
    rcases eq_or_lt_of_le hle with heq | hlt
    · refine ⟨1, Or.inr ?_⟩
      have hP := isApproxNullProjectorMat_krylovRangeFinder J g 1
      have hbd := norm_jacobian_krylovRangeFinder_le J hσ_min_pos le_rfl le_rfl g 1
      rw [← heq, div_self hσ_min_pos.ne', sub_self, zero_div, zero_pow one_ne_zero, mul_zero,
        zero_mul] at hbd
      have h0 : ‖J.toEuclideanLin ((krylovRangeFinderProjector J g 1).toEuclideanLin g)‖ = 0 :=
        le_antisymm hbd (norm_nonneg _)
      rw [h0, inner_self_of_isApproxNullProjectorMat hP]
      exact mul_nonneg (div_nonneg hτ.le hpi.le) (sq_nonneg _)
    · let κ := ‖J‖ / J.minPosSingularValue
      have hκ_gt : 1 < κ := (one_lt_div hσ_min_pos).mpr hlt
      let q := (κ - 1) / (κ + 1)
      have hq0 : 0 ≤ q := div_nonneg (sub_nonneg.mpr hκ_gt.le) (by linarith)
      have hq1 : q < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      let C := 2 * ‖J‖ * ‖(LinearMap.range Jᵀ.toEuclideanLin).starProjection g‖
      have hC_nn : 0 ≤ C := mul_nonneg (mul_nonneg zero_le_two (norm_nonneg _)) (norm_nonneg _)
      have htend : Tendsto (fun t : ℕ ↦ C * q ^ t) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := C)).mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
      have htarget : 0 < (tau_null / pi) * eps_p ^ 2 :=
        mul_pos (div_pos hτ hpi) (sq_pos_of_pos hε)
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) _ htarget
      have hbound : C * q ^ N ≤ (tau_null / pi) * eps_p ^ 2 := by
        have h1 := hN N le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC_nn (pow_nonneg hq0 _))] at h1
        exact h1.le
      refine ⟨N, ?_⟩
      by_cases hnorm : ‖(krylovRangeFinderProjector J g N).toEuclideanLin g‖ ≤ eps_p
      · exact Or.inl hnorm
      · right
        have hP := isApproxNullProjectorMat_krylovRangeFinder J g N
        have hbd := norm_jacobian_krylovRangeFinder_le J hσ_min_pos le_rfl le_rfl g N
        have hC_eq : 2 * ‖J‖ * q ^ N * ‖(LinearMap.range Jᵀ.toEuclideanLin).starProjection g‖ =
            C * q ^ N := by dsimp [C]; ring
        rw [hC_eq] at hbd
        have hgt : eps_p ≤ ‖(krylovRangeFinderProjector J g N).toEuclideanLin g‖ :=
          (lt_of_not_ge hnorm).le
        have hsq : eps_p ^ 2 ≤ ‖(krylovRangeFinderProjector J g N).toEuclideanLin g‖ ^ 2 :=
          pow_le_pow_left₀ hε.le hgt 2
        rw [inner_self_of_isApproxNullProjectorMat hP]
        exact hbd.trans (hbound.trans (mul_le_mul_of_nonneg_left hsq (div_nonneg hτ.le hpi.le)))

/-- Stopping step index for the matrix-projector Krylov Range-Finder. -/
noncomputable def krylovRangeFinderSteps (J : Matrix (Fin c_dim) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (eps_p tau_null pi : ℝ) : ℕ := by
  classical
  exact if h : ∃ t : ℕ, krylovRangeFinderStopsAt J g eps_p tau_null pi t then Nat.find h else 0

/-- Definitional unfolding of `krylovRangeFinderSteps`. -/
theorem krylovRangeFinderSteps_def (J : Matrix (Fin c_dim) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (eps_p tau_null pi : ℝ) :
    krylovRangeFinderSteps J g eps_p tau_null pi = by
      classical
      exact if h : ∃ t : ℕ, krylovRangeFinderStopsAt J g eps_p tau_null pi t
        then Nat.find h else 0 := rfl

/-- Canonical Krylov Range-Finder returning an over-estimating null-space projector
`Phat = krylovRangeFinderProjector J g t` at the first step `t` satisfying
`krylovRangeFinderStopsAt J g eps_p tau_null pi t`. -/
noncomputable def krylovRangeFinder (J : Matrix (Fin c_dim) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (eps_p tau_null pi : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  krylovRangeFinderProjector J g (krylovRangeFinderSteps J g eps_p tau_null pi)

/-- Definitional unfolding of `krylovRangeFinder`. -/
theorem krylovRangeFinder_def (J : Matrix (Fin c_dim) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (eps_p tau_null pi : ℝ) :
    krylovRangeFinder J g eps_p tau_null pi =
      krylovRangeFinderProjector J g (krylovRangeFinderSteps J g eps_p tau_null pi) := rfl

/-- Specification of `krylovRangeFinder`: it returns an `IsApproxNullProjectorMat` satisfying
either $\|\hat{P} g\|_2 \le \varepsilon_p$ or
$\|J \hat{P} g\|_2 \le \frac{\tau_{\mathrm{null}}}{\pi} \langle g, \hat{P} g \rangle$. -/
theorem krylovRangeFinder_spec (J : Matrix (Fin c_dim) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) {eps_p tau_null pi : ℝ} (hε : 0 < eps_p)
    (hτ : 0 < tau_null) (hpi : 0 < pi) :
    let P := krylovRangeFinder J g eps_p tau_null pi
    IsApproxNullProjectorMat J P ∧
      (‖P.toEuclideanLin g‖ ≤ eps_p ∨
        ‖J.toEuclideanLin (P.toEuclideanLin g)‖ ≤ (tau_null / pi) * ⟪g, P.toEuclideanLin g⟫_ℝ) := by
  classical
  have hex := exists_krylovRangeFinderStopsAt J g hε hτ hpi
  let t := krylovRangeFinderSteps J g eps_p tau_null pi
  have ht_eq : t = Nat.find hex := by
    dsimp only [t]
    simp only [krylovRangeFinderSteps_def, hex, ↓reduceDIte]
  have hspec : krylovRangeFinderStopsAt J g eps_p tau_null pi t := ht_eq ▸ Nat.find_spec hex
  exact ⟨isApproxNullProjectorMat_krylovRangeFinder J g t, hspec⟩

/-- Equivalence between `IsApproxNullProjectorMat J (Z * Zᵀ)` and `IsApproxNullProjector J Z` for
matrices `Z` with orthonormal columns $Z^\top Z = I_k$. -/
theorem isApproxNullProjectorMat_mul_transpose_iff {k : ℕ} {J : Matrix (Fin c_dim) (Fin d) ℝ}
    {Z : Matrix (Fin d) (Fin k) ℝ} (hZ : Zᵀ * Z = 1) :
    IsApproxNullProjectorMat J (Z * Zᵀ) ↔ IsApproxNullProjector J Z := by
  have hsymm : (Z * Zᵀ)ᵀ = Z * Zᵀ := by simp [Matrix.transpose_mul]
  have hidem : (Z * Zᵀ) * (Z * Zᵀ) = Z * Zᵀ := by
    calc (Z * Zᵀ) * (Z * Zᵀ) = Z * ((Zᵀ * Z) * Zᵀ) := by simp only [Matrix.mul_assoc]
      _ = Z * Zᵀ := by rw [hZ, Matrix.one_mul]
  constructor
  · intro ⟨_, _, hker⟩
    exact ⟨hZ, hker⟩
  · intro hP
    exact ⟨hsymm, hidem, hP.ker_le⟩

/-- Any matrix projector produced by `krylovRangeFinder` admits an exact orthonormal basis
factorization $\hat{P} = \hat{Z} \hat{Z}^\top$ satisfying `IsNullGradientProjector`. -/
theorem krylovRangeFinder_factors_isNullGradientProjector (J : Matrix (Fin c_dim) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) {eps_p tau_null pi : ℝ} (hε : 0 < eps_p)
    (hτ : 0 < tau_null) (hpi : 0 < pi) :
    ∃ (k : ℕ) (Z : Matrix (Fin d) (Fin k) ℝ),
      Z * Zᵀ = krylovRangeFinder J g eps_p tau_null pi ∧
        IsNullGradientProjector J g pi eps_p tau_null Z := by
  obtain ⟨hP, hcond⟩ := krylovRangeFinder_spec J g hε hτ hpi
  obtain ⟨k, Z, hZ_orth, hZZ⟩ := exists_orth_basis_matrix_of_isApproxNullProjectorMat hP
  refine ⟨k, Z, hZZ, ?_, ?_⟩
  · exact (isApproxNullProjectorMat_mul_transpose_iff hZ_orth).mp (hZZ.symm ▸ hP)
  · rw [hZZ]
    exact hcond.symm

end KrylovRangeFinder

end Papers.arxiv_2609_09683
