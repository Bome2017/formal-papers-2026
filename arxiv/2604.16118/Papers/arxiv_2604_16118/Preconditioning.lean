module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Bachmayr, Sebastian Krämer, Max
   Pfeffer, "Low-rank eigenvalue solvers for block-sparse matrix product states",
   arXiv:2604.16118v1, https://arxiv.org/abs/2604.16118. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.SqrtExpSum
public import Papers.arxiv_2604_16118.SecondQuantization
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Algebra.Order.Star.Real

/-!
# Preconditioning in Second Quantization

Formalization of Section 3 (`sec:precinsc`) of `arXiv:2604.16118v1` on shifted Hamiltonians,
Laplacian spectral equivalence, exponential-sum approximations of $W^{-1/2}$, low-rank diagonal
one-particle preconditioners in second quantization, Kronecker-product expansions, exact
term-by-term Rayleigh quotient evaluation, and MPS rank bounds, together with formal
counterexamples for two source discrepancies in Section 3.

## Main declarations

- Section 3.1 (Spectral shifts): `shiftedHamiltonian`, `isHermitian_shiftedHamiltonian`,
  `shiftedHamiltonian_mapsTo_sector`, `laplacianPrecond_spectral_equiv`,
  `laplacianPrecond_cond_le`, `shifted_evp_iff_laplacianPrecond_evp`,
  `erratum_shifted_evp_L_inv_sq_false`.
- Section 3.2 (Exponential sums, Theorem `thm:expsum`): `expsum_precond_spectral_bounds`,
  `expsum_precond_cond_le`.
- Section 3.3 (Second-quantization preconditioner, Corollary `cor:lrprecond`):
  `diagOneParticleOp`, `diagOneParticleOp_eq_diagonal`, `diagOneParticleInvSqrtOp`,
  `precondAlpha0`, `precondC`, `precondC_mem_Ioo`, `sqPrecondOp`, `isHermitian_sqPrecondOp`,
  `sqPrecondOp_mapsTo_sector`, `posDef_sqPrecondOp`, `lrprecond_spectral_equiv`,
  `lrprecond_norm_sub_le`, `lrprecond_opNorm_sub_le`, `optimal_precond_step_size`.
- Kronecker-product expansion, Rayleigh quotient, MPS rank bound, and Erratum 2:
  `sqPrecondWeight`, `sqPrecondBeta`, `sqPrecondTerm`, `sqPrecondOp_eq_sum_kronProdMatrix`,
  `sqPrecondOp_eq_sum_balanced_kronProd`, `sqPrecondTerm_mapsTo_sector`, `posDef_sqPrecondTerm`,
  `exact_rayleigh_sum_formula`, `ttRankVec_sqPrecondOp_mulVec_le`,
  `maxTTRank_sqPrecondOp_mulVec_le`, `erratum_beta_m_exponent_false`.

## Source correspondence

Corresponds to `BKPsqpinvit.tex` (`arXiv:2604.16118v1`):
- Section 3.1 (`sec:shifts`, `eq:Lcond`, `eq:Hevpprecond`, L850–885): `shiftedHamiltonian`,
  `laplacianPrecond_spectral_equiv`, `laplacianPrecond_cond_le`,
  `shifted_evp_iff_laplacianPrecond_evp`, `erratum_shifted_evp_L_inv_sq_false`.
- Section 3.2 (`sec:expsum`, Theorem `thm:expsum`, `Shatdeltabound`, L886–930):
  `expsum_precond_spectral_bounds`, `expsum_precond_cond_le`.
- Section 3.3 (`sec:expfsq`, Corollary `cor:lrprecond`, `eq:Sdef`, `eq:lowerupper`, `specequivA`,
  `eq:precondcdef`, `rhockappa`, L932–1018) and Section 2.1 (`exactrq`, L789–798):
  `diagOneParticleOp`, `diagOneParticleInvSqrtOp`, `precondAlpha0`, `precondC`,
  `precondC_mem_Ioo`, `sqPrecondOp`, `lrprecond_spectral_equiv`, `lrprecond_norm_sub_le`,
  `lrprecond_opNorm_sub_le`, `optimal_precond_step_size`, `sqPrecondTerm`,
  `sqPrecondOp_eq_sum_kronProdMatrix`, `sqPrecondOp_eq_sum_balanced_kronProd`,
  `sqPrecondTerm_mapsTo_sector`, `posDef_sqPrecondTerm`, `exact_rayleigh_sum_formula`,
  `ttRankVec_sqPrecondOp_mulVec_le`, `erratum_beta_m_exponent_false`.

## Formalization Notes

Two localized statement discrepancies in `BKPsqpinvit.tex` (`arXiv:2604.16118v1`):
1. L879 writes $\langle L^{-1/2} H_\gamma L^{-1/2} z, y \rangle = \lambda \langle L^{-2} z,
   y \rangle$ for $z = L^{1/2} x$; the true right-hand side is $\lambda \langle L^{-1} z,
   y \rangle$ (proved in `shifted_evp_iff_laplacianPrecond_evp`; counterexample to $L^{-2}$ in
   `erratum_shifted_evp_L_inv_sq_false`).
2. L1012 writes $\beta_m = t_{\min}^{-1/2} e^{mh}$ in the Kronecker expansion of
   $S = \alpha_0 S(t_{\min}^{-1} D)$; the true exponent is $\beta_m = t_{\min}^{-1} e^{mh}$
   (proved in `sqPrecondOp_eq_sum_kronProdMatrix`; counterexample to $t_{\min}^{-1/2}$ in
   `erratum_beta_m_exponent_false`).
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2604_16118

/-! ### Private Linear-Algebra Helpers -/

section Helpers

private lemma inner_toEuclideanLin_mul_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᴴ.toEuclideanLin y⟫_ℝ := by
  have h := Matrix.adjoint_toEuclideanCLM (𝕜 := ℝ) A
  calc ⟪A.toEuclideanLin x, y⟫_ℝ
      = ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) A x, y⟫_ℝ := by rw [Matrix.toEuclideanCLM_apply]
    _ = ⟪x, (Matrix.toEuclideanCLM (𝕜 := ℝ) A).adjoint y⟫_ℝ :=
        (ContinuousLinearMap.adjoint_inner_right _ x y).symm
    _ = ⟪x, Aᴴ.toEuclideanLin y⟫_ℝ := by rw [h, Matrix.toEuclideanCLM_apply]

private lemma inner_toEuclideanLin_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (x y : EuclideanSpace ℝ ι) :
    ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, A.toEuclideanLin y⟫_ℝ := by
  rw [inner_toEuclideanLin_mul_right, hA.eq]

private lemma toEuclideanLin_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]

private lemma inner_toEuclideanLin_conj_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.IsHermitian) (A : Matrix ι ι ℝ)
    (x y : EuclideanSpace ℝ ι) :
    ⟪(S * A * S).toEuclideanLin x, y⟫_ℝ =
      ⟪A.toEuclideanLin (S.toEuclideanLin x), S.toEuclideanLin y⟫_ℝ := by
  rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, inner_toEuclideanLin_symm hS]

private lemma inner_toEuclideanLin_diagonal_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    ⟪(Matrix.diagonal d).toEuclideanLin x, x⟫_ℝ = ∑ i : ι, d i * (x.ofLp i) ^ 2 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change x.ofLp i * ((Matrix.diagonal d) *ᵥ x.ofLp) i = d i * (x.ofLp i) ^ 2
  rw [Matrix.mulVec_diagonal]; ring

private lemma norm_sq_eq_sum_ofLp_sq {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = ∑ i : ι, (x.ofLp i) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq]

private lemma inner_self_eq_sum_ofLp_sq {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ⟪x, x⟫_ℝ = ∑ i : ι, (x.ofLp i) ^ 2 := by
  rw [real_inner_self_eq_norm_sq, norm_sq_eq_sum_ofLp_sq]

private lemma isHermitian_diagonal_real {ι : Type*} [DecidableEq ι] (d : ι → ℝ) :
    (Matrix.diagonal d).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, star_trivial, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases h : i = j <;> simp [h, eq_comm]

private lemma isHermitian_conj_real {ι : Type*} [Fintype ι]
    {S A : Matrix ι ι ℝ} (hS : S.IsHermitian) (hA : A.IsHermitian) :
    (S * A * S).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hS.eq, hA.eq,
    Matrix.mul_assoc]

/-- For a symmetric operator `T` preserving a subspace `U` with quadratic form bounded by
`|⟪T x, x⟫| ≤ c * ⟪x, x⟫` on `U`, every `x ∈ U` satisfies `‖T x‖ ≤ c * ‖x‖`. -/
private lemma norm_apply_le_of_symmetric_mapsTo {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {U : Submodule ℝ E} {T : E →ₗ[ℝ] E}
    (hsym : ∀ x ∈ U, ∀ y ∈ U, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    (hmaps : ∀ x ∈ U, T x ∈ U) {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ x ∈ U, -c * ⟪x, x⟫_ℝ ≤ ⟪T x, x⟫_ℝ ∧ ⟪T x, x⟫_ℝ ≤ c * ⟪x, x⟫_ℝ)
    {x : E} (hx : x ∈ U) : ‖T x‖ ≤ c * ‖x‖ := by
  by_cases hTx : T x = 0
  · rw [hTx, norm_zero]; exact mul_nonneg hc (norm_nonneg x)
  · have hTx_pos : 0 < ‖T x‖ := norm_pos_iff.mpr hTx
    have hTxU : T x ∈ U := hmaps x hx
    by_cases hx0 : x = 0
    · subst hx0; simp [map_zero] at hTx
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      let t : ℝ := ‖T x‖ / ‖x‖
      have ht : 0 < t := div_pos hTx_pos hx_pos
      let u : E := t • x + T x
      let v : E := t • x - T x
      have hu : u ∈ U := U.add_mem (U.smul_mem t hx) hTxU
      have hv : v ∈ U := U.sub_mem (U.smul_mem t hx) hTxU
      have hcross : ⟪T (T x), x⟫_ℝ = ⟪T x, T x⟫_ℝ := hsym (T x) hTxU x hx
      have hpol : 4 * t * ‖T x‖ ^ 2 = ⟪T u, u⟫_ℝ - ⟪T v, v⟫_ℝ := by
        have h1 : ⟪T u, u⟫_ℝ =
            t ^ 2 * ⟪T x, x⟫_ℝ + 2 * t * ⟪T x, T x⟫_ℝ + ⟪T (T x), T x⟫_ℝ := by
          simp only [u, map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
            real_inner_smul_right, hcross]
          ring
        have h2 : ⟪T v, v⟫_ℝ =
            t ^ 2 * ⟪T x, x⟫_ℝ - 2 * t * ⟪T x, T x⟫_ℝ + ⟪T (T x), T x⟫_ℝ := by
          simp only [v, map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left,
            real_inner_smul_right, hcross]
          ring
        rw [h1, h2, real_inner_self_eq_norm_sq]; ring
      have hpar : ⟪u, u⟫_ℝ + ⟪v, v⟫_ℝ = 2 * (t ^ 2 * ‖x‖ ^ 2 + ‖T x‖ ^ 2) := by
        simp only [u, v, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
        rw [norm_smul, Real.norm_of_nonneg ht.le, mul_pow, real_inner_comm (T x) x]; ring
      have hub := (hbound u hu).2
      have hvb := (hbound v hv).1
      have h4 : 4 * t * ‖T x‖ ^ 2 ≤ c * (⟪u, u⟫_ℝ + ⟪v, v⟫_ℝ) := by linarith
      rw [hpar] at h4
      have ht_sq : t ^ 2 * ‖x‖ ^ 2 = ‖T x‖ ^ 2 := by
        dsimp [t]; field_simp [hx_pos.ne']
      rw [ht_sq] at h4
      have h4' : 4 * (‖T x‖ / ‖x‖) * ‖T x‖ ^ 2 ≤ 4 * c * ‖T x‖ ^ 2 := by
        dsimp [t] at h4; linarith
      have hdiv : ‖T x‖ / ‖x‖ ≤ c := by nlinarith [sq_pos_of_pos hTx_pos]
      exact (div_le_iff₀ hx_pos).mp hdiv

end Helpers

/-! ### 1. Section 3.1: Spectral Shifts and Laplacian Preconditioning -/

section SpectralShifts

/-- Shifted Hamiltonian `H_γ = H + γ I` (`BKPsqpinvit.tex`, Section 2.1 & 3.1). -/
noncomputable def shiftedHamiltonian {K : ℕ}
    (H : Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ) (γ : ℝ) :
    Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ :=
  H + γ • (1 : Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ)

/-- Definitional expansion of `shiftedHamiltonian`. -/
theorem shiftedHamiltonian_def {K : ℕ}
    (H : Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ) (γ : ℝ) :
    shiftedHamiltonian H γ = H + γ • 1 := by rfl

@[simp] theorem shiftedHamiltonian_toEuclideanLin_apply {K : ℕ}
    (H : Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin K → Fin 2)) :
    (shiftedHamiltonian H γ).toEuclideanLin x = H.toEuclideanLin x + γ • x := by
  rw [shiftedHamiltonian_def, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply]
  congr 1; ext α; simp [Matrix.toEuclideanLin]

/-- Shifting a symmetric matrix by `γ • 1` preserves symmetry (`IsHermitian`). -/
theorem isHermitian_shiftedHamiltonian {K : ℕ}
    {H : Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ} (hH : H.IsHermitian) (γ : ℝ) :
    (shiftedHamiltonian H γ).IsHermitian := by
  rw [shiftedHamiltonian_def]
  refine hH.add ?_
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one]

/-- Shifting an operator that preserves `fockSectorSubmodule K N` again preserves
`fockSectorSubmodule K N`. -/
theorem shiftedHamiltonian_mapsTo_sector {K N : ℕ}
    {H : Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ} (γ : ℝ)
    (hmaps : ∀ x ∈ fockSectorSubmodule K N, H.toEuclideanLin x ∈ fockSectorSubmodule K N)
    {x : EuclideanSpace ℝ (Fin K → Fin 2)} (hx : x ∈ fockSectorSubmodule K N) :
    (shiftedHamiltonian H γ).toEuclideanLin x ∈ fockSectorSubmodule K N := by
  rw [shiftedHamiltonian_toEuclideanLin_apply]
  exact (fockSectorSubmodule K N).add_mem (hmaps x hx) ((fockSectorSubmodule K N).smul_mem γ hx)

/-- **Section 3.1 Spectral Equivalence (`BKPsqpinvit.tex`, L870–876, `eq:Lcond`)**:
if `H_γ` and `L` satisfy `(1/4) ⟪L x, x⟫ ≤ ⟪H_γ x, x⟫ ≤ Γ ⟪L x, x⟫` on `fockSectorSubmodule K N`,
with symmetric `L^{-1/2}` preserving `fockSectorSubmodule K N` and satisfying
`L^{-1/2} L L^{-1/2} = I`, then `(1/4) ⟪z, z⟫ ≤ ⟪(L^{-1/2} H_γ L^{-1/2}) z, z⟫ ≤ Γ ⟪z, z⟫` for
all `z ∈ fockSectorSubmodule K N`. -/
theorem laplacianPrecond_spectral_equiv {K N : ℕ}
    {H_γ L L_inv_sqrt : Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ} {Γ : ℝ}
    (hLinv : L_inv_sqrt.IsHermitian)
    (hsq : L_inv_sqrt * L * L_inv_sqrt = 1)
    (hLinv_maps : ∀ z ∈ fockSectorSubmodule K N,
      L_inv_sqrt.toEuclideanLin z ∈ fockSectorSubmodule K N)
    (hequiv : ∀ x ∈ fockSectorSubmodule K N,
      (1 / 4 : ℝ) * ⟪L.toEuclideanLin x, x⟫_ℝ ≤ ⟪H_γ.toEuclideanLin x, x⟫_ℝ ∧
        ⟪H_γ.toEuclideanLin x, x⟫_ℝ ≤ Γ * ⟪L.toEuclideanLin x, x⟫_ℝ)
    {z : EuclideanSpace ℝ (Fin K → Fin 2)} (hz : z ∈ fockSectorSubmodule K N) :
    (1 / 4 : ℝ) * ⟪z, z⟫_ℝ ≤ ⟪(L_inv_sqrt * H_γ * L_inv_sqrt).toEuclideanLin z, z⟫_ℝ ∧
      ⟪(L_inv_sqrt * H_γ * L_inv_sqrt).toEuclideanLin z, z⟫_ℝ ≤ Γ * ⟪z, z⟫_ℝ := by
  have h1 := hequiv (L_inv_sqrt.toEuclideanLin z) (hLinv_maps z hz)
  have hL_id : ⟪L.toEuclideanLin (L_inv_sqrt.toEuclideanLin z), L_inv_sqrt.toEuclideanLin z⟫_ℝ =
      ⟪z, z⟫_ℝ := by
    rw [← inner_toEuclideanLin_conj_self hLinv L z z, hsq]
    congr 1; ext α; simp [Matrix.toEuclideanLin]
  rw [inner_toEuclideanLin_conj_self hLinv H_γ z z, ← hL_id]
  exact h1

/-- **Section 3.1 Condition-Number Bound (`eq:Lcond`, L875)**:
under the spectral equivalence of `laplacianPrecond_spectral_equiv`, the ratio of Rayleigh
quotients (and hence the spectral condition number) of `L^{-1/2} H_γ L^{-1/2}` on
`fockSectorSubmodule K N` is at most `4 * Γ`. -/
theorem laplacianPrecond_cond_le {K N : ℕ}
    {H_γ L L_inv_sqrt : Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ} {Γ : ℝ}
    (hLinv : L_inv_sqrt.IsHermitian)
    (hsq : L_inv_sqrt * L * L_inv_sqrt = 1)
    (hLinv_maps : ∀ z ∈ fockSectorSubmodule K N,
      L_inv_sqrt.toEuclideanLin z ∈ fockSectorSubmodule K N)
    (hequiv : ∀ x ∈ fockSectorSubmodule K N,
      (1 / 4 : ℝ) * ⟪L.toEuclideanLin x, x⟫_ℝ ≤ ⟪H_γ.toEuclideanLin x, x⟫_ℝ ∧
        ⟪H_γ.toEuclideanLin x, x⟫_ℝ ≤ Γ * ⟪L.toEuclideanLin x, x⟫_ℝ)
    {u v : EuclideanSpace ℝ (Fin K → Fin 2)}
    (hu : u ∈ fockSectorSubmodule K N) (hu0 : u ≠ 0)
    (hv : v ∈ fockSectorSubmodule K N) (hv0 : v ≠ 0) :
    (⟪(L_inv_sqrt * H_γ * L_inv_sqrt).toEuclideanLin u, u⟫_ℝ / ⟪u, u⟫_ℝ) /
      (⟪(L_inv_sqrt * H_γ * L_inv_sqrt).toEuclideanLin v, v⟫_ℝ / ⟪v, v⟫_ℝ) ≤ 4 * Γ := by
  have hbu := laplacianPrecond_spectral_equiv hLinv hsq hLinv_maps hequiv hu
  have hbv := laplacianPrecond_spectral_equiv hLinv hsq hLinv_maps hequiv hv
  have hu_pos : 0 < ⟪u, u⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hu0)
  have hv_pos : 0 < ⟪v, v⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hv0)
  have hru : ⟪(L_inv_sqrt * H_γ * L_inv_sqrt).toEuclideanLin u, u⟫_ℝ / ⟪u, u⟫_ℝ ≤ Γ :=
    (div_le_iff₀ hu_pos).mpr hbu.2
  have hrv : (1 / 4 : ℝ) ≤
      ⟪(L_inv_sqrt * H_γ * L_inv_sqrt).toEuclideanLin v, v⟫_ℝ / ⟪v, v⟫_ℝ :=
    (le_div_iff₀ hv_pos).mpr hbv.1
  have hrv_pos : 0 < ⟪(L_inv_sqrt * H_γ * L_inv_sqrt).toEuclideanLin v, v⟫_ℝ / ⟪v, v⟫_ℝ := by
    linarith
  have hΓ_nonneg : 0 ≤ Γ := by
    have : (1 / 4 : ℝ) * ⟪u, u⟫_ℝ ≤ Γ * ⟪u, u⟫_ℝ := hbu.1.trans hbu.2
    nlinarith
  calc (⟪(L_inv_sqrt * H_γ * L_inv_sqrt).toEuclideanLin u, u⟫_ℝ / ⟪u, u⟫_ℝ) /
        (⟪(L_inv_sqrt * H_γ * L_inv_sqrt).toEuclideanLin v, v⟫_ℝ / ⟪v, v⟫_ℝ)
      ≤ Γ / (1 / 4 : ℝ) :=
        (div_le_div_of_nonneg_right hru hrv_pos.le).trans
          (div_le_div_of_nonneg_left hΓ_nonneg (by norm_num) hrv)
    _ = 4 * Γ := by ring

/-- **Section 3.1 Generalized Eigenvalue Problem Equivalence (`BKPsqpinvit.tex`, L877–881,
corrected right-hand side `L⁻¹`)**:
if `L_sqrt` and symmetric `L_inv_sqrt` preserve `fockSectorSubmodule K N`, satisfy
`L_inv_sqrt * L_sqrt = 1`, and `L_inv = L_inv_sqrt * L_inv_sqrt`, then `x` solves the shifted
eigenvalue problem `⟪H_γ x, y⟫ = μ ⟪x, y⟫` for all `y ∈ fockSectorSubmodule K N` if and only if
`z = L^{1/2} x` solves `⟪(L^{-1/2} H_γ L^{-1/2}) z, y⟫ = μ ⟪L⁻¹ z, y⟫` for all
`y ∈ fockSectorSubmodule K N`. -/
theorem shifted_evp_iff_laplacianPrecond_evp {K N : ℕ}
    {H_γ L_sqrt L_inv_sqrt L_inv : Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ}
    (hLinv_symm : L_inv_sqrt.IsHermitian)
    (hmul_lr : L_inv_sqrt * L_sqrt = 1)
    (hL_inv : L_inv = L_inv_sqrt * L_inv_sqrt)
    (hLsqrt_maps : ∀ w ∈ fockSectorSubmodule K N, L_sqrt.toEuclideanLin w ∈ fockSectorSubmodule K N)
    (hLinv_maps : ∀ w ∈ fockSectorSubmodule K N,
      L_inv_sqrt.toEuclideanLin w ∈ fockSectorSubmodule K N)
    (x : EuclideanSpace ℝ (Fin K → Fin 2)) (μ : ℝ) :
    (∀ y ∈ fockSectorSubmodule K N, ⟪H_γ.toEuclideanLin x, y⟫_ℝ = μ * ⟪x, y⟫_ℝ) ↔
      ∀ y ∈ fockSectorSubmodule K N,
        ⟪(L_inv_sqrt * H_γ * L_inv_sqrt).toEuclideanLin (L_sqrt.toEuclideanLin x), y⟫_ℝ =
          μ * ⟪L_inv.toEuclideanLin (L_sqrt.toEuclideanLin x), y⟫_ℝ := by
  have hcancel : ∀ w : EuclideanSpace ℝ (Fin K → Fin 2),
      L_inv_sqrt.toEuclideanLin (L_sqrt.toEuclideanLin w) = w := fun w ↦ by
    rw [← toEuclideanLin_mul_apply, hmul_lr]
    ext α; simp [Matrix.toEuclideanLin]
  have hLinv_eval : ∀ y : EuclideanSpace ℝ (Fin K → Fin 2),
      ⟪L_inv.toEuclideanLin (L_sqrt.toEuclideanLin x), y⟫_ℝ =
        ⟪x, L_inv_sqrt.toEuclideanLin y⟫_ℝ := fun y ↦ by
    rw [hL_inv, toEuclideanLin_mul_apply, hcancel x, inner_toEuclideanLin_symm hLinv_symm]
  have hLHS_eval : ∀ y : EuclideanSpace ℝ (Fin K → Fin 2),
      ⟪(L_inv_sqrt * H_γ * L_inv_sqrt).toEuclideanLin (L_sqrt.toEuclideanLin x), y⟫_ℝ =
        ⟪H_γ.toEuclideanLin x, L_inv_sqrt.toEuclideanLin y⟫_ℝ := fun y ↦ by
    rw [inner_toEuclideanLin_conj_self hLinv_symm H_γ, hcancel x]
  constructor
  · intro hevp y hy
    rw [hLHS_eval y, hLinv_eval y]
    exact hevp (L_inv_sqrt.toEuclideanLin y) (hLinv_maps y hy)
  · intro hevp y hy
    have hspec := hevp (L_sqrt.toEuclideanLin y) (hLsqrt_maps y hy)
    rw [hLHS_eval, hLinv_eval, hcancel y] at hspec
    exact hspec

/-- **Counterexample for Section 3.1 Erratum (`BKPsqpinvit.tex`, L879)**:
on the nontrivial `K = 1, N = 1` Fock sector `F_1^1` with `H = 0`, shift `γ = 1` (so `H_γ = I`),
and positive definite diagonal Laplacian `L = diag(1, 4)` (preserving `F_1^1`), the nonzero vector
`x = e_{![1]} ∈ F_1^1` satisfies `⟪H_γ x, y⟫ = 1 * ⟪x, y⟫` for all `y ∈ F_1^1`, yet
`z = L^{1/2} x` fails the `L⁻²` equation `⟪L^{-1/2} H_γ L^{-1/2} z, y⟫ = 1 * ⟪L⁻² z, y⟫` at
`y = x` (`1/2 ≠ 1/8`). -/
theorem erratum_shifted_evp_L_inv_sq_false :
    let H_γ : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℝ := shiftedHamiltonian 0 1
    let L : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℝ :=
      Matrix.diagonal (fun α ↦ if occCount α = 1 then 4 else 1)
    let L_sqrt : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℝ :=
      Matrix.diagonal (fun α ↦ if occCount α = 1 then 2 else 1)
    let L_inv_sqrt : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℝ :=
      Matrix.diagonal (fun α ↦ if occCount α = 1 then (1 / 2 : ℝ) else 1)
    let L_inv_sq : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℝ :=
      Matrix.diagonal (fun α ↦ if occCount α = 1 then (1 / 16 : ℝ) else 1)
    let x : EuclideanSpace ℝ (Fin 1 → Fin 2) := WithLp.toLp 2 (Pi.single (![1] : Fin 1 → Fin 2) 1)
    L.PosDef ∧ L_sqrt * L_sqrt = L ∧ L_inv_sqrt * L_sqrt = 1 ∧
      L_inv_sq * (L * L) = 1 ∧
      x ∈ fockSectorSubmodule 1 1 ∧ x ≠ 0 ∧
      (∀ y ∈ fockSectorSubmodule 1 1, ⟪H_γ.toEuclideanLin x, y⟫_ℝ = 1 * ⟪x, y⟫_ℝ) ∧
      ¬ (∀ y ∈ fockSectorSubmodule 1 1,
        ⟪(L_inv_sqrt * H_γ * L_inv_sqrt).toEuclideanLin (L_sqrt.toEuclideanLin x), y⟫_ℝ =
          1 * ⟪L_inv_sq.toEuclideanLin (L_sqrt.toEuclideanLin x), y⟫_ℝ) := by
  intro H_γ L L_sqrt L_inv_sqrt L_inv_sq x
  have hocc1 : occCount (![1] : Fin 1 → Fin 2) = 1 := by
    rw [occCount_def, Fin.sum_univ_one]; rfl
  have hH : H_γ = 1 := by simp [H_γ, shiftedHamiltonian_def]
  have hLpos : L.PosDef := by
    rw [Matrix.posDef_diagonal_iff]; intro α; split_ifs <;> norm_num
  have hLsq : L_sqrt * L_sqrt = L := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; funext α; split_ifs <;> norm_num
  have hLinv : L_inv_sqrt * L_sqrt = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext α; split_ifs <;> norm_num
  have hLinv2 : L_inv_sq * (L * L) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext α; split_ifs <;> norm_num
  have hx_mem : x ∈ fockSectorSubmodule 1 1 := by
    rw [mem_fockSectorSubmodule_iff, TensorTrain.inQuantumSector_iff]
    intro α hne
    have hα : α ≠ ![1] := fun heq ↦
      hne (by rw [heq, ← occCount_eq_sum_fermionWeight, hocc1])
    simp [x, hα]
  have hx_ne : x ≠ 0 := by
    intro h0
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 1 → Fin 2) ↦ z.ofLp ![1]) h0
    simp [x] at h1
  have hevp : ∀ y ∈ fockSectorSubmodule 1 1, ⟪H_γ.toEuclideanLin x, y⟫_ℝ = 1 * ⟪x, y⟫_ℝ := by
    intro y _; rw [hH, one_mul]
    congr 1; ext α; simp [Matrix.toEuclideanLin]
  refine ⟨hLpos, hLsq, hLinv, hLinv2, hx_mem, hx_ne, hevp, ?_⟩
  intro hbad
  have hspec := hbad x hx_mem
  have hLHS : ⟪(L_inv_sqrt * H_γ * L_inv_sqrt).toEuclideanLin (L_sqrt.toEuclideanLin x), x⟫_ℝ =
      (1 / 2 : ℝ) := by
    rw [hH, Matrix.mul_one, ← toEuclideanLin_mul_apply, Matrix.mul_assoc, hLinv, Matrix.mul_one]
    rw [inner_toEuclideanLin_diagonal_self, Finset.sum_eq_single (![1] : Fin 1 → Fin 2)]
    · simp [hocc1, x]
    · intro α _ hα; simp [x, hα]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hRHS : ⟪L_inv_sq.toEuclideanLin (L_sqrt.toEuclideanLin x), x⟫_ℝ = (1 / 8 : ℝ) := by
    rw [← toEuclideanLin_mul_apply, Matrix.diagonal_mul_diagonal]
    rw [inner_toEuclideanLin_diagonal_self, Finset.sum_eq_single (![1] : Fin 1 → Fin 2)]
    · simp [hocc1, x]; norm_num
    · intro α _ hα; simp [x, hα]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [hLHS, hRHS] at hspec
  norm_num at hspec

end SpectralShifts

/-! ### 2. Section 3.2: Exponential Sums (Theorem `thm:expsum`) -/

section ExponentialSums

/-- **Theorem `thm:expsum` (`BKPsqpinvit.tex`, L895–912, `Shatdeltabound`)**:
for any symmetric matrix `W : Matrix (Fin n) (Fin n) ℝ` with spectrum in `[1, T]` and any
`c₀ ∈ (0, 1)`, the exponential-sum approximation `S(W)` satisfies
`(1 - c₀)^2 ⟪x, x⟫ ≤ ⟪S(W) W S(W) x, x⟫ ≤ (1 + c₀)^2 ⟪x, x⟫` for all `x ∈ ℝ^n`. -/
theorem expsum_precond_spectral_bounds {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} {T c₀ : ℝ}
    (hW : W.IsHermitian) (hspec : spectrum ℝ W ⊆ Set.Icc 1 T) (hc₀ : c₀ ∈ Set.Ioo 0 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    let S_W := NumericalAnalysis.matrixInvSqrtExpSum
      (NumericalAnalysis.invSqrtStepSize c₀)
      (NumericalAnalysis.invSqrtLowerIdx c₀ T)
      (NumericalAnalysis.invSqrtUpperIdx c₀) W
    (1 - c₀) ^ 2 * ⟪x, x⟫_ℝ ≤ ⟪(S_W * W * S_W).toEuclideanLin x, x⟫_ℝ ∧
      ⟪(S_W * W * S_W).toEuclideanLin x, x⟫_ℝ ≤ (1 + c₀) ^ 2 * ⟪x, x⟫_ℝ :=
  NumericalAnalysis.inner_matrixInvSqrtExpSum_mul_self_bounds hW hspec hc₀ x

/-- **Condition-number corollary of Theorem `thm:expsum` (`BKPsqpinvit.tex`, L925–928)**:
for `1 ≤ n` and symmetric `W : Matrix (Fin n) (Fin n) ℝ` with `σ(W) ⊆ [1, T]` and `c₀ ∈ (0, 1)`,
the spectral condition number `λ_max / λ_min` of `S(W) W S(W)` is at most `(1 + c₀)^2 / (1 - c₀)^2`.
-/
theorem expsum_precond_cond_le {n : ℕ} [NeZero n] {W : Matrix (Fin n) (Fin n) ℝ} {T c₀ : ℝ}
    (hW : W.IsHermitian) (hspec : spectrum ℝ W ⊆ Set.Icc 1 T) (hc₀ : c₀ ∈ Set.Ioo 0 1)
    (hSWS : (NumericalAnalysis.matrixInvSqrtExpSum
      (NumericalAnalysis.invSqrtStepSize c₀)
      (NumericalAnalysis.invSqrtLowerIdx c₀ T)
      (NumericalAnalysis.invSqrtUpperIdx c₀) W * W *
      NumericalAnalysis.matrixInvSqrtExpSum
        (NumericalAnalysis.invSqrtStepSize c₀)
        (NumericalAnalysis.invSqrtLowerIdx c₀ T)
        (NumericalAnalysis.invSqrtUpperIdx c₀) W).IsHermitian :=
      NumericalAnalysis.isHermitian_matrixInvSqrtExpSum_mul_self _ _ _ hW) :
    hSWS.eigenvalues₀ ⟨0, Fintype.card_pos⟩ /
        hSWS.eigenvalues₀ ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤
      (1 + c₀) ^ 2 / (1 - c₀) ^ 2 :=
  NumericalAnalysis.cond_matrixInvSqrtExpSum_mul_self_le hW hspec hc₀ hSWS

end ExponentialSums

/-! ### 3. Section 3.3: Second-Quantization Preconditioner (Corollary `cor:lrprecond`) -/

section SecondQuantizationPrecond

/-- Auxiliary diagonal one-particle operator `D = ∑_{i=1}^K d_i a_i^* a_i`
(`BKPsqpinvit.tex`, L943). -/
noncomputable def diagOneParticleOp {K : ℕ} (d : Fin K → ℝ) :
    Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ :=
  oneParticleOp (fun i j ↦ if i = j then d i else 0)

/-- Definitional expansion of `diagOneParticleOp`. -/
theorem diagOneParticleOp_def {K : ℕ} (d : Fin K → ℝ) :
    diagOneParticleOp d = oneParticleOp (fun i j ↦ if i = j then d i else 0) := by rfl

/-- Explicit diagonal eigenvalue of `D = ∑_i d_i a_i^* a_i` on configuration `α`:
`D_{αα} = ∑_i d_i * (α i).1`. -/
theorem diagOneParticleOp_eq_diagonal {K : ℕ} (d : Fin K → ℝ) :
    diagOneParticleOp d = Matrix.diagonal (fun α ↦ ∑ i : Fin K, d i * ((α i).1 : ℝ)) := by
  rw [diagOneParticleOp_def, oneParticleOp_diag_eq_diagonal]
  congr 1; funext α
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hb : α i = 0 ∨ α i = 1 := by omega
  rcases hb with h | h <;> simp [h]

/-- `diagOneParticleOp d` is Hermitian (real symmetric). -/
theorem isHermitian_diagOneParticleOp {K : ℕ} (d : Fin K → ℝ) :
    (diagOneParticleOp d).IsHermitian := by
  rw [diagOneParticleOp_eq_diagonal]; exact isHermitian_diagonal_real _

/-- `diagOneParticleOp d` preserves every `N`-particle Fock sector. -/
theorem diagOneParticleOp_mapsTo_sector {K N : ℕ} (d : Fin K → ℝ)
    {x : EuclideanSpace ℝ (Fin K → Fin 2)} (hx : x ∈ fockSectorSubmodule K N) :
    (diagOneParticleOp d).toEuclideanLin x ∈ fockSectorSubmodule K N :=
  oneParticleOp_mapsTo_sector _ hx

/-- Inverse square root `D^{-1/2}` of the diagonal one-particle operator `D`. -/
noncomputable def diagOneParticleInvSqrtOp {K : ℕ} (d : Fin K → ℝ) :
    Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ :=
  Matrix.diagonal (fun α ↦ (Real.sqrt (∑ i : Fin K, d i * ((α i).1 : ℝ)))⁻¹)

/-- Definitional expansion of `diagOneParticleInvSqrtOp`. -/
theorem diagOneParticleInvSqrtOp_def {K : ℕ} (d : Fin K → ℝ) :
    diagOneParticleInvSqrtOp d =
      Matrix.diagonal (fun α ↦ (Real.sqrt (∑ i : Fin K, d i * ((α i).1 : ℝ)))⁻¹) := by rfl

/-- `diagOneParticleInvSqrtOp d` is Hermitian (real symmetric). -/
theorem isHermitian_diagOneParticleInvSqrtOp {K : ℕ} (d : Fin K → ℝ) :
    (diagOneParticleInvSqrtOp d).IsHermitian := by
  rw [diagOneParticleInvSqrtOp_def]; exact isHermitian_diagonal_real _

/-- `diagOneParticleInvSqrtOp d` preserves every `N`-particle Fock sector. -/
theorem diagOneParticleInvSqrtOp_mapsTo_sector {K N : ℕ} (d : Fin K → ℝ)
    {x : EuclideanSpace ℝ (Fin K → Fin 2)} (hx : x ∈ fockSectorSubmodule K N) :
    (diagOneParticleInvSqrtOp d).toEuclideanLin x ∈ fockSectorSubmodule K N := by
  refine mapsTo_fockSectorSubmodule_of_commute (commute_particleNumOp_of_occCount_eq ?_) hx
  intro α β hne
  rw [diagOneParticleInvSqrtOp_def] at hne
  by_contra hocc
  exact hne (Matrix.diagonal_apply_ne _ fun h ↦ hocc (congrArg occCount h))

/-- On every configuration with strictly positive diagonal entry, `D^{-1/2} D D^{-1/2}` acts as
the identity on `fockSectorSubmodule K N`. -/
theorem diagOneParticleInvSqrtOp_mul_self_apply {K N : ℕ} {d : Fin K → ℝ}
    (hpos : ∀ α : Fin K → Fin 2, occCount α = N → 0 < ∑ i : Fin K, d i * ((α i).1 : ℝ))
    {x : EuclideanSpace ℝ (Fin K → Fin 2)} (hx : x ∈ fockSectorSubmodule K N) :
    (diagOneParticleInvSqrtOp d * diagOneParticleOp d * diagOneParticleInvSqrtOp d).toEuclideanLin
      x = x := by
  rw [diagOneParticleInvSqrtOp_def, diagOneParticleOp_eq_diagonal,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  ext α
  change ((Matrix.diagonal fun β ↦
      (Real.sqrt (∑ i : Fin K, d i * ((β i).1 : ℝ)))⁻¹ *
        (∑ i : Fin K, d i * ((β i).1 : ℝ)) *
        (Real.sqrt (∑ i : Fin K, d i * ((β i).1 : ℝ)))⁻¹) *ᵥ x.ofLp) α = x.ofLp α
  rw [Matrix.mulVec_diagonal]
  by_cases hα : occCount α = N
  · have hp := hpos α hα
    have hsq : (Real.sqrt (∑ i : Fin K, d i * ((α i).1 : ℝ)))⁻¹ *
        (∑ i : Fin K, d i * ((α i).1 : ℝ)) *
        (Real.sqrt (∑ i : Fin K, d i * ((α i).1 : ℝ)))⁻¹ = 1 := by
      have hne : Real.sqrt (∑ i : Fin K, d i * ((α i).1 : ℝ)) ≠ 0 :=
        (Real.sqrt_pos.mpr hp).ne'
      field_simp [hne]; exact (Real.sq_sqrt hp.le).symm
    rw [hsq, one_mul]
  · have hx0 := (TensorTrain.inQuantumSector_iff.mp
        ((mem_fockSectorSubmodule_iff K N x).mp hx)) α
        (by rwa [← occCount_eq_sum_fermionWeight])
    rw [hx0, mul_zero]

/-- Optimal scaling constant `α₀` in `eq:Sdef` (`BKPsqpinvit.tex`, L957):
`α₀ = sqrt(2 / (t_min * (C_lower * (1 - c₀)^2 + C_upper * (1 + c₀)^2)))`. -/
noncomputable def precondAlpha0 (t_min C_lower C_upper c₀ : ℝ) : ℝ :=
  Real.sqrt (2 / (t_min * (C_lower * (1 - c₀) ^ 2 + C_upper * (1 + c₀) ^ 2)))

/-- Definitional expansion of `precondAlpha0`. -/
theorem precondAlpha0_def (t_min C_lower C_upper c₀ : ℝ) :
    precondAlpha0 t_min C_lower C_upper c₀ =
      Real.sqrt (2 / (t_min * (C_lower * (1 - c₀) ^ 2 + C_upper * (1 + c₀) ^ 2))) := by rfl

/-- Positivity of `precondAlpha0` whenever `t_min > 0`, `0 < C_lower ≤ C_upper`, and `c₀ ∈ (0, 1)`.
-/
theorem precondAlpha0_pos {t_min C_lower C_upper c₀ : ℝ} (ht_min : 0 < t_min)
    (hCl : 0 < C_lower) (hCu : C_lower ≤ C_upper) (hc₀ : c₀ ∈ Set.Ioo 0 1) :
    0 < precondAlpha0 t_min C_lower C_upper c₀ := by
  rw [precondAlpha0_def]
  refine Real.sqrt_pos.mpr (div_pos (by norm_num) (mul_pos ht_min ?_))
  have h1 : 0 < C_lower * (1 - c₀) ^ 2 := mul_pos hCl (sq_pos_of_pos (sub_pos.mpr hc₀.2))
  have h2 : 0 < C_upper * (1 + c₀) ^ 2 :=
    mul_pos (hCl.trans_le hCu) (sq_pos_of_pos (by linarith [hc₀.1]))
  linarith

/-- Preconditioned contraction factor `c` in `eq:precondcdef` (`BKPsqpinvit.tex`, L967):
`c = (C_upper * (1 + c₀)^2 - C_lower * (1 - c₀)^2) / (C_upper * (1 + c₀)^2 + C_lower * (1 - c₀)^2)`.
-/
noncomputable def precondC (C_lower C_upper c₀ : ℝ) : ℝ :=
  (C_upper * (1 + c₀) ^ 2 - C_lower * (1 - c₀) ^ 2) /
    (C_upper * (1 + c₀) ^ 2 + C_lower * (1 - c₀) ^ 2)

/-- Definitional expansion of `precondC`. -/
theorem precondC_def (C_lower C_upper c₀ : ℝ) :
    precondC C_lower C_upper c₀ =
      (C_upper * (1 + c₀) ^ 2 - C_lower * (1 - c₀) ^ 2) /
        (C_upper * (1 + c₀) ^ 2 + C_lower * (1 - c₀) ^ 2) := by rfl

/-- The contraction factor `precondC C_lower C_upper c₀` strictly lies in `(0, 1)` whenever
`0 < C_lower ≤ C_upper` and `c₀ ∈ (0, 1)` (`eq:precondcdef`, L967). -/
theorem precondC_mem_Ioo {C_lower C_upper c₀ : ℝ} (hCl : 0 < C_lower) (hCu : C_lower ≤ C_upper)
    (hc₀ : c₀ ∈ Set.Ioo 0 1) : precondC C_lower C_upper c₀ ∈ Set.Ioo 0 1 := by
  rw [precondC_def]
  have ha : 0 < C_lower * (1 - c₀) ^ 2 := mul_pos hCl (sq_pos_of_pos (sub_pos.mpr hc₀.2))
  have hb : 0 < C_upper * (1 + c₀) ^ 2 :=
    mul_pos (hCl.trans_le hCu) (sq_pos_of_pos (by linarith [hc₀.1]))
  have hlt : C_lower * (1 - c₀) ^ 2 < C_upper * (1 + c₀) ^ 2 := by
    have hsq : (1 - c₀) ^ 2 < (1 + c₀) ^ 2 := by nlinarith [hc₀.1, hc₀.2]
    calc C_lower * (1 - c₀) ^ 2 < C_lower * (1 + c₀) ^ 2 := mul_lt_mul_of_pos_left hsq hCl
      _ ≤ C_upper * (1 + c₀) ^ 2 := mul_le_mul_of_nonneg_right hCu (sq_nonneg _)
  have hden : 0 < C_upper * (1 + c₀) ^ 2 + C_lower * (1 - c₀) ^ 2 := by linarith
  exact ⟨div_pos (sub_pos.mpr hlt) hden, (div_lt_one hden).mpr (by linarith)⟩

/-- Second-quantized exponential-sum preconditioner `S = α₀ S(t_min⁻¹ D)` (`eq:Sdef`, L957). -/
noncomputable def sqPrecondOp {K : ℕ} (d : Fin K → ℝ)
    (t_min t_max C_lower C_upper c₀ : ℝ) :
    Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ :=
  precondAlpha0 t_min C_lower C_upper c₀ •
    NumericalAnalysis.matrixInvSqrtExpSum
      (NumericalAnalysis.invSqrtStepSize c₀)
      (NumericalAnalysis.invSqrtLowerIdx c₀ (t_max / t_min))
      (NumericalAnalysis.invSqrtUpperIdx c₀)
      (t_min⁻¹ • diagOneParticleOp d)

/-- Definitional expansion of `sqPrecondOp`. -/
theorem sqPrecondOp_def {K : ℕ} (d : Fin K → ℝ) (t_min t_max C_lower C_upper c₀ : ℝ) :
    sqPrecondOp d t_min t_max C_lower C_upper c₀ =
      precondAlpha0 t_min C_lower C_upper c₀ •
        NumericalAnalysis.matrixInvSqrtExpSum
          (NumericalAnalysis.invSqrtStepSize c₀)
          (NumericalAnalysis.invSqrtLowerIdx c₀ (t_max / t_min))
          (NumericalAnalysis.invSqrtUpperIdx c₀)
          (t_min⁻¹ • diagOneParticleOp d) := by rfl

/-- Explicit diagonal representation of `sqPrecondOp`. -/
theorem sqPrecondOp_eq_diagonal {K : ℕ} (d : Fin K → ℝ)
    (t_min t_max C_lower C_upper c₀ : ℝ) :
    sqPrecondOp d t_min t_max C_lower C_upper c₀ =
      Matrix.diagonal (fun α ↦
        precondAlpha0 t_min C_lower C_upper c₀ *
          NumericalAnalysis.invSqrtExpSum
            (NumericalAnalysis.invSqrtStepSize c₀)
            (NumericalAnalysis.invSqrtLowerIdx c₀ (t_max / t_min))
            (NumericalAnalysis.invSqrtUpperIdx c₀)
            (t_min⁻¹ * ∑ i : Fin K, d i * ((α i).1 : ℝ))) := by
  rw [sqPrecondOp_def, diagOneParticleOp_eq_diagonal]
  have hsmul :
      t_min⁻¹ • Matrix.diagonal (fun α : Fin K → Fin 2 ↦ ∑ i : Fin K, d i * ((α i).1 : ℝ)) =
        Matrix.diagonal (fun α ↦ t_min⁻¹ * ∑ i : Fin K, d i * ((α i).1 : ℝ)) := by
    ext α β; by_cases h : α = β <;> simp [h]
  rw [hsmul, NumericalAnalysis.matrixInvSqrtExpSum_diagonal]
  ext α β; by_cases h : α = β <;> simp [h]

/-- `sqPrecondOp` is Hermitian (real symmetric). -/
theorem isHermitian_sqPrecondOp {K : ℕ} (d : Fin K → ℝ)
    (t_min t_max C_lower C_upper c₀ : ℝ) :
    (sqPrecondOp d t_min t_max C_lower C_upper c₀).IsHermitian := by
  rw [sqPrecondOp_eq_diagonal]; exact isHermitian_diagonal_real _

/-- `sqPrecondOp` preserves every `N`-particle Fock sector `fockSectorSubmodule K N`. -/
theorem sqPrecondOp_mapsTo_sector {K N : ℕ} (d : Fin K → ℝ)
    (t_min t_max C_lower C_upper c₀ : ℝ)
    {x : EuclideanSpace ℝ (Fin K → Fin 2)} (hx : x ∈ fockSectorSubmodule K N) :
    (sqPrecondOp d t_min t_max C_lower C_upper c₀).toEuclideanLin x ∈
      fockSectorSubmodule K N := by
  refine mapsTo_fockSectorSubmodule_of_commute (commute_particleNumOp_of_occCount_eq ?_) hx
  intro α β hne
  rw [sqPrecondOp_eq_diagonal] at hne
  by_contra hocc
  exact hne (Matrix.diagonal_apply_ne _ fun h ↦ hocc (congrArg occCount h))

/-- `sqPrecondOp` is symmetric positive definite (`Matrix.PosDef`) on the full Fock space
(and hence on every `fockSectorSubmodule K N`). -/
theorem posDef_sqPrecondOp {K : ℕ} (d : Fin K → ℝ)
    {t_min t_max C_lower C_upper c₀ : ℝ}
    (ht_min : 0 < t_min) (ht_le : t_min ≤ t_max)
    (hCl : 0 < C_lower) (hCu : C_lower ≤ C_upper) (hc₀ : c₀ ∈ Set.Ioo 0 1) :
    (sqPrecondOp d t_min t_max C_lower C_upper c₀).PosDef := by
  rw [sqPrecondOp_eq_diagonal, Matrix.posDef_diagonal_iff]
  intro α
  have hT : 1 ≤ t_max / t_min := (one_le_div ht_min).mpr ht_le
  exact mul_pos (precondAlpha0_pos ht_min hCl hCu hc₀)
    (NumericalAnalysis.invSqrtExpSum_pos
      (NumericalAnalysis.invSqrtStepSize_pos hc₀.1)
      (NumericalAnalysis.invSqrtLowerIdx_le_invSqrtUpperIdx hc₀ hT) _)

private lemma optimal_precond_step_size_aux {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    let ω_opt : ℝ := 2 / (a + b)
    max |1 - ω_opt * a| |1 - ω_opt * b| = (b - a) / (a + b) ∧
      ∀ ω : ℝ, (b - a) / (a + b) ≤ max |1 - ω * a| |1 - ω * b| := by
  intro ω_opt
  have hab_pos : 0 < a + b := by linarith
  have h1a : 1 - ω_opt * a = (b - a) / (a + b) := by
    dsimp [ω_opt]; field_simp [hab_pos.ne']; ring
  have h1b : 1 - ω_opt * b = -((b - a) / (a + b)) := by
    dsimp [ω_opt]; field_simp [hab_pos.ne']; ring
  have hnonneg : 0 ≤ (b - a) / (a + b) := div_nonneg (sub_nonneg.mpr hab) hab_pos.le
  constructor
  · rw [h1a, h1b, abs_neg, abs_of_nonneg hnonneg, max_self]
  · intro ω
    have hlow : -(max |1 - ω * a| |1 - ω * b|) ≤ 1 - ω * b := by
      have h := neg_le_of_abs_le (le_max_right |1 - ω * a| |1 - ω * b|)
      linarith [neg_abs_le (1 - ω * b)]
    have hup : 1 - ω * a ≤ max |1 - ω * a| |1 - ω * b| :=
      (le_abs_self _).trans (le_max_left _ _)
    have hb_le : b * (1 - ω * a) ≤ b * max |1 - ω * a| |1 - ω * b| :=
      mul_le_mul_of_nonneg_left hup (ha.trans_le hab).le
    have ha_le : -a * (1 - ω * b) ≤ a * max |1 - ω * a| |1 - ω * b| := by
      have := mul_le_mul_of_nonneg_left (neg_le_neg hlow) ha.le; linarith
    have hcomb : b - a ≤ (a + b) * max |1 - ω * a| |1 - ω * b| := by linarith
    exact (div_le_iff₀ hab_pos).mpr (by linarith)

/-- **Optimality of step size `ω = 2 / (C_lower (1 - c₀)^2 + C_upper (1 + c₀)^2)`
(`BKPsqpinvit.tex`, L995–996)**:
for `0 < C_lower ≤ C_upper` and `c₀ ∈ (0, 1)`, the choice
`ω* = 2 / (C_lower * (1 - c₀)^2 + C_upper * (1 + c₀)^2)` minimizes
`max(|1 - ω C_lower (1 - c₀)^2|, |1 - ω C_upper (1 + c₀)^2|)` over all `ω : ℝ`, achieving the
minimum value `precondC C_lower C_upper c₀`. -/
theorem optimal_precond_step_size {C_lower C_upper c₀ : ℝ}
    (hCl : 0 < C_lower) (hCu : C_lower ≤ C_upper) (hc₀ : c₀ ∈ Set.Ioo 0 1) :
    let a : ℝ := C_lower * (1 - c₀) ^ 2
    let b : ℝ := C_upper * (1 + c₀) ^ 2
    let ω_opt : ℝ := 2 / (a + b)
    max |1 - ω_opt * a| |1 - ω_opt * b| = precondC C_lower C_upper c₀ ∧
      ∀ ω : ℝ, precondC C_lower C_upper c₀ ≤ max |1 - ω * a| |1 - ω * b| := by
  intro a b ω_opt
  have ha : 0 < a := mul_pos hCl (sq_pos_of_pos (sub_pos.mpr hc₀.2))
  have hab : a ≤ b := by
    have hsq : (1 - c₀) ^ 2 ≤ (1 + c₀) ^ 2 := by nlinarith [hc₀.1, hc₀.2]
    exact (mul_le_mul_of_nonneg_left hsq hCl.le).trans
      (mul_le_mul_of_nonneg_right hCu (sq_nonneg _))
  have haux := optimal_precond_step_size_aux ha hab
  have heq : (b - a) / (a + b) = precondC C_lower C_upper c₀ := by
    rw [precondC_def]; dsimp [a, b]; congr 1; ring
  rwa [heq] at haux

/-- **Corollary `cor:lrprecond` — Spectral Equivalence (`BKPsqpinvit.tex`, L954–968,
`specequivA`)**:
if `0 < t_min ≤ t_max`, `c₀ ∈ (0, 1)`, `0 < C_lower ≤ C_upper`, the diagonal entries of
`D = diagOneParticleOp d` on the `N`-particle sector lie in `[t_min, t_max]`, and
`D^{-1/2} H_γ D^{-1/2}` satisfies `eq:lowerupper` on `fockSectorSubmodule K N`, then
`A = S H_γ S` satisfies `(1 - c) ⟪x, x⟫ ≤ ⟪A x, x⟫ ≤ (1 + c) ⟪x, x⟫` for all
`x ∈ fockSectorSubmodule K N` with `c = precondC C_lower C_upper c₀ ∈ (0, 1)`. -/
theorem lrprecond_spectral_equiv {K N : ℕ} {d : Fin K → ℝ}
    {H_γ : Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ}
    {t_min t_max C_lower C_upper c₀ : ℝ}
    (ht_min : 0 < t_min) (ht_le : t_min ≤ t_max) (hc₀ : c₀ ∈ Set.Ioo 0 1)
    (hCl : 0 < C_lower) (hCu : C_lower ≤ C_upper)
    (hspecD : ∀ α : Fin K → Fin 2, occCount α = N →
      (∑ i : Fin K, d i * ((α i).1 : ℝ)) ∈ Set.Icc t_min t_max)
    (hHLU : ∀ x ∈ fockSectorSubmodule K N,
      C_lower * ⟪x, x⟫_ℝ ≤
        ⟪(diagOneParticleInvSqrtOp d * H_γ * diagOneParticleInvSqrtOp d).toEuclideanLin x, x⟫_ℝ ∧
      ⟪(diagOneParticleInvSqrtOp d * H_γ * diagOneParticleInvSqrtOp d).toEuclideanLin x, x⟫_ℝ ≤
        C_upper * ⟪x, x⟫_ℝ)
    {x : EuclideanSpace ℝ (Fin K → Fin 2)} (hx : x ∈ fockSectorSubmodule K N) :
    let S := sqPrecondOp d t_min t_max C_lower C_upper c₀
    let c := precondC C_lower C_upper c₀
    (1 - c) * ⟪x, x⟫_ℝ ≤ ⟪(S * H_γ * S).toEuclideanLin x, x⟫_ℝ ∧
      ⟪(S * H_γ * S).toEuclideanLin x, x⟫_ℝ ≤ (1 + c) * ⟪x, x⟫_ℝ := by
  intro S c
  set D_sqrt : Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ :=
    Matrix.diagonal (fun α ↦ Real.sqrt (∑ i : Fin K, d i * ((α i).1 : ℝ)))
  set D_inv : Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ := diagOneParticleInvSqrtOp d
  set S_tilde := NumericalAnalysis.matrixInvSqrtExpSum
    (NumericalAnalysis.invSqrtStepSize c₀)
    (NumericalAnalysis.invSqrtLowerIdx c₀ (t_max / t_min))
    (NumericalAnalysis.invSqrtUpperIdx c₀)
    (t_min⁻¹ • diagOneParticleOp d)
  set S₀ := (1 / Real.sqrt t_min) • S_tilde
  have hS_symm : S.IsHermitian := isHermitian_sqPrecondOp d t_min t_max C_lower C_upper c₀
  have hDinv_symm : D_inv.IsHermitian := isHermitian_diagOneParticleInvSqrtOp d
  have hDsqrt_maps : ∀ w ∈ fockSectorSubmodule K N,
      D_sqrt.toEuclideanLin w ∈ fockSectorSubmodule K N := fun w hw ↦ by
    refine mapsTo_fockSectorSubmodule_of_commute (commute_particleNumOp_of_occCount_eq ?_) hw
    intro α β hne; by_contra hocc
    exact hne (Matrix.diagonal_apply_ne _ fun h ↦ hocc (congrArg occCount h))
  have hS₀_maps : ∀ w ∈ fockSectorSubmodule K N, S₀.toEuclideanLin w ∈ fockSectorSubmodule K N := by
    intro w hw
    have hα0_pos := precondAlpha0_pos ht_min hCl hCu hc₀
    have hS_eq : S₀ = ((1 / Real.sqrt t_min) * (precondAlpha0 t_min C_lower C_upper c₀)⁻¹) • S := by
      simp only [S, S₀, S_tilde, sqPrecondOp_def, smul_smul, mul_assoc,
        inv_mul_cancel₀ hα0_pos.ne', mul_one]
    rw [hS_eq, map_smul, LinearMap.smul_apply]
    exact (fockSectorSubmodule K N).smul_mem _
      (sqPrecondOp_mapsTo_sector d t_min t_max C_lower C_upper c₀ hw)
  set y : EuclideanSpace ℝ (Fin K → Fin 2) := D_sqrt.toEuclideanLin (S₀.toEuclideanLin x)
  have hy_mem : y ∈ fockSectorSubmodule K N := hDsqrt_maps _ (hS₀_maps x hx)
  have hDinv_y : D_inv.toEuclideanLin y = S₀.toEuclideanLin x := by
    dsimp [y, D_inv, D_sqrt, diagOneParticleInvSqrtOp]
    rw [← toEuclideanLin_mul_apply, Matrix.diagonal_mul_diagonal]
    ext α
    change ((Matrix.diagonal fun β ↦
      (Real.sqrt (∑ i : Fin K, d i * ((β i).1 : ℝ)))⁻¹ *
        Real.sqrt (∑ i : Fin K, d i * ((β i).1 : ℝ))) *ᵥ (S₀.toEuclideanLin x).ofLp) α =
      (S₀.toEuclideanLin x).ofLp α
    rw [Matrix.mulVec_diagonal]
    by_cases hα : occCount α = N
    · have hp : 0 < ∑ i : Fin K, d i * ((α i).1 : ℝ) := ht_min.trans_le (hspecD α hα).1
      rw [inv_mul_cancel₀ (Real.sqrt_pos.mpr hp).ne', one_mul]
    · have h0 := (TensorTrain.inQuantumSector_iff.mp
          ((mem_fockSectorSubmodule_iff K N (S₀.toEuclideanLin x)).mp (hS₀_maps x hx))) α
          (by rwa [← occCount_eq_sum_fermionWeight])
      rw [h0, mul_zero]
  have hT : 1 ≤ t_max / t_min := (one_le_div ht_min).mpr ht_le
  have hy_bounds :
      (1 - c₀) ^ 2 * ⟪x, x⟫_ℝ ≤ ⟪y, y⟫_ℝ ∧ ⟪y, y⟫_ℝ ≤ (1 + c₀) ^ 2 * ⟪x, x⟫_ℝ := by
    have hS₀_diag : S₀ = Matrix.diagonal (fun α ↦
        (1 / Real.sqrt t_min) * NumericalAnalysis.invSqrtExpSum
          (NumericalAnalysis.invSqrtStepSize c₀)
          (NumericalAnalysis.invSqrtLowerIdx c₀ (t_max / t_min))
          (NumericalAnalysis.invSqrtUpperIdx c₀)
          (t_min⁻¹ * ∑ i : Fin K, d i * ((α i).1 : ℝ))) := by
      have hsmul : t_min⁻¹ • diagOneParticleOp d =
          Matrix.diagonal (fun α ↦ t_min⁻¹ * ∑ i : Fin K, d i * ((α i).1 : ℝ)) := by
        rw [diagOneParticleOp_eq_diagonal]; ext α β; by_cases h : α = β <;> simp [h]
      simp only [S₀, S_tilde, hsmul, NumericalAnalysis.matrixInvSqrtExpSum_diagonal]
      ext α β; by_cases h : α = β <;> simp [h]
    have hy_coord : ∀ α : Fin K → Fin 2,
        y.ofLp α = (Real.sqrt (∑ i : Fin K, d i * ((α i).1 : ℝ)) * (1 / Real.sqrt t_min) *
          NumericalAnalysis.invSqrtExpSum
            (NumericalAnalysis.invSqrtStepSize c₀)
            (NumericalAnalysis.invSqrtLowerIdx c₀ (t_max / t_min))
            (NumericalAnalysis.invSqrtUpperIdx c₀)
            (t_min⁻¹ * ∑ i : Fin K, d i * ((α i).1 : ℝ))) * x.ofLp α := fun α ↦ by
      have hy' : y = (D_sqrt * S₀).toEuclideanLin x := (toEuclideanLin_mul_apply D_sqrt S₀ x).symm
      rw [hy', hS₀_diag, Matrix.diagonal_mul_diagonal]
      change ((Matrix.diagonal _) *ᵥ x.ofLp) α = _
      rw [Matrix.mulVec_diagonal]; ring
    have hentry : ∀ α : Fin K → Fin 2,
        (1 - c₀) ^ 2 * (x.ofLp α) ^ 2 ≤ (y.ofLp α) ^ 2 ∧
          (y.ofLp α) ^ 2 ≤ (1 + c₀) ^ 2 * (x.ofLp α) ^ 2 := fun α ↦ by
      by_cases hα : occCount α = N
      · have hDα := hspecD α hα
        set tα := t_min⁻¹ * ∑ i : Fin K, d i * ((α i).1 : ℝ)
        have htα_mem : tα ∈ Set.Icc 1 (t_max / t_min) := by
          refine ⟨?_, ?_⟩
          · rw [show (1 : ℝ) = t_min⁻¹ * t_min from (inv_mul_cancel₀ ht_min.ne').symm]
            exact mul_le_mul_of_nonneg_left hDα.1 (inv_pos.mpr ht_min).le
          · rw [div_eq_inv_mul]
            exact mul_le_mul_of_nonneg_left hDα.2 (inv_pos.mpr ht_min).le
        have hsq := NumericalAnalysis.invSqrtExpSum_sq_mul_bounds hc₀ hT htα_mem
        have hcoeff : (Real.sqrt (∑ i : Fin K, d i * ((α i).1 : ℝ)) * (1 / Real.sqrt t_min) *
            NumericalAnalysis.invSqrtExpSum
              (NumericalAnalysis.invSqrtStepSize c₀)
              (NumericalAnalysis.invSqrtLowerIdx c₀ (t_max / t_min))
              (NumericalAnalysis.invSqrtUpperIdx c₀) tα) ^ 2 =
            NumericalAnalysis.invSqrtExpSum
              (NumericalAnalysis.invSqrtStepSize c₀)
              (NumericalAnalysis.invSqrtLowerIdx c₀ (t_max / t_min))
              (NumericalAnalysis.invSqrtUpperIdx c₀) tα ^ 2 * tα := by
          have hposD : 0 ≤ ∑ i : Fin K, d i * ((α i).1 : ℝ) := (ht_min.trans_le hDα.1).le
          rw [mul_pow, mul_pow, Real.sq_sqrt hposD, one_div, inv_pow, Real.sq_sqrt ht_min.le]
          dsimp [tα]; ring
        rw [hy_coord α, mul_pow, hcoeff]
        exact ⟨mul_le_mul_of_nonneg_right hsq.1 (sq_nonneg _),
          mul_le_mul_of_nonneg_right hsq.2 (sq_nonneg _)⟩
      · have hx0 := (TensorTrain.inQuantumSector_iff.mp
            ((mem_fockSectorSubmodule_iff K N x).mp hx)) α
            (by rwa [← occCount_eq_sum_fermionWeight])
        rw [hy_coord α, hx0]; simp
    rw [inner_self_eq_sum_ofLp_sq y, inner_self_eq_sum_ofLp_sq x, Finset.mul_sum, Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun α _ ↦ (hentry α).1, Finset.sum_le_sum fun α _ ↦ (hentry α).2⟩
  have hS₀_symm : S₀.IsHermitian := by
    have hα0_pos := precondAlpha0_pos ht_min hCl hCu hc₀
    have hS_eq : S₀ = ((1 / Real.sqrt t_min) * (precondAlpha0 t_min C_lower C_upper c₀)⁻¹) • S := by
      simp only [S, S₀, S_tilde, sqPrecondOp_def, smul_smul, mul_assoc,
        inv_mul_cancel₀ hα0_pos.ne', mul_one]
    rw [hS_eq, Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hS_symm.eq]
  have hS₀_inner :
      ⟪(S₀ * H_γ * S₀).toEuclideanLin x, x⟫_ℝ =
        ⟪(D_inv * H_γ * D_inv).toEuclideanLin y, y⟫_ℝ := by
    rw [inner_toEuclideanLin_conj_self hS₀_symm H_γ x x,
      inner_toEuclideanLin_conj_self hDinv_symm H_γ y y, hDinv_y]
  have hHLU_y := hHLU y hy_mem
  set a : ℝ := C_lower * (1 - c₀) ^ 2
  set b : ℝ := C_upper * (1 + c₀) ^ 2
  have hS₀_bounds :
      a * ⟪x, x⟫_ℝ ≤ ⟪(S₀ * H_γ * S₀).toEuclideanLin x, x⟫_ℝ ∧
        ⟪(S₀ * H_γ * S₀).toEuclideanLin x, x⟫_ℝ ≤ b * ⟪x, x⟫_ℝ := by
    rw [hS₀_inner]
    exact ⟨by nlinarith [hHLU_y.1, hy_bounds.1, hCl],
      by nlinarith [hHLU_y.2, hy_bounds.2, hCl.trans_le hCu]⟩
  have ha_pos : 0 < a := mul_pos hCl (sq_pos_of_pos (sub_pos.mpr hc₀.2))
  have hb_pos : 0 < b := mul_pos (hCl.trans_le hCu) (sq_pos_of_pos (by linarith [hc₀.1]))
  have hab_pos : 0 < a + b := by linarith
  have hba_pos : 0 < b + a := by linarith
  set ω : ℝ := 2 / (a + b)
  have hω_pos : 0 < ω := div_pos (by norm_num) hab_pos
  have hscale : S * H_γ * S = ω • (S₀ * H_γ * S₀) := by
    have hα_sq : precondAlpha0 t_min C_lower C_upper c₀ ^ 2 = ω / t_min := by
      have hden_nn : 0 ≤ t_min * (a + b) := mul_nonneg ht_min.le hab_pos.le
      rw [precondAlpha0_def, Real.sq_sqrt (div_nonneg (by norm_num) hden_nn)]
      dsimp [ω, a, b]; field_simp [ht_min.ne', hab_pos.ne']
    have hsqrt_sq : (1 / Real.sqrt t_min) ^ 2 = t_min⁻¹ := by
      rw [one_div, inv_pow, Real.sq_sqrt ht_min.le]
    have hcoeff : precondAlpha0 t_min C_lower C_upper c₀ * precondAlpha0 t_min C_lower C_upper c₀ =
        ω * ((1 / Real.sqrt t_min) * (1 / Real.sqrt t_min)) := by
      rw [← sq, ← sq, hα_sq, hsqrt_sq, div_eq_mul_inv]
    simp only [S, S₀, S_tilde, sqPrecondOp_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcoeff]
  have hinner_S : ⟪(S * H_γ * S).toEuclideanLin x, x⟫_ℝ =
      ω * ⟪(S₀ * H_γ * S₀).toEuclideanLin x, x⟫_ℝ := by
    rw [hscale, map_smul, LinearMap.smul_apply, real_inner_smul_left]
  have h1sub : 1 - c = ω * a := by
    have hc_eq : c = (b - a) / (b + a) := precondC_def C_lower C_upper c₀
    rw [hc_eq]; dsimp [ω]; field_simp [hab_pos.ne', hba_pos.ne']; ring
  have h1add : 1 + c = ω * b := by
    have hc_eq : c = (b - a) / (b + a) := precondC_def C_lower C_upper c₀
    rw [hc_eq]; dsimp [ω]; field_simp [hab_pos.ne', hba_pos.ne']; ring
  rw [hinner_S, h1sub, h1add]
  refine ⟨?_, ?_⟩
  · calc ω * a * ⟪x, x⟫_ℝ = ω * (a * ⟪x, x⟫_ℝ) := mul_assoc ω a _
      _ ≤ ω * ⟪(S₀ * H_γ * S₀).toEuclideanLin x, x⟫_ℝ :=
        mul_le_mul_of_nonneg_left hS₀_bounds.1 hω_pos.le
  · calc ω * ⟪(S₀ * H_γ * S₀).toEuclideanLin x, x⟫_ℝ ≤ ω * (b * ⟪x, x⟫_ℝ) :=
        mul_le_mul_of_nonneg_left hS₀_bounds.2 hω_pos.le
      _ = ω * b * ⟪x, x⟫_ℝ := (mul_assoc ω b _).symm

/-- **Corollary `cor:lrprecond` — Euclidean Contraction Bound (`rhockappa`, L971)**:
under the hypotheses of `lrprecond_spectral_equiv` plus symmetry and sector-invariance of `H_γ`,
`‖x - (S H_γ S) x‖ ≤ c * ‖x‖` for every `x ∈ fockSectorSubmodule K N`. -/
theorem lrprecond_norm_sub_le {K N : ℕ} {d : Fin K → ℝ}
    {H_γ : Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ}
    {t_min t_max C_lower C_upper c₀ : ℝ}
    (ht_min : 0 < t_min) (ht_le : t_min ≤ t_max) (hc₀ : c₀ ∈ Set.Ioo 0 1)
    (hCl : 0 < C_lower) (hCu : C_lower ≤ C_upper)
    (hH_symm : H_γ.IsHermitian)
    (hH_maps : ∀ x ∈ fockSectorSubmodule K N, H_γ.toEuclideanLin x ∈ fockSectorSubmodule K N)
    (hspecD : ∀ α : Fin K → Fin 2, occCount α = N →
      (∑ i : Fin K, d i * ((α i).1 : ℝ)) ∈ Set.Icc t_min t_max)
    (hHLU : ∀ x ∈ fockSectorSubmodule K N,
      C_lower * ⟪x, x⟫_ℝ ≤
        ⟪(diagOneParticleInvSqrtOp d * H_γ * diagOneParticleInvSqrtOp d).toEuclideanLin x, x⟫_ℝ ∧
      ⟪(diagOneParticleInvSqrtOp d * H_γ * diagOneParticleInvSqrtOp d).toEuclideanLin x, x⟫_ℝ ≤
        C_upper * ⟪x, x⟫_ℝ)
    {x : EuclideanSpace ℝ (Fin K → Fin 2)} (hx : x ∈ fockSectorSubmodule K N) :
    let S := sqPrecondOp d t_min t_max C_lower C_upper c₀
    let c := precondC C_lower C_upper c₀
    ‖x - (S * H_γ * S).toEuclideanLin x‖ ≤ c * ‖x‖ := by
  intro S c
  let T : EuclideanSpace ℝ (Fin K → Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin K → Fin 2) :=
    LinearMap.id - (S * H_γ * S).toEuclideanLin
  have hS_symm : S.IsHermitian := isHermitian_sqPrecondOp d t_min t_max C_lower C_upper c₀
  have hA_symm : (S * H_γ * S).IsHermitian := isHermitian_conj_real hS_symm hH_symm
  have hTsym : ∀ u ∈ fockSectorSubmodule K N, ∀ v ∈ fockSectorSubmodule K N,
      ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ := fun u _ v _ ↦ by
    simp only [T, LinearMap.sub_apply, LinearMap.id_apply, inner_sub_left, inner_sub_right]
    rw [inner_toEuclideanLin_symm hA_symm u v]
  have hTmaps : ∀ u ∈ fockSectorSubmodule K N, T u ∈ fockSectorSubmodule K N := fun u hu ↦ by
    simp only [T, LinearMap.sub_apply, LinearMap.id_apply]
    refine (fockSectorSubmodule K N).sub_mem hu ?_
    rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
    exact sqPrecondOp_mapsTo_sector d t_min t_max C_lower C_upper c₀
      (hH_maps _ (sqPrecondOp_mapsTo_sector d t_min t_max C_lower C_upper c₀ hu))
  have hc_pos : 0 ≤ c := (precondC_mem_Ioo hCl hCu hc₀).1.le
  have hTbound : ∀ u ∈ fockSectorSubmodule K N,
      -c * ⟪u, u⟫_ℝ ≤ ⟪T u, u⟫_ℝ ∧ ⟪T u, u⟫_ℝ ≤ c * ⟪u, u⟫_ℝ := fun u hu ↦ by
    have hb := lrprecond_spectral_equiv ht_min ht_le hc₀ hCl hCu hspecD hHLU hu
    simp only [T, LinearMap.sub_apply, LinearMap.id_apply, inner_sub_left]
    exact ⟨by linarith [hb.2], by linarith [hb.1]⟩
  simpa only [T, LinearMap.sub_apply, LinearMap.id_apply] using
    norm_apply_le_of_symmetric_mapsTo hTsym hTmaps hc_pos hTbound hx

/-- **Corollary `cor:lrprecond` — Operator-Norm Form (`rhockappa`, L971)**:
the operator norm of the restriction of `I - S H_γ S` to `fockSectorSubmodule K N` is at most
`c = precondC C_lower C_upper c₀`. -/
theorem lrprecond_opNorm_sub_le {K N : ℕ} {d : Fin K → ℝ}
    {H_γ : Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ}
    {t_min t_max C_lower C_upper c₀ : ℝ}
    (ht_min : 0 < t_min) (ht_le : t_min ≤ t_max) (hc₀ : c₀ ∈ Set.Ioo 0 1)
    (hCl : 0 < C_lower) (hCu : C_lower ≤ C_upper)
    (hH_symm : H_γ.IsHermitian)
    (hH_maps : ∀ x ∈ fockSectorSubmodule K N, H_γ.toEuclideanLin x ∈ fockSectorSubmodule K N)
    (hspecD : ∀ α : Fin K → Fin 2, occCount α = N →
      (∑ i : Fin K, d i * ((α i).1 : ℝ)) ∈ Set.Icc t_min t_max)
    (hHLU : ∀ x ∈ fockSectorSubmodule K N,
      C_lower * ⟪x, x⟫_ℝ ≤
        ⟪(diagOneParticleInvSqrtOp d * H_γ * diagOneParticleInvSqrtOp d).toEuclideanLin x, x⟫_ℝ ∧
      ⟪(diagOneParticleInvSqrtOp d * H_γ * diagOneParticleInvSqrtOp d).toEuclideanLin x, x⟫_ℝ ≤
        C_upper * ⟪x, x⟫_ℝ) :
    let S := sqPrecondOp d t_min t_max C_lower C_upper c₀
    let c := precondC C_lower C_upper c₀
    let T_sec : fockSectorSubmodule K N →L[ℝ] fockSectorSubmodule K N :=
      LinearMap.toContinuousLinearMap
        { toFun := fun x ↦ ⟨x.1 - (S * H_γ * S).toEuclideanLin x.1,
            (fockSectorSubmodule K N).sub_mem x.2
              (by rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
                  exact sqPrecondOp_mapsTo_sector d t_min t_max C_lower C_upper c₀
                    (hH_maps _
                      (sqPrecondOp_mapsTo_sector d t_min t_max C_lower C_upper c₀ x.2)))⟩
          map_add' := fun x y ↦ Subtype.ext <| by simp [map_add, sub_add_sub_comm]
          map_smul' := fun r x ↦ Subtype.ext <| by simp [map_smul, smul_sub] }
    ‖T_sec‖ ≤ c := by
  intro S c T_sec
  refine ContinuousLinearMap.opNorm_le_bound T_sec (precondC_mem_Ioo hCl hCu hc₀).1.le fun x ↦ ?_
  simpa [T_sec] using
    lrprecond_norm_sub_le ht_min ht_le hc₀ hCl hCu hH_symm hH_maps hspecD hHLU x.2

end SecondQuantizationPrecond

/-! ### 4. Kronecker Expansion, Exact Rayleigh Quotient, MPS Rank Bound, and Erratum 2 -/

section KroneckerExpansion

/-- Exponential-sum weight `α_m = (h * α₀ / √π) * exp(m h / 2)` (`BKPsqpinvit.tex`, L1012). -/
noncomputable def sqPrecondWeight (t_min C_lower C_upper c₀ : ℝ) (m : ℤ) : ℝ :=
  (NumericalAnalysis.invSqrtStepSize c₀ * precondAlpha0 t_min C_lower C_upper c₀ /
    Real.sqrt Real.pi) * Real.exp ((m : ℝ) * NumericalAnalysis.invSqrtStepSize c₀ / 2)

/-- Definitional expansion of `sqPrecondWeight`. -/
theorem sqPrecondWeight_def (t_min C_lower C_upper c₀ : ℝ) (m : ℤ) :
    sqPrecondWeight t_min C_lower C_upper c₀ m =
      (NumericalAnalysis.invSqrtStepSize c₀ * precondAlpha0 t_min C_lower C_upper c₀ /
        Real.sqrt Real.pi) *
          Real.exp ((m : ℝ) * NumericalAnalysis.invSqrtStepSize c₀ / 2) := by rfl

/-- Positivity of each quadrature weight `α_m > 0`. -/
theorem sqPrecondWeight_pos {t_min C_lower C_upper c₀ : ℝ}
    (ht_min : 0 < t_min) (hCl : 0 < C_lower) (hCu : C_lower ≤ C_upper)
    (hc₀ : c₀ ∈ Set.Ioo 0 1) (m : ℤ) :
    0 < sqPrecondWeight t_min C_lower C_upper c₀ m := by
  rw [sqPrecondWeight_def]
  exact mul_pos
    (div_pos (mul_pos (NumericalAnalysis.invSqrtStepSize_pos hc₀.1)
      (precondAlpha0_pos ht_min hCl hCu hc₀)) (Real.sqrt_pos.mpr Real.pi_pos))
    (Real.exp_pos _)

/-- True exponential decay parameter `β_m = t_min⁻¹ * exp(m h)` (correcting `t_min^{-1/2}` at
`BKPsqpinvit.tex`, L1012). -/
noncomputable def sqPrecondBeta (t_min c₀ : ℝ) (m : ℤ) : ℝ :=
  t_min⁻¹ * Real.exp ((m : ℝ) * NumericalAnalysis.invSqrtStepSize c₀)

/-- Definitional expansion of `sqPrecondBeta`. -/
theorem sqPrecondBeta_def (t_min c₀ : ℝ) (m : ℤ) :
    sqPrecondBeta t_min c₀ m =
      t_min⁻¹ * Real.exp ((m : ℝ) * NumericalAnalysis.invSqrtStepSize c₀) := by rfl

/-- Rank-one Kronecker summand `S_m = α_m • ⨂_{i=1}^K diag(1, exp(-β_m d_i))`
(`BKPsqpinvit.tex`, L790–791 & L1004–1012). -/
noncomputable def sqPrecondTerm {K : ℕ} (d : Fin K → ℝ)
    (t_min C_lower C_upper c₀ : ℝ) (m : ℤ) :
    Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ :=
  sqPrecondWeight t_min C_lower C_upper c₀ m •
    kronProdMatrix (fun i : Fin K ↦
      Matrix.diagonal ![1, Real.exp (-sqPrecondBeta t_min c₀ m * d i)])

/-- Definitional expansion of `sqPrecondTerm`. -/
theorem sqPrecondTerm_def {K : ℕ} (d : Fin K → ℝ)
    (t_min C_lower C_upper c₀ : ℝ) (m : ℤ) :
    sqPrecondTerm d t_min C_lower C_upper c₀ m =
      sqPrecondWeight t_min C_lower C_upper c₀ m •
        kronProdMatrix (fun i : Fin K ↦
          Matrix.diagonal ![1, Real.exp (-sqPrecondBeta t_min c₀ m * d i)]) := by rfl

/-- Explicit diagonal form of each summand `S_m`. -/
theorem sqPrecondTerm_eq_diagonal {K : ℕ} (d : Fin K → ℝ)
    (t_min C_lower C_upper c₀ : ℝ) (m : ℤ) :
    sqPrecondTerm d t_min C_lower C_upper c₀ m =
      Matrix.diagonal (fun α ↦
        sqPrecondWeight t_min C_lower C_upper c₀ m *
          Real.exp (-sqPrecondBeta t_min c₀ m * ∑ i : Fin K, d i * ((α i).1 : ℝ))) := by
  rw [sqPrecondTerm_def, kronProdMatrix_diagonal]
  have hprod : ∀ α : Fin K → Fin 2,
      (∏ i : Fin K, (![(1 : ℝ), Real.exp (-sqPrecondBeta t_min c₀ m * d i)] : Fin 2 → ℝ) (α i)) =
        Real.exp (-sqPrecondBeta t_min c₀ m * ∑ i : Fin K, d i * ((α i).1 : ℝ)) := fun α ↦ by
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hb : α i = 0 ∨ α i = 1 := by omega
    rcases hb with h | h <;> simp [h]
  ext α β
  by_cases h : α = β
  · subst h
    rw [Matrix.smul_apply, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, smul_eq_mul,
      hprod α]
  · simp [h]

/-- Each summand `S_m` is symmetric (`IsHermitian`). -/
theorem isHermitian_sqPrecondTerm {K : ℕ} (d : Fin K → ℝ)
    (t_min C_lower C_upper c₀ : ℝ) (m : ℤ) :
    (sqPrecondTerm d t_min C_lower C_upper c₀ m).IsHermitian := by
  rw [sqPrecondTerm_eq_diagonal]; exact isHermitian_diagonal_real _

/-- Each summand `S_m` preserves every `N`-particle Fock sector (`BKPsqpinvit.tex`, L791). -/
theorem sqPrecondTerm_mapsTo_sector {K N : ℕ} (d : Fin K → ℝ)
    (t_min C_lower C_upper c₀ : ℝ) (m : ℤ)
    {x : EuclideanSpace ℝ (Fin K → Fin 2)} (hx : x ∈ fockSectorSubmodule K N) :
    (sqPrecondTerm d t_min C_lower C_upper c₀ m).toEuclideanLin x ∈
      fockSectorSubmodule K N := by
  refine mapsTo_fockSectorSubmodule_of_commute (commute_particleNumOp_of_occCount_eq ?_) hx
  intro α β hne
  rw [sqPrecondTerm_eq_diagonal] at hne
  by_contra hocc
  exact hne (Matrix.diagonal_apply_ne _ fun h ↦ hocc (congrArg occCount h))

/-- Each summand `S_m` is symmetric positive definite (`BKPsqpinvit.tex`, L791). -/
theorem posDef_sqPrecondTerm {K : ℕ} (d : Fin K → ℝ)
    {t_min C_lower C_upper c₀ : ℝ}
    (ht_min : 0 < t_min) (hCl : 0 < C_lower) (hCu : C_lower ≤ C_upper)
    (hc₀ : c₀ ∈ Set.Ioo 0 1) (m : ℤ) :
    (sqPrecondTerm d t_min C_lower C_upper c₀ m).PosDef := by
  rw [sqPrecondTerm_eq_diagonal, Matrix.posDef_diagonal_iff]
  intro α
  exact mul_pos (sqPrecondWeight_pos ht_min hCl hCu hc₀ m) (Real.exp_pos _)

/-- **Kronecker-product expansion of `S` (`BKPsqpinvit.tex`, L1001–1012, with true `β_m`)**:
`sqPrecondOp d t_min t_max C_lower C_upper c₀ = ∑ m ∈ Icc M⁻ M⁺, sqPrecondTerm ... m`. -/
theorem sqPrecondOp_eq_sum_kronProdMatrix {K : ℕ} (d : Fin K → ℝ)
    (t_min t_max C_lower C_upper c₀ : ℝ) :
    sqPrecondOp d t_min t_max C_lower C_upper c₀ =
      ∑ m ∈ Finset.Icc (NumericalAnalysis.invSqrtLowerIdx c₀ (t_max / t_min))
          (NumericalAnalysis.invSqrtUpperIdx c₀),
        sqPrecondTerm d t_min C_lower C_upper c₀ m := by
  rw [sqPrecondOp_eq_diagonal]
  simp_rw [sqPrecondTerm_eq_diagonal]
  ext α β
  rw [Matrix.sum_apply, Matrix.diagonal_apply]
  by_cases h : α = β
  · subst h
    rw [ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne), NumericalAnalysis.invSqrtExpSum_def,
      ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Matrix.diagonal_apply_eq, sqPrecondWeight_def, sqPrecondBeta_def]
    have hexp :
        Real.exp (-Real.exp ((m : ℝ) * NumericalAnalysis.invSqrtStepSize c₀) *
            (t_min⁻¹ * ∑ i : Fin K, d i * ((α i).1 : ℝ))) =
          Real.exp (-(t_min⁻¹ * Real.exp ((m : ℝ) * NumericalAnalysis.invSqrtStepSize c₀)) *
            ∑ i : Fin K, d i * ((α i).1 : ℝ)) := by
      congr 1; ring
    rw [hexp]; ring
  · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq h)]
    exact (Finset.sum_eq_zero fun m _ ↦ Matrix.diagonal_apply_ne _ h).symm

/-- **Balanced `α_m^{1/K}` Kronecker factorization (`BKPsqpinvit.tex`, L1014–1017)**:
for `1 ≤ K` and positive parameters, the scalar factor `α_m` distributes evenly across the `K`
modes as `⨂_{i=1}^K diag(α_m^{1/K}, α_m^{1/K} exp(-β_m d_i))`. -/
theorem sqPrecondOp_eq_sum_balanced_kronProd {K : ℕ} (hK : 1 ≤ K) (d : Fin K → ℝ)
    {t_min t_max C_lower C_upper c₀ : ℝ}
    (ht_min : 0 < t_min) (hCl : 0 < C_lower) (hCu : C_lower ≤ C_upper)
    (hc₀ : c₀ ∈ Set.Ioo 0 1) :
    sqPrecondOp d t_min t_max C_lower C_upper c₀ =
      ∑ m ∈ Finset.Icc (NumericalAnalysis.invSqrtLowerIdx c₀ (t_max / t_min))
          (NumericalAnalysis.invSqrtUpperIdx c₀),
        kronProdMatrix (fun i : Fin K ↦
          Matrix.diagonal ![sqPrecondWeight t_min C_lower C_upper c₀ m ^ ((1 : ℝ) / K),
            sqPrecondWeight t_min C_lower C_upper c₀ m ^ ((1 : ℝ) / K) *
              Real.exp (-sqPrecondBeta t_min c₀ m * d i)]) := by
  rw [sqPrecondOp_eq_sum_kronProdMatrix]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [sqPrecondTerm_def]
  have hα_pos : 0 < sqPrecondWeight t_min C_lower C_upper c₀ m :=
    sqPrecondWeight_pos ht_min hCl hCu hc₀ m
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : (sqPrecondWeight t_min C_lower C_upper c₀ m ^ ((1 : ℝ) / K)) ^ K =
      sqPrecondWeight t_min C_lower C_upper c₀ m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hα_pos.le, one_div_mul_cancel hK_ne, Real.rpow_one]
  ext α β
  rw [Matrix.smul_apply, smul_eq_mul, kronProdMatrix_apply, kronProdMatrix_apply]
  have hfac : ∀ i : Fin K,
      (Matrix.diagonal ![sqPrecondWeight t_min C_lower C_upper c₀ m ^ ((1 : ℝ) / K),
          sqPrecondWeight t_min C_lower C_upper c₀ m ^ ((1 : ℝ) / K) *
            Real.exp (-sqPrecondBeta t_min c₀ m * d i)]) (α i) (β i) =
        sqPrecondWeight t_min C_lower C_upper c₀ m ^ ((1 : ℝ) / K) *
          (Matrix.diagonal ![1, Real.exp (-sqPrecondBeta t_min c₀ m * d i)]) (α i) (β i) := by
    intro i
    by_cases hij : α i = β i
    · rw [hij, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
      have hb : β i = 0 ∨ β i = 1 := by omega
      rcases hb with h | h <;> simp [h]
    · simp [Matrix.diagonal_apply_ne _ hij]
  simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    hpow]

/-- **Exact term-by-term Rayleigh quotient formula (`exactrq`, `BKPsqpinvit.tex`, L796–798)**:
for `S = ∑_{m ∈ I} S_m` with symmetric summands `S_m`,
`⟪(S H_γ S) x, x⟫ / ⟪(S * S) x, x⟫ = (∑_{m, m' ∈ I} ⟪H_γ (S_m x), S_{m'} x⟫) /
(∑_{m, m' ∈ I} ⟪S_m x, S_{m'} x⟫)`. -/
theorem exact_rayleigh_sum_formula {K : ℕ} {I : Type*} (s : Finset I)
    (H_γ : Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ)
    (S_term : I → Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ)
    (hSymm : ∀ m ∈ s, (S_term m).IsHermitian)
    (x : EuclideanSpace ℝ (Fin K → Fin 2)) :
    let S := ∑ m ∈ s, S_term m
    ⟪(S * H_γ * S).toEuclideanLin x, x⟫_ℝ / ⟪(S * S).toEuclideanLin x, x⟫_ℝ =
      (∑ m ∈ s, ∑ m' ∈ s,
          ⟪H_γ.toEuclideanLin ((S_term m).toEuclideanLin x), (S_term m').toEuclideanLin x⟫_ℝ) /
        (∑ m ∈ s, ∑ m' ∈ s,
          ⟪(S_term m).toEuclideanLin x, (S_term m').toEuclideanLin x⟫_ℝ) := by
  intro S
  have hS_symm : S.IsHermitian := by
    dsimp [S]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun m hm ↦ (hSymm m hm).eq
  have hSx : S.toEuclideanLin x = ∑ m ∈ s, (S_term m).toEuclideanLin x := by
    dsimp [S]; simp [map_sum, LinearMap.sum_apply]
  have hnum : ⟪(S * H_γ * S).toEuclideanLin x, x⟫_ℝ =
      ∑ m ∈ s, ∑ m' ∈ s,
        ⟪H_γ.toEuclideanLin ((S_term m).toEuclideanLin x), (S_term m').toEuclideanLin x⟫_ℝ := by
    rw [inner_toEuclideanLin_conj_self hS_symm H_γ x x, hSx, map_sum, sum_inner]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [inner_sum]
  have hden : ⟪(S * S).toEuclideanLin x, x⟫_ℝ =
      ∑ m ∈ s, ∑ m' ∈ s,
        ⟪(S_term m).toEuclideanLin x, (S_term m').toEuclideanLin x⟫_ℝ := by
    rw [toEuclideanLin_mul_apply, inner_toEuclideanLin_symm hS_symm, hSx, sum_inner]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [inner_sum]
  rw [hnum, hden]

/-- Applying a diagonal Kronecker-product matrix `⨂_i diag(u_i)` does not increase any interior TT
unfolding rank of a tensor `X`. -/
private lemma ttRankVec_kronProd_diagonal_mulVec_le {K : ℕ} (u : Fin K → Fin 2 → ℝ)
    (X : (Fin K → Fin 2) → ℝ) (k : Fin (K - 1)) :
    TensorTrain.ttRankVec ((kronProdMatrix (fun i ↦ Matrix.diagonal (u i))) *ᵥ X) k ≤
      TensorTrain.ttRankVec X k := by
  rw [TensorTrain.ttRankVec_apply, TensorTrain.ttRankVec_apply]
  have hk : k.1 + 1 ≤ K := by omega
  let DL : Matrix (Fin (k.1 + 1) → Fin 2) (Fin (k.1 + 1) → Fin 2) ℝ :=
    Matrix.diagonal (fun a ↦ ∏ i : Fin (k.1 + 1), u ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ (a i))
  let DR : Matrix (Fin (K - (k.1 + 1)) → Fin 2) (Fin (K - (k.1 + 1)) → Fin 2) ℝ :=
    Matrix.diagonal (fun b ↦ ∏ j : Fin (K - (k.1 + 1)), u ⟨k.1 + 1 + j.1, by omega⟩ (b j))
  have hunf : TensorTrain.unfolding (k.1 + 1) hk
      ((kronProdMatrix (fun i ↦ Matrix.diagonal (u i))) *ᵥ X) =
      DL * TensorTrain.unfolding (k.1 + 1) hk X * DR := by
    ext a b
    rw [TensorTrain.unfolding_apply, kronProdMatrix_diagonal, Matrix.mulVec_diagonal,
      Matrix.mul_diagonal, Matrix.diagonal_mul, TensorTrain.unfolding_apply]
    set α : Fin K → Fin 2 := (TensorTrain.finSplitEquiv K (k.1 + 1) hk).symm (a, b)
    have hsplit : (∏ i : Fin K, u i (α i)) =
        (∏ i : Fin (k.1 + 1), u ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ (a i)) *
          (∏ j : Fin (K - (k.1 + 1)), u ⟨k.1 + 1 + j.1, by omega⟩ (b j)) := by
      let e : Fin (k.1 + 1) ⊕ Fin (K - (k.1 + 1)) ≃ Fin K :=
        finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
      rw [← Fintype.prod_equiv e (fun q ↦ u (e q) (α (e q))) (fun i ↦ u i (α i)) (fun _ ↦ rfl),
        Fintype.prod_sum_type]
      congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        have he : e (Sum.inl i) = ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ := by
          ext; simp [e, finSumFinEquiv_apply_left]
        have hα : α ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ = a i := by
          simp [α, TensorTrain.finSplitEquiv_symm_apply, i.2]
        rw [he, hα]
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        have he : e (Sum.inr j) = ⟨k.1 + 1 + j.1, by omega⟩ := by
          ext; simp [e, finSumFinEquiv_apply_right]
        have hα : α ⟨k.1 + 1 + j.1, by omega⟩ = b j := by
          have hnot : ¬ (k.1 + 1 + j.1 < k.1 + 1) := by omega
          simp [α, TensorTrain.finSplitEquiv_symm_apply, hnot]
        rw [he, hα]
    rw [hsplit]; ring
  rw [hunf]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- **MPS Rank Bound for `sqPrecondOp` (`BKPsqpinvit.tex`, L1018)**:
applying the exponential-sum preconditioner `S` increases every interior TT/MPS unfolding rank of
`X` by at most a factor of `(M⁺ + 1 - M⁻).toNat` (the cardinality of `Finset.Icc M⁻ M⁺`). -/
theorem ttRankVec_sqPrecondOp_mulVec_le {K : ℕ} (d : Fin K → ℝ)
    (t_min t_max C_lower C_upper c₀ : ℝ) (X : (Fin K → Fin 2) → ℝ) (k : Fin (K - 1)) :
    let M_neg := NumericalAnalysis.invSqrtLowerIdx c₀ (t_max / t_min)
    let M_pos := NumericalAnalysis.invSqrtUpperIdx c₀
    TensorTrain.ttRankVec ((sqPrecondOp d t_min t_max C_lower C_upper c₀) *ᵥ X) k ≤
      (M_pos + 1 - M_neg).toNat * TensorTrain.ttRankVec X k := by
  intro M_neg M_pos
  rw [sqPrecondOp_eq_sum_kronProdMatrix]
  have hsum_vec : (∑ m ∈ Finset.Icc M_neg M_pos,
      sqPrecondTerm d t_min C_lower C_upper c₀ m) *ᵥ X =
      ∑ m ∈ Finset.Icc M_neg M_pos, (sqPrecondTerm d t_min C_lower C_upper c₀ m) *ᵥ X := by
    ext α
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul, Finset.sum_apply]
    exact Finset.sum_comm
  rw [hsum_vec]
  have hfinset : ∀ (s : Finset ℤ) (f : ℤ → (Fin K → Fin 2) → ℝ),
      TensorTrain.ttRankVec (∑ m ∈ s, f m) k ≤ ∑ m ∈ s, TensorTrain.ttRankVec (f m) k := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      exact (TensorTrain.ttRankVec_add_le _ _ k).trans (Nat.add_le_add_left ih _)
  have hterm : ∀ m : ℤ,
      TensorTrain.ttRankVec ((sqPrecondTerm d t_min C_lower C_upper c₀ m) *ᵥ X) k ≤
        TensorTrain.ttRankVec X k := fun m ↦ by
    rw [sqPrecondTerm_def, Matrix.smul_mulVec]
    by_cases h0 : sqPrecondWeight t_min C_lower C_upper c₀ m = 0
    · rw [h0, zero_smul, TensorTrain.ttRankVec_zero]; exact Nat.zero_le _
    · rw [TensorTrain.ttRankVec_smul_of_ne_zero h0]
      exact ttRankVec_kronProd_diagonal_mulVec_le _ X k
  calc TensorTrain.ttRankVec (∑ m ∈ Finset.Icc M_neg M_pos,
          sqPrecondTerm d t_min C_lower C_upper c₀ m *ᵥ X) k
      ≤ ∑ m ∈ Finset.Icc M_neg M_pos,
          TensorTrain.ttRankVec (sqPrecondTerm d t_min C_lower C_upper c₀ m *ᵥ X) k :=
        hfinset _ _
    _ ≤ ∑ _m ∈ Finset.Icc M_neg M_pos, TensorTrain.ttRankVec X k :=
        Finset.sum_le_sum fun m _ ↦ hterm m
    _ = (Finset.Icc M_neg M_pos).card * TensorTrain.ttRankVec X k := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = (M_pos + 1 - M_neg).toNat * TensorTrain.ttRankVec X k := by
        rw [Int.card_Icc]

/-- **Maximum MPS Rank Bound for `sqPrecondOp` (`BKPsqpinvit.tex`, L1018)**:
applying `S` increases `TensorTrain.maxTTRank` by at most a factor of `(M⁺ + 1 - M⁻).toNat`. -/
theorem maxTTRank_sqPrecondOp_mulVec_le {K : ℕ} (d : Fin K → ℝ)
    (t_min t_max C_lower C_upper c₀ : ℝ) (X : (Fin K → Fin 2) → ℝ) :
    let M_neg := NumericalAnalysis.invSqrtLowerIdx c₀ (t_max / t_min)
    let M_pos := NumericalAnalysis.invSqrtUpperIdx c₀
    TensorTrain.maxTTRank ((sqPrecondOp d t_min t_max C_lower C_upper c₀) *ᵥ X) ≤
      (M_pos + 1 - M_neg).toNat * TensorTrain.maxTTRank X := by
  intro M_neg M_pos
  rw [TensorTrain.maxTTRank_le_iff]
  intro k
  exact (ttRankVec_sqPrecondOp_mulVec_le d t_min t_max C_lower C_upper c₀ X k).trans
    (Nat.mul_le_mul_left _ (TensorTrain.ttRankVec_le_maxTTRank X k))

/-- **Counterexample for Section 3.3 Erratum 2 (`BKPsqpinvit.tex`, L1012)**:
setting `β_m^{\mathrm{paper}} = t_{\min}^{-1/2} e^{mh}` instead of the true
`β_m = t_{\min}^{-1} e^{mh}` produces a strictly smaller matrix entry whenever `t_min > 1` and
`d > 0`; concretely for `K = 1`, `d = ![4]`, `t_min = 4`, `t_max = 4`, `C_lower = 1`,
`C_upper = 1`, `c₀ = 1/2`, the `![1], ![1]` diagonal entry of the `t_min^{-1/2}` sum strictly
disagrees with `sqPrecondOp`. -/
theorem erratum_beta_m_exponent_false :
    let d : Fin 1 → ℝ := ![4]
    let t_min : ℝ := 4
    let t_max : ℝ := 4
    let C_lower : ℝ := 1
    let C_upper : ℝ := 1
    let c₀ : ℝ := 1 / 2
    let M_neg := NumericalAnalysis.invSqrtLowerIdx c₀ (t_max / t_min)
    let M_pos := NumericalAnalysis.invSqrtUpperIdx c₀
    let paperSum : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℝ :=
      ∑ m ∈ Finset.Icc M_neg M_pos,
        sqPrecondWeight t_min C_lower C_upper c₀ m •
          kronProdMatrix (fun i : Fin 1 ↦
            Matrix.diagonal ![1, Real.exp (-((Real.sqrt t_min)⁻¹ *
              Real.exp ((m : ℝ) * NumericalAnalysis.invSqrtStepSize c₀)) * d i)])
    paperSum ≠ sqPrecondOp d t_min t_max C_lower C_upper c₀ := by
  intro d t_min t_max C_lower C_upper c₀ M_neg M_pos paperSum heq
  have hc₀ : c₀ ∈ Set.Ioo (0 : ℝ) 1 := by dsimp [c₀]; norm_num
  have hT : (1 : ℝ) ≤ t_max / t_min := by dsimp [t_min, t_max]; norm_num
  have hM : M_neg ≤ M_pos := NumericalAnalysis.invSqrtLowerIdx_le_invSqrtUpperIdx hc₀ hT
  have hne : (Finset.Icc M_neg M_pos).Nonempty := Finset.nonempty_Icc.mpr hM
  have hα := congrArg (fun M : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℝ ↦ M ![1] ![1]) heq
  rw [sqPrecondOp_eq_sum_kronProdMatrix] at hα
  dsimp only [paperSum] at hα
  rw [Matrix.sum_apply, Matrix.sum_apply] at hα
  have hlt :
      (∑ m ∈ Finset.Icc M_neg M_pos,
        (sqPrecondWeight t_min C_lower C_upper c₀ m •
          kronProdMatrix (fun i : Fin 1 ↦
            Matrix.diagonal ![1, Real.exp (-((Real.sqrt t_min)⁻¹ *
              Real.exp ((m : ℝ) * NumericalAnalysis.invSqrtStepSize c₀)) * d i)])) ![1] ![1]) <
      (∑ m ∈ Finset.Icc M_neg M_pos,
        (sqPrecondTerm d t_min C_lower C_upper c₀ m) ![1] ![1]) := by
    refine Finset.sum_lt_sum_of_nonempty hne fun m _ ↦ ?_
    rw [sqPrecondTerm_def, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      kronProdMatrix_apply, kronProdMatrix_apply, Fin.prod_univ_one, Fin.prod_univ_one]
    have h1 : (![1] : Fin 1 → Fin 2) 0 = 1 := rfl
    rw [h1, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    have hw : 0 < sqPrecondWeight t_min C_lower C_upper c₀ m :=
      sqPrecondWeight_pos (by dsimp [t_min]; norm_num) (by dsimp [C_lower]; norm_num)
        (by dsimp [C_lower, C_upper]; norm_num) hc₀ m
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hw
    have hd0 : d 0 = 4 := rfl
    have hsqrt4 : Real.sqrt t_min = 2 := by
      dsimp [t_min]
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [sqPrecondBeta_def, hd0, hsqrt4]
    have hexp_pos : 0 < Real.exp ((m : ℝ) * NumericalAnalysis.invSqrtStepSize c₀) :=
      Real.exp_pos _
    dsimp [t_min]; linarith
  exact hlt.ne hα

end KroneckerExpansion

end Papers.arxiv_2604_16118
