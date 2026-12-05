module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehdi Makhdomi, Davod Khojasteh Salkuyeh,
   "A variant of the block preconditioner for indefinite complex symmetric linear systems",
   arXiv:2608.29985, https://arxiv.org/abs/2608.29985. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_29985/README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import Papers.arxiv_2608_29985.Defs

/-!
# Two-Dimensional Dirichlet Laplacian and Helmholtz Test Operators

This module formalizes the two-dimensional five-point centered-difference negative Dirichlet
Laplacian on `[0, 1]²`, its orthonormal two-dimensional Discrete Sine Transform Type I (DST-I)
spectral theory, and the Helmholtz-type indefinite complex symmetric test problem from Mehdi
Makhdomi and Davod Khojasteh Salkuyeh, *A variant of the block preconditioner for indefinite
complex symmetric linear systems* (`arXiv:2608.29985v1`, https://arxiv.org/abs/2608.29985), under
standard Lean axioms.

## Main declarations

- **2D Dirichlet Laplacian and DST-I diagonalization**: `fdMeshStep`, `dirichletLaplacian2D`,
  `dstTwoMatrix`, `smul_dirichletLaplacian2D_eq_dstTwoMatrix_mul_diagonal`,
  `posDef_dirichletLaplacian2D`, `strictMono_poissonTridiagEig`,
  `two_sub_two_cos_le_poissonTridiagEig`, `poissonTridiagEig_le_two_sub_two_cos`.
- **Helmholtz test operators**: `helmholtzRawW`, `helmholtzRawT`, `helmholtzTestW`,
  `helmholtzTestT`, `posDef_helmholtzTestT`, `minEigenvalue_helmholtzTestW`,
  `maxEigenvalue_helmholtzTestW`, `spectrum_helmholtzTestW_subset_Icc`,
  `minEigenvalue_helmholtzTestT`, `maxEigenvalue_helmholtzTestT`,
  `spectrum_helmholtzTestT_subset_Icc`, `helmholtzTestW_indefinite_iff`,
  `isSymmIndefinite_helmholtzTestW_iff`.

## Source correspondence

Corresponds to `VBP.tex`, Section 5, Example 1
(`\label{EX1}`, lines 830--860): Equation `\label{KW}` (line 833), Kronecker sum (line 837),
`h²`-scaled matrices (lines 843--844), eigenvalue enclosures (lines 849, 853), and indefiniteness
frequency criterion (line 858).

## Formalization Notes

None.
-/

public section

open scoped Kronecker

namespace Papers.arxiv_2608_29985

open Matrix

/-! ### 1. Two-dimensional five-point Dirichlet Laplacian and 2D DST-I diagonalization -/

section DirichletLaplacian2D

/-- Uniform interior finite-difference mesh step `h = 1 / (m + 1)` on `[0, 1]` with `m` interior
grid nodes per coordinate direction. -/
noncomputable def fdMeshStep (m : ℕ) : ℝ :=
  1 / ((m : ℝ) + 1)

/-- Definitional unfolding of `fdMeshStep`. -/
theorem fdMeshStep_def (m : ℕ) : fdMeshStep m = 1 / ((m : ℝ) + 1) := by
  rfl

/-- `fdMeshStep m` is strictly positive for every `m : ℕ`. -/
theorem fdMeshStep_pos (m : ℕ) : 0 < fdMeshStep m := by
  rw [fdMeshStep_def]
  positivity

/-- `fdMeshStep m` is nonzero for every `m : ℕ`. -/
theorem fdMeshStep_ne_zero (m : ℕ) : fdMeshStep m ≠ 0 :=
  (fdMeshStep_pos m).ne'

/-- Squared mesh-step identity `(fdMeshStep m) ^ 2 = 1 / (m + 1) ^ 2`. -/
theorem fdMeshStep_sq_eq (m : ℕ) : (fdMeshStep m) ^ 2 = 1 / ((m : ℝ) + 1) ^ 2 := by
  rw [fdMeshStep_def, div_pow, one_pow]

/-- Scaling `dirichletLaplacian1D m (fdMeshStep m)` by `(fdMeshStep m) ^ 2` recovers the unscaled
tridiagonal stencil `poissonTridiag m`. -/
theorem fdMeshStep_sq_smul_dirichletLaplacian1D (m : ℕ) :
    (fdMeshStep m) ^ 2 • dirichletLaplacian1D m (fdMeshStep m) = poissonTridiag m := by
  rw [dirichletLaplacian1D_def, smul_smul,
    mul_one_div_cancel (pow_ne_zero 2 (fdMeshStep_ne_zero m)), one_smul]

/-- Five-point centered-difference negative Dirichlet Laplacian on `[0, 1]²` with `m × m` interior
grid nodes and mesh width `fdMeshStep m = 1 / (m + 1)`, defined as the Kronecker sum of the 1D
Dirichlet Laplacian with itself. -/
noncomputable def dirichletLaplacian2D (m : ℕ) :
    Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  kroneckerSum (dirichletLaplacian1D m (fdMeshStep m)) (dirichletLaplacian1D m (fdMeshStep m))

/-- Definitional unfolding of `dirichletLaplacian2D`. -/
theorem dirichletLaplacian2D_def (m : ℕ) :
    dirichletLaplacian2D m =
      kroneckerSum (dirichletLaplacian1D m (fdMeshStep m))
        (dirichletLaplacian1D m (fdMeshStep m)) := by
  rfl

@[simp, grind =]
theorem dirichletLaplacian2D_apply (m : ℕ) (ij kl : Fin m × Fin m) :
    dirichletLaplacian2D m ij kl =
      (if ij.2 = kl.2 then dirichletLaplacian1D m (fdMeshStep m) ij.1 kl.1 else 0) +
        (if ij.1 = kl.1 then dirichletLaplacian1D m (fdMeshStep m) ij.2 kl.2 else 0) := by
  rw [dirichletLaplacian2D_def, kroneckerSum_apply]

/-- Tensor-product decomposition `K = 1 ⊗ₖ V_m + V_m ⊗ₖ 1` of `dirichletLaplacian2D`. -/
theorem dirichletLaplacian2D_eq_one_kronecker_add (m : ℕ) :
    dirichletLaplacian2D m =
      1 ⊗ₖ dirichletLaplacian1D m (fdMeshStep m) +
        dirichletLaplacian1D m (fdMeshStep m) ⊗ₖ 1 := by
  rw [dirichletLaplacian2D_def, kroneckerSum_def, add_comm]

/-- Orthonormal two-dimensional Discrete Sine Transform Type I (DST-I) matrix `Q_m ⊗ₖ Q_m` on
`Fin m × Fin m`. -/
noncomputable def dstTwoMatrix (m : ℕ) : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  dstOneMatrix m ⊗ₖ dstOneMatrix m

/-- Definitional unfolding of `dstTwoMatrix`. -/
theorem dstTwoMatrix_def (m : ℕ) : dstTwoMatrix m = dstOneMatrix m ⊗ₖ dstOneMatrix m := by
  rfl

@[simp, grind =]
theorem dstTwoMatrix_apply (m : ℕ) (ij kl : Fin m × Fin m) :
    dstTwoMatrix m ij kl = dstOneMatrix m ij.1 kl.1 * dstOneMatrix m ij.2 kl.2 := by
  rw [dstTwoMatrix_def, kroneckerMap_apply]

/-- `dstTwoMatrix m` is symmetric. -/
theorem isSymm_dstTwoMatrix (m : ℕ) : (dstTwoMatrix m).IsSymm := by
  rw [IsSymm, dstTwoMatrix_def, transpose_kronecker, (isSymm_dstOneMatrix m).eq]

/-- `dstTwoMatrix m` is an involution: `(Q_m ⊗ₖ Q_m) * (Q_m ⊗ₖ Q_m) = 1`. -/
@[simp]
theorem dstTwoMatrix_mul_self (m : ℕ) : dstTwoMatrix m * dstTwoMatrix m = 1 := by
  rw [dstTwoMatrix_def, ← mul_kronecker_mul, dstOneMatrix_mul_self, one_kronecker_one]

/-- `dstTwoMatrix m` is invertible (`IsUnit`). -/
theorem isUnit_dstTwoMatrix (m : ℕ) : IsUnit (dstTwoMatrix m) :=
  ⟨⟨dstTwoMatrix m, dstTwoMatrix m, dstTwoMatrix_mul_self m, dstTwoMatrix_mul_self m⟩, rfl⟩

/-- `dstTwoMatrix m` equals its own matrix inverse. -/
@[simp]
theorem dstTwoMatrix_inv (m : ℕ) : (dstTwoMatrix m)⁻¹ = dstTwoMatrix m :=
  inv_eq_right_inv (dstTwoMatrix_mul_self m)

/-- `dstTwoMatrix m` belongs to the real orthogonal group `O(Fin m × Fin m)`. -/
theorem dstTwoMatrix_mem_orthogonalGroup (m : ℕ) :
    dstTwoMatrix m ∈ orthogonalGroup (Fin m × Fin m) ℝ := by
  rw [mem_orthogonalGroup_iff, (isSymm_dstTwoMatrix m).eq, dstTwoMatrix_mul_self]

/-- `dirichletLaplacian2D m` is symmetric for every `m : ℕ`. -/
theorem isSymm_dirichletLaplacian2D (m : ℕ) : (dirichletLaplacian2D m).IsSymm := by
  rw [dirichletLaplacian2D_def]
  exact (isSymm_dirichletLaplacian1D m (fdMeshStep m)).kroneckerSum
    (isSymm_dirichletLaplacian1D m (fdMeshStep m))

/-- Exact 2D DST-I diagonalization of the `h²`-scaled 2D five-point Dirichlet Laplacian:
`h² • K = (Q_m ⊗ₖ Q_m) * diagonal (fun (p, q) ↦ λ_p(T_m) + λ_q(T_m)) * (Q_m ⊗ₖ Q_m)`. -/
theorem smul_dirichletLaplacian2D_eq_dstTwoMatrix_mul_diagonal (m : ℕ) :
    (fdMeshStep m) ^ 2 • dirichletLaplacian2D m =
      dstTwoMatrix m *
        diagonal (fun pq : Fin m × Fin m ↦
          poissonTridiagEig m pq.1 + poissonTridiagEig m pq.2) *
        dstTwoMatrix m := by
  have h1 : (1 : Matrix (Fin m) (Fin m) ℝ) =
      dstOneMatrix m * diagonal (fun _ : Fin m ↦ (1 : ℝ)) * dstOneMatrix m := by
    rw [diagonal_one, Matrix.mul_one, dstOneMatrix_mul_self]
  have hleft : poissonTridiag m ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ) =
      dstTwoMatrix m * diagonal (fun pq : Fin m × Fin m ↦ poissonTridiagEig m pq.1) *
        dstTwoMatrix m := by
    conv_lhs => rw [poissonTridiag_eq_dstOneMatrix_mul_diagonal m, h1]
    rw [dstTwoMatrix_def, mul_kronecker_mul, mul_kronecker_mul, diagonal_kronecker_diagonal]
    exact congrArg (fun M ↦ dstTwoMatrix m * M * dstTwoMatrix m)
      (congrArg diagonal (funext fun _ ↦ mul_one _))
  have hright : (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ poissonTridiag m =
      dstTwoMatrix m * diagonal (fun pq : Fin m × Fin m ↦ poissonTridiagEig m pq.2) *
        dstTwoMatrix m := by
    conv_lhs => rw [h1, poissonTridiag_eq_dstOneMatrix_mul_diagonal m]
    rw [dstTwoMatrix_def, mul_kronecker_mul, mul_kronecker_mul, diagonal_kronecker_diagonal]
    exact congrArg (fun M ↦ dstTwoMatrix m * M * dstTwoMatrix m)
      (congrArg diagonal (funext fun _ ↦ one_mul _))
  rw [dirichletLaplacian2D_def, smul_kroneckerSum, fdMeshStep_sq_smul_dirichletLaplacian1D,
    kroneckerSum_def, hleft, hright, ← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]

/-- Exact 2D DST-I diagonalization of the unscaled 2D five-point Dirichlet Laplacian. -/
theorem dirichletLaplacian2D_eq_dstTwoMatrix_mul_diagonal (m : ℕ) :
    dirichletLaplacian2D m =
      dstTwoMatrix m *
        diagonal (fun pq : Fin m × Fin m ↦
          (1 / (fdMeshStep m) ^ 2) * (poissonTridiagEig m pq.1 + poissonTridiagEig m pq.2)) *
        dstTwoMatrix m := by
  have hinv : dirichletLaplacian2D m =
      (1 / (fdMeshStep m) ^ 2) • ((fdMeshStep m) ^ 2 • dirichletLaplacian2D m) := by
    rw [smul_smul, one_div_mul_cancel (pow_ne_zero 2 (fdMeshStep_ne_zero m)), one_smul]
  rw [hinv, smul_dirichletLaplacian2D_eq_dstTwoMatrix_mul_diagonal,
    ← smul_mul_assoc, ← mul_smul_comm, ← diagonal_smul]
  rfl

private def conjInvolutionAlgEquiv {I : Type*} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℝ) (hU : U * U = 1) : Matrix I I ℝ ≃ₐ[ℝ] Matrix I I ℝ where
  toFun X := U * X * U
  invFun X := U * X * U
  left_inv X := by
    calc U * (U * X * U) * U = (U * U) * X * (U * U) := by simp only [Matrix.mul_assoc]
      _ = X := by rw [hU, Matrix.one_mul, Matrix.mul_one]
  right_inv X := by
    calc U * (U * X * U) * U = (U * U) * X * (U * U) := by simp only [Matrix.mul_assoc]
      _ = X := by rw [hU, Matrix.one_mul, Matrix.mul_one]
  map_mul' X Y := by
    calc U * (X * Y) * U = U * X * (U * U) * Y * U := by
            rw [hU, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = (U * X * U) * (U * Y * U) := by simp only [Matrix.mul_assoc]
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one, smul_mul_assoc, hU]

/-- Scalar matrix representation in the 2D DST-I basis: `c • 1 = Q * diagonal c * Q`. -/
theorem dstTwoMatrix_conj_scalar (m : ℕ) (c : ℝ) :
    c • (1 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ) =
      dstTwoMatrix m * diagonal (fun _ : Fin m × Fin m ↦ c) * dstTwoMatrix m := by
  have hdiag : diagonal (fun _ : Fin m × Fin m ↦ c) =
      c • (1 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hdiag, Matrix.mul_smul, Matrix.mul_one, smul_mul_assoc, dstTwoMatrix_mul_self]

/-- Any two matrices diagonalized by `dstTwoMatrix m` commute. -/
theorem commute_of_eq_dstTwoMatrix_mul_diagonal {m : ℕ}
    {A B : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ} {d₁ d₂ : Fin m × Fin m → ℝ}
    (hA : A = dstTwoMatrix m * diagonal d₁ * dstTwoMatrix m)
    (hB : B = dstTwoMatrix m * diagonal d₂ * dstTwoMatrix m) :
    Commute A B := by
  rw [Commute, SemiconjBy, hA, hB]
  have hprod : ∀ f g : Fin m × Fin m → ℝ,
      (dstTwoMatrix m * diagonal f * dstTwoMatrix m) *
        (dstTwoMatrix m * diagonal g * dstTwoMatrix m) =
      dstTwoMatrix m * diagonal (fun pq ↦ f pq * g pq) * dstTwoMatrix m := fun f g ↦ by
    calc (dstTwoMatrix m * diagonal f * dstTwoMatrix m) *
            (dstTwoMatrix m * diagonal g * dstTwoMatrix m)
        = dstTwoMatrix m * diagonal f * (dstTwoMatrix m * dstTwoMatrix m) *
            diagonal g * dstTwoMatrix m := by simp only [Matrix.mul_assoc]
      _ = dstTwoMatrix m * (diagonal f * diagonal g) * dstTwoMatrix m := by
            rw [dstTwoMatrix_mul_self, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = dstTwoMatrix m * diagonal (fun pq ↦ f pq * g pq) * dstTwoMatrix m := by
            rw [diagonal_mul_diagonal]
  rw [hprod d₁ d₂, hprod d₂ d₁]
  exact congrArg (fun M ↦ dstTwoMatrix m * M * dstTwoMatrix m)
    (congrArg diagonal (funext fun pq ↦ mul_comm (d₁ pq) (d₂ pq)))

/-- A matrix diagonalized by `dstTwoMatrix m` with strictly positive diagonal entries is symmetric
positive definite. -/
theorem posDef_of_eq_dstTwoMatrix_mul_diagonal {m : ℕ}
    {A : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ} {d : Fin m × Fin m → ℝ}
    (hA : A = dstTwoMatrix m * diagonal d * dstTwoMatrix m)
    (hd : ∀ pq, 0 < d pq) : A.PosDef := by
  have hinj : Function.Injective (dstTwoMatrix m).mulVec := fun x y hxy ↦ by
    simpa only [mulVec_mulVec, dstTwoMatrix_mul_self, one_mulVec] using
      congr_arg (dstTwoMatrix m).mulVec hxy
  have hpd := (PosDef.diagonal hd).conjTranspose_mul_mul_same hinj
  rwa [conjTranspose_eq_transpose_of_trivial, (isSymm_dstTwoMatrix m).eq, ← hA] at hpd

/-- The `ℝ`-spectrum of a matrix diagonalized by `dstTwoMatrix m` equals the range of its diagonal
entries. -/
theorem spectrum_eq_range_of_eq_dstTwoMatrix_mul_diagonal {m : ℕ}
    {A : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ} {d : Fin m × Fin m → ℝ}
    (hA : A = dstTwoMatrix m * diagonal d * dstTwoMatrix m) :
    spectrum ℝ A = Set.range d := by
  have hconj : A =
      conjInvolutionAlgEquiv (dstTwoMatrix m) (dstTwoMatrix_mul_self m) (diagonal d) := hA
  rw [hconj, AlgEquiv.spectrum_eq, spectrum_diagonal]

private lemma quad_eq_sum_of_eq_dstTwoMatrix_mul_diagonal {m : ℕ}
    {A : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ} {d : Fin m × Fin m → ℝ}
    (hA : A = dstTwoMatrix m * diagonal d * dstTwoMatrix m)
    (c : Fin m × Fin m → ℝ) :
    dotProduct c c = ∑ pq : Fin m × Fin m, (dstTwoMatrix m *ᵥ c) pq ^ 2 ∧
      dotProduct c (A *ᵥ c) = ∑ pq : Fin m × Fin m, d pq * (dstTwoMatrix m *ᵥ c) pq ^ 2 := by
  let y : Fin m × Fin m → ℝ := dstTwoMatrix m *ᵥ c
  have hy_norm : dotProduct c c = dotProduct y y := by
    calc dotProduct c c
        = dotProduct c ((dstTwoMatrix m * dstTwoMatrix m) *ᵥ c) := by
            rw [dstTwoMatrix_mul_self, one_mulVec]
      _ = dotProduct c (dstTwoMatrix m *ᵥ y) := by rw [← mulVec_mulVec]
      _ = dotProduct y y := (isSymm_dstTwoMatrix m).dotProduct_mulVec_comm
  have hy_quad : dotProduct c (A *ᵥ c) = dotProduct y (diagonal d *ᵥ y) := by
    have hmul : A *ᵥ c = dstTwoMatrix m *ᵥ (diagonal d *ᵥ y) := by
      rw [hA, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
    rw [hmul, (isSymm_dstTwoMatrix m).dotProduct_mulVec_comm, dotProduct_comm]
  refine ⟨?_, ?_⟩
  · rw [hy_norm, dotProduct]
    exact Finset.sum_congr rfl fun pq _ ↦ (sq (y pq)).symm
  · rw [hy_quad, dotProduct]
    refine Finset.sum_congr rfl fun pq _ ↦ ?_
    rw [mulVec_diagonal]
    ring

private lemma eigvec_of_eq_dstTwoMatrix_mul_diagonal {m : ℕ}
    {A : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ} {d : Fin m × Fin m → ℝ}
    (hA : A = dstTwoMatrix m * diagonal d * dstTwoMatrix m)
    (pq : Fin m × Fin m) :
    dstTwoMatrix m *ᵥ Pi.single pq (1 : ℝ) ≠ 0 ∧
      A *ᵥ (dstTwoMatrix m *ᵥ Pi.single pq (1 : ℝ)) =
        d pq • (dstTwoMatrix m *ᵥ Pi.single pq (1 : ℝ)) := by
  let v := dstTwoMatrix m *ᵥ Pi.single pq (1 : ℝ)
  have hUv : dstTwoMatrix m *ᵥ v = Pi.single pq (1 : ℝ) := by
    dsimp [v]
    rw [mulVec_mulVec, dstTwoMatrix_mul_self, one_mulVec]
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have h1 : (dstTwoMatrix m *ᵥ v) pq = 0 := by rw [h0, mulVec_zero, Pi.zero_apply]
    rw [hUv, Pi.single_eq_same] at h1
    exact one_ne_zero h1
  have hsingle : Pi.single pq (d pq) = d pq • Pi.single pq (1 : ℝ) := by
    ext ij
    simp [Pi.single_apply]
  refine ⟨hv_ne, ?_⟩
  calc A *ᵥ v = dstTwoMatrix m *ᵥ (diagonal d *ᵥ (dstTwoMatrix m *ᵥ v)) := by
          rw [hA, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
    _ = dstTwoMatrix m *ᵥ (diagonal d *ᵥ Pi.single pq (1 : ℝ)) := by rw [hUv]
    _ = d pq • v := by rw [diagonal_mulVec_single, mul_one, hsingle, mulVec_smul]

/-- Smallest eigenvalue of a symmetric matrix diagonalized by `dstTwoMatrix m` attaining its
minimum diagonal entry at `pq₀`. -/
theorem minEigenvalue_of_eq_dstTwoMatrix_mul_diagonal {m : ℕ} [NeZero m]
    {A : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ} (hSymm : A.IsSymm)
    {d : Fin m × Fin m → ℝ}
    (hA : A = dstTwoMatrix m * diagonal d * dstTwoMatrix m)
    {pq₀ : Fin m × Fin m} (hlo : ∀ pq, d pq₀ ≤ d pq) :
    hSymm.minEigenvalue = d pq₀ := by
  have : Nonempty (Fin m × Fin m) := ⟨(⟨0, NeZero.pos m⟩, ⟨0, NeZero.pos m⟩)⟩
  obtain ⟨hv_ne, heig⟩ := eigvec_of_eq_dstTwoMatrix_mul_diagonal hA pq₀
  refine le_antisymm (hSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hv_ne heig).1 ?_
  refine hSymm.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
  obtain ⟨hnorm, hquad⟩ := quad_eq_sum_of_eq_dstTwoMatrix_mul_diagonal hA c
  rw [hnorm, hquad, Finset.mul_sum]
  exact Finset.sum_le_sum fun pq _ ↦ mul_le_mul_of_nonneg_right (hlo pq) (sq_nonneg _)

/-- Largest eigenvalue of a symmetric matrix diagonalized by `dstTwoMatrix m` attaining its
maximum diagonal entry at `pq₁`. -/
theorem maxEigenvalue_of_eq_dstTwoMatrix_mul_diagonal {m : ℕ} [NeZero m]
    {A : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ} (hSymm : A.IsSymm)
    {d : Fin m × Fin m → ℝ}
    (hA : A = dstTwoMatrix m * diagonal d * dstTwoMatrix m)
    {pq₁ : Fin m × Fin m} (hhi : ∀ pq, d pq ≤ d pq₁) :
    hSymm.maxEigenvalue = d pq₁ := by
  have : Nonempty (Fin m × Fin m) := ⟨(⟨0, NeZero.pos m⟩, ⟨0, NeZero.pos m⟩)⟩
  obtain ⟨hv_ne, heig⟩ := eigvec_of_eq_dstTwoMatrix_mul_diagonal hA pq₁
  refine le_antisymm ?_ (hSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hv_ne heig).2
  refine hSymm.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
  obtain ⟨hnorm, hquad⟩ := quad_eq_sum_of_eq_dstTwoMatrix_mul_diagonal hA c
  rw [hnorm, hquad, Finset.mul_sum]
  exact Finset.sum_le_sum fun pq _ ↦ mul_le_mul_of_nonneg_right (hhi pq) (sq_nonneg _)

/-- `dirichletLaplacian2D m` is symmetric positive definite for every `m : ℕ`. -/
theorem posDef_dirichletLaplacian2D (m : ℕ) : (dirichletLaplacian2D m).PosDef := by
  refine posDef_of_eq_dstTwoMatrix_mul_diagonal
    (dirichletLaplacian2D_eq_dstTwoMatrix_mul_diagonal m) fun pq ↦ ?_
  have hh : 0 < 1 / (fdMeshStep m) ^ 2 := by
    have hpos := fdMeshStep_pos m
    positivity
  exact mul_pos hh (add_pos (poissonTridiagEig_pos m pq.1) (poissonTridiagEig_pos m pq.2))

/-- `poissonTridiagEig m` is strictly increasing in the mode index `k : Fin m`. -/
theorem strictMono_poissonTridiagEig (m : ℕ) : StrictMono (poissonTridiagEig m) := by
  intro j k hjk
  rw [poissonTridiagEig_eq_two_sub_two_cos, poissonTridiagEig_eq_two_sub_two_cos]
  have hmem : ∀ i : Fin m, (((i.1 + 1 : ℝ) * Real.pi) / ((m : ℝ) + 1)) ∈ Set.Icc 0 Real.pi :=
    fun i ↦ ⟨by positivity, by
      rw [div_le_iff₀ (by positivity)]
      have hi : (i.1 : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ i.isLt.le
      nlinarith [Real.pi_pos]⟩
  have hlt : ((j.1 + 1 : ℝ) * Real.pi) / ((m : ℝ) + 1) <
      ((k.1 + 1 : ℝ) * Real.pi) / ((m : ℝ) + 1) := by
    refine div_lt_div_of_pos_right ?_ (by positivity)
    have hjk_real : (j.1 : ℝ) < (k.1 : ℝ) := by exact_mod_cast hjk
    nlinarith [Real.pi_pos]
  linarith [Real.strictAntiOn_cos (hmem j) (hmem k) hlt]

/-- For `[NeZero m]`, `poissonTridiagEig m` attains its minimum `2 - 2 cos(π / (m + 1))` at mode
`0 : Fin m`. -/
theorem poissonTridiagEig_zero (m : ℕ) [NeZero m] :
    poissonTridiagEig m 0 = 2 - 2 * Real.cos (Real.pi / ((m : ℝ) + 1)) := by
  rw [poissonTridiagEig_eq_two_sub_two_cos]
  simp

/-- For `[NeZero m]`, `poissonTridiagEig m` attains its maximum `2 - 2 cos(m π / (m + 1))` at the
top mode `⟨m - 1, _⟩ : Fin m`. -/
theorem poissonTridiagEig_sub_one (m : ℕ) [NeZero m] :
    poissonTridiagEig m ⟨m - 1, Nat.sub_lt (NeZero.pos m) zero_lt_one⟩ =
      2 - 2 * Real.cos (((m : ℝ) * Real.pi) / ((m : ℝ) + 1)) := by
  rw [poissonTridiagEig_eq_two_sub_two_cos]
  have hm : (((m - 1 : ℕ) : ℝ) + 1) = (m : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel (NeZero.pos m)
  simp only [hm]

/-- Lower bound `2 - 2 cos(π / (m + 1)) ≤ poissonTridiagEig m k` for every `k : Fin m`. -/
theorem two_sub_two_cos_le_poissonTridiagEig (m : ℕ) (k : Fin m) :
    2 - 2 * Real.cos (Real.pi / ((m : ℝ) + 1)) ≤ poissonTridiagEig m k := by
  have : NeZero m := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt k.isLt)⟩
  rw [← poissonTridiagEig_zero m]
  exact (strictMono_poissonTridiagEig m).monotone (Fin.zero_le k)

/-- Upper bound `poissonTridiagEig m k ≤ 2 - 2 cos(m π / (m + 1))` for every `k : Fin m`. -/
theorem poissonTridiagEig_le_two_sub_two_cos (m : ℕ) (k : Fin m) :
    poissonTridiagEig m k ≤ 2 - 2 * Real.cos (((m : ℝ) * Real.pi) / ((m : ℝ) + 1)) := by
  have hm_pos : 0 < m := Nat.zero_lt_of_lt k.isLt
  have : NeZero m := ⟨Nat.ne_of_gt hm_pos⟩
  rw [← poissonTridiagEig_sub_one m]
  exact (strictMono_poissonTridiagEig m).monotone
    (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt k.isLt))

/-- Two-sided cosine bounds for shifted 2D stencil eigenvalue sums
`s + poissonTridiagEig m pq.1 + poissonTridiagEig m pq.2`. -/
theorem shift_add_poissonTridiagEig_bounds (m : ℕ) (s : ℝ) (pq : Fin m × Fin m) :
    s + 4 * (1 - Real.cos (Real.pi / ((m : ℝ) + 1))) ≤
      s + poissonTridiagEig m pq.1 + poissonTridiagEig m pq.2 ∧
    s + poissonTridiagEig m pq.1 + poissonTridiagEig m pq.2 ≤
      s + 4 * (1 - Real.cos (((m : ℝ) * Real.pi) / ((m : ℝ) + 1))) :=
  ⟨by linarith [two_sub_two_cos_le_poissonTridiagEig m pq.1,
      two_sub_two_cos_le_poissonTridiagEig m pq.2],
    by linarith [poissonTridiagEig_le_two_sub_two_cos m pq.1,
      poissonTridiagEig_le_two_sub_two_cos m pq.2]⟩

/-- Smallest eigenvalue formula for a shifted 2D stencil operator diagonalized by `dstTwoMatrix m`.
-/
theorem minEigenvalue_shift_add_poissonTridiagEig {m : ℕ} [NeZero m]
    {A : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ} (hSymm : A.IsSymm) (s : ℝ)
    (hA : A = dstTwoMatrix m *
      diagonal (fun pq : Fin m × Fin m ↦
        s + poissonTridiagEig m pq.1 + poissonTridiagEig m pq.2) *
      dstTwoMatrix m) :
    hSymm.minEigenvalue = s + 4 * (1 - Real.cos (Real.pi / ((m : ℝ) + 1))) := by
  rw [minEigenvalue_of_eq_dstTwoMatrix_mul_diagonal hSymm hA (pq₀ := (0, 0))
    (fun pq ↦ by
      simp only [poissonTridiagEig_zero]
      linarith [(shift_add_poissonTridiagEig_bounds m s pq).1])]
  simp only [poissonTridiagEig_zero]
  ring

/-- Largest eigenvalue formula for a shifted 2D stencil operator diagonalized by `dstTwoMatrix m`.
-/
theorem maxEigenvalue_shift_add_poissonTridiagEig {m : ℕ} [NeZero m]
    {A : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ} (hSymm : A.IsSymm) (s : ℝ)
    (hA : A = dstTwoMatrix m *
      diagonal (fun pq : Fin m × Fin m ↦
        s + poissonTridiagEig m pq.1 + poissonTridiagEig m pq.2) *
      dstTwoMatrix m) :
    hSymm.maxEigenvalue = s + 4 * (1 - Real.cos (((m : ℝ) * Real.pi) / ((m : ℝ) + 1))) := by
  let km : Fin m := ⟨m - 1, Nat.sub_lt (NeZero.pos m) zero_lt_one⟩
  rw [maxEigenvalue_of_eq_dstTwoMatrix_mul_diagonal hSymm hA (pq₁ := (km, km))
    (fun pq ↦ by
      dsimp [km]
      rw [poissonTridiagEig_sub_one]
      linarith [(shift_add_poissonTridiagEig_bounds m s pq).2])]
  dsimp [km]
  rw [poissonTridiagEig_sub_one]
  ring

end DirichletLaplacian2D

/-! ### 2. Helmholtz-type indefinite complex symmetric test operators -/

section HelmholtzTest

/-- Unnormalized real-part matrix `K - (3 - √3) ω² • 1` of the 2D Helmholtz-type complex symmetric
test system on `Fin m × Fin m`. -/
noncomputable def helmholtzRawW (m : ℕ) (ω : ℝ) :
    Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  dirichletLaplacian2D m - ((3 - Real.sqrt 3) * ω ^ 2) • 1

/-- Definitional unfolding of `helmholtzRawW`. -/
theorem helmholtzRawW_def (m : ℕ) (ω : ℝ) :
    helmholtzRawW m ω = dirichletLaplacian2D m - ((3 - Real.sqrt 3) * ω ^ 2) • 1 := by
  rfl

@[simp, grind =]
theorem helmholtzRawW_apply (m : ℕ) (ω : ℝ) (ij kl : Fin m × Fin m) :
    helmholtzRawW m ω ij kl =
      dirichletLaplacian2D m ij kl -
        ((3 - Real.sqrt 3) * ω ^ 2) * (if ij = kl then 1 else 0) := by
  simp [helmholtzRawW_def, Matrix.one_apply]

/-- Unnormalized imaginary-part matrix `K + (3 + √3) τ² • 1` of the 2D Helmholtz-type complex
symmetric test system on `Fin m × Fin m`. -/
noncomputable def helmholtzRawT (m : ℕ) (τ : ℝ) :
    Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  dirichletLaplacian2D m + ((3 + Real.sqrt 3) * τ ^ 2) • 1

/-- Definitional unfolding of `helmholtzRawT`. -/
theorem helmholtzRawT_def (m : ℕ) (τ : ℝ) :
    helmholtzRawT m τ = dirichletLaplacian2D m + ((3 + Real.sqrt 3) * τ ^ 2) • 1 := by
  rfl

@[simp, grind =]
theorem helmholtzRawT_apply (m : ℕ) (τ : ℝ) (ij kl : Fin m × Fin m) :
    helmholtzRawT m τ ij kl =
      dirichletLaplacian2D m ij kl +
        ((3 + Real.sqrt 3) * τ ^ 2) * (if ij = kl then 1 else 0) := by
  simp [helmholtzRawT_def, Matrix.one_apply]

/-- Mesh-normalized (`h²`-scaled) real-part matrix `W = h² • (K - (3 - √3) ω² • 1)` of the 2D
Helmholtz-type complex symmetric test system. -/
noncomputable def helmholtzTestW (m : ℕ) (ω : ℝ) :
    Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  (fdMeshStep m) ^ 2 • helmholtzRawW m ω

/-- Definitional unfolding of `helmholtzTestW`. -/
theorem helmholtzTestW_def (m : ℕ) (ω : ℝ) :
    helmholtzTestW m ω = (fdMeshStep m) ^ 2 • helmholtzRawW m ω := by
  rfl

@[simp, grind =]
theorem helmholtzTestW_apply (m : ℕ) (ω : ℝ) (ij kl : Fin m × Fin m) :
    helmholtzTestW m ω ij kl = (fdMeshStep m) ^ 2 * helmholtzRawW m ω ij kl := by
  rfl

/-- Mesh-normalized (`h²`-scaled) imaginary-part matrix `T = h² • (K + (3 + √3) τ² • 1)` of the 2D
Helmholtz-type complex symmetric test system. -/
noncomputable def helmholtzTestT (m : ℕ) (τ : ℝ) :
    Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  (fdMeshStep m) ^ 2 • helmholtzRawT m τ

/-- Definitional unfolding of `helmholtzTestT`. -/
theorem helmholtzTestT_def (m : ℕ) (τ : ℝ) :
    helmholtzTestT m τ = (fdMeshStep m) ^ 2 • helmholtzRawT m τ := by
  rfl

@[simp, grind =]
theorem helmholtzTestT_apply (m : ℕ) (τ : ℝ) (ij kl : Fin m × Fin m) :
    helmholtzTestT m τ ij kl = (fdMeshStep m) ^ 2 * helmholtzRawT m τ ij kl := by
  rfl

/-- `helmholtzRawW m ω` is symmetric for all `m : ℕ` and `ω : ℝ`. -/
theorem isSymm_helmholtzRawW (m : ℕ) (ω : ℝ) : (helmholtzRawW m ω).IsSymm := by
  rw [helmholtzRawW_def]
  exact (isSymm_dirichletLaplacian2D m).sub (isSymm_one.smul _)

/-- `helmholtzRawT m τ` is symmetric for all `m : ℕ` and `τ : ℝ`. -/
theorem isSymm_helmholtzRawT (m : ℕ) (τ : ℝ) : (helmholtzRawT m τ).IsSymm := by
  rw [helmholtzRawT_def]
  exact (isSymm_dirichletLaplacian2D m).add (isSymm_one.smul _)

/-- `helmholtzRawT m τ` is symmetric positive definite for all `m : ℕ` and `τ : ℝ`. -/
theorem posDef_helmholtzRawT (m : ℕ) (τ : ℝ) : (helmholtzRawT m τ).PosDef := by
  have hdiag : helmholtzRawT m τ =
      dstTwoMatrix m *
        diagonal (fun pq : Fin m × Fin m ↦
          (1 / (fdMeshStep m) ^ 2) * (poissonTridiagEig m pq.1 + poissonTridiagEig m pq.2) +
            (3 + Real.sqrt 3) * τ ^ 2) *
        dstTwoMatrix m := by
    rw [helmholtzRawT_def, dirichletLaplacian2D_eq_dstTwoMatrix_mul_diagonal,
      dstTwoMatrix_conj_scalar m ((3 + Real.sqrt 3) * τ ^ 2),
      ← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
  refine posDef_of_eq_dstTwoMatrix_mul_diagonal hdiag fun pq ↦ ?_
  have hh : 0 < 1 / (fdMeshStep m) ^ 2 := by
    have hpos := fdMeshStep_pos m
    positivity
  have hK : 0 < (1 / (fdMeshStep m) ^ 2) *
      (poissonTridiagEig m pq.1 + poissonTridiagEig m pq.2) :=
    mul_pos hh (add_pos (poissonTridiagEig_pos m pq.1) (poissonTridiagEig_pos m pq.2))
  have hshift : 0 ≤ (3 + Real.sqrt 3) * τ ^ 2 := by positivity
  linarith

/-- `helmholtzTestW m ω` is symmetric for all `m : ℕ` and `ω : ℝ`. -/
theorem isSymm_helmholtzTestW (m : ℕ) (ω : ℝ) : (helmholtzTestW m ω).IsSymm := by
  rw [helmholtzTestW_def]
  exact (isSymm_helmholtzRawW m ω).smul _

/-- `helmholtzTestT m τ` is symmetric for all `m : ℕ` and `τ : ℝ`. -/
theorem isSymm_helmholtzTestT (m : ℕ) (τ : ℝ) : (helmholtzTestT m τ).IsSymm := by
  rw [helmholtzTestT_def]
  exact (isSymm_helmholtzRawT m τ).smul _

/-- Exact 2D DST-I diagonalization of `helmholtzTestW m ω`. -/
theorem helmholtzTestW_eq_dstTwoMatrix_mul_diagonal (m : ℕ) (ω : ℝ) :
    helmholtzTestW m ω =
      dstTwoMatrix m *
        diagonal (fun pq : Fin m × Fin m ↦
          -((3 - Real.sqrt 3) * ω ^ 2) / ((m : ℝ) + 1) ^ 2 +
            poissonTridiagEig m pq.1 + poissonTridiagEig m pq.2) *
        dstTwoMatrix m := by
  rw [helmholtzTestW_def, helmholtzRawW_def, smul_sub,
    smul_dirichletLaplacian2D_eq_dstTwoMatrix_mul_diagonal, smul_smul, fdMeshStep_sq_eq]
  have hsc : (1 / ((m : ℝ) + 1) ^ 2 * ((3 - Real.sqrt 3) * ω ^ 2)) •
      (1 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ) =
      dstTwoMatrix m *
        diagonal (fun _ : Fin m × Fin m ↦
          ((3 - Real.sqrt 3) * ω ^ 2) / ((m : ℝ) + 1) ^ 2) *
        dstTwoMatrix m := by
    rw [one_div_mul_eq_div]
    exact dstTwoMatrix_conj_scalar m _
  rw [hsc, ← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
  exact congrArg (fun M ↦ dstTwoMatrix m * M * dstTwoMatrix m)
    (congrArg diagonal (funext fun _ ↦ by ring))

/-- Exact 2D DST-I diagonalization of `helmholtzTestT m τ`. -/
theorem helmholtzTestT_eq_dstTwoMatrix_mul_diagonal (m : ℕ) (τ : ℝ) :
    helmholtzTestT m τ =
      dstTwoMatrix m *
        diagonal (fun pq : Fin m × Fin m ↦
          ((3 + Real.sqrt 3) * τ ^ 2) / ((m : ℝ) + 1) ^ 2 +
            poissonTridiagEig m pq.1 + poissonTridiagEig m pq.2) *
        dstTwoMatrix m := by
  rw [helmholtzTestT_def, helmholtzRawT_def, smul_add,
    smul_dirichletLaplacian2D_eq_dstTwoMatrix_mul_diagonal, smul_smul, fdMeshStep_sq_eq]
  have hsc : (1 / ((m : ℝ) + 1) ^ 2 * ((3 + Real.sqrt 3) * τ ^ 2)) •
      (1 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ) =
      dstTwoMatrix m *
        diagonal (fun _ : Fin m × Fin m ↦
          ((3 + Real.sqrt 3) * τ ^ 2) / ((m : ℝ) + 1) ^ 2) *
        dstTwoMatrix m := by
    rw [one_div_mul_eq_div]
    exact dstTwoMatrix_conj_scalar m _
  rw [hsc, ← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
  exact congrArg (fun M ↦ dstTwoMatrix m * M * dstTwoMatrix m)
    (congrArg diagonal (funext fun _ ↦ by ring))

/-- `helmholtzTestW m ω` and `helmholtzTestT m τ` commute for all `m`, `ω`, `τ`. -/
theorem commute_helmholtzTestW_helmholtzTestT (m : ℕ) (ω τ : ℝ) :
    Commute (helmholtzTestW m ω) (helmholtzTestT m τ) :=
  commute_of_eq_dstTwoMatrix_mul_diagonal (helmholtzTestW_eq_dstTwoMatrix_mul_diagonal m ω)
    (helmholtzTestT_eq_dstTwoMatrix_mul_diagonal m τ)

/-- `helmholtzTestT m τ` is symmetric positive definite for all `m : ℕ` and `τ : ℝ`. -/
theorem posDef_helmholtzTestT (m : ℕ) (τ : ℝ) : (helmholtzTestT m τ).PosDef := by
  refine posDef_of_eq_dstTwoMatrix_mul_diagonal
    (helmholtzTestT_eq_dstTwoMatrix_mul_diagonal m τ) fun pq ↦ ?_
  have hshift : 0 ≤ ((3 + Real.sqrt 3) * τ ^ 2) / ((m : ℝ) + 1) ^ 2 := by positivity
  linarith [poissonTridiagEig_pos m pq.1, poissonTridiagEig_pos m pq.2]

/-- Exact `ℝ`-spectrum of `helmholtzTestW m ω` as the range of its 2D DST-I eigenvalues. -/
theorem spectrum_helmholtzTestW (m : ℕ) (ω : ℝ) :
    spectrum ℝ (helmholtzTestW m ω) =
      Set.range (fun pq : Fin m × Fin m ↦
        -((3 - Real.sqrt 3) * ω ^ 2) / ((m : ℝ) + 1) ^ 2 +
          poissonTridiagEig m pq.1 + poissonTridiagEig m pq.2) :=
  spectrum_eq_range_of_eq_dstTwoMatrix_mul_diagonal
    (helmholtzTestW_eq_dstTwoMatrix_mul_diagonal m ω)

/-- Exact `ℝ`-spectrum of `helmholtzTestT m τ` as the range of its 2D DST-I eigenvalues. -/
theorem spectrum_helmholtzTestT (m : ℕ) (τ : ℝ) :
    spectrum ℝ (helmholtzTestT m τ) =
      Set.range (fun pq : Fin m × Fin m ↦
        ((3 + Real.sqrt 3) * τ ^ 2) / ((m : ℝ) + 1) ^ 2 +
          poissonTridiagEig m pq.1 + poissonTridiagEig m pq.2) :=
  spectrum_eq_range_of_eq_dstTwoMatrix_mul_diagonal
    (helmholtzTestT_eq_dstTwoMatrix_mul_diagonal m τ)

/-- Exact smallest eigenvalue of `helmholtzTestW m ω` for `[NeZero m]`. -/
theorem minEigenvalue_helmholtzTestW (m : ℕ) [NeZero m] (ω : ℝ) :
    (isSymm_helmholtzTestW m ω).minEigenvalue =
      -((3 - Real.sqrt 3) * ω ^ 2) / ((m : ℝ) + 1) ^ 2 +
        4 * (1 - Real.cos (Real.pi / ((m : ℝ) + 1))) :=
  minEigenvalue_shift_add_poissonTridiagEig (isSymm_helmholtzTestW m ω) _
    (helmholtzTestW_eq_dstTwoMatrix_mul_diagonal m ω)

/-- Exact largest eigenvalue of `helmholtzTestW m ω` for `[NeZero m]`. -/
theorem maxEigenvalue_helmholtzTestW (m : ℕ) [NeZero m] (ω : ℝ) :
    (isSymm_helmholtzTestW m ω).maxEigenvalue =
      -((3 - Real.sqrt 3) * ω ^ 2) / ((m : ℝ) + 1) ^ 2 +
        4 * (1 - Real.cos (((m : ℝ) * Real.pi) / ((m : ℝ) + 1))) :=
  maxEigenvalue_shift_add_poissonTridiagEig (isSymm_helmholtzTestW m ω) _
    (helmholtzTestW_eq_dstTwoMatrix_mul_diagonal m ω)

/-- Spectral interval enclosure for `helmholtzTestW m ω`, valid for all `m : ℕ` and `ω : ℝ`. -/
theorem spectrum_helmholtzTestW_subset_Icc (m : ℕ) (ω : ℝ) :
    spectrum ℝ (helmholtzTestW m ω) ⊆
      Set.Icc
        (-((3 - Real.sqrt 3) * ω ^ 2) / ((m : ℝ) + 1) ^ 2 +
          4 * (1 - Real.cos (Real.pi / ((m : ℝ) + 1))))
        (-((3 - Real.sqrt 3) * ω ^ 2) / ((m : ℝ) + 1) ^ 2 +
          4 * (1 - Real.cos (((m : ℝ) * Real.pi) / ((m : ℝ) + 1)))) := by
  rw [spectrum_helmholtzTestW]
  rintro _ ⟨pq, rfl⟩
  exact shift_add_poissonTridiagEig_bounds m
    (-((3 - Real.sqrt 3) * ω ^ 2) / ((m : ℝ) + 1) ^ 2) pq

/-- Exact smallest eigenvalue of `helmholtzTestT m τ` for `[NeZero m]`. -/
theorem minEigenvalue_helmholtzTestT (m : ℕ) [NeZero m] (τ : ℝ) :
    (isSymm_helmholtzTestT m τ).minEigenvalue =
      ((3 + Real.sqrt 3) * τ ^ 2) / ((m : ℝ) + 1) ^ 2 +
        4 * (1 - Real.cos (Real.pi / ((m : ℝ) + 1))) :=
  minEigenvalue_shift_add_poissonTridiagEig (isSymm_helmholtzTestT m τ) _
    (helmholtzTestT_eq_dstTwoMatrix_mul_diagonal m τ)

/-- Exact largest eigenvalue of `helmholtzTestT m τ` for `[NeZero m]`. -/
theorem maxEigenvalue_helmholtzTestT (m : ℕ) [NeZero m] (τ : ℝ) :
    (isSymm_helmholtzTestT m τ).maxEigenvalue =
      ((3 + Real.sqrt 3) * τ ^ 2) / ((m : ℝ) + 1) ^ 2 +
        4 * (1 - Real.cos (((m : ℝ) * Real.pi) / ((m : ℝ) + 1))) :=
  maxEigenvalue_shift_add_poissonTridiagEig (isSymm_helmholtzTestT m τ) _
    (helmholtzTestT_eq_dstTwoMatrix_mul_diagonal m τ)

/-- Spectral interval enclosure for `helmholtzTestT m τ`, valid for all `m : ℕ` and `τ : ℝ`. -/
theorem spectrum_helmholtzTestT_subset_Icc (m : ℕ) (τ : ℝ) :
    spectrum ℝ (helmholtzTestT m τ) ⊆
      Set.Icc
        (((3 + Real.sqrt 3) * τ ^ 2) / ((m : ℝ) + 1) ^ 2 +
          4 * (1 - Real.cos (Real.pi / ((m : ℝ) + 1))))
        (((3 + Real.sqrt 3) * τ ^ 2) / ((m : ℝ) + 1) ^ 2 +
          4 * (1 - Real.cos (((m : ℝ) * Real.pi) / ((m : ℝ) + 1)))) := by
  rw [spectrum_helmholtzTestT]
  rintro _ ⟨pq, rfl⟩
  exact shift_add_poissonTridiagEig_bounds m
    (((3 + Real.sqrt 3) * τ ^ 2) / ((m : ℝ) + 1) ^ 2) pq

private lemma three_sub_sqrt_three_pos : 0 < 3 - Real.sqrt 3 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]

private lemma sq_sqrt_div_mul {s c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    c * (2 * s * Real.sqrt (x / c)) ^ 2 = 4 * x * s ^ 2 := by
  calc c * (2 * s * Real.sqrt (x / c)) ^ 2
      = 4 * s ^ 2 * (c * Real.sqrt (x / c) ^ 2) := by ring
    _ = 4 * s ^ 2 * (c * (x / c)) := by rw [Real.sq_sqrt (div_nonneg hx hc.le)]
    _ = 4 * x * s ^ 2 := by
          have hc_ne : c ≠ 0 := hc.ne'
          field_simp

/-- Equivalence between opposing strict signs of `-(c ω²) / s² + 4 a` and `-(c ω²) / s² + 4 b`
and the open frequency interval `2 s √(a / c) < ω < 2 s √(b / c)` for `s > 0`, `c > 0`,
`a, b, ω ≥ 0`. -/
theorem neg_div_sq_add_four_indefinite_iff {s c a b ω : ℝ}
    (hs : 0 < s) (hc : 0 < c) (ha : 0 ≤ a) (hb : 0 ≤ b) (hω : 0 ≤ ω) :
    (-(c * ω ^ 2) / s ^ 2 + 4 * a < 0 ∧ 0 < -(c * ω ^ 2) / s ^ 2 + 4 * b) ↔
      (2 * s * Real.sqrt (a / c) < ω ∧ ω < 2 * s * Real.sqrt (b / c)) := by
  have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
  have hL_nn : 0 ≤ 2 * s * Real.sqrt (a / c) := by positivity
  have hU_nn : 0 ≤ 2 * s * Real.sqrt (b / c) := by positivity
  refine and_congr ?_ ?_
  · have h1 : -(c * ω ^ 2) / s ^ 2 + 4 * a < 0 ↔ 4 * a < (c * ω ^ 2) / s ^ 2 := by
      rw [neg_div]; constructor <;> intro h <;> linarith
    rw [h1, lt_div_iff₀ hs2, ← sq_sqrt_div_mul hc ha]
    refine ⟨fun h ↦ ?_, fun h ↦ mul_lt_mul_of_pos_left (by nlinarith) hc⟩
    have hsq := lt_of_mul_lt_mul_left h hc.le
    nlinarith
  · have h2 : 0 < -(c * ω ^ 2) / s ^ 2 + 4 * b ↔ (c * ω ^ 2) / s ^ 2 < 4 * b := by
      rw [neg_div]; constructor <;> intro h <;> linarith
    rw [h2, div_lt_iff₀ hs2, ← sq_sqrt_div_mul hc hb]
    refine ⟨fun h ↦ ?_, fun h ↦ mul_lt_mul_of_pos_left (by nlinarith) hc⟩
    have hsq := lt_of_mul_lt_mul_left h hc.le
    nlinarith

/-- Sharp frequency criterion for `helmholtzTestW m ω` (`[NeZero m]`, `0 ≤ ω`) to have both
strictly negative and strictly positive eigenvalues. -/
theorem helmholtzTestW_indefinite_iff (m : ℕ) [NeZero m] {ω : ℝ} (hω : 0 ≤ ω) :
    ((isSymm_helmholtzTestW m ω).minEigenvalue < 0 ∧
      0 < (isSymm_helmholtzTestW m ω).maxEigenvalue) ↔
      (2 * ((m : ℝ) + 1) *
          Real.sqrt ((1 - Real.cos (Real.pi / ((m : ℝ) + 1))) / (3 - Real.sqrt 3)) < ω ∧
        ω < 2 * ((m : ℝ) + 1) *
          Real.sqrt ((1 - Real.cos (((m : ℝ) * Real.pi) / ((m : ℝ) + 1))) /
            (3 - Real.sqrt 3))) := by
  rw [minEigenvalue_helmholtzTestW, maxEigenvalue_helmholtzTestW]
  exact neg_div_sq_add_four_indefinite_iff (by positivity) three_sub_sqrt_three_pos
    (by linarith [Real.cos_le_one (Real.pi / ((m : ℝ) + 1))])
    (by linarith [Real.cos_le_one (((m : ℝ) * Real.pi) / ((m : ℝ) + 1))]) hω

/-- Sharp `IsSymmIndefinite` characterization for `helmholtzTestW m ω` (`[NeZero m]`, `0 ≤ ω`). -/
theorem isSymmIndefinite_helmholtzTestW_iff (m : ℕ) [NeZero m] {ω : ℝ} (hω : 0 ≤ ω) :
    IsSymmIndefinite (helmholtzTestW m ω) ↔
      (2 * ((m : ℝ) + 1) *
          Real.sqrt ((1 - Real.cos (Real.pi / ((m : ℝ) + 1))) / (3 - Real.sqrt 3)) < ω ∧
        ω < 2 * ((m : ℝ) + 1) *
          Real.sqrt ((1 - Real.cos (((m : ℝ) * Real.pi) / ((m : ℝ) + 1))) /
            (3 - Real.sqrt 3))) := by
  have : Nonempty (Fin m × Fin m) := ⟨(⟨0, NeZero.pos m⟩, ⟨0, NeZero.pos m⟩)⟩
  rw [isSymmIndefinite_iff_minEigenvalue_lt_zero_and_pos_maxEigenvalue (isSymm_helmholtzTestW m ω)]
  exact helmholtzTestW_indefinite_iff m hω

end HelmholtzTest

end Papers.arxiv_2608_29985
