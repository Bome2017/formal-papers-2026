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

public import Papers.arxiv_2608_29985.QuadraticBounds

import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Eigenvector Characterization and Linear Independence for VBP-Preconditioned Systems

This module characterizes the eigenvectors of the left-preconditioned matrix
`(vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T` for both `ζ = 1` and `ζ ≠ 1`, establishes the
spectral nonsingularity criterion for `α I - γ W²`, derives the Rayleigh-quotient eigenvalue
representation, proves the linear independence of `n + r` eigenvectors (`0 ≤ r ≤ n`), and
constructs a maximal linearly independent system of `r = rank(W T⁻¹ W - α I)` generalized
eigenvectors from Section 3 of Mehdi Makhdomi and Davod Khojasteh Salkuyeh, *A variant of the
block preconditioner for indefinite complex symmetric linear systems* (`arXiv:2608.29985v1`,
https://arxiv.org/abs/2608.29985), under standard Lean axioms.

## Main declarations

- **Coupling operator and spectral nonsingularity**: `vbpEigMatrixK`, `vbpEigMatrixK_def`,
  `isUnit_smul_one_sub_smul_sq_iff`.
- **Block eigenpair system and nonzero eigenvalues**:
  `precond_inv_mul_cslBlockMatrix_mulVec_eq_smul_iff`,
  `precond_inv_mul_cslBlockMatrix_mulVec_sumElim_iff`,
  `eigenvalue_ne_zero_of_precond_inv_mul_cslBlockMatrix`.
- **Case I (`ζ = 1`) and Case II (`ζ ≠ 1`) eigenvector characterizations**:
  `eigenspace_one_iff`, `eigenspace_ne_one_iff`, `schur_genEigenvalue_iff_sub_eq_zero`,
  `eigenvalue_eq_rayleigh_real`, `eigenvalue_eq_complexQuadForm_rayleigh`.
- **Linear independence of `n + r` eigenvectors and maximal `r` construction**:
  `vbpCase1Eigvec`, `vbpCase1Eigvec_def`, `vbpCase2Eigvec`, `vbpCase2Eigvec_def`,
  `vbpCase1Eigvec_ne_zero`, `precond_inv_mul_cslBlockMatrix_mulVec_vbpCase1Eigvec`,
  `linearIndependent_vbpCase1Eigvec`, `vbpCase2Eigvec_ne_zero_of_ne_zero`,
  `precond_inv_mul_cslBlockMatrix_mulVec_vbpCase2Eigvec`, `linearIndependent_vbpCase2Eigvec`,
  `linearIndependent_vbpCase1Eigvec_sumElim_vbpCase2Eigvec_of_isSymm`,
  `linearIndependent_vbpCase1Eigvec_sumElim_vbpCase2Eigvec`,
  `exists_max_case2_eigenvectors`.

## Source correspondence

Corresponds to `VBP.tex`, Section 3:
- Eigenvector characterization and coupling matrix `K` (lines 481--499): `vbpEigMatrixK`,
  `eigenspace_one_iff`, `eigenspace_ne_one_iff`.
- Block eigenpair expansion and nonsingularity of eigenvalues (Equations `\label{eqss}`, lines
  502--536):
  `precond_inv_mul_cslBlockMatrix_mulVec_eq_smul_iff`,
  `precond_inv_mul_cslBlockMatrix_mulVec_sumElim_iff`,
  `eigenvalue_ne_zero_of_precond_inv_mul_cslBlockMatrix`.
- Case 1 nonsingularity criterion (Equation `\label{A1A}`, lines 538--565):
  `isUnit_smul_one_sub_smul_sq_iff`, `eigenspace_one_iff`.
- Case 2 generalized eigenvalue pencil and Rayleigh formula (Equations `\label{A14}`, lines
  567--590): `eigenspace_ne_one_iff`,
  `schur_genEigenvalue_iff_sub_eq_zero`, `eigenvalue_eq_rayleigh_real`,
  `eigenvalue_eq_complexQuadForm_rayleigh`.
- Linear independence of `n + r` eigenvectors (Equations `\label{u1}`--`\label{u8}`,
  lines 592--702): `vbpCase1Eigvec`, `vbpCase2Eigvec`,
  `linearIndependent_vbpCase1Eigvec`, `linearIndependent_vbpCase2Eigvec`,
  `linearIndependent_vbpCase1Eigvec_sumElim_vbpCase2Eigvec_of_isSymm`,
  `linearIndependent_vbpCase1Eigvec_sumElim_vbpCase2Eigvec`, `exists_max_case2_eigenvectors`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_29985

open Matrix

/-! ### 1. Coupling matrix `K` and spectral nonsingularity of `α I - γ W²` -/

section CouplingAndNonsingularity
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Eigenvector coupling matrix `K = (α I - γ W²)⁻¹ (γ W T - W)` characterizing the
`1`-eigenspace of `(vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T`. -/
noncomputable def vbpEigMatrixK (W T : Matrix I I ℝ) (α γ : ℝ) : Matrix I I ℝ :=
  (α • 1 - γ • W ^ 2)⁻¹ * (γ • (W * T) - W)

/-- Definitional expansion of `vbpEigMatrixK`. -/
theorem vbpEigMatrixK_def (W T : Matrix I I ℝ) (α γ : ℝ) :
    vbpEigMatrixK W T α γ = (α • 1 - γ • W ^ 2)⁻¹ * (γ • (W * T) - W) := by
  rfl

private lemma isUnit_unitary_det (U : Matrix.unitaryGroup I ℝ) :
    IsUnit (U : Matrix I I ℝ).det :=
  (U : Matrix I I ℝ).isUnit_iff_isUnit_det.mp ⟨⟨U, star U, by simp, by simp⟩, rfl⟩

private lemma isUnit_star_unitary_det (U : Matrix.unitaryGroup I ℝ) :
    IsUnit (star (U : Matrix I I ℝ)).det :=
  (star (U : Matrix I I ℝ)).isUnit_iff_isUnit_det.mp ⟨⟨star U, U, by simp, by simp⟩, rfl⟩

private lemma isUnit_unitary_conj_iff (U : Matrix.unitaryGroup I ℝ) (M : Matrix I I ℝ) :
    IsUnit ((U : Matrix I I ℝ) * M * star (U : Matrix I I ℝ)) ↔ IsUnit M := by
  have hU : IsUnit (U : Matrix I I ℝ) :=
    (U : Matrix I I ℝ).isUnit_iff_isUnit_det.mpr (isUnit_unitary_det U)
  have hUs : IsUnit (star (U : Matrix I I ℝ)) :=
    (star (U : Matrix I I ℝ)).isUnit_iff_isUnit_det.mpr (isUnit_star_unitary_det U)
  rw [IsUnit.mul_iff, IsUnit.mul_iff]
  simp [hU, hUs]

private lemma unitary_conj_eq_of_isHermitian {M : Matrix I I ℝ} (hM : M.IsHermitian) :
    M = (hM.eigenvectorUnitary : Matrix I I ℝ) * diagonal hM.eigenvalues *
      star (hM.eigenvectorUnitary : Matrix I I ℝ) := by
  have hspec := hM.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have hcomp : RCLike.ofReal ∘ hM.eigenvalues = hM.eigenvalues := funext fun i ↦ rfl
  rwa [hcomp] at hspec

private lemma unitary_conj_sub_diagonal (U : Matrix.unitaryGroup I ℝ) (a b : I → ℝ) :
    (U : Matrix I I ℝ) * diagonal a * star (U : Matrix I I ℝ) -
        (U : Matrix I I ℝ) * diagonal b * star (U : Matrix I I ℝ) =
      (U : Matrix I I ℝ) * diagonal (fun i ↦ a i - b i) * star (U : Matrix I I ℝ) := by
  have hdiag : diagonal a - diagonal b = diagonal (fun i ↦ a i - b i) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  calc
    (U : Matrix I I ℝ) * diagonal a * star (U : Matrix I I ℝ) -
        (U : Matrix I I ℝ) * diagonal b * star (U : Matrix I I ℝ)
      = (U : Matrix I I ℝ) * (diagonal a - diagonal b) * star (U : Matrix I I ℝ) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul]
    _ = (U : Matrix I I ℝ) * diagonal (fun i ↦ a i - b i) * star (U : Matrix I I ℝ) := by
          rw [hdiag]

/-- For a real symmetric matrix `W` and `γ ≠ 0`, `α I - γ W²` is nonsingular if and only if
`α / γ ≠ μ ^ 2` for every real eigenvalue `μ ∈ spectrum ℝ W`. -/
theorem isUnit_smul_one_sub_smul_sq_iff {W : Matrix I I ℝ} (hW : W.IsSymm) (α : ℝ)
    {γ : ℝ} (hγ : γ ≠ 0) :
    IsUnit (α • (1 : Matrix I I ℝ) - γ • W ^ 2) ↔ ∀ μ ∈ spectrum ℝ W, α / γ ≠ μ ^ 2 := by
  let hWh : W.IsHermitian := isHermitian_iff_isSymm.mpr hW
  let U : Matrix.unitaryGroup I ℝ := hWh.eigenvectorUnitary
  let d : I → ℝ := hWh.eigenvalues
  have hW_eq : W = (U : Matrix I I ℝ) * diagonal d * star (U : Matrix I I ℝ) :=
    unitary_conj_eq_of_isHermitian hWh
  have hW2_eq :
      W ^ 2 = (U : Matrix I I ℝ) * diagonal (fun i ↦ d i ^ 2) * star (U : Matrix I I ℝ) := by
    have hUU : star (U : Matrix I I ℝ) * (U : Matrix I I ℝ) = 1 := by simp
    calc
      W ^ 2 = ((U : Matrix I I ℝ) * diagonal d * star (U : Matrix I I ℝ)) *
          ((U : Matrix I I ℝ) * diagonal d * star (U : Matrix I I ℝ)) := by rw [sq, hW_eq]
      _ = (U : Matrix I I ℝ) * diagonal d *
            (star (U : Matrix I I ℝ) * (U : Matrix I I ℝ)) *
            diagonal d * star (U : Matrix I I ℝ) := by simp only [Matrix.mul_assoc]
      _ = (U : Matrix I I ℝ) * diagonal (fun i ↦ d i ^ 2) * star (U : Matrix I I ℝ) := by
            rw [hUU, Matrix.mul_one,
              Matrix.mul_assoc (U : Matrix I I ℝ) (diagonal d) (diagonal d),
              diagonal_mul_diagonal]
            simp only [sq]
  have h1_eq :
      α • (1 : Matrix I I ℝ) =
        (U : Matrix I I ℝ) * diagonal (fun _ ↦ α) * star (U : Matrix I I ℝ) := by
    have hdiag : α • (1 : Matrix I I ℝ) = diagonal (fun _ ↦ α) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    have hUUs : (U : Matrix I I ℝ) * star (U : Matrix I I ℝ) = 1 := by simp
    calc
      α • (1 : Matrix I I ℝ) = α • ((U : Matrix I I ℝ) * 1 * star (U : Matrix I I ℝ)) := by
        rw [Matrix.mul_one, hUUs]
      _ = (U : Matrix I I ℝ) * (α • 1) * star (U : Matrix I I ℝ) := by
        simp only [Matrix.smul_mul, Matrix.mul_smul]
      _ = (U : Matrix I I ℝ) * diagonal (fun _ ↦ α) * star (U : Matrix I I ℝ) := by rw [hdiag]
  have hW2_smul :
      γ • W ^ 2 =
        (U : Matrix I I ℝ) * diagonal (fun i ↦ γ * d i ^ 2) * star (U : Matrix I I ℝ) := by
    have hdiag : γ • diagonal (fun i ↦ d i ^ 2) = diagonal (fun i ↦ γ * d i ^ 2) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    calc
      γ • W ^ 2
          = γ • ((U : Matrix I I ℝ) * diagonal (fun i ↦ d i ^ 2) *
              star (U : Matrix I I ℝ)) := by rw [← hW2_eq]
      _ = (U : Matrix I I ℝ) * (γ • diagonal (fun i ↦ d i ^ 2)) *
            star (U : Matrix I I ℝ) := by simp only [Matrix.smul_mul, Matrix.mul_smul]
      _ = (U : Matrix I I ℝ) * diagonal (fun i ↦ γ * d i ^ 2) *
            star (U : Matrix I I ℝ) := by rw [hdiag]
  have hconj :
      α • (1 : Matrix I I ℝ) - γ • W ^ 2 =
        (U : Matrix I I ℝ) * diagonal (fun i ↦ α - γ * d i ^ 2) *
          star (U : Matrix I I ℝ) := by
    rw [h1_eq, hW2_smul, unitary_conj_sub_diagonal]
  rw [hconj, isUnit_unitary_conj_iff, isUnit_iff_isUnit_det, det_diagonal, isUnit_iff_ne_zero,
    Finset.prod_ne_zero_iff, hWh.spectrum_real_eq_range_eigenvalues]
  simp only [Finset.mem_univ, forall_true_left, Set.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff]
  refine forall_congr' fun i ↦ ?_
  rw [ne_eq, ne_eq, not_iff_not, sub_eq_zero, div_eq_iff hγ]
  constructor
  · intro h; linarith
  · intro h; linarith

end CouplingAndNonsingularity

/-! ### 2. Block eigenpair system and nonsingularity of eigenvalues -/

section BlockEigenpair
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Left-multiplying by `vbpPrecond W T α γ` converts the preconditioned eigenpair equation
`((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T) *ᵥ u = ζ • u` into the generalized eigenpair
equation `cslBlockMatrix W T *ᵥ u = ζ • (vbpPrecond W T α γ *ᵥ u)`. -/
theorem precond_inv_mul_cslBlockMatrix_mulVec_eq_smul_iff
    {W T : Matrix I I ℝ} {α γ : ℝ} (hT : T.PosDef) (hα : 0 ≤ α)
    (ζ : ℝ) (u : I ⊕ I → ℝ) :
    ((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T) *ᵥ u = ζ • u ↔
      cslBlockMatrix W T *ᵥ u = ζ • (vbpPrecond W T α γ *ᵥ u) := by
  have hdet : IsUnit (vbpPrecond W T α γ).det :=
    (vbpPrecond W T α γ).isUnit_iff_isUnit_det.mp (isUnit_vbpPrecond hT hα)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul := congr_arg ((vbpPrecond W T α γ) *ᵥ ·) h
    rwa [mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.one_mul,
      mulVec_smul] at hmul
  · have hmul := congr_arg ((vbpPrecond W T α γ)⁻¹ *ᵥ ·) h
    rwa [mulVec_mulVec, mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec] at hmul

private lemma vbpPrecond_mulVec_sumElim (W T : Matrix I I ℝ) (α γ : ℝ) (x y : I → ℝ) :
    vbpPrecond W T α γ *ᵥ Sum.elim x y =
      Sum.elim ((T + α • 1 - γ • W ^ 2) *ᵥ x - γ • ((W * T) *ᵥ y)) (W *ᵥ x + T *ᵥ y) := by
  rw [vbpPrecond_def, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, neg_mulVec,
    smul_mulVec, ← sub_eq_add_neg]

/-- Block-row expansion of the preconditioned eigenpair equation
`((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T) *ᵥ Sum.elim x y = ζ • Sum.elim x y`. -/
theorem precond_inv_mul_cslBlockMatrix_mulVec_sumElim_iff
    {W T : Matrix I I ℝ} {α γ : ℝ} (hT : T.PosDef) (hα : 0 ≤ α)
    (ζ : ℝ) (x y : I → ℝ) :
    ((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T) *ᵥ Sum.elim x y = ζ • Sum.elim x y ↔
      (T *ᵥ x - W *ᵥ y = ζ • ((T + α • 1 - γ • W ^ 2) *ᵥ x - γ • ((W * T) *ᵥ y)) ∧
        W *ᵥ x + T *ᵥ y = ζ • (W *ᵥ x + T *ᵥ y)) := by
  rw [precond_inv_mul_cslBlockMatrix_mulVec_eq_smul_iff hT hα, cslBlockMatrix_mulVec_sumElim,
    vbpPrecond_mulVec_sumElim]
  constructor
  · intro h
    exact ⟨funext fun i ↦ congr_fun h (Sum.inl i), funext fun i ↦ congr_fun h (Sum.inr i)⟩
  · rintro ⟨h1, h2⟩
    ext (i | i)
    · exact congr_fun h1 i
    · exact congr_fun h2 i

/-- Every eigenvalue `ζ` of `(vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T` is nonzero when `W` is
symmetric, `T` is symmetric positive definite, and `0 ≤ α`. -/
theorem eigenvalue_ne_zero_of_precond_inv_mul_cslBlockMatrix
    {W T : Matrix I I ℝ} {α γ ζ : ℝ} (hW : W.IsSymm) (hT : T.PosDef) (hα : 0 ≤ α)
    {u : I ⊕ I → ℝ} (hu : u ≠ 0)
    (heig : ((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T) *ᵥ u = ζ • u) :
    ζ ≠ 0 := by
  intro hζ
  rw [precond_inv_mul_cslBlockMatrix_mulVec_eq_smul_iff hT hα, hζ, zero_smul] at heig
  have hinj := mulVec_injective_iff_isUnit.mpr (isUnit_cslBlockMatrix hW hT)
  exact hu (hinj (by rw [heig, mulVec_zero]))

end BlockEigenpair

/-! ### 3. Case I (`ζ = 1`) and Case II (`ζ ≠ 1`) eigenvector characterizations -/

section EigenvectorCharacterization
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Case I (`ζ = 1`) eigenvector characterization**: under `W.IsSymm`, `T.PosDef`, `0 ≤ α`,
`γ ≠ 0`, and `∀ μ ∈ spectrum ℝ W, α / γ ≠ μ ^ 2`, `u : I ⊕ I → ℝ` is a `1`-eigenvector of
`(vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T` iff `u = Sum.elim (vbpEigMatrixK W T α γ *ᵥ y) y`
for some `y ≠ 0`. -/
theorem eigenspace_one_iff
    {W T : Matrix I I ℝ} {α γ : ℝ} (hW : W.IsSymm) (hT : T.PosDef) (hα : 0 ≤ α)
    (hγ : γ ≠ 0) (hμ : ∀ μ ∈ spectrum ℝ W, α / γ ≠ μ ^ 2) (u : I ⊕ I → ℝ) :
    (u ≠ 0 ∧ ((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T) *ᵥ u = u) ↔
      ∃ y : I → ℝ, y ≠ 0 ∧ u = Sum.elim (vbpEigMatrixK W T α γ *ᵥ y) y := by
  have hKunit : IsUnit (α • (1 : Matrix I I ℝ) - γ • W ^ 2) :=
    (isUnit_smul_one_sub_smul_sq_iff hW α hγ).mpr hμ
  have hKdet : IsUnit (α • (1 : Matrix I I ℝ) - γ • W ^ 2).det :=
    (α • 1 - γ • W ^ 2).isUnit_iff_isUnit_det.mp hKunit
  have hcoupling : ∀ x y : I → ℝ,
      T *ᵥ x - W *ᵥ y = (1 : ℝ) • ((T + α • 1 - γ • W ^ 2) *ᵥ x - γ • ((W * T) *ᵥ y)) ↔
        x = vbpEigMatrixK W T α γ *ᵥ y := fun x y ↦ by
    have hlin :
        T *ᵥ x - W *ᵥ y = (1 : ℝ) • ((T + α • 1 - γ • W ^ 2) *ᵥ x - γ • ((W * T) *ᵥ y)) ↔
          (α • 1 - γ • W ^ 2) *ᵥ x = (γ • (W * T) - W) *ᵥ y := by
      rw [one_smul, add_sub_assoc, add_mulVec T (α • 1 - γ • W ^ 2) x,
        sub_mulVec (γ • (W * T)) W y, smul_mulVec]
      constructor
      · intro h
        calc
          (α • 1 - γ • W ^ 2) *ᵥ x
              = T *ᵥ x + (α • 1 - γ • W ^ 2) *ᵥ x - γ • ((W * T) *ᵥ y) - T *ᵥ x +
                  γ • ((W * T) *ᵥ y) := by abel
          _ = (T *ᵥ x - W *ᵥ y) - T *ᵥ x + γ • ((W * T) *ᵥ y) := by rw [← h]
          _ = γ • ((W * T) *ᵥ y) - W *ᵥ y := by abel
      · intro h
        calc
          T *ᵥ x - W *ᵥ y = T *ᵥ x + (γ • ((W * T) *ᵥ y) - W *ᵥ y) - γ • ((W * T) *ᵥ y) := by abel
          _ = T *ᵥ x + (α • 1 - γ • W ^ 2) *ᵥ x - γ • ((W * T) *ᵥ y) := by rw [← h]
    rw [hlin, vbpEigMatrixK_def, ← mulVec_mulVec]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hmul := congr_arg ((α • 1 - γ • W ^ 2)⁻¹ *ᵥ ·) h
      rwa [mulVec_mulVec, nonsing_inv_mul _ hKdet, one_mulVec] at hmul
    · rw [h, mulVec_mulVec, mul_nonsing_inv _ hKdet, one_mulVec]
  constructor
  · rintro ⟨hu, heig⟩
    let x : I → ℝ := u ∘ Sum.inl
    let y : I → ℝ := u ∘ Sum.inr
    have hu_eq : u = Sum.elim x y := by ext (i | i) <;> rfl
    have heig1 : ((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T) *ᵥ Sum.elim x y =
        (1 : ℝ) • Sum.elim x y := by
      rwa [one_smul, ← hu_eq]
    rw [precond_inv_mul_cslBlockMatrix_mulVec_sumElim_iff hT hα] at heig1
    have hx_eq : x = vbpEigMatrixK W T α γ *ᵥ y := (hcoupling x y).mp heig1.1
    refine ⟨y, fun hy ↦ hu ?_, by rw [hu_eq, hx_eq]⟩
    rw [hu_eq, hx_eq, hy, mulVec_zero]
    ext (i | i) <;> rfl
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun h0 ↦ hy (funext fun i ↦ congr_fun h0 (Sum.inr i)), ?_⟩
    have heig1 : ((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T) *ᵥ
        Sum.elim (vbpEigMatrixK W T α γ *ᵥ y) y =
        (1 : ℝ) • Sum.elim (vbpEigMatrixK W T α γ *ᵥ y) y := by
      rw [precond_inv_mul_cslBlockMatrix_mulVec_sumElim_iff hT hα]
      exact ⟨(hcoupling (vbpEigMatrixK W T α γ *ᵥ y) y).mpr rfl, (one_smul ℝ _).symm⟩
    rwa [one_smul] at heig1

/-- **Case II (`ζ ≠ 1`) eigenvector characterization**: under `T.PosDef`, `0 ≤ α`, and `ζ ≠ 1`,
`u : I ⊕ I → ℝ` is a `ζ`-eigenvector of `(vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T` if and
only if `u = Sum.elim x (-(T⁻¹ *ᵥ (W *ᵥ x)))` for some `x ≠ 0` satisfying the generalized
eigenvalue equation `(T + W * T⁻¹ * W) *ᵥ x = ζ • ((T + α • 1) *ᵥ x)`. -/
theorem eigenspace_ne_one_iff
    {W T : Matrix I I ℝ} {α γ ζ : ℝ} (hT : T.PosDef) (hα : 0 ≤ α) (hζ : ζ ≠ 1)
    (u : I ⊕ I → ℝ) :
    (u ≠ 0 ∧ ((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T) *ᵥ u = ζ • u) ↔
      ∃ x : I → ℝ, x ≠ 0 ∧
        (T + W * T⁻¹ * W) *ᵥ x = ζ • ((T + α • 1) *ᵥ x) ∧
        u = Sum.elim x (-(T⁻¹ *ᵥ (W *ᵥ x))) := by
  have hTdet : IsUnit T.det := T.isUnit_iff_isUnit_det.mp hT.isUnit
  have h1ζ : 1 - ζ ≠ 0 := sub_ne_zero.mpr hζ.symm
  have hrow2 : ∀ x y : I → ℝ,
      W *ᵥ x + T *ᵥ y = ζ • (W *ᵥ x + T *ᵥ y) ↔ y = -(T⁻¹ *ᵥ (W *ᵥ x)) := fun x y ↦ by
    have hsub : W *ᵥ x + T *ᵥ y = ζ • (W *ᵥ x + T *ᵥ y) ↔ (1 - ζ) • (W *ᵥ x + T *ᵥ y) = 0 := by
      rw [sub_smul, one_smul, sub_eq_zero]
    rw [hsub, smul_eq_zero, or_iff_right h1ζ, add_eq_zero_iff_eq_neg']
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hmul := congr_arg (T⁻¹ *ᵥ ·) h
      rwa [mulVec_mulVec, nonsing_inv_mul T hTdet, one_mulVec, mulVec_neg] at hmul
    · rw [h, mulVec_neg, mulVec_mulVec, mul_nonsing_inv T hTdet, one_mulVec]
  have hrow1 : ∀ x : I → ℝ,
      T *ᵥ x - W *ᵥ (-(T⁻¹ *ᵥ (W *ᵥ x))) =
        ζ • ((T + α • 1 - γ • W ^ 2) *ᵥ x - γ • ((W * T) *ᵥ (-(T⁻¹ *ᵥ (W *ᵥ x))))) ↔
      (T + W * T⁻¹ * W) *ᵥ x = ζ • ((T + α • 1) *ᵥ x) := fun x ↦ by
    have hlhs : T *ᵥ x - W *ᵥ (-(T⁻¹ *ᵥ (W *ᵥ x))) = (T + W * T⁻¹ * W) *ᵥ x := by
      rw [mulVec_neg, sub_neg_eq_add, add_mulVec, Matrix.mul_assoc, ← mulVec_mulVec,
        ← mulVec_mulVec]
    have hrhs :
        (T + α • 1 - γ • W ^ 2) *ᵥ x - γ • ((W * T) *ᵥ (-(T⁻¹ *ᵥ (W *ᵥ x)))) =
          (T + α • 1) *ᵥ x := by
      have hWT : (W * T) *ᵥ (-(T⁻¹ *ᵥ (W *ᵥ x))) = -(W *ᵥ (W *ᵥ x)) := by
        rw [mulVec_neg, mulVec_mulVec, Matrix.mul_assoc W T T⁻¹, mul_nonsing_inv T hTdet,
          Matrix.mul_one]
      rw [sub_mulVec (T + α • 1) (γ • W ^ 2) x, smul_mulVec, sq, ← mulVec_mulVec,
        hWT, smul_neg, sub_neg_eq_add, sub_add_cancel]
    rw [hlhs, hrhs]
  constructor
  · rintro ⟨hu, heig⟩
    let x : I → ℝ := u ∘ Sum.inl
    let y : I → ℝ := u ∘ Sum.inr
    have hu_eq : u = Sum.elim x y := by ext (i | i) <;> rfl
    rw [hu_eq, precond_inv_mul_cslBlockMatrix_mulVec_sumElim_iff hT hα] at heig
    have hy_eq : y = -(T⁻¹ *ᵥ (W *ᵥ x)) := (hrow2 x y).mp heig.2
    have hgen : (T + W * T⁻¹ * W) *ᵥ x = ζ • ((T + α • 1) *ᵥ x) :=
      (hrow1 x).mp (hy_eq ▸ heig.1)
    refine ⟨x, fun hx ↦ hu ?_, hgen, by rw [hu_eq, hy_eq]⟩
    rw [hu_eq, hy_eq, hx, mulVec_zero, mulVec_zero, neg_zero]
    ext (i | i) <;> rfl
  · rintro ⟨x, hx, hgen, rfl⟩
    refine ⟨fun h0 ↦ hx (funext fun i ↦ congr_fun h0 (Sum.inl i)), ?_⟩
    rw [precond_inv_mul_cslBlockMatrix_mulVec_sumElim_iff hT hα]
    exact ⟨(hrow1 x).mpr hgen, (hrow2 x _).mpr rfl⟩

/-- Equivalent homogeneous pencil form `((1 - ζ) • T + W * T⁻¹ * W - (α * ζ) • 1) *ᵥ x = 0` of
the generalized eigenvalue equation `(T + W * T⁻¹ * W) *ᵥ x = ζ • ((T + α • 1) *ᵥ x)`. -/
theorem schur_genEigenvalue_iff_sub_eq_zero
    (W T : Matrix I I ℝ) (α ζ : ℝ) (x : I → ℝ) :
    ((1 - ζ) • T + W * T⁻¹ * W - (α * ζ) • 1) *ᵥ x = 0 ↔
      (T + W * T⁻¹ * W) *ᵥ x = ζ • ((T + α • 1) *ᵥ x) := by
  have h1 : ((α * ζ) • (1 : Matrix I I ℝ)) *ᵥ x = ζ • (α • x) := by
    rw [smul_mulVec, one_mulVec, mul_comm, mul_smul]
  rw [sub_mulVec, add_mulVec, smul_mulVec, sub_smul, one_smul, h1, add_mulVec T (W * T⁻¹ * W) x,
    add_mulVec T (α • 1) x, smul_add, smul_mulVec, one_mulVec, sub_eq_zero]
  constructor
  · intro h
    calc
      T *ᵥ x + (W * T⁻¹ * W) *ᵥ x
          = (T *ᵥ x - ζ • (T *ᵥ x) + (W * T⁻¹ * W) *ᵥ x) + ζ • (T *ᵥ x) := by abel
      _ = ζ • (α • x) + ζ • (T *ᵥ x) := by rw [h]
      _ = ζ • (T *ᵥ x) + ζ • (α • x) := by abel
  · intro h
    calc
      T *ᵥ x - ζ • (T *ᵥ x) + (W * T⁻¹ * W) *ᵥ x
          = (T *ᵥ x + (W * T⁻¹ * W) *ᵥ x) - ζ • (T *ᵥ x) := by abel
      _ = ζ • (T *ᵥ x) + ζ • (α • x) - ζ • (T *ᵥ x) := by rw [h]
      _ = ζ • (α • x) := by abel

/-- Real unit-vector Rayleigh formula `ζ = (xᵀ T x + xᵀ W T⁻¹ W x) / (xᵀ T x + α)` for a
generalized eigenpair `(ζ, x)` with `x = xVec.ofLp` and `‖xVec‖ = 1`. -/
theorem eigenvalue_eq_rayleigh_real
    {W T : Matrix I I ℝ} {α ζ : ℝ} (hT : T.PosDef) (hα : 0 ≤ α)
    {xVec : EuclideanSpace ℝ I} (hx : ‖xVec‖ = 1)
    (heig : (T + W * T⁻¹ * W) *ᵥ xVec.ofLp = ζ • ((T + α • 1) *ᵥ xVec.ofLp)) :
    ζ =
      (xVec.ofLp ⬝ᵥ (T *ᵥ xVec.ofLp) + xVec.ofLp ⬝ᵥ ((W * T⁻¹ * W) *ᵥ xVec.ofLp)) /
        (xVec.ofLp ⬝ᵥ (T *ᵥ xVec.ofLp) + α) := by
  have hx_ne : xVec.ofLp ≠ 0 := fun h0 ↦ by
    have : xVec = 0 := WithLp.ofLp_injective 2 h0
    simp [this] at hx
  have hdot_self : xVec.ofLp ⬝ᵥ xVec.ofLp = 1 := by
    have hn : xVec.ofLp ⬝ᵥ xVec.ofLp = ‖xVec‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
    rw [hn, hx, one_pow]
  have hden_pos : 0 < xVec.ofLp ⬝ᵥ (T *ᵥ xVec.ofLp) + α :=
    add_pos_of_pos_of_nonneg (by simpa [star_trivial] using hT.dotProduct_mulVec_pos hx_ne) hα
  have hdot := congr_arg (xVec.ofLp ⬝ᵥ ·) heig
  rw [add_mulVec, dotProduct_add, dotProduct_smul, add_mulVec, smul_mulVec, one_mulVec,
    dotProduct_add, dotProduct_smul, hdot_self, smul_eq_mul, smul_eq_mul, mul_one] at hdot
  rw [eq_div_iff hden_pos.ne']
  linarith

/-- Complex unit-vector Rayleigh formula `ζ = (c + b) / (c + α)` with `c = x^* T x` and
`b = x^* W T⁻¹ W x` for a complex generalized eigenvector `x : EuclideanSpace ℂ I` with
`‖x‖ = 1`. -/
theorem eigenvalue_eq_complexQuadForm_rayleigh
    {W T : Matrix I I ℝ} {α ζ : ℝ} (hT : T.PosDef) (hα : 0 ≤ α)
    {x : EuclideanSpace ℂ I} (hx : ‖x‖ = 1)
    (heig : ((T + W * T⁻¹ * W).map Complex.ofReal) *ᵥ x.ofLp =
      (ζ : ℂ) • (((T + α • 1).map Complex.ofReal) *ᵥ x.ofLp)) :
    ζ =
      (complexQuadForm T x.ofLp + complexQuadForm (W * T⁻¹ * W) x.ofLp) /
        (complexQuadForm T x.ofLp + α) := by
  have hden_pos : 0 < complexQuadForm T x.ofLp + α :=
    add_pos_of_pos_of_nonneg (complexQuadForm_pos_of_norm_eq_one hT hx) hα
  have hnorm : complexNormSq x.ofLp = 1 := by
    rw [complexNormSq_ofLp_eq_norm_sq, hx, one_pow]
  have hdot := congr_arg (fun v : I → ℂ ↦ Complex.re (star x.ofLp ⬝ᵥ v)) heig
  have hmap_add : ∀ A B : Matrix I I ℝ,
      (A + B).map Complex.ofReal = A.map Complex.ofReal + B.map Complex.ofReal :=
    fun A B ↦ by ext i j; simp
  have hmap_smul : ((α • (1 : Matrix I I ℝ)).map Complex.ofReal) =
      (α : ℂ) • (1 : Matrix I I ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hmap_add, add_mulVec, dotProduct_add, Complex.add_re,
    ← complexQuadForm_def, ← complexQuadForm_def,
    dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul,
    hmap_add, hmap_smul, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul, ← complexQuadForm_def,
    star_dotProduct_self_eq_ofReal_complexNormSq, Complex.ofReal_re, hnorm, mul_one] at hdot
  rw [eq_div_iff hden_pos.ne']
  linarith

end EigenvectorCharacterization

/-! ### 4. Linear independence of `n + r` eigenvectors and maximal `r` construction -/

section LinearIndependenceAndMaxRank
open scoped MatrixOrder
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Canonical `j`-th eigenvector `u_j^{(1)} = [K e_j; e_j]` associated with the eigenvalue `1`
of `(vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T`. -/
noncomputable def vbpCase1Eigvec (W T : Matrix I I ℝ) (α γ : ℝ) (j : I) : I ⊕ I → ℝ :=
  Sum.elim (vbpEigMatrixK W T α γ *ᵥ Pi.single j 1) (Pi.single j 1)

/-- Definitional expansion of `vbpCase1Eigvec`. -/
theorem vbpCase1Eigvec_def (W T : Matrix I I ℝ) (α γ : ℝ) (j : I) :
    vbpCase1Eigvec W T α γ j =
      Sum.elim (vbpEigMatrixK W T α γ *ᵥ Pi.single j 1) (Pi.single j 1) := by
  rfl

/-- Eigenvector `u_j^{(2)} = [x_j; -T⁻¹ W x_j]` associated with an eigenvalue `ζ_j ≠ 1` of
`(vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T`. -/
noncomputable def vbpCase2Eigvec (W T : Matrix I I ℝ) {ι : Type*} (x : ι → (I → ℝ)) (j : ι) :
    I ⊕ I → ℝ :=
  Sum.elim (x j) (-(T⁻¹ *ᵥ (W *ᵥ x j)))

/-- Definitional expansion of `vbpCase2Eigvec`. -/
theorem vbpCase2Eigvec_def (W T : Matrix I I ℝ) {ι : Type*} (x : ι → (I → ℝ)) (j : ι) :
    vbpCase2Eigvec W T x j = Sum.elim (x j) (-(T⁻¹ *ᵥ (W *ᵥ x j))) := by
  rfl

/-- Every canonical Case I vector `vbpCase1Eigvec W T α γ j` is nonzero. -/
theorem vbpCase1Eigvec_ne_zero (W T : Matrix I I ℝ) (α γ : ℝ) (j : I) :
    vbpCase1Eigvec W T α γ j ≠ 0 := by
  intro h0
  have hj := congr_fun h0 (Sum.inr j)
  simp [vbpCase1Eigvec_def] at hj

/-- Under the Case I nonsingularity condition, each `vbpCase1Eigvec W T α γ j` is an eigenvector
of `(vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T` with eigenvalue `1`. -/
theorem precond_inv_mul_cslBlockMatrix_mulVec_vbpCase1Eigvec
    {W T : Matrix I I ℝ} {α γ : ℝ} (hW : W.IsSymm) (hT : T.PosDef) (hα : 0 ≤ α)
    (hγ : γ ≠ 0) (hμ : ∀ μ ∈ spectrum ℝ W, α / γ ≠ μ ^ 2) (j : I) :
    ((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T) *ᵥ vbpCase1Eigvec W T α γ j =
      vbpCase1Eigvec W T α γ j := by
  refine ((eigenspace_one_iff hW hT hα hγ hμ _).mpr ⟨Pi.single j 1, ?_, rfl⟩).2
  intro h0
  simpa using congr_fun h0 j

/-- The `|I|` canonical Case I eigenvectors `vbpCase1Eigvec W T α γ` are linearly independent. -/
theorem linearIndependent_vbpCase1Eigvec (W T : Matrix I I ℝ) (α γ : ℝ) :
    LinearIndependent ℝ (vbpCase1Eigvec W T α γ) := by
  rw [Fintype.linearIndependent_iff]
  intro c hsum i
  have hi := congr_fun hsum (Sum.inr i)
  simp only [Finset.sum_apply, Pi.smul_apply, vbpCase1Eigvec_def, Sum.elim_inr, smul_eq_mul,
    Pi.zero_apply] at hi
  rw [Finset.sum_eq_single i] at hi
  · simpa using hi
  · intro j _ hji
    simp [Pi.single_eq_of_ne (Ne.symm hji)]
  · intro hi_mem
    exact absurd (Finset.mem_univ i) hi_mem

/-- If `x j ≠ 0`, then `vbpCase2Eigvec W T x j` is nonzero. -/
theorem vbpCase2Eigvec_ne_zero_of_ne_zero (W T : Matrix I I ℝ) {ι : Type*}
    {x : ι → (I → ℝ)} {j : ι} (hx : x j ≠ 0) :
    vbpCase2Eigvec W T x j ≠ 0 := by
  intro h0
  exact hx (funext fun i ↦ congr_fun h0 (Sum.inl i))

/-- Each `vbpCase2Eigvec W T x j` built from a generalized eigenpair `(ζ j, x j)` with `ζ j ≠ 1`
is an eigenvector of `(vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T` with eigenvalue `ζ j`. -/
theorem precond_inv_mul_cslBlockMatrix_mulVec_vbpCase2Eigvec
    {W T : Matrix I I ℝ} {α γ : ℝ} (hT : T.PosDef) (hα : 0 ≤ α)
    {ι : Type*} {x : ι → (I → ℝ)} {ζ : ι → ℝ} {j : ι}
    (hζ : ζ j ≠ 1) (heig : (T + W * T⁻¹ * W) *ᵥ x j = ζ j • ((T + α • 1) *ᵥ x j)) :
    ((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T) *ᵥ vbpCase2Eigvec W T x j =
      ζ j • vbpCase2Eigvec W T x j := by
  by_cases hx : x j = 0
  · simp [vbpCase2Eigvec_def, hx]
  · exact ((eigenspace_ne_one_iff hT hα hζ _).mpr ⟨x j, hx, heig, rfl⟩).2

/-- Lifting a linearly independent family `x : ι → (I → ℝ)` to `vbpCase2Eigvec W T x` preserves
linear independence. -/
theorem linearIndependent_vbpCase2Eigvec (W T : Matrix I I ℝ) {ι : Type*}
    {x : ι → (I → ℝ)} (hx : LinearIndependent ℝ x) :
    LinearIndependent ℝ (vbpCase2Eigvec W T x) :=
  hx.of_comp (LinearMap.funLeft ℝ ℝ Sum.inl)

/-- Combined linear independence of the `|I|` canonical `1`-eigenvectors and `r` Case II
eigenvectors under symmetric `W` (`0 ≤ α`, `γ ≠ 0`), together with `r ≤ Fintype.card I` and the
nonzero-eigenvector property for all `|I| + r` vectors. -/
theorem linearIndependent_vbpCase1Eigvec_sumElim_vbpCase2Eigvec_of_isSymm
    {W T : Matrix I I ℝ} {α γ : ℝ} (hW : W.IsSymm) (hT : T.PosDef) (hα : 0 ≤ α)
    (hγ : γ ≠ 0) (hμ : ∀ μ ∈ spectrum ℝ W, α / γ ≠ μ ^ 2)
    {r : ℕ} {x : Fin r → (I → ℝ)} (hx : LinearIndependent ℝ x)
    {ζ : Fin r → ℝ}
    (hζ : ∀ j : Fin r, ζ j ≠ 1 ∧ (T + W * T⁻¹ * W) *ᵥ x j = ζ j • ((T + α • 1) *ᵥ x j)) :
    r ≤ Fintype.card I ∧
      (∀ k : I ⊕ Fin r,
        Sum.elim (vbpCase1Eigvec W T α γ) (vbpCase2Eigvec W T x) k ≠ 0 ∧
          ∃ μ : ℝ,
            ((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T) *ᵥ
                Sum.elim (vbpCase1Eigvec W T α γ) (vbpCase2Eigvec W T x) k =
              μ • Sum.elim (vbpCase1Eigvec W T α γ) (vbpCase2Eigvec W T x) k) ∧
      LinearIndependent ℝ (Sum.elim (vbpCase1Eigvec W T α γ) (vbpCase2Eigvec W T x)) := by
  have hr_le : r ≤ Fintype.card I := by
    simpa [Module.finrank_pi] using hx.fintype_card_le_finrank
  have hx_ne : ∀ j : Fin r, x j ≠ 0 := fun j ↦ hx.ne_zero j
  have heig_all : ∀ k : I ⊕ Fin r,
      Sum.elim (vbpCase1Eigvec W T α γ) (vbpCase2Eigvec W T x) k ≠ 0 ∧
        ∃ μ : ℝ,
          ((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T) *ᵥ
              Sum.elim (vbpCase1Eigvec W T α γ) (vbpCase2Eigvec W T x) k =
            μ • Sum.elim (vbpCase1Eigvec W T α γ) (vbpCase2Eigvec W T x) k := by
    rintro (j | j)
    · exact ⟨vbpCase1Eigvec_ne_zero W T α γ j, 1, by
        rw [Sum.elim_inl, one_smul]
        exact precond_inv_mul_cslBlockMatrix_mulVec_vbpCase1Eigvec hW hT hα hγ hμ j⟩
    · exact ⟨vbpCase2Eigvec_ne_zero_of_ne_zero W T (hx_ne j), ζ j, by
        rw [Sum.elim_inr]
        exact precond_inv_mul_cslBlockMatrix_mulVec_vbpCase2Eigvec hT hα
          (hζ j).1 (hζ j).2⟩
  refine ⟨hr_le, heig_all, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hsum
  rw [Fintype.sum_sum_type] at hsum
  simp only [Sum.elim_inl, Sum.elim_inr] at hsum
  let A : Matrix (I ⊕ I) (I ⊕ I) ℝ := (vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T
  have hsum2 :
      (∑ j : I, c (Sum.inl j) • vbpCase1Eigvec W T α γ j) +
        (∑ j : Fin r, (ζ j * c (Sum.inr j)) • vbpCase2Eigvec W T x j) = 0 := by
    have hmul := congr_arg (A *ᵥ ·) hsum
    rw [mulVec_add, mulVec_sum, mulVec_sum, mulVec_zero] at hmul
    have hs1 :
        ∑ j : I, A *ᵥ (c (Sum.inl j) • vbpCase1Eigvec W T α γ j) =
          ∑ j : I, c (Sum.inl j) • vbpCase1Eigvec W T α γ j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mulVec_smul,
        precond_inv_mul_cslBlockMatrix_mulVec_vbpCase1Eigvec hW hT hα hγ hμ j]
    have hs2 :
        ∑ j : Fin r, A *ᵥ (c (Sum.inr j) • vbpCase2Eigvec W T x j) =
          ∑ j : Fin r, (ζ j * c (Sum.inr j)) • vbpCase2Eigvec W T x j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mulVec_smul,
        precond_inv_mul_cslBlockMatrix_mulVec_vbpCase2Eigvec hT hα (hζ j).1 (hζ j).2,
        smul_smul, mul_comm]
    rwa [hs1, hs2] at hmul
  have hdiff :
      ∑ j : Fin r, ((ζ j - 1) * c (Sum.inr j)) • vbpCase2Eigvec W T x j = 0 := by
    have hsub := congr_arg₂ (· - ·) hsum2 hsum
    rw [sub_zero, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib] at hsub
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).symm.trans hsub
    rw [← sub_smul]
    congr 1
    ring
  have hc2 : ∀ j : Fin r, c (Sum.inr j) = 0 := by
    have hli2 := Fintype.linearIndependent_iff.mp (linearIndependent_vbpCase2Eigvec W T hx)
      (fun j ↦ (ζ j - 1) * c (Sum.inr j)) hdiff
    intro j
    exact (mul_eq_zero.mp (hli2 j)).resolve_left (sub_ne_zero.mpr (hζ j).1)
  have hc1 : ∀ j : I, c (Sum.inl j) = 0 := by
    have hsum1 : ∑ j : I, c (Sum.inl j) • vbpCase1Eigvec W T α γ j = 0 := by
      simpa [hc2] using hsum
    exact Fintype.linearIndependent_iff.mp (linearIndependent_vbpCase1Eigvec W T α γ) _ hsum1
  rintro (j | j)
  · exact hc1 j
  · exact hc2 j

/-- Combined linear independence of `n + r` eigenvectors (`n = Fintype.card I`, `0 ≤ r ≤ n`) of
`(vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T` under the standing paper assumptions
`IsSymmIndefinite W`, `T.PosDef`, `0 < α`, `0 < γ`, and `∀ μ ∈ spectrum ℝ W, α / γ ≠ μ ^ 2`. -/
theorem linearIndependent_vbpCase1Eigvec_sumElim_vbpCase2Eigvec
    {W T : Matrix I I ℝ} {α γ : ℝ} (hW : IsSymmIndefinite W) (hT : T.PosDef) (hα : 0 < α)
    (hγ : 0 < γ) (hμ : ∀ μ ∈ spectrum ℝ W, α / γ ≠ μ ^ 2)
    {r : ℕ} {x : Fin r → (I → ℝ)} (hx : LinearIndependent ℝ x)
    {ζ : Fin r → ℝ}
    (hζ : ∀ j : Fin r, ζ j ≠ 1 ∧ (T + W * T⁻¹ * W) *ᵥ x j = ζ j • ((T + α • 1) *ᵥ x j)) :
    r ≤ Fintype.card I ∧
      (∀ k : I ⊕ Fin r,
        Sum.elim (vbpCase1Eigvec W T α γ) (vbpCase2Eigvec W T x) k ≠ 0 ∧
          ∃ μ : ℝ,
            ((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T) *ᵥ
                Sum.elim (vbpCase1Eigvec W T α γ) (vbpCase2Eigvec W T x) k =
              μ • Sum.elim (vbpCase1Eigvec W T α γ) (vbpCase2Eigvec W T x) k) ∧
      LinearIndependent ℝ (Sum.elim (vbpCase1Eigvec W T α γ) (vbpCase2Eigvec W T x)) :=
  linearIndependent_vbpCase1Eigvec_sumElim_vbpCase2Eigvec_of_isSymm
    hW.isSymm hT hα.le hγ.ne' hμ hx hζ

/-- **Existence of maximal `r = rank(W T⁻¹ W - α I)` Case II eigenvectors**: under
`IsSymmIndefinite W`, `T.PosDef`, `0 < α`, `0 < γ`, and `∀ μ ∈ spectrum ℝ W, α / γ ≠ μ ^ 2`, there
exist `r = (W * T⁻¹ * W - α • 1).rank` linearly independent vectors `x : Fin r → (I → ℝ)` and
eigenvalues `ζ : Fin r → ℝ` with `ζ j ≠ 1` producing `|I| + r` linearly independent eigenvectors
of `(vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T`. -/
theorem exists_max_case2_eigenvectors
    {W T : Matrix I I ℝ} {α γ : ℝ} (hW : IsSymmIndefinite W) (hT : T.PosDef) (hα : 0 < α)
    (hγ : 0 < γ) (hμ : ∀ μ ∈ spectrum ℝ W, α / γ ≠ μ ^ 2) :
    ∃ (r : ℕ) (x : Fin r → (I → ℝ)) (ζ : Fin r → ℝ),
      r = (W * T⁻¹ * W - α • 1).rank ∧
        LinearIndependent ℝ x ∧
        (∀ j : Fin r, ζ j ≠ 1 ∧ (T + W * T⁻¹ * W) *ᵥ x j = ζ j • ((T + α • 1) *ᵥ x j)) ∧
        LinearIndependent ℝ (Sum.elim (vbpCase1Eigvec W T α γ) (vbpCase2Eigvec W T x)) := by
  let B : Matrix I I ℝ := T + α • 1
  have hB : B.PosDef := posDef_add_smul_one hT hα.le
  let R : Matrix I I ℝ := CFC.sqrt B
  have hRR : R * R = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hR_unit : IsUnit R := hB.isStrictlyPositive.isUnit_cfcSqrt B
  have hR_det : IsUnit R.det := R.isUnit_iff_isUnit_det.mp hR_unit
  have hR_inv_unit : IsUnit R⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hR_unit
  have hR_inv_det : IsUnit R⁻¹.det := R⁻¹.isUnit_iff_isUnit_det.mp hR_inv_unit
  have hR_symm : R.IsSymm :=
    isHermitian_iff_isSymm.mp (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian
  have hR_inv_symm : R⁻¹.IsSymm := by
    rw [IsSymm, transpose_nonsing_inv, hR_symm.eq]
  let A : Matrix I I ℝ := T + W * T⁻¹ * W
  have hA_symm : A.IsSymm :=
    (posDef_add_mul_inv_mul_of_isSymm hW.isSymm hT).isHermitian.isSymm
  let S : Matrix I I ℝ := R⁻¹ * A * R⁻¹
  have hS_symm : S.IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, hR_inv_symm.eq, hA_symm.eq, ← Matrix.mul_assoc]
  let hS : S.IsHermitian := isHermitian_iff_isSymm.mpr hS_symm
  have hRBR : R⁻¹ * B * R⁻¹ = 1 := by
    calc
      R⁻¹ * B * R⁻¹ = R⁻¹ * (R * R) * R⁻¹ := by rw [← hRR]
      _ = (R⁻¹ * R) * (R * R⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [nonsing_inv_mul R hR_det, mul_nonsing_inv R hR_det, Matrix.mul_one]
  have hS_sub : S - 1 = R⁻¹ * (W * T⁻¹ * W - α • 1) * R⁻¹ := by
    have hAB : A - B = W * T⁻¹ * W - α • 1 := add_sub_add_left_eq_sub _ _ _
    calc
      S - 1 = R⁻¹ * A * R⁻¹ - R⁻¹ * B * R⁻¹ := by rw [hRBR]
      _ = R⁻¹ * (A - B) * R⁻¹ := by simp only [Matrix.mul_sub, Matrix.sub_mul]
      _ = R⁻¹ * (W * T⁻¹ * W - α • 1) * R⁻¹ := by rw [hAB]
  let U : Matrix.unitaryGroup I ℝ := hS.eigenvectorUnitary
  have hS_sub_diag :
      S - 1 =
        (U : Matrix I I ℝ) * diagonal (fun i ↦ hS.eigenvalues i - 1) *
          star (U : Matrix I I ℝ) := by
    have h1 : (1 : Matrix I I ℝ) = (U : Matrix I I ℝ) * diagonal 1 * star (U : Matrix I I ℝ) := by
      simp
    conv_lhs => rw [unitary_conj_eq_of_isHermitian hS, h1]
    exact unitary_conj_sub_diagonal U hS.eigenvalues 1
  let s := {i : I // hS.eigenvalues i ≠ 1}
  let r : ℕ := Fintype.card s
  have hr_eq : r = (W * T⁻¹ * W - α • 1).rank := by
    have hrank1 : (S - 1).rank = (W * T⁻¹ * W - α • 1).rank := by
      rw [hS_sub, Matrix.rank_mul_eq_left_of_isUnit_det R⁻¹ _ hR_inv_det,
        Matrix.rank_mul_eq_right_of_isUnit_det R⁻¹ _ hR_inv_det]
    have hrank2 : (S - 1).rank = r := by
      rw [hS_sub_diag, Matrix.rank_mul_eq_left_of_isUnit_det _ _ (isUnit_star_unitary_det U),
        Matrix.rank_mul_eq_right_of_isUnit_det _ _ (isUnit_unitary_det U), Matrix.rank_diagonal]
      simp [r, s, sub_eq_zero]
    exact hrank2.symm.trans hrank1
  let e : Fin r ≃ s := (Fintype.equivFin s).symm
  let v : Fin r → (I → ℝ) := fun j ↦ ⇑(hS.eigenvectorBasis (e j))
  let x : Fin r → (I → ℝ) := fun j ↦ R⁻¹ *ᵥ v j
  let ζ : Fin r → ℝ := fun j ↦ hS.eigenvalues (e j)
  have hv_li : LinearIndependent ℝ v := by
    have hob : LinearIndependent ℝ (fun i : I ↦ (hS.eigenvectorBasis i : EuclideanSpace ℝ I)) :=
      hS.eigenvectorBasis.orthonormal.linearIndependent
    have hpi : LinearIndependent ℝ (fun i : I ↦ ⇑(hS.eigenvectorBasis i)) :=
      hob.map' (WithLp.linearEquiv 2 ℝ (I → ℝ)).toLinearMap
        (LinearEquiv.ker (WithLp.linearEquiv 2 ℝ (I → ℝ)))
    exact hpi.comp (fun j : Fin r ↦ (e j).1) (Subtype.val_injective.comp e.injective)
  have hx_li : LinearIndependent ℝ x :=
    hv_li.map' R⁻¹.mulVecLin
      (LinearMap.ker_eq_bot.mpr (mulVec_injective_iff_isUnit.mpr hR_inv_unit))
  have hζ_eig : ∀ j : Fin r, ζ j ≠ 1 ∧ A *ᵥ x j = ζ j • (B *ᵥ x j) := fun j ↦ by
    refine ⟨(e j).2, ?_⟩
    have hSv : S *ᵥ v j = ζ j • v j := hS.mulVec_eigenvectorBasis (e j)
    have hmul := congr_arg (R *ᵥ ·) hSv
    have hlhs : R *ᵥ (S *ᵥ v j) = A *ᵥ x j := by
      simp only [S, x, mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv R hR_det,
        Matrix.one_mul]
    have hrhs : R *ᵥ (ζ j • v j) = ζ j • (B *ᵥ x j) := by
      rw [mulVec_smul]
      congr 1
      calc
        R *ᵥ v j = (R * 1) *ᵥ v j := by rw [Matrix.mul_one]
        _ = (R * (R * R⁻¹)) *ᵥ v j := by rw [mul_nonsing_inv R hR_det]
        _ = ((R * R) * R⁻¹) *ᵥ v j := by rw [Matrix.mul_assoc]
        _ = B *ᵥ x j := by rw [hRR, mulVec_mulVec]
    rwa [hlhs, hrhs] at hmul
  exact ⟨r, x, ζ, hr_eq, hx_li, hζ_eig,
    (linearIndependent_vbpCase1Eigvec_sumElim_vbpCase2Eigvec hW hT hα hγ hμ hx_li hζ_eig).2.2⟩

end LinearIndependenceAndMaxRank

end Papers.arxiv_2608_29985
