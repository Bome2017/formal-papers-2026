module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingkai Zhang, Xing-Long Lyu, Tiexiang Li,
   Wen-Wei Lin, "An Efficient Parity-Blocked Method for Band-Structure Computation of 3D
   Anisotropic Phononic Crystals", arXiv:2606.03599v1, https://arxiv.org/abs/2606.03599. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2606_03599.ParityOperatorAlgebra

import Mathlib.Algebra.DirectSum.Module
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.Block

/-!
# Parity Projectors, Direct-Sum Decomposition, and Reduced Block GEP

Orthogonal parity projectors `parityProjector`, invariant subspace direct-sum decomposition
`directSum_paritySubspace_isInternal`, invariance under `discreteStiffMat` and nodewise local
operators, reduced block matrices `reducedBlockMat`, generalized eigenpair equivalence
`block_reduced_gep_iff`, characteristic determinant factorization `det_sub_smul_eq_prod_block_det`,
and canonical coordinate-space parity basis `parityBasisMat`.

## Main declarations

- `Papers.arxiv_2606_03599.isHermitian_parityProjector`,
  `Papers.arxiv_2606_03599.parityProjector_mul_self`,
  `Papers.arxiv_2606_03599.parityProjector_mul_of_ne`,
  `Papers.arxiv_2606_03599.sum_parityProjector`,
  `Papers.arxiv_2606_03599.range_mulVecLin_parityProjector`,
  `Papers.arxiv_2606_03599.paritySubspace_orthogonal`,
  `Papers.arxiv_2606_03599.directSum_paritySubspace_isInternal`,
  `Papers.arxiv_2606_03599.discreteStiffMat_mulVec_mem_paritySubspace`,
  `Papers.arxiv_2606_03599.mulVec_mem_paritySubspace_of_isNodewiseLocal`,
  `Papers.arxiv_2606_03599.block_invariance`.
- `Papers.arxiv_2606_03599.reducedBlockMat`,
  `Papers.arxiv_2606_03599.block_reduced_gep_iff`,
  `Papers.arxiv_2606_03599.det_sub_smul_eq_prod_block_det`,
  `Papers.arxiv_2606_03599.exists_generalizedEigenpair_iff_exists_block`,
  `Papers.arxiv_2606_03599.parityBasisIdx`,
  `Papers.arxiv_2606_03599.parityBasisMat`,
  `Papers.arxiv_2606_03599.parityBasisMat_isOrthonormalBasis`.

## Source correspondence

- `main.tex` (`arXiv:2606.03599v1`), Section 4.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2606_03599

open Matrix Complex
open scoped Kronecker

/-! ### 1. Parity Projectors and Orthogonal Direct-Sum Decomposition -/
section BlockInvariance

private lemma toSign_mul_self (a : ParityLabel) : a.toSign * a.toSign = 1 := by cases a <;> simp
private lemma star_toSign (a : ParityLabel) : star a.toSign = a.toSign := by cases a <;> simp
private lemma toSign_add_of_ne {a b : ParityLabel} (hab : a ≠ b) : a.toSign + b.toSign = 0 := by
  cases a <;> cases b <;> simp_all
private lemma toSign_mul_of_ne {a b : ParityLabel} (hab : a ≠ b) : a.toSign * b.toSign = -1 := by
  cases a <;> cases b <;> simp_all

private lemma one_add_smul_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s t : ℂ) (Γ : Matrix ι ι ℂ) (hΓ : Γ * Γ = 1) :
    (1 + s • Γ) * (1 + t • Γ) = (1 + s * t) • (1 : Matrix ι ι ℂ) + (s + t) • Γ := by
  calc (1 + s • Γ) * (1 + t • Γ)
      = (1 : Matrix ι ι ℂ) + s • Γ + t • Γ + (s * t) • (Γ * Γ) := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
            Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm t s, smul_add, add_assoc]
    _ = (1 + s * t) • (1 : Matrix ι ι ℂ) + (s + t) • Γ := by
          rw [hΓ, add_smul, add_smul, one_smul]; abel

private lemma commute_one_add_smul_velParityOp (n₁ n₂ n₃ : ℕ) (s t : ℂ) :
    Commute (1 + s • velParityOp12 n₁ n₂ n₃) (1 + t • velParityOp13 n₁ n₂ n₃) :=
  Commute.add_left (Commute.one_left _) (Commute.smul_left (Commute.add_right
    (Commute.one_right _) (Commute.smul_right (commute_velParityOp12_velParityOp13 n₁ n₂ n₃) _)) _)

/-- Each parity projector `parityProjector n₁ n₂ n₃ σ` is Hermitian. -/
theorem isHermitian_parityProjector (n₁ n₂ n₃ : ℕ) (σ : ParityPair) :
    (parityProjector n₁ n₂ n₃ σ).IsHermitian := by
  change (parityProjector n₁ n₂ n₃ σ)ᴴ = parityProjector n₁ n₂ n₃ σ
  rw [parityProjector_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_add, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    (isHermitian_velParityOp12 n₁ n₂ n₃).eq, (isHermitian_velParityOp13 n₁ n₂ n₃).eq,
    star_toSign, star_toSign, show star (1 / 4 : ℂ) = 1 / 4 by norm_num,
    (commute_one_add_smul_velParityOp n₁ n₂ n₃ σ.1.toSign σ.2.toSign).eq]

/-- Each parity projector `parityProjector n₁ n₂ n₃ σ` is idempotent (`P_σ * P_σ = P_σ`). -/
theorem parityProjector_mul_self (n₁ n₂ n₃ : ℕ) (σ : ParityPair) :
    parityProjector n₁ n₂ n₃ σ * parityProjector n₁ n₂ n₃ σ = parityProjector n₁ n₂ n₃ σ := by
  rw [parityProjector_def]
  set A := 1 + σ.1.toSign • velParityOp12 n₁ n₂ n₃
  set B := 1 + σ.2.toSign • velParityOp13 n₁ n₂ n₃
  have hcomm : Commute A B := commute_one_add_smul_velParityOp n₁ n₂ n₃ σ.1.toSign σ.2.toSign
  have hsqA : A * A = (2 : ℂ) • A := by
    simp only [A]; rw [one_add_smul_mul _ _ _ (velParityOp12_mul_self n₁ n₂ n₃), toSign_mul_self]
    ext i j; simp; ring
  have hsqB : B * B = (2 : ℂ) • B := by
    simp only [B]; rw [one_add_smul_mul _ _ _ (velParityOp13_mul_self n₁ n₂ n₃), toSign_mul_self]
    ext i j; simp; ring
  calc ((1 / 4 : ℂ) • (A * B)) * ((1 / 4 : ℂ) • (A * B))
      = ((1 / 4 : ℂ) * (1 / 4 : ℂ)) • ((A * A) * (B * B)) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
          congr 2; rw [← Matrix.mul_assoc B, hcomm.symm.eq, Matrix.mul_assoc]
    _ = (1 / 4 : ℂ) • (A * B) := by
          rw [hsqA, hsqB]; simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          congr 1; norm_num

/-- Distinct parity projectors are mutually orthogonal (`P_σ * P_{σ'} = 0` for `σ ≠ σ'`). -/
theorem parityProjector_mul_of_ne (n₁ n₂ n₃ : ℕ) {σ σ' : ParityPair} (h : σ ≠ σ') :
    parityProjector n₁ n₂ n₃ σ * parityProjector n₁ n₂ n₃ σ' = 0 := by
  rw [parityProjector_def, parityProjector_def]
  set A₁ := 1 + σ.1.toSign • velParityOp12 n₁ n₂ n₃
  set B₁ := 1 + σ.2.toSign • velParityOp13 n₁ n₂ n₃
  set A₂ := 1 + σ'.1.toSign • velParityOp12 n₁ n₂ n₃
  set B₂ := 1 + σ'.2.toSign • velParityOp13 n₁ n₂ n₃
  have hcomm : Commute B₁ A₂ :=
    (commute_one_add_smul_velParityOp n₁ n₂ n₃ σ'.1.toSign σ.2.toSign).symm
  have hprod : (A₁ * B₁) * (A₂ * B₂) = (A₁ * A₂) * (B₁ * B₂) := by
    simp only [Matrix.mul_assoc]; congr 1; rw [← Matrix.mul_assoc B₁, hcomm.eq, Matrix.mul_assoc]
  have hzero : (A₁ * A₂) * (B₁ * B₂) = 0 := by
    by_cases h1 : σ.1 = σ'.1
    · have h2 : σ.2 ≠ σ'.2 := fun h2 ↦ h (Prod.ext h1 h2)
      simp only [B₁, B₂, one_add_smul_mul _ _ _ (velParityOp13_mul_self n₁ n₂ n₃),
        toSign_mul_of_ne h2, toSign_add_of_ne h2]; simp
    · simp only [A₁, A₂, one_add_smul_mul _ _ _ (velParityOp12_mul_self n₁ n₂ n₃),
        toSign_mul_of_ne h1, toSign_add_of_ne h1]; simp
  simp only [Matrix.smul_mul, Matrix.mul_smul, hprod, hzero, smul_zero]

/-- The four parity projectors form a resolution of the identity (`∑ σ, P_σ = 1`). -/
theorem sum_parityProjector (n₁ n₂ n₃ : ℕ) :
    ∑ σ : ParityPair, parityProjector n₁ n₂ n₃ σ = 1 := by
  have huniv : (Finset.univ : Finset ParityLabel) = {.pos, .neg} := by ext x; cases x <;> simp
  rw [Fintype.sum_prod_type]
  simp only [parityProjector_def, huniv, Finset.sum_pair (by decide : ParityLabel.pos ≠ .neg),
    ParityLabel.toSign_pos, ParityLabel.toSign_neg, one_smul, neg_one_smul]
  rw [← smul_add, ← smul_add, ← smul_add]; ext i j
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.one_mul, Matrix.mul_one, Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply,
    Matrix.one_apply, smul_eq_mul]; ring

/-- `Γ₁₂^{(v)} * P_σ = σ₁₂ • P_σ`. -/
theorem velParityOp12_mul_parityProjector (n₁ n₂ n₃ : ℕ) (σ : ParityPair) :
    velParityOp12 n₁ n₂ n₃ * parityProjector n₁ n₂ n₃ σ =
      σ.1.toSign • parityProjector n₁ n₂ n₃ σ := by
  rw [parityProjector_def, Matrix.mul_smul, ← Matrix.mul_assoc]
  have h1 : velParityOp12 n₁ n₂ n₃ * (1 + σ.1.toSign • velParityOp12 n₁ n₂ n₃) =
      σ.1.toSign • (1 + σ.1.toSign • velParityOp12 n₁ n₂ n₃) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, velParityOp12_mul_self, smul_add,
      smul_smul, toSign_mul_self, one_smul, add_comm]
  rw [h1, Matrix.smul_mul, smul_comm]

/-- `Γ₁₃^{(v)} * P_σ = σ₁₃ • P_σ`. -/
theorem velParityOp13_mul_parityProjector (n₁ n₂ n₃ : ℕ) (σ : ParityPair) :
    velParityOp13 n₁ n₂ n₃ * parityProjector n₁ n₂ n₃ σ =
      σ.2.toSign • parityProjector n₁ n₂ n₃ σ := by
  rw [parityProjector_def, Matrix.mul_smul, ← Matrix.mul_assoc]
  have hcomm : velParityOp13 n₁ n₂ n₃ * (1 + σ.1.toSign • velParityOp12 n₁ n₂ n₃) =
      (1 + σ.1.toSign • velParityOp12 n₁ n₂ n₃) * velParityOp13 n₁ n₂ n₃ := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul,
      Matrix.smul_mul, (commute_velParityOp12_velParityOp13 n₁ n₂ n₃).eq]
  have h2 : velParityOp13 n₁ n₂ n₃ * (1 + σ.2.toSign • velParityOp13 n₁ n₂ n₃) =
      σ.2.toSign • (1 + σ.2.toSign • velParityOp13 n₁ n₂ n₃) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, velParityOp13_mul_self, smul_add,
      smul_smul, toSign_mul_self, one_smul, add_comm]
  rw [hcomm, Matrix.mul_assoc, h2, Matrix.mul_smul, smul_comm]

/-- Every vector in the image of `parityProjector n₁ n₂ n₃ σ` belongs to
`paritySubspace n₁ n₂ n₃ σ`. -/
theorem parityProjector_mulVec_mem (n₁ n₂ n₃ : ℕ) (σ : ParityPair)
    (v : VelIdx n₁ n₂ n₃ → ℂ) : parityProjector n₁ n₂ n₃ σ *ᵥ v ∈ paritySubspace n₁ n₂ n₃ σ := by
  rw [mem_paritySubspace_iff]
  exact ⟨by rw [Matrix.mulVec_mulVec, velParityOp12_mul_parityProjector, Matrix.smul_mulVec],
    by rw [Matrix.mulVec_mulVec, velParityOp13_mul_parityProjector, Matrix.smul_mulVec]⟩

/-- Vectors in `paritySubspace n₁ n₂ n₃ σ` are fixed by `parityProjector n₁ n₂ n₃ σ`. -/
theorem parityProjector_mulVec_eq_self (n₁ n₂ n₃ : ℕ) {σ : ParityPair}
    {v : VelIdx n₁ n₂ n₃ → ℂ} (hv : v ∈ paritySubspace n₁ n₂ n₃ σ) :
    parityProjector n₁ n₂ n₃ σ *ᵥ v = v := by
  rw [mem_paritySubspace_iff] at hv
  rw [parityProjector_def, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
  have h2 : (1 + σ.2.toSign • velParityOp13 n₁ n₂ n₃) *ᵥ v = (2 : ℂ) • v := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hv.2, smul_smul,
      toSign_mul_self, one_smul, ← two_smul ℂ]
  have h1 : (1 + σ.1.toSign • velParityOp12 n₁ n₂ n₃) *ᵥ v = (2 : ℂ) • v := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hv.1, smul_smul,
      toSign_mul_self, one_smul, ← two_smul ℂ]
  rw [h2, Matrix.mulVec_smul, h1, smul_smul, smul_smul]; norm_num

/-- `parityProjector n₁ n₂ n₃ σ` annihilates vectors in `paritySubspace n₁ n₂ n₃ σ'` when
`σ ≠ σ'`. -/
theorem parityProjector_mulVec_eq_zero_of_mem_ne (n₁ n₂ n₃ : ℕ) {σ σ' : ParityPair}
    (h : σ ≠ σ') {v : VelIdx n₁ n₂ n₃ → ℂ} (hv : v ∈ paritySubspace n₁ n₂ n₃ σ') :
    parityProjector n₁ n₂ n₃ σ *ᵥ v = 0 := by
  rw [← parityProjector_mulVec_eq_self n₁ n₂ n₃ hv, Matrix.mulVec_mulVec,
    parityProjector_mul_of_ne n₁ n₂ n₃ h, Matrix.zero_mulVec]

/-- The range of `parityProjector n₁ n₂ n₃ σ` equals `paritySubspace n₁ n₂ n₃ σ`. -/
theorem range_mulVecLin_parityProjector (n₁ n₂ n₃ : ℕ) (σ : ParityPair) :
    LinearMap.range (Matrix.mulVecLin (parityProjector n₁ n₂ n₃ σ)) =
      paritySubspace n₁ n₂ n₃ σ := by
  ext v; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
  exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ parityProjector_mulVec_mem n₁ n₂ n₃ σ w,
    fun hv ↦ ⟨v, parityProjector_mulVec_eq_self n₁ n₂ n₃ hv⟩⟩

/-- Distinct parity subspaces are orthogonal with respect to `star u ⬝ᵥ v`. -/
theorem paritySubspace_orthogonal (n₁ n₂ n₃ : ℕ) {σ σ' : ParityPair} (h : σ ≠ σ')
    {u v : VelIdx n₁ n₂ n₃ → ℂ} (hu : u ∈ paritySubspace n₁ n₂ n₃ σ)
    (hv : v ∈ paritySubspace n₁ n₂ n₃ σ') : star u ⬝ᵥ v = 0 := by
  calc star u ⬝ᵥ v = star (parityProjector n₁ n₂ n₃ σ *ᵥ u) ⬝ᵥ v := by
          rw [parityProjector_mulVec_eq_self n₁ n₂ n₃ hu]
    _ = (star u ᵥ* (parityProjector n₁ n₂ n₃ σ)ᴴ) ⬝ᵥ v := by rw [Matrix.star_mulVec]
    _ = star u ⬝ᵥ ((parityProjector n₁ n₂ n₃ σ)ᴴ *ᵥ v) := (Matrix.dotProduct_mulVec _ _ _).symm
    _ = 0 := by
        rw [(isHermitian_parityProjector n₁ n₂ n₃ σ).eq,
          parityProjector_mulVec_eq_zero_of_mem_ne n₁ n₂ n₃ h hv, dotProduct_zero]

/-- The parity subspaces form an internal direct sum decomposition of `VelIdx n₁ n₂ n₃ → ℂ`. -/
theorem directSum_paritySubspace_isInternal (n₁ n₂ n₃ : ℕ) :
    DirectSum.IsInternal (paritySubspace n₁ n₂ n₃) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [iSupIndep_def]; intro σ; rw [Submodule.disjoint_def]; intro v hv1 hv2
    have hker : (⨆ (σ' : ParityPair) (_ : σ' ≠ σ), paritySubspace n₁ n₂ n₃ σ') ≤
        LinearMap.ker (Matrix.mulVecLin (parityProjector n₁ n₂ n₃ σ)) := by
      refine iSup₂_le fun σ' hne w hw ↦ ?_
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      exact parityProjector_mulVec_eq_zero_of_mem_ne n₁ n₂ n₃ hne.symm hw
    have hzero : parityProjector n₁ n₂ n₃ σ *ᵥ v = 0 := by
      simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply] using hker hv2
    rw [← parityProjector_mulVec_eq_self n₁ n₂ n₃ hv1, hzero]
  · rw [eq_top_iff]; intro v _
    have hsum : v = ∑ σ : ParityPair, parityProjector n₁ n₂ n₃ σ *ᵥ v := by
      rw [← Matrix.sum_mulVec, sum_parityProjector, Matrix.one_mulVec]
    rw [hsum]; exact Submodule.sum_mem _ fun σ _ ↦
      Submodule.mem_iSup_of_mem σ (parityProjector_mulVec_mem n₁ n₂ n₃ σ v)

/-- Any operator commuting with `velParityOp12` and `velParityOp13` commutes with every
`parityProjector n₁ n₂ n₃ σ`. -/
theorem commute_parityProjector_of_commute_velParityOp (n₁ n₂ n₃ : ℕ)
    {A : Matrix (VelIdx n₁ n₂ n₃) (VelIdx n₁ n₂ n₃) ℂ}
    (h12 : Commute A (velParityOp12 n₁ n₂ n₃)) (h13 : Commute A (velParityOp13 n₁ n₂ n₃))
    (σ : ParityPair) : Commute A (parityProjector n₁ n₂ n₃ σ) := by
  rw [parityProjector_def]
  exact Commute.smul_right (Commute.mul_right
    (Commute.add_right (Commute.one_right A) (Commute.smul_right h12 _))
    (Commute.add_right (Commute.one_right A) (Commute.smul_right h13 _))) _

/-- `discreteStiffMat` commutes with every `parityProjector n₁ n₂ n₃ σ` on even grids when `C_h`
is nodewise local. -/
theorem discreteStiffMat_comm_parityProjector (n₁ n₂ n₃ : ℕ)
    (hn₁ : Even n₁) (hn₂ : Even n₂) (hn₃ : Even n₃)
    (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (h φ : Fin 3 → ℝ)
    {C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ} (hC : IsNodewiseLocal C_h)
    (σ : ParityPair) :
    Commute (discreteStiffMat n₁ n₂ n₃ A_lat h φ C_h) (parityProjector n₁ n₂ n₃ σ) :=
  commute_parityProjector_of_commute_velParityOp n₁ n₂ n₃
    (discreteStiffMat_comm_velParityOp12 n₁ n₂ n₃ hn₁ hn₂ A_lat h φ hC)
    (discreteStiffMat_comm_velParityOp13 n₁ n₂ n₃ hn₁ hn₃ A_lat h φ hC) σ

/-- A nodewise local matrix on `VelIdx` commutes with every `parityProjector n₁ n₂ n₃ σ`. -/
theorem commute_parityProjector_of_isNodewiseLocal (n₁ n₂ n₃ : ℕ)
    {M_h : Matrix (VelIdx n₁ n₂ n₃) (VelIdx n₁ n₂ n₃) ℂ} (hM : IsNodewiseLocal M_h)
    (σ : ParityPair) : Commute M_h (parityProjector n₁ n₂ n₃ σ) :=
  commute_parityProjector_of_commute_velParityOp n₁ n₂ n₃
    (velParityOp12_comm_of_isNodewiseLocal n₁ n₂ n₃ hM).symm
    (velParityOp13_comm_of_isNodewiseLocal n₁ n₂ n₃ hM).symm σ

/-- Any parity subspace is invariant under a matrix commuting with `parityProjector`. -/
theorem mulVec_mem_paritySubspace_of_commute_projector (n₁ n₂ n₃ : ℕ) (σ : ParityPair)
    {A : Matrix (VelIdx n₁ n₂ n₃) (VelIdx n₁ n₂ n₃) ℂ}
    (hAP : Commute A (parityProjector n₁ n₂ n₃ σ)) {v : VelIdx n₁ n₂ n₃ → ℂ}
    (hv : v ∈ paritySubspace n₁ n₂ n₃ σ) : A *ᵥ v ∈ paritySubspace n₁ n₂ n₃ σ := by
  rw [← range_mulVecLin_parityProjector, LinearMap.mem_range]; refine ⟨A *ᵥ v, ?_⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hAP.symm.eq, ← Matrix.mulVec_mulVec,
    parityProjector_mulVec_eq_self n₁ n₂ n₃ hv]

/-- `paritySubspace n₁ n₂ n₃ σ` is invariant under `discreteStiffMat` on even grids when `C_h`
is nodewise local. -/
theorem discreteStiffMat_mulVec_mem_paritySubspace (n₁ n₂ n₃ : ℕ)
    (hn₁ : Even n₁) (hn₂ : Even n₂) (hn₃ : Even n₃)
    (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (h φ : Fin 3 → ℝ)
    {C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ} (hC : IsNodewiseLocal C_h)
    {σ : ParityPair} {v : VelIdx n₁ n₂ n₃ → ℂ} (hv : v ∈ paritySubspace n₁ n₂ n₃ σ) :
    discreteStiffMat n₁ n₂ n₃ A_lat h φ C_h *ᵥ v ∈ paritySubspace n₁ n₂ n₃ σ :=
  mulVec_mem_paritySubspace_of_commute_projector n₁ n₂ n₃ σ
    (discreteStiffMat_comm_parityProjector n₁ n₂ n₃ hn₁ hn₂ hn₃ A_lat h φ hC σ) hv

/-- `paritySubspace n₁ n₂ n₃ σ` is invariant under any nodewise local matrix on `VelIdx`. -/
theorem mulVec_mem_paritySubspace_of_isNodewiseLocal (n₁ n₂ n₃ : ℕ)
    {M_h : Matrix (VelIdx n₁ n₂ n₃) (VelIdx n₁ n₂ n₃) ℂ} (hM : IsNodewiseLocal M_h)
    {σ : ParityPair} {v : VelIdx n₁ n₂ n₃ → ℂ} (hv : v ∈ paritySubspace n₁ n₂ n₃ σ) :
    M_h *ᵥ v ∈ paritySubspace n₁ n₂ n₃ σ :=
  mulVec_mem_paritySubspace_of_commute_projector n₁ n₂ n₃ σ
    (commute_parityProjector_of_isNodewiseLocal n₁ n₂ n₃ hM σ) hv

/-- Theorem 4.1 (`thm:block_invariance`): on even grids with nodewise local `C_h` and `M_h`,
`discreteStiffMat` and `M_h` commute with both lifted parity operators, the velocity space
decomposes into the internal direct sum of the four mutually orthogonal parity eigenspaces, and
each subspace is invariant under `discreteStiffMat` and `M_h`. -/
theorem block_invariance (n₁ n₂ n₃ : ℕ) (hn₁ : Even n₁) (hn₂ : Even n₂) (hn₃ : Even n₃)
    (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (h φ : Fin 3 → ℝ)
    {C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ} (hC : IsNodewiseLocal C_h)
    {M_h : Matrix (VelIdx n₁ n₂ n₃) (VelIdx n₁ n₂ n₃) ℂ} (hM : IsNodewiseLocal M_h) :
    (Commute (discreteStiffMat n₁ n₂ n₃ A_lat h φ C_h) (velParityOp12 n₁ n₂ n₃) ∧
      Commute (discreteStiffMat n₁ n₂ n₃ A_lat h φ C_h) (velParityOp13 n₁ n₂ n₃)) ∧
    (Commute M_h (velParityOp12 n₁ n₂ n₃) ∧ Commute M_h (velParityOp13 n₁ n₂ n₃)) ∧
    DirectSum.IsInternal (paritySubspace n₁ n₂ n₃) ∧
    (∀ {σ σ' : ParityPair}, σ ≠ σ' → ∀ {u v : VelIdx n₁ n₂ n₃ → ℂ},
      u ∈ paritySubspace n₁ n₂ n₃ σ → v ∈ paritySubspace n₁ n₂ n₃ σ' → star u ⬝ᵥ v = 0) ∧
    (∀ (σ : ParityPair) (v : VelIdx n₁ n₂ n₃ → ℂ), v ∈ paritySubspace n₁ n₂ n₃ σ →
      discreteStiffMat n₁ n₂ n₃ A_lat h φ C_h *ᵥ v ∈ paritySubspace n₁ n₂ n₃ σ ∧
      M_h *ᵥ v ∈ paritySubspace n₁ n₂ n₃ σ) :=
  ⟨⟨discreteStiffMat_comm_velParityOp12 n₁ n₂ n₃ hn₁ hn₂ A_lat h φ hC,
    discreteStiffMat_comm_velParityOp13 n₁ n₂ n₃ hn₁ hn₃ A_lat h φ hC⟩,
   ⟨(velParityOp12_comm_of_isNodewiseLocal n₁ n₂ n₃ hM).symm,
    (velParityOp13_comm_of_isNodewiseLocal n₁ n₂ n₃ hM).symm⟩,
   directSum_paritySubspace_isInternal n₁ n₂ n₃,
   fun hne _ _ hu hv ↦ paritySubspace_orthogonal n₁ n₂ n₃ hne hu hv,
   fun _ _ hv ↦ ⟨discreteStiffMat_mulVec_mem_paritySubspace n₁ n₂ n₃ hn₁ hn₂ hn₃ A_lat h φ hC hv,
     mulVec_mem_paritySubspace_of_isNodewiseLocal n₁ n₂ n₃ hM hv⟩⟩

end BlockInvariance

/-! ### 2. Reduced Block Generalized Eigenvalue Problems -/
section ReducedBlockGEP

/-- Galerkin-projected block matrix `Qᴴ * A * Q` on a subspace basis matrix `Q`. -/
def reducedBlockMat {α β R : Type*} [Fintype α] [Star R] [Mul R] [AddCommMonoid R]
    (A : Matrix α α R) (Q : Matrix α β R) : Matrix β β R := Qᴴ * A * Q
/-- Definitional unfolding of `reducedBlockMat`. -/
lemma reducedBlockMat_def {α β R : Type*} [Fintype α] [Star R] [Mul R] [AddCommMonoid R]
    (A : Matrix α α R) (Q : Matrix α β R) : reducedBlockMat A Q = Qᴴ * A * Q := by rfl
/-- Entrywise evaluation of `reducedBlockMat`. -/
@[simp] lemma reducedBlockMat_apply {α β R : Type*} [Fintype α] [Star R] [Mul R] [AddCommMonoid R]
    (A : Matrix α α R) (Q : Matrix α β R) (i j : β) :
    reducedBlockMat A Q i j = (Qᴴ * A * Q) i j := by rfl

/-- If `A` is Hermitian, then `reducedBlockMat A Q` is Hermitian. -/
theorem isHermitian_reducedBlockMat {α β R : Type*} [Fintype α] [Semiring R] [StarRing R]
    {A : Matrix α α R} (hA : A.IsHermitian) (Q : Matrix α β R) :
    (reducedBlockMat A Q).IsHermitian := by
  change (reducedBlockMat A Q)ᴴ = reducedBlockMat A Q
  rw [reducedBlockMat_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]

private lemma eq_of_mulVec_eq {α β R : Type*} [Fintype β] [NonAssocSemiring R]
    {M N : Matrix α β R} (h : ∀ v, M *ᵥ v = N *ᵥ v) : M = N := by
  classical
  ext i j
  simpa [Matrix.mulVec_single_one] using congr_fun (h (Pi.single j 1)) i

/-- If `Q : Matrix (VelIdx n₁ n₂ n₃) κ ℂ` has orthonormal columns (`Qᴴ * Q = 1`) and range
equal to `paritySubspace n₁ n₂ n₃ σ`, then `Q * Qᴴ = parityProjector n₁ n₂ n₃ σ`. -/
theorem parityProjector_eq_mul_conjTranspose {n₁ n₂ n₃ : ℕ} {κ : Type*}
    [Fintype κ] [DecidableEq κ] (σ : ParityPair)
    {Q : Matrix (VelIdx n₁ n₂ n₃) κ ℂ} (hQ_orth : Qᴴ * Q = 1)
    (hQ_range : LinearMap.range Q.mulVecLin = paritySubspace n₁ n₂ n₃ σ) :
    Q * Qᴴ = parityProjector n₁ n₂ n₃ σ := by
  refine eq_of_mulVec_eq fun v ↦ ?_
  set P := parityProjector n₁ n₂ n₃ σ; set u := P *ᵥ v; set w := v - P *ᵥ v
  have hu_mem : u ∈ paritySubspace n₁ n₂ n₃ σ := parityProjector_mulVec_mem n₁ n₂ n₃ σ v
  rw [← hQ_range, LinearMap.mem_range] at hu_mem; rcases hu_mem with ⟨y, hy⟩
  rw [Matrix.mulVecLin_apply] at hy
  have hu_eq : (Q * Qᴴ) *ᵥ u = u := by
    rw [← hy, ← Matrix.mulVec_mulVec (Q *ᵥ y) Q Qᴴ, Matrix.mulVec_mulVec y Qᴴ Q,
      hQ_orth, Matrix.one_mulVec]
  have hPw : P *ᵥ w = 0 := by
    simp only [w, Matrix.mulVec_sub, Matrix.mulVec_mulVec]; change P *ᵥ v - (P * P) *ᵥ v = 0
    rw [parityProjector_mul_self, sub_self]
  have hQhw : Qᴴ *ᵥ w = 0 := by
    ext k
    have hcol_mem : Q.col k ∈ paritySubspace n₁ n₂ n₃ σ := by
      rw [← hQ_range, LinearMap.mem_range]
      exact ⟨Pi.single k 1, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]⟩
    have hdot : (Qᴴ *ᵥ w) k = star (Q.col k) ⬝ᵥ w := by
      simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.col_apply]
    rw [hdot]
    calc
      star (Q.col k) ⬝ᵥ w = star (P *ᵥ Q.col k) ⬝ᵥ w := by
        rw [parityProjector_mulVec_eq_self n₁ n₂ n₃ hcol_mem]
      _ = (star (Q.col k) ᵥ* Pᴴ) ⬝ᵥ w := by rw [Matrix.star_mulVec]
      _ = star (Q.col k) ⬝ᵥ (Pᴴ *ᵥ w) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = 0 := by rw [(isHermitian_parityProjector n₁ n₂ n₃ σ).eq, hPw, dotProduct_zero]
  have hw_eq : (Q * Qᴴ) *ᵥ w = 0 := by rw [← Matrix.mulVec_mulVec, hQhw, Matrix.mulVec_zero]
  rw [show v = u + w by simp [u, w], Matrix.mulVec_add, hu_eq, hw_eq, add_zero]

private lemma parityProjector_mul_basis {n₁ n₂ n₃ : ℕ} {κ : Type*}
    [Fintype κ] [DecidableEq κ] (σ : ParityPair) {Q : Matrix (VelIdx n₁ n₂ n₃) κ ℂ}
    (hQ_orth : Qᴴ * Q = 1) (hQ_range : LinearMap.range Q.mulVecLin = paritySubspace n₁ n₂ n₃ σ) :
    parityProjector n₁ n₂ n₃ σ * Q = Q := by
  rw [← parityProjector_eq_mul_conjTranspose σ hQ_orth hQ_range, Matrix.mul_assoc, hQ_orth,
    Matrix.mul_one]

private lemma conjTranspose_basis_mul_parityProjector {n₁ n₂ n₃ : ℕ} {κ : Type*}
    [Fintype κ] [DecidableEq κ] (σ : ParityPair) {Q : Matrix (VelIdx n₁ n₂ n₃) κ ℂ}
    (hQ_orth : Qᴴ * Q = 1) (hQ_range : LinearMap.range Q.mulVecLin = paritySubspace n₁ n₂ n₃ σ) :
    Qᴴ * parityProjector n₁ n₂ n₃ σ = Qᴴ := by
  have h := congr_arg Matrix.conjTranspose (parityProjector_mul_basis σ hQ_orth hQ_range)
  rwa [Matrix.conjTranspose_mul, (isHermitian_parityProjector n₁ n₂ n₃ σ).eq] at h

/-- Equivalence between the reduced generalized eigenvalue problem on block `σ` and the
full-space generalized eigenvalue problem on `Q *ᵥ y`. -/
theorem block_reduced_gep_iff {n₁ n₂ n₃ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (σ : ParityPair) {Q : Matrix (VelIdx n₁ n₂ n₃) κ ℂ}
    (hQ_orth : Qᴴ * Q = 1) (hQ_range : LinearMap.range Q.mulVecLin = paritySubspace n₁ n₂ n₃ σ)
    {A M : Matrix (VelIdx n₁ n₂ n₃) (VelIdx n₁ n₂ n₃) ℂ}
    (hAP : Commute A (parityProjector n₁ n₂ n₃ σ))
    (hMP : Commute M (parityProjector n₁ n₂ n₃ σ)) (lam : ℂ) (y : κ → ℂ) :
    IsGeneralizedEigenpair (Qᴴ * A * Q) (Qᴴ * M * Q) lam y ↔
      IsGeneralizedEigenpair A M lam (Q *ᵥ y) := by
  rw [isGeneralizedEigenpair_iff, isGeneralizedEigenpair_iff]
  have hne : y ≠ 0 ↔ Q *ᵥ y ≠ 0 := by
    refine ⟨fun hy hQy ↦ hy ?_, fun hQy hy ↦ hQy (by rw [hy, Matrix.mulVec_zero])⟩
    rw [← Matrix.one_mulVec y, ← hQ_orth, ← Matrix.mulVec_mulVec, hQy, Matrix.mulVec_zero]
  have hQQ := parityProjector_eq_mul_conjTranspose σ hQ_orth hQ_range
  have hPQ := parityProjector_mul_basis σ hQ_orth hQ_range
  refine and_congr hne ⟨fun hred ↦ ?_, fun hfull ↦ ?_⟩
  · have hmul := congr_arg (Q *ᵥ ·) hred
    simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hQQ] at hmul
    rw [hAP.symm.eq, Matrix.mul_assoc A _ Q, hPQ, hMP.symm.eq, Matrix.mul_assoc M _ Q, hPQ,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hmul; exact hmul
  · have hmul := congr_arg (Qᴴ *ᵥ ·) hfull
    simpa only [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc] using hmul

/-- Reduced-block form of `block_reduced_gep_iff` phrased via `reducedBlockMat`. -/
theorem reducedBlockMat_gep_iff {n₁ n₂ n₃ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (σ : ParityPair) {Q : Matrix (VelIdx n₁ n₂ n₃) κ ℂ}
    (hQ_orth : Qᴴ * Q = 1) (hQ_range : LinearMap.range Q.mulVecLin = paritySubspace n₁ n₂ n₃ σ)
    {A M : Matrix (VelIdx n₁ n₂ n₃) (VelIdx n₁ n₂ n₃) ℂ}
    (hAP : Commute A (parityProjector n₁ n₂ n₃ σ))
    (hMP : Commute M (parityProjector n₁ n₂ n₃ σ)) (lam : ℂ) (y : κ → ℂ) :
    IsGeneralizedEigenpair (reducedBlockMat A Q) (reducedBlockMat M Q) lam y ↔
      IsGeneralizedEigenpair A M lam (Q *ᵥ y) := by
  rw [reducedBlockMat_def, reducedBlockMat_def]
  exact block_reduced_gep_iff σ hQ_orth hQ_range hAP hMP lam y

/-- Determinant factorization
`det (A - lam • M) = ∏ σ, det (Q_σᴴ * A * Q_σ - lam • Q_σᴴ * M * Q_σ)` for any collection of
orthonormal parity-block basis matrices `Q_σ`. -/
theorem det_sub_smul_eq_prod_block_det {n₁ n₂ n₃ : ℕ} {ι : ParityPair → Type*}
    [∀ σ, Fintype (ι σ)] [∀ σ, DecidableEq (ι σ)]
    (Q : ∀ σ : ParityPair, Matrix (VelIdx n₁ n₂ n₃) (ι σ) ℂ)
    (hQ_orth : ∀ σ, (Q σ)ᴴ * Q σ = 1)
    (hQ_range : ∀ σ, LinearMap.range (Q σ).mulVecLin = paritySubspace n₁ n₂ n₃ σ)
    {A M : Matrix (VelIdx n₁ n₂ n₃) (VelIdx n₁ n₂ n₃) ℂ}
    (hAP : ∀ σ, Commute A (parityProjector n₁ n₂ n₃ σ))
    (hMP : ∀ σ, Commute M (parityProjector n₁ n₂ n₃ σ)) (lam : ℂ) :
    (A - lam • M).det =
      ∏ σ : ParityPair, ((Q σ)ᴴ * A * Q σ - lam • ((Q σ)ᴴ * M * Q σ)).det := by
  let Qall : Matrix (VelIdx n₁ n₂ n₃) (Σ σ : ParityPair, ι σ) ℂ :=
    Matrix.of fun v p ↦ Q p.1 v p.2
  have hcross_orth : ∀ {σ σ' : ParityPair}, σ ≠ σ' → (Q σ)ᴴ * Q σ' = 0 := by
    intro σ σ' hne
    calc
      (Q σ)ᴴ * Q σ' = ((Q σ)ᴴ * parityProjector n₁ n₂ n₃ σ) *
          (parityProjector n₁ n₂ n₃ σ' * Q σ') := by
        rw [conjTranspose_basis_mul_parityProjector σ (hQ_orth σ) (hQ_range σ),
          parityProjector_mul_basis σ' (hQ_orth σ') (hQ_range σ')]
      _ = (Q σ)ᴴ * (parityProjector n₁ n₂ n₃ σ * parityProjector n₁ n₂ n₃ σ') * Q σ' := by
        simp only [Matrix.mul_assoc]
      _ = 0 := by rw [parityProjector_mul_of_ne n₁ n₂ n₃ hne, Matrix.mul_zero, Matrix.zero_mul]
  have hQall_orth : Qallᴴ * Qall = 1 := by
    ext ⟨σ, j⟩ ⟨σ', j'⟩
    have hentry : (Qallᴴ * Qall) ⟨σ, j⟩ ⟨σ', j'⟩ = ((Q σ)ᴴ * Q σ') j j' := by
      simp [Qall, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hentry]; by_cases hσ : σ = σ'
    · subst hσ; rw [hQ_orth σ]; simp [Matrix.one_apply]
    · rw [hcross_orth hσ]; simp [hσ]
  have hQall_co : Qall * Qallᴴ = 1 := by
    ext v w
    have hsum : (Qall * Qallᴴ) v w = ∑ σ : ParityPair, (Q σ * (Q σ)ᴴ) v w := by
      rw [Matrix.mul_apply, Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun σ _ ↦ by
        simp [Qall, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hsum]; simp_rw [parityProjector_eq_mul_conjTranspose _ (hQ_orth _) (hQ_range _)]
    rw [← Matrix.sum_apply, sum_parityProjector]
  have hblock : Qallᴴ * (A - lam • M) * Qall =
      Matrix.blockDiagonal' fun σ ↦ (Q σ)ᴴ * (A - lam • M) * Q σ := by
    ext ⟨σ, j⟩ ⟨σ', j'⟩
    have hentry : (Qallᴴ * (A - lam • M) * Qall) ⟨σ, j⟩ ⟨σ', j'⟩ =
        ((Q σ)ᴴ * (A - lam • M) * Q σ') j j' := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Qall]
    rw [hentry, Matrix.blockDiagonal'_apply]; by_cases hσ : σ = σ'
    · subst hσ; simp
    · simp only [hσ, ↓reduceDIte]
      have hcomm : Commute (A - lam • M) (parityProjector n₁ n₂ n₃ σ) :=
        Commute.sub_left (hAP σ) (Commute.smul_left (hMP σ) lam)
      have hzero : (Q σ)ᴴ * (A - lam • M) * Q σ' = 0 := by
        calc
          (Q σ)ᴴ * (A - lam • M) * Q σ' = ((Q σ)ᴴ * parityProjector n₁ n₂ n₃ σ) *
              (A - lam • M) * (parityProjector n₁ n₂ n₃ σ' * Q σ') := by
            rw [conjTranspose_basis_mul_parityProjector σ (hQ_orth σ) (hQ_range σ),
              parityProjector_mul_basis σ' (hQ_orth σ') (hQ_range σ')]
          _ = (Q σ)ᴴ * ((parityProjector n₁ n₂ n₃ σ * (A - lam • M)) *
              parityProjector n₁ n₂ n₃ σ') * Q σ' := by simp only [Matrix.mul_assoc]
          _ = (Q σ)ᴴ * ((A - lam • M) *
              (parityProjector n₁ n₂ n₃ σ * parityProjector n₁ n₂ n₃ σ')) * Q σ' := by
            rw [← hcomm.eq]; simp only [Matrix.mul_assoc]
          _ = 0 := by
            rw [parityProjector_mul_of_ne n₁ n₂ n₃ hσ, Matrix.mul_zero,
              Matrix.mul_zero, Matrix.zero_mul]
      rw [hzero, Matrix.zero_apply]
  rw [← Matrix.det_conj_of_mul_eq_one hQall_orth hQall_co, hblock, Matrix.det_blockDiagonal']
  refine Finset.prod_congr rfl fun σ _ ↦ ?_
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- Spectrum recovery: `(A, M)` admits a generalized eigenpair at `lam` if and only if at least
one parity-reduced block `(Q_σᴴ * A * Q_σ, Q_σᴴ * M * Q_σ)` does. -/
theorem exists_generalizedEigenpair_iff_exists_block {n₁ n₂ n₃ : ℕ} {ι : ParityPair → Type*}
    [∀ σ, Fintype (ι σ)] [∀ σ, DecidableEq (ι σ)]
    (Q : ∀ σ : ParityPair, Matrix (VelIdx n₁ n₂ n₃) (ι σ) ℂ)
    (hQ_orth : ∀ σ, (Q σ)ᴴ * Q σ = 1)
    (hQ_range : ∀ σ, LinearMap.range (Q σ).mulVecLin = paritySubspace n₁ n₂ n₃ σ)
    {A M : Matrix (VelIdx n₁ n₂ n₃) (VelIdx n₁ n₂ n₃) ℂ}
    (hAP : ∀ σ, Commute A (parityProjector n₁ n₂ n₃ σ))
    (hMP : ∀ σ, Commute M (parityProjector n₁ n₂ n₃ σ)) (lam : ℂ) :
    (∃ v : VelIdx n₁ n₂ n₃ → ℂ, IsGeneralizedEigenpair A M lam v) ↔
      ∃ σ : ParityPair, ∃ y : ι σ → ℂ,
        IsGeneralizedEigenpair ((Q σ)ᴴ * A * Q σ) ((Q σ)ᴴ * M * Q σ) lam y := by
  constructor
  · rintro ⟨v, hv⟩; rw [isGeneralizedEigenpair_iff] at hv; rcases hv with ⟨hv_ne, hv_eq⟩
    have hv_sum : v = ∑ σ : ParityPair, parityProjector n₁ n₂ n₃ σ *ᵥ v := by
      rw [← Matrix.sum_mulVec, sum_parityProjector, Matrix.one_mulVec]
    have hex : ∃ σ : ParityPair, parityProjector n₁ n₂ n₃ σ *ᵥ v ≠ 0 := by
      by_contra hnone; push Not at hnone
      exact hv_ne (hv_sum.trans (Finset.sum_eq_zero fun σ _ ↦ hnone σ))
    rcases hex with ⟨σ, hPv_ne⟩
    have hPv_mem := parityProjector_mulVec_mem n₁ n₂ n₃ σ v
    rw [← hQ_range σ, LinearMap.mem_range] at hPv_mem; rcases hPv_mem with ⟨y, hy⟩
    rw [Matrix.mulVecLin_apply] at hy
    have hPv_eq : A *ᵥ (Q σ *ᵥ y) = lam • (M *ᵥ (Q σ *ᵥ y)) := by
      rw [hy]
      calc
        A *ᵥ (parityProjector n₁ n₂ n₃ σ *ᵥ v)
            = parityProjector n₁ n₂ n₃ σ *ᵥ (A *ᵥ v) := by
          rw [Matrix.mulVec_mulVec, (hAP σ).eq, ← Matrix.mulVec_mulVec]
        _ = lam • (M *ᵥ (parityProjector n₁ n₂ n₃ σ *ᵥ v)) := by
          rw [hv_eq, Matrix.mulVec_smul, Matrix.mulVec_mulVec, (hMP σ).symm.eq,
            ← Matrix.mulVec_mulVec]
    refine ⟨σ, y, (block_reduced_gep_iff σ (hQ_orth σ) (hQ_range σ) (hAP σ) (hMP σ) lam y).mpr
      ((isGeneralizedEigenpair_iff A M lam (Q σ *ᵥ y)).mpr ⟨hy ▸ hPv_ne, hPv_eq⟩)⟩
  · rintro ⟨σ, y, hy⟩
    exact ⟨Q σ *ᵥ y, (block_reduced_gep_iff σ (hQ_orth σ) (hQ_range σ) (hAP σ) (hMP σ) lam y).mp hy⟩

/-- Canonical index subtype for the coordinate-space orthonormal basis of `paritySubspace σ`. -/
abbrev parityBasisIdx (n₁ n₂ n₃ : ℕ) (σ : ParityPair) : Type :=
  { p : VelIdx n₁ n₂ n₃ // paritySign12 p.2 = σ.1.toSign ∧ paritySign13 p.2 = σ.2.toSign }

/-- Canonical coordinate-space orthonormal basis matrix for `paritySubspace n₁ n₂ n₃ σ`. -/
def parityBasisMat (n₁ n₂ n₃ : ℕ) (σ : ParityPair) :
    Matrix (VelIdx n₁ n₂ n₃) (parityBasisIdx n₁ n₂ n₃ σ) ℂ :=
  Matrix.of fun v k ↦ if v = k.1 then 1 else 0
/-- Definitional unfolding of `parityBasisMat`. -/
lemma parityBasisMat_def (n₁ n₂ n₃ : ℕ) (σ : ParityPair) :
    parityBasisMat n₁ n₂ n₃ σ = Matrix.of fun v k ↦ if v = k.1 then 1 else 0 := by rfl
/-- Entrywise evaluation of `parityBasisMat`. -/
@[simp] lemma parityBasisMat_apply (n₁ n₂ n₃ : ℕ) (σ : ParityPair)
    (v : VelIdx n₁ n₂ n₃) (k : parityBasisIdx n₁ n₂ n₃ σ) :
    parityBasisMat n₁ n₂ n₃ σ v k = if v = k.1 then 1 else 0 := by rfl

private lemma one_kronecker_diagonal_mulVec_apply {c ι : Type*} [Fintype c] [DecidableEq c]
    [Fintype ι] [DecidableEq ι] (d : ι → ℂ) (v : c × ι → ℂ) (u : c) (x : ι) :
    (((1 : Matrix c c ℂ) ⊗ₖ Matrix.diagonal d) *ᵥ v) (u, x) = d x * v (u, x) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [Matrix.kronecker_apply, Matrix.one_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single u (fun _ _ hu' ↦ by simp [hu'.symm]) (by simp),
    Finset.sum_eq_single x (fun _ _ hx' ↦ by simp [hx'.symm]) (by simp)]; simp

/-- The canonical parity basis matrix `parityBasisMat n₁ n₂ n₃ σ` has orthonormal columns and
range `paritySubspace n₁ n₂ n₃ σ`. -/
theorem parityBasisMat_isOrthonormalBasis (n₁ n₂ n₃ : ℕ) (σ : ParityPair) :
    (parityBasisMat n₁ n₂ n₃ σ)ᴴ * parityBasisMat n₁ n₂ n₃ σ = 1 ∧
      LinearMap.range (parityBasisMat n₁ n₂ n₃ σ).mulVecLin = paritySubspace n₁ n₂ n₃ σ := by
  refine ⟨?_, ?_⟩
  · ext k₁ k₂; rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.conjTranspose_apply, parityBasisMat_apply]
    rw [Finset.sum_eq_single k₁.1 (fun _ _ hv ↦ by simp [hv]) (by simp)]
    by_cases h : k₁ = k₂
    · subst h; simp
    · simp [h, show k₁.1 ≠ k₂.1 from fun heq ↦ h (Subtype.ext heq)]
  · ext v; rw [LinearMap.mem_range, mem_paritySubspace_iff]; simp only [Matrix.mulVecLin_apply]
    have hzero : ∀ (u : Fin 3) (x : Grid3D n₁ n₂ n₃) (y : parityBasisIdx n₁ n₂ n₃ σ → ℂ),
        ¬(paritySign12 x = σ.1.toSign ∧ paritySign13 x = σ.2.toSign) →
        (parityBasisMat n₁ n₂ n₃ σ *ᵥ y) (u, x) = 0 := fun u x y hnot ↦ by
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_zero fun k _ ↦ by
        rw [parityBasisMat_apply]; split_ifs with hk
        · exfalso; have h2 := k.2; rw [← hk] at h2; exact hnot h2
        · exact zero_mul _
    constructor
    · rintro ⟨y, rfl⟩; refine ⟨?_, ?_⟩ <;> ext ⟨u, x⟩
      · rw [velParityOp12_def, parityOp12_def, one_kronecker_diagonal_mulVec_apply,
          Pi.smul_apply, smul_eq_mul]
        by_cases hx : paritySign12 x = σ.1.toSign
        · rw [hx]
        · rw [hzero u x y fun h ↦ hx h.1, mul_zero, mul_zero]
      · rw [velParityOp13_def, parityOp13_def, one_kronecker_diagonal_mulVec_apply,
          Pi.smul_apply, smul_eq_mul]
        by_cases hx : paritySign13 x = σ.2.toSign
        · rw [hx]
        · rw [hzero u x y fun h ↦ hx h.2, mul_zero, mul_zero]
    · rintro ⟨hv1, hv2⟩; refine ⟨fun k ↦ v k.1, ?_⟩; ext ⟨u, x⟩
      by_cases hcond : paritySign12 x = σ.1.toSign ∧ paritySign13 x = σ.2.toSign
      · let k₀ : parityBasisIdx n₁ n₂ n₃ σ := ⟨(u, x), hcond⟩
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single k₀
          (fun k _ hk ↦ by simp [show (u, x) ≠ k.1 from fun h ↦ hk (Subtype.ext h.symm)])
          (by simp)]; simp [k₀]
      · rw [hzero u x (fun k ↦ v k.1) hcond]
        have h1_ux : paritySign12 x * v (u, x) = σ.1.toSign * v (u, x) := by
          simpa [velParityOp12_def, parityOp12_def, one_kronecker_diagonal_mulVec_apply]
            using congr_fun hv1 (u, x)
        have h2_ux : paritySign13 x * v (u, x) = σ.2.toSign * v (u, x) := by
          simpa [velParityOp13_def, parityOp13_def, one_kronecker_diagonal_mulVec_apply]
            using congr_fun hv2 (u, x)
        by_cases h1 : paritySign12 x = σ.1.toSign
        · have hsub : (paritySign13 x - σ.2.toSign) * v (u, x) = 0 := by linear_combination h2_ux
          exact ((mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr fun h2 ↦
            hcond ⟨h1, h2⟩)).symm
        · have hsub : (paritySign12 x - σ.1.toSign) * v (u, x) = 0 := by linear_combination h1_ux
          exact ((mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr h1)).symm

end ReducedBlockGEP

end Papers.arxiv_2606_03599
