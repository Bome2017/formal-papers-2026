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

public import PaperLib.Analysis.Matrix.RectangularSVD
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2606_03599.Defs
public import Papers.arxiv_2606_03599.FourierSymbolBlocks

import TauCeti.Analysis.Matrix.Sqrt

/-!
# Optional Weight Matrix and Local/Global Weighted SVD Factors

Matrix square root `Ψ^{1/2}` and inverse square root `Ψ^{-1/2}`, global block weight `Ψ_ξ`,
local `Ψ`-weighted rectangular SVD factorization `B̂_{ξ,h}(m) = P_{ξ,m} Σ_{ξ,m} Q_{ξ,m}^{H,Ψ}`,
`Ψ`-weighted biorthogonality, and global block-diagonal SVD factors `P_ξ, Σ_ξ, Q_ξ, Q_ξ^{H,Ψ}`.

## Main declarations

- `Papers.arxiv_2606_03599.weightSqrt`, `Papers.arxiv_2606_03599.weightInvSqrt`,
  `Papers.arxiv_2606_03599.globalWeight`, `Papers.arxiv_2606_03599.globalWeight_reindex`.
- `Papers.arxiv_2606_03599.localWeightedSVD`, `Papers.arxiv_2606_03599.localLeftSVD`,
  `Papers.arxiv_2606_03599.localSigmaSVD`,
  `Papers.arxiv_2606_03599.localRightUnweightedSVD`,
  `Papers.arxiv_2606_03599.localRightWeightedSVD`,
  `Papers.arxiv_2606_03599.localRightAdjointSVD`,
  `Papers.arxiv_2606_03599.localSymbolBlock_eq_weightedSVD`,
  `Papers.arxiv_2606_03599.localRightAdjointSVD_mul_localRightWeightedSVD`,
  `Papers.arxiv_2606_03599.localRightWeightedSVD_mul_localRightAdjointSVD`.
- `Papers.arxiv_2606_03599.globalLeftSVD`, `Papers.arxiv_2606_03599.globalSigmaSVD`,
  `Papers.arxiv_2606_03599.globalRightWeightedSVD`,
  `Papers.arxiv_2606_03599.globalRightAdjointSVD`,
  `Papers.arxiv_2606_03599.globalRightAdjointSVD_one`.

## Source correspondence

- `main.tex` (`arXiv:2606.03599v1`), Section 5.4
  (`\label{eq:weighted_svd_unified}`, and the
  unlabelled display equations for `Q_{ξ,m}`, `Q_{ξ,m}^{H,Ψ}`, `Ψ_ξ`, and `Q_ξ^{H,Ψ}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2606_03599

open Matrix Complex
open scoped Kronecker ComplexOrder MatrixOrder

section WeightMatrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrix square root `Ψ^{1/2}` defined via the continuous functional calculus `CFC.sqrt`. -/
noncomputable def weightSqrt (Ψ : Matrix ι ι ℂ) : Matrix ι ι ℂ := CFC.sqrt Ψ
/-- Definitional unfolding of `weightSqrt`. -/
lemma weightSqrt_def (Ψ : Matrix ι ι ℂ) : weightSqrt Ψ = CFC.sqrt Ψ := by rfl

/-- Inverse matrix square root `Ψ^{-1/2} = (CFC.sqrt Ψ)⁻¹`. -/
noncomputable def weightInvSqrt (Ψ : Matrix ι ι ℂ) : Matrix ι ι ℂ := (CFC.sqrt Ψ)⁻¹
/-- Definitional unfolding of `weightInvSqrt`. -/
lemma weightInvSqrt_def (Ψ : Matrix ι ι ℂ) : weightInvSqrt Ψ = (CFC.sqrt Ψ)⁻¹ := by rfl

/-- `weightSqrt Ψ` is Hermitian. -/
theorem weightSqrt_isHermitian (Ψ : Matrix ι ι ℂ) : (weightSqrt Ψ).IsHermitian := by
  rw [weightSqrt_def]; exact (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg Ψ)).isHermitian

/-- `weightInvSqrt Ψ` is Hermitian. -/
theorem weightInvSqrt_isHermitian (Ψ : Matrix ι ι ℂ) : (weightInvSqrt Ψ).IsHermitian := by
  change (weightInvSqrt Ψ)ᴴ = weightInvSqrt Ψ
  rw [weightInvSqrt_def, Matrix.conjTranspose_nonsing_inv, ← weightSqrt_def,
    (weightSqrt_isHermitian Ψ).eq]

/-- Squaring `weightSqrt Ψ` recovers `Ψ` when `Ψ` is positive semidefinite. -/
theorem weightSqrt_mul_self {Ψ : Matrix ι ι ℂ} (hΨ : Ψ.PosSemidef) :
    weightSqrt Ψ * weightSqrt Ψ = Ψ := by
  rw [weightSqrt_def, CFC.sqrt_mul_sqrt_self Ψ hΨ.nonneg]

/-- `weightSqrt Ψ` is invertible when `Ψ` is positive definite. -/
theorem isUnit_weightSqrt {Ψ : Matrix ι ι ℂ} (hΨ : Ψ.PosDef) : IsUnit (weightSqrt Ψ) := by
  rw [weightSqrt_def]; exact hΨ.isStrictlyPositive.isUnit_cfcSqrt Ψ

/-- `weightInvSqrt Ψ * weightSqrt Ψ = 1` when `Ψ` is positive definite. -/
theorem weightInvSqrt_mul_weightSqrt {Ψ : Matrix ι ι ℂ} (hΨ : Ψ.PosDef) :
    weightInvSqrt Ψ * weightSqrt Ψ = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_weightSqrt hΨ))

/-- `weightSqrt Ψ * weightInvSqrt Ψ = 1` when `Ψ` is positive definite. -/
theorem weightSqrt_mul_weightInvSqrt {Ψ : Matrix ι ι ℂ} (hΨ : Ψ.PosDef) :
    weightSqrt Ψ * weightInvSqrt Ψ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_weightSqrt hΨ))

/-- `weightInvSqrt Ψ * Ψ = weightSqrt Ψ` when `Ψ` is positive definite. -/
theorem weightInvSqrt_mul_self {Ψ : Matrix ι ι ℂ} (hΨ : Ψ.PosDef) :
    weightInvSqrt Ψ * Ψ = weightSqrt Ψ := by
  conv_lhs => rhs; rw [← weightSqrt_mul_self hΨ.posSemidef]
  rw [← Matrix.mul_assoc, weightInvSqrt_mul_weightSqrt hΨ, Matrix.one_mul]

/-- Congruence identity `Ψ^{-1/2} * Ψ * Ψ^{-1/2} = 1` for positive definite `Ψ`. -/
theorem weightInvSqrt_mul_self_mul {Ψ : Matrix ι ι ℂ} (hΨ : Ψ.PosDef) :
    weightInvSqrt Ψ * Ψ * weightInvSqrt Ψ = 1 := by
  rw [weightInvSqrt_mul_self hΨ, weightSqrt_mul_weightInvSqrt hΨ]

/-- When `Ψ = 1`, `weightSqrt 1 = 1`. -/
@[simp] theorem weightSqrt_one : weightSqrt (1 : Matrix ι ι ℂ) = 1 := by
  rw [weightSqrt_def, CFC.sqrt_one]

/-- When `Ψ = 1`, `weightInvSqrt 1 = 1`. -/
@[simp] theorem weightInvSqrt_one : weightInvSqrt (1 : Matrix ι ι ℂ) = 1 := by
  rw [weightInvSqrt_def, CFC.sqrt_one, inv_one]
end WeightMatrix

/-- Global block weight matrix `Ψ_ξ = Ψ ⊗ₖ I_{|I_ξ|}` acting identically on every mode `m` in
component-major `(Fin 6 × ModeIdx)` coordinates. -/
noncomputable def globalWeight (n₁ n₂ n₃ : ℕ) (R : Finset (Grid3D n₁ n₂ n₃)) (ξ : BlockMode)
    (Ψ : Matrix (Fin 6) (Fin 6) ℂ) :
    Matrix (Fin 6 × ModeIdx n₁ n₂ n₃ R ξ) (Fin 6 × ModeIdx n₁ n₂ n₃ R ξ) ℂ :=
  Ψ ⊗ₖ (1 : Matrix (ModeIdx n₁ n₂ n₃ R ξ) (ModeIdx n₁ n₂ n₃ R ξ) ℂ)
/-- Definitional unfolding of `globalWeight`. -/
lemma globalWeight_def (n₁ n₂ n₃ : ℕ) (R : Finset (Grid3D n₁ n₂ n₃)) (ξ : BlockMode)
    (Ψ : Matrix (Fin 6) (Fin 6) ℂ) : globalWeight n₁ n₂ n₃ R ξ Ψ =
      Ψ ⊗ₖ (1 : Matrix (ModeIdx n₁ n₂ n₃ R ξ) (ModeIdx n₁ n₂ n₃ R ξ) ℂ) := by rfl

/-- Under mode-major reindexing `(Fin 6 × ModeIdx) ≃ (ModeIdx × Fin 6)`, `globalWeight`
equals `I_{|I_ξ|} ⊗ₖ Ψ`. -/
theorem globalWeight_reindex (n₁ n₂ n₃ : ℕ) (R : Finset (Grid3D n₁ n₂ n₃)) (ξ : BlockMode)
    (Ψ : Matrix (Fin 6) (Fin 6) ℂ) :
    (globalWeight n₁ n₂ n₃ R ξ Ψ).reindex
        (Equiv.prodComm (Fin 6) (ModeIdx n₁ n₂ n₃ R ξ))
        (Equiv.prodComm (Fin 6) (ModeIdx n₁ n₂ n₃ R ξ)) =
      (1 : Matrix (ModeIdx n₁ n₂ n₃ R ξ) (ModeIdx n₁ n₂ n₃ R ξ) ℂ) ⊗ₖ Ψ := by
  ext ⟨m, a⟩ ⟨m', b⟩
  simp only [globalWeight_def, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodComm_symm,
    Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.kronecker_apply]
  exact mul_comm _ _

/-- `M ⊗ₖ 1` expressed as a uniform `Matrix.blockDiagonal`. -/
theorem kronecker_one_eq_blockDiagonal {ι κ : Type*} [DecidableEq κ] (M : Matrix ι ι ℂ) :
    M ⊗ₖ (1 : Matrix κ κ ℂ) = Matrix.blockDiagonal (fun _ : κ ↦ M) := by
  ext ⟨a, m⟩ ⟨b, m'⟩
  simp only [Matrix.kronecker_apply, Matrix.one_apply, Matrix.blockDiagonal_apply']
  split_ifs <;> simp

section SVDBlockFactors
variable (n₁ n₂ n₃ : ℕ) (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (h φ : Fin 3 → ℝ)
  (R : Finset (Grid3D n₁ n₂ n₃)) (ξ : BlockMode)

/-- Canonical weighted local SVD of `B̂_{ξ,h}(m) * Ψ^{-1/2}` at unified mode `m`. -/
noncomputable def localWeightedSVD (Ψ : Matrix (Fin 6) (Fin 6) ℂ)
    (m : ModeIdx n₁ n₂ n₃ R ξ) : Matrix.UnitarySVD ℂ 3 6 :=
  Matrix.canonicalUnitarySVD (localSymbolBlock n₁ n₂ n₃ A_lat h φ R ξ m * weightInvSqrt Ψ)
/-- Definitional unfolding of `localWeightedSVD`. -/
lemma localWeightedSVD_def (Ψ : Matrix (Fin 6) (Fin 6) ℂ) (m : ModeIdx n₁ n₂ n₃ R ξ) :
    localWeightedSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ m = Matrix.canonicalUnitarySVD
      (localSymbolBlock n₁ n₂ n₃ A_lat h φ R ξ m * weightInvSqrt Ψ) := by rfl

/-- `localWeightedSVD` is a valid unitary SVD of `B̂_{ξ,h}(m) * Ψ^{-1/2}`. -/
theorem localWeightedSVD_isUnitarySVD (Ψ : Matrix (Fin 6) (Fin 6) ℂ)
    (m : ModeIdx n₁ n₂ n₃ R ξ) : (localWeightedSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ m).IsUnitarySVD
      (localSymbolBlock n₁ n₂ n₃ A_lat h φ R ξ m * weightInvSqrt Ψ) :=
  Matrix.isUnitarySVD_canonicalUnitarySVD _

/-- Local left unitary factor `P_{ξ,m} ∈ ℂ^{3 × 3}`. -/
noncomputable def localLeftSVD (Ψ : Matrix (Fin 6) (Fin 6) ℂ) (m : ModeIdx n₁ n₂ n₃ R ξ) :
    Matrix (Fin 3) (Fin 3) ℂ := (localWeightedSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ m).U
/-- Definitional unfolding of `localLeftSVD`. -/
lemma localLeftSVD_def (Ψ : Matrix (Fin 6) (Fin 6) ℂ) (m : ModeIdx n₁ n₂ n₃ R ξ) :
    localLeftSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ m =
      (localWeightedSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ m).U := by rfl

/-- Local rectangular singular-value factor `Σ_{ξ,m} ∈ ℂ^{3 × 6}`. -/
noncomputable def localSigmaSVD (Ψ : Matrix (Fin 6) (Fin 6) ℂ) (m : ModeIdx n₁ n₂ n₃ R ξ) :
    Matrix (Fin 3) (Fin 6) ℂ := (localWeightedSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ m).sigmaMatrix
/-- Definitional unfolding of `localSigmaSVD`. -/
lemma localSigmaSVD_def (Ψ : Matrix (Fin 6) (Fin 6) ℂ) (m : ModeIdx n₁ n₂ n₃ R ξ) :
    localSigmaSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ m =
      (localWeightedSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ m).sigmaMatrix := by rfl

/-- Local unweighted right unitary factor `Q̃_{ξ,m} ∈ ℂ^{6 × 6}`. -/
noncomputable def localRightUnweightedSVD (Ψ : Matrix (Fin 6) (Fin 6) ℂ)
    (m : ModeIdx n₁ n₂ n₃ R ξ) : Matrix (Fin 6) (Fin 6) ℂ :=
  (localWeightedSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ m).V
/-- Definitional unfolding of `localRightUnweightedSVD`. -/
lemma localRightUnweightedSVD_def (Ψ : Matrix (Fin 6) (Fin 6) ℂ) (m : ModeIdx n₁ n₂ n₃ R ξ) :
    localRightUnweightedSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ m =
      (localWeightedSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ m).V := by rfl

/-- Local `Ψ`-weighted right factor `Q_{ξ,m} := Ψ^{-1/2} * Q̃_{ξ,m} ∈ ℂ^{6 × 6}`. -/
noncomputable def localRightWeightedSVD (Ψ : Matrix (Fin 6) (Fin 6) ℂ)
    (m : ModeIdx n₁ n₂ n₃ R ξ) : Matrix (Fin 6) (Fin 6) ℂ :=
  weightInvSqrt Ψ * localRightUnweightedSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ m
/-- Definitional unfolding of `localRightWeightedSVD`. -/
lemma localRightWeightedSVD_def (Ψ : Matrix (Fin 6) (Fin 6) ℂ) (m : ModeIdx n₁ n₂ n₃ R ξ) :
    localRightWeightedSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ m =
      weightInvSqrt Ψ * localRightUnweightedSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ m := by rfl

/-- Local `Ψ`-weighted Hermitian adjoint `Q_{ξ,m}^{H,Ψ} := Q_{ξ,m}ᴴ * Ψ ∈ ℂ^{6 × 6}`. -/
noncomputable def localRightAdjointSVD (Ψ : Matrix (Fin 6) (Fin 6) ℂ)
    (m : ModeIdx n₁ n₂ n₃ R ξ) : Matrix (Fin 6) (Fin 6) ℂ :=
  (localRightWeightedSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ m)ᴴ * Ψ
/-- Definitional unfolding of `localRightAdjointSVD`. -/
lemma localRightAdjointSVD_def (Ψ : Matrix (Fin 6) (Fin 6) ℂ) (m : ModeIdx n₁ n₂ n₃ R ξ) :
    localRightAdjointSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ m =
      (localRightWeightedSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ m)ᴴ * Ψ := by rfl

/-- Weighted local SVD factorization `B̂_{ξ,h}(m) * Ψ^{-1/2} = P_{ξ,m} * Σ_{ξ,m} * Q̃_{ξ,m}ᴴ`. -/
theorem localSymbolBlock_mul_weightInvSqrt_eq (Ψ : Matrix (Fin 6) (Fin 6) ℂ)
    (m : ModeIdx n₁ n₂ n₃ R ξ) :
    localSymbolBlock n₁ n₂ n₃ A_lat h φ R ξ m * weightInvSqrt Ψ =
      localLeftSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ m * localSigmaSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ m *
        (localRightUnweightedSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ m)ᴴ := by
  rw [localLeftSVD_def, localSigmaSVD_def, localRightUnweightedSVD_def,
    ← Matrix.UnitarySVD.eval_def]
  exact (localWeightedSVD_isUnitarySVD n₁ n₂ n₃ A_lat h φ R ξ Ψ m).eq_eval

/-- Algebraic form `Q_{ξ,m}^{H,Ψ} = Q̃_{ξ,m}ᴴ * Ψ^{1/2}` for positive definite `Ψ`. -/
theorem localRightAdjointSVD_eq_mul_weightSqrt {Ψ : Matrix (Fin 6) (Fin 6) ℂ}
    (hΨ : Ψ.PosDef) (m : ModeIdx n₁ n₂ n₃ R ξ) :
    localRightAdjointSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ m =
      (localRightUnweightedSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ m)ᴴ * weightSqrt Ψ := by
  rw [localRightAdjointSVD_def, localRightWeightedSVD_def, Matrix.conjTranspose_mul,
    (weightInvSqrt_isHermitian Ψ).eq, Matrix.mul_assoc, weightInvSqrt_mul_self hΨ]

/-- Local weighted SVD reconstruction `B̂_{ξ,h}(m) = P_{ξ,m} * Σ_{ξ,m} * Q_{ξ,m}^{H,Ψ}`. -/
theorem localSymbolBlock_eq_weightedSVD {Ψ : Matrix (Fin 6) (Fin 6) ℂ} (hΨ : Ψ.PosDef)
    (m : ModeIdx n₁ n₂ n₃ R ξ) : localSymbolBlock n₁ n₂ n₃ A_lat h φ R ξ m =
      localLeftSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ m * localSigmaSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ m *
        localRightAdjointSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ m := by
  rw [← Matrix.mul_one (localSymbolBlock _ _ _ _ _ _ _ _ _), ← weightInvSqrt_mul_weightSqrt hΨ,
    ← Matrix.mul_assoc, localSymbolBlock_mul_weightInvSqrt_eq, Matrix.mul_assoc,
    ← localRightAdjointSVD_eq_mul_weightSqrt n₁ n₂ n₃ A_lat h φ R ξ hΨ m]

/-- `Ψ`-weighted orthonormality `Q_{ξ,m}^{H,Ψ} * Q_{ξ,m} = 1`. -/
theorem localRightAdjointSVD_mul_localRightWeightedSVD {Ψ : Matrix (Fin 6) (Fin 6) ℂ}
    (hΨ : Ψ.PosDef) (m : ModeIdx n₁ n₂ n₃ R ξ) :
    localRightAdjointSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ m *
        localRightWeightedSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ m = 1 := by
  have hV := (localWeightedSVD_isUnitarySVD n₁ n₂ n₃ A_lat h φ R ξ Ψ m).conjTranspose_mul_right
  rw [← localRightUnweightedSVD_def] at hV
  rw [localRightAdjointSVD_eq_mul_weightSqrt n₁ n₂ n₃ A_lat h φ R ξ hΨ m,
    localRightWeightedSVD_def, Matrix.mul_assoc, ← Matrix.mul_assoc (weightSqrt Ψ),
    weightSqrt_mul_weightInvSqrt hΨ, Matrix.one_mul, hV]

/-- Two-sided inverse identity `Q_{ξ,m} * Q_{ξ,m}^{H,Ψ} = 1`. -/
theorem localRightWeightedSVD_mul_localRightAdjointSVD {Ψ : Matrix (Fin 6) (Fin 6) ℂ}
    (hΨ : Ψ.PosDef) (m : ModeIdx n₁ n₂ n₃ R ξ) :
    localRightWeightedSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ m *
        localRightAdjointSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ m = 1 := by
  have hV := (localWeightedSVD_isUnitarySVD n₁ n₂ n₃ A_lat h φ R ξ Ψ m).mul_conjTranspose_right
  rw [← localRightUnweightedSVD_def] at hV
  rw [localRightAdjointSVD_eq_mul_weightSqrt n₁ n₂ n₃ A_lat h φ R ξ hΨ m,
    localRightWeightedSVD_def, ← Matrix.mul_assoc, Matrix.mul_assoc (weightInvSqrt Ψ), hV,
    Matrix.mul_one, weightInvSqrt_mul_weightSqrt hΨ]

/-- In the unweighted case `Ψ = 1`, `Q_{ξ,m} = Q̃_{ξ,m}`. -/
theorem localRightWeightedSVD_one (m : ModeIdx n₁ n₂ n₃ R ξ) :
    localRightWeightedSVD n₁ n₂ n₃ A_lat h φ R ξ 1 m =
      localRightUnweightedSVD n₁ n₂ n₃ A_lat h φ R ξ 1 m := by
  rw [localRightWeightedSVD_def, weightInvSqrt_one, Matrix.one_mul]

/-- In the unweighted case `Ψ = 1`, `Q_{ξ,m}^{H,1} = Q_{ξ,m}ᴴ`. -/
theorem localRightAdjointSVD_one (m : ModeIdx n₁ n₂ n₃ R ξ) :
    localRightAdjointSVD n₁ n₂ n₃ A_lat h φ R ξ 1 m =
      (localRightWeightedSVD n₁ n₂ n₃ A_lat h φ R ξ 1 m)ᴴ := by
  rw [localRightAdjointSVD_def, Matrix.mul_one]

/-- Global block-diagonal left unitary factor `P_ξ`. -/
noncomputable def globalLeftSVD (Ψ : Matrix (Fin 6) (Fin 6) ℂ) :
    Matrix (Fin 3 × ModeIdx n₁ n₂ n₃ R ξ) (Fin 3 × ModeIdx n₁ n₂ n₃ R ξ) ℂ :=
  Matrix.blockDiagonal (localLeftSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ)
/-- Definitional unfolding of `globalLeftSVD`. -/
lemma globalLeftSVD_def (Ψ : Matrix (Fin 6) (Fin 6) ℂ) :
    globalLeftSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ =
      Matrix.blockDiagonal (localLeftSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ) := by rfl

/-- Global block-diagonal singular-value factor `Σ_ξ`. -/
noncomputable def globalSigmaSVD (Ψ : Matrix (Fin 6) (Fin 6) ℂ) :
    Matrix (Fin 3 × ModeIdx n₁ n₂ n₃ R ξ) (Fin 6 × ModeIdx n₁ n₂ n₃ R ξ) ℂ :=
  Matrix.blockDiagonal (localSigmaSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ)
/-- Definitional unfolding of `globalSigmaSVD`. -/
lemma globalSigmaSVD_def (Ψ : Matrix (Fin 6) (Fin 6) ℂ) :
    globalSigmaSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ =
      Matrix.blockDiagonal (localSigmaSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ) := by rfl

/-- Global block-diagonal `Ψ`-weighted right factor `Q_ξ`. -/
noncomputable def globalRightWeightedSVD (Ψ : Matrix (Fin 6) (Fin 6) ℂ) :
    Matrix (Fin 6 × ModeIdx n₁ n₂ n₃ R ξ) (Fin 6 × ModeIdx n₁ n₂ n₃ R ξ) ℂ :=
  Matrix.blockDiagonal (localRightWeightedSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ)
/-- Definitional unfolding of `globalRightWeightedSVD`. -/
lemma globalRightWeightedSVD_def (Ψ : Matrix (Fin 6) (Fin 6) ℂ) :
    globalRightWeightedSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ =
      Matrix.blockDiagonal (localRightWeightedSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ) := by rfl

/-- Global `Ψ`-weighted Hermitian adjoint `Q_ξ^{H,Ψ} := Q_ξᴴ * Ψ_ξ`. -/
noncomputable def globalRightAdjointSVD (Ψ : Matrix (Fin 6) (Fin 6) ℂ) :
    Matrix (Fin 6 × ModeIdx n₁ n₂ n₃ R ξ) (Fin 6 × ModeIdx n₁ n₂ n₃ R ξ) ℂ :=
  (globalRightWeightedSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ)ᴴ * globalWeight n₁ n₂ n₃ R ξ Ψ
/-- Definitional unfolding of `globalRightAdjointSVD`. -/
lemma globalRightAdjointSVD_def (Ψ : Matrix (Fin 6) (Fin 6) ℂ) :
    globalRightAdjointSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ =
      (globalRightWeightedSVD n₁ n₂ n₃ A_lat h φ R ξ Ψ)ᴴ * globalWeight n₁ n₂ n₃ R ξ Ψ := by rfl

/-- In the unweighted case `Ψ = 1`, `Q_ξ^{H,1} = Q_ξᴴ`. -/
theorem globalRightAdjointSVD_one :
    globalRightAdjointSVD n₁ n₂ n₃ A_lat h φ R ξ 1 =
      (globalRightWeightedSVD n₁ n₂ n₃ A_lat h φ R ξ 1)ᴴ := by
  rw [globalRightAdjointSVD_def, globalWeight_def, Matrix.one_kronecker_one, Matrix.mul_one]

end SVDBlockFactors

end Papers.arxiv_2606_03599
