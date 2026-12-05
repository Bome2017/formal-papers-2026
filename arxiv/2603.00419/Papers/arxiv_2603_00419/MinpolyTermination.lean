module

public import PaperLib.NumericalAnalysis.SaddlePoint.Spectral
public import Papers.arxiv_2603_00419.BlockSplittings

/-!
# Minimal Polynomial Degree Bounds and Exact-Arithmetic GMRES Termination for IBS Preconditioners

This module formalizes the minimal polynomial degree bound and its Krylov subspace dimension and
exact-arithmetic GMRES termination consequences for all four inexact block-splitting (`IBS1`–`IBS4`)
preconditioners of the `3 × 3` block linear system arising from indefinite least squares problems:

1. **Identity-corner block polynomial annihilation and `3 × 3` minimal polynomial bound**:
   for any upper block-triangular matrix `fromBlocks 1 Ψ 0 Φ` over a commutative ring `R`, the
   characteristic polynomial equals `(X - 1) ^ card I * Φ.charpoly` and the monic polynomial
   `(X - 1) * Φ.charpoly` of degree `card J + 1` annihilates `fromBlocks 1 Ψ 0 Φ`. Reindexing
   along `Equiv.sumAssoc ι₁ ι₂ ι₃` yields `(minpoly K M).natDegree ≤ card ι₂ + card ι₃ + 1` for
   every `3 × 3` block matrix `fromBlocks3 1 B₁₂ B₁₃ 0 B₂₂ B₂₃ 0 B₃₂ B₃₃` over a field `K`.
2. **Minimal polynomial degree of `IBS1`–`IBS4` preconditioned matrices**:
   under `IsUnit Phat` (and `Phat.PosDef`), both the real preconditioned matrices
   `ibs1PrecondMatrix`–`ibs4PrecondMatrix` and their complexifications have minimal polynomial of
   degree at most `card ι₂ + card ι₃ + 1`, independent of the leading row dimension `card ι₁`.
3. **Krylov subspace dimension bounds**:
   for any finite square matrix `M` over `𝕜` (`[RCLike 𝕜]`), the Krylov orbit submodule
   `krylovSubmodule M.toEuclideanLin c` coincides with the order-`(minpoly 𝕜 M).natDegree` Krylov
   subspace and obeys `finrank 𝕜 (krylovSubspace M.toEuclideanLin c k) ≤ (minpoly 𝕜 M).natDegree`.
   Specializing to `IBS1`–`IBS4` bounds all Krylov subspace dimensions by `card ι₂ + card ι₃ + 1`.
4. **Exact-arithmetic `(n + q + 1)`-step GMRES termination**:
   for all four left-preconditioned systems `Mᵢ⁻¹ A x = Mᵢ⁻¹ b̃`
   (`ibs1PrecondRhs`–`ibs4PrecondRhs`), whenever `card ι₂ + card ι₃ + 1 ≤ k`, the `k`-th GMRES
   iterate has zero preconditioned residual, recovers the exact `3 × 3` block solution
   `(ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂`, and under `Phat.PosDef` and
   `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef` recovers the unique global minimizer
   `(A₁ᵀ * A₁ - A₂ᵀ * A₂)⁻¹ *ᵥ (A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂)` of `ilsObjective` in its middle block.

## Main declarations

- **Block identity-corner annihilation, reindexing, and `3 × 3` minimal polynomial bound**:
  `charpoly_fromBlocks_one`, `aeval_fromBlocks_one_mul_charpoly`,
  `minpoly_natDegree_fromBlocks_one_le`, `minpoly_reindex`,
  `fromBlocks3_reindex_sumAssoc`, `charpoly_fromBlocks3_one`,
  `aeval_fromBlocks3_one_mul_charpoly`, `minpoly_natDegree_fromBlocks3_one_le`.
- **Minimal polynomial bounds for `IBS1`–`IBS4` preconditioned matrices**:
  `minpoly_ibs1PrecondMatrix_natDegree_le`–`minpoly_ibs4PrecondMatrix_natDegree_le`,
  `minpoly_ibs1PrecondMatrix_natDegree_le_of_posDef`–
  `minpoly_ibs4PrecondMatrix_natDegree_le_of_posDef`,
  `minpoly_ibs1PrecondMatrix_map_ofReal_natDegree_le`–
  `minpoly_ibs4PrecondMatrix_map_ofReal_natDegree_le`,
  `minpoly_ibs1PrecondMatrix_map_ofReal_natDegree_le_of_posDef`–
  `minpoly_ibs4PrecondMatrix_map_ofReal_natDegree_le_of_posDef`.
- **Krylov subspace and submodule dimension bounds**:
  `krylovSubmodule_toEuclideanLin_eq_krylovSubspace_minpoly_natDegree`,
  `krylovSubspace_toEuclideanLin_le_minpoly_natDegree`,
  `finrank_krylovSubmodule_toEuclideanLin_le_minpoly_natDegree`,
  `finrank_krylovSubspace_toEuclideanLin_le_minpoly_natDegree`,
  `finrank_krylovSubspace_ibs1PrecondMatrix_le`–
  `finrank_krylovSubspace_ibs4PrecondMatrix_le`,
  `finrank_krylovSubspace_ibs1PrecondMatrix_le_of_posDef`–
  `finrank_krylovSubspace_ibs4PrecondMatrix_le_of_posDef`,
  `finrank_krylovSubmodule_ibs1PrecondMatrix_le`–
  `finrank_krylovSubmodule_ibs4PrecondMatrix_le`.
- **Left-preconditioned right-hand sides and `(n + q + 1)`-step GMRES termination**:
  `ibs1PrecondRhs`–`ibs4PrecondRhs`,
  `ibs1PrecondRhs_def`–`ibs4PrecondRhs_def`,
  `ofLp_ibs1PrecondRhs`–`ofLp_ibs4PrecondRhs`,
  `ibs1PrecondRhs_eq_toLp_vec3`–`ibs4PrecondRhs_eq_toLp_vec3`,
  `ibs1_gmresIterate_eq_of_isUnit`–`ibs4_gmresIterate_eq_of_isUnit`,
  `ibs1_gmresIterate_eq_of_isUnit_at_bound`–
  `ibs4_gmresIterate_eq_of_isUnit_at_bound`,
  `ibs1_gmres_termination`–`ibs4_gmres_termination`,
  `ibs1_gmres_termination_at_bound`–`ibs4_gmres_termination_at_bound`,
  `exists_ibs_gmres_strict_subdim_termination_witness`.

## Source correspondence

Corresponds to Mohaddese Kaveh Shaldehi and Davod Khojasteh Salkuyeh, *"Inexact versions of
several block-splitting preconditioners for indefinite least squares problems"*
(`arXiv:2603.00419`, `Kaveh-Salkuyeh-Rev2.tex`):
- Section 3 (`\label{sec.3}`), Theorem 3.5 (`\label{Theorminimal}`, lines 548–639), including
  `\eqref{precmat1}`–`\eqref{precmat4}`, `\eqref{commonstruc}`, and `\eqref{charpol}`:
  `charpoly_fromBlocks_one`, `aeval_fromBlocks_one_mul_charpoly`,
  `minpoly_natDegree_fromBlocks_one_le`, `minpoly_reindex`,
  `fromBlocks3_reindex_sumAssoc`, `charpoly_fromBlocks3_one`,
  `aeval_fromBlocks3_one_mul_charpoly`, `minpoly_natDegree_fromBlocks3_one_le`,
  `minpoly_ibs1PrecondMatrix_natDegree_le`–`minpoly_ibs4PrecondMatrix_natDegree_le`,
  `minpoly_ibs1PrecondMatrix_natDegree_le_of_posDef`–
  `minpoly_ibs4PrecondMatrix_natDegree_le_of_posDef`,
  `minpoly_ibs1PrecondMatrix_map_ofReal_natDegree_le`–
  `minpoly_ibs4PrecondMatrix_map_ofReal_natDegree_le`,
  `minpoly_ibs1PrecondMatrix_map_ofReal_natDegree_le_of_posDef`–
  `minpoly_ibs4PrecondMatrix_map_ofReal_natDegree_le_of_posDef`.
- Section 3 (`\label{sec.3}`), Unlabelled Corollary (lines 641–643):
  `krylovSubmodule_toEuclideanLin_eq_krylovSubspace_minpoly_natDegree`,
  `krylovSubspace_toEuclideanLin_le_minpoly_natDegree`,
  `finrank_krylovSubmodule_toEuclideanLin_le_minpoly_natDegree`,
  `finrank_krylovSubspace_toEuclideanLin_le_minpoly_natDegree`,
  `finrank_krylovSubspace_ibs1PrecondMatrix_le`–
  `finrank_krylovSubspace_ibs4PrecondMatrix_le`,
  `finrank_krylovSubmodule_ibs1PrecondMatrix_le`–
  `finrank_krylovSubmodule_ibs4PrecondMatrix_le`,
  `ibs1PrecondRhs`–`ibs4PrecondRhs`,
  `ibs1_gmresIterate_eq_of_isUnit`–`ibs4_gmresIterate_eq_of_isUnit`,
  `ibs1_gmres_termination`–`ibs4_gmres_termination`,
  `ibs1_gmres_termination_at_bound`–`ibs4_gmres_termination_at_bound`,
  `exists_ibs_gmres_strict_subdim_termination_witness`.
-/

public section

namespace Papers.arxiv_2603_00419

open Matrix

/-! ### 1. Block Identity-Corner Annihilation, Reindexing, and `3 × 3` Minimal Polynomial Bound -/

section FromBlocksIdentityCorner

section CommRing

variable {I J R : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [CommRing R]

private lemma exists_aeval_fromBlocks_one (Ψ : Matrix I J R) (Φ : Matrix J J R)
    (q : Polynomial R) :
    ∃ Ω : Matrix I J R,
      Polynomial.aeval (fromBlocks (1 : Matrix I I R) Ψ 0 Φ) q =
        fromBlocks (q.eval 1 • (1 : Matrix I I R)) Ω 0 (Polynomial.aeval Φ q) := by
  have hpow : ∀ m : ℕ, ∃ Ω : Matrix I J R,
      (fromBlocks (1 : Matrix I I R) Ψ 0 Φ) ^ m = fromBlocks 1 Ω 0 (Φ ^ m) := fun m ↦ by
    induction m with
    | zero =>
      refine ⟨0, ?_⟩
      rw [pow_zero, pow_zero, fromBlocks_one]
    | succ m ih =>
      obtain ⟨Ω, hΩ⟩ := ih
      refine ⟨Ψ + Ω * Φ, ?_⟩
      rw [pow_succ, hΩ, fromBlocks_multiply, pow_succ]
      simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
        add_zero, zero_add]
  induction q using Polynomial.induction_on' with
  | add p r hp hr =>
    obtain ⟨Ω₁, h₁⟩ := hp
    obtain ⟨Ω₂, h₂⟩ := hr
    refine ⟨Ω₁ + Ω₂, ?_⟩
    rw [map_add, h₁, h₂, fromBlocks_add, Polynomial.eval_add, add_smul, add_zero, map_add]
  | monomial n c =>
    obtain ⟨Ω, hΩ⟩ := hpow n
    refine ⟨c • Ω, ?_⟩
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, smul_mul_assoc, Matrix.one_mul,
      Matrix.one_mul, hΩ, fromBlocks_smul, Polynomial.eval_monomial, one_pow, mul_one,
      smul_zero]

/-- Characteristic polynomial of a `2 × 2` upper block-triangular matrix with top-left identity
block `fromBlocks 1 Ψ 0 Φ`: `(X - 1) ^ card I * Φ.charpoly`. -/
theorem charpoly_fromBlocks_one (Ψ : Matrix I J R) (Φ : Matrix J J R) :
    (fromBlocks (1 : Matrix I I R) Ψ 0 Φ).charpoly =
      (Polynomial.X - 1) ^ Fintype.card I * Φ.charpoly := by
  rw [charpoly_fromBlocks_zero₂₁, charpoly_one]

/-- Polynomial annihilation of an upper block-triangular matrix `fromBlocks 1 Ψ 0 Φ` with identity
top-left corner by `(X - 1) * Φ.charpoly` over any commutative ring. -/
theorem aeval_fromBlocks_one_mul_charpoly (Ψ : Matrix I J R) (Φ : Matrix J J R) :
    Polynomial.aeval (fromBlocks (1 : Matrix I I R) Ψ 0 Φ)
      ((Polynomial.X - 1) * Φ.charpoly) = 0 := by
  obtain ⟨Ω, hΩ⟩ := exists_aeval_fromBlocks_one Ψ Φ Φ.charpoly
  have hsub : fromBlocks (1 : Matrix I I R) Ψ 0 Φ - 1 = fromBlocks 0 Ψ 0 (Φ - 1) := by
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  rw [map_mul, map_sub, Polynomial.aeval_X, map_one, hsub, hΩ, aeval_self_charpoly Φ,
    fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, fromBlocks_zero]

end CommRing

section Field

variable {I J K : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Field K]

/-- Over a field `K`, the minimal polynomial of `fromBlocks 1 Ψ 0 Φ` has degree at most
`Fintype.card J + 1`, independent of `Fintype.card I`. -/
theorem minpoly_natDegree_fromBlocks_one_le (Ψ : Matrix I J K) (Φ : Matrix J J K) :
    (minpoly K (fromBlocks (1 : Matrix I I K) Ψ 0 Φ)).natDegree ≤ Fintype.card J + 1 := by
  let p : Polynomial K := (Polynomial.X - 1) * Φ.charpoly
  have hX1 : (Polynomial.X - 1 : Polynomial K).Monic := by
    simpa using Polynomial.monic_X_sub_C (1 : K)
  have hp_monic : p.Monic := hX1.mul Φ.charpoly_monic
  have hp_deg : p.natDegree = Fintype.card J + 1 := by
    rw [hX1.natDegree_mul Φ.charpoly_monic,
      show (Polynomial.X - 1 : Polynomial K) = Polynomial.X - Polynomial.C 1 by simp,
      Polynomial.natDegree_X_sub_C, Φ.charpoly_natDegree_eq_dim, Nat.add_comm]
  have hdeg : (minpoly K (fromBlocks (1 : Matrix I I K) Ψ 0 Φ)).degree ≤ p.degree :=
    minpoly.degree_le_of_ne_zero K _ hp_monic.ne_zero (aeval_fromBlocks_one_mul_charpoly Ψ Φ)
  exact (Polynomial.natDegree_le_natDegree hdeg).trans_eq hp_deg

end Field

end FromBlocksIdentityCorner

section ReindexAndFromBlocks3

/-- Reindexing a square matrix simultaneously on rows and columns along an equivalence preserves
its minimal polynomial. -/
theorem minpoly_reindex {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [CommRing R] (e : α ≃ β) (M : Matrix α α R) :
    minpoly R (M.reindex e e) = minpoly R M := by
  have heq : M.reindex e e = reindexAlgEquiv R R e M :=
    (congrFun (coe_reindexAlgEquiv R R e) M).symm
  rw [heq]
  exact minpoly.algEquiv_eq (reindexAlgEquiv R R e) M

/-- Reindexing `fromBlocks3` along `Equiv.sumAssoc ι₁ ι₂ ι₃ : (ι₁ ⊕ ι₂) ⊕ ι₃ ≃ ι₁ ⊕ (ι₂ ⊕ ι₃)`
presents it as a `2 × 2` block matrix with `(1, 1)` block `B₁₁` and `(2, 2)` block
`fromBlocks B₂₂ B₂₃ B₃₂ B₃₃`. -/
theorem fromBlocks3_reindex_sumAssoc {ι₁ ι₂ ι₃ α : Type*}
    (B₁₁ : Matrix ι₁ ι₁ α) (B₁₂ : Matrix ι₁ ι₂ α) (B₁₃ : Matrix ι₁ ι₃ α)
    (B₂₁ : Matrix ι₂ ι₁ α) (B₂₂ : Matrix ι₂ ι₂ α) (B₂₃ : Matrix ι₂ ι₃ α)
    (B₃₁ : Matrix ι₃ ι₁ α) (B₃₂ : Matrix ι₃ ι₂ α) (B₃₃ : Matrix ι₃ ι₃ α) :
    (fromBlocks3 B₁₁ B₁₂ B₁₃ B₂₁ B₂₂ B₂₃ B₃₁ B₃₂ B₃₃).reindex
      (Equiv.sumAssoc ι₁ ι₂ ι₃) (Equiv.sumAssoc ι₁ ι₂ ι₃) =
      fromBlocks B₁₁ (fromCols B₁₂ B₁₃) (fromRows B₂₁ B₃₁)
        (fromBlocks B₂₂ B₂₃ B₃₂ B₃₃) := by
  ext (i | (i | i)) (j | (j | j)) <;> simp [reindex_apply, Equiv.sumAssoc]

section FromBlocks3CommRing

variable {ι₁ ι₂ ι₃ R : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
variable [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃] [CommRing R]

/-- Characteristic polynomial of `fromBlocks3 1 B₁₂ B₁₃ 0 B₂₂ B₂₃ 0 B₃₂ B₃₃`:
`(X - 1) ^ card ι₁ * (fromBlocks B₂₂ B₂₃ B₃₂ B₃₃).charpoly`. -/
theorem charpoly_fromBlocks3_one
    (B₁₂ : Matrix ι₁ ι₂ R) (B₁₃ : Matrix ι₁ ι₃ R)
    (B₂₂ : Matrix ι₂ ι₂ R) (B₂₃ : Matrix ι₂ ι₃ R)
    (B₃₂ : Matrix ι₃ ι₂ R) (B₃₃ : Matrix ι₃ ι₃ R) :
    (fromBlocks3 (1 : Matrix ι₁ ι₁ R) B₁₂ B₁₃ 0 B₂₂ B₂₃ 0 B₃₂ B₃₃).charpoly =
      (Polynomial.X - 1) ^ Fintype.card ι₁ * (fromBlocks B₂₂ B₂₃ B₃₂ B₃₃).charpoly := by
  rw [← charpoly_reindex (Equiv.sumAssoc ι₁ ι₂ ι₃), fromBlocks3_reindex_sumAssoc,
    fromRows_zero, charpoly_fromBlocks_one]

/-- Polynomial annihilation of `fromBlocks3 1 B₁₂ B₁₃ 0 B₂₂ B₂₃ 0 B₃₂ B₃₃` by
`(X - 1) * (fromBlocks B₂₂ B₂₃ B₃₂ B₃₃).charpoly`. -/
theorem aeval_fromBlocks3_one_mul_charpoly
    (B₁₂ : Matrix ι₁ ι₂ R) (B₁₃ : Matrix ι₁ ι₃ R)
    (B₂₂ : Matrix ι₂ ι₂ R) (B₂₃ : Matrix ι₂ ι₃ R)
    (B₃₂ : Matrix ι₃ ι₂ R) (B₃₃ : Matrix ι₃ ι₃ R) :
    Polynomial.aeval (fromBlocks3 (1 : Matrix ι₁ ι₁ R) B₁₂ B₁₃ 0 B₂₂ B₂₃ 0 B₃₂ B₃₃)
      ((Polynomial.X - 1) * (fromBlocks B₂₂ B₂₃ B₃₂ B₃₃).charpoly) = 0 := by
  let e := Equiv.sumAssoc ι₁ ι₂ ι₃
  let φ := reindexAlgEquiv R R e
  let M := fromBlocks3 (1 : Matrix ι₁ ι₁ R) B₁₂ B₁₃ 0 B₂₂ B₂₃ 0 B₃₂ B₃₃
  let p := (Polynomial.X - 1 : Polynomial R) * (fromBlocks B₂₂ B₂₃ B₃₂ B₃₃).charpoly
  apply φ.injective
  have hcomm : φ (Polynomial.aeval M p) = Polynomial.aeval (φ M) p :=
    (Polynomial.aeval_algHom_apply φ.toAlgHom M p).symm
  have hφ : φ M =
      fromBlocks (1 : Matrix ι₁ ι₁ R) (fromCols B₁₂ B₁₃) 0 (fromBlocks B₂₂ B₂₃ B₃₂ B₃₃) := by
    change M.reindex e e = _
    rw [fromBlocks3_reindex_sumAssoc, fromRows_zero]
  rw [map_zero, hcomm, hφ, aeval_fromBlocks_one_mul_charpoly]

end FromBlocks3CommRing

section FromBlocks3Field

variable {ι₁ ι₂ ι₃ K : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
variable [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃] [Field K]

/-- Over a field `K`, any `3 × 3` block matrix `fromBlocks3 1 B₁₂ B₁₃ 0 B₂₂ B₂₃ 0 B₃₂ B₃₃` with
top-left identity block and zero `(2, 1)` and `(3, 1)` blocks has minimal polynomial of degree at
most `Fintype.card ι₂ + Fintype.card ι₃ + 1`. -/
theorem minpoly_natDegree_fromBlocks3_one_le
    (B₁₂ : Matrix ι₁ ι₂ K) (B₁₃ : Matrix ι₁ ι₃ K)
    (B₂₂ : Matrix ι₂ ι₂ K) (B₂₃ : Matrix ι₂ ι₃ K)
    (B₃₂ : Matrix ι₃ ι₂ K) (B₃₃ : Matrix ι₃ ι₃ K) :
    (minpoly K (fromBlocks3 (1 : Matrix ι₁ ι₁ K) B₁₂ B₁₃ 0 B₂₂ B₂₃ 0 B₃₂ B₃₃)).natDegree ≤
      Fintype.card ι₂ + Fintype.card ι₃ + 1 := by
  rw [← minpoly_reindex (Equiv.sumAssoc ι₁ ι₂ ι₃), fromBlocks3_reindex_sumAssoc, fromRows_zero]
  exact (minpoly_natDegree_fromBlocks_one_le (fromCols B₁₂ B₁₃)
    (fromBlocks B₂₂ B₂₃ B₃₂ B₃₃)).trans_eq (by rw [Fintype.card_sum])

end FromBlocks3Field

end ReindexAndFromBlocks3

/-! ### 2. Minimal Polynomial Degree Bounds for All Four IBS Preconditioned Matrices -/

section IBSMinpolyBounds

variable {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
variable [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]

private lemma map_ofReal_one {I : Type*} [DecidableEq I] :
    (1 : Matrix I I ℝ).map Complex.ofReal = (1 : Matrix I I ℂ) := by
  ext i j; simp only [map_apply, Matrix.one_apply]; split_ifs <;> simp

private lemma map_ofReal_zero {I J : Type*} :
    (0 : Matrix I J ℝ).map Complex.ofReal = (0 : Matrix I J ℂ) := by
  ext i j; simp

private lemma minpoly_map_ofReal_fromBlocks3_one_le
    (B₁₂ : Matrix ι₁ ι₂ ℝ) (B₁₃ : Matrix ι₁ ι₃ ℝ)
    (B₂₂ : Matrix ι₂ ι₂ ℝ) (B₂₃ : Matrix ι₂ ι₃ ℝ)
    (B₃₂ : Matrix ι₃ ι₂ ℝ) (B₃₃ : Matrix ι₃ ι₃ ℝ) :
    (minpoly ℂ ((fromBlocks3 (1 : Matrix ι₁ ι₁ ℝ) B₁₂ B₁₃ 0 B₂₂ B₂₃ 0 B₃₂ B₃₃).map
      Complex.ofReal)).natDegree ≤ Fintype.card ι₂ + Fintype.card ι₃ + 1 := by
  rw [fromBlocks3_map, map_ofReal_one, map_ofReal_zero, map_ofReal_zero]
  exact minpoly_natDegree_fromBlocks3_one_le _ _ _ _ _ _

/-- Under `IsUnit Phat`, the minimal polynomial of `ibs1PrecondMatrix A₁ A₂ Phat` over `ℝ` has
degree at most `Fintype.card ι₂ + Fintype.card ι₃ + 1`. -/
theorem minpoly_ibs1PrecondMatrix_natDegree_le (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) :
    (minpoly ℝ (ibs1PrecondMatrix A₁ A₂ Phat)).natDegree ≤
      Fintype.card ι₂ + Fintype.card ι₃ + 1 := by
  rw [ibs1PrecondMatrix_eq_fromBlocks3 A₁ A₂ hP]
  exact minpoly_natDegree_fromBlocks3_one_le _ _ _ _ _ _

/-- Under `IsUnit Phat`, the minimal polynomial of `ibs2PrecondMatrix A₁ A₂ Phat` over `ℝ` has
degree at most `Fintype.card ι₂ + Fintype.card ι₃ + 1`. -/
theorem minpoly_ibs2PrecondMatrix_natDegree_le (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) :
    (minpoly ℝ (ibs2PrecondMatrix A₁ A₂ Phat)).natDegree ≤
      Fintype.card ι₂ + Fintype.card ι₃ + 1 := by
  rw [ibs2PrecondMatrix_eq_fromBlocks3 A₁ A₂ hP]
  exact minpoly_natDegree_fromBlocks3_one_le _ _ _ _ _ _

/-- Under `IsUnit Phat`, the minimal polynomial of `ibs3PrecondMatrix A₁ A₂ Phat` over `ℝ` has
degree at most `Fintype.card ι₂ + Fintype.card ι₃ + 1`. -/
theorem minpoly_ibs3PrecondMatrix_natDegree_le (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) :
    (minpoly ℝ (ibs3PrecondMatrix A₁ A₂ Phat)).natDegree ≤
      Fintype.card ι₂ + Fintype.card ι₃ + 1 := by
  rw [ibs3PrecondMatrix_eq_fromBlocks3 A₁ A₂ hP]
  exact minpoly_natDegree_fromBlocks3_one_le _ _ _ _ _ _

/-- Under `IsUnit Phat`, the minimal polynomial of `ibs4PrecondMatrix A₁ A₂ Phat` over `ℝ` has
degree at most `Fintype.card ι₂ + Fintype.card ι₃ + 1`. -/
theorem minpoly_ibs4PrecondMatrix_natDegree_le (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) :
    (minpoly ℝ (ibs4PrecondMatrix A₁ A₂ Phat)).natDegree ≤
      Fintype.card ι₂ + Fintype.card ι₃ + 1 := by
  rw [ibs4PrecondMatrix_eq_fromBlocks3 A₁ A₂ hP]
  exact minpoly_natDegree_fromBlocks3_one_le _ _ _ _ _ _

/-- Positive-definite specialization of `minpoly_ibs1PrecondMatrix_natDegree_le`. -/
theorem minpoly_ibs1PrecondMatrix_natDegree_le_of_posDef (A₁ : Matrix ι₁ ι₂ ℝ)
    (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hPhat : Phat.PosDef) :
    (minpoly ℝ (ibs1PrecondMatrix A₁ A₂ Phat)).natDegree ≤
      Fintype.card ι₂ + Fintype.card ι₃ + 1 :=
  minpoly_ibs1PrecondMatrix_natDegree_le A₁ A₂ hPhat.isUnit

/-- Positive-definite specialization of `minpoly_ibs2PrecondMatrix_natDegree_le`. -/
theorem minpoly_ibs2PrecondMatrix_natDegree_le_of_posDef (A₁ : Matrix ι₁ ι₂ ℝ)
    (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hPhat : Phat.PosDef) :
    (minpoly ℝ (ibs2PrecondMatrix A₁ A₂ Phat)).natDegree ≤
      Fintype.card ι₂ + Fintype.card ι₃ + 1 :=
  minpoly_ibs2PrecondMatrix_natDegree_le A₁ A₂ hPhat.isUnit

/-- Positive-definite specialization of `minpoly_ibs3PrecondMatrix_natDegree_le`. -/
theorem minpoly_ibs3PrecondMatrix_natDegree_le_of_posDef (A₁ : Matrix ι₁ ι₂ ℝ)
    (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hPhat : Phat.PosDef) :
    (minpoly ℝ (ibs3PrecondMatrix A₁ A₂ Phat)).natDegree ≤
      Fintype.card ι₂ + Fintype.card ι₃ + 1 :=
  minpoly_ibs3PrecondMatrix_natDegree_le A₁ A₂ hPhat.isUnit

/-- Positive-definite specialization of `minpoly_ibs4PrecondMatrix_natDegree_le`. -/
theorem minpoly_ibs4PrecondMatrix_natDegree_le_of_posDef (A₁ : Matrix ι₁ ι₂ ℝ)
    (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hPhat : Phat.PosDef) :
    (minpoly ℝ (ibs4PrecondMatrix A₁ A₂ Phat)).natDegree ≤
      Fintype.card ι₂ + Fintype.card ι₃ + 1 :=
  minpoly_ibs4PrecondMatrix_natDegree_le A₁ A₂ hPhat.isUnit

/-- Under `IsUnit Phat`, the minimal polynomial over `ℂ` of the complexified preconditioned matrix
`(ibs1PrecondMatrix A₁ A₂ Phat).map Complex.ofReal` has degree at most
`Fintype.card ι₂ + Fintype.card ι₃ + 1`. -/
theorem minpoly_ibs1PrecondMatrix_map_ofReal_natDegree_le (A₁ : Matrix ι₁ ι₂ ℝ)
    (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) :
    (minpoly ℂ ((ibs1PrecondMatrix A₁ A₂ Phat).map Complex.ofReal)).natDegree ≤
      Fintype.card ι₂ + Fintype.card ι₃ + 1 := by
  rw [ibs1PrecondMatrix_eq_fromBlocks3 A₁ A₂ hP]
  exact minpoly_map_ofReal_fromBlocks3_one_le _ _ _ _ _ _

/-- Under `IsUnit Phat`, the minimal polynomial over `ℂ` of the complexified preconditioned matrix
`(ibs2PrecondMatrix A₁ A₂ Phat).map Complex.ofReal` has degree at most
`Fintype.card ι₂ + Fintype.card ι₃ + 1`. -/
theorem minpoly_ibs2PrecondMatrix_map_ofReal_natDegree_le (A₁ : Matrix ι₁ ι₂ ℝ)
    (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) :
    (minpoly ℂ ((ibs2PrecondMatrix A₁ A₂ Phat).map Complex.ofReal)).natDegree ≤
      Fintype.card ι₂ + Fintype.card ι₃ + 1 := by
  rw [ibs2PrecondMatrix_eq_fromBlocks3 A₁ A₂ hP]
  exact minpoly_map_ofReal_fromBlocks3_one_le _ _ _ _ _ _

/-- Under `IsUnit Phat`, the minimal polynomial over `ℂ` of the complexified preconditioned matrix
`(ibs3PrecondMatrix A₁ A₂ Phat).map Complex.ofReal` has degree at most
`Fintype.card ι₂ + Fintype.card ι₃ + 1`. -/
theorem minpoly_ibs3PrecondMatrix_map_ofReal_natDegree_le (A₁ : Matrix ι₁ ι₂ ℝ)
    (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) :
    (minpoly ℂ ((ibs3PrecondMatrix A₁ A₂ Phat).map Complex.ofReal)).natDegree ≤
      Fintype.card ι₂ + Fintype.card ι₃ + 1 := by
  rw [ibs3PrecondMatrix_eq_fromBlocks3 A₁ A₂ hP]
  exact minpoly_map_ofReal_fromBlocks3_one_le _ _ _ _ _ _

/-- Under `IsUnit Phat`, the minimal polynomial over `ℂ` of the complexified preconditioned matrix
`(ibs4PrecondMatrix A₁ A₂ Phat).map Complex.ofReal` has degree at most
`Fintype.card ι₂ + Fintype.card ι₃ + 1`. -/
theorem minpoly_ibs4PrecondMatrix_map_ofReal_natDegree_le (A₁ : Matrix ι₁ ι₂ ℝ)
    (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) :
    (minpoly ℂ ((ibs4PrecondMatrix A₁ A₂ Phat).map Complex.ofReal)).natDegree ≤
      Fintype.card ι₂ + Fintype.card ι₃ + 1 := by
  rw [ibs4PrecondMatrix_eq_fromBlocks3 A₁ A₂ hP]
  exact minpoly_map_ofReal_fromBlocks3_one_le _ _ _ _ _ _

/-- Positive-definite specialization of
`minpoly_ibs1PrecondMatrix_map_ofReal_natDegree_le`. -/
theorem minpoly_ibs1PrecondMatrix_map_ofReal_natDegree_le_of_posDef (A₁ : Matrix ι₁ ι₂ ℝ)
    (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hPhat : Phat.PosDef) :
    (minpoly ℂ ((ibs1PrecondMatrix A₁ A₂ Phat).map Complex.ofReal)).natDegree ≤
      Fintype.card ι₂ + Fintype.card ι₃ + 1 :=
  minpoly_ibs1PrecondMatrix_map_ofReal_natDegree_le A₁ A₂ hPhat.isUnit

/-- Positive-definite specialization of
`minpoly_ibs2PrecondMatrix_map_ofReal_natDegree_le`. -/
theorem minpoly_ibs2PrecondMatrix_map_ofReal_natDegree_le_of_posDef (A₁ : Matrix ι₁ ι₂ ℝ)
    (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hPhat : Phat.PosDef) :
    (minpoly ℂ ((ibs2PrecondMatrix A₁ A₂ Phat).map Complex.ofReal)).natDegree ≤
      Fintype.card ι₂ + Fintype.card ι₃ + 1 :=
  minpoly_ibs2PrecondMatrix_map_ofReal_natDegree_le A₁ A₂ hPhat.isUnit

/-- Positive-definite specialization of
`minpoly_ibs3PrecondMatrix_map_ofReal_natDegree_le`. -/
theorem minpoly_ibs3PrecondMatrix_map_ofReal_natDegree_le_of_posDef (A₁ : Matrix ι₁ ι₂ ℝ)
    (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hPhat : Phat.PosDef) :
    (minpoly ℂ ((ibs3PrecondMatrix A₁ A₂ Phat).map Complex.ofReal)).natDegree ≤
      Fintype.card ι₂ + Fintype.card ι₃ + 1 :=
  minpoly_ibs3PrecondMatrix_map_ofReal_natDegree_le A₁ A₂ hPhat.isUnit

/-- Positive-definite specialization of
`minpoly_ibs4PrecondMatrix_map_ofReal_natDegree_le`. -/
theorem minpoly_ibs4PrecondMatrix_map_ofReal_natDegree_le_of_posDef (A₁ : Matrix ι₁ ι₂ ℝ)
    (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hPhat : Phat.PosDef) :
    (minpoly ℂ ((ibs4PrecondMatrix A₁ A₂ Phat).map Complex.ofReal)).natDegree ≤
      Fintype.card ι₂ + Fintype.card ι₃ + 1 :=
  minpoly_ibs4PrecondMatrix_map_ofReal_natDegree_le A₁ A₂ hPhat.isUnit

end IBSMinpolyBounds

/-! ### 3. Krylov Subspace Dimension Bounds -/

section GeneralKrylovMinpoly

variable {α 𝕜 : Type*} [Fintype α] [DecidableEq α] [RCLike 𝕜]

/-- For any finite square matrix `M`, the full Krylov orbit submodule generated by `c` equals the
finite Krylov subspace of order `(minpoly 𝕜 M).natDegree`. -/
theorem krylovSubmodule_toEuclideanLin_eq_krylovSubspace_minpoly_natDegree
    (M : Matrix α α 𝕜) (c : EuclideanSpace 𝕜 α) :
    Module.End.krylovSubmodule M.toEuclideanLin c =
      Module.End.krylovSubspace M.toEuclideanLin c (minpoly 𝕜 M).natDegree := by
  let μ := minpoly 𝕜 M
  have hμ_monic : μ.Monic := minpoly.monic (IsIntegral.of_finite 𝕜 M)
  refine le_antisymm ?_
    (by rw [← Module.End.iSup_krylovSubspace_eq_krylovSubmodule]; exact le_iSup _ _)
  intro v hv
  obtain ⟨q, rfl⟩ := Module.End.mem_krylovSubmodule_iff_exists_aeval.mp hv
  let r := q %ₘ μ
  have hr_deg : r ∈ Polynomial.degreeLT 𝕜 (minpoly 𝕜 M).natDegree := by
    rw [Polynomial.mem_degreeLT]
    exact (Polynomial.degree_modByMonic_lt q hμ_monic).trans_eq
      (Polynomial.degree_eq_natDegree hμ_monic.ne_zero)
  have haeval : Polynomial.aeval M q = Polynomial.aeval M r := by
    conv_lhs => rw [← Polynomial.modByMonic_add_div q μ]
    rw [map_add, map_mul, minpoly.aeval 𝕜 M, Matrix.zero_mul, add_zero]
  refine Module.End.mem_krylovSubspace_iff_exists_degreeLT.mpr ⟨r, hr_deg, ?_⟩
  rw [aeval_toEuclideanLin_eq, aeval_toEuclideanLin_eq, haeval]

/-- For any finite square matrix `M`, vector `c`, and step `k`, the order-`k` Krylov subspace is
contained in the order-`(minpoly 𝕜 M).natDegree` Krylov subspace. -/
theorem krylovSubspace_toEuclideanLin_le_minpoly_natDegree
    (M : Matrix α α 𝕜) (c : EuclideanSpace 𝕜 α) (k : ℕ) :
    Module.End.krylovSubspace M.toEuclideanLin c k ≤
      Module.End.krylovSubspace M.toEuclideanLin c (minpoly 𝕜 M).natDegree := by
  rw [← krylovSubmodule_toEuclideanLin_eq_krylovSubspace_minpoly_natDegree]
  rw [← Module.End.iSup_krylovSubspace_eq_krylovSubmodule]
  exact le_iSup (fun m ↦ Module.End.krylovSubspace M.toEuclideanLin c m) k

private lemma finrank_degreeLT_eq (d : ℕ) :
    Module.finrank 𝕜 ↥(Polynomial.degreeLT 𝕜 d) = d := by
  rw [LinearEquiv.finrank_eq (Polynomial.degreeLTEquiv 𝕜 d), Module.finrank_fin_fun]

/-- The dimension of the order-`k` Krylov subspace of `M.toEuclideanLin` generated by any vector
`c` is at most `(minpoly 𝕜 M).natDegree`. -/
theorem finrank_krylovSubspace_toEuclideanLin_le_minpoly_natDegree
    (M : Matrix α α 𝕜) (c : EuclideanSpace 𝕜 α) (k : ℕ) :
    Module.finrank 𝕜 ↥(Module.End.krylovSubspace M.toEuclideanLin c k) ≤
      (minpoly 𝕜 M).natDegree := by
  let d := (minpoly 𝕜 M).natDegree
  have hmono : Module.finrank 𝕜 ↥(Module.End.krylovSubspace M.toEuclideanLin c k) ≤
      Module.finrank 𝕜 ↥(Module.End.krylovSubspace M.toEuclideanLin c d) :=
    Submodule.finrank_mono (krylovSubspace_toEuclideanLin_le_minpoly_natDegree M c k)
  have hd : Module.finrank 𝕜 ↥(Module.End.krylovSubspace M.toEuclideanLin c d) ≤ d := by
    have : Module.Finite 𝕜 ↥(Polynomial.degreeLT 𝕜 d) :=
      Module.Finite.equiv (Polynomial.degreeLTEquiv 𝕜 d).symm
    rw [Module.End.krylovSubspace_eq_map_degreeLT]
    exact (Submodule.finrank_map_le _ _).trans_eq (finrank_degreeLT_eq d)
  exact hmono.trans hd

/-- The dimension of the full Krylov orbit submodule of `M.toEuclideanLin` generated by any vector
`c` is at most `(minpoly 𝕜 M).natDegree`. -/
theorem finrank_krylovSubmodule_toEuclideanLin_le_minpoly_natDegree
    (M : Matrix α α 𝕜) (c : EuclideanSpace 𝕜 α) :
    Module.finrank 𝕜 ↥(Module.End.krylovSubmodule M.toEuclideanLin c) ≤
      (minpoly 𝕜 M).natDegree := by
  rw [krylovSubmodule_toEuclideanLin_eq_krylovSubspace_minpoly_natDegree]
  exact finrank_krylovSubspace_toEuclideanLin_le_minpoly_natDegree M c _

end GeneralKrylovMinpoly

section IBSKrylovBounds

variable {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
variable [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]

/-- Under `IsUnit Phat`, every order-`k` Krylov subspace of `ibs1PrecondMatrix A₁ A₂ Phat` has
dimension at most `Fintype.card ι₂ + Fintype.card ι₃ + 1`. -/
theorem finrank_krylovSubspace_ibs1PrecondMatrix_le (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat)
    (c : EuclideanSpace ℝ ((ι₁ ⊕ ι₂) ⊕ ι₃)) (k : ℕ) :
    Module.finrank ℝ ↥(Module.End.krylovSubspace (ibs1PrecondMatrix A₁ A₂ Phat).toEuclideanLin c k)
      ≤ Fintype.card ι₂ + Fintype.card ι₃ + 1 :=
  (finrank_krylovSubspace_toEuclideanLin_le_minpoly_natDegree _ c k).trans
    (minpoly_ibs1PrecondMatrix_natDegree_le A₁ A₂ hP)

/-- Under `IsUnit Phat`, every order-`k` Krylov subspace of `ibs2PrecondMatrix A₁ A₂ Phat` has
dimension at most `Fintype.card ι₂ + Fintype.card ι₃ + 1`. -/
theorem finrank_krylovSubspace_ibs2PrecondMatrix_le (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat)
    (c : EuclideanSpace ℝ ((ι₁ ⊕ ι₂) ⊕ ι₃)) (k : ℕ) :
    Module.finrank ℝ ↥(Module.End.krylovSubspace (ibs2PrecondMatrix A₁ A₂ Phat).toEuclideanLin c k)
      ≤ Fintype.card ι₂ + Fintype.card ι₃ + 1 :=
  (finrank_krylovSubspace_toEuclideanLin_le_minpoly_natDegree _ c k).trans
    (minpoly_ibs2PrecondMatrix_natDegree_le A₁ A₂ hP)

/-- Under `IsUnit Phat`, every order-`k` Krylov subspace of `ibs3PrecondMatrix A₁ A₂ Phat` has
dimension at most `Fintype.card ι₂ + Fintype.card ι₃ + 1`. -/
theorem finrank_krylovSubspace_ibs3PrecondMatrix_le (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat)
    (c : EuclideanSpace ℝ ((ι₁ ⊕ ι₂) ⊕ ι₃)) (k : ℕ) :
    Module.finrank ℝ ↥(Module.End.krylovSubspace (ibs3PrecondMatrix A₁ A₂ Phat).toEuclideanLin c k)
      ≤ Fintype.card ι₂ + Fintype.card ι₃ + 1 :=
  (finrank_krylovSubspace_toEuclideanLin_le_minpoly_natDegree _ c k).trans
    (minpoly_ibs3PrecondMatrix_natDegree_le A₁ A₂ hP)

/-- Under `IsUnit Phat`, every order-`k` Krylov subspace of `ibs4PrecondMatrix A₁ A₂ Phat` has
dimension at most `Fintype.card ι₂ + Fintype.card ι₃ + 1`. -/
theorem finrank_krylovSubspace_ibs4PrecondMatrix_le (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat)
    (c : EuclideanSpace ℝ ((ι₁ ⊕ ι₂) ⊕ ι₃)) (k : ℕ) :
    Module.finrank ℝ ↥(Module.End.krylovSubspace (ibs4PrecondMatrix A₁ A₂ Phat).toEuclideanLin c k)
      ≤ Fintype.card ι₂ + Fintype.card ι₃ + 1 :=
  (finrank_krylovSubspace_toEuclideanLin_le_minpoly_natDegree _ c k).trans
    (minpoly_ibs4PrecondMatrix_natDegree_le A₁ A₂ hP)

/-- Positive-definite specialization of `finrank_krylovSubspace_ibs1PrecondMatrix_le`. -/
theorem finrank_krylovSubspace_ibs1PrecondMatrix_le_of_posDef (A₁ : Matrix ι₁ ι₂ ℝ)
    (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hPhat : Phat.PosDef)
    (c : EuclideanSpace ℝ ((ι₁ ⊕ ι₂) ⊕ ι₃)) (k : ℕ) :
    Module.finrank ℝ ↥(Module.End.krylovSubspace (ibs1PrecondMatrix A₁ A₂ Phat).toEuclideanLin c k)
      ≤ Fintype.card ι₂ + Fintype.card ι₃ + 1 :=
  finrank_krylovSubspace_ibs1PrecondMatrix_le A₁ A₂ hPhat.isUnit c k

/-- Positive-definite specialization of `finrank_krylovSubspace_ibs2PrecondMatrix_le`. -/
theorem finrank_krylovSubspace_ibs2PrecondMatrix_le_of_posDef (A₁ : Matrix ι₁ ι₂ ℝ)
    (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hPhat : Phat.PosDef)
    (c : EuclideanSpace ℝ ((ι₁ ⊕ ι₂) ⊕ ι₃)) (k : ℕ) :
    Module.finrank ℝ ↥(Module.End.krylovSubspace (ibs2PrecondMatrix A₁ A₂ Phat).toEuclideanLin c k)
      ≤ Fintype.card ι₂ + Fintype.card ι₃ + 1 :=
  finrank_krylovSubspace_ibs2PrecondMatrix_le A₁ A₂ hPhat.isUnit c k

/-- Positive-definite specialization of `finrank_krylovSubspace_ibs3PrecondMatrix_le`. -/
theorem finrank_krylovSubspace_ibs3PrecondMatrix_le_of_posDef (A₁ : Matrix ι₁ ι₂ ℝ)
    (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hPhat : Phat.PosDef)
    (c : EuclideanSpace ℝ ((ι₁ ⊕ ι₂) ⊕ ι₃)) (k : ℕ) :
    Module.finrank ℝ ↥(Module.End.krylovSubspace (ibs3PrecondMatrix A₁ A₂ Phat).toEuclideanLin c k)
      ≤ Fintype.card ι₂ + Fintype.card ι₃ + 1 :=
  finrank_krylovSubspace_ibs3PrecondMatrix_le A₁ A₂ hPhat.isUnit c k

/-- Positive-definite specialization of `finrank_krylovSubspace_ibs4PrecondMatrix_le`. -/
theorem finrank_krylovSubspace_ibs4PrecondMatrix_le_of_posDef (A₁ : Matrix ι₁ ι₂ ℝ)
    (A₂ : Matrix ι₃ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ} (hPhat : Phat.PosDef)
    (c : EuclideanSpace ℝ ((ι₁ ⊕ ι₂) ⊕ ι₃)) (k : ℕ) :
    Module.finrank ℝ ↥(Module.End.krylovSubspace (ibs4PrecondMatrix A₁ A₂ Phat).toEuclideanLin c k)
      ≤ Fintype.card ι₂ + Fintype.card ι₃ + 1 :=
  finrank_krylovSubspace_ibs4PrecondMatrix_le A₁ A₂ hPhat.isUnit c k

/-- Under `IsUnit Phat`, the full Krylov submodule of `ibs1PrecondMatrix A₁ A₂ Phat` generated by
any vector `c` has dimension at most `Fintype.card ι₂ + Fintype.card ι₃ + 1`. -/
theorem finrank_krylovSubmodule_ibs1PrecondMatrix_le (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) (c : EuclideanSpace ℝ ((ι₁ ⊕ ι₂) ⊕ ι₃)) :
    Module.finrank ℝ ↥(Module.End.krylovSubmodule (ibs1PrecondMatrix A₁ A₂ Phat).toEuclideanLin c)
      ≤ Fintype.card ι₂ + Fintype.card ι₃ + 1 :=
  (finrank_krylovSubmodule_toEuclideanLin_le_minpoly_natDegree _ c).trans
    (minpoly_ibs1PrecondMatrix_natDegree_le A₁ A₂ hP)

/-- Under `IsUnit Phat`, the full Krylov submodule of `ibs2PrecondMatrix A₁ A₂ Phat` generated by
any vector `c` has dimension at most `Fintype.card ι₂ + Fintype.card ι₃ + 1`. -/
theorem finrank_krylovSubmodule_ibs2PrecondMatrix_le (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) (c : EuclideanSpace ℝ ((ι₁ ⊕ ι₂) ⊕ ι₃)) :
    Module.finrank ℝ ↥(Module.End.krylovSubmodule (ibs2PrecondMatrix A₁ A₂ Phat).toEuclideanLin c)
      ≤ Fintype.card ι₂ + Fintype.card ι₃ + 1 :=
  (finrank_krylovSubmodule_toEuclideanLin_le_minpoly_natDegree _ c).trans
    (minpoly_ibs2PrecondMatrix_natDegree_le A₁ A₂ hP)

/-- Under `IsUnit Phat`, the full Krylov submodule of `ibs3PrecondMatrix A₁ A₂ Phat` generated by
any vector `c` has dimension at most `Fintype.card ι₂ + Fintype.card ι₃ + 1`. -/
theorem finrank_krylovSubmodule_ibs3PrecondMatrix_le (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) (c : EuclideanSpace ℝ ((ι₁ ⊕ ι₂) ⊕ ι₃)) :
    Module.finrank ℝ ↥(Module.End.krylovSubmodule (ibs3PrecondMatrix A₁ A₂ Phat).toEuclideanLin c)
      ≤ Fintype.card ι₂ + Fintype.card ι₃ + 1 :=
  (finrank_krylovSubmodule_toEuclideanLin_le_minpoly_natDegree _ c).trans
    (minpoly_ibs3PrecondMatrix_natDegree_le A₁ A₂ hP)

/-- Under `IsUnit Phat`, the full Krylov submodule of `ibs4PrecondMatrix A₁ A₂ Phat` generated by
any vector `c` has dimension at most `Fintype.card ι₂ + Fintype.card ι₃ + 1`. -/
theorem finrank_krylovSubmodule_ibs4PrecondMatrix_le (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) (c : EuclideanSpace ℝ ((ι₁ ⊕ ι₂) ⊕ ι₃)) :
    Module.finrank ℝ ↥(Module.End.krylovSubmodule (ibs4PrecondMatrix A₁ A₂ Phat).toEuclideanLin c)
      ≤ Fintype.card ι₂ + Fintype.card ι₃ + 1 :=
  (finrank_krylovSubmodule_toEuclideanLin_le_minpoly_natDegree _ c).trans
    (minpoly_ibs4PrecondMatrix_natDegree_le A₁ A₂ hP)

end IBSKrylovBounds

/-! ### 4. Left-Preconditioned Right-Hand Sides and `(n + q + 1)`-Step GMRES Termination -/

section PrecondGMRES

variable {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
variable [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]

/-- Left-preconditioned Euclidean right-hand side `M₁⁻¹ b̃` for the `IBS1` method. -/
noncomputable def ibs1PrecondRhs (A₁ : Matrix ι₁ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ)
    (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) : EuclideanSpace ℝ ((ι₁ ⊕ ι₂) ⊕ ι₃) :=
  (ibs1M ι₁ ι₃ Phat)⁻¹.toEuclideanLin (WithLp.toLp 2 (ilsBlockRhs A₁ b₁ b₂))

/-- Left-preconditioned Euclidean right-hand side `M₂⁻¹ b̃` for the `IBS2` method. -/
noncomputable def ibs2PrecondRhs (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    (Phat : Matrix ι₂ ι₂ ℝ) (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) : EuclideanSpace ℝ ((ι₁ ⊕ ι₂) ⊕ ι₃) :=
  (ibs2M ι₁ A₂ Phat)⁻¹.toEuclideanLin (WithLp.toLp 2 (ilsBlockRhs A₁ b₁ b₂))

/-- Left-preconditioned Euclidean right-hand side `M₃⁻¹ b̃` for the `IBS3` method. -/
noncomputable def ibs3PrecondRhs (A₁ : Matrix ι₁ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ)
    (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) : EuclideanSpace ℝ ((ι₁ ⊕ ι₂) ⊕ ι₃) :=
  (ibs3M ι₃ A₁ Phat)⁻¹.toEuclideanLin (WithLp.toLp 2 (ilsBlockRhs A₁ b₁ b₂))

/-- Left-preconditioned Euclidean right-hand side `M₄⁻¹ b̃` for the `IBS4` method. -/
noncomputable def ibs4PrecondRhs (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    (Phat : Matrix ι₂ ι₂ ℝ) (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) : EuclideanSpace ℝ ((ι₁ ⊕ ι₂) ⊕ ι₃) :=
  (ibs4M A₁ A₂ Phat)⁻¹.toEuclideanLin (WithLp.toLp 2 (ilsBlockRhs A₁ b₁ b₂))

/-- Definitional unfolding of `ibs1PrecondRhs`. -/
theorem ibs1PrecondRhs_def (A₁ : Matrix ι₁ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ)
    (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) :
    ibs1PrecondRhs A₁ Phat b₁ b₂ =
      (ibs1M ι₁ ι₃ Phat)⁻¹.toEuclideanLin (WithLp.toLp 2 (ilsBlockRhs A₁ b₁ b₂)) := by rfl

/-- Definitional unfolding of `ibs2PrecondRhs`. -/
theorem ibs2PrecondRhs_def (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ)
    (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) :
    ibs2PrecondRhs A₁ A₂ Phat b₁ b₂ =
      (ibs2M ι₁ A₂ Phat)⁻¹.toEuclideanLin (WithLp.toLp 2 (ilsBlockRhs A₁ b₁ b₂)) := by rfl

/-- Definitional unfolding of `ibs3PrecondRhs`. -/
theorem ibs3PrecondRhs_def (A₁ : Matrix ι₁ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ)
    (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) :
    ibs3PrecondRhs A₁ Phat b₁ b₂ =
      (ibs3M ι₃ A₁ Phat)⁻¹.toEuclideanLin (WithLp.toLp 2 (ilsBlockRhs A₁ b₁ b₂)) := by rfl

/-- Definitional unfolding of `ibs4PrecondRhs`. -/
theorem ibs4PrecondRhs_def (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ)
    (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) :
    ibs4PrecondRhs A₁ A₂ Phat b₁ b₂ =
      (ibs4M A₁ A₂ Phat)⁻¹.toEuclideanLin (WithLp.toLp 2 (ilsBlockRhs A₁ b₁ b₂)) := by rfl

/-- Underlying coordinate vector of `ibs1PrecondRhs`. -/
@[simp, grind =] theorem ofLp_ibs1PrecondRhs (A₁ : Matrix ι₁ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ)
    (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) :
    WithLp.ofLp (ibs1PrecondRhs A₁ Phat b₁ b₂) =
      (ibs1M ι₁ ι₃ Phat)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂ := by
  rw [ibs1PrecondRhs_def, toLpLin_apply, WithLp.ofLp_toLp]

/-- Underlying coordinate vector of `ibs2PrecondRhs`. -/
@[simp, grind =] theorem ofLp_ibs2PrecondRhs (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    (Phat : Matrix ι₂ ι₂ ℝ) (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) :
    WithLp.ofLp (ibs2PrecondRhs A₁ A₂ Phat b₁ b₂) =
      (ibs2M ι₁ A₂ Phat)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂ := by
  rw [ibs2PrecondRhs_def, toLpLin_apply, WithLp.ofLp_toLp]

/-- Underlying coordinate vector of `ibs3PrecondRhs`. -/
@[simp, grind =] theorem ofLp_ibs3PrecondRhs (A₁ : Matrix ι₁ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ)
    (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) :
    WithLp.ofLp (ibs3PrecondRhs A₁ Phat b₁ b₂) =
      (ibs3M ι₃ A₁ Phat)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂ := by
  rw [ibs3PrecondRhs_def, toLpLin_apply, WithLp.ofLp_toLp]

/-- Underlying coordinate vector of `ibs4PrecondRhs`. -/
@[simp, grind =] theorem ofLp_ibs4PrecondRhs (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    (Phat : Matrix ι₂ ι₂ ℝ) (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) :
    WithLp.ofLp (ibs4PrecondRhs A₁ A₂ Phat b₁ b₂) =
      (ibs4M A₁ A₂ Phat)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂ := by
  rw [ibs4PrecondRhs_def, toLpLin_apply, WithLp.ofLp_toLp]

/-- Explicit `3`-block formula for `ibs1PrecondRhs` under `IsUnit Phat`. -/
theorem ibs1PrecondRhs_eq_toLp_vec3 (A₁ : Matrix ι₁ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ}
    (hP : IsUnit Phat) (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) :
    ibs1PrecondRhs A₁ Phat b₁ b₂ =
      WithLp.toLp 2 (vec3 b₁ (Phat⁻¹ *ᵥ (A₁ᵀ *ᵥ b₁)) b₂) := by
  apply WithLp.ofLp_injective 2
  rw [ofLp_ibs1PrecondRhs, ibs1M_inv ι₁ ι₃ hP, ilsBlockRhs_def, fromBlocks3_mulVec_vec3,
    WithLp.ofLp_toLp]
  simp

/-- Explicit `3`-block formula for `ibs2PrecondRhs` under `IsUnit Phat`. -/
theorem ibs2PrecondRhs_eq_toLp_vec3 (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) :
    ibs2PrecondRhs A₁ A₂ Phat b₁ b₂ =
      WithLp.toLp 2 (vec3 b₁ (Phat⁻¹ *ᵥ (A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂)) b₂) := by
  apply WithLp.ofLp_injective 2
  rw [ofLp_ibs2PrecondRhs, ibs2M_inv ι₁ A₂ hP, ilsBlockRhs_def, fromBlocks3_mulVec_vec3,
    WithLp.ofLp_toLp]
  simp only [one_mulVec, zero_mulVec, zero_add, add_zero, neg_mulVec]
  rw [vec3_ext_iff]
  refine ⟨rfl, ?_, rfl⟩
  rw [mulVec_sub, ← mulVec_mulVec, sub_eq_add_neg]

/-- Explicit `3`-block formula for `ibs3PrecondRhs` under `IsUnit Phat`. -/
theorem ibs3PrecondRhs_eq_toLp_vec3 (A₁ : Matrix ι₁ ι₂ ℝ) {Phat : Matrix ι₂ ι₂ ℝ}
    (hP : IsUnit Phat) (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) :
    ibs3PrecondRhs A₁ Phat b₁ b₂ =
      WithLp.toLp 2 (vec3 (b₁ - A₁ *ᵥ (Phat⁻¹ *ᵥ (A₁ᵀ *ᵥ b₁))) (Phat⁻¹ *ᵥ (A₁ᵀ *ᵥ b₁)) b₂) := by
  apply WithLp.ofLp_injective 2
  rw [ofLp_ibs3PrecondRhs, ibs3M_inv ι₃ A₁ hP, ilsBlockRhs_def, fromBlocks3_mulVec_vec3,
    WithLp.ofLp_toLp]
  simp only [one_mulVec, zero_mulVec, zero_add, add_zero, neg_mulVec]
  rw [vec3_ext_iff]
  refine ⟨?_, rfl, rfl⟩
  rw [← mulVec_mulVec, sub_eq_add_neg]

/-- Explicit `3`-block formula for `ibs4PrecondRhs` under `IsUnit Phat`. -/
theorem ibs4PrecondRhs_eq_toLp_vec3 (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) :
    ibs4PrecondRhs A₁ A₂ Phat b₁ b₂ =
      WithLp.toLp 2
        (vec3 (b₁ - A₁ *ᵥ (Phat⁻¹ *ᵥ (A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂)))
          (Phat⁻¹ *ᵥ (A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂)) b₂) := by
  apply WithLp.ofLp_injective 2
  rw [ofLp_ibs4PrecondRhs, ibs4M_inv A₁ A₂ hP, ilsBlockRhs_def, fromBlocks3_mulVec_vec3,
    WithLp.ofLp_toLp]
  simp only [one_mulVec, zero_mulVec, zero_add, add_zero, neg_mulVec]
  rw [vec3_ext_iff]
  refine ⟨?_, ?_, rfl⟩
  · rw [mulVec_sub, mulVec_sub, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]; abel
  · rw [mulVec_sub, ← mulVec_mulVec]; abel

private lemma leftPrecond_gmresIterate_eq_of_isUnit
    {M : Matrix ((ι₁ ⊕ ι₂) ⊕ ι₃) ((ι₁ ⊕ ι₂) ⊕ ι₃) ℝ}
    {P : Matrix ((ι₁ ⊕ ι₂) ⊕ ι₃) ((ι₁ ⊕ ι₂) ⊕ ι₃) ℝ}
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ}
    (hM : IsUnit M) (hA : IsUnit (A₁ᵀ * A₁ - A₂ᵀ * A₂))
    (hP_eq : P = M⁻¹ * ilsBlockMatrix A₁ A₂)
    {k : ℕ} (hk : (minpoly ℝ P).natDegree ≤ k)
    (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ)
    (x₀ : EuclideanSpace ℝ ((ι₁ ⊕ ι₂) ⊕ ι₃)) :
    let r_pre := M⁻¹.toEuclideanLin (WithLp.toLp 2 (ilsBlockRhs A₁ b₁ b₂))
    r_pre - P.toEuclideanLin (P.gmresIterate r_pre x₀ k) = 0 ∧
      WithLp.ofLp (P.gmresIterate r_pre x₀ k) =
        (ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂ ∧
      (fun j ↦ WithLp.ofLp (P.gmresIterate r_pre x₀ k) (Sum.inl (Sum.inr j))) =
        (A₁ᵀ * A₁ - A₂ᵀ * A₂)⁻¹ *ᵥ (A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂) := by
  intro r_pre
  let B := ilsBlockMatrix A₁ A₂
  have hB : IsUnit B := isUnit_ilsBlockMatrix_iff.mpr hA
  have hdetM : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM
  have hdetB : IsUnit B.det := B.isUnit_iff_isUnit_det.mp hB
  have hP_unit : IsUnit P := by
    rw [hP_eq]
    exact (isUnit_nonsing_inv_iff.mpr hM).mul hB
  obtain ⟨hres, hgmres⟩ :=
    gmresIterate_eq_inv_toEuclideanLin_of_minpoly_natDegree_le hP_unit hk r_pre x₀
  have hPinv : P⁻¹ = B⁻¹ * M := by
    rw [hP_eq]
    apply Matrix.inv_eq_right_inv
    calc (M⁻¹ * B) * (B⁻¹ * M)
        = M⁻¹ * (B * B⁻¹) * M := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [mul_nonsing_inv B hdetB, Matrix.mul_one, nonsing_inv_mul M hdetM]
  have hprod : P⁻¹ * M⁻¹ = B⁻¹ := by
    rw [hPinv, Matrix.mul_assoc, mul_nonsing_inv M hdetM, Matrix.mul_one]
  have hsol : WithLp.ofLp (P.gmresIterate r_pre x₀ k) = B⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂ := by
    rw [hgmres]
    change WithLp.ofLp (P⁻¹.toEuclideanLin (M⁻¹.toEuclideanLin
      (WithLp.toLp 2 (ilsBlockRhs A₁ b₁ b₂)))) = _
    rw [show P⁻¹.toEuclideanLin (M⁻¹.toEuclideanLin (WithLp.toLp 2 (ilsBlockRhs A₁ b₁ b₂))) =
        (P⁻¹ * M⁻¹).toEuclideanLin (WithLp.toLp 2 (ilsBlockRhs A₁ b₁ b₂)) by
      simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same],
      hprod, toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp]
  have hmid : (fun j ↦ WithLp.ofLp (P.gmresIterate r_pre x₀ k) (Sum.inl (Sum.inr j))) =
      (A₁ᵀ * A₁ - A₂ᵀ * A₂)⁻¹ *ᵥ (A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂) := by
    ext j
    rw [hsol, show B = ilsBlockMatrix A₁ A₂ from rfl, ilsBlockMatrix_inv_mulVec_ilsBlockRhs hA,
      vec3_inl_inr]
  exact ⟨hres, hsol, hmid⟩

private lemma leftPrecond_gmres_termination_of_posDef
    {M : Matrix ((ι₁ ⊕ ι₂) ⊕ ι₃) ((ι₁ ⊕ ι₂) ⊕ ι₃) ℝ}
    {P : Matrix ((ι₁ ⊕ ι₂) ⊕ ι₃) ((ι₁ ⊕ ι₂) ⊕ ι₃) ℝ}
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ}
    (hM : IsUnit M) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (hP_eq : P = M⁻¹ * ilsBlockMatrix A₁ A₂)
    {k : ℕ} (hk : (minpoly ℝ P).natDegree ≤ k)
    (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ)
    (x₀ : EuclideanSpace ℝ ((ι₁ ⊕ ι₂) ⊕ ι₃)) :
    let r_pre := M⁻¹.toEuclideanLin (WithLp.toLp 2 (ilsBlockRhs A₁ b₁ b₂))
    let xk : ι₂ → ℝ := fun j ↦ WithLp.ofLp (P.gmresIterate r_pre x₀ k) (Sum.inl (Sum.inr j))
    r_pre - P.toEuclideanLin (P.gmresIterate r_pre x₀ k) = 0 ∧
      WithLp.ofLp (P.gmresIterate r_pre x₀ k) =
        (ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂ ∧
      (xk = (A₁ᵀ * A₁ - A₂ᵀ * A₂)⁻¹ *ᵥ (A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂) ∧
        ∀ y : ι₂ → ℝ, ilsObjective A₁ A₂ b₁ b₂ xk ≤ ilsObjective A₁ A₂ b₁ b₂ y) := by
  intro r_pre xk
  obtain ⟨hres, hsol, hmid⟩ :=
    leftPrecond_gmresIterate_eq_of_isUnit hM hspd.isUnit hP_eq hk b₁ b₂ x₀
  have hdetH : IsUnit (A₁ᵀ * A₁ - A₂ᵀ * A₂).det :=
    (A₁ᵀ * A₁ - A₂ᵀ * A₂).isUnit_iff_isUnit_det.mp hspd.isUnit
  have hnorm : (A₁ᵀ * A₁ - A₂ᵀ * A₂) *ᵥ xk = A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂ := by
    rw [show xk = (A₁ᵀ * A₁ - A₂ᵀ * A₂)⁻¹ *ᵥ (A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂) from hmid,
      mulVec_mulVec, mul_nonsing_inv _ hdetH, one_mulVec]
  exact ⟨hres, hsol, hmid, (forall_ilsObjective_le_iff_normalEq hspd b₁ b₂ xk).mpr hnorm⟩

/-- Exact-arithmetic GMRES termination for `IBS1` under `IsUnit Phat` and
`IsUnit (A₁ᵀ * A₁ - A₂ᵀ * A₂)` for every iteration count `k ≥ card ι₂ + card ι₃ + 1`. -/
theorem ibs1_gmresIterate_eq_of_isUnit {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ}
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) (hA : IsUnit (A₁ᵀ * A₁ - A₂ᵀ * A₂))
    (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) (x₀ : EuclideanSpace ℝ ((ι₁ ⊕ ι₂) ⊕ ι₃))
    {k : ℕ} (hk : Fintype.card ι₂ + Fintype.card ι₃ + 1 ≤ k) :
    ibs1PrecondRhs A₁ Phat b₁ b₂ -
        (ibs1PrecondMatrix A₁ A₂ Phat).toEuclideanLin
          ((ibs1PrecondMatrix A₁ A₂ Phat).gmresIterate (ibs1PrecondRhs A₁ Phat b₁ b₂) x₀ k) = 0 ∧
      WithLp.ofLp ((ibs1PrecondMatrix A₁ A₂ Phat).gmresIterate
          (ibs1PrecondRhs A₁ Phat b₁ b₂) x₀ k) =
        (ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂ ∧
      (fun j ↦ WithLp.ofLp ((ibs1PrecondMatrix A₁ A₂ Phat).gmresIterate
          (ibs1PrecondRhs A₁ Phat b₁ b₂) x₀ k) (Sum.inl (Sum.inr j))) =
        (A₁ᵀ * A₁ - A₂ᵀ * A₂)⁻¹ *ᵥ (A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂) := by
  rw [ibs1PrecondRhs_def]
  exact leftPrecond_gmresIterate_eq_of_isUnit (isUnit_ibs1M_iff.mpr hP) hA
    (ibs1PrecondMatrix_def A₁ A₂ Phat)
    ((minpoly_ibs1PrecondMatrix_natDegree_le A₁ A₂ hP).trans hk) b₁ b₂ x₀

/-- Exact-arithmetic GMRES termination for `IBS2` under `IsUnit Phat` and
`IsUnit (A₁ᵀ * A₁ - A₂ᵀ * A₂)` for every iteration count `k ≥ card ι₂ + card ι₃ + 1`. -/
theorem ibs2_gmresIterate_eq_of_isUnit {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ}
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) (hA : IsUnit (A₁ᵀ * A₁ - A₂ᵀ * A₂))
    (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) (x₀ : EuclideanSpace ℝ ((ι₁ ⊕ ι₂) ⊕ ι₃))
    {k : ℕ} (hk : Fintype.card ι₂ + Fintype.card ι₃ + 1 ≤ k) :
    ibs2PrecondRhs A₁ A₂ Phat b₁ b₂ -
        (ibs2PrecondMatrix A₁ A₂ Phat).toEuclideanLin
          ((ibs2PrecondMatrix A₁ A₂ Phat).gmresIterate
            (ibs2PrecondRhs A₁ A₂ Phat b₁ b₂) x₀ k) = 0 ∧
      WithLp.ofLp ((ibs2PrecondMatrix A₁ A₂ Phat).gmresIterate
          (ibs2PrecondRhs A₁ A₂ Phat b₁ b₂) x₀ k) =
        (ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂ ∧
      (fun j ↦ WithLp.ofLp ((ibs2PrecondMatrix A₁ A₂ Phat).gmresIterate
          (ibs2PrecondRhs A₁ A₂ Phat b₁ b₂) x₀ k) (Sum.inl (Sum.inr j))) =
        (A₁ᵀ * A₁ - A₂ᵀ * A₂)⁻¹ *ᵥ (A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂) := by
  rw [ibs2PrecondRhs_def]
  exact leftPrecond_gmresIterate_eq_of_isUnit (isUnit_ibs2M_iff.mpr hP) hA
    (ibs2PrecondMatrix_def A₁ A₂ Phat)
    ((minpoly_ibs2PrecondMatrix_natDegree_le A₁ A₂ hP).trans hk) b₁ b₂ x₀

/-- Exact-arithmetic GMRES termination for `IBS3` under `IsUnit Phat` and
`IsUnit (A₁ᵀ * A₁ - A₂ᵀ * A₂)` for every iteration count `k ≥ card ι₂ + card ι₃ + 1`. -/
theorem ibs3_gmresIterate_eq_of_isUnit {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ}
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) (hA : IsUnit (A₁ᵀ * A₁ - A₂ᵀ * A₂))
    (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) (x₀ : EuclideanSpace ℝ ((ι₁ ⊕ ι₂) ⊕ ι₃))
    {k : ℕ} (hk : Fintype.card ι₂ + Fintype.card ι₃ + 1 ≤ k) :
    ibs3PrecondRhs A₁ Phat b₁ b₂ -
        (ibs3PrecondMatrix A₁ A₂ Phat).toEuclideanLin
          ((ibs3PrecondMatrix A₁ A₂ Phat).gmresIterate (ibs3PrecondRhs A₁ Phat b₁ b₂) x₀ k) = 0 ∧
      WithLp.ofLp ((ibs3PrecondMatrix A₁ A₂ Phat).gmresIterate
          (ibs3PrecondRhs A₁ Phat b₁ b₂) x₀ k) =
        (ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂ ∧
      (fun j ↦ WithLp.ofLp ((ibs3PrecondMatrix A₁ A₂ Phat).gmresIterate
          (ibs3PrecondRhs A₁ Phat b₁ b₂) x₀ k) (Sum.inl (Sum.inr j))) =
        (A₁ᵀ * A₁ - A₂ᵀ * A₂)⁻¹ *ᵥ (A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂) := by
  rw [ibs3PrecondRhs_def]
  exact leftPrecond_gmresIterate_eq_of_isUnit (isUnit_ibs3M_iff.mpr hP) hA
    (ibs3PrecondMatrix_def A₁ A₂ Phat)
    ((minpoly_ibs3PrecondMatrix_natDegree_le A₁ A₂ hP).trans hk) b₁ b₂ x₀

/-- Exact-arithmetic GMRES termination for `IBS4` under `IsUnit Phat` and
`IsUnit (A₁ᵀ * A₁ - A₂ᵀ * A₂)` for every iteration count `k ≥ card ι₂ + card ι₃ + 1`. -/
theorem ibs4_gmresIterate_eq_of_isUnit {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ}
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) (hA : IsUnit (A₁ᵀ * A₁ - A₂ᵀ * A₂))
    (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) (x₀ : EuclideanSpace ℝ ((ι₁ ⊕ ι₂) ⊕ ι₃))
    {k : ℕ} (hk : Fintype.card ι₂ + Fintype.card ι₃ + 1 ≤ k) :
    ibs4PrecondRhs A₁ A₂ Phat b₁ b₂ -
        (ibs4PrecondMatrix A₁ A₂ Phat).toEuclideanLin
          ((ibs4PrecondMatrix A₁ A₂ Phat).gmresIterate
            (ibs4PrecondRhs A₁ A₂ Phat b₁ b₂) x₀ k) = 0 ∧
      WithLp.ofLp ((ibs4PrecondMatrix A₁ A₂ Phat).gmresIterate
          (ibs4PrecondRhs A₁ A₂ Phat b₁ b₂) x₀ k) =
        (ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂ ∧
      (fun j ↦ WithLp.ofLp ((ibs4PrecondMatrix A₁ A₂ Phat).gmresIterate
          (ibs4PrecondRhs A₁ A₂ Phat b₁ b₂) x₀ k) (Sum.inl (Sum.inr j))) =
        (A₁ᵀ * A₁ - A₂ᵀ * A₂)⁻¹ *ᵥ (A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂) := by
  rw [ibs4PrecondRhs_def]
  exact leftPrecond_gmresIterate_eq_of_isUnit (isUnit_ibs4M_iff.mpr hP) hA
    (ibs4PrecondMatrix_def A₁ A₂ Phat)
    ((minpoly_ibs4PrecondMatrix_natDegree_le A₁ A₂ hP).trans hk) b₁ b₂ x₀

/-- Specialization of `ibs1_gmresIterate_eq_of_isUnit` at `k = card ι₂ + card ι₃ + 1`. -/
theorem ibs1_gmresIterate_eq_of_isUnit_at_bound {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ}
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) (hA : IsUnit (A₁ᵀ * A₁ - A₂ᵀ * A₂))
    (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) (x₀ : EuclideanSpace ℝ ((ι₁ ⊕ ι₂) ⊕ ι₃)) :
    ibs1PrecondRhs A₁ Phat b₁ b₂ -
        (ibs1PrecondMatrix A₁ A₂ Phat).toEuclideanLin
          ((ibs1PrecondMatrix A₁ A₂ Phat).gmresIterate (ibs1PrecondRhs A₁ Phat b₁ b₂) x₀
            (Fintype.card ι₂ + Fintype.card ι₃ + 1)) = 0 ∧
      WithLp.ofLp ((ibs1PrecondMatrix A₁ A₂ Phat).gmresIterate
          (ibs1PrecondRhs A₁ Phat b₁ b₂) x₀ (Fintype.card ι₂ + Fintype.card ι₃ + 1)) =
        (ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂ ∧
      (fun j ↦ WithLp.ofLp ((ibs1PrecondMatrix A₁ A₂ Phat).gmresIterate
          (ibs1PrecondRhs A₁ Phat b₁ b₂) x₀ (Fintype.card ι₂ + Fintype.card ι₃ + 1))
            (Sum.inl (Sum.inr j))) =
        (A₁ᵀ * A₁ - A₂ᵀ * A₂)⁻¹ *ᵥ (A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂) :=
  ibs1_gmresIterate_eq_of_isUnit hP hA b₁ b₂ x₀ le_rfl

/-- Specialization of `ibs2_gmresIterate_eq_of_isUnit` at `k = card ι₂ + card ι₃ + 1`. -/
theorem ibs2_gmresIterate_eq_of_isUnit_at_bound {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ}
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) (hA : IsUnit (A₁ᵀ * A₁ - A₂ᵀ * A₂))
    (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) (x₀ : EuclideanSpace ℝ ((ι₁ ⊕ ι₂) ⊕ ι₃)) :
    ibs2PrecondRhs A₁ A₂ Phat b₁ b₂ -
        (ibs2PrecondMatrix A₁ A₂ Phat).toEuclideanLin
          ((ibs2PrecondMatrix A₁ A₂ Phat).gmresIterate
            (ibs2PrecondRhs A₁ A₂ Phat b₁ b₂) x₀
            (Fintype.card ι₂ + Fintype.card ι₃ + 1)) = 0 ∧
      WithLp.ofLp ((ibs2PrecondMatrix A₁ A₂ Phat).gmresIterate
          (ibs2PrecondRhs A₁ A₂ Phat b₁ b₂) x₀ (Fintype.card ι₂ + Fintype.card ι₃ + 1)) =
        (ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂ ∧
      (fun j ↦ WithLp.ofLp ((ibs2PrecondMatrix A₁ A₂ Phat).gmresIterate
          (ibs2PrecondRhs A₁ A₂ Phat b₁ b₂) x₀ (Fintype.card ι₂ + Fintype.card ι₃ + 1))
            (Sum.inl (Sum.inr j))) =
        (A₁ᵀ * A₁ - A₂ᵀ * A₂)⁻¹ *ᵥ (A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂) :=
  ibs2_gmresIterate_eq_of_isUnit hP hA b₁ b₂ x₀ le_rfl

/-- Specialization of `ibs3_gmresIterate_eq_of_isUnit` at `k = card ι₂ + card ι₃ + 1`. -/
theorem ibs3_gmresIterate_eq_of_isUnit_at_bound {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ}
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) (hA : IsUnit (A₁ᵀ * A₁ - A₂ᵀ * A₂))
    (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) (x₀ : EuclideanSpace ℝ ((ι₁ ⊕ ι₂) ⊕ ι₃)) :
    ibs3PrecondRhs A₁ Phat b₁ b₂ -
        (ibs3PrecondMatrix A₁ A₂ Phat).toEuclideanLin
          ((ibs3PrecondMatrix A₁ A₂ Phat).gmresIterate (ibs3PrecondRhs A₁ Phat b₁ b₂) x₀
            (Fintype.card ι₂ + Fintype.card ι₃ + 1)) = 0 ∧
      WithLp.ofLp ((ibs3PrecondMatrix A₁ A₂ Phat).gmresIterate
          (ibs3PrecondRhs A₁ Phat b₁ b₂) x₀ (Fintype.card ι₂ + Fintype.card ι₃ + 1)) =
        (ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂ ∧
      (fun j ↦ WithLp.ofLp ((ibs3PrecondMatrix A₁ A₂ Phat).gmresIterate
          (ibs3PrecondRhs A₁ Phat b₁ b₂) x₀ (Fintype.card ι₂ + Fintype.card ι₃ + 1))
            (Sum.inl (Sum.inr j))) =
        (A₁ᵀ * A₁ - A₂ᵀ * A₂)⁻¹ *ᵥ (A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂) :=
  ibs3_gmresIterate_eq_of_isUnit hP hA b₁ b₂ x₀ le_rfl

/-- Specialization of `ibs4_gmresIterate_eq_of_isUnit` at `k = card ι₂ + card ι₃ + 1`. -/
theorem ibs4_gmresIterate_eq_of_isUnit_at_bound {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ}
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) (hA : IsUnit (A₁ᵀ * A₁ - A₂ᵀ * A₂))
    (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) (x₀ : EuclideanSpace ℝ ((ι₁ ⊕ ι₂) ⊕ ι₃)) :
    ibs4PrecondRhs A₁ A₂ Phat b₁ b₂ -
        (ibs4PrecondMatrix A₁ A₂ Phat).toEuclideanLin
          ((ibs4PrecondMatrix A₁ A₂ Phat).gmresIterate
            (ibs4PrecondRhs A₁ A₂ Phat b₁ b₂) x₀
            (Fintype.card ι₂ + Fintype.card ι₃ + 1)) = 0 ∧
      WithLp.ofLp ((ibs4PrecondMatrix A₁ A₂ Phat).gmresIterate
          (ibs4PrecondRhs A₁ A₂ Phat b₁ b₂) x₀ (Fintype.card ι₂ + Fintype.card ι₃ + 1)) =
        (ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂ ∧
      (fun j ↦ WithLp.ofLp ((ibs4PrecondMatrix A₁ A₂ Phat).gmresIterate
          (ibs4PrecondRhs A₁ A₂ Phat b₁ b₂) x₀ (Fintype.card ι₂ + Fintype.card ι₃ + 1))
            (Sum.inl (Sum.inr j))) =
        (A₁ᵀ * A₁ - A₂ᵀ * A₂)⁻¹ *ᵥ (A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂) :=
  ibs4_gmresIterate_eq_of_isUnit hP hA b₁ b₂ x₀ le_rfl

/-- Exact-arithmetic GMRES termination for `IBS1` under `Phat.PosDef` and
`(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`: for every `k ≥ card ι₂ + card ι₃ + 1`, the preconditioned GMRES
residual vanishes, the `3 × 3` block solution is recovered exactly, and the middle block equals the
unique global minimizer of `ilsObjective`. -/
theorem ibs1_gmres_termination {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ}
    {Phat : Matrix ι₂ ι₂ ℝ} (hPhat : Phat.PosDef) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) (x₀ : EuclideanSpace ℝ ((ι₁ ⊕ ι₂) ⊕ ι₃))
    {k : ℕ} (hk : Fintype.card ι₂ + Fintype.card ι₃ + 1 ≤ k) :
    ibs1PrecondRhs A₁ Phat b₁ b₂ -
        (ibs1PrecondMatrix A₁ A₂ Phat).toEuclideanLin
          ((ibs1PrecondMatrix A₁ A₂ Phat).gmresIterate (ibs1PrecondRhs A₁ Phat b₁ b₂) x₀ k) = 0 ∧
      WithLp.ofLp ((ibs1PrecondMatrix A₁ A₂ Phat).gmresIterate
          (ibs1PrecondRhs A₁ Phat b₁ b₂) x₀ k) =
        (ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂ ∧
      (let xk : ι₂ → ℝ := fun j ↦ WithLp.ofLp
          ((ibs1PrecondMatrix A₁ A₂ Phat).gmresIterate (ibs1PrecondRhs A₁ Phat b₁ b₂) x₀ k)
          (Sum.inl (Sum.inr j));
        xk = (A₁ᵀ * A₁ - A₂ᵀ * A₂)⁻¹ *ᵥ (A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂) ∧
          ∀ y : ι₂ → ℝ, ilsObjective A₁ A₂ b₁ b₂ xk ≤ ilsObjective A₁ A₂ b₁ b₂ y) := by
  dsimp only
  rw [ibs1PrecondRhs_def]
  exact leftPrecond_gmres_termination_of_posDef (isUnit_ibs1M_iff.mpr hPhat.isUnit) hspd
    (ibs1PrecondMatrix_def A₁ A₂ Phat)
    ((minpoly_ibs1PrecondMatrix_natDegree_le_of_posDef A₁ A₂ hPhat).trans hk) b₁ b₂ x₀

/-- Exact-arithmetic GMRES termination for `IBS2` under `Phat.PosDef` and
`(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`: for every `k ≥ card ι₂ + card ι₃ + 1`, the preconditioned GMRES
residual vanishes, the `3 × 3` block solution is recovered exactly, and the middle block equals the
unique global minimizer of `ilsObjective`. -/
theorem ibs2_gmres_termination {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ}
    {Phat : Matrix ι₂ ι₂ ℝ} (hPhat : Phat.PosDef) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) (x₀ : EuclideanSpace ℝ ((ι₁ ⊕ ι₂) ⊕ ι₃))
    {k : ℕ} (hk : Fintype.card ι₂ + Fintype.card ι₃ + 1 ≤ k) :
    ibs2PrecondRhs A₁ A₂ Phat b₁ b₂ -
        (ibs2PrecondMatrix A₁ A₂ Phat).toEuclideanLin
          ((ibs2PrecondMatrix A₁ A₂ Phat).gmresIterate
            (ibs2PrecondRhs A₁ A₂ Phat b₁ b₂) x₀ k) = 0 ∧
      WithLp.ofLp ((ibs2PrecondMatrix A₁ A₂ Phat).gmresIterate
          (ibs2PrecondRhs A₁ A₂ Phat b₁ b₂) x₀ k) =
        (ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂ ∧
      (let xk : ι₂ → ℝ := fun j ↦ WithLp.ofLp
          ((ibs2PrecondMatrix A₁ A₂ Phat).gmresIterate (ibs2PrecondRhs A₁ A₂ Phat b₁ b₂) x₀ k)
          (Sum.inl (Sum.inr j));
        xk = (A₁ᵀ * A₁ - A₂ᵀ * A₂)⁻¹ *ᵥ (A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂) ∧
          ∀ y : ι₂ → ℝ, ilsObjective A₁ A₂ b₁ b₂ xk ≤ ilsObjective A₁ A₂ b₁ b₂ y) := by
  dsimp only
  rw [ibs2PrecondRhs_def]
  exact leftPrecond_gmres_termination_of_posDef (isUnit_ibs2M_iff.mpr hPhat.isUnit) hspd
    (ibs2PrecondMatrix_def A₁ A₂ Phat)
    ((minpoly_ibs2PrecondMatrix_natDegree_le_of_posDef A₁ A₂ hPhat).trans hk) b₁ b₂ x₀

/-- Exact-arithmetic GMRES termination for `IBS3` under `Phat.PosDef` and
`(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`: for every `k ≥ card ι₂ + card ι₃ + 1`, the preconditioned GMRES
residual vanishes, the `3 × 3` block solution is recovered exactly, and the middle block equals the
unique global minimizer of `ilsObjective`. -/
theorem ibs3_gmres_termination {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ}
    {Phat : Matrix ι₂ ι₂ ℝ} (hPhat : Phat.PosDef) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) (x₀ : EuclideanSpace ℝ ((ι₁ ⊕ ι₂) ⊕ ι₃))
    {k : ℕ} (hk : Fintype.card ι₂ + Fintype.card ι₃ + 1 ≤ k) :
    ibs3PrecondRhs A₁ Phat b₁ b₂ -
        (ibs3PrecondMatrix A₁ A₂ Phat).toEuclideanLin
          ((ibs3PrecondMatrix A₁ A₂ Phat).gmresIterate (ibs3PrecondRhs A₁ Phat b₁ b₂) x₀ k) = 0 ∧
      WithLp.ofLp ((ibs3PrecondMatrix A₁ A₂ Phat).gmresIterate
          (ibs3PrecondRhs A₁ Phat b₁ b₂) x₀ k) =
        (ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂ ∧
      (let xk : ι₂ → ℝ := fun j ↦ WithLp.ofLp
          ((ibs3PrecondMatrix A₁ A₂ Phat).gmresIterate (ibs3PrecondRhs A₁ Phat b₁ b₂) x₀ k)
          (Sum.inl (Sum.inr j));
        xk = (A₁ᵀ * A₁ - A₂ᵀ * A₂)⁻¹ *ᵥ (A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂) ∧
          ∀ y : ι₂ → ℝ, ilsObjective A₁ A₂ b₁ b₂ xk ≤ ilsObjective A₁ A₂ b₁ b₂ y) := by
  dsimp only
  rw [ibs3PrecondRhs_def]
  exact leftPrecond_gmres_termination_of_posDef (isUnit_ibs3M_iff.mpr hPhat.isUnit) hspd
    (ibs3PrecondMatrix_def A₁ A₂ Phat)
    ((minpoly_ibs3PrecondMatrix_natDegree_le_of_posDef A₁ A₂ hPhat).trans hk) b₁ b₂ x₀

/-- Exact-arithmetic GMRES termination for `IBS4` under `Phat.PosDef` and
`(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`: for every `k ≥ card ι₂ + card ι₃ + 1`, the preconditioned GMRES
residual vanishes, the `3 × 3` block solution is recovered exactly, and the middle block equals the
unique global minimizer of `ilsObjective`. -/
theorem ibs4_gmres_termination {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ}
    {Phat : Matrix ι₂ ι₂ ℝ} (hPhat : Phat.PosDef) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) (x₀ : EuclideanSpace ℝ ((ι₁ ⊕ ι₂) ⊕ ι₃))
    {k : ℕ} (hk : Fintype.card ι₂ + Fintype.card ι₃ + 1 ≤ k) :
    ibs4PrecondRhs A₁ A₂ Phat b₁ b₂ -
        (ibs4PrecondMatrix A₁ A₂ Phat).toEuclideanLin
          ((ibs4PrecondMatrix A₁ A₂ Phat).gmresIterate
            (ibs4PrecondRhs A₁ A₂ Phat b₁ b₂) x₀ k) = 0 ∧
      WithLp.ofLp ((ibs4PrecondMatrix A₁ A₂ Phat).gmresIterate
          (ibs4PrecondRhs A₁ A₂ Phat b₁ b₂) x₀ k) =
        (ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂ ∧
      (let xk : ι₂ → ℝ := fun j ↦ WithLp.ofLp
          ((ibs4PrecondMatrix A₁ A₂ Phat).gmresIterate (ibs4PrecondRhs A₁ A₂ Phat b₁ b₂) x₀ k)
          (Sum.inl (Sum.inr j));
        xk = (A₁ᵀ * A₁ - A₂ᵀ * A₂)⁻¹ *ᵥ (A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂) ∧
          ∀ y : ι₂ → ℝ, ilsObjective A₁ A₂ b₁ b₂ xk ≤ ilsObjective A₁ A₂ b₁ b₂ y) := by
  dsimp only
  rw [ibs4PrecondRhs_def]
  exact leftPrecond_gmres_termination_of_posDef (isUnit_ibs4M_iff.mpr hPhat.isUnit) hspd
    (ibs4PrecondMatrix_def A₁ A₂ Phat)
    ((minpoly_ibs4PrecondMatrix_natDegree_le_of_posDef A₁ A₂ hPhat).trans hk) b₁ b₂ x₀

/-- Exact `(card ι₂ + card ι₃ + 1)`-step GMRES termination specialization of
`ibs1_gmres_termination`. -/
theorem ibs1_gmres_termination_at_bound {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ}
    {Phat : Matrix ι₂ ι₂ ℝ} (hPhat : Phat.PosDef) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) (x₀ : EuclideanSpace ℝ ((ι₁ ⊕ ι₂) ⊕ ι₃)) :
    ibs1PrecondRhs A₁ Phat b₁ b₂ -
        (ibs1PrecondMatrix A₁ A₂ Phat).toEuclideanLin
          ((ibs1PrecondMatrix A₁ A₂ Phat).gmresIterate (ibs1PrecondRhs A₁ Phat b₁ b₂) x₀
            (Fintype.card ι₂ + Fintype.card ι₃ + 1)) = 0 ∧
      WithLp.ofLp ((ibs1PrecondMatrix A₁ A₂ Phat).gmresIterate
          (ibs1PrecondRhs A₁ Phat b₁ b₂) x₀ (Fintype.card ι₂ + Fintype.card ι₃ + 1)) =
        (ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂ ∧
      (let xk : ι₂ → ℝ := fun j ↦ WithLp.ofLp
          ((ibs1PrecondMatrix A₁ A₂ Phat).gmresIterate (ibs1PrecondRhs A₁ Phat b₁ b₂) x₀
            (Fintype.card ι₂ + Fintype.card ι₃ + 1))
          (Sum.inl (Sum.inr j));
        xk = (A₁ᵀ * A₁ - A₂ᵀ * A₂)⁻¹ *ᵥ (A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂) ∧
          ∀ y : ι₂ → ℝ, ilsObjective A₁ A₂ b₁ b₂ xk ≤ ilsObjective A₁ A₂ b₁ b₂ y) :=
  ibs1_gmres_termination hPhat hspd b₁ b₂ x₀ le_rfl

/-- Exact `(card ι₂ + card ι₃ + 1)`-step GMRES termination specialization of
`ibs2_gmres_termination`. -/
theorem ibs2_gmres_termination_at_bound {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ}
    {Phat : Matrix ι₂ ι₂ ℝ} (hPhat : Phat.PosDef) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) (x₀ : EuclideanSpace ℝ ((ι₁ ⊕ ι₂) ⊕ ι₃)) :
    ibs2PrecondRhs A₁ A₂ Phat b₁ b₂ -
        (ibs2PrecondMatrix A₁ A₂ Phat).toEuclideanLin
          ((ibs2PrecondMatrix A₁ A₂ Phat).gmresIterate
            (ibs2PrecondRhs A₁ A₂ Phat b₁ b₂) x₀
            (Fintype.card ι₂ + Fintype.card ι₃ + 1)) = 0 ∧
      WithLp.ofLp ((ibs2PrecondMatrix A₁ A₂ Phat).gmresIterate
          (ibs2PrecondRhs A₁ A₂ Phat b₁ b₂) x₀ (Fintype.card ι₂ + Fintype.card ι₃ + 1)) =
        (ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂ ∧
      (let xk : ι₂ → ℝ := fun j ↦ WithLp.ofLp
          ((ibs2PrecondMatrix A₁ A₂ Phat).gmresIterate (ibs2PrecondRhs A₁ A₂ Phat b₁ b₂) x₀
            (Fintype.card ι₂ + Fintype.card ι₃ + 1))
          (Sum.inl (Sum.inr j));
        xk = (A₁ᵀ * A₁ - A₂ᵀ * A₂)⁻¹ *ᵥ (A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂) ∧
          ∀ y : ι₂ → ℝ, ilsObjective A₁ A₂ b₁ b₂ xk ≤ ilsObjective A₁ A₂ b₁ b₂ y) :=
  ibs2_gmres_termination hPhat hspd b₁ b₂ x₀ le_rfl

/-- Exact `(card ι₂ + card ι₃ + 1)`-step GMRES termination specialization of
`ibs3_gmres_termination`. -/
theorem ibs3_gmres_termination_at_bound {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ}
    {Phat : Matrix ι₂ ι₂ ℝ} (hPhat : Phat.PosDef) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) (x₀ : EuclideanSpace ℝ ((ι₁ ⊕ ι₂) ⊕ ι₃)) :
    ibs3PrecondRhs A₁ Phat b₁ b₂ -
        (ibs3PrecondMatrix A₁ A₂ Phat).toEuclideanLin
          ((ibs3PrecondMatrix A₁ A₂ Phat).gmresIterate (ibs3PrecondRhs A₁ Phat b₁ b₂) x₀
            (Fintype.card ι₂ + Fintype.card ι₃ + 1)) = 0 ∧
      WithLp.ofLp ((ibs3PrecondMatrix A₁ A₂ Phat).gmresIterate
          (ibs3PrecondRhs A₁ Phat b₁ b₂) x₀ (Fintype.card ι₂ + Fintype.card ι₃ + 1)) =
        (ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂ ∧
      (let xk : ι₂ → ℝ := fun j ↦ WithLp.ofLp
          ((ibs3PrecondMatrix A₁ A₂ Phat).gmresIterate (ibs3PrecondRhs A₁ Phat b₁ b₂) x₀
            (Fintype.card ι₂ + Fintype.card ι₃ + 1))
          (Sum.inl (Sum.inr j));
        xk = (A₁ᵀ * A₁ - A₂ᵀ * A₂)⁻¹ *ᵥ (A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂) ∧
          ∀ y : ι₂ → ℝ, ilsObjective A₁ A₂ b₁ b₂ xk ≤ ilsObjective A₁ A₂ b₁ b₂ y) :=
  ibs3_gmres_termination hPhat hspd b₁ b₂ x₀ le_rfl

/-- Exact `(card ι₂ + card ι₃ + 1)`-step GMRES termination specialization of
`ibs4_gmres_termination`. -/
theorem ibs4_gmres_termination_at_bound {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ}
    {Phat : Matrix ι₂ ι₂ ℝ} (hPhat : Phat.PosDef) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) (x₀ : EuclideanSpace ℝ ((ι₁ ⊕ ι₂) ⊕ ι₃)) :
    ibs4PrecondRhs A₁ A₂ Phat b₁ b₂ -
        (ibs4PrecondMatrix A₁ A₂ Phat).toEuclideanLin
          ((ibs4PrecondMatrix A₁ A₂ Phat).gmresIterate
            (ibs4PrecondRhs A₁ A₂ Phat b₁ b₂) x₀
            (Fintype.card ι₂ + Fintype.card ι₃ + 1)) = 0 ∧
      WithLp.ofLp ((ibs4PrecondMatrix A₁ A₂ Phat).gmresIterate
          (ibs4PrecondRhs A₁ A₂ Phat b₁ b₂) x₀ (Fintype.card ι₂ + Fintype.card ι₃ + 1)) =
        (ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂ ∧
      (let xk : ι₂ → ℝ := fun j ↦ WithLp.ofLp
          ((ibs4PrecondMatrix A₁ A₂ Phat).gmresIterate (ibs4PrecondRhs A₁ A₂ Phat b₁ b₂) x₀
            (Fintype.card ι₂ + Fintype.card ι₃ + 1))
          (Sum.inl (Sum.inr j));
        xk = (A₁ᵀ * A₁ - A₂ᵀ * A₂)⁻¹ *ᵥ (A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂) ∧
          ∀ y : ι₂ → ℝ, ilsObjective A₁ A₂ b₁ b₂ xk ≤ ilsObjective A₁ A₂ b₁ b₂ y) :=
  ibs4_gmres_termination hPhat hspd b₁ b₂ x₀ le_rfl

end PrecondGMRES

/-! ### 5. Intended-Domain Strict Subdimension Witness -/

section SubdimensionWitness

/-- Concrete overdetermined indefinite least squares instance on `(Fin 3 ⊕ Fin 1) ⊕ Fin 1`
(ambient block size `5`, termination bound `n + q + 1 = 3 < 5`) satisfying `Phat.PosDef` and
`(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef` where all four `IBS` preconditioned GMRES iterates terminate in at
most `3` iterations and recover the unique global minimizer of `ilsObjective`. -/
theorem exists_ibs_gmres_strict_subdim_termination_witness :
    ∃ (A₁ : Matrix (Fin 3) (Fin 1) ℝ) (A₂ : Matrix (Fin 1) (Fin 1) ℝ)
      (Phat : Matrix (Fin 1) (Fin 1) ℝ) (b₁ : Fin 3 → ℝ) (b₂ : Fin 1 → ℝ),
      Phat.PosDef ∧ (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef ∧
        Fintype.card (Fin 1) + Fintype.card (Fin 1) + 1 <
          Fintype.card ((Fin 3 ⊕ Fin 1) ⊕ Fin 1) ∧
        (minpoly ℝ (ibs1PrecondMatrix A₁ A₂ Phat)).natDegree ≤ 3 ∧
        (minpoly ℝ (ibs2PrecondMatrix A₁ A₂ Phat)).natDegree ≤ 3 ∧
        (minpoly ℝ (ibs3PrecondMatrix A₁ A₂ Phat)).natDegree ≤ 3 ∧
        (minpoly ℝ (ibs4PrecondMatrix A₁ A₂ Phat)).natDegree ≤ 3 ∧
        (let xk : Fin 1 → ℝ := fun j ↦ WithLp.ofLp
            ((ibs1PrecondMatrix A₁ A₂ Phat).gmresIterate
              (ibs1PrecondRhs A₁ Phat b₁ b₂) 0 3) (Sum.inl (Sum.inr j));
          xk ≠ 0 ∧ ∀ y : Fin 1 → ℝ, ilsObjective A₁ A₂ b₁ b₂ xk ≤ ilsObjective A₁ A₂ b₁ b₂ y) := by
  let A₁ : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (2 : ℝ)
  let A₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  let Phat : Matrix (Fin 1) (Fin 1) ℝ := (13 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let b₁ : Fin 3 → ℝ := fun _ ↦ (1 : ℝ)
  let b₂ : Fin 1 → ℝ := fun _ ↦ (1 : ℝ)
  have hPhat : Phat.PosDef := (PosDef.one (n := Fin 1) (R := ℝ)).smul (by norm_num)
  have hH_eq : A₁ᵀ * A₁ - A₂ᵀ * A₂ = (11 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    norm_num [A₁, A₂, Matrix.mul_apply, Fin.sum_univ_three, Function.swap]
  have hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef := by
    rw [hH_eq]
    exact (PosDef.one (n := Fin 1) (R := ℝ)).smul (by norm_num)
  have hcard : Fintype.card (Fin 1) + Fintype.card (Fin 1) + 1 <
      Fintype.card ((Fin 3 ⊕ Fin 1) ⊕ Fin 1) := by decide
  obtain ⟨-, -, hmid, hmin⟩ := ibs1_gmres_termination_at_bound hPhat hspd b₁ b₂ 0
  have hk_eq : Fintype.card (Fin 1) + Fintype.card (Fin 1) + 1 = 3 := by decide
  refine ⟨A₁, A₂, Phat, b₁, b₂, hPhat, hspd, hcard,
    (minpoly_ibs1PrecondMatrix_natDegree_le_of_posDef A₁ A₂ hPhat).trans_eq hk_eq,
    (minpoly_ibs2PrecondMatrix_natDegree_le_of_posDef A₁ A₂ hPhat).trans_eq hk_eq,
    (minpoly_ibs3PrecondMatrix_natDegree_le_of_posDef A₁ A₂ hPhat).trans_eq hk_eq,
    (minpoly_ibs4PrecondMatrix_natDegree_le_of_posDef A₁ A₂ hPhat).trans_eq hk_eq, ?_⟩
  dsimp only at hmid hmin ⊢
  rw [hk_eq] at hmid hmin
  refine ⟨fun hzero ↦ ?_, hmin⟩
  have hvec : (A₁ᵀ * A₁ - A₂ᵀ * A₂)⁻¹ *ᵥ (A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂) = 0 := by
    rw [← hmid, hzero]
  have hrhs : A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂ = fun _ ↦ (5 : ℝ) := by
    ext j; fin_cases j
    norm_num [A₁, A₂, b₁, b₂, mulVec, dotProduct, Fin.sum_univ_three, Function.swap]
  have hmul := congrFun (congrArg ((A₁ᵀ * A₁ - A₂ᵀ * A₂) *ᵥ ·) hvec) 0
  rw [mulVec_zero, mulVec_mulVec,
    mul_nonsing_inv _ ((A₁ᵀ * A₁ - A₂ᵀ * A₂).isUnit_iff_isUnit_det.mp hspd.isUnit),
    one_mulVec, hrhs] at hmul
  norm_num at hmul

end SubdimensionWitness

end Papers.arxiv_2603_00419
