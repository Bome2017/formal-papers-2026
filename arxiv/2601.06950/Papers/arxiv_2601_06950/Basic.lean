module

/- Source paper attribution (adapted work):
Title: Normalized Rank- and Determinant-Preserving Mappings of Locally Matrix Algebras
Author: Oksana Bezushchak
Source: https://arxiv.org/abs/2601.06950 (arXiv:2601.06950v1)
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Copyright: Copyright © 2026 Oksana Bezushchak
Adaptation notice: Formalized in Lean 4 from the arXiv preprint above; modified from the
original LaTeX source.
Disclaimer: Provided as-is without warranties of any kind (CC BY 4.0 Section 5).
Endorsement: This adaptation does not imply endorsement by the author or licensor.
-/

public import PaperLib.LinearAlgebra.CliffordAlgebra.InfiniteLocallyMatrix
public import PaperLib.LinearAlgebra.QuadraticForm.DirectSum
public import PaperLib.RingTheory.SimpleRing.GlimmClassification
public import PaperLib.RingTheory.SimpleRing.LocallyMatrix
public import PaperLib.RingTheory.SimpleRing.LocallyMatrixInvariants
public import PaperLib.RingTheory.TensorProduct.InfiniteTensorAlgebra
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finsupp.ToDFinsupp

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# Section 1: Preliminaries, Preserver Predicates, and Examples

This module formalizes the introductory definitions, Steinitz-number finiteness predicates,
and core examples of unital locally matrix algebras from Section 1 of Bezushchak,
*Normalized Rank- and Determinant-Preserving Mappings of Locally Matrix Algebras*:

- `Papers.arxiv_2601_06950.IsJordanHom`: Jordan homomorphisms `φ : A →ₗ[F] B` satisfying
  `φ (a ^ 2) = φ a ^ 2`, together with polarization `IsJordanHom.map_add_mul_symm`.
- `Papers.arxiv_2601_06950.IsAntiHom`: linear antihomomorphisms `φ : A →ₗ[F] B` satisfying
  `φ (a₁ * a₂) = φ a₂ * φ a₁`, together with unital conversion `IsAntiHom.toAntiAlgHom` to
  `A →ₐ[F] Bᵐᵒᵖ` and the matrix transpose example.
- `Papers.arxiv_2601_06950.PreservesNormalizedRank` and
  `Papers.arxiv_2601_06950.PreservesNormalizedDet`: normalized rank- and
  determinant-preserving linear mappings between unital locally matrix algebras.
- `Papers.arxiv_2601_06950.IsLocallyFiniteSteinitz`: locally finite Steinitz numbers
  (`Algebra.steinitzNumber F A p < ⊤` for every prime `p`), together with its exact
  relationship to finite natural Steinitz numbers `TauCeti.Supernatural.ofNat N`.
- `Papers.arxiv_2601_06950.example1_infiniteTensorProduct_isLocallyMatrix` and
  `Papers.arxiv_2601_06950.example1_infiniteTensorProduct_steinitzNumber`:
  infinite tensor products of matrix algebras `⨂_{i ∈ I} M_{n_i}(F)` and their Steinitz number
  `⨆_{J : Finset I} ∏_{i ∈ J} n_i`.
- `Papers.arxiv_2601_06950.example2_cliffordAlgebra_isLocallyMatrix`,
  `Papers.arxiv_2601_06950.example2_cliffordAlgebra_steinitzNumber`, and
  `Papers.arxiv_2601_06950.example2_cliffordAlgebra_witness`:
  Clifford algebras `Cl(V, Q)` of nondegenerate quadratic forms on infinite-dimensional spaces
  over algebraically closed fields of characteristic `≠ 2`, having Steinitz number `2 ^ ∞`,
  together with the explicit non-vacuity witness on `ℕ →₀ ℂ`.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2601_06950

open PaperLib

public section

/-! ### 1. Jordan Homomorphisms and Antihomomorphisms -/

section HomPredicates

/-- A linear map `φ : A →ₗ[F] B` between associative `F`-algebras is a **Jordan homomorphism**
if `φ (a ^ 2) = φ a ^ 2` for every `a : A`. -/
@[expose] def IsJordanHom {F A B : Type*} [CommSemiring F] [Semiring A] [Semiring B]
    [Module F A] [Module F B] (φ : A →ₗ[F] B) : Prop :=
  ∀ a : A, φ (a ^ 2) = φ a ^ 2

/-- Definitional unfolding of `IsJordanHom`. -/
theorem isJordanHom_def {F A B : Type*} [CommSemiring F] [Semiring A] [Semiring B]
    [Module F A] [Module F B] (φ : A →ₗ[F] B) :
    IsJordanHom φ = (∀ a : A, φ (a ^ 2) = φ a ^ 2) := rfl

/-- Characterization of `IsJordanHom`. -/
@[simp] theorem isJordanHom_iff {F A B : Type*} [CommSemiring F] [Semiring A] [Semiring B]
    [Module F A] [Module F B] (φ : A →ₗ[F] B) :
    IsJordanHom φ ↔ ∀ a : A, φ (a ^ 2) = φ a ^ 2 := Iff.rfl

/-- Polarizing `φ ((a + b) ^ 2) = φ (a + b) ^ 2` shows that every Jordan homomorphism satisfies
`φ (a * b + b * a) = φ a * φ b + φ b * φ a`. -/
theorem IsJordanHom.map_add_mul_symm {F A B : Type*} [CommSemiring F] [Semiring A] [Ring B]
    [Module F A] [Module F B] {φ : A →ₗ[F] B} (hφ : IsJordanHom φ) (a b : A) :
    φ (a * b + b * a) = φ a * φ b + φ b * φ a := by
  have h1 : φ ((a + b) ^ 2) = φ (a ^ 2) + φ (a * b + b * a) + φ (b ^ 2) := by
    have heq : (a + b) ^ 2 = a ^ 2 + (a * b + b * a) + b ^ 2 := by
      simp only [sq]
      noncomm_ring
    rw [heq, map_add, map_add]
  have h2 : φ (a + b) ^ 2 = φ a ^ 2 + (φ a * φ b + φ b * φ a) + φ b ^ 2 := by
    rw [map_add]
    simp only [sq]
    noncomm_ring
  have h3 := hφ (a + b)
  rw [h1, h2, hφ a, hφ b] at h3
  have h4 : φ a ^ 2 + φ (a * b + b * a) = φ a ^ 2 + (φ a * φ b + φ b * φ a) :=
    add_right_cancel h3
  exact add_left_cancel h4

/-- Every `F`-algebra homomorphism is a Jordan homomorphism. -/
theorem IsJordanHom.of_algHom {F A B : Type*} [CommSemiring F] [Semiring A] [Semiring B]
    [Algebra F A] [Algebra F B] (ψ : A →ₐ[F] B) :
    IsJordanHom ψ.toLinearMap := fun a ↦ map_pow ψ a 2

/-- A linear map `φ : A →ₗ[F] B` between associative `F`-algebras is an **antihomomorphism**
if `φ (a₁ * a₂) = φ a₂ * φ a₁` for all `a₁, a₂ : A`. -/
@[expose] def IsAntiHom {F A B : Type*} [CommSemiring F] [Semiring A] [Semiring B]
    [Module F A] [Module F B] (φ : A →ₗ[F] B) : Prop :=
  ∀ a₁ a₂ : A, φ (a₁ * a₂) = φ a₂ * φ a₁

/-- Definitional unfolding of `IsAntiHom`. -/
theorem isAntiHom_def {F A B : Type*} [CommSemiring F] [Semiring A] [Semiring B]
    [Module F A] [Module F B] (φ : A →ₗ[F] B) :
    IsAntiHom φ = (∀ a₁ a₂ : A, φ (a₁ * a₂) = φ a₂ * φ a₁) := rfl

/-- Characterization of `IsAntiHom`. -/
@[simp] theorem isAntiHom_iff {F A B : Type*} [CommSemiring F] [Semiring A] [Semiring B]
    [Module F A] [Module F B] (φ : A →ₗ[F] B) :
    IsAntiHom φ ↔ ∀ a₁ a₂ : A, φ (a₁ * a₂) = φ a₂ * φ a₁ := Iff.rfl

/-- Every linear antihomomorphism is a Jordan homomorphism. -/
theorem IsAntiHom.isJordanHom {F A B : Type*} [CommSemiring F] [Semiring A] [Semiring B]
    [Module F A] [Module F B] {φ : A →ₗ[F] B} (hφ : IsAntiHom φ) :
    IsJordanHom φ := fun a ↦ by
  simp only [sq, hφ a a]

/-- A unital linear antihomomorphism `φ : A →ₗ[F] B` (`φ 1 = 1`) induces a unital `F`-algebra
homomorphism `A →ₐ[F] Bᵐᵒᵖ` sending `a` to `MulOpposite.op (φ a)`. -/
@[expose] def IsAntiHom.toAntiAlgHom {F A B : Type*} [CommSemiring F] [Semiring A] [Semiring B]
    [Algebra F A] [Algebra F B] {φ : A →ₗ[F] B} (hφ : IsAntiHom φ) (h1 : φ 1 = 1) :
    A →ₐ[F] Bᵐᵒᵖ where
  toFun a := MulOpposite.op (φ a)
  map_one' := by simp [h1]
  map_mul' a₁ a₂ := by simp [hφ a₁ a₂]
  map_zero' := by simp
  map_add' a₁ a₂ := by simp
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, Algebra.algebraMap_eq_smul_one]
    rfl

/-- Definitional unfolding of `IsAntiHom.toAntiAlgHom`. -/
theorem IsAntiHom.toAntiAlgHom_def {F A B : Type*} [CommSemiring F] [Semiring A] [Semiring B]
    [Algebra F A] [Algebra F B] {φ : A →ₗ[F] B} (hφ : IsAntiHom φ) (h1 : φ 1 = 1) :
    hφ.toAntiAlgHom h1 =
      { toFun := fun a ↦ MulOpposite.op (φ a),
        map_one' := by simp [h1],
        map_mul' := fun a₁ a₂ ↦ by simp [hφ a₁ a₂],
        map_zero' := by simp,
        map_add' := fun a₁ a₂ ↦ by simp,
        commutes' := fun r ↦ by
          rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, Algebra.algebraMap_eq_smul_one]
          rfl } := rfl

/-- Evaluation of `IsAntiHom.toAntiAlgHom`. -/
@[simp] theorem IsAntiHom.toAntiAlgHom_apply {F A B : Type*} [CommSemiring F] [Semiring A]
    [Semiring B] [Algebra F A] [Algebra F B] {φ : A →ₗ[F] B} (hφ : IsAntiHom φ)
    (h1 : φ 1 = 1) (a : A) :
    hφ.toAntiAlgHom h1 a = MulOpposite.op (φ a) := rfl

/-- Matrix transposition on `Matrix (Fin n) (Fin n) F` as an `F`-linear map is a linear
antihomomorphism. -/
theorem isAntiHom_transpose (F : Type*) [CommSemiring F] (n : ℕ) :
    IsAntiHom
      ({ toFun := Matrix.transpose,
         map_add' := Matrix.transpose_add,
         map_smul' := fun r M ↦ Matrix.transpose_smul r M } :
        Matrix (Fin n) (Fin n) F →ₗ[F] Matrix (Fin n) (Fin n) F) := fun A B ↦ by
  simp [Matrix.transpose_mul]

/-- **Section 1 (Transpose mapping on countable-dimensional locally matrix algebras)**: every
unital locally matrix `F`-algebra `A` of countable dimension (`Module.rank F A = Cardinal.aleph0`)
is equipped with an `F`-algebra anti-automorphism (`A ≃ₐ[F] Aᵐᵒᵖ`), whose unopped linear map
is a linear antihomomorphism `A →ₗ[F] A`. -/
theorem exists_antiAlgEquiv_of_countable_rank {F A : Type*} [Field F] [Ring A] [Algebra F A]
    (hA : Algebra.IsLocallyMatrix F A) (hrank : Module.rank F A = Cardinal.aleph0) :
    ∃ (τ : A ≃ₐ[F] Aᵐᵒᵖ),
      IsAntiHom
        ({ toFun := fun a ↦ (τ a).unop
           map_add' := fun a b ↦ by simp
           map_smul' := fun r a ↦ by simp } : A →ₗ[F] A) := by
  obtain ⟨τ⟩ := hA.exists_antiAlgEquiv_of_countable_rank hrank
  exact ⟨τ, fun a b ↦ by simp [map_mul]⟩

end HomPredicates

/-! ### 2. Normalized Rank- and Determinant-Preserving Mappings -/

section PreserverPredicates

/-- A linear map `φ : A →ₗ[F] B` between unital locally matrix `F`-algebras **preserves the
normalized rank** if `Algebra.normalizedRank F hB (φ a) = Algebra.normalizedRank F hA a` for
every `a : A`. -/
@[expose] def PreservesNormalizedRank {F A B : Type*} [Field F] [Ring A] [Ring B]
    [Algebra F A] [Algebra F B] (hA : Algebra.IsLocallyMatrix F A)
    (hB : Algebra.IsLocallyMatrix F B) (φ : A →ₗ[F] B) : Prop :=
  ∀ a : A, Algebra.normalizedRank F hB (φ a) = Algebra.normalizedRank F hA a

/-- Definitional unfolding of `PreservesNormalizedRank`. -/
theorem preservesNormalizedRank_def {F A B : Type*} [Field F] [Ring A] [Ring B]
    [Algebra F A] [Algebra F B] (hA : Algebra.IsLocallyMatrix F A)
    (hB : Algebra.IsLocallyMatrix F B) (φ : A →ₗ[F] B) :
    PreservesNormalizedRank hA hB φ =
      (∀ a : A, Algebra.normalizedRank F hB (φ a) = Algebra.normalizedRank F hA a) := rfl

/-- Characterization of `PreservesNormalizedRank`. -/
@[simp] theorem preservesNormalizedRank_iff {F A B : Type*} [Field F] [Ring A] [Ring B]
    [Algebra F A] [Algebra F B] (hA : Algebra.IsLocallyMatrix F A)
    (hB : Algebra.IsLocallyMatrix F B) (φ : A →ₗ[F] B) :
    PreservesNormalizedRank hA hB φ ↔
      ∀ a : A, Algebra.normalizedRank F hB (φ a) = Algebra.normalizedRank F hA a := Iff.rfl

/-- Every unital `F`-algebra homomorphism between locally matrix algebras preserves the
normalized rank. -/
theorem PreservesNormalizedRank.of_algHom {F A B : Type*} [Field F] [Ring A] [Ring B]
    [Algebra F A] [Algebra F B] (hA : Algebra.IsLocallyMatrix F A)
    (hB : Algebra.IsLocallyMatrix F B) (ψ : A →ₐ[F] B) :
    PreservesNormalizedRank hA hB ψ.toLinearMap :=
  fun a ↦ Algebra.normalizedRank_algHom hA hB ψ a

/-- Every unital linear antihomomorphism between locally matrix algebras preserves the
normalized rank. -/
theorem PreservesNormalizedRank.of_isAntiHom {F A B : Type*} [Field F] [Ring A] [Ring B]
    [Algebra F A] [Algebra F B] (hA : Algebra.IsLocallyMatrix F A)
    (hB : Algebra.IsLocallyMatrix F B) {φ : A →ₗ[F] B} (hφ : IsAntiHom φ) (h1 : φ 1 = 1) :
    PreservesNormalizedRank hA hB φ := fun a ↦ by
  simpa using Algebra.normalizedRank_antiAlgHom hA hB (hφ.toAntiAlgHom h1) a

/-- A linear map `φ : A →ₗ[F] B` between unital locally matrix algebras over an `RCLike` field
`F` **preserves the normalized determinant** if
`Algebra.normalizedDet F hB (φ a) = Algebra.normalizedDet F hA a` for every `a : A`. -/
@[expose] def PreservesNormalizedDet {F A B : Type*} [RCLike F] [Ring A] [Ring B]
    [Algebra F A] [Algebra F B] (hA : Algebra.IsLocallyMatrix F A)
    (hB : Algebra.IsLocallyMatrix F B) (φ : A →ₗ[F] B) : Prop :=
  ∀ a : A, Algebra.normalizedDet F hB (φ a) = Algebra.normalizedDet F hA a

/-- Definitional unfolding of `PreservesNormalizedDet`. -/
theorem preservesNormalizedDet_def {F A B : Type*} [RCLike F] [Ring A] [Ring B]
    [Algebra F A] [Algebra F B] (hA : Algebra.IsLocallyMatrix F A)
    (hB : Algebra.IsLocallyMatrix F B) (φ : A →ₗ[F] B) :
    PreservesNormalizedDet hA hB φ =
      (∀ a : A, Algebra.normalizedDet F hB (φ a) = Algebra.normalizedDet F hA a) := rfl

/-- Characterization of `PreservesNormalizedDet`. -/
@[simp] theorem preservesNormalizedDet_iff {F A B : Type*} [RCLike F] [Ring A] [Ring B]
    [Algebra F A] [Algebra F B] (hA : Algebra.IsLocallyMatrix F A)
    (hB : Algebra.IsLocallyMatrix F B) (φ : A →ₗ[F] B) :
    PreservesNormalizedDet hA hB φ ↔
      ∀ a : A, Algebra.normalizedDet F hB (φ a) = Algebra.normalizedDet F hA a := Iff.rfl

end PreserverPredicates

/-! ### 3. Locally Finite Steinitz Numbers -/

section SteinitzFiniteness

/-- The Steinitz number `Algebra.steinitzNumber F A` is **locally finite** if every prime
exponent `Algebra.steinitzNumber F A p` is strictly less than `⊤` (`k_p < ∞` for all
primes `p`). -/
@[expose] def IsLocallyFiniteSteinitz (F A : Type*) [Field F] [Ring A] [Algebra F A] : Prop :=
  ∀ p : Nat.Primes, Algebra.steinitzNumber F A p < ⊤

/-- Definitional unfolding of `IsLocallyFiniteSteinitz`. -/
theorem isLocallyFiniteSteinitz_def (F A : Type*) [Field F] [Ring A] [Algebra F A] :
    IsLocallyFiniteSteinitz F A = (∀ p : Nat.Primes, Algebra.steinitzNumber F A p < ⊤) := rfl

/-- Characterization of `IsLocallyFiniteSteinitz`. -/
@[simp] theorem isLocallyFiniteSteinitz_iff (F A : Type*) [Field F] [Ring A] [Algebra F A] :
    IsLocallyFiniteSteinitz F A ↔ ∀ p : Nat.Primes, Algebra.steinitzNumber F A p < ⊤ := Iff.rfl

/-- A Steinitz number fails to be locally finite if and only if some prime `p` has infinite
exponent `Algebra.steinitzNumber F A p = ⊤`. -/
theorem not_isLocallyFiniteSteinitz_iff_exists_prime_top (F A : Type*)
    [Field F] [Ring A] [Algebra F A] :
    ¬ IsLocallyFiniteSteinitz F A ↔ ∃ p : Nat.Primes, Algebra.steinitzNumber F A p = ⊤ := by
  simp [IsLocallyFiniteSteinitz]

/-- If `Algebra.steinitzNumber F A` is a finite natural number `TauCeti.Supernatural.ofNat N`,
then it is locally finite. -/
theorem isLocallyFiniteSteinitz_of_exists_ofNat {F A : Type*} [Field F] [Ring A] [Algebra F A]
    (h : ∃ N : ℕ+, Algebra.steinitzNumber F A = TauCeti.Supernatural.ofNat N) :
    IsLocallyFiniteSteinitz F A := by
  rcases h with ⟨N, hN⟩
  intro p
  rw [hN, TauCeti.Supernatural.ofNat_apply]
  exact WithTop.coe_lt_top _

/-- `Algebra.steinitzNumber F A` equals `TauCeti.Supernatural.ofNat N` for some `N : ℕ+` if
and only if it is locally finite and has finite prime support. -/
theorem exists_ofNat_iff_isLocallyFiniteSteinitz_and_finite_support (F A : Type*)
    [Field F] [Ring A] [Algebra F A] :
    (∃ N : ℕ+, Algebra.steinitzNumber F A = TauCeti.Supernatural.ofNat N) ↔
      IsLocallyFiniteSteinitz F A ∧
        (TauCeti.Supernatural.support (Algebra.steinitzNumber F A)).Finite := by
  have h1 : (∃ N : ℕ+, Algebra.steinitzNumber F A = TauCeti.Supernatural.ofNat N) ↔
      TauCeti.Supernatural.IsNatural (Algebra.steinitzNumber F A) := by
    rw [TauCeti.Supernatural.isNatural_def]
    exact exists_congr fun _ ↦ eq_comm
  rw [h1, TauCeti.Supernatural.isNatural_iff, isLocallyFiniteSteinitz_iff]
  refine ⟨fun ⟨hfin, hne⟩ ↦ ⟨fun p ↦ lt_top_iff_ne_top.mpr (hne p), hfin⟩,
    fun ⟨hlt, hfin⟩ ↦ ⟨hfin, fun p ↦ (hlt p).ne⟩⟩

end SteinitzFiniteness

/-! ### 4. Examples 1 and 2 of Unital Locally Matrix Algebras -/

section Examples

private theorem matrix_eq_sum_smul_single {F : Type*} [Semiring F] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) F) :
    M = ∑ i : Fin n, ∑ j : Fin n, M i j • Matrix.single i j (1 : F) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero, ite_and]
  simp

private theorem subalgebra_le_of_matrixUnits {F A : Type*} [Field F] [Ring A] [Algebra F A]
    {n : ℕ} (B₁ B₂ : Subalgebra F A) (e₁ : B₁ ≃ₐ[F] Matrix (Fin n) (Fin n) F)
    (hgen : ∀ i j : Fin n, (e₁.symm (Matrix.single i j 1) : A) ∈ B₂) :
    B₁ ≤ B₂ := by
  intro x hx
  have h2 : B₁.val ⟨x, hx⟩ = B₁.val (e₁.symm (e₁ ⟨x, hx⟩)) :=
    congrArg B₁.val (e₁.symm_apply_apply ⟨x, hx⟩).symm
  rw [matrix_eq_sum_smul_single (e₁ ⟨x, hx⟩), map_sum, map_sum] at h2
  have hx_eq : x = ∑ i : Fin n, ∑ j : Fin n,
      (e₁ ⟨x, hx⟩) i j • (e₁.symm (Matrix.single i j 1) : A) := by
    simpa only [map_sum, map_smul, Subalgebra.coe_val] using h2
  rw [hx_eq]
  exact Subalgebra.sum_mem _ fun i _ ↦ Subalgebra.sum_mem _ fun j _ ↦
    Subalgebra.smul_mem _ (hgen i j) _

/-- **Example 1 (Locally matrix property)**: For any family of positive integers `n : I → ℕ+`,
the infinite tensor product `⨂_{i ∈ I} M_{n_i}(F)` is a unital locally matrix `F`-algebra. -/
theorem example1_infiniteTensorProduct_isLocallyMatrix (F : Type*) [Field F] {I : Type*}
    (n : I → ℕ+) :
    Algebra.IsLocallyMatrix F
      (InfiniteTensorAlgebra F (fun i ↦ Matrix (Fin (n i)) (Fin (n i)) F)) := by
  rw [Algebra.isLocallyMatrix_iff]
  intro S
  obtain ⟨J, B, hSB, ⟨e⟩⟩ := InfiniteTensorAlgebra.exists_matrixSubalgebra_of_finset F n S
  exact ⟨∏ i ∈ J, (n i : ℕ), Finset.prod_pos fun i _ ↦ (n i).pos, B, hSB, ⟨e⟩⟩

/-- **Example 1 (Steinitz number)**: The Steinitz number of the infinite tensor product
`⨂_{i ∈ I} M_{n_i}(F)` equals the supernatural product `∏_{i ∈ I} n_i`, realized as the
supremum of `TauCeti.Supernatural.ofNat (∏ i ∈ J, n i)` over finite subsets `J : Finset I`. -/
theorem example1_infiniteTensorProduct_steinitzNumber (F : Type*) [Field F] {I : Type*}
    (n : I → ℕ+) :
    Algebra.steinitzNumber F
        (InfiniteTensorAlgebra F (fun i ↦ Matrix (Fin (n i)) (Fin (n i)) F)) =
      ⨆ J : Finset I,
        TauCeti.Supernatural.ofNat ⟨∏ i ∈ J, (n i : ℕ), Finset.prod_pos fun i _ ↦ (n i).pos⟩ := by
  classical
  let A := InfiniteTensorAlgebra F (fun i ↦ Matrix (Fin (n i)) (Fin (n i)) F)
  let dJ : Finset I → ℕ+ := fun J ↦
    ⟨∏ i ∈ J, (n i : ℕ), Finset.prod_pos fun i _ ↦ (n i).pos⟩
  apply le_antisymm
  · rw [Algebra.steinitzNumber_def]
    refine iSup₂_le fun d hd ↦ ?_
    rcases hd with ⟨B, ⟨e⟩⟩
    let S : Finset A := Finset.univ.image fun p : Fin (d : ℕ) × Fin (d : ℕ) ↦
      (e.symm (Matrix.single p.1 p.2 1) : A)
    obtain ⟨J, B', hSB', ⟨e'⟩⟩ := InfiniteTensorAlgebra.exists_matrixSubalgebra_of_finset F n S
    have hBB' : B ≤ B' := subalgebra_le_of_matrixUnits B B' e fun i j ↦
      hSB' _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))
    let ι : Matrix (Fin (d : ℕ)) (Fin (d : ℕ)) F →ₐ[F]
        Matrix (Fin (dJ J : ℕ)) (Fin (dJ J : ℕ)) F :=
      e'.toAlgHom.comp ((Subalgebra.inclusion hBB').comp e.symm.toAlgHom)
    obtain ⟨k, hk, hm, _, _⟩ :=
      Matrix.exists_conj_kronecker_one_of_algHom d.pos (dJ J).pos ι
    have hdvd : d ∣ dJ J := ⟨⟨k, hk⟩, Subtype.ext hm⟩
    exact (TauCeti.Supernatural.ofNat_le_ofNat_iff.mpr hdvd).trans
      (le_iSup (fun K : Finset I ↦ TauCeti.Supernatural.ofNat (dJ K)) J)
  · refine iSup_le fun J ↦ ?_
    obtain ⟨B, ⟨e⟩⟩ := InfiniteTensorAlgebra.exists_matrixSubalgebra_prod_finset F n J
    have hmem : dJ J ∈ Algebra.matrixDegreeSet F A := ⟨B, ⟨e⟩⟩
    exact le_iSup₂ (f := fun d _ ↦ TauCeti.Supernatural.ofNat d) (dJ J) hmem

/-- **Example 2 (Locally matrix property)**: For a nondegenerate quadratic form `Q` on an
infinite-dimensional vector space `V` over an algebraically closed field `F` of characteristic
`≠ 2`, the Clifford algebra `CliffordAlgebra Q` is a unital locally matrix `F`-algebra. -/
theorem example2_cliffordAlgebra_isLocallyMatrix (F : Type*) {V : Type*} [Field F] [IsAlgClosed F]
    [NeZero (2 : F)] [AddCommGroup V] [Module F V] (hV : ¬ FiniteDimensional F V)
    {Q : QuadraticForm F V} (hQ : Q.polarBilin.Nondegenerate) :
    Algebra.IsLocallyMatrix F (CliffordAlgebra Q) := by
  rw [Algebra.isLocallyMatrix_iff]
  intro S
  obtain ⟨B, k, hk1, hSB, ⟨e⟩⟩ := CliffordAlgebra.exists_matrixSubalgebra_of_finset F hV hQ S
  exact ⟨2 ^ k, pow_pos (by decide) k, B, hSB, ⟨e⟩⟩

/-- **Example 2 (Steinitz number)**: Under the hypotheses of
`example2_cliffordAlgebra_isLocallyMatrix`, the Steinitz number of `CliffordAlgebra Q` is
`2 ^ ∞`: its exponent at `2` is `⊤`, and its exponent at every odd prime `p ≠ 2` is `0`. -/
theorem example2_cliffordAlgebra_steinitzNumber (F : Type*) {V : Type*} [Field F] [IsAlgClosed F]
    [NeZero (2 : F)] [AddCommGroup V] [Module F V] (hV : ¬ FiniteDimensional F V)
    {Q : QuadraticForm F V} (hQ : Q.polarBilin.Nondegenerate) :
    Algebra.steinitzNumber F (CliffordAlgebra Q) ⟨2, Nat.prime_two⟩ = ⊤ ∧
      ∀ p : Nat.Primes, (p : ℕ) ≠ 2 → Algebra.steinitzNumber F (CliffordAlgebra Q) p = 0 := by
  classical
  refine ⟨?_, ?_⟩
  · apply eq_top_iff.mpr
    refine le_of_forall_lt fun m hm ↦ ?_
    obtain ⟨k, rfl⟩ := ENat.ne_top_iff_exists.mp hm.ne
    obtain ⟨B, ⟨e⟩⟩ := CliffordAlgebra.exists_matrixSubalgebra_pow_two F hV hQ (k + 1)
    let d2 : ℕ+ := ⟨2 ^ (k + 1), pow_pos (by decide) (k + 1)⟩
    have hmem : d2 ∈ Algebra.matrixDegreeSet F (CliffordAlgebra Q) := ⟨B, ⟨e⟩⟩
    have hle : TauCeti.Supernatural.ofNat d2 ≤ Algebra.steinitzNumber F (CliffordAlgebra Q) :=
      le_iSup₂ (f := fun d _ ↦ TauCeti.Supernatural.ofNat d) d2 hmem
    have hle2 : TauCeti.Supernatural.ofNat d2 ⟨2, Nat.prime_two⟩ ≤
        Algebra.steinitzNumber F (CliffordAlgebra Q) ⟨2, Nat.prime_two⟩ :=
      TauCeti.Supernatural.le_iff.mp hle ⟨2, Nat.prime_two⟩
    rw [TauCeti.Supernatural.ofNat_apply_eq_factorization d2 ⟨2, Nat.prime_two⟩] at hle2
    have hfac : (d2 : ℕ).factorization 2 = k + 1 := by
      simp [d2, Nat.Prime.factorization_pow Nat.prime_two]
    rw [hfac] at hle2
    exact (Nat.cast_lt.mpr (Nat.lt_succ_self k)).trans_le hle2
  · intro p hp2
    simp only [Algebra.steinitzNumber_def, TauCeti.Supernatural.iSup_apply]
    apply le_antisymm _ zero_le
    refine iSup₂_le fun d hd ↦ ?_
    rcases hd with ⟨B, ⟨e⟩⟩
    let S : Finset (CliffordAlgebra Q) :=
      Finset.univ.image fun q : Fin (d : ℕ) × Fin (d : ℕ) ↦
        (e.symm (Matrix.single q.1 q.2 1) : CliffordAlgebra Q)
    obtain ⟨B', k, _, hSB', ⟨e'⟩⟩ := CliffordAlgebra.exists_matrixSubalgebra_of_finset F hV hQ S
    have hBB' : B ≤ B' := subalgebra_le_of_matrixUnits B B' e fun i j ↦
      hSB' (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j))))
    let ι : Matrix (Fin (d : ℕ)) (Fin (d : ℕ)) F →ₐ[F]
        Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) F :=
      e'.toAlgHom.comp ((Subalgebra.inclusion hBB').comp e.symm.toAlgHom)
    obtain ⟨m, _, hm, _, _⟩ :=
      Matrix.exists_conj_kronecker_one_of_algHom d.pos (pow_pos (by decide) k) ι
    have hdvd2k : (d : ℕ) ∣ 2 ^ k := ⟨m, hm⟩
    have hndvd : ¬ ((p : ℕ) ∣ (d : ℕ)) := by
      intro hpd
      have hpprime : Nat.Prime (p : ℕ) := p.prop
      have hp2dvd : (p : ℕ) ∣ 2 := hpprime.dvd_of_dvd_pow (hpd.trans hdvd2k)
      rcases (Nat.dvd_prime Nat.prime_two).mp hp2dvd with hp1 | hp2'
      · exact hpprime.ne_one hp1
      · exact hp2 hp2'
    rw [TauCeti.Supernatural.ofNat_apply_eq_factorization,
      Nat.factorization_eq_zero_of_not_dvd hndvd, Nat.cast_zero]

/-- **Example 2 (Non-vacuity witness)**: Over the algebraically closed field `ℂ` of
characteristic `0 ≠ 2`, the infinite-dimensional space `V := ℕ →₀ ℂ` equipped with the
diagonal sum-of-squares quadratic form satisfies all hypotheses of
`example2_cliffordAlgebra_isLocallyMatrix` and `example2_cliffordAlgebra_steinitzNumber`,
yielding a unital locally matrix `ℂ`-algebra `CliffordAlgebra Q` of Steinitz number `2 ^ ∞`. -/
theorem example2_cliffordAlgebra_witness :
    let V := ℕ →₀ ℂ
    let Q : QuadraticForm ℂ V :=
      (QuadraticMap.directSum fun _ : ℕ ↦ QuadraticMap.sq (R := ℂ) (A := ℂ)).comp
        (finsuppLequivDFinsupp ℂ).toLinearMap
    ¬ FiniteDimensional ℂ V ∧
      Q.polarBilin.Nondegenerate ∧
      Algebra.IsLocallyMatrix ℂ (CliffordAlgebra Q) ∧
      Algebra.steinitzNumber ℂ (CliffordAlgebra Q) ⟨2, Nat.prime_two⟩ = ⊤ ∧
      ∀ p : Nat.Primes, (p : ℕ) ≠ 2 → Algebra.steinitzNumber ℂ (CliffordAlgebra Q) p = 0 := by
  dsimp only
  let V := ℕ →₀ ℂ
  let e : V ≃ₗ[ℂ] Π₀ _ : ℕ, ℂ := finsuppLequivDFinsupp ℂ
  let Q₀ : QuadraticForm ℂ (Π₀ _ : ℕ, ℂ) :=
    QuadraticMap.directSum fun _ : ℕ ↦ QuadraticMap.sq (R := ℂ) (A := ℂ)
  let Q : QuadraticForm ℂ V := Q₀.comp e.toLinearMap
  have hV : ¬ FiniteDimensional ℂ V := by
    intro hfin
    let n := Module.finrank ℂ V
    have hli : LinearIndependent ℂ
        (fun i : Fin (n + 1) ↦ Finsupp.single (i : ℕ) (1 : ℂ)) :=
      (Finsupp.basisSingleOne (R := ℂ) (ι := ℕ)).linearIndependent.comp
        Fin.val Fin.val_injective
    have hle := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin] at hle
    exact Nat.not_succ_le_self n hle
  have hkerQ₀ : LinearMap.ker Q₀.polarBilin = ⊥ := by
    rw [QuadraticMap.ker_polarBilin_directSum_eq_bot_iff]
    intro _
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have h1 := congr_arg (fun f : ℂ →ₗ[ℂ] ℂ ↦ f 1) hx
    simp only [QuadraticMap.polarBilin_apply_apply, LinearMap.zero_apply] at h1
    dsimp only [QuadraticMap.polar] at h1
    simp only [QuadraticMap.sq_apply] at h1
    have h2 : 2 * x = 0 := by
      linear_combination h1
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hQ : Q.polarBilin.Nondegenerate := by
    have hleft : Q.polarBilin.SeparatingLeft := by
      intro x hx
      have hz : e x ∈ LinearMap.ker Q₀.polarBilin := by
        rw [LinearMap.mem_ker]
        refine LinearMap.ext fun z : Π₀ _ : ℕ, ℂ ↦ ?_
        have hxy := hx (e.symm z)
        simpa [Q, QuadraticMap.polarBilin_comp, e] using hxy
      rw [hkerQ₀, Submodule.mem_bot] at hz
      exact e.injective (hz.trans e.map_zero.symm)
    refine ⟨hleft, fun y hy ↦ hleft y fun x ↦ ?_⟩
    simpa only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm] using hy x
  exact ⟨hV, hQ, example2_cliffordAlgebra_isLocallyMatrix ℂ hV hQ,
    example2_cliffordAlgebra_steinitzNumber ℂ hV hQ⟩

end Examples

end

end Papers.arxiv_2601_06950
