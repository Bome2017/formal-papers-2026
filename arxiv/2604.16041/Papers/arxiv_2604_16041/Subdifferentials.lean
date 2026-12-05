module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamara Bottazzi, Alejandro Varela, "Best
   approximants relative to a C$^*$-subalgebra, joint numerical range and subdifferentials",
   arXiv:2604.16041, https://arxiv.org/abs/2604.16041. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Papers.arxiv_2604_16041.MomentAndJNR
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Order
import Mathlib.Topology.Algebra.Module.TopDualPairing
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Subdifferentials of the Maximum Eigenvalue

Subdifferential pairings, dual identifications, subspace lift and compression matrices, and the
exact subdifferential and directional derivative of $\lambda_{\max}(A(x))$ for affine Hermitian
matrix pencils.

## Main declarations

- **Real pairings, dual equivalences, and superdifferentials**: `realDotPairing`,
  `realDotDualEquiv`, `hermitianTraceDualEquiv`, `superdifferential`,
  `superdifferential_eq_neg_subdifferential_neg`, `mem_subdifferential_hermitianTracePairing_iff`.
- **Subspace lift, compression, and subdifferential of $\lambda_{\max}$**: `liftSubspaceMatrix`,
  `compressSubspaceMatrix`, `trace_liftSubspaceMatrix_mul`, `exists_unit_mem_maxEigenspace`,
  `continuous_maxEigenvalue`, `subdifferential_maxEigenvalue_selfAdjoint_eq`,
  `subdifferential_maxEigenvalue_selfAdjoint_eq_image_basis`.
- **Directional derivatives and $\partial(\lambda_{\max} \circ A)(x)$**:
  `rayleigh_matrix_eq_maxEigenvalue`, `tendsto_maxEigenvalue_add_smul_slope`,
  `tendsto_maxEigenvalue_affineMatrix_slope`,
  `subdifferential_maxEigenvalue_affineMatrix_eq_subspaceMoment`,
  `subdifferential_maxEigenvalue_affineMatrix_eq_image_basis`,
  `subdifferential_maxEigenvalue_affineMatrix_subset_jointNumericalRange`.

## Source correspondence

Corresponds to `JNR_general_10_unificado.tex`, Section 3
(`\label{def subdiferencial}` through `\label{teo subdif=ms}`).
-/

public section

noncomputable section

open Matrix
open scoped ComplexOrder InnerProductSpace Topology Pointwise

namespace Papers.arxiv_2604_16041

/-! ### 1. Real Pairings, Dual Equivalences, and Superdifferentials -/

section PairingsAndDuals

/-- The standard Euclidean dot-product pairing on `Fin t → ℝ`. -/
def realDotPairing (t : ℕ) : (Fin t → ℝ) →ₗ[ℝ] (Fin t → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v ↦ ∑ k, u k * v k)
    (fun _ _ _ ↦ by simp [add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp [mul_assoc, Finset.mul_sum])
    (fun _ _ _ ↦ by simp [mul_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Definitional unfolding of `realDotPairing`. -/
theorem realDotPairing_def (t : ℕ) (u v : Fin t → ℝ) :
    realDotPairing t u v = ∑ k, u k * v k := by rfl

@[simp, grind =]
theorem realDotPairing_apply (t : ℕ) (u v : Fin t → ℝ) :
    realDotPairing t u v = ∑ k, u k * v k := by rfl

/-- Symmetry of `realDotPairing`. -/
theorem realDotPairing_comm (t : ℕ) (u v : Fin t → ℝ) :
    realDotPairing t u v = realDotPairing t v u := by
  simp only [realDotPairing_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private def realDotDualLinearEquiv (t : ℕ) : StrongDual ℝ (Fin t → ℝ) ≃ₗ[ℝ] (Fin t → ℝ) where
  toFun ℓ k := ℓ (Pi.single k (1 : ℝ))
  invFun v := ((realDotPairing t).flip v).toContinuousLinearMap
  map_add' _ _ := by ext k; simp
  map_smul' _ _ := by ext k; simp
  left_inv ℓ := by
    ext u
    have hu : u = ∑ k, u k • Pi.single k (1 : ℝ) := by ext j; simp [Pi.single_apply]
    change realDotPairing t u (fun k ↦ ℓ (Pi.single k (1 : ℝ))) = ℓ u
    conv_rhs => rw [hu, map_sum]
    simp only [realDotPairing_apply, map_smul, smul_eq_mul]
  right_inv v := by
    ext k; change realDotPairing t (Pi.single k (1 : ℝ)) v = v k
    simp [realDotPairing_apply, Pi.single_apply]

/-- Continuous linear equivalence identifying `StrongDual ℝ (Fin t → ℝ)` with `Fin t → ℝ` via
`realDotPairing t`. -/
def realDotDualEquiv (t : ℕ) : StrongDual ℝ (Fin t → ℝ) ≃L[ℝ] (Fin t → ℝ) :=
  (realDotDualLinearEquiv t).toContinuousLinearEquiv

@[simp, grind =]
theorem realDotDualEquiv_apply (t : ℕ) (ℓ : StrongDual ℝ (Fin t → ℝ)) (k : Fin t) :
    realDotDualEquiv t ℓ k = ℓ (Pi.single k (1 : ℝ)) := by rfl

@[simp, grind =]
theorem realDotDualEquiv_symm_apply (t : ℕ) (v u : Fin t → ℝ) :
    (realDotDualEquiv t).symm v u = realDotPairing t u v := by rfl

/-- `(topDualPairing ℝ (Fin t → ℝ)).flip` on `(realDotDualEquiv t).symm v` agrees with
`realDotPairing t · v`. -/
theorem topDualPairing_flip_realDotDualEquiv_symm (t : ℕ) (v u : Fin t → ℝ) :
    (topDualPairing ℝ (Fin t → ℝ)).flip u ((realDotDualEquiv t).symm v) =
      realDotPairing t u v := by rfl

/-- Evaluation of `ℓ : StrongDual ℝ (Fin t → ℝ)` via `realDotPairing t`. -/
theorem realDotPairing_realDotDualEquiv (t : ℕ) (ℓ : StrongDual ℝ (Fin t → ℝ)) (u : Fin t → ℝ) :
    realDotPairing t u (realDotDualEquiv t ℓ) = (topDualPairing ℝ (Fin t → ℝ)).flip u ℓ := by
  rw [← topDualPairing_flip_realDotDualEquiv_symm t (realDotDualEquiv t ℓ) u,
    (realDotDualEquiv t).symm_apply_apply]

/-- Correspondence between subdifferentials for `realDotPairing t` and
`(topDualPairing ℝ (Fin t → ℝ)).flip`. -/
theorem mem_subdifferential_realDotPairing_iff_topDualPairing {t : ℕ} (f : (Fin t → ℝ) → EReal)
    (x v : Fin t → ℝ) :
    v ∈ TauCeti.subdifferential (realDotPairing t) f x ↔
      (realDotDualEquiv t).symm v ∈
        TauCeti.subdifferential (topDualPairing ℝ (Fin t → ℝ)).flip f x := by
  simp only [TauCeti.mem_subdifferential_iff, LinearMap.flip_apply, topDualPairing_apply,
    realDotDualEquiv_symm_apply]

/-- Image identification between `TauCeti.subdifferential (topDualPairing ℝ (Fin t → ℝ)).flip` and
`TauCeti.subdifferential (realDotPairing t)`. -/
theorem subdifferential_topDualPairing_fin_eq {t : ℕ} (f : (Fin t → ℝ) → EReal) (x : Fin t → ℝ) :
    TauCeti.subdifferential (topDualPairing ℝ (Fin t → ℝ)).flip f x =
      (realDotDualEquiv t).symm '' TauCeti.subdifferential (realDotPairing t) f x := by
  ext ℓ
  refine ⟨fun hℓ ↦ ⟨realDotDualEquiv t ℓ, ?_, (realDotDualEquiv t).symm_apply_apply ℓ⟩, ?_⟩
  · rwa [mem_subdifferential_realDotPairing_iff_topDualPairing,
      (realDotDualEquiv t).symm_apply_apply]
  · rintro ⟨v, hv, rfl⟩
    exact (mem_subdifferential_realDotPairing_iff_topDualPairing f x v).mp hv

private def hermSymBasis {ι : Type*} [DecidableEq ι] (i j : ι) : Matrix ι ι ℂ :=
  (1 / 2 : ℂ) • (Matrix.single j i (1 : ℂ) + Matrix.single i j (1 : ℂ))

private def hermSkewBasis {ι : Type*} [DecidableEq ι] (i j : ι) : Matrix ι ι ℂ :=
  (-Complex.I / 2 : ℂ) • (Matrix.single j i (1 : ℂ) - Matrix.single i j (1 : ℂ))

private lemma hermSymBasis_isHermitian {ι : Type*} [DecidableEq ι] (i j : ι) :
    (hermSymBasis i j).IsHermitian := by
  rw [IsHermitian, hermSymBasis, conjTranspose_smul, conjTranspose_add, conjTranspose_single,
    conjTranspose_single, star_one, add_comm]
  congr 1; norm_num

private lemma hermSkewBasis_isHermitian {ι : Type*} [DecidableEq ι] (i j : ι) :
    (hermSkewBasis i j).IsHermitian := by
  rw [IsHermitian, hermSkewBasis, conjTranspose_smul, conjTranspose_sub, conjTranspose_single,
    conjTranspose_single, star_one]
  rw [show star (-Complex.I / 2 : ℂ) = Complex.I / 2 by simp [div_eq_mul_inv],
    ← neg_sub (Matrix.single j i (1 : ℂ)) (Matrix.single i j 1), smul_neg, ← neg_smul, neg_div]

private def hermSymSA {ι : Type*} [DecidableEq ι] (i j : ι) :
    selfAdjoint (Matrix ι ι ℂ) :=
  ⟨hermSymBasis i j, isHermitian_iff_isSelfAdjoint.mp (hermSymBasis_isHermitian i j)⟩

private def hermSkewSA {ι : Type*} [DecidableEq ι] (i j : ι) :
    selfAdjoint (Matrix ι ι ℂ) :=
  ⟨hermSkewBasis i j, isHermitian_iff_isSelfAdjoint.mp (hermSkewBasis_isHermitian i j)⟩

private def hermDualMatrix {ι : Type*} [DecidableEq ι]
    (ℓ : selfAdjoint (Matrix ι ι ℂ) →ₗ[ℝ] ℝ) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ ⟨ℓ (hermSymSA i j), ℓ (hermSkewSA i j)⟩

private lemma hermDualMatrix_isHermitian {ι : Type*} [DecidableEq ι]
    (ℓ : selfAdjoint (Matrix ι ι ℂ) →ₗ[ℝ] ℝ) :
    (hermDualMatrix ℓ).IsHermitian := by
  ext i j
  have h1 : hermSymSA j i = hermSymSA i j := Subtype.ext <| by
    change hermSymBasis j i = hermSymBasis i j
    simp [hermSymBasis, add_comm]
  have h2 : hermSkewSA j i = -hermSkewSA i j := Subtype.ext <| by
    change hermSkewBasis j i = -hermSkewBasis i j
    rw [hermSkewBasis, hermSkewBasis,
      ← neg_sub (Matrix.single j i (1 : ℂ)) (Matrix.single i j 1), smul_neg]
  apply Complex.ext <;> simp [hermDualMatrix, conjTranspose_apply, h1, h2]

private lemma selfAdjoint_coe_sum {κ R : Type*} [AddCommGroup R] [StarAddMonoid R]
    (s : Finset κ) (f : κ → selfAdjoint R) :
    ((∑ k ∈ s, f k : selfAdjoint R) : R) = ∑ k ∈ s, (f k : R) := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | @insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, AddSubgroup.coe_add, ih]

private lemma hermDualMatrix_trace_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ℓ : selfAdjoint (Matrix ι ι ℂ) →ₗ[ℝ] ℝ) (U : selfAdjoint (Matrix ι ι ℂ)) :
    (((U : Matrix ι ι ℂ) * hermDualMatrix ℓ).trace).re = ℓ U := by
  have hU : (U : Matrix ι ι ℂ).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr U.2
  have hH : (hermDualMatrix ℓ).IsHermitian := hermDualMatrix_isHermitian ℓ
  have hU_mat : (U : Matrix ι ι ℂ) =
      ∑ i, ∑ j, ((U : Matrix ι ι ℂ) i j).re • hermSymBasis i j +
        ∑ i, ∑ j, ((U : Matrix ι ι ℂ) i j).im • hermSkewBasis i j := by
    ext p q
    have hqp : (U : Matrix ι ι ℂ) q p = star ((U : Matrix ι ι ℂ) p q) :=
      (congrFun (congrFun hU.eq q) p).symm
    have hre : ((U : Matrix ι ι ℂ) q p).re = ((U : Matrix ι ι ℂ) p q).re := by
      simpa using congrArg Complex.re hqp
    have him : ((U : Matrix ι ι ℂ) q p).im = -((U : Matrix ι ι ℂ) p q).im := by
      simpa using congrArg Complex.im hqp
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul,
      hermSymBasis, hermSkewBasis, Matrix.sub_apply, Matrix.single_apply, smul_eq_mul, ← mul_assoc]
    have hs1 : ∀ i j : ι, (((U : Matrix ι ι ℂ) i j).re : ℂ) * (1 / 2 : ℂ) *
        ((if j = p ∧ i = q then (1 : ℂ) else 0) + (if i = p ∧ j = q then (1 : ℂ) else 0)) =
        (if j = p ∧ i = q then (((U : Matrix ι ι ℂ) i j).re : ℂ) * (1 / 2 : ℂ) else 0) +
          (if i = p ∧ j = q then (((U : Matrix ι ι ℂ) i j).re : ℂ) * (1 / 2 : ℂ) else 0) :=
      fun _ _ ↦ by split_ifs <;> ring
    have hs2 : ∀ i j : ι, (((U : Matrix ι ι ℂ) i j).im : ℂ) * (-Complex.I / 2 : ℂ) *
        ((if j = p ∧ i = q then (1 : ℂ) else 0) - (if i = p ∧ j = q then (1 : ℂ) else 0)) =
        (if j = p ∧ i = q then (((U : Matrix ι ι ℂ) i j).im : ℂ) * (-Complex.I / 2 : ℂ) else 0) -
          (if i = p ∧ j = q then (((U : Matrix ι ι ℂ) i j).im : ℂ) * (-Complex.I / 2 : ℂ)
            else 0) :=
      fun _ _ ↦ by split_ifs <;> ring
    have hsum_ij (f : ι → ι → ℂ) :
        (∑ i, ∑ j, if i = p ∧ j = q then f i j else 0) = f p q := by
      rw [Finset.sum_eq_single p (fun i _ hi ↦ by simp [hi])
        (fun hp ↦ absurd (Finset.mem_univ p) hp)]
      simp
    have hsum_ji (f : ι → ι → ℂ) :
        (∑ i, ∑ j, if j = p ∧ i = q then f i j else 0) = f q p := by
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single p (fun j _ hj ↦ by simp [hj])
        (fun hp ↦ absurd (Finset.mem_univ p) hp)]
      simp
    simp_rw [hs1, hs2, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum_ji, hsum_ij, hre, him,
      Complex.ofReal_neg]
    exact (Complex.re_add_im ((U : Matrix ι ι ℂ) p q)).symm.trans (by ring)
  have hU_sa : U = ∑ i, ∑ j, ((U : Matrix ι ι ℂ) i j).re • hermSymSA i j +
      ∑ i, ∑ j, ((U : Matrix ι ι ℂ) i j).im • hermSkewSA i j := by
    apply Subtype.ext
    rw [AddSubgroup.coe_add]
    simp_rw [selfAdjoint_coe_sum, selfAdjoint.val_smul]
    exact hU_mat
  have hℓU : ℓ U = (∑ i, ∑ j, ((U : Matrix ι ι ℂ) i j).re * ℓ (hermSymSA i j)) +
      ∑ i, ∑ j, ((U : Matrix ι ι ℂ) i j).im * ℓ (hermSkewSA i j) := by
    conv_lhs => rw [hU_sa]; simp [map_sum, smul_eq_mul]
  have htr : (((U : Matrix ι ι ℂ) * hermDualMatrix ℓ).trace).re =
      ∑ i, ∑ j, (((U : Matrix ι ι ℂ) i j).re * ℓ (hermSymSA i j) +
        ((U : Matrix ι ι ℂ) i j).im * ℓ (hermSkewSA i j)) := by
    simp only [trace, diag_apply, Matrix.mul_apply, Complex.re_sum, Complex.mul_re]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hji : hermDualMatrix ℓ j i = star (hermDualMatrix ℓ i j) :=
      (congrFun (congrFun hH.eq j) i).symm
    rw [show (hermDualMatrix ℓ j i).re = ℓ (hermSymSA i j) by
        simpa [hermDualMatrix] using congrArg Complex.re hji,
      show (hermDualMatrix ℓ j i).im = -ℓ (hermSkewSA i j) by
        simpa [hermDualMatrix] using congrArg Complex.im hji]
    ring
  rw [htr, hℓU]; simp_rw [Finset.sum_add_distrib]

private lemma hermDualMatrix_of_hermitianTracePairing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : selfAdjoint (Matrix ι ι ℂ)) :
    hermDualMatrix ((hermitianTracePairing ι).flip V) = V := by
  have hV : (V : Matrix ι ι ℂ).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr V.2
  ext i j
  have hji : (V : Matrix ι ι ℂ) j i = star ((V : Matrix ι ι ℂ) i j) :=
    (congrFun (congrFun hV.eq j) i).symm
  have hs1 : (Matrix.single j i (1 : ℂ) * (V : Matrix ι ι ℂ)).trace = (V : Matrix ι ι ℂ) i j := by
    simp [trace, diag_apply, Matrix.mul_apply, Matrix.single_apply, ite_and]
  have hs2 : (Matrix.single i j (1 : ℂ) * (V : Matrix ι ι ℂ)).trace = (V : Matrix ι ι ℂ) j i := by
    simp [trace, diag_apply, Matrix.mul_apply, Matrix.single_apply, ite_and]
  apply Complex.ext
  · simp only [hermDualMatrix, Matrix.of_apply, LinearMap.flip_apply, hermitianTracePairing_apply,
      hermSymSA]
    rw [hermSymBasis, smul_mul_assoc, add_mul, trace_smul, trace_add, smul_eq_mul, hs1, hs2, hji]
    simp; ring
  · simp only [hermDualMatrix, Matrix.of_apply, LinearMap.flip_apply, hermitianTracePairing_apply,
      hermSkewSA]
    rw [hermSkewBasis, smul_mul_assoc, sub_mul, trace_smul, trace_sub, smul_eq_mul, hs1, hs2, hji]
    simp; ring

private lemma selfAdjoint_finiteDimensional {ι : Type*} [Finite ι] :
    FiniteDimensional ℝ (selfAdjoint (Matrix ι ι ℂ)) :=
  Module.Finite.of_injective
    ({ toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      selfAdjoint (Matrix ι ι ℂ) →ₗ[ℝ] Matrix ι ι ℂ) Subtype.val_injective

private def hermTraceCLM {ι : Type*} [Fintype ι]
    (V : selfAdjoint (Matrix ι ι ℂ)) : StrongDual ℝ (selfAdjoint (Matrix ι ι ℂ)) :=
  have : FiniteDimensional ℝ (selfAdjoint (Matrix ι ι ℂ)) := selfAdjoint_finiteDimensional
  let : ContinuousSMul ℝ (selfAdjoint (Matrix ι ι ℂ)) :=
    ⟨continuous_induced_rng.mpr (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))⟩
  ((hermitianTracePairing ι).flip V).toContinuousLinearMap

private def hermitianTraceDualLinearEquiv (ι : Type*) [Fintype ι] [DecidableEq ι] :
    StrongDual ℝ (selfAdjoint (Matrix ι ι ℂ)) ≃ₗ[ℝ] selfAdjoint (Matrix ι ι ℂ) where
  toFun ℓ := ⟨hermDualMatrix ℓ.toLinearMap,
    isHermitian_iff_isSelfAdjoint.mp (hermDualMatrix_isHermitian ℓ.toLinearMap)⟩
  invFun := hermTraceCLM
  map_add' _ _ := Subtype.ext <| by ext i j; apply Complex.ext <;> simp [hermDualMatrix]
  map_smul' _ _ := Subtype.ext <| by ext i j; apply Complex.ext <;> simp [hermDualMatrix]
  left_inv ℓ := by
    ext U
    change hermitianTracePairing ι U ⟨hermDualMatrix ℓ.toLinearMap, _⟩ = ℓ U
    rw [hermitianTracePairing_apply]
    exact hermDualMatrix_trace_eq ℓ.toLinearMap U
  right_inv V := Subtype.ext (hermDualMatrix_of_hermitianTracePairing V)

/-- Continuous linear equivalence identifying `StrongDual ℝ (selfAdjoint (Matrix ι ι ℂ))` with
`selfAdjoint (Matrix ι ι ℂ)` via `hermitianTracePairing ι`. -/
def hermitianTraceDualEquiv (ι : Type*) [Fintype ι] [DecidableEq ι] :
    StrongDual ℝ (selfAdjoint (Matrix ι ι ℂ)) ≃L[ℝ] selfAdjoint (Matrix ι ι ℂ) :=
  let : ContinuousSMul ℝ (selfAdjoint (Matrix ι ι ℂ)) :=
    ⟨continuous_induced_rng.mpr (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))⟩
  have : FiniteDimensional ℝ (selfAdjoint (Matrix ι ι ℂ)) := selfAdjoint_finiteDimensional
  have : FiniteDimensional ℝ (StrongDual ℝ (selfAdjoint (Matrix ι ι ℂ))) :=
    (hermitianTraceDualLinearEquiv ι).symm.finiteDimensional
  { __ := hermitianTraceDualLinearEquiv ι
    continuous_toFun :=
      (hermitianTraceDualLinearEquiv ι).toLinearMap.continuous_of_finiteDimensional
    continuous_invFun :=
      (hermitianTraceDualLinearEquiv ι).symm.toLinearMap.continuous_of_finiteDimensional }

@[simp, grind =]
theorem hermitianTraceDualEquiv_symm_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V U : selfAdjoint (Matrix ι ι ℂ)) :
    (hermitianTraceDualEquiv ι).symm V U = hermitianTracePairing ι U V := by rfl

/-- `(topDualPairing ℝ (selfAdjoint (Matrix ι ι ℂ))).flip` on
`(hermitianTraceDualEquiv ι).symm V` agrees with `hermitianTracePairing ι · V`. -/
theorem topDualPairing_flip_hermitianTraceDualEquiv_symm {ι : Type*} [Fintype ι]
    [DecidableEq ι] (V U : selfAdjoint (Matrix ι ι ℂ)) :
    (topDualPairing ℝ (selfAdjoint (Matrix ι ι ℂ))).flip U
        ((hermitianTraceDualEquiv ι).symm V) =
      hermitianTracePairing ι U V := by rfl

/-- Evaluation of `ℓ : StrongDual ℝ (selfAdjoint (Matrix ι ι ℂ))` via
`hermitianTracePairing ι`. -/
theorem hermitianTracePairing_hermitianTraceDualEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ℓ : StrongDual ℝ (selfAdjoint (Matrix ι ι ℂ))) (U : selfAdjoint (Matrix ι ι ℂ)) :
    hermitianTracePairing ι U (hermitianTraceDualEquiv ι ℓ) =
      (topDualPairing ℝ (selfAdjoint (Matrix ι ι ℂ))).flip U ℓ := by
  have h := (hermitianTraceDualEquiv ι).symm_apply_apply ℓ
  conv_rhs => rw [← h]
  rfl

/-- Correspondence between subdifferentials for `hermitianTracePairing ι` and
`(topDualPairing ℝ (selfAdjoint (Matrix ι ι ℂ))).flip`. -/
theorem mem_subdifferential_hermitianTracePairing_iff_topDualPairing {ι : Type*} [Fintype ι]
    [DecidableEq ι] (f : selfAdjoint (Matrix ι ι ℂ) → EReal)
    (A V : selfAdjoint (Matrix ι ι ℂ)) :
    V ∈ TauCeti.subdifferential (hermitianTracePairing ι) f A ↔
      (hermitianTraceDualEquiv ι).symm V ∈
        TauCeti.subdifferential (topDualPairing ℝ (selfAdjoint (Matrix ι ι ℂ))).flip f A := by
  simp only [TauCeti.mem_subdifferential_iff, LinearMap.flip_apply, topDualPairing_apply,
    hermitianTraceDualEquiv_symm_apply]

/-- Image identification between
`TauCeti.subdifferential (topDualPairing ℝ (selfAdjoint (Matrix ι ι ℂ))).flip` and
`TauCeti.subdifferential (hermitianTracePairing ι)`. -/
theorem subdifferential_topDualPairing_selfAdjoint_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : selfAdjoint (Matrix ι ι ℂ) → EReal) (A : selfAdjoint (Matrix ι ι ℂ)) :
    TauCeti.subdifferential (topDualPairing ℝ (selfAdjoint (Matrix ι ι ℂ))).flip f A =
      (hermitianTraceDualEquiv ι).symm ''
        TauCeti.subdifferential (hermitianTracePairing ι) f A := by
  ext ℓ
  refine ⟨fun hℓ ↦ ⟨hermitianTraceDualEquiv ι ℓ, ?_,
      (hermitianTraceDualEquiv ι).symm_apply_apply ℓ⟩, ?_⟩
  · rwa [mem_subdifferential_hermitianTracePairing_iff_topDualPairing,
      (hermitianTraceDualEquiv ι).symm_apply_apply]
  · rintro ⟨V, hV, rfl⟩
    exact (mem_subdifferential_hermitianTracePairing_iff_topDualPairing f A V).mp hV

/-- The superdifferential of a real-valued function `g : E → ℝ` at `x` with respect to a real
bilinear pairing `B`: `{v | ∀ y, g y - g x ≤ B (y - x) v}`. -/
def superdifferential {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (g : E → ℝ) (x : E) : Set F :=
  {v | ∀ y, g y - g x ≤ B (y - x) v}

/-- Definitional unfolding of `superdifferential`. -/
theorem superdifferential_def {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (g : E → ℝ) (x : E) :
    superdifferential B g x = {v | ∀ y, g y - g x ≤ B (y - x) v} := by rfl

@[simp, grind =]
theorem mem_superdifferential_iff {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {g : E → ℝ} {x : E} {v : F} :
    v ∈ superdifferential B g x ↔ ∀ y, g y - g x ≤ B (y - x) v := by rfl

/-- The superdifferential of `g` equals the negation of the subdifferential of `-g`. -/
theorem superdifferential_eq_neg_subdifferential_neg {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (g : E → ℝ) (x : E) :
    superdifferential B g x = -TauCeti.subdifferential B (fun y ↦ (-g y : EReal)) x := by
  ext v
  rw [Set.mem_neg, mem_superdifferential_iff]
  simp only [← EReal.coe_neg]
  rw [TauCeti.mem_subdifferential_coe_iff]
  refine forall_congr' fun y ↦ ?_
  rw [map_neg]
  constructor <;> intro h <;> linarith

/-- Explicit characterization of the subdifferential of `maxEigenvalue` on
`selfAdjoint (Matrix ι ι ℂ)` with respect to `hermitianTracePairing ι`. -/
theorem mem_subdifferential_hermitianTracePairing_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A V : selfAdjoint (Matrix ι ι ℂ)} :
    V ∈ TauCeti.subdifferential (hermitianTracePairing ι)
        (fun Y ↦ (maxEigenvalue (Y : Matrix ι ι ℂ) : EReal)) A ↔
      ∀ Y : selfAdjoint (Matrix ι ι ℂ),
        maxEigenvalue (Y : Matrix ι ι ℂ) - maxEigenvalue (A : Matrix ι ι ℂ) ≥
          hermitianTracePairing ι V (Y - A) := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  refine forall_congr' fun Y ↦ ?_
  rw [hermitianTracePairing_comm V (Y - A)]
  constructor <;> intro h <;> linarith

end PairingsAndDuals

/-! ### 2. Subspace Lift, Compression, and Subdifferential of $\lambda_{\max}$ -/

section SubspaceLiftAndCompression

private lemma sum_swap_2_2 {α β γ δ M : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] [AddCommMonoid M] (f : α → β → γ → δ → M) :
    ∑ a, ∑ c, ∑ i, ∑ j, f a c i j = ∑ i, ∑ j, ∑ a, ∑ c, f a c i j := by
  calc ∑ a, ∑ c, ∑ i, ∑ j, f a c i j
      = ∑ a, ∑ i, ∑ c, ∑ j, f a c i j := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i, ∑ a, ∑ c, ∑ j, f a c i j := Finset.sum_comm
    _ = ∑ i, ∑ a, ∑ j, ∑ c, f a c i j :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ a, ∑ c, f a c i j := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Lift of an `s × s` matrix `R` to `Matrix ι ι ℂ` along an orthonormal basis `b` of `S`,
corresponding to `Q R Q^*` where the columns of `Q` are `b i`. -/
def liftSubspaceMatrix {ι : Type*} [Fintype ι] {S : Submodule ℂ (EuclideanSpace ℂ ι)} {s : ℕ}
    (b : OrthonormalBasis (Fin s) ℂ S) (R : Matrix (Fin s) (Fin s) ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun a c ↦
    ∑ i, ∑ j, (b i : EuclideanSpace ℂ ι).ofLp a * R i j * star ((b j : EuclideanSpace ℂ ι).ofLp c)

/-- Definitional unfolding of `liftSubspaceMatrix`. -/
theorem liftSubspaceMatrix_def {ι : Type*} [Fintype ι] {S : Submodule ℂ (EuclideanSpace ℂ ι)}
    {s : ℕ} (b : OrthonormalBasis (Fin s) ℂ S) (R : Matrix (Fin s) (Fin s) ℂ) :
    liftSubspaceMatrix b R = Matrix.of fun a c ↦
      ∑ i, ∑ j, (b i : EuclideanSpace ℂ ι).ofLp a * R i j *
        star ((b j : EuclideanSpace ℂ ι).ofLp c) := by rfl

@[simp, grind =]
theorem liftSubspaceMatrix_apply {ι : Type*} [Fintype ι] {S : Submodule ℂ (EuclideanSpace ℂ ι)}
    {s : ℕ} (b : OrthonormalBasis (Fin s) ℂ S) (R : Matrix (Fin s) (Fin s) ℂ) (a c : ι) :
    liftSubspaceMatrix b R a c =
      ∑ i, ∑ j, (b i : EuclideanSpace ℂ ι).ofLp a * R i j *
        star ((b j : EuclideanSpace ℂ ι).ofLp c) := by rfl

/-- Compression of `M : Matrix ι ι ℂ` to `Matrix (Fin s) (Fin s) ℂ` along an orthonormal basis
`b` of `S`, corresponding to `Q^* M Q` with entries `⟪b i, M b j⟫_ℂ`. -/
def compressSubspaceMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Submodule ℂ (EuclideanSpace ℂ ι)} {s : ℕ} (b : OrthonormalBasis (Fin s) ℂ S)
    (M : Matrix ι ι ℂ) : Matrix (Fin s) (Fin s) ℂ :=
  Matrix.of fun i j ↦ ⟪(b i : EuclideanSpace ℂ ι), M.toEuclideanLin (b j : EuclideanSpace ℂ ι)⟫_ℂ

/-- Definitional unfolding of `compressSubspaceMatrix`. -/
theorem compressSubspaceMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Submodule ℂ (EuclideanSpace ℂ ι)} {s : ℕ} (b : OrthonormalBasis (Fin s) ℂ S)
    (M : Matrix ι ι ℂ) :
    compressSubspaceMatrix b M = Matrix.of fun i j ↦
      ⟪(b i : EuclideanSpace ℂ ι), M.toEuclideanLin (b j : EuclideanSpace ℂ ι)⟫_ℂ := by rfl

@[simp, grind =]
theorem compressSubspaceMatrix_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Submodule ℂ (EuclideanSpace ℂ ι)} {s : ℕ} (b : OrthonormalBasis (Fin s) ℂ S)
    (M : Matrix ι ι ℂ) (i j : Fin s) :
    compressSubspaceMatrix b M i j =
      ⟪(b i : EuclideanSpace ℂ ι), M.toEuclideanLin (b j : EuclideanSpace ℂ ι)⟫_ℂ := by rfl

/-- Trace cyclic duality between `liftSubspaceMatrix` and `compressSubspaceMatrix`:
`tr((Q R Q^*) M) = tr(R (Q^* M Q))`. -/
@[simp, grind =]
theorem trace_liftSubspaceMatrix_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Submodule ℂ (EuclideanSpace ℂ ι)} {s : ℕ} (b : OrthonormalBasis (Fin s) ℂ S)
    (R : Matrix (Fin s) (Fin s) ℂ) (M : Matrix ι ι ℂ) :
    (liftSubspaceMatrix b R * M).trace = (R * compressSubspaceMatrix b M).trace := by
  simp only [trace, diag_apply, Matrix.mul_apply, liftSubspaceMatrix_apply,
    compressSubspaceMatrix_apply, PiLp.inner_apply, toLpLin_apply, mulVec, dotProduct,
    RCLike.inner_apply, Complex.star_def, Finset.sum_mul, Finset.mul_sum]
  rw [sum_swap_2_2]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

/-- `liftSubspaceMatrix b R` as a double sum of `R i j • (b i)(b j)^*`. -/
theorem liftSubspaceMatrix_eq_sum {ι : Type*} [Fintype ι]
    {S : Submodule ℂ (EuclideanSpace ℂ ι)} {s : ℕ} (b : OrthonormalBasis (Fin s) ℂ S)
    (R : Matrix (Fin s) (Fin s) ℂ) :
    liftSubspaceMatrix b R = ∑ i, ∑ j, R i j • Matrix.of fun a c ↦
      (b i : EuclideanSpace ℂ ι).ofLp a * star ((b j : EuclideanSpace ℂ ι).ofLp c) := by
  ext a c
  simp only [liftSubspaceMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- `liftSubspaceMatrix b R` is Hermitian whenever `R` is Hermitian. -/
theorem liftSubspaceMatrix_isHermitian {ι : Type*} [Fintype ι]
    {S : Submodule ℂ (EuclideanSpace ℂ ι)} {s : ℕ} (b : OrthonormalBasis (Fin s) ℂ S)
    {R : Matrix (Fin s) (Fin s) ℂ} (hR : R.IsHermitian) :
    (liftSubspaceMatrix b R).IsHermitian := by
  ext a c
  simp only [conjTranspose_apply, liftSubspaceMatrix_apply, star_sum, star_mul, star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : star (R j i) = R i j := by
    simpa [conjTranspose_apply] using congrFun (congrFun hR.eq i) j
  rw [hij]; ring

/-- `compressSubspaceMatrix b M` is Hermitian whenever `M` is Hermitian. -/
theorem compressSubspaceMatrix_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Submodule ℂ (EuclideanSpace ℂ ι)} {s : ℕ} (b : OrthonormalBasis (Fin s) ℂ S)
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    (compressSubspaceMatrix b M).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, compressSubspaceMatrix_apply]
  rw [RCLike.star_def, inner_conj_symm]
  exact (isSymmetric_toEuclideanLin_iff.mpr hM) (b i : EuclideanSpace ℂ ι)
    (b j : EuclideanSpace ℂ ι)

/-- `liftSubspaceMatrix b R` is positive semidefinite whenever `R` is positive semidefinite. -/
theorem liftSubspaceMatrix_posSemidef {ι : Type*} [Fintype ι]
    {S : Submodule ℂ (EuclideanSpace ℂ ι)} {s : ℕ} (b : OrthonormalBasis (Fin s) ℂ S)
    {R : Matrix (Fin s) (Fin s) ℂ} (hR : R.PosSemidef) :
    (liftSubspaceMatrix b R).PosSemidef := by
  classical
  refine PosSemidef.of_dotProduct_mulVec_nonneg (liftSubspaceMatrix_isHermitian b hR.isHermitian)
    fun x ↦ ?_
  let y : Fin s → ℂ := fun j ↦ ∑ c, star ((b j : EuclideanSpace ℂ ι).ofLp c) * x c
  have hval : star x ⬝ᵥ (liftSubspaceMatrix b R) *ᵥ x = star y ⬝ᵥ R *ᵥ y := by
    have hlhs : star x ⬝ᵥ (liftSubspaceMatrix b R) *ᵥ x =
        ∑ i, ∑ j, R i j * (∑ a, star x a * (b i : EuclideanSpace ℂ ι).ofLp a) *
          (∑ c, star ((b j : EuclideanSpace ℂ ι).ofLp c) * x c) := by
      simp only [dotProduct, mulVec, liftSubspaceMatrix_apply, Pi.star_apply,
        Finset.mul_sum, Finset.sum_mul]
      rw [sum_swap_2_2]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
    have hrhs : star y ⬝ᵥ R *ᵥ y =
        ∑ i, ∑ j, R i j * (∑ a, star x a * (b i : EuclideanSpace ℂ ι).ofLp a) *
          (∑ c, star ((b j : EuclideanSpace ℂ ι).ofLp c) * x c) := by
      simp only [dotProduct, mulVec, y, Pi.star_apply, star_sum, star_mul, star_star,
        Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
    exact hlhs.trans hrhs.symm
  rw [hval]
  exact hR.dotProduct_mulVec_nonneg y

/-- `(liftSubspaceMatrix b R).trace = R.trace`. -/
@[simp, grind =]
theorem liftSubspaceMatrix_trace {ι : Type*} [Fintype ι]
    {S : Submodule ℂ (EuclideanSpace ℂ ι)} {s : ℕ} (b : OrthonormalBasis (Fin s) ℂ S)
    (R : Matrix (Fin s) (Fin s) ℂ) :
    (liftSubspaceMatrix b R).trace = R.trace := by
  classical
  have h1 : compressSubspaceMatrix b (1 : Matrix ι ι ℂ) = 1 := by
    ext i j
    simp only [compressSubspaceMatrix_apply, toLpLin_one, LinearMap.id_apply, Matrix.one_apply]
    exact orthonormal_iff_ite.mp b.orthonormal i j
  simpa [h1] using trace_liftSubspaceMatrix_mul b R (1 : Matrix ι ι ℂ)

/-- Action of `(liftSubspaceMatrix b R).toEuclideanLin` on `x : EuclideanSpace ℂ ι`. -/
theorem toEuclideanLin_liftSubspaceMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Submodule ℂ (EuclideanSpace ℂ ι)} {s : ℕ} (b : OrthonormalBasis (Fin s) ℂ S)
    (R : Matrix (Fin s) (Fin s) ℂ) (x : EuclideanSpace ℂ ι) :
    (liftSubspaceMatrix b R).toEuclideanLin x =
      ∑ i, (∑ j, R i j * ⟪(b j : EuclideanSpace ℂ ι), x⟫_ℂ) • (b i : EuclideanSpace ℂ ι) := by
  apply WithLp.ofLp_injective 2; ext a
  simp only [toLpLin_apply, mulVec, dotProduct, liftSubspaceMatrix_apply, WithLp.ofLp_sum,
    WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, PiLp.inner_apply,
    RCLike.inner_apply, Complex.star_def, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring

/-- For `R ∈ densityMatrices (Fin s)`, `liftSubspaceMatrix b R ∈ subspaceDensityMatrices S`. -/
theorem liftSubspaceMatrix_mem_subspaceDensityMatrices {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Submodule ℂ (EuclideanSpace ℂ ι)} {s : ℕ} (b : OrthonormalBasis (Fin s) ℂ S)
    {R : Matrix (Fin s) (Fin s) ℂ} (hR : R ∈ densityMatrices (Fin s)) :
    liftSubspaceMatrix b R ∈ subspaceDensityMatrices S := by
  rw [mem_densityMatrices_iff] at hR
  refine mem_subspaceDensityMatrices_iff.mpr
    ⟨mem_densityMatrices_iff.mpr ⟨liftSubspaceMatrix_posSemidef b hR.1, by simp [hR.2]⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  rw [toEuclideanLin_liftSubspaceMatrix]
  exact Submodule.sum_mem S fun i _ ↦ S.smul_mem _ (b i).2

/-- `compressSubspaceMatrix b (liftSubspaceMatrix b R) = R`. -/
@[simp]
theorem compressSubspaceMatrix_liftSubspaceMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Submodule ℂ (EuclideanSpace ℂ ι)} {s : ℕ} (b : OrthonormalBasis (Fin s) ℂ S)
    (R : Matrix (Fin s) (Fin s) ℂ) :
    compressSubspaceMatrix b (liftSubspaceMatrix b R) = R := by
  ext i j
  rw [compressSubspaceMatrix_apply, toEuclideanLin_liftSubspaceMatrix, inner_sum]
  simp_rw [inner_smul_right]
  have horth : ∀ k l : Fin s, ⟪(b k : EuclideanSpace ℂ ι), (b l : EuclideanSpace ℂ ι)⟫_ℂ =
      if k = l then 1 else 0 := fun k l ↦ orthonormal_iff_ite.mp b.orthonormal k l
  simp [horth]

/-- For `ρ ∈ subspaceDensityMatrices S`, `liftSubspaceMatrix b (compressSubspaceMatrix b ρ) = ρ`. -/
theorem liftSubspaceMatrix_compressSubspaceMatrix_of_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Submodule ℂ (EuclideanSpace ℂ ι)} {s : ℕ} (b : OrthonormalBasis (Fin s) ℂ S)
    {ρ : Matrix ι ι ℂ} (hρ : ρ ∈ subspaceDensityMatrices S) :
    liftSubspaceMatrix b (compressSubspaceMatrix b ρ) = ρ := by
  apply toEuclideanLin.injective; refine LinearMap.ext fun x ↦ ?_
  have hpx : ρ.toEuclideanLin x = S.starProjection (ρ.toEuclideanLin (S.starProjection x)) := by
    conv_lhs => rw [← projMatrix_mul_mul_projMatrix_of_mem_subspaceDensityMatrices hρ]
    simp [Matrix.mul_assoc, ← coe_toEuclideanCLM_eq_toEuclideanLin]
  have hSx : (S.starProjection x : EuclideanSpace ℂ ι) =
      ∑ j, ⟪(b j : EuclideanSpace ℂ ι), x⟫_ℂ • (b j : EuclideanSpace ℂ ι) := by
    rw [b.starProjection_eq_sum_rankOne]; simp [InnerProductSpace.rankOne_apply]
  have hSy : ∀ y ∈ S, y = ∑ i, ⟪(b i : EuclideanSpace ℂ ι), y⟫_ℂ • (b i : EuclideanSpace ℂ ι) :=
    fun y hy ↦ by
      have hval := congrArg S.subtype (b.sum_repr ⟨y, hy⟩).symm
      rw [map_sum] at hval
      refine hval.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [Submodule.coe_subtype, SetLike.val_smul, b.repr_apply_apply]; rfl
  have hmemS : ρ.toEuclideanLin (S.starProjection x) ∈ S :=
    (mem_subspaceDensityMatrices_iff.mp hρ).2 ⟨_, rfl⟩
  have hcoord (i : Fin s) :
      ⟪(b i : EuclideanSpace ℂ ι), ρ.toEuclideanLin (S.starProjection x)⟫_ℂ =
        ∑ j, compressSubspaceMatrix b ρ i j * ⟪(b j : EuclideanSpace ℂ ι), x⟫_ℂ := by
    rw [hSx, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, inner_smul_right, compressSubspaceMatrix_apply, mul_comm]
  rw [toEuclideanLin_liftSubspaceMatrix]
  calc ∑ i, (∑ j, compressSubspaceMatrix b ρ i j * ⟪(b j : EuclideanSpace ℂ ι), x⟫_ℂ) •
        (b i : EuclideanSpace ℂ ι)
      = ∑ i, ⟪(b i : EuclideanSpace ℂ ι), ρ.toEuclideanLin (S.starProjection x)⟫_ℂ •
          (b i : EuclideanSpace ℂ ι) := by simp_rw [← hcoord]
    _ = ρ.toEuclideanLin (S.starProjection x) := (hSy _ hmemS).symm
    _ = S.starProjection (ρ.toEuclideanLin (S.starProjection x)) :=
        (S.starProjection_eq_self_iff.mpr hmemS).symm
    _ = ρ.toEuclideanLin x := hpx.symm

/-- `compressSubspaceMatrix b M` is positive semidefinite whenever `M` is positive semidefinite. -/
theorem compressSubspaceMatrix_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Submodule ℂ (EuclideanSpace ℂ ι)} {s : ℕ} (b : OrthonormalBasis (Fin s) ℂ S)
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) :
    (compressSubspaceMatrix b M).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (compressSubspaceMatrix_isHermitian b hM.isHermitian) fun y ↦ ?_
  let v : EuclideanSpace ℂ ι := ∑ j, y j • (b j : EuclideanSpace ℂ ι)
  have hinner : ⟪v, M.toEuclideanLin v⟫_ℂ = star v.ofLp ⬝ᵥ M *ᵥ v.ofLp := by
    simp only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, Complex.star_def,
      dotProduct, Pi.star_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hval : star y ⬝ᵥ (compressSubspaceMatrix b M) *ᵥ y = ⟪v, M.toEuclideanLin v⟫_ℂ := by
    simp only [v, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      RCLike.star_def, dotProduct, mulVec, compressSubspaceMatrix_apply, Pi.star_apply,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hval, hinner]
  exact hM.dotProduct_mulVec_nonneg v.ofLp

/-- If `ρ ∈ subspaceDensityMatrices S`, then `compressSubspaceMatrix b ρ` belongs to
`densityMatrices (Fin s)`. -/
theorem compressSubspaceMatrix_mem_densityMatrices {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Submodule ℂ (EuclideanSpace ℂ ι)} {s : ℕ} (b : OrthonormalBasis (Fin s) ℂ S)
    {ρ : Matrix ι ι ℂ} (hρ : ρ ∈ subspaceDensityMatrices S) :
    compressSubspaceMatrix b ρ ∈ densityMatrices (Fin s) := by
  have hdens := mem_densityMatrices_iff.mp (mem_subspaceDensityMatrices_iff.mp hρ).1
  refine mem_densityMatrices_iff.mpr ⟨compressSubspaceMatrix_posSemidef b hdens.1, ?_⟩
  have h1 := liftSubspaceMatrix_trace b (compressSubspaceMatrix b ρ)
  rw [liftSubspaceMatrix_compressSubspaceMatrix_of_mem b hρ, hdens.2] at h1
  exact h1.symm

/-- `subspaceDensityMatrices S` is the image of `densityMatrices (Fin s)` under
`liftSubspaceMatrix b`. -/
theorem liftSubspaceMatrix_image_densityMatrices_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Submodule ℂ (EuclideanSpace ℂ ι)} {s : ℕ} (b : OrthonormalBasis (Fin s) ℂ S) :
    liftSubspaceMatrix b '' densityMatrices (Fin s) = subspaceDensityMatrices S := by
  ext ρ
  refine ⟨fun ⟨R, hR, h⟩ ↦ h ▸ liftSubspaceMatrix_mem_subspaceDensityMatrices b hR,
    fun hρ ↦ ⟨compressSubspaceMatrix b ρ, compressSubspaceMatrix_mem_densityMatrices b hρ,
      liftSubspaceMatrix_compressSubspaceMatrix_of_mem b hρ⟩⟩

theorem compressSubspaceMatrix_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Submodule ℂ (EuclideanSpace ℂ ι)} {s : ℕ} (b : OrthonormalBasis (Fin s) ℂ S)
    (M N : Matrix ι ι ℂ) :
    compressSubspaceMatrix b (M + N) =
      compressSubspaceMatrix b M + compressSubspaceMatrix b N := by
  ext i j; simp [compressSubspaceMatrix_apply, map_add, inner_add_right]

theorem compressSubspaceMatrix_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Submodule ℂ (EuclideanSpace ℂ ι)} {s : ℕ} (b : OrthonormalBasis (Fin s) ℂ S)
    (c : ℂ) (M : Matrix ι ι ℂ) :
    compressSubspaceMatrix b (c • M) = c • compressSubspaceMatrix b M := by
  ext i j; simp [compressSubspaceMatrix_apply, map_smul, inner_smul_right]

theorem compressSubspaceMatrix_sum_smul {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}
    {S : Submodule ℂ (EuclideanSpace ℂ ι)} {s : ℕ} (b : OrthonormalBasis (Fin s) ℂ S)
    (w : Fin t → ℝ) (B : Fin t → Matrix ι ι ℂ) :
    compressSubspaceMatrix b (∑ k, (w k : ℂ) • B k) =
      ∑ k, (w k : ℂ) • compressSubspaceMatrix b (B k) := by
  ext i j
  simp only [compressSubspaceMatrix_apply, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, inner_sum, inner_smul_right, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]

/-- `subspaceDensityMatrices S` equals the convex hull of `rankOneDensity` applied to unit
vectors in `S`. -/
theorem subspaceDensityMatrices_eq_convexHull_rankOneDensity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Submodule ℂ (EuclideanSpace ℂ ι)) :
    subspaceDensityMatrices S =
      convexHull ℝ (rankOneDensity '' {q : EuclideanSpace ℂ ι | q ∈ S ∧ ‖q‖ = 1}) := by
  apply Set.Subset.antisymm
  · intro ρ hρ
    obtain ⟨b, w, hw_nonneg, hw_sum, hρ_eq⟩ :=
      exists_orthonormalBasis_spectral_subspaceDensityMatrices hρ
    have hρ' : ρ = ∑ i, w i • rankOneDensity (b i : EuclideanSpace ℂ ι) := by
      rw [hρ_eq]; exact Finset.sum_congr rfl fun i _ ↦ IsScalarTower.algebraMap_smul ℂ (w i) _
    rw [hρ']
    exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hw_nonneg i) hw_sum fun i _ ↦
      subset_convexHull ℝ _ ⟨(b i : EuclideanSpace ℂ ι), ⟨(b i).2, b.norm_eq_one i⟩, rfl⟩
  · refine convexHull_min ?_ (convex_subspaceDensityMatrices S)
    rintro _ ⟨q, ⟨hqS, hq1⟩, rfl⟩
    exact rankOneDensity_mem_subspaceDensityMatrices hqS hq1

private lemma maxEigenvalue_smul_add_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℂ) {c : ℝ} (hc : 0 ≤ c) (d : ℝ) :
    maxEigenvalue (c • A + (d : ℂ) • (1 : Matrix ι ι ℂ)) = c * maxEigenvalue A + d := by
  have : Nonempty {v : EuclideanSpace ℂ ι // ‖v‖ = 1} :=
    ⟨⟨EuclideanSpace.single (Classical.arbitrary ι) (1 : ℂ), by simp⟩⟩
  have hterm (v : {v : EuclideanSpace ℂ ι // ‖v‖ = 1}) :
      (⟪v.1, (c • A + (d : ℂ) • (1 : Matrix ι ι ℂ)).toEuclideanLin v.1⟫_ℂ).re =
        c * (⟪v.1, A.toEuclideanLin v.1⟫_ℂ).re + d := by
    rw [← IsScalarTower.algebraMap_smul ℂ c A, map_add, map_smul, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, toLpLin_one,
      LinearMap.id_apply, inner_add_right, inner_smul_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, v.2]
    simp
  rw [maxEigenvalue_def]; simp_rw [hterm]
  refine le_antisymm (csSup_le (Set.range_nonempty _) fun _ ⟨v, hv⟩ ↦ hv ▸
      add_le_add (mul_le_mul_of_nonneg_left (le_maxEigenvalue_of_norm_eq_one A v.2) hc) le_rfl) ?_
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · have hle : maxEigenvalue A ≤
        (sSup (Set.range fun v : {v : EuclideanSpace ℂ ι // ‖v‖ = 1} ↦
          c * (⟪v.1, A.toEuclideanLin v.1⟫_ℂ).re + d) - d) / c := by
      rw [maxEigenvalue_def]
      refine csSup_le (Set.range_nonempty _) fun _ ⟨v, hv⟩ ↦ ?_
      rw [← hv, le_div_iff₀ hc_pos, le_sub_iff_add_le]
      have hbdd : BddAbove (Set.range fun w : {w : EuclideanSpace ℂ ι // ‖w‖ = 1} ↦
          c * (⟪w.1, A.toEuclideanLin w.1⟫_ℂ).re + d) :=
        ⟨c * maxEigenvalue A + d, fun _ ⟨w, hw⟩ ↦ hw ▸ add_le_add
          (mul_le_mul_of_nonneg_left (le_maxEigenvalue_of_norm_eq_one A w.2) hc_pos.le) le_rfl⟩
      have hsup := le_csSup hbdd ⟨v, rfl⟩
      linarith
    have hmul := mul_le_mul_of_nonneg_left hle hc_pos.le
    rw [mul_div_cancel₀ _ hc_pos.ne'] at hmul
    linarith

/-- Subdifferential of `maxEigenvalue` on `selfAdjoint (Matrix ι ι ℂ)`: the image of
`∂λ_max(A)` in `Matrix ι ι ℂ` equals `subspaceDensityMatrices (maxEigenspace A)`. -/
theorem subdifferential_maxEigenvalue_selfAdjoint_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (A : selfAdjoint (Matrix ι ι ℂ)) :
    Subtype.val '' TauCeti.subdifferential (hermitianTracePairing ι)
        (fun Y ↦ (maxEigenvalue (Y : Matrix ι ι ℂ) : EReal)) A =
      subspaceDensityMatrices (maxEigenspace (A : Matrix ι ι ℂ)) := by
  have hA : (A : Matrix ι ι ℂ).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr A.2
  ext V; constructor
  · rintro ⟨Vsa, hVmem, rfl⟩
    have hV_sub := (TauCeti.mem_subdifferential_coe_iff (hermitianTracePairing ι) _).mp hVmem
    have hV_herm : (Vsa : Matrix ι ι ℂ).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr Vsa.2
    have htr_re : ((Vsa : Matrix ι ι ℂ).trace).re = 1 := by
      have h1 := hV_sub (A + 1); have h2 := hV_sub (A - 1)
      have hp : hermitianTracePairing ι ((A + 1) - A) Vsa = ((Vsa : Matrix ι ι ℂ).trace).re := by
        simp [add_sub_cancel_left]
      have hm : hermitianTracePairing ι ((A - 1) - A) Vsa = -((Vsa : Matrix ι ι ℂ).trace).re := by
        simp [sub_sub_cancel_left]
      have hmax1 : maxEigenvalue ((A + 1 : selfAdjoint _) : Matrix ι ι ℂ) =
          maxEigenvalue (A : Matrix ι ι ℂ) + 1 := by
        simpa [AddSubgroup.coe_add, OneMemClass.coe_one] using
          maxEigenvalue_smul_add_smul_one (A : Matrix ι ι ℂ) zero_le_one 1
      have hmax2 : maxEigenvalue ((A - 1 : selfAdjoint _) : Matrix ι ι ℂ) =
          maxEigenvalue (A : Matrix ι ι ℂ) + (-1) := by
        simpa [sub_eq_add_neg, AddSubgroup.coe_add, NegMemClass.coe_neg, OneMemClass.coe_one,
          neg_smul] using maxEigenvalue_smul_add_smul_one (A : Matrix ι ι ℂ) zero_le_one (-1)
      rw [hp, hmax1] at h1; rw [hm, hmax2] at h2; linarith
    have htr_im : ((Vsa : Matrix ι ι ℂ).trace).im = 0 :=
      Complex.conj_eq_iff_im.mp (by rw [← Complex.star_def, ← trace_conjTranspose, hV_herm.eq])
    have hpsd : (Vsa : Matrix ι ι ℂ).PosSemidef := by
      refine PosSemidef.of_dotProduct_mulVec_nonneg hV_herm fun x ↦ ?_
      let u : EuclideanSpace ℂ ι := WithLp.toLp 2 x
      let Rsa : selfAdjoint (Matrix ι ι ℂ) :=
        ⟨rankOneDensity u, isHermitian_iff_isSelfAdjoint.mp (rankOneDensity_isHermitian u)⟩
      have hbound : maxEigenvalue ((A - Rsa : selfAdjoint _) : Matrix ι ι ℂ) ≤
          maxEigenvalue (A : Matrix ι ι ℂ) := by
        have : Nonempty {v : EuclideanSpace ℂ ι // ‖v‖ = 1} :=
          ⟨⟨EuclideanSpace.single (Classical.arbitrary ι) (1 : ℂ), by simp⟩⟩
        rw [maxEigenvalue_def]
        refine csSup_le (Set.range_nonempty _) ?_
        rintro _ ⟨⟨v, hv1⟩, rfl⟩
        have hlin : (⟪v, ((A - Rsa : selfAdjoint _) : Matrix ι ι ℂ).toEuclideanLin v⟫_ℂ).re =
            (⟪v, (A : Matrix ι ι ℂ).toEuclideanLin v⟫_ℂ).re - ‖⟪v, u⟫_ℂ‖ ^ 2 := by
          change (⟪v, ((A : Matrix ι ι ℂ) - rankOneDensity u).toEuclideanLin v⟫_ℂ).re = _
          rw [map_sub, LinearMap.sub_apply, inner_sub_right, toEuclideanLin_rankOneDensity,
            inner_smul_right, Complex.sub_re, ← inner_conj_symm v u, Complex.mul_conj,
            Complex.normSq_eq_norm_sq, Complex.ofReal_re, Complex.norm_conj]
        change (⟪v, ((A - Rsa : selfAdjoint _) : Matrix ι ι ℂ).toEuclideanLin v⟫_ℂ).re ≤
          maxEigenvalue (A : Matrix ι ι ℂ)
        rw [hlin]; linarith [le_maxEigenvalue_of_norm_eq_one (A : Matrix ι ι ℂ) hv1,
          sq_nonneg ‖⟪v, u⟫_ℂ‖]
      have hsub := hV_sub (A - Rsa)
      have hpair : hermitianTracePairing ι ((A - Rsa) - A) Vsa =
          -(⟪u, (Vsa : Matrix ι ι ℂ).toEuclideanLin u⟫_ℂ).re := by
        rw [sub_sub_cancel_left, map_neg, LinearMap.neg_apply, hermitianTracePairing_apply]
        change -((rankOneDensity u * (Vsa : Matrix ι ι ℂ)).trace).re = _
        rw [trace_rankOneDensity_mul]
      rw [hpair] at hsub
      have hdot : star x ⬝ᵥ (Vsa : Matrix ι ι ℂ) *ᵥ x =
          ⟪u, (Vsa : Matrix ι ι ℂ).toEuclideanLin u⟫_ℂ := by
        simp only [u, PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, Complex.star_def,
          dotProduct, Pi.star_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      have him : (⟪u, (Vsa : Matrix ι ι ℂ).toEuclideanLin u⟫_ℂ).im = 0 :=
        Complex.conj_eq_iff_im.mp
          (by simpa [inner_conj_symm] using isSymmetric_toEuclideanLin_iff.mpr hV_herm u u)
      have hnonneg : 0 ≤ (⟪u, (Vsa : Matrix ι ι ℂ).toEuclideanLin u⟫_ℂ).re := by linarith
      rw [hdot, RCLike.nonneg_iff]
      exact ⟨hnonneg, him⟩
    have hV_dens : (Vsa : Matrix ι ι ℂ) ∈ densityMatrices ι :=
      mem_densityMatrices_iff.mpr ⟨hpsd, Complex.ext htr_re htr_im⟩
    have hpairA : hermitianTracePairing ι A Vsa = maxEigenvalue (A : Matrix ι ι ℂ) := by
      have h0 := hV_sub 0; have h2 := hV_sub ((2 : ℝ) • A)
      have hp0 : hermitianTracePairing ι (0 - A) Vsa = -hermitianTracePairing ι A Vsa := by simp
      have hp2 : hermitianTracePairing ι ((2 : ℝ) • A - A) Vsa =
          hermitianTracePairing ι A Vsa := by rw [two_smul, add_sub_cancel_right]
      have hm0 : maxEigenvalue ((0 : selfAdjoint (Matrix ι ι ℂ)) : Matrix ι ι ℂ) = 0 := by
        change maxEigenvalue (0 : Matrix ι ι ℂ) = 0
        simpa using maxEigenvalue_smul_add_smul_one (A : Matrix ι ι ℂ) le_rfl 0
      have hm2 : maxEigenvalue (((2 : ℝ) • A : selfAdjoint _) : Matrix ι ι ℂ) =
          2 * maxEigenvalue (A : Matrix ι ι ℂ) := by
        simpa [selfAdjoint.val_smul] using
          maxEigenvalue_smul_add_smul_one (A : Matrix ι ι ℂ) zero_le_two 0
      rw [hp0, hm0] at h0; rw [hp2, hm2] at h2; linarith
    obtain ⟨b, w, hw_nonneg, hw_sum, hV_eq⟩ :=
      exists_orthonormalBasis_spectral_subspaceDensityMatrices
        (mem_subspaceDensityMatrices_iff.mpr ⟨hV_dens, le_top⟩)
    have hdiff_zero : ∑ i, w i * (maxEigenvalue (A : Matrix ι ι ℂ) -
        (⟪(b i : EuclideanSpace ℂ ι),
          (A : Matrix ι ι ℂ).toEuclideanLin (b i : EuclideanSpace ℂ ι)⟫_ℂ).re) = 0 := by
      have hsum_tr : hermitianTracePairing ι A Vsa = ∑ i, w i * (⟪(b i : EuclideanSpace ℂ ι),
          (A : Matrix ι ι ℂ).toEuclideanLin (b i : EuclideanSpace ℂ ι)⟫_ℂ).re := by
        rw [hermitianTracePairing_comm, hermitianTracePairing_apply]
        conv_lhs => rw [hV_eq, Finset.sum_mul, trace_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_mul_assoc, trace_smul, smul_eq_mul, ← Complex.real_smul, Complex.smul_re,
          smul_eq_mul, trace_rankOneDensity_mul]
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul, ← hsum_tr,
        hpairA, sub_self]
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (hw_nonneg i)
      (sub_nonneg.mpr (le_maxEigenvalue_of_norm_eq_one _ (b.norm_eq_one i)))).mp hdiff_zero
    refine mem_subspaceDensityMatrices_iff.mpr ⟨hV_dens, ?_⟩
    rintro _ ⟨x, rfl⟩
    rw [hV_eq, map_sum, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply, toEuclideanLin_rankOneDensity, smul_smul]
    rcases mul_eq_zero.mp (hterm_zero i (Finset.mem_univ i)) with hw0 | hray
    · simp [hw0]
    · exact Submodule.smul_mem _ _
        ((re_inner_eq_maxEigenvalue_iff_mem_maxEigenspace hA (b.norm_eq_one i)).mp (by linarith))
  · intro hV
    let Vsa : selfAdjoint (Matrix ι ι ℂ) :=
      ⟨V, isHermitian_iff_isSelfAdjoint.mp (mem_densityMatrices_iff.mp
        (mem_subspaceDensityMatrices_iff.mp hV).1).1.isHermitian⟩
    refine ⟨Vsa, (TauCeti.mem_subdifferential_coe_iff (hermitianTracePairing ι) _).mpr fun Y ↦ ?_,
      rfl⟩
    obtain ⟨b, w, hw_nonneg, hw_sum, hV_eq⟩ :=
      exists_orthonormalBasis_spectral_subspaceDensityMatrices hV
    have hpair (Z : selfAdjoint (Matrix ι ι ℂ)) : hermitianTracePairing ι Z Vsa =
        ∑ i, w i * (⟪(b i : EuclideanSpace ℂ ι),
          (Z : Matrix ι ι ℂ).toEuclideanLin (b i : EuclideanSpace ℂ ι)⟫_ℂ).re := by
      rw [hermitianTracePairing_comm, hermitianTracePairing_apply]
      change ((V * (Z : Matrix ι ι ℂ)).trace).re = _
      conv_lhs => rw [hV_eq, Finset.sum_mul, trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_mul_assoc, trace_smul, smul_eq_mul, ← Complex.real_smul, Complex.smul_re,
        smul_eq_mul, trace_rankOneDensity_mul]
    have hpairA : hermitianTracePairing ι A Vsa = maxEigenvalue (A : Matrix ι ι ℂ) := by
      rw [hpair A]
      have hi (i) : (⟪(b i : EuclideanSpace ℂ ι),
          (A : Matrix ι ι ℂ).toEuclideanLin (b i : EuclideanSpace ℂ ι)⟫_ℂ).re =
          maxEigenvalue (A : Matrix ι ι ℂ) :=
        (re_inner_eq_maxEigenvalue_iff_mem_maxEigenspace hA (b.norm_eq_one i)).mpr (b i).2
      simp_rw [hi]
      rw [← Finset.sum_mul, hw_sum, one_mul]
    have hpairY : hermitianTracePairing ι Y Vsa ≤ maxEigenvalue (Y : Matrix ι ι ℂ) := by
      rw [hpair Y]
      calc ∑ i, w i * (⟪(b i : EuclideanSpace ℂ ι),
              (Y : Matrix ι ι ℂ).toEuclideanLin (b i : EuclideanSpace ℂ ι)⟫_ℂ).re
          ≤ ∑ i, w i * maxEigenvalue (Y : Matrix ι ι ℂ) := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (le_maxEigenvalue_of_norm_eq_one _ (b.norm_eq_one i))
              (hw_nonneg i)
        _ = maxEigenvalue (Y : Matrix ι ι ℂ) := by rw [← Finset.sum_mul, hw_sum, one_mul]
    rw [map_sub, LinearMap.sub_apply, hpairA]; linarith

/-- Convex-hull rank-one characterization of `∂λ_max(A)` on `selfAdjoint (Matrix ι ι ℂ)`. -/
theorem subdifferential_maxEigenvalue_selfAdjoint_eq_convexHull {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (A : selfAdjoint (Matrix ι ι ℂ)) :
    Subtype.val '' TauCeti.subdifferential (hermitianTracePairing ι)
        (fun Y ↦ (maxEigenvalue (Y : Matrix ι ι ℂ) : EReal)) A =
      convexHull ℝ (rankOneDensity ''
        {q : EuclideanSpace ℂ ι | q ∈ maxEigenspace (A : Matrix ι ι ℂ) ∧ ‖q‖ = 1}) := by
  rw [subdifferential_maxEigenvalue_selfAdjoint_eq,
    subspaceDensityMatrices_eq_convexHull_rankOneDensity]

/-- Basis-matrix form of `∂λ_max(A)` on `selfAdjoint (Matrix ι ι ℂ)`: `V = Q_max R_s Q_max^*`
with `R_s ∈ densityMatrices (Fin s)`. -/
theorem subdifferential_maxEigenvalue_selfAdjoint_eq_image_basis {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (A : selfAdjoint (Matrix ι ι ℂ)) {s : ℕ}
    (b : OrthonormalBasis (Fin s) ℂ (maxEigenspace (A : Matrix ι ι ℂ))) (V : Matrix ι ι ℂ) :
    V ∈ Subtype.val '' TauCeti.subdifferential (hermitianTracePairing ι)
        (fun Y ↦ (maxEigenvalue (Y : Matrix ι ι ℂ) : EReal)) A ↔
      ∃ R ∈ densityMatrices (Fin s), V = liftSubspaceMatrix b R := by
  rw [subdifferential_maxEigenvalue_selfAdjoint_eq,
    ← liftSubspaceMatrix_image_densityMatrices_eq b]
  exact ⟨fun ⟨R, hR, hRV⟩ ↦ ⟨R, hR, hRV.symm⟩, fun ⟨R, hR, hRV⟩ ↦ ⟨R, hR, hRV.symm⟩⟩

end SubspaceLiftAndCompression

/-! ### 3. Directional Derivatives and $\partial(\lambda_{\max} \circ A)(x)$ -/

section DirectionalDerivativeAndAffineSubdiff

open scoped Matrix.Norms.L2Operator

/-- Variational density-matrix formula for the maximum eigenvalue of a Hermitian matrix:
`maxEigenvalue M` is the maximum of `((M * R).trace).re` over `R ∈ densityMatrices κ`. -/
theorem isGreatest_rayleigh_matrix {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {M : Matrix κ κ ℂ} (hM : M.IsHermitian) :
    IsGreatest {r : ℝ | ∃ R ∈ densityMatrices κ, r = ((M * R).trace).re} (maxEigenvalue M) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hM.eigenvalues
    let q : EuclideanSpace ℂ κ := hM.eigenvectorBasis i₀
    refine ⟨rankOneDensity q,
      rankOneDensity_mem_densityMatrices (hM.eigenvectorBasis.norm_eq_one i₀), ?_⟩
    rw [trace_mul_comm, re_trace_rankOneDensity_mul, hM.toEuclideanLin_eigenvectorBasis,
      inner_smul_right, hM.eigenvectorBasis.inner_eq_one i₀, mul_one,
      maxEigenvalue_eq_sup'_eigenvalues hM, hi₀]
    simp
  · rintro r ⟨R, hR, rfl⟩
    obtain ⟨b, w, hw_nonneg, hw_sum, hR_eq⟩ :=
      exists_orthonormalBasis_spectral_subspaceDensityMatrices
        (mem_subspaceDensityMatrices_iff.mpr ⟨hR, le_top⟩)
    rw [trace_mul_comm]; conv_lhs => rw [hR_eq, Finset.sum_mul, trace_sum, Complex.re_sum]
    calc ∑ i, (((w i : ℂ) • rankOneDensity (b i : EuclideanSpace ℂ κ) * M).trace).re
        = ∑ i, w i * (⟪(b i : EuclideanSpace ℂ κ),
            M.toEuclideanLin (b i : EuclideanSpace ℂ κ)⟫_ℂ).re := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_mul_assoc, trace_smul, smul_eq_mul, ← Complex.real_smul, Complex.smul_re,
            smul_eq_mul, trace_rankOneDensity_mul]
      _ ≤ ∑ i, w i * maxEigenvalue M := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (le_maxEigenvalue_of_norm_eq_one M (b.norm_eq_one i))
            (hw_nonneg i)
      _ = maxEigenvalue M := by rw [← Finset.sum_mul, hw_sum, one_mul]

/-- Rayleigh density-matrix identity:
`maxEigenvalue M = sSup {r : ℝ | ∃ R ∈ densityMatrices κ, r = ((M * R).trace).re}`. -/
theorem rayleigh_matrix_eq_maxEigenvalue {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {M : Matrix κ κ ℂ} (hM : M.IsHermitian) :
    maxEigenvalue M = sSup {r : ℝ | ∃ R ∈ densityMatrices κ, r = ((M * R).trace).re} :=
  (isGreatest_rayleigh_matrix hM).csSup_eq.symm

private lemma maxEigenvalue_compressSubspaceMatrix_eq_sSup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Submodule ℂ (EuclideanSpace ℂ ι)} {s : ℕ} (hs : 0 < s)
    (b : OrthonormalBasis (Fin s) ℂ S) (M : Matrix ι ι ℂ) :
    maxEigenvalue (compressSubspaceMatrix b M) =
      sSup {r : ℝ | ∃ q ∈ S, ‖q‖ = 1 ∧ r = (⟪q, M.toEuclideanLin q⟫_ℂ).re} := by
  have : Nonempty (Fin s) := Fin.pos_iff_nonempty.mp hs
  have hinner_eq (y : EuclideanSpace ℂ (Fin s)) :
      ⟪y, (compressSubspaceMatrix b M).toEuclideanLin y⟫_ℂ =
        ⟪(b.repr.symm y : EuclideanSpace ℂ ι),
          M.toEuclideanLin (b.repr.symm y : EuclideanSpace ℂ ι)⟫_ℂ := by
    have hrep := b.sum_repr (b.repr.symm y); simp only [b.repr.apply_symm_apply] at hrep
    have hq : (b.repr.symm y : EuclideanSpace ℂ ι) = ∑ j, y j • (b j : EuclideanSpace ℂ ι) := by
      simpa only [map_sum, map_smul, Submodule.coe_subtype, SetLike.val_smul]
        using congrArg S.subtype hrep.symm
    have hlhs : ⟪y, (compressSubspaceMatrix b M).toEuclideanLin y⟫_ℂ =
        ∑ i, ∑ j, ⟪(b i : EuclideanSpace ℂ ι), M.toEuclideanLin (b j : EuclideanSpace ℂ ι)⟫_ℂ *
          y.ofLp j * star (y.ofLp i) := by
      simp only [PiLp.inner_apply, toLpLin_apply, mulVec, dotProduct, compressSubspaceMatrix_apply,
        RCLike.inner_apply, Finset.sum_mul, RCLike.star_def]
    have hrhs : ⟪(b.repr.symm y : EuclideanSpace ℂ ι),
          M.toEuclideanLin (b.repr.symm y : EuclideanSpace ℂ ι)⟫_ℂ =
        ∑ i, ∑ j, ⟪(b i : EuclideanSpace ℂ ι), M.toEuclideanLin (b j : EuclideanSpace ℂ ι)⟫_ℂ *
          y.ofLp j * star (y.ofLp i) := by
      rw [hq, map_sum]
      simp_rw [map_smul]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_left, inner_smul_right, RCLike.star_def]
      ring
    exact hlhs.trans hrhs.symm
  rw [maxEigenvalue_def]; congr 1; ext r
  simp only [Set.mem_range, Set.mem_ofPred_eq, Subtype.exists]
  refine ⟨fun ⟨y, hy, h⟩ ↦ ⟨_, (b.repr.symm y).2,
      by change ‖b.repr.symm y‖ = 1; rwa [b.repr.symm.norm_map], by rw [← hinner_eq y, h]⟩,
    fun ⟨q, hqS, hq1, h⟩ ↦ ⟨b.repr ⟨q, hqS⟩,
      by rwa [b.repr.norm_map],
      by rw [hinner_eq]; simpa using h.symm⟩⟩

/-- Existence of a unit eigenvector in `maxEigenspace A` for a Hermitian matrix `A` on a
nonempty index type. -/
theorem exists_unit_mem_maxEigenspace {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : ∃ q ∈ maxEigenspace A, ‖q‖ = 1 := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hA.eigenvalues
  refine ⟨hA.eigenvectorBasis i₀, ?_, hA.eigenvectorBasis.norm_eq_one i₀⟩
  rw [mem_maxEigenspace_iff, hA.toEuclideanLin_eigenvectorBasis,
    maxEigenvalue_eq_sup'_eigenvalues hA, hi₀]
  rfl

private lemma maxEigenspace_ne_bot {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : maxEigenspace A ≠ ⊥ := by
  obtain ⟨q, hqS, hq1⟩ := exists_unit_mem_maxEigenspace hA
  intro hbot; rw [hbot, Submodule.mem_bot] at hqS; simp [hqS] at hq1

private lemma abs_re_inner_le_l2_opNorm_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (x y : EuclideanSpace ℂ ι) :
    |(⟪x, M.toEuclideanLin y⟫_ℂ).re| ≤ ‖M‖ * ‖x‖ * ‖y‖ :=
  calc |(⟪x, M.toEuclideanLin y⟫_ℂ).re| ≤ ‖⟪x, M.toEuclideanLin y⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖x‖ * ‖M.toEuclideanLin y‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖M‖ * ‖y‖) := by
        gcongr; rw [← l2_opNorm_toEuclideanCLM]
        exact (Matrix.toEuclideanCLM (𝕜 := ℂ) M).le_opNorm y
    _ = ‖M‖ * ‖x‖ * ‖y‖ := by ring

/-- `maxEigenvalue` is `1`-Lipschitz and hence continuous on `Matrix ι ι ℂ`. -/
theorem continuous_maxEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    Continuous (maxEigenvalue : Matrix ι ι ℂ → ℝ) := by
  have hsub (M N : Matrix ι ι ℂ) : maxEigenvalue M - maxEigenvalue N ≤ ‖M - N‖ := by
    have : Nonempty {v : EuclideanSpace ℂ ι // ‖v‖ = 1} :=
      ⟨⟨EuclideanSpace.single (Classical.arbitrary ι) (1 : ℂ), by simp⟩⟩
    have hle : maxEigenvalue M ≤ maxEigenvalue N + ‖M - N‖ := by
      rw [maxEigenvalue_def]; refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨⟨v, hv1⟩, rfl⟩
      have hsplit : (⟪v, M.toEuclideanLin v⟫_ℂ).re =
          (⟪v, N.toEuclideanLin v⟫_ℂ).re + (⟪v, (M - N).toEuclideanLin v⟫_ℂ).re := by
        conv_lhs => rw [show M = N + (M - N) by abel]
        rw [map_add, LinearMap.add_apply, inner_add_right, Complex.add_re]
      have hb2 := (abs_le.mp (abs_re_inner_le_l2_opNorm_mul (M - N) v v)).2
      rw [hv1, mul_one, mul_one] at hb2
      change (⟪v, M.toEuclideanLin v⟫_ℂ).re ≤ _
      linarith [le_maxEigenvalue_of_norm_eq_one N hv1]
    linarith
  refine LipschitzWith.continuous (K := 1) ?_
  rw [lipschitzWith_iff_dist_le_mul]; intro M N
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, abs_le]
  exact ⟨by have h := hsub N M; rw [← norm_neg (N - M), neg_sub] at h; linarith, hsub M N⟩

private lemma maxEigenvalue_add_smul_quadratic_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A H : Matrix ι ι ℂ} (hA : A.IsHermitian)
    {J : Finset ι} (hJdef : J = Finset.univ.filter fun i ↦ hA.eigenvalues i < maxEigenvalue A)
    (hJ : J.Nonempty) {μ : ℝ}
    (hS_bdd : ∀ q ∈ maxEigenspace A, ‖q‖ = 1 → (⟪q, H.toEuclideanLin q⟫_ℂ).re ≤ μ) :
    ∃ K : ℝ, ∀ s : ℝ, 0 < s →
      maxEigenvalue (A + s • H) ≤ maxEigenvalue A + s * μ + s ^ 2 * K := by
  let lam' : ℝ := J.sup' hJ hA.eigenvalues
  have hδ : 0 < maxEigenvalue A - lam' := sub_pos.mpr <|
    (Finset.sup'_lt_iff hJ).mpr fun i hi ↦ by
      have hi' : i ∈ Finset.univ.filter fun i ↦ hA.eigenvalues i < maxEigenvalue A :=
        hJdef ▸ hi
      exact (Finset.mem_filter.mp hi').2
  set δ := maxEigenvalue A - lam'; set C := |μ| + 3 * ‖H‖
  refine ⟨C ^ 2 / (4 * δ), fun s hs ↦ ?_⟩
  have : Nonempty {v : EuclideanSpace ℂ ι // ‖v‖ = 1} :=
    ⟨⟨EuclideanSpace.single (Classical.arbitrary ι) (1 : ℂ), by simp⟩⟩
  rw [maxEigenvalue_def]; refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨⟨v, hv1⟩, rfl⟩
  let c : ι → ℂ := fun i ↦ hA.eigenvectorBasis.repr v i
  let p : EuclideanSpace ℂ ι := ∑ i ∈ Jᶜ, c i • hA.eigenvectorBasis i
  let r : EuclideanSpace ℂ ι := ∑ i ∈ J, c i • hA.eigenvectorBasis i
  have hv_eq : v = p + r :=
    (hA.eigenvectorBasis.sum_repr v).symm.trans (Finset.sum_compl_add_sum J _).symm
  have hp_mem : p ∈ maxEigenspace A := Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ <| by
    rw [mem_maxEigenspace_iff, hA.toEuclideanLin_eigenvectorBasis]
    have hnot : ¬hA.eigenvalues i < maxEigenvalue A := by simpa [hJdef] using hi
    have hle : hA.eigenvalues i ≤ maxEigenvalue A :=
      maxEigenvalue_eq_sup'_eigenvalues hA ▸ Finset.le_sup' _ (Finset.mem_univ i)
    rw [le_antisymm hle (not_lt.mp hnot)]
    rfl
  have hnorm_sub (T : Finset ι) :
      ‖∑ i ∈ T, c i • hA.eigenvectorBasis i‖ ^ 2 = ∑ i ∈ T, ‖c i‖ ^ 2 := by
    have h1 := hA.eigenvectorBasis.orthonormal.inner_sum
      (fun i ↦ if i ∈ T then c i else 0) (fun i ↦ if i ∈ T then c i else 0) Finset.univ
    have hif : ∑ i ∈ T, c i • hA.eigenvectorBasis i =
        ∑ i, (if i ∈ T then c i else 0) • hA.eigenvectorBasis i := by
      simp [Finset.sum_ite_mem]
    rw [← hif] at h1
    have hflt : Finset.univ.filter (· ∈ T) = T := by ext; simp
    have hinner : ⟪∑ i ∈ T, c i • hA.eigenvectorBasis i,
        ∑ i ∈ T, c i • hA.eigenvectorBasis i⟫_ℂ = ∑ i ∈ T, (‖c i‖ ^ 2 : ℂ) := by
      rw [h1]; simp only [mul_ite, mul_zero, ← Finset.sum_filter, hflt]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [hi, RCLike.conj_mul]
    exact_mod_cast (by simpa [inner_self_eq_norm_sq_to_K] using hinner :
      (‖∑ i ∈ T, c i • hA.eigenvectorBasis i‖ ^ 2 : ℂ) = ∑ i ∈ T, (‖c i‖ ^ 2 : ℂ))
  have hp_norm := hnorm_sub Jᶜ; have hr_norm := hnorm_sub J
  have hsum_sq : ‖p‖ ^ 2 + ‖r‖ ^ 2 = 1 := by
    rw [hp_norm, hr_norm, Finset.sum_compl_add_sum]
    have h' : ∑ i, ‖c i‖ ^ 2 = ‖v‖ ^ 2 := by
      simpa [c, OrthonormalBasis.repr_apply_apply] using
        hA.eigenvectorBasis.sum_sq_norm_inner_right v
    rw [h', hv1, one_pow]
  have hp_le1 : ‖p‖ ≤ 1 := by nlinarith [norm_nonneg p, norm_nonneg r]
  have hr_le1 : ‖r‖ ≤ 1 := by nlinarith [norm_nonneg p, norm_nonneg r]
  have hAv : (⟪v, A.toEuclideanLin v⟫_ℂ).re ≤ maxEigenvalue A - δ * ‖r‖ ^ 2 := by
    have hinner_v : ⟪v, A.toEuclideanLin v⟫_ℂ = ∑ i, (hA.eigenvalues i : ℂ) * (‖c i‖ : ℂ) ^ 2 := by
      conv_lhs => rw [(hA.eigenvectorBasis.sum_repr v).symm]
      exact hA.inner_toEuclideanLin_sum_smul_eigenvectorBasis c
    have hre_v : (⟪v, A.toEuclideanLin v⟫_ℂ).re = ∑ i, hA.eigenvalues i * ‖c i‖ ^ 2 := by
      rw [hinner_v, Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hre_v, ← Finset.sum_compl_add_sum J (fun i ↦ hA.eigenvalues i * ‖c i‖ ^ 2)]
    have hJc : ∑ i ∈ Jᶜ, hA.eigenvalues i * ‖c i‖ ^ 2 = maxEigenvalue A * ‖p‖ ^ 2 := by
      rw [hp_norm, Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hnot : ¬hA.eigenvalues i < maxEigenvalue A := by simpa [hJdef] using hi
      have hle : hA.eigenvalues i ≤ maxEigenvalue A :=
        maxEigenvalue_eq_sup'_eigenvalues hA ▸ Finset.le_sup' _ (Finset.mem_univ i)
      rw [le_antisymm hle (not_lt.mp hnot)]
    have hJsum : ∑ i ∈ J, hA.eigenvalues i * ‖c i‖ ^ 2 ≤ lam' * ‖r‖ ^ 2 := by
      rw [hr_norm, Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi ↦
        mul_le_mul_of_nonneg_right (Finset.le_sup' _ hi) (sq_nonneg _)
    calc ∑ i ∈ Jᶜ, hA.eigenvalues i * ‖c i‖ ^ 2 + ∑ i ∈ J, hA.eigenvalues i * ‖c i‖ ^ 2
        ≤ maxEigenvalue A * (1 - ‖r‖ ^ 2) + lam' * ‖r‖ ^ 2 := by
          rw [hJc, show ‖p‖ ^ 2 = 1 - ‖r‖ ^ 2 by linarith]; linarith [hJsum]
      _ = maxEigenvalue A - δ * ‖r‖ ^ 2 := by dsimp only [δ]; ring
  have hpHp : (⟪p, H.toEuclideanLin p⟫_ℂ).re ≤ μ * (1 - ‖r‖ ^ 2) := by
    rw [show 1 - ‖r‖ ^ 2 = ‖p‖ ^ 2 by linarith]
    by_cases hp0 : p = 0
    · simp [hp0]
    · have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp0
      let q : EuclideanSpace ℂ ι := (‖p‖ : ℂ)⁻¹ • p
      have hq1 : ‖q‖ = 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hp_pos.le,
          inv_mul_cancel₀ hp_pos.ne']
      have hpq : p = (‖p‖ : ℂ) • q := by
        rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hp_pos.ne'), one_smul]
      have hre_p : (⟪p, H.toEuclideanLin p⟫_ℂ).re = ‖p‖ ^ 2 * (⟪q, H.toEuclideanLin q⟫_ℂ).re := by
        conv_lhs => rw [hpq]
        rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
          ← Complex.ofReal_mul, ← sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
      rw [hre_p]
      exact (mul_le_mul_of_nonneg_left (hS_bdd q (Submodule.smul_mem _ _ hp_mem) hq1)
        (sq_nonneg _)).trans_eq (mul_comm _ _)
  have hHv : (⟪v, H.toEuclideanLin v⟫_ℂ).re ≤ μ + C * ‖r‖ := by
    have hexp : (⟪v, H.toEuclideanLin v⟫_ℂ).re = (⟪p, H.toEuclideanLin p⟫_ℂ).re +
        (⟪p, H.toEuclideanLin r⟫_ℂ).re + (⟪r, H.toEuclideanLin p⟫_ℂ).re +
        (⟪r, H.toEuclideanLin r⟫_ℂ).re := by
      conv_lhs => rw [hv_eq]
      rw [map_add, inner_add_left, inner_add_right, inner_add_right]
      simp only [Complex.add_re]; ring
    have b1 := (abs_le.mp (abs_re_inner_le_l2_opNorm_mul H p r)).2
    have b2 := (abs_le.mp (abs_re_inner_le_l2_opNorm_mul H r p)).2
    have b3 := (abs_le.mp (abs_re_inner_le_l2_opNorm_mul H r r)).2
    have hpr : ‖H‖ * ‖p‖ * ‖r‖ ≤ ‖H‖ * ‖r‖ := by
      rw [mul_assoc, mul_comm ‖p‖ ‖r‖, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_left hp_le1 (mul_nonneg (norm_nonneg H) (norm_nonneg r))).trans_eq
        (mul_one _)
    have hrp : ‖H‖ * ‖r‖ * ‖p‖ ≤ ‖H‖ * ‖r‖ :=
      (mul_le_mul_of_nonneg_left hp_le1 (mul_nonneg (norm_nonneg H) (norm_nonneg r))).trans_eq
        (mul_one _)
    have hrr : ‖H‖ * ‖r‖ * ‖r‖ ≤ ‖H‖ * ‖r‖ :=
      (mul_le_mul_of_nonneg_left hr_le1 (mul_nonneg (norm_nonneg H) (norm_nonneg r))).trans_eq
        (mul_one _)
    have hmu : -(μ * ‖r‖ ^ 2) ≤ |μ| * ‖r‖ := by
      have hsq : ‖r‖ ^ 2 ≤ ‖r‖ := by nlinarith [norm_nonneg r]
      nlinarith [neg_abs_le μ, abs_nonneg μ, sq_nonneg ‖r‖]
    rw [hexp]; dsimp only [C]; linarith
  have hcomp : s * C * ‖r‖ - δ * ‖r‖ ^ 2 ≤ s ^ 2 * (C ^ 2 / (4 * δ)) := by
    have hsq : 0 ≤ (2 * δ * ‖r‖ - s * C) ^ 2 := sq_nonneg _
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]; linarith
  have htot : (⟪v, (A + s • H).toEuclideanLin v⟫_ℂ).re =
      (⟪v, A.toEuclideanLin v⟫_ℂ).re + s * (⟪v, H.toEuclideanLin v⟫_ℂ).re := by
    rw [← IsScalarTower.algebraMap_smul ℂ s H, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, inner_add_right, inner_smul_right, Complex.add_re]
    simp
  change (⟪v, (A + s • H).toEuclideanLin v⟫_ℂ).re ≤ _
  rw [htot]; nlinarith

/-- Right-sided directional derivative of `maxEigenvalue` at a Hermitian matrix `A` in a
Hermitian direction `H`. -/
theorem tendsto_maxEigenvalue_add_smul_slope {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A H : Matrix ι ι ℂ} (hA : A.IsHermitian) (_hH : H.IsHermitian) :
    Filter.Tendsto (fun s : ℝ ↦ (maxEigenvalue (A + s • H) - maxEigenvalue A) / s) (𝓝[>] 0)
      (𝓝 (sSup {r : ℝ | ∃ q ∈ maxEigenspace A, ‖q‖ = 1 ∧
        r = (⟪q, H.toEuclideanLin q⟫_ℂ).re})) := by
  let S_ray : Set ℝ := {r : ℝ | ∃ q ∈ maxEigenspace A, ‖q‖ = 1 ∧
    r = (⟪q, H.toEuclideanLin q⟫_ℂ).re}
  let μ : ℝ := sSup S_ray
  have hS_ne : S_ray.Nonempty := by
    obtain ⟨q, hqS, hq1⟩ := exists_unit_mem_maxEigenspace hA; exact ⟨_, q, hqS, hq1, rfl⟩
  have hS_bdd : BddAbove S_ray := ⟨‖H‖, fun _ ⟨q, _, hq1, hq⟩ ↦
    hq ▸ by simpa [hq1] using (abs_le.mp (abs_re_inner_le_l2_opNorm_mul H q q)).2⟩
  have hlower : ∀ s : ℝ, 0 < s → μ ≤ (maxEigenvalue (A + s • H) - maxEigenvalue A) / s := by
    intro s hs; refine csSup_le hS_ne ?_; rintro _ ⟨q, hqS, hq1, rfl⟩
    have hray : (⟪q, (A + s • H).toEuclideanLin q⟫_ℂ).re =
        maxEigenvalue A + s * (⟪q, H.toEuclideanLin q⟫_ℂ).re := by
      rw [← IsScalarTower.algebraMap_smul ℂ s H, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, mem_maxEigenspace_iff.mp hqS, inner_add_right, inner_smul_right,
        inner_smul_right, inner_self_eq_norm_sq_to_K, hq1]; simp
    have hle := le_maxEigenvalue_of_norm_eq_one (A + s • H) hq1
    rw [hray] at hle; exact (le_div_iff₀ hs).mpr (by linarith)
  let J : Finset ι := Finset.univ.filter fun i ↦ hA.eigenvalues i < maxEigenvalue A
  by_cases hJ : J.Nonempty
  · obtain ⟨K, hK⟩ := maxEigenvalue_add_smul_quadratic_bound hA rfl hJ
      fun q hqS hq1 ↦ le_csSup hS_bdd ⟨q, hqS, hq1, rfl⟩
    have hid : Filter.Tendsto (fun s : ℝ ↦ s) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        (continuous_id : Continuous (fun s : ℝ ↦ s)).continuousAt
    have hupp : Filter.Tendsto (fun s : ℝ ↦ μ + s * K) (𝓝[>] 0) (𝓝 μ) := by
      simpa using (tendsto_const_nhds (x := μ)).add (hid.mul (tendsto_const_nhds (x := K)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupp
      (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ hlower s hs)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ (div_le_iff₀ hs).mpr ?_)
    have hKs : maxEigenvalue (A + s • H) ≤ maxEigenvalue A + s * μ + s ^ 2 * K := hK s hs
    calc maxEigenvalue (A + s • H) - maxEigenvalue A
        ≤ s * μ + s ^ 2 * K := by linarith
      _ = (μ + s * K) * s := by ring
  · have hJ_empty : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hJ
    have htop : maxEigenspace A = ⊤ := by
      rw [eq_top_iff]; intro v _; rw [← hA.eigenvectorBasis.sum_repr v]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
      have hi_le := maxEigenvalue_eq_sup'_eigenvalues hA ▸ Finset.le_sup' _ (Finset.mem_univ i)
      have hi_not : ¬hA.eigenvalues i < maxEigenvalue A := fun hlt ↦
        Finset.notMem_empty i (hJ_empty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
      rw [mem_maxEigenspace_iff, hA.toEuclideanLin_eigenvectorBasis,
        le_antisymm hi_le (not_lt.mp hi_not)]
      rfl
    refine Filter.Tendsto.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ ?_)
      tendsto_const_nhds
    symm; refine le_antisymm ?_ (hlower s hs)
    have : Nonempty {v : EuclideanSpace ℂ ι // ‖v‖ = 1} :=
      ⟨⟨EuclideanSpace.single (Classical.arbitrary ι) (1 : ℂ), by simp⟩⟩
    rw [div_le_iff₀ hs, maxEigenvalue_def]
    have hcs : sSup (Set.range fun v : {v : EuclideanSpace ℂ ι // ‖v‖ = 1} ↦
        (⟪v.1, (A + s • H).toEuclideanLin v.1⟫_ℂ).re) ≤ maxEigenvalue A + μ * s := by
      refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨⟨v, hv1⟩, rfl⟩
      have hvS : v ∈ maxEigenspace A := htop ▸ trivial
      have htot : (⟪v, (A + s • H).toEuclideanLin v⟫_ℂ).re =
          maxEigenvalue A + s * (⟪v, H.toEuclideanLin v⟫_ℂ).re := by
        rw [← IsScalarTower.algebraMap_smul ℂ s H, map_add, map_smul, LinearMap.add_apply,
          LinearMap.smul_apply, mem_maxEigenspace_iff.mp hvS, inner_add_right, inner_smul_right,
          inner_smul_right, inner_self_eq_norm_sq_to_K, hv1]; simp
      have hvH : (⟪v, H.toEuclideanLin v⟫_ℂ).re ≤ μ := le_csSup hS_bdd ⟨v, hvS, hv1, rfl⟩
      change (⟪v, (A + s • H).toEuclideanLin v⟫_ℂ).re ≤ _
      rw [htot]; nlinarith [Set.mem_Ioi.mp hs]
    linarith

/-- Directional derivative formula for `x ↦ maxEigenvalue (affineMatrix A₀ B x)` in terms of
`compressSubspaceMatrix`. -/
theorem tendsto_maxEigenvalue_affineMatrix_slope {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {t : ℕ} {A₀ : Matrix ι ι ℂ} (hA₀ : A₀.IsHermitian)
    {B : Fin t → Matrix ι ι ℂ} (hB : ∀ k, (B k).IsHermitian) (x w : Fin t → ℝ) {s : ℕ}
    (b : OrthonormalBasis (Fin s) ℂ (maxEigenspace (affineMatrix A₀ B x))) :
    Filter.Tendsto (fun r : ℝ ↦
        (maxEigenvalue (affineMatrix A₀ B (x + r • w)) -
          maxEigenvalue (affineMatrix A₀ B x)) / r) (𝓝[>] 0)
      (𝓝 (maxEigenvalue (compressSubspaceMatrix b (∑ k, (w k : ℂ) • B k)))) := by
  have hAx := isHermitian_affineMatrix hA₀ hB x
  have hs_pos : 0 < s := by
    have : Nontrivial (maxEigenspace (affineMatrix A₀ B x)) :=
      Submodule.nontrivial_iff_ne_bot.mpr (maxEigenspace_ne_bot hAx)
    have hfin := Module.finrank_pos (R := ℂ) (M := maxEigenspace (affineMatrix A₀ B x))
    have hcard : Module.finrank ℂ (maxEigenspace (affineMatrix A₀ B x)) = s := by
      simpa [finrank_euclideanSpace, Fintype.card_fin] using b.repr.toLinearEquiv.finrank_eq
    omega
  rw [maxEigenvalue_compressSubspaceMatrix_eq_sSup hs_pos b]
  have heq : (fun r : ℝ ↦ (maxEigenvalue (affineMatrix A₀ B (x + r • w)) -
      maxEigenvalue (affineMatrix A₀ B x)) / r) =
      (fun r : ℝ ↦ (maxEigenvalue (affineMatrix A₀ B x +
        r • ∑ k, (w k : ℂ) • B k) - maxEigenvalue (affineMatrix A₀ B x)) / r) := by
    ext r; rw [affineMatrix_add_smul]
  rw [heq]
  exact tendsto_maxEigenvalue_add_smul_slope hAx (isHermitian_sum_ofReal_smul w hB)

/-- Subdifferential of `x ↦ maxEigenvalue (affineMatrix A₀ B x)` equals `subspaceMoment` of the
maximal eigenspace. -/
theorem subdifferential_maxEigenvalue_affineMatrix_eq_subspaceMoment {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {t : ℕ} {A₀ : Matrix ι ι ℂ} (hA₀ : A₀.IsHermitian)
    {B : Fin t → Matrix ι ι ℂ} (hB : ∀ k, (B k).IsHermitian) (x : Fin t → ℝ) :
    TauCeti.subdifferential (realDotPairing t)
        (fun y ↦ (maxEigenvalue (affineMatrix A₀ B y) : EReal)) x =
      subspaceMoment (maxEigenspace (affineMatrix A₀ B x)) B := by
  have hAx := isHermitian_affineMatrix hA₀ hB x
  let A_sa : selfAdjoint (Matrix ι ι ℂ) :=
    ⟨affineMatrix A₀ B x, isHermitian_iff_isSelfAdjoint.mp hAx⟩
  apply Set.Subset.antisymm
  · intro v hv; by_contra hv_not
    obtain ⟨ℓ, u, hK_lt, hv_gt⟩ := geometric_hahn_banach_closed_point
      (convex_subspaceMoment _ B) (isCompact_subspaceMoment _ B).isClosed hv_not
    let w := realDotDualEquiv t ℓ
    have hℓ_eq : ∀ z, ℓ z = realDotPairing t z w :=
      fun z ↦ (realDotPairing_realDotDualEquiv t ℓ z).symm
    let H : Matrix ι ι ℂ := ∑ k, (w k : ℂ) • B k
    have hsup_le : sSup {r : ℝ | ∃ q ∈ maxEigenspace (affineMatrix A₀ B x), ‖q‖ = 1 ∧
        r = (⟪q, H.toEuclideanLin q⟫_ℂ).re} ≤ u := by
      obtain ⟨q₀, hq₀S, hq₀1⟩ := exists_unit_mem_maxEigenspace hAx
      refine csSup_le ⟨_, q₀, hq₀S, hq₀1, rfl⟩ ?_
      rintro _ ⟨q, hqS, hq1, rfl⟩
      let a : Fin t → ℝ := fun k ↦ (⟪q, (B k).toEuclideanLin q⟫_ℂ).re
      have ha_mem : a ∈ subspaceMoment (maxEigenspace (affineMatrix A₀ B x)) B := by
        rw [subspaceMoment_eq_convexHull_inner]
        exact subset_convexHull ℝ _ ⟨q, hqS, hq1, fun _ ↦ rfl⟩
      have ha_val : (⟪q, H.toEuclideanLin q⟫_ℂ).re = ℓ a := by
        rw [hℓ_eq a]
        simp only [H, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, inner_sum,
          inner_smul_right, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, realDotPairing_apply, a]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      exact ha_val ▸ (hK_lt a ha_mem).le
    have hlim_ge : ℓ v ≤ sSup {r : ℝ | ∃ q ∈ maxEigenspace (affineMatrix A₀ B x), ‖q‖ = 1 ∧
        r = (⟪q, H.toEuclideanLin q⟫_ℂ).re} := by
      refine ge_of_tendsto (tendsto_maxEigenvalue_add_smul_slope hAx
        (isHermitian_sum_ofReal_smul w hB))
        (Filter.eventually_of_mem self_mem_nhdsWithin fun r hr ↦ ?_)
      have hsub := (TauCeti.mem_subdifferential_coe_iff (realDotPairing t) _).mp hv (x + r • w)
      rw [add_sub_cancel_left, map_smul, LinearMap.smul_apply, smul_eq_mul,
        realDotPairing_comm, ← hℓ_eq v, affineMatrix_add_smul] at hsub
      exact (le_div_iff₀ hr).mpr (by linarith)
    linarith
  · intro v hv; rw [subspaceMoment_eq_image_subspaceDensityMatrices] at hv
    obtain ⟨ρ, hρ, rfl⟩ := hv
    have hρ_sub : ρ ∈ Subtype.val '' TauCeti.subdifferential (hermitianTracePairing ι)
        (fun Y ↦ (maxEigenvalue (Y : Matrix ι ι ℂ) : EReal)) A_sa :=
      (subdifferential_maxEigenvalue_selfAdjoint_eq A_sa).symm ▸ hρ
    obtain ⟨Vsa, hVsa, hVeq⟩ := hρ_sub
    rw [TauCeti.mem_subdifferential_coe_iff]; intro y
    let Ysa : selfAdjoint (Matrix ι ι ℂ) :=
      ⟨affineMatrix A₀ B y, isHermitian_iff_isSelfAdjoint.mp (isHermitian_affineMatrix hA₀ hB y)⟩
    have hpair : hermitianTracePairing ι (Ysa - A_sa) Vsa =
        realDotPairing t (y - x) (coordProjMap B ρ) := by
      have hdiff : (Ysa : Matrix ι ι ℂ) - (A_sa : Matrix ι ι ℂ) =
          ∑ k, ((y k - x k : ℝ) : ℂ) • B k := by
        ext i j
        simp only [Ysa, A_sa, affineMatrix_def, Matrix.sub_apply, Matrix.add_apply,
          Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, add_sub_add_left_eq_sub,
          Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
      rw [hermitianTracePairing_apply, AddSubgroup.coe_sub, hdiff, hVeq, Finset.sum_mul,
        trace_sum, Complex.re_sum]
      simp only [realDotPairing_apply, Pi.sub_apply, coordProjMap_apply, smul_mul_assoc, trace_smul,
        smul_eq_mul, ← Complex.real_smul, Complex.smul_re]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [trace_mul_comm]
    change maxEigenvalue (A_sa : Matrix ι ι ℂ) + realDotPairing t (y - x) (coordProjMap B ρ) ≤
      maxEigenvalue (Ysa : Matrix ι ι ℂ)
    rw [← hpair]
    exact (TauCeti.mem_subdifferential_coe_iff (hermitianTracePairing ι) _).mp hVsa Ysa

/-- Chain-rule form of `∂(λ_max ∘ A)(x)` via `coordProjMap B` and `∂λ_max(A(x))`. -/
theorem subdifferential_maxEigenvalue_affineMatrix_eq_image_subdifferential {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {t : ℕ} {A₀ : Matrix ι ι ℂ} (hA₀ : A₀.IsHermitian)
    {B : Fin t → Matrix ι ι ℂ} (hB : ∀ k, (B k).IsHermitian) (x : Fin t → ℝ) :
    TauCeti.subdifferential (realDotPairing t)
        (fun y ↦ (maxEigenvalue (affineMatrix A₀ B y) : EReal)) x =
      coordProjMap B '' (Subtype.val '' TauCeti.subdifferential (hermitianTracePairing ι)
        (fun Y ↦ (maxEigenvalue (Y : Matrix ι ι ℂ) : EReal))
        ⟨affineMatrix A₀ B x,
          isHermitian_iff_isSelfAdjoint.mp (isHermitian_affineMatrix hA₀ hB x)⟩) := by
  rw [subdifferential_maxEigenvalue_affineMatrix_eq_subspaceMoment hA₀ hB,
    subdifferential_maxEigenvalue_selfAdjoint_eq,
    subspaceMoment_eq_image_subspaceDensityMatrices]

/-- Density-matrix image form of `∂(λ_max ∘ A)(x)`:
`∂(λ_max ∘ A)(x) = coordProjMap B '' subspaceDensityMatrices (maxEigenspace (A x))`. -/
theorem subdifferential_maxEigenvalue_affineMatrix_eq_image_subspaceDensityMatrices {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {t : ℕ} {A₀ : Matrix ι ι ℂ} (hA₀ : A₀.IsHermitian)
    {B : Fin t → Matrix ι ι ℂ} (hB : ∀ k, (B k).IsHermitian) (x : Fin t → ℝ) :
    TauCeti.subdifferential (realDotPairing t)
        (fun y ↦ (maxEigenvalue (affineMatrix A₀ B y) : EReal)) x =
      coordProjMap B '' subspaceDensityMatrices (maxEigenspace (affineMatrix A₀ B x)) := by
  rw [subdifferential_maxEigenvalue_affineMatrix_eq_subspaceMoment hA₀ hB,
    subspaceMoment_eq_image_subspaceDensityMatrices]

/-- Orthonormal-basis matrix form of `∂(λ_max ∘ A)(x)`:
`v ∈ ∂(λ_max ∘ A)(x)` iff `∃ R ∈ densityMatrices (Fin s), ∀ k, v k = Re(tr(R Q^* B_k Q))`. -/
theorem subdifferential_maxEigenvalue_affineMatrix_eq_image_basis {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {t : ℕ} {A₀ : Matrix ι ι ℂ} (hA₀ : A₀.IsHermitian)
    {B : Fin t → Matrix ι ι ℂ} (hB : ∀ k, (B k).IsHermitian) (x : Fin t → ℝ) {s : ℕ}
    (b : OrthonormalBasis (Fin s) ℂ (maxEigenspace (affineMatrix A₀ B x))) (v : Fin t → ℝ) :
    v ∈ TauCeti.subdifferential (realDotPairing t)
        (fun y ↦ (maxEigenvalue (affineMatrix A₀ B y) : EReal)) x ↔
      ∃ R ∈ densityMatrices (Fin s),
        ∀ k, v k = ((R * compressSubspaceMatrix b (B k)).trace).re := by
  rw [subdifferential_maxEigenvalue_affineMatrix_eq_image_subspaceDensityMatrices hA₀ hB,
    ← liftSubspaceMatrix_image_densityMatrices_eq b]
  simp only [Set.mem_image, exists_exists_and_eq_and]
  refine ⟨fun ⟨R, hR, hRv⟩ ↦ ⟨R, hR, fun k ↦ ?_⟩, fun ⟨R, hR, hRv⟩ ↦ ⟨R, hR, ?_⟩⟩
  · have hk := congrFun hRv k
    rw [coordProjMap_apply, trace_liftSubspaceMatrix_mul] at hk; exact hk.symm
  · ext k; rw [coordProjMap_apply, trace_liftSubspaceMatrix_mul, hRv k]

/-- Every subgradient of `λ_max ∘ A` belongs to `jointNumericalRangeDensity B`. -/
theorem subdifferential_maxEigenvalue_affineMatrix_subset_jointNumericalRange {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {t : ℕ} {A₀ : Matrix ι ι ℂ}
    (hA₀ : A₀.IsHermitian) {B : Fin t → Matrix ι ι ℂ} (hB : ∀ k, (B k).IsHermitian)
    (x : Fin t → ℝ) :
    TauCeti.subdifferential (realDotPairing t)
        (fun y ↦ (maxEigenvalue (affineMatrix A₀ B y) : EReal)) x ⊆
      jointNumericalRangeDensity B := by
  rw [subdifferential_maxEigenvalue_affineMatrix_eq_subspaceMoment hA₀ hB]
  exact subspaceMoment_subset_jointNumericalRangeDensity _ B

end DirectionalDerivativeAndAffineSubdiff

end Papers.arxiv_2604_16041

end
