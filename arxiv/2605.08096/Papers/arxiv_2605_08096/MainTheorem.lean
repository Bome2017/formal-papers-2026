module

/- Source paper attribution (adapted work):
   Adapted from Bojan Kuzma, Srdjan Stefanović (https://arxiv.org/abs/2605.08096); copyright (c)
   2026 the author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv_2605_08096/README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Bojan Kuzma and Srdjan Stefanović,
"Additive preservers of mutual strong Birkhoff-James orthogonality on finite-dimensional
C*-algebras", arXiv:2605.08096 (v1), https://arxiv.org/abs/2605.08096.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2605_08096/README.md.
-/

public import Papers.arxiv_2605_08096.Defs

import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Papers.arxiv_2605_08096.BlockCases
import Papers.arxiv_2605_08096.SingularityPreservers
import Papers.arxiv_2605_08096.SingularityReduction
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Classification of Additive Preservers of Mutual Strong Birkhoff--James Orthogonality

This module establishes the main classification theorem and strong Birkhoff--James corollary for
surjective additive preservers of mutual strong Birkhoff--James orthogonality on finite-dimensional
complex $C^*$-algebras (`arXiv:2605.08096v1`):

* **Basis and block conjugation**: for an orthonormal basis `b` of `EuclideanSpace ℂ (Fin m)`,
  conjugation of `toEuclideanLin X` by `conjBasisInvolution b` defines an isometric ring involution
  `conjMatrixByBasis b` ($X \mapsto J_b X J_b$), unitarily equivalent to entrywise complex
  conjugation via $W W^{\mathsf{T}}$, with blockwise counterpart `blockBasisDagger b J`.
* **Classification theorems**: characterization of non-isomorphism to $\mathbb{C}$ and
  $M_2(\mathbb{C})$, classification of surjective additive (mutual) strong Birkhoff--James
  preservers on block matrix algebras and finite-dimensional complex $C^*$-algebras (including
  invariance under the choice of Artin--Wedderburn $*$-isomorphism and orthonormal bases), and an
  explicit non-$\mathbb{C}$-linear multi-block witness on $\mathbb{C} \times M_2(\mathbb{C})$.

## Main declarations

* `conjMatrixByBasis`, `exists_unitary_conjMatrixByBasis_eq`,
  `l2_opNorm_conjMatrixByBasis`, `blockBasisDagger`,
  `exists_unitary_blockBasisDagger_eq_mul_blockDagger`: basis and block conjugation.
* `isEmpty_pi_matrix_starAlgEquiv_complex_iff`,
  `isEmpty_pi_matrix_starAlgEquiv_matrix_two_iff`: excluded algebra characterizations.
* `preservesMutualStrongBJ_iff_exists_smul_unitary_blockDagger_blockPerm`,
  `preservesStrongBJ_iff_preservesMutualStrongBJ_pi_matrix`,
  `preservesStrongBJ_iff_exists_smul_unitary_blockDagger_blockPerm`: block-matrix theorem.
* `IsStandardStrongBJPreserver`,
  `isStandardStrongBJPreserver_iff_of_starAlgEquiv`: intrinsic standard-form predicate.
* `preservesMutualStrongBJ_iff_isStandardStrongBJPreserver`,
  `preservesMutualStrongBJ_iff_exists_minimalIdeal_perm_smul_unitary`,
  `preservesStrongBJ_iff_preservesMutualStrongBJ`,
  `preservesStrongBJ_iff_isStandardStrongBJPreserver`: main classification theorem and
  corollary.
* `exists_nontrivial_preserver_prod_complex_matrixTwo`: multi-block witness on
  $\mathbb{C} \times M_2(\mathbb{C})$.

## Source correspondence

* Source: Bojan Kuzma and Srdjan Stefanović, `arXiv:2605.08096v1`.
* Section 1 ($X \mapsto J X J$ and $x \mapsto x^\dagger$): `conjMatrixByBasis`,
  `exists_unitary_conjMatrixByBasis_eq`, `blockBasisDagger`,
  `exists_unitary_blockBasisDagger_eq_mul_blockDagger`.
* Section 1, Theorem 1.2 and Section 3:
  `isEmpty_pi_matrix_starAlgEquiv_complex_iff`,
  `isEmpty_pi_matrix_starAlgEquiv_matrix_two_iff`,
  `preservesMutualStrongBJ_iff_exists_smul_unitary_blockDagger_blockPerm`,
  `IsStandardStrongBJPreserver`,
  `isStandardStrongBJPreserver_iff_of_starAlgEquiv`,
  `preservesMutualStrongBJ_iff_isStandardStrongBJPreserver`,
  `preservesMutualStrongBJ_iff_exists_minimalIdeal_perm_smul_unitary`,
  `exists_nontrivial_preserver_prod_complex_matrixTwo`.
* Section 1, Corollary after Theorem 1.2:
  `preservesStrongBJ_iff_preservesMutualStrongBJ_pi_matrix`,
  `preservesStrongBJ_iff_exists_smul_unitary_blockDagger_blockPerm`,
  `preservesStrongBJ_iff_preservesMutualStrongBJ`,
  `preservesStrongBJ_iff_isStandardStrongBJPreserver`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_08096

open CStarAlgebra Matrix

open scoped ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator

/-! ### Orthonormal-Basis Matrix Conjugation $X \mapsto J_b X J_b$ and `blockBasisDagger` -/

section ConjMatrixByBasis

private lemma toEuclideanLin_mul_apply {m : ℕ} (X Y : Matrix (Fin m) (Fin m) ℂ)
    (v : EuclideanSpace ℂ (Fin m)) :
    toEuclideanLin (X * Y) v = toEuclideanLin X (toEuclideanLin Y v) := by
  change toEuclideanCLM (n := Fin m) (𝕜 := ℂ) (X * Y) v =
    toEuclideanCLM (n := Fin m) (𝕜 := ℂ) X (toEuclideanCLM (n := Fin m) (𝕜 := ℂ) Y v)
  rw [map_mul]; rfl

/-- Given an orthonormal basis `b` of `EuclideanSpace ℂ (Fin m)`, `conjMatrixByBasis b` is the
involutive ring automorphism of `Matrix (Fin m) (Fin m) ℂ` sending `X` to the matrix representing
`v ↦ conjBasisInvolution b (toEuclideanLin X (conjBasisInvolution b v))` ($X \mapsto J_b X J_b$). -/
noncomputable def conjMatrixByBasis {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℂ (EuclideanSpace ℂ (Fin m))) :
    Matrix (Fin m) (Fin m) ℂ ≃+* Matrix (Fin m) (Fin m) ℂ where
  toFun X := toEuclideanLin.symm
    { toFun := fun v ↦ conjBasisInvolution b (toEuclideanLin X (conjBasisInvolution b v))
      map_add' := fun _ _ ↦ by simp only [map_add]
      map_smul' := fun _ _ ↦ by simp only [map_smulₛₗ, RingHom.id_apply, starRingEnd_self_apply] }
  invFun X := toEuclideanLin.symm
    { toFun := fun v ↦ conjBasisInvolution b (toEuclideanLin X (conjBasisInvolution b v))
      map_add' := fun _ _ ↦ by simp only [map_add]
      map_smul' := fun _ _ ↦ by simp only [map_smulₛₗ, RingHom.id_apply, starRingEnd_self_apply] }
  left_inv X := by apply toEuclideanLin.injective; ext1 v; simp
  right_inv X := by apply toEuclideanLin.injective; ext1 v; simp
  map_mul' X Y := by
    apply toEuclideanLin.injective; ext1 v
    rw [LinearEquiv.apply_symm_apply, toEuclideanLin_mul_apply,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]; simp
  map_add' X Y := by apply toEuclideanLin.injective; ext1 v; simp

/-- Definitional unfolding of `conjMatrixByBasis`. -/
theorem conjMatrixByBasis_def {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℂ (EuclideanSpace ℂ (Fin m))) (X : Matrix (Fin m) (Fin m) ℂ) :
    conjMatrixByBasis b X =
      toEuclideanLin.symm
        { toFun := fun v ↦ conjBasisInvolution b (toEuclideanLin X (conjBasisInvolution b v))
          map_add' := fun _ _ ↦ by simp only [map_add]
          map_smul' := fun _ _ ↦ by
            simp only [map_smulₛₗ, RingHom.id_apply, starRingEnd_self_apply] } := rfl

@[simp, grind =]
theorem toEuclideanLin_conjMatrixByBasis_apply {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℂ (EuclideanSpace ℂ (Fin m)))
    (X : Matrix (Fin m) (Fin m) ℂ) (v : EuclideanSpace ℂ (Fin m)) :
    toEuclideanLin (conjMatrixByBasis b X) v =
      conjBasisInvolution b (toEuclideanLin X (conjBasisInvolution b v)) := by
  rw [conjMatrixByBasis_def, LinearEquiv.apply_symm_apply]; rfl

@[simp] theorem conjMatrixByBasis_symm {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℂ (EuclideanSpace ℂ (Fin m))) :
    (conjMatrixByBasis b).symm = conjMatrixByBasis b := rfl

@[simp] theorem conjMatrixByBasis_conjMatrixByBasis {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℂ (EuclideanSpace ℂ (Fin m))) (X : Matrix (Fin m) (Fin m) ℂ) :
    conjMatrixByBasis b (conjMatrixByBasis b X) = X := (conjMatrixByBasis b).symm_apply_apply X

@[simp] theorem conjMatrixByBasis_basisFun {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ) :
    conjMatrixByBasis (EuclideanSpace.basisFun (Fin m) ℂ) X = X.map (starRingEnd ℂ) := by
  apply toEuclideanLin.injective; ext1 v
  rw [toEuclideanLin_conjMatrixByBasis_apply,
    conjBasisInvolution_toEuclideanLin_conjBasisInvolution]

private lemma conjBasisInvolution_repr_symm {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℂ (EuclideanSpace ℂ (Fin m))) (v : EuclideanSpace ℂ (Fin m)) :
    conjBasisInvolution b (b.repr.symm v) =
      b.repr.symm (conjBasisInvolution (EuclideanSpace.basisFun (Fin m) ℂ) v) := by
  have hb_basis : ∀ i : Fin m, b.repr.symm (EuclideanSpace.basisFun (Fin m) ℂ i) = b i := fun i ↦ by
    apply b.repr.injective; rw [LinearIsometryEquiv.apply_symm_apply]
    apply WithLp.ofLp_injective; ext j
    rw [b.repr_apply_apply, EuclideanSpace.basisFun_apply]
    simp [orthonormal_iff_ite.mp b.orthonormal, eq_comm]
  rw [conjBasisInvolution_apply, conjBasisInvolution_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, hb_basis i, ← b.repr.symm.inner_map_map (EuclideanSpace.basisFun (Fin m) ℂ i) v,
    hb_basis i]

private lemma mem_unitary_toEuclideanLin_symm_of_linearIsometryEquiv {m : ℕ}
    (U : EuclideanSpace ℂ (Fin m) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin m)) :
    let W : Matrix (Fin m) (Fin m) ℂ := toEuclideanLin.symm U.toLinearMap
    W ∈ unitary (Matrix (Fin m) (Fin m) ℂ) ∧
      ∀ x : EuclideanSpace ℂ (Fin m), toEuclideanLin (star W) x = U.symm x := by
  intro W
  have hW_apply : ∀ x, toEuclideanCLM (n := Fin m) (𝕜 := ℂ) W x = U x := fun x ↦ by
    change (toEuclideanLin (toEuclideanLin.symm U.toLinearMap)) x = U x
    rw [LinearEquiv.apply_symm_apply]; rfl
  have hadj : ContinuousLinearMap.adjoint (toEuclideanCLM (n := Fin m) (𝕜 := ℂ) W) ∘L
      toEuclideanCLM (n := Fin m) (𝕜 := ℂ) W = 1 :=
    (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mp fun x ↦ by rw [hW_apply x, U.norm_map]
  have hstar_mul : star W * W = 1 := by
    let φ := toEuclideanCLM (n := Fin m) (𝕜 := ℂ)
    apply EquivLike.injective φ; rw [map_mul, map_star, map_one]; exact hadj
  have hmul_star : W * star W = 1 := by
    rw [star_eq_conjTranspose] at hstar_mul ⊢; exact mul_eq_one_comm.mp hstar_mul
  refine ⟨Unitary.mem_iff.mpr ⟨hstar_mul, hmul_star⟩, fun x ↦ U.injective ?_⟩
  rw [U.apply_symm_apply, ← hW_apply]
  change toEuclideanLin W (toEuclideanLin (star W) x) = x
  rw [← toEuclideanLin_mul_apply, hmul_star]
  change toEuclideanCLM (n := Fin m) (𝕜 := ℂ) 1 x = x; rw [map_one, one_apply_eq_self]

private lemma mem_unitary_transpose {m : ℕ} {W : Matrix (Fin m) (Fin m) ℂ}
    (hW : W ∈ unitary (Matrix (Fin m) (Fin m) ℂ)) :
    Wᵀ ∈ unitary (Matrix (Fin m) (Fin m) ℂ) := by
  have h1 : Wᴴ * W = 1 := by simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hW
  have h2 : W * Wᴴ = 1 := by simpa [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hW
  have htr : Wᵀᴴ = Wᴴᵀ := (transpose_conjTranspose W).trans (conjTranspose_transpose W).symm
  rw [Unitary.mem_iff, star_eq_conjTranspose, htr]
  exact ⟨by rw [← transpose_mul, h2, transpose_one], by rw [← transpose_mul, h1, transpose_one]⟩

/-- For every orthonormal basis `b` of `EuclideanSpace ℂ (Fin m)`, there exists a unitary matrix
`S` such that `conjMatrixByBasis b X = S * X.map (starRingEnd ℂ) * star S` for all `X`. -/
theorem exists_unitary_conjMatrixByBasis_eq {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℂ (EuclideanSpace ℂ (Fin m))) :
    ∃ S : unitary (Matrix (Fin m) (Fin m) ℂ), ∀ X : Matrix (Fin m) (Fin m) ℂ,
      conjMatrixByBasis b X =
        (S : Matrix (Fin m) (Fin m) ℂ) * X.map (starRingEnd ℂ) *
          star (S : Matrix (Fin m) (Fin m) ℂ) := by
  let U : EuclideanSpace ℂ (Fin m) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin m) := b.repr.symm
  let W : Matrix (Fin m) (Fin m) ℂ := toEuclideanLin.symm U.toLinearMap
  obtain ⟨hW_unit, hW_star⟩ := mem_unitary_toEuclideanLin_symm_of_linearIsometryEquiv U
  have hW_apply : ∀ x : EuclideanSpace ℂ (Fin m), toEuclideanLin W x = U x := fun x ↦ by
    change (toEuclideanLin (toEuclideanLin.symm U.toLinearMap)) x = U x
    rw [LinearEquiv.apply_symm_apply]; rfl
  refine ⟨⟨W * Wᵀ, Submonoid.mul_mem _ hW_unit (mem_unitary_transpose hW_unit)⟩, fun X ↦ ?_⟩
  have hconj : conjMatrixByBasis b X = W * (star W * X * W).map (starRingEnd ℂ) * star W := by
    apply toEuclideanLin.injective; ext1 v
    rw [toEuclideanLin_conjMatrixByBasis_apply, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
      ← conjBasisInvolution_toEuclideanLin_conjBasisInvolution, hW_star, hW_apply]
    conv_lhs => rw [(U.apply_symm_apply v).symm]
    rw [conjBasisInvolution_repr_symm b (U.symm v)]
    set y := conjBasisInvolution (EuclideanSpace.basisFun (Fin m) ℂ) (U.symm v)
    have hinner_eq : toEuclideanLin X (U y) = U (toEuclideanLin (star W * X * W) y) := by
      rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, hW_apply, hW_star, U.apply_symm_apply]
    rw [hinner_eq, conjBasisInvolution_repr_symm b]
  have hmap_inner :
      (star W * X * W).map (starRingEnd ℂ) = Wᵀ * X.map (starRingEnd ℂ) * star Wᵀ := by
    ext i j; simp [Matrix.mul_apply, star_eq_conjTranspose]
  rw [hconj, hmap_inner]
  change W * (Wᵀ * X.map (starRingEnd ℂ) * star Wᵀ) * star W =
    (W * Wᵀ) * X.map (starRingEnd ℂ) * star (W * Wᵀ)
  rw [star_mul]; simp only [Matrix.mul_assoc]

@[simp]
theorem l2_opNorm_conjMatrixByBasis {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℂ (EuclideanSpace ℂ (Fin m))) (X : Matrix (Fin m) (Fin m) ℂ) :
    ‖conjMatrixByBasis b X‖ = ‖X‖ := by
  obtain ⟨S, hS⟩ := exists_unitary_conjMatrixByBasis_eq b
  rw [hS X, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    l2_opNorm_map_star]

/-- Orthonormal-basis matrix conjugation `conjMatrixByBasis b` is an $\ell^2$-operator norm
isometry. -/
theorem isometry_conjMatrixByBasis {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℂ (EuclideanSpace ℂ (Fin m))) :
    Isometry (conjMatrixByBasis b) :=
  AddMonoidHomClass.isometry_of_norm (conjMatrixByBasis b) (l2_opNorm_conjMatrixByBasis b)

/-- Given orthonormal bases `b i` on each block `i : Fin k` and `J : Set (Fin k)`,
`blockBasisDagger b J` acts as the identity on `i ∈ J` and as `conjMatrixByBasis (b i)` on
`i ∉ J`. -/
noncomputable def blockBasisDagger {k : ℕ} {n : Fin k → ℕ}
    (b : ∀ i : Fin k, OrthonormalBasis (Fin (n i)) ℂ (EuclideanSpace ℂ (Fin (n i))))
    (J : Set (Fin k)) :
    (∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ) ≃+*
      (∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ) := by
  classical exact
    { toFun := fun A i ↦ if i ∈ J then A i else conjMatrixByBasis (b i) (A i)
      invFun := fun A i ↦ if i ∈ J then A i else conjMatrixByBasis (b i) (A i)
      left_inv := fun A ↦ by funext i; by_cases hi : i ∈ J <;> simp [hi]
      right_inv := fun A ↦ by funext i; by_cases hi : i ∈ J <;> simp [hi]
      map_mul' := fun A B ↦ by funext i; by_cases hi : i ∈ J <;> simp [hi]
      map_add' := fun A B ↦ by funext i; by_cases hi : i ∈ J <;> simp [hi] }

@[simp] theorem blockBasisDagger_apply_of_mem {k : ℕ} {n : Fin k → ℕ}
    (b : ∀ i : Fin k, OrthonormalBasis (Fin (n i)) ℂ (EuclideanSpace ℂ (Fin (n i))))
    {J : Set (Fin k)} (A : ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ) {i : Fin k} (hi : i ∈ J) :
    blockBasisDagger b J A i = A i := by
  classical change (if i ∈ J then A i else conjMatrixByBasis (b i) (A i)) = A i; simp [hi]

@[simp] theorem blockBasisDagger_apply_of_notMem {k : ℕ} {n : Fin k → ℕ}
    (b : ∀ i : Fin k, OrthonormalBasis (Fin (n i)) ℂ (EuclideanSpace ℂ (Fin (n i))))
    {J : Set (Fin k)} (A : ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ) {i : Fin k} (hi : i ∉ J) :
    blockBasisDagger b J A i = conjMatrixByBasis (b i) (A i) := by
  classical change (if i ∈ J then A i else conjMatrixByBasis (b i) (A i)) = _; simp [hi]

/-- Definitional characterization of `blockBasisDagger`. -/
theorem blockBasisDagger_def {k : ℕ} {n : Fin k → ℕ}
    (b : ∀ i : Fin k, OrthonormalBasis (Fin (n i)) ℂ (EuclideanSpace ℂ (Fin (n i))))
    (J : Set (Fin k)) [DecidablePred (· ∈ J)]
    (A : ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ) (i : Fin k) :
    blockBasisDagger b J A i = if i ∈ J then A i else conjMatrixByBasis (b i) (A i) := by
  by_cases hi : i ∈ J <;> simp [hi]

@[simp] theorem blockBasisDagger_symm {k : ℕ} {n : Fin k → ℕ}
    (b : ∀ i : Fin k, OrthonormalBasis (Fin (n i)) ℂ (EuclideanSpace ℂ (Fin (n i))))
    (J : Set (Fin k)) : (blockBasisDagger b J).symm = blockBasisDagger b J := rfl

@[simp] theorem blockBasisDagger_blockBasisDagger {k : ℕ} {n : Fin k → ℕ}
    (b : ∀ i : Fin k, OrthonormalBasis (Fin (n i)) ℂ (EuclideanSpace ℂ (Fin (n i))))
    (J : Set (Fin k)) (A : ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ) :
    blockBasisDagger b J (blockBasisDagger b J A) = A := (blockBasisDagger b J).symm_apply_apply A

@[simp] theorem blockBasisDagger_basisFun_eq_blockDagger {k : ℕ} {n : Fin k → ℕ} (J : Set (Fin k)) :
    blockBasisDagger (fun i ↦ EuclideanSpace.basisFun (Fin (n i)) ℂ) J = blockDagger J := by
  ext A i r s; by_cases hi : i ∈ J <;> simp [hi]

/-- Blockwise basis conjugation `blockBasisDagger b J` is an isometry. -/
theorem isometry_blockBasisDagger {k : ℕ} {n : Fin k → ℕ}
    (b : ∀ i : Fin k, OrthonormalBasis (Fin (n i)) ℂ (EuclideanSpace ℂ (Fin (n i))))
    (J : Set (Fin k)) : Isometry (blockBasisDagger b J) := by
  refine AddMonoidHomClass.isometry_of_norm (blockBasisDagger b J) fun A ↦ ?_
  have hcoord : ∀ i : Fin k, ‖blockBasisDagger b J A i‖ = ‖A i‖ := fun i ↦ by
    by_cases hi : i ∈ J <;> simp [hi]
  refine le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg A)).mpr fun i ↦
      (hcoord i).le.trans (norm_le_pi_norm A i))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦
      (hcoord i).symm.le.trans (norm_le_pi_norm _ i))

/-- `blockBasisDagger b J` differs from `blockDagger J` by conjugation with a unitary element. -/
theorem exists_unitary_blockBasisDagger_eq_mul_blockDagger {k : ℕ} {n : Fin k → ℕ}
    (b : ∀ i : Fin k, OrthonormalBasis (Fin (n i)) ℂ (EuclideanSpace ℂ (Fin (n i))))
    (J : Set (Fin k)) :
    ∃ s : unitary (∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ), ∀ A,
      blockBasisDagger b J A = (s : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ) * blockDagger J A *
        star (s : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ) := by
  classical
  choose S hS using fun i : Fin k ↦ exists_unitary_conjMatrixByBasis_eq (b i)
  let s_val : ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ := fun i ↦ if i ∈ J then 1 else S i
  have hs_mem : s_val ∈ unitary (∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ) := by
    rw [Unitary.mem_iff]; refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩ <;> by_cases hi : i ∈ J
    · simp [s_val, hi]
    · simp [s_val, hi, Unitary.star_mul_self_of_mem (S i).2]
    · simp [s_val, hi]
    · simp [s_val, hi, Unitary.mul_star_self_of_mem (S i).2]
  refine ⟨⟨s_val, hs_mem⟩, fun A ↦ funext fun i ↦ ?_⟩
  change blockBasisDagger b J A i = s_val i * blockDagger J A i * star (s_val i)
  by_cases hi : i ∈ J
  · simp [s_val, hi]
  · simp only [blockBasisDagger_apply_of_notMem _ _ hi, blockDagger_apply_of_notMem _ hi,
      s_val, hi, ↓reduceIte]; exact hS i (A i)

end ConjMatrixByBasis

/-! ### Characterization of Excluded Low-Dimensional Algebras -/

section ExcludedAlgebras

/-- An Artin--Wedderburn matrix product `∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ` (`n i ≠ 0`)
fails to be $*$-isomorphic to `ℂ` if and only if `¬ (k = 1 ∧ ∀ i, n i = 1)`. -/
theorem isEmpty_pi_matrix_starAlgEquiv_complex_iff {k : ℕ} {n : Fin k → ℕ} [∀ i, NeZero (n i)] :
    IsEmpty ((∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ) ≃⋆ₐ[ℂ] ℂ) ↔
      ¬ (k = 1 ∧ ∀ i : Fin k, n i = 1) := by
  constructor
  · rintro hemp ⟨rfl, hn⟩
    have hn_eq : n = fun _ : Fin 1 ↦ 1 := funext hn
    subst hn_eq; exact hemp.false CStarAlgebra.piFinOneMatrixOneStarAlgEquiv
  · intro hnot
    refine ⟨fun e ↦ hnot ?_⟩
    have hdim' : ∑ i : Fin k, n i * n i = 1 := by
      simpa [Module.finrank_pi_fintype, Module.finrank_matrix, Module.finrank_self] using
        LinearEquiv.finrank_eq e.toAlgEquiv.toLinearEquiv
    have hpos : ∀ i : Fin k, 1 ≤ n i := fun i ↦ NeZero.pos (n i)
    have hsum_le : ∑ i : Fin k, n i ≤ 1 :=
      (Finset.sum_le_sum fun i _ ↦ Nat.le_mul_of_pos_right (n i) (hpos i)).trans_eq hdim'
    have hk_le : k ≤ 1 := by
      calc k = ∑ _ : Fin k, 1 := by simp
        _ ≤ ∑ i : Fin k, n i := Finset.sum_le_sum fun i _ ↦ hpos i
        _ ≤ 1 := hsum_le
    rcases eq_or_ne k 0 with rfl | hk_ne
    · simp at hdim'
    · have hk1 : k = 1 := by omega
      subst hk1; rw [Fin.sum_univ_one] at hsum_le
      have h0 : 1 ≤ n 0 := hpos 0
      exact ⟨rfl, fun i ↦ Fin.eq_zero i ▸ by omega⟩

private lemma eq_zero_or_one_of_central_idempotent_matrix_two
    {z : Matrix (Fin 2) (Fin 2) ℂ} (hidem : z * z = z)
    (hcent : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, z * X = X * z) : z = 0 ∨ z = 1 := by
  have h10 : z 1 0 = 0 := by
    simpa [Matrix.mul_apply, Matrix.single] using
      congrFun (congrFun (hcent (Matrix.single 0 0 1)) 1) 0
  have h01 : z 0 1 = 0 := by
    simpa [Matrix.mul_apply, Matrix.single] using
      (congrFun (congrFun (hcent (Matrix.single 0 0 1)) 0) 1).symm
  have hdiag : z 0 0 = z 1 1 := by
    simpa [Matrix.mul_apply, Matrix.single] using
      congrFun (congrFun (hcent (Matrix.single 0 1 1)) 0) 1
  have hscalar : z = z 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    Matrix.ext fun i j ↦ by
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · simp
      · rw [Fin.eq_zero j']; simpa using h01
      · rw [Fin.eq_zero i']; simpa using h10
      · rw [Fin.eq_zero i', Fin.eq_zero j']
        change z 1 1 = (z 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 1 1
        simp [hdiag]
  let c : ℂ := z 0 0
  have hc : z = c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := hscalar
  have hsq : c * (c - 1) = 0 := by
    have h : (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (c • 1) = c • 1 := by rw [← hc, hidem]
    rw [smul_mul_smul_comm, mul_one] at h
    have h00 : c * c = c := by simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
    linear_combination h00
  rcases mul_eq_zero.mp hsq with hc0 | hc1
  · exact Or.inl (by rw [hc, hc0, zero_smul])
  · exact Or.inr (by rw [hc, sub_eq_zero.mp hc1, one_smul])

/-- An Artin--Wedderburn matrix product `∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ` (`n i ≠ 0`)
fails to be $*$-isomorphic to `Matrix (Fin 2) (Fin 2) ℂ` iff `¬ (k = 1 ∧ ∀ i, n i = 2)`. -/
theorem isEmpty_pi_matrix_starAlgEquiv_matrix_two_iff {k : ℕ} {n : Fin k → ℕ} [∀ i, NeZero (n i)] :
    IsEmpty ((∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ) ≃⋆ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) ↔
      ¬ (k = 1 ∧ ∀ i : Fin k, n i = 2) := by
  constructor
  · rintro hemp ⟨rfl, hn⟩
    have hn_eq : n = fun _ : Fin 1 ↦ 2 := funext hn
    subst hn_eq; exact hemp.false (CStarAlgebra.piFinOneMatrixStarAlgEquiv 2)
  · intro hnot
    refine ⟨fun e ↦ hnot ?_⟩
    have hdim' : ∑ i : Fin k, n i * n i = 4 := by
      simpa [Module.finrank_pi_fintype, Module.finrank_matrix, Module.finrank_self] using
        LinearEquiv.finrank_eq e.toAlgEquiv.toLinearEquiv
    rcases eq_or_ne k 0 with rfl | hk0
    · simp at hdim'
    · rcases eq_or_ne k 1 with rfl | hk1
      · rw [Fin.sum_univ_one] at hdim'
        have hn0 : n 0 = 2 := by nlinarith
        exact ⟨rfl, fun i ↦ Fin.eq_zero i ▸ hn0⟩
      · exfalso
        let i₀ : Fin k := ⟨0, by omega⟩
        let i₁ : Fin k := ⟨1, by omega⟩
        have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
        let p : ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ := Pi.single i₀ 1
        have hp_idem : p * p = p := by
          funext i; by_cases hi : i = i₀
          · subst hi; simp [p]
          · simp [p, Pi.single_eq_of_ne hi]
        have hp_cent : ∀ y, p * y = y * p := fun y ↦ by
          funext i; by_cases hi : i = i₀
          · subst hi; simp [p]
          · simp [p, Pi.single_eq_of_ne hi]
        have hp_ne0 : p ≠ 0 := fun h0 ↦ by
          let r₀ : Fin (n i₀) := ⟨0, NeZero.pos (n i₀)⟩
          have h := congrFun (congrFun (congrFun h0 i₀) r₀) r₀; simp [p] at h
        have hp_ne1 : p ≠ 1 := fun h1 ↦ by
          let r₁ : Fin (n i₁) := ⟨0, NeZero.pos (n i₁)⟩
          have h := congrFun (congrFun (congrFun h1 i₁) r₁) r₁
          simp [p, Pi.single_eq_of_ne hi₀₁.symm] at h
        have hz_idem : e p * e p = e p := by rw [← map_mul, hp_idem]
        have hz_cent : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, e p * X = X * e p := fun X ↦ by
          conv_lhs => rw [← e.apply_symm_apply X]
          conv_rhs => rw [← e.apply_symm_apply X]
          rw [← map_mul, ← map_mul, hp_cent]
        rcases eq_zero_or_one_of_central_idempotent_matrix_two hz_idem hz_cent with hz0 | hz1
        · exact hp_ne0 (e.injective (hz0.trans (map_zero e).symm))
        · exact hp_ne1 (e.injective (hz1.trans (map_one e).symm))

end ExcludedAlgebras

/-! ### Block-Matrix Classification of (Mutual) Strong BJ Preservers -/

section BlockMatrixMainTheorem

private lemma isUnit_pos_real_smul {R : Type*} [Ring R] [Algebra ℝ R] {c : ℝ} (hc : 0 < c)
    {x : R} (hx : IsUnit x) : IsUnit (c • x) := by
  obtain ⟨u, rfl⟩ := hx
  exact ⟨⟨c • (u : R), c⁻¹ • (↑u⁻¹ : R),
    by rw [smul_mul_smul_comm, mul_inv_cancel₀ hc.ne', one_smul, Units.mul_inv],
    by rw [smul_mul_smul_comm, inv_mul_cancel₀ hc.ne', one_smul, Units.inv_mul]⟩, rfl⟩

private lemma preservesMutualStrongBJ_coord_of_pi {k : ℕ} {n : Fin k → ℕ}
    (Ψ : ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ →+ Matrix (Fin (n i)) (Fin (n i)) ℂ)
    (hΦ : PreservesMutualStrongBJ
      (fun (A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℂ) j ↦ Ψ j (A j))) (i : Fin k) :
    PreservesMutualStrongBJ (Ψ i) := by
  rw [preservesMutualStrongBJ_iff]; intro X Y hXY
  have hsingle : ∀ M : Matrix (Fin (n i)) (Fin (n i)) ℂ,
      (fun j ↦ Ψ j ((Pi.single i M : ∀ l, Matrix (Fin (n l)) (Fin (n l)) ℂ) j)) =
        Pi.single i (Ψ i M) := fun M ↦ by
    funext j; by_cases hji : j = i
    · subst hji; simp
    · simp [Pi.single_eq_of_ne hji]
  have hpi := (CStarAlgebra.isMutualStrongBirkhoffOrthogonal_piSingle_iff
    (A := fun l ↦ Matrix (Fin (n l)) (Fin (n l)) ℂ) i).mpr hXY
  have himg := preservesMutualStrongBJ_iff.mp hΦ hpi
  rwa [hsingle X, hsingle Y, CStarAlgebra.isMutualStrongBirkhoffOrthogonal_piSingle_iff] at himg

private lemma exists_unitary_mul_right_of_two_le {k : ℕ} {n : Fin k → ℕ}
    (Ψ : ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ →+ Matrix (Fin (n i)) (Fin (n i)) ℂ)
    (hΦ : PreservesMutualStrongBJ
      (fun (A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℂ) j ↦ Ψ j (A j)))
    (hΨ_std : ∀ i : Fin k, 2 ≤ n i →
      ∃ (σ : ℂ ≃+* ℂ) (P Q : Matrix (Fin (n i)) (Fin (n i)) ℂ), IsUnit P ∧ IsUnit Q ∧
        ((∀ M, Ψ i M = P * M.map σ * Q) ∨ (∀ M, Ψ i M = P * Mᵀ.map σ * Q)))
    {i : Fin k} (hi : 2 ≤ n i) :
    ∃ (U : unitary (Matrix (Fin (n i)) (Fin (n i)) ℂ))
      (R : Matrix (Fin (n i)) (Fin (n i)) ℂ) (lin : Bool),
      IsUnit R ∧ ∀ M, Ψ i M = (U : _) * (if lin then M else M.map (starRingEnd ℂ)) * R := by
  have hΨi_pres := preservesMutualStrongBJ_coord_of_pi Ψ hΦ i
  obtain ⟨σ, P, Q, hP, hQ, hcase⟩ := hΨ_std i hi
  have hstd : ∀ M, Ψ i M = P * M.map σ.toRingHom * Q := by
    rcases hcase with h1 | h2
    · exact h1
    · exfalso
      have hpres_tr : PreservesMutualStrongBJ
          (fun M : Matrix (Fin (n i)) (Fin (n i)) ℂ ↦ P * Mᵀ.map σ.toRingHom * Q) := by
        simpa [funext h2] using hΨi_pres
      exact not_preservesMutualStrongBJ_mul_transpose_map_mul hi σ.toRingHom hP hQ hpres_tr
  have hpres_std : PreservesMutualStrongBJ
      (fun M : Matrix (Fin (n i)) (Fin (n i)) ℂ ↦ P * M.map σ.toRingHom * Q) := by
    simpa [funext hstd] using hΨi_pres
  obtain ⟨hσ, c, U, hc_pos, hP_eq⟩ :=
    eq_id_or_starRingEnd_and_exists_smul_unitary_of_preservesMutualStrongBJ hi hP hQ hpres_std
  have hR_unit : IsUnit (c • Q) := isUnit_pos_real_smul hc_pos hQ
  rcases hσ with hσ_id | hσ_conj
  · refine ⟨U, c • Q, true, hR_unit, fun M ↦ ?_⟩
    rw [hstd M, hP_eq, hσ_id, RingHom.coe_id, Matrix.map_id, smul_mul_assoc, smul_mul_assoc,
      ← mul_smul_comm]; simp
  · refine ⟨U, c • Q, false, hR_unit, fun M ↦ ?_⟩
    rw [hstd M, hP_eq, hσ_conj, smul_mul_assoc, smul_mul_assoc, ← mul_smul_comm]; simp

private lemma nontrivial_matrix_of_pos {m : ℕ} (hm : 1 ≤ m) :
    Nontrivial (Matrix (Fin m) (Fin m) ℂ) :=
  let r₀ : Fin m := ⟨0, hm⟩
  ⟨⟨0, 1, fun h ↦ zero_ne_one (by simpa using congrFun (congrFun h r₀) r₀ : (0 : ℂ) = 1)⟩⟩

private lemma norm_smul_unitary_eq {m : ℕ} (hm : 1 ≤ m) {μ : ℝ} (hμ : 0 < μ)
    (V : unitary (Matrix (Fin m) (Fin m) ℂ)) :
    ‖μ • (V : Matrix (Fin m) (Fin m) ℂ)‖ = μ := by
  have := nontrivial_matrix_of_pos hm
  rw [norm_smul, Real.norm_of_nonneg hμ.le, CStarRing.norm_coe_unitary V, mul_one]

private def matrixFinOneComplexEquiv {m : ℕ} (hm : m = 1) : ℂ ≃⋆ₐ[ℂ] Matrix (Fin m) (Fin m) ℂ where
  toFun z := Matrix.of fun _ _ ↦ z
  invFun M := M ⟨0, hm ▸ Nat.zero_lt_one⟩ ⟨0, hm ▸ Nat.zero_lt_one⟩
  left_inv _ := rfl
  right_inv M := by
    ext r s; rw [show r = ⟨0, hm ▸ Nat.zero_lt_one⟩ from Fin.ext (by omega),
      show s = ⟨0, hm ▸ Nat.zero_lt_one⟩ from Fin.ext (by omega)]; rfl
  map_mul' z w := by
    ext r s; have huniv : (Finset.univ : Finset (Fin m)) = {⟨0, hm ▸ Nat.zero_lt_one⟩} := by
      ext t; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Fin.ext (by omega)
    simp [Matrix.mul_apply, huniv]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := by ext r s; simp

private def starAlgEquivProdFst {A₁ A₂ B : Type*} [Semiring A₁] [StarRing A₁] [Algebra ℂ A₁]
    [Semiring A₂] [StarRing A₂] [Algebra ℂ A₂] [Semiring B] [StarRing B] [Algebra ℂ B]
    (e : A₁ ≃⋆ₐ[ℂ] A₂) : (A₁ × B) ≃⋆ₐ[ℂ] (A₂ × B) where
  toFun p := (e p.1, p.2); invFun p := (e.symm p.1, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_mul' p q := by ext <;> simp
  map_add' p q := by ext <;> simp
  map_smul' c p := by ext <;> simp
  map_star' p := Prod.ext (map_star e p.1) rfl

private def piUnitaryOfCoord {k : ℕ} {n : Fin k → ℕ}
    (U : ∀ i : Fin k, unitary (Matrix (Fin (n i)) (Fin (n i)) ℂ)) :
    unitary (∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ) :=
  ⟨fun i ↦ U i, Unitary.mem_iff.mpr ⟨funext fun i ↦ Unitary.star_mul_self_of_mem (U i).2,
    funext fun i ↦ Unitary.mul_star_self_of_mem (U i).2⟩⟩

private lemma preservesMutualStrongBJ_prod_of_coord {k : ℕ} {n : Fin k → ℕ}
    (Θ : ∀ l : Fin k, Matrix (Fin (n l)) (Fin (n l)) ℂ →+ Matrix (Fin (n l)) (Fin (n l)) ℂ)
    (hΘ : PreservesMutualStrongBJ (fun A l ↦ Θ l (A l))) {i j : Fin k} (hij : i ≠ j) :
    PreservesMutualStrongBJ
      (fun p : Matrix _ _ ℂ × Matrix _ _ ℂ ↦ (Θ i p.1, Θ j p.2)) := by
  rw [preservesMutualStrongBJ_iff]; rintro ⟨X₁, Y₁⟩ ⟨X₂, Y₂⟩ hpq
  have hsum : ∀ X : Matrix (Fin (n i)) (Fin (n i)) ℂ, ∀ Y : Matrix (Fin (n j)) (Fin (n j)) ℂ,
      (fun l ↦ Θ l ((Pi.single i X + Pi.single j Y : ∀ m, Matrix (Fin (n m)) (Fin (n m)) ℂ) l)) =
        Pi.single i (Θ i X) + Pi.single j (Θ j Y) := fun X Y ↦ by
    funext l; by_cases hli : l = i
    · subst hli; simp [Pi.single_eq_of_ne hij]
    · by_cases hlj : l = j
      · subst hlj; simp [Pi.single_eq_of_ne hij.symm]
      · simp [Pi.single_eq_of_ne hli, Pi.single_eq_of_ne hlj]
  have hpi := (CStarAlgebra.isMutualStrongBirkhoffOrthogonal_piSingle_add_piSingle_iff
    (A := fun l ↦ Matrix (Fin (n l)) (Fin (n l)) ℂ) hij).mpr hpq
  have himg := preservesMutualStrongBJ_iff.mp hΘ hpi
  rwa [hsum X₁ Y₁, hsum X₂ Y₂,
    CStarAlgebra.isMutualStrongBirkhoffOrthogonal_piSingle_add_piSingle_iff hij] at himg

private lemma coord_form_of_fin_one_pair {m₁ m₂ : ℕ} (hm₁ : m₁ = 1) (hm₂ : 2 ≤ m₂)
    {θ₁ : Matrix (Fin m₁) (Fin m₁) ℂ →+ Matrix (Fin m₁) (Fin m₁) ℂ}
    {R₂ : Matrix (Fin m₂) (Fin m₂) ℂ} (hR₂ : IsUnit R₂)
    (hprod : PreservesMutualStrongBJ
      (fun p : Matrix (Fin m₁) (Fin m₁) ℂ × Matrix (Fin m₂) (Fin m₂) ℂ ↦ (θ₁ p.1, p.2 * R₂))) :
    (∃ (μ : ℝ) (V₂ : unitary (Matrix (Fin m₂) (Fin m₂) ℂ)), 0 < μ ∧ R₂ = μ • (V₂ : _)) ∧
      ∃ (U₁ : unitary (Matrix (Fin m₁) (Fin m₁) ℂ)) (c₁ : Bool),
        ∀ M, θ₁ M = ‖R₂‖ • ((U₁ : _) * (if c₁ then M else M.map (starRingEnd ℂ)) * (1 : _)) := by
  have := nontrivial_matrix_of_pos (by omega : 1 ≤ m₂)
  let e₁ := matrixFinOneComplexEquiv hm₁
  let φ₁ : ℂ →+ ℂ := e₁.symm.toAddMonoidHom.comp (θ₁.comp e₁.toAddMonoidHom)
  let eProd := starAlgEquivProdFst (B := Matrix (Fin m₂) (Fin m₂) ℂ) e₁
  have hprod' : PreservesMutualStrongBJ
      (fun p : ℂ × Matrix (Fin m₂) (Fin m₂) ℂ ↦ (φ₁ p.1, p.2 * R₂)) := by
    convert (preservesMutualStrongBJ_starAlgEquiv_conj_iff eProd).mpr hprod using 1
    ext ⟨z, Y⟩ : 1; exact Prod.ext rfl (by simp [eProd, starAlgEquivProdFst])
  obtain ⟨hR₂_unit, hφ_form, hnorm_φ⟩ :=
    exists_smul_unitary_and_apply_eq_of_preservesMutualStrongBJ_prod_complex_matrix hm₂ hR₂ hprod'
  refine ⟨hR₂_unit, ?_⟩
  let γ : ℝ := ‖R₂‖
  have hγ_pos : 0 < γ := norm_pos_iff.mpr hR₂.ne_zero
  let w : ℂ := (γ⁻¹ : ℝ) • φ₁ 1
  have hw_norm : ‖w‖ = 1 := by
    change ‖(γ⁻¹ : ℝ) • φ₁ 1‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hγ_pos.le), ← hnorm_φ,
      inv_mul_cancel₀ hγ_pos.ne']
  have hw_unit_c : star w * w = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw_norm,
      one_pow, Complex.ofReal_one]
  let U_mat : Matrix (Fin m₁) (Fin m₁) ℂ := w • 1
  have hU_mem : U_mat ∈ unitary (Matrix (Fin m₁) (Fin m₁) ℂ) := by
    rw [Unitary.mem_iff]; refine ⟨?_, ?_⟩ <;> dsimp [U_mat]
    · rw [star_smul, star_one, smul_mul_smul_comm, mul_one, hw_unit_c, one_smul]
    · rw [star_smul, star_one, smul_mul_smul_comm, mul_one, mul_comm, hw_unit_c, one_smul]
  have hγw : γ • w = φ₁ 1 := by
    change γ • (γ⁻¹ : ℝ) • φ₁ 1 = φ₁ 1; rw [smul_smul, mul_inv_cancel₀ hγ_pos.ne', one_smul]
  have he₁_one : ∀ c : ℂ, e₁ c = c • (1 : Matrix (Fin m₁) (Fin m₁) ℂ) := fun c ↦ by
    ext r s; have hr : r = s := Fin.ext (by omega); subst hr
    change c = (c • (1 : Matrix (Fin m₁) (Fin m₁) ℂ)) r r; simp
  have hM_eq : ∀ M, θ₁ M = e₁ (φ₁ (e₁.symm M)) := fun M ↦ by
    change θ₁ M = e₁ (e₁.symm (θ₁ (e₁ (e₁.symm M)))); rw [e₁.apply_symm_apply, e₁.apply_symm_apply]
  have hscale : ∀ N : Matrix (Fin m₁) (Fin m₁) ℂ,
      (φ₁ 1 • (1 : Matrix (Fin m₁) (Fin m₁) ℂ)) * N = γ • (U_mat * N * 1) := fun N ↦ by
    rw [mul_one, ← smul_mul_assoc]
    exact congrArg (· * N) (hγw ▸ smul_assoc γ w (1 : Matrix (Fin m₁) (Fin m₁) ℂ))
  rcases hφ_form with hlin | hconj_φ
  · refine ⟨⟨U_mat, hU_mem⟩, true, fun M ↦ ?_⟩
    rw [hM_eq M, hlin (e₁.symm M), map_mul, e₁.apply_symm_apply, he₁_one (φ₁ 1)]; exact hscale M
  · refine ⟨⟨U_mat, hU_mem⟩, false, fun M ↦ ?_⟩
    have he₁_star : e₁ (star (e₁.symm M)) = M.map (starRingEnd ℂ) := by
      conv_rhs => rw [← e₁.apply_symm_apply M]
      ext r s; rfl
    rw [hM_eq M, hconj_φ (e₁.symm M), map_mul, he₁_star, he₁_one (φ₁ 1)]
    exact hscale (M.map (starRingEnd ℂ))

private lemma exists_coord_form_of_two_le_k_and_exists_two_le {k : ℕ} {n : Fin k → ℕ}
    [∀ i, NeZero (n i)] (hk2 : 2 ≤ k) {j₀ : Fin k} (hj₀ : 2 ≤ n j₀)
    (Θ : ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ →+ Matrix (Fin (n i)) (Fin (n i)) ℂ)
    (hΘ_pres : PreservesMutualStrongBJ (fun A i ↦ Θ i (A i)))
    (R : ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ)
    (hR_unit : ∀ i : Fin k, 2 ≤ n i → IsUnit (R i))
    (hΘ_big : ∀ (i : Fin k), 2 ≤ n i → ∀ M, Θ i M = M * R i) :
    0 < ‖R j₀‖ ∧ ∃ (u' v' : unitary (∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ)) (J' : Set (Fin k)),
      (∀ i : Fin k, 2 ≤ n i → i ∈ J') ∧
      ∀ A, (fun i ↦ Θ i (A i)) = ‖R j₀‖ • ((u' : _) * blockDagger J' A * (v' : _)) := by
  classical
  have := nontrivial_matrix_of_pos (by omega : 1 ≤ n j₀)
  let γ : ℝ := ‖R j₀‖
  have hγ_pos : 0 < γ := norm_pos_iff.mpr (hR_unit j₀ hj₀).ne_zero
  have hex_i₁ : ∃ i₁ : Fin k, i₁ ≠ j₀ := by
    let a₀ : Fin k := ⟨0, by omega⟩; let a₁ : Fin k := ⟨1, by omega⟩
    exact if ha : a₀ = j₀
      then ⟨a₁, fun h ↦ by simpa [a₀, a₁] using congrArg Fin.val (ha.trans h.symm)⟩ else ⟨a₀, ha⟩
  have hRj₀ : ∃ (μ₀ : ℝ) (V₀ : unitary (Matrix (Fin (n j₀)) (Fin (n j₀)) ℂ)),
      0 < μ₀ ∧ R j₀ = μ₀ • (V₀ : _) := by
    obtain ⟨i₁, hi₁⟩ := hex_i₁
    have hprod := preservesMutualStrongBJ_prod_of_coord Θ hΘ_pres hi₁
    by_cases hn1 : 2 ≤ n i₁
    · have hprod' : PreservesMutualStrongBJ
          (fun p : Matrix _ _ ℂ × Matrix _ _ ℂ ↦ (p.1 * R i₁, p.2 * R j₀)) := by
        convert hprod using 1; ext ⟨X, Y⟩ : 1; simp [hΘ_big i₁ hn1 X, hΘ_big j₀ hj₀ Y]
      exact (exists_smul_unitary_and_norm_eq_of_preservesMutualStrongBJ_prod_matrix
        hn1 hj₀ (hR_unit i₁ hn1) (hR_unit j₀ hj₀) hprod').2.1
    · have hn1_eq : n i₁ = 1 := by have := NeZero.pos (n i₁); omega
      have hprod' : PreservesMutualStrongBJ
          (fun p : Matrix _ _ ℂ × Matrix _ _ ℂ ↦ (Θ i₁ p.1, p.2 * R j₀)) := by
        convert hprod using 1; ext ⟨X, Y⟩ : 1; simp [hΘ_big j₀ hj₀ Y]
      exact (coord_form_of_fin_one_pair hn1_eq hj₀ (hR_unit j₀ hj₀) hprod').1
  have hcoord : ∀ i : Fin k,
      ∃ (Ui Vi : unitary (Matrix (Fin (n i)) (Fin (n i)) ℂ)) (ci : Bool), (2 ≤ n i → ci = true) ∧
        ∀ M, Θ i M = γ • ((Ui : _) * (if ci then M else M.map (starRingEnd ℂ)) * (Vi : _)) := by
    intro i; by_cases hi2 : 2 ≤ n i
    · have hRi_form : ∃ (μ : ℝ) (Vi : unitary (Matrix (Fin (n i)) (Fin (n i)) ℂ)),
          0 < μ ∧ R i = μ • (Vi : _) ∧ ‖R i‖ = γ := by
        by_cases hij₀ : i = j₀
        · subst hij₀; obtain ⟨μ₀, V₀, hμ₀, hR₀⟩ := hRj₀; exact ⟨μ₀, V₀, hμ₀, hR₀, rfl⟩
        · have hprod' : PreservesMutualStrongBJ
              (fun p : Matrix _ _ ℂ × Matrix _ _ ℂ ↦ (p.1 * R i, p.2 * R j₀)) := by
            convert preservesMutualStrongBJ_prod_of_coord Θ hΘ_pres hij₀ using 1
            ext ⟨X, Y⟩ : 1; simp [hΘ_big i hi2 X, hΘ_big j₀ hj₀ Y]
          obtain ⟨⟨μ, Vi, hμ, hRi⟩, _, hnorm⟩ :=
            exists_smul_unitary_and_norm_eq_of_preservesMutualStrongBJ_prod_matrix
              hi2 hj₀ (hR_unit i hi2) (hR_unit j₀ hj₀) hprod'
          exact ⟨μ, Vi, hμ, hRi, hnorm⟩
      obtain ⟨μ, Vi, hμ, hRi, hnorm_eq⟩ := hRi_form
      have hμ_eq : μ = γ := by
        have h1 := norm_smul_unitary_eq (by omega) hμ Vi
        rw [← hRi, hnorm_eq] at h1; exact h1.symm
      subst hμ_eq; refine ⟨1, Vi, true, fun _ ↦ rfl, fun M ↦ ?_⟩
      rw [hΘ_big i hi2 M, hRi, mul_smul_comm]; simp
    · have hi1 : n i = 1 := by have := NeZero.pos (n i); omega
      have hij₀ : i ≠ j₀ := fun h ↦ by subst h; omega
      have hprod' : PreservesMutualStrongBJ
          (fun p : Matrix _ _ ℂ × Matrix _ _ ℂ ↦ (Θ i p.1, p.2 * R j₀)) := by
        convert preservesMutualStrongBJ_prod_of_coord Θ hΘ_pres hij₀ using 1
        ext ⟨X, Y⟩ : 1; simp [hΘ_big j₀ hj₀ Y]
      obtain ⟨_, U₁, c₁, hU₁⟩ := coord_form_of_fin_one_pair hi1 hj₀ (hR_unit j₀ hj₀) hprod'
      exact ⟨U₁, 1, c₁, fun h ↦ absurd h hi2, hU₁⟩
  choose U' V' c' hc'_big hΘ_eq using hcoord
  let J' : Set (Fin k) := {i : Fin k | c' i = true}
  refine ⟨hγ_pos, piUnitaryOfCoord U', piUnitaryOfCoord V', J', hc'_big, fun A ↦ funext fun i ↦ ?_⟩
  rw [hΘ_eq i (A i)]
  change γ • ((U' i : _) * (if c' i then A i else (A i).map (starRingEnd ℂ)) * (V' i : _)) =
    γ • ((U' i : _) * blockDagger J' A i * (V' i : _))
  cases hc : c' i <;> simp [J', hc]

private lemma exists_smul_unitary_blockDagger_of_coord_exists_two_le {k : ℕ} {n : Fin k → ℕ}
    [∀ i, NeZero (n i)] (hnotM2 : ¬ (k = 1 ∧ ∀ i : Fin k, n i = 2)) {j₀ : Fin k} (hj₀ : 2 ≤ n j₀)
    (Ψ : ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ →+ Matrix (Fin (n i)) (Fin (n i)) ℂ)
    (hΨ_pres : PreservesMutualStrongBJ (fun A j ↦ Ψ j (A j)))
    (hΨ_std : ∀ i : Fin k, 2 ≤ n i →
      ∃ (σ : ℂ ≃+* ℂ) (P Q : Matrix (Fin (n i)) (Fin (n i)) ℂ), IsUnit P ∧ IsUnit Q ∧
        ((∀ M, Ψ i M = P * M.map σ * Q) ∨ (∀ M, Ψ i M = P * Mᵀ.map σ * Q))) :
    ∃ (γ : ℝ) (u v : unitary (∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ)) (J : Set (Fin k)),
      0 < γ ∧ ∀ A, (fun i ↦ Ψ i (A i)) = γ • ((u : _) * blockDagger J A * (v : _)) := by
  classical
  have hbig : ∀ i : Fin k,
      ∃ (U : unitary (Matrix (Fin (n i)) (Fin (n i)) ℂ))
        (R : Matrix (Fin (n i)) (Fin (n i)) ℂ) (lin : Bool),
        (2 ≤ n i → IsUnit R ∧
          ∀ M, Ψ i M = (U : _) * (if lin then M else M.map (starRingEnd ℂ)) * R) ∧
        (¬ 2 ≤ n i → (U : Matrix (Fin (n i)) (Fin (n i)) ℂ) = 1 ∧ lin = true) := fun i ↦ by
    by_cases hi : 2 ≤ n i
    · obtain ⟨U, R, lin, hR, hM⟩ := exists_unitary_mul_right_of_two_le Ψ hΨ_pres hΨ_std hi
      exact ⟨U, R, lin, fun _ ↦ ⟨hR, hM⟩, fun h ↦ absurd hi h⟩
    · exact ⟨1, 1, true, fun h ↦ absurd h hi, fun _ ↦ ⟨rfl, rfl⟩⟩
  choose U_blk R_blk lin_blk hbig_spec hsmall_spec using hbig
  let U_left := piUnitaryOfCoord U_blk
  let J_big : Set (Fin k) := {i : Fin k | lin_blk i = true}
  let Θ : ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ →+ Matrix (Fin (n i)) (Fin (n i)) ℂ :=
    fun i ↦
      { toFun := fun M ↦ star (U_blk i : Matrix (Fin (n i)) (Fin (n i)) ℂ) *
          Ψ i (if lin_blk i then M else M.map (starRingEnd ℂ))
        map_zero' := by simp
        map_add' := fun M N ↦ by cases lin_blk i <;> simp [Matrix.map_add, mul_add] }
  have hΘ_eq_comp :
      (fun (A : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ) i ↦ Θ i (A i)) =
        fun A ↦ ((star U_left : unitary _) : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ) *
          (fun i ↦ Ψ i (blockDagger J_big A i)) := by
    funext A i
    change star (U_blk i : Matrix (Fin (n i)) (Fin (n i)) ℂ) *
        Ψ i (if lin_blk i then A i else (A i).map (starRingEnd ℂ)) =
      star (U_blk i : Matrix (Fin (n i)) (Fin (n i)) ℂ) * Ψ i (blockDagger J_big A i)
    cases hlin : lin_blk i <;> simp [J_big, hlin]
  have hΘ_pres : PreservesMutualStrongBJ
      (fun (A : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ) i ↦ Θ i (A i)) := by
    rw [hΘ_eq_comp]
    exact (preservesMutualStrongBJ_unitary_mul_left (star U_left)).comp
      (hΨ_pres.comp (preservesMutualStrongBJ_blockDagger J_big))
  have hΘ_big : ∀ i : Fin k, 2 ≤ n i → ∀ M, Θ i M = M * R_blk i := fun i hi M ↦ by
    obtain ⟨_, hΨ_eq⟩ := hbig_spec i hi
    change star (U_blk i : Matrix (Fin (n i)) (Fin (n i)) ℂ) *
      Ψ i (if lin_blk i then M else M.map (starRingEnd ℂ)) = M * R_blk i
    rw [hΨ_eq]
    have hinv : (if lin_blk i then (if lin_blk i then M else M.map (starRingEnd ℂ))
        else (if lin_blk i then M else M.map (starRingEnd ℂ)).map (starRingEnd ℂ)) = M := by
      cases lin_blk i <;> simp [Matrix.map_map, Function.comp_def]
    rw [hinv, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Unitary.star_mul_self_of_mem (U_blk i).2, Matrix.one_mul]
  have hΨ_from_Θ : ∀ A,
      (fun i ↦ Ψ i (A i)) = (U_left : _) * (fun i ↦ Θ i (blockDagger J_big A i)) := fun A ↦ by
    have h1 := congrArg ((U_left : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ) * ·)
      (congrFun hΘ_eq_comp (blockDagger J_big A))
    rw [blockDagger_blockDagger, Unitary.coe_star, ← mul_assoc,
      Unitary.mul_star_self_of_mem U_left.2, one_mul] at h1
    exact h1.symm
  have hk_pos : 0 < k := Fin.pos j₀
  rcases eq_or_ne k 1 with rfl | hk_ne1
  · have hj₀_eq : j₀ = 0 := Fin.eq_zero j₀
    subst hj₀_eq
    have hn0_ge3 : 3 ≤ n 0 := by
      have : n 0 ≠ 2 := fun h2 ↦ hnotM2 ⟨rfl, fun i ↦ Fin.eq_zero i ▸ h2⟩
      omega
    have hΘ0_pres : PreservesMutualStrongBJ
        (fun M : Matrix (Fin (n 0)) (Fin (n 0)) ℂ ↦ M * R_blk 0) := by
      simpa [funext (hΘ_big 0 hj₀)] using preservesMutualStrongBJ_coord_of_pi Θ hΘ_pres 0
    obtain ⟨γ, V₀, hγ, hR0⟩ :=
      exists_smul_unitary_of_preservesMutualStrongBJ_mul_right hn0_ge3
        (hbig_spec 0 hj₀).1 hΘ0_pres
    let v : unitary (∀ i : Fin 1, Matrix (Fin (n i)) (Fin (n i)) ℂ) :=
      ⟨fun i ↦ (Fin.eq_zero i).symm ▸ (V₀ : _), Unitary.mem_iff.mpr
        ⟨funext fun i ↦ by rw [Fin.eq_zero i]; exact Unitary.star_mul_self_of_mem V₀.2,
          funext fun i ↦ by rw [Fin.eq_zero i]; exact Unitary.mul_star_self_of_mem V₀.2⟩⟩
    refine ⟨γ, U_left, v, J_big, hγ, fun A ↦ ?_⟩
    rw [hΨ_from_Θ A]; funext i; rw [Fin.eq_zero i, Pi.mul_apply, hΘ_big 0 hj₀, hR0]
    change (U_blk 0 : _) * (blockDagger J_big A 0 * (γ • (V₀ : _))) =
      γ • ((U_blk 0 : _) * blockDagger J_big A 0 * (V₀ : _))
    rw [mul_smul_comm, mul_smul_comm, Matrix.mul_assoc]
  · obtain ⟨hγ, u', v', J', hJ'_big, hΘ_std⟩ :=
      exists_coord_form_of_two_le_k_and_exists_two_le (by omega) hj₀ Θ hΘ_pres R_blk
        (fun i hi ↦ (hbig_spec i hi).1) hΘ_big
    let J_tot : Set (Fin k) := {i : Fin k | if 2 ≤ n i then i ∈ J_big else i ∈ J'}
    have hdagger_comp : ∀ A : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ,
        blockDagger J' (blockDagger J_big A) = blockDagger J_tot A := fun A ↦ funext fun i ↦ by
      by_cases hi2 : 2 ≤ n i
      · rw [blockDagger_apply_of_mem _ (hJ'_big i hi2)]
        by_cases hi_big : i ∈ J_big <;> simp [J_tot, hi2, hi_big]
      · have hi_big : i ∈ J_big := (hsmall_spec i hi2).2
        by_cases hiJ' : i ∈ J' <;> simp [J_tot, hi2, hiJ', hi_big]
    refine ⟨‖R_blk j₀‖, U_left * u', v', J_tot, hγ, fun A ↦ ?_⟩
    rw [hΨ_from_Θ A, hΘ_std (blockDagger J_big A), hdagger_comp A, mul_smul_comm]
    simp only [Submonoid.coe_mul, mul_assoc]

/-- **Classification of additive mutual strong Birkhoff--James preservers on block matrix
algebras**: for an Artin--Wedderburn block product
`∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ` with `n i ≥ 1` not $*$-isomorphic to `ℂ`,
`ℂ × ℂ`, or `M_2(ℂ)`, a surjective additive homomorphism `Φ` preserves mutual strong
Birkhoff--James orthogonality iff `Φ a = γ • (u * blockDagger J (blockPermStarAlgEquiv π hπ a) * v)`
for a block-size-preserving permutation `π`, `γ > 0`, unitaries `u, v`, and `J : Set (Fin k)`. -/
theorem preservesMutualStrongBJ_iff_exists_smul_unitary_blockDagger_blockPerm
    {k : ℕ} {n : Fin k → ℕ} [∀ i, NeZero (n i)]
    (hnotC : ¬ (k = 1 ∧ ∀ i : Fin k, n i = 1))
    (hnotCC : ¬ (k = 2 ∧ ∀ i : Fin k, n i = 1))
    (hnotM2 : ¬ (k = 1 ∧ ∀ i : Fin k, n i = 2))
    {Φ : (∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ) →+ (∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ)}
    (hsurj : Function.Surjective Φ) :
    PreservesMutualStrongBJ Φ ↔
      ∃ (π : Equiv.Perm (Fin k)) (hπ : ∀ i : Fin k, n (π i) = n i) (γ : ℝ)
        (u v : unitary (∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ)) (J : Set (Fin k)),
        0 < γ ∧
        ∀ a, Φ a = γ • ((u : _) * blockDagger J (blockPermStarAlgEquiv π hπ a) * (v : _)) := by
  refine ⟨fun hΦ ↦ ?_, fun ⟨π, hπ, γ, u, v, J, hγ, hΦ_eq⟩ ↦ ?_⟩
  · rcases eq_or_ne k 0 with rfl | hk0
    · exact ⟨Equiv.refl (Fin 0), fun i ↦ i.elim0, 1, 1, 1, ∅, zero_lt_one,
        fun _ ↦ funext fun i ↦ i.elim0⟩
    · have hsing : ∀ x, ¬ IsUnit x → ¬ IsUnit (Φ x) :=
        fun _ hx ↦ not_isUnit_of_preservesMutualStrongBJ_pi_matrix hnotCC hΦ hx
      obtain ⟨π, hπ, Ψ, hΦΨ, _, hΨ_std⟩ :=
        exists_blockPerm_and_coord_surjective_of_mapsTo_not_isUnit hsurj hsing
      let ePerm := blockPermStarAlgEquiv π hπ
      have hΨ_eq_comp :
          (fun (A : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ) i ↦ Ψ i (A i)) =
            (Φ : _ → _) ∘ ePerm.symm := by
        funext A i; change Ψ i (A i) = Φ (ePerm.symm A) i
        rw [hΦΨ (ePerm.symm A) i, ← toRingEquiv_blockPermStarAlgEquiv]
        change Ψ i (A i) = Ψ i ((ePerm (ePerm.symm A)) i); rw [ePerm.apply_symm_apply]
      have hΨ_surj_pi :
          Function.Surjective (fun (A : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ) i ↦ Ψ i (A i)) :=
        hΨ_eq_comp ▸ hsurj.comp ePerm.symm.surjective
      have hΨ_pres :
          PreservesMutualStrongBJ
            (fun (A : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ) i ↦ Ψ i (A i)) :=
        hΨ_eq_comp ▸ hΦ.comp (preservesMutualStrongBJ_starAlgEquiv ePerm.symm)
      by_cases hall1 : ∀ i : Fin k, n i = 1
      · have hk3 : 3 ≤ k := by
          have : k ≠ 1 := fun hk1 ↦ hnotC ⟨hk1, hall1⟩
          have : k ≠ 2 := fun hk2 ↦ hnotCC ⟨hk2, hall1⟩; omega
        obtain ⟨γ, u, J, hγ, hform⟩ :=
          exists_smul_unitary_blockDagger_of_coord_preservesMutualStrongBJ hk3 hall1 Ψ
            hΨ_surj_pi hΨ_pres
        refine ⟨π, hπ, γ, u, 1, J, hγ, fun a ↦ ?_⟩
        rw [show Φ a = fun i ↦ Ψ i (ePerm a i) from funext fun i ↦ hΦΨ a i,
          hform (ePerm a), OneMemClass.coe_one, mul_one]
      · push Not at hall1; obtain ⟨j₀, hj₀_ne⟩ := hall1
        have hj₀ : 2 ≤ n j₀ := by have := NeZero.pos (n j₀); omega
        obtain ⟨γ, u, v, J, hγ, hform⟩ :=
          exists_smul_unitary_blockDagger_of_coord_exists_two_le hnotM2 hj₀ Ψ hΨ_pres hΨ_std
        exact ⟨π, hπ, γ, u, v, J, hγ, fun a ↦ by
          rw [show Φ a = fun i ↦ Ψ i (ePerm a i) from funext fun i ↦ hΦΨ a i, hform (ePerm a)]⟩
  · simpa [funext hΦ_eq] using
      (preservesStrongBJ_smul_unitary_blockDagger_blockPerm_mul hγ u v π hπ J).2.2.2

/-- On a block matrix algebra `∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ` (`n i ≥ 1`) not
$*$-isomorphic to `ℂ`, `ℂ × ℂ`, or `M_2(ℂ)`, a surjective additive homomorphism preserves strong
Birkhoff--James orthogonality iff it preserves mutual strong Birkhoff--James orthogonality. -/
theorem preservesStrongBJ_iff_preservesMutualStrongBJ_pi_matrix {k : ℕ} {n : Fin k → ℕ}
    [∀ i, NeZero (n i)] (hnotC : ¬ (k = 1 ∧ ∀ i : Fin k, n i = 1))
    (hnotCC : ¬ (k = 2 ∧ ∀ i : Fin k, n i = 1)) (hnotM2 : ¬ (k = 1 ∧ ∀ i : Fin k, n i = 2))
    {Φ : (∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ) →+ (∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ)}
    (hsurj : Function.Surjective Φ) :
    PreservesStrongBJ Φ ↔ PreservesMutualStrongBJ Φ := by
  refine ⟨PreservesStrongBJ.preservesMutualStrongBJ, fun hΦ ↦ ?_⟩
  obtain ⟨π, hπ, γ, u, v, J, hγ, hΦ_eq⟩ :=
    (preservesMutualStrongBJ_iff_exists_smul_unitary_blockDagger_blockPerm
      hnotC hnotCC hnotM2 hsurj).mp hΦ
  simpa [funext hΦ_eq] using
    (preservesStrongBJ_smul_unitary_blockDagger_blockPerm_mul hγ u v π hπ J).2.2.1

/-- **Classification of additive strong Birkhoff--James preservers on block matrix algebras**:
under the same dimension exclusions, a surjective additive homomorphism `Φ` preserves strong
Birkhoff--James orthogonality iff
`Φ a = γ • (u * blockDagger J (blockPermStarAlgEquiv π hπ a) * v)`. -/
theorem preservesStrongBJ_iff_exists_smul_unitary_blockDagger_blockPerm {k : ℕ} {n : Fin k → ℕ}
    [∀ i, NeZero (n i)] (hnotC : ¬ (k = 1 ∧ ∀ i : Fin k, n i = 1))
    (hnotCC : ¬ (k = 2 ∧ ∀ i : Fin k, n i = 1)) (hnotM2 : ¬ (k = 1 ∧ ∀ i : Fin k, n i = 2))
    {Φ : (∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ) →+ (∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ)}
    (hsurj : Function.Surjective Φ) :
    PreservesStrongBJ Φ ↔
      ∃ (π : Equiv.Perm (Fin k)) (hπ : ∀ i : Fin k, n (π i) = n i) (γ : ℝ)
        (u v : unitary (∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ)) (J : Set (Fin k)), 0 < γ ∧
        ∀ a, Φ a = γ • ((u : _) * blockDagger J (blockPermStarAlgEquiv π hπ a) * (v : _)) :=
  (preservesStrongBJ_iff_preservesMutualStrongBJ_pi_matrix hnotC hnotCC hnotM2 hsurj).trans
    (preservesMutualStrongBJ_iff_exists_smul_unitary_blockDagger_blockPerm
      hnotC hnotCC hnotM2 hsurj)

end BlockMatrixMainTheorem

open scoped Matrix Matrix.Norms.L2Operator

/-! ### Intrinsic Finite-Dimensional $C^*$-Algebra Classification and Multi-Block Witness -/

section AbstractMainTheorem

/-- If a permutation `π` of the minimal two-sided ideals of `A` preserves complex vector-space
dimension, then the induced permutation of `Fin k` under `minimalIdealEquivFin ψ` preserves block
sizes. -/
theorem block_size_eq_of_finrank_minimalIdeal_eq {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    {k : ℕ} {n : Fin k → ℕ} [∀ i, NeZero (n i)]
    (ψ : A ≃⋆ₐ[ℂ] ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ)
    {π : Equiv.Perm {I : TwoSidedIdeal A // IsAtom I}}
    (hπ : ∀ I : {I : TwoSidedIdeal A // IsAtom I},
      Module.finrank ℂ ((π I : TwoSidedIdeal A).asIdeal.restrictScalars ℂ) =
        Module.finrank ℂ ((I : TwoSidedIdeal A).asIdeal.restrictScalars ℂ))
    (i : Fin k) :
    n (((minimalIdealEquivFin ψ).symm.trans (π.trans (minimalIdealEquivFin ψ))) i) = n i := by
  refine (finrank_minimalIdeal_eq_iff ψ _ i).mpr ?_
  rw [Equiv.trans_apply, Equiv.trans_apply, (minimalIdealEquivFin ψ).symm_apply_apply]
  exact hπ ((minimalIdealEquivFin ψ).symm i)

/-- A self-map `Φ : A → A` on a complex $C^*$-algebra `A` is a **standard strong Birkhoff--James
preserver** ($\Phi(a) = \gamma u \pi(a)^\dagger v$) if, under an Artin--Wedderburn $*$-isomorphism
`ψ` (`n i ≥ 1`) and orthonormal bases `b i`, there exist a dimension-preserving permutation `π` of
the minimal two-sided ideals (`IsAtom`) of `A`, `γ > 0`, unitaries `u, v : unitary A`, and a subset
`J` of minimal ideals outside which `x ↦ x^\dagger` acts by `conjMatrixByBasis (b i)`. -/
def IsStandardStrongBJPreserver {A : Type*} [CStarAlgebra A] (Φ : A → A) : Prop :=
  ∃ (k : ℕ) (n : Fin k → ℕ) (_ : ∀ i, NeZero (n i))
    (ψ : A ≃⋆ₐ[ℂ] ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ)
    (b : ∀ i : Fin k, OrthonormalBasis (Fin (n i)) ℂ (EuclideanSpace ℂ (Fin (n i))))
    (π : Equiv.Perm {I : TwoSidedIdeal A // IsAtom I})
    (hπ : ∀ I : {I : TwoSidedIdeal A // IsAtom I},
      Module.finrank ℂ ((π I : TwoSidedIdeal A).asIdeal.restrictScalars ℂ) =
        Module.finrank ℂ ((I : TwoSidedIdeal A).asIdeal.restrictScalars ℂ))
    (γ : ℝ) (u v : unitary A) (J : Set {I : TwoSidedIdeal A // IsAtom I}), 0 < γ ∧ ∀ a : A,
      Φ a = γ • ((u : A) * ψ.symm (blockBasisDagger b (minimalIdealEquivFin ψ '' J)
        (blockPermStarAlgEquiv
          ((minimalIdealEquivFin ψ).symm.trans (π.trans (minimalIdealEquivFin ψ)))
          (block_size_eq_of_finrank_minimalIdeal_eq ψ hπ) (ψ a))) * (v : A))

/-- Definitional unfolding of `IsStandardStrongBJPreserver`. -/
theorem isStandardStrongBJPreserver_def {A : Type*} [CStarAlgebra A] {Φ : A → A} :
    IsStandardStrongBJPreserver Φ ↔
      ∃ (k : ℕ) (n : Fin k → ℕ) (_ : ∀ i, NeZero (n i))
        (ψ : A ≃⋆ₐ[ℂ] ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ)
        (b : ∀ i : Fin k, OrthonormalBasis (Fin (n i)) ℂ (EuclideanSpace ℂ (Fin (n i))))
        (π : Equiv.Perm {I : TwoSidedIdeal A // IsAtom I})
        (hπ : ∀ I : {I : TwoSidedIdeal A // IsAtom I},
          Module.finrank ℂ ((π I : TwoSidedIdeal A).asIdeal.restrictScalars ℂ) =
            Module.finrank ℂ ((I : TwoSidedIdeal A).asIdeal.restrictScalars ℂ))
        (γ : ℝ) (u v : unitary A) (J : Set {I : TwoSidedIdeal A // IsAtom I}), 0 < γ ∧ ∀ a : A,
          Φ a = γ • ((u : A) * ψ.symm (blockBasisDagger b (minimalIdealEquivFin ψ '' J)
            (blockPermStarAlgEquiv
              ((minimalIdealEquivFin ψ).symm.trans (π.trans (minimalIdealEquivFin ψ)))
              (block_size_eq_of_finrank_minimalIdeal_eq ψ hπ) (ψ a))) * (v : A)) := Iff.rfl

@[simp, grind =]
theorem isStandardStrongBJPreserver_iff {A : Type*} [CStarAlgebra A] {Φ : A → A} :
    IsStandardStrongBJPreserver Φ ↔
      ∃ (k : ℕ) (n : Fin k → ℕ) (_ : ∀ i, NeZero (n i))
        (ψ : A ≃⋆ₐ[ℂ] ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ)
        (b : ∀ i : Fin k, OrthonormalBasis (Fin (n i)) ℂ (EuclideanSpace ℂ (Fin (n i))))
        (π : Equiv.Perm {I : TwoSidedIdeal A // IsAtom I})
        (hπ : ∀ I : {I : TwoSidedIdeal A // IsAtom I},
          Module.finrank ℂ ((π I : TwoSidedIdeal A).asIdeal.restrictScalars ℂ) =
            Module.finrank ℂ ((I : TwoSidedIdeal A).asIdeal.restrictScalars ℂ))
        (γ : ℝ) (u v : unitary A) (J : Set {I : TwoSidedIdeal A // IsAtom I}), 0 < γ ∧ ∀ a : A,
          Φ a = γ • ((u : A) * ψ.symm (blockBasisDagger b (minimalIdealEquivFin ψ '' J)
            (blockPermStarAlgEquiv
              ((minimalIdealEquivFin ψ).symm.trans (π.trans (minimalIdealEquivFin ψ)))
              (block_size_eq_of_finrank_minimalIdeal_eq ψ hπ) (ψ a))) * (v : A)) := Iff.rfl

private def unitaryMapStarAlgEquiv {A B : Type*} [Semiring A] [StarRing A] [Algebra ℂ A]
    [Semiring B] [StarRing B] [Algebra ℂ B] (e : A ≃⋆ₐ[ℂ] B) (u : unitary A) : unitary B :=
  ⟨e (u : A), Unitary.mem_iff.mpr
    ⟨by rw [← map_star, ← map_mul, Unitary.star_mul_self_of_mem u.2, map_one],
      by rw [← map_star, ← map_mul, Unitary.mul_star_self_of_mem u.2, map_one]⟩⟩

private lemma starAlgEquiv_map_real_smul {A B : Type*} [Semiring A] [StarRing A] [Algebra ℂ A]
    [SMul ℝ A] [IsScalarTower ℝ ℂ A] [Semiring B] [StarRing B] [Algebra ℂ B]
    [SMul ℝ B] [IsScalarTower ℝ ℂ B] (e : A ≃⋆ₐ[ℂ] B) (r : ℝ) (x : A) :
    e (r • x) = r • e x := by rw [← smul_one_smul ℂ r x, map_smul, smul_one_smul]

private lemma IsStandardStrongBJPreserver.exists_conj_blockDagger {A : Type*} [CStarAlgebra A]
    {Φ : A → A} (hΦ : IsStandardStrongBJPreserver Φ) :
    ∃ (k : ℕ) (n : Fin k → ℕ) (_ : ∀ i, NeZero (n i))
      (ψ : A ≃⋆ₐ[ℂ] ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ)
      (πFin : Equiv.Perm (Fin k)) (hπFin : ∀ i : Fin k, n (πFin i) = n i)
      (γ : ℝ) (uB vB : unitary (∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ)) (JFin : Set (Fin k)),
      0 < γ ∧ Φ = ψ.symm ∘
        (fun x ↦ γ • ((uB : _) * blockDagger JFin
          (blockPermStarAlgEquiv πFin hπFin x) * (vB : _))) ∘ ψ := by
  obtain ⟨k, n, hn, ψ, b, π, hπ, γ, u, v, J, hγ, hΦ_eq⟩ := hΦ
  let πFin := (minimalIdealEquivFin ψ).symm.trans (π.trans (minimalIdealEquivFin ψ))
  have hπFin := block_size_eq_of_finrank_minimalIdeal_eq ψ hπ
  obtain ⟨s, hs⟩ := exists_unitary_blockBasisDagger_eq_mul_blockDagger b
    (minimalIdealEquivFin ψ '' J)
  let uB := unitaryMapStarAlgEquiv ψ u * s
  let vB := star s * unitaryMapStarAlgEquiv ψ v
  refine ⟨k, n, hn, ψ, πFin, hπFin, γ, uB, vB, minimalIdealEquivFin ψ '' J, hγ, ?_⟩
  funext a; rw [hΦ_eq a, hs]; apply EquivLike.injective ψ
  rw [starAlgEquiv_map_real_smul, map_mul, map_mul, ψ.apply_symm_apply]
  simp [πFin, uB, vB, unitaryMapStarAlgEquiv, Unitary.coe_star, starAlgEquiv_map_real_smul,
    mul_assoc]

/-- Every standard strong Birkhoff--James preserver scales all norms by a positive constant `γ`. -/
theorem IsStandardStrongBJPreserver.exists_pos_norm_eq {A : Type*} [CStarAlgebra A] {Φ : A → A}
    (hΦ : IsStandardStrongBJPreserver Φ) : ∃ γ : ℝ, 0 < γ ∧ ∀ a : A, ‖Φ a‖ = γ * ‖a‖ := by
  obtain ⟨k, n, _, ψ, πFin, hπFin, γ, uB, vB, JFin, hγ, rfl⟩ := hΦ.exists_conj_blockDagger
  refine ⟨γ, hγ, fun a ↦ ?_⟩
  let ePerm := blockPermStarAlgEquiv πFin hπFin
  have h1 : ∀ x, ‖ψ.symm x‖ = ‖x‖ := fun x ↦ by
    simpa [dist_zero_right] using (NonUnitalStarAlgHom.isometry ψ.symm ψ.symm.injective).dist_eq x 0
  have h2 : ∀ x, ‖ePerm x‖ = ‖x‖ := fun x ↦ by
    simpa [dist_zero_right] using (NonUnitalStarAlgHom.isometry ePerm ePerm.injective).dist_eq x 0
  have h3 : ‖ψ a‖ = ‖a‖ := by
    simpa [dist_zero_right] using (NonUnitalStarAlgHom.isometry ψ ψ.injective).dist_eq a 0
  have h4 : ∀ x : ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ,
      ‖blockDagger JFin x‖ = ‖x‖ := fun x ↦ by
    simpa [dist_zero_right] using (isometry_blockDagger (n := n) JFin).dist_eq x 0
  dsimp only [Function.comp_apply]
  rw [h1, norm_smul, Real.norm_of_nonneg hγ.le, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, h4, h2, h3]

/-- Every standard strong Birkhoff--James preserver is surjective. -/
theorem IsStandardStrongBJPreserver.surjective {A : Type*} [CStarAlgebra A] {Φ : A → A}
    (hΦ : IsStandardStrongBJPreserver Φ) : Function.Surjective Φ := by
  obtain ⟨_, _, _, ψ, πFin, hπFin, _, uB, vB, JFin, hγ, rfl⟩ := hΦ.exists_conj_blockDagger
  exact ψ.symm.surjective.comp
    (((preservesStrongBJ_smul_unitary_blockDagger_blockPerm_mul
      hγ uB vB πFin hπFin JFin).2.1).comp ψ.surjective)

/-- Every standard strong Birkhoff--James preserver preserves strong Birkhoff--James
orthogonality. -/
theorem IsStandardStrongBJPreserver.preservesStrongBJ {A : Type*} [CStarAlgebra A] {Φ : A → A}
    (hΦ : IsStandardStrongBJPreserver Φ) : PreservesStrongBJ Φ := by
  obtain ⟨_, _, _, ψ, πFin, hπFin, _, uB, vB, JFin, hγ, rfl⟩ := hΦ.exists_conj_blockDagger
  exact (preservesStrongBJ_starAlgEquiv_conj_iff ψ).mpr
    (preservesStrongBJ_smul_unitary_blockDagger_blockPerm_mul hγ uB vB πFin hπFin JFin).2.2.1

/-- Every standard strong Birkhoff--James preserver preserves mutual strong Birkhoff--James
orthogonality. -/
theorem IsStandardStrongBJPreserver.preservesMutualStrongBJ {A : Type*} [CStarAlgebra A]
    {Φ : A → A} (hΦ : IsStandardStrongBJPreserver Φ) : PreservesMutualStrongBJ Φ :=
  hΦ.preservesStrongBJ.preservesMutualStrongBJ

private lemma exists_unitary_conj_of_matrix_starAlgEquiv {m : ℕ}
    (θ : Matrix (Fin m) (Fin m) ℂ ≃⋆ₐ[ℂ] Matrix (Fin m) (Fin m) ℂ) :
    ∃ U : unitary (Matrix (Fin m) (Fin m) ℂ), ∀ X : Matrix (Fin m) (Fin m) ℂ,
      θ X = (U : Matrix (Fin m) (Fin m) ℂ) * X * star (U : Matrix (Fin m) (Fin m) ℂ) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · exact ⟨1, fun _ ↦ Subsingleton.elim _ _⟩
  · rcases eq_or_ne m 1 with rfl | hm1
    · refine ⟨1, fun X ↦ ?_⟩
      have hX : X = X 0 0 • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
        ext r s; rw [Fin.eq_zero r, Fin.eq_zero s]; simp
      conv_lhs => rw [hX]
      rw [map_smul, map_one, ← hX]; simp
    · have hm2 : 2 ≤ m := by omega
      have : NeZero m := ⟨hm0⟩
      let e1 := piFinOneMatrixStarAlgEquiv m
      let eTot := e1.trans (θ.trans e1.symm)
      have hΦ₁_sing : ∀ x, ¬ IsUnit x → ¬ IsUnit (eTot.toAddMonoidHom x) := fun x hx hu ↦
        hx (by simpa using hu.map eTot.symm.toRingHom)
      obtain ⟨π, hπ, Ψ, hΦΨ, _, hΨ_std⟩ :=
        exists_blockPerm_and_coord_surjective_of_mapsTo_not_isUnit eTot.surjective hΦ₁_sing
      have hΨ_eq : (fun (A : Fin 1 → Matrix (Fin m) (Fin m) ℂ) j ↦ Ψ j (A j)) = eTot := by
        funext A j; rw [Fin.eq_zero j]
        have hperm : blockPermRingEquiv ℂ π hπ A 0 = A 0 := by
          rw [blockPermRingEquiv_apply]; ext r s
          rw [show π 0 = 0 from Subsingleton.elim _ _]; simp [Matrix.reindex_apply]
        exact (hperm ▸ hΦΨ A 0).symm
      have hΨ_pres : PreservesMutualStrongBJ (fun A j ↦ Ψ j (A j)) :=
        hΨ_eq.symm ▸ preservesMutualStrongBJ_starAlgEquiv eTot
      obtain ⟨U, R, lin, _, hΨ_form⟩ :=
        exists_unitary_mul_right_of_two_le (n := fun _ : Fin 1 ↦ m)
          Ψ hΨ_pres hΨ_std (i := 0) hm2
      have hθ_form : ∀ X, θ X = (U : _) * (if lin then X else X.map (starRingEnd ℂ)) * R :=
        fun X ↦ (congrFun (congrFun hΨ_eq (fun _ ↦ X)) 0).symm.trans (hΨ_form X)
      have hUR : (U : Matrix (Fin m) (Fin m) ℂ) * R = 1 := by
        have h1 := hθ_form 1
        have hif1 : (if lin then (1 : Matrix (Fin m) (Fin m) ℂ)
            else (1 : Matrix (Fin m) (Fin m) ℂ).map (starRingEnd ℂ)) = 1 := by
          cases lin
          · ext r s; by_cases h : r = s
            · subst h; simp
            · simp [h]
          · rfl
        rw [map_one, hif1, mul_one] at h1; exact h1.symm
      have hR_eq : R = star (U : Matrix (Fin m) (Fin m) ℂ) := by
        rw [← one_mul R, ← Unitary.star_mul_self_of_mem U.2, Matrix.mul_assoc, hUR, mul_one]
      have hlin_true : lin = true := by
        cases hlin : lin
        · exfalso
          have hI := hθ_form (Complex.I • 1)
          have hmapI : (Complex.I • (1 : Matrix (Fin m) (Fin m) ℂ)).map (starRingEnd ℂ) =
              (-Complex.I) • 1 := by ext r s; by_cases hrs : r = s <;> simp [hrs]
          simp only [map_smul, map_one, hlin, Bool.false_eq_true, ↓reduceIte, hmapI,
            mul_smul_comm, mul_one, smul_mul_assoc, hUR] at hI
          let r₀ : Fin m := ⟨0, Nat.pos_of_ne_zero hm0⟩
          have hentry := congrFun (congrFun hI r₀) r₀
          simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hentry
          exact mul_ne_zero two_ne_zero Complex.I_ne_zero (by linear_combination hentry)
        · rfl
      exact ⟨U, fun X ↦ by simp [hθ_form X, hlin_true, hR_eq]⟩

private lemma pi_matrix_entry_congr {k : ℕ} {n : Fin k → ℕ} {i₁ i₂ : Fin k} (hi : i₁ = i₂)
    (M : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ) {r₁ s₁ : Fin (n i₁)} {r₂ s₂ : Fin (n i₂)}
    (hr : (r₁ : ℕ) = (r₂ : ℕ)) (hs : (s₁ : ℕ) = (s₂ : ℕ)) :
    M i₁ r₁ s₁ = M i₂ r₂ s₂ := by
  subst hi; exact congrArg₂ (M i₁) (Fin.ext hr) (Fin.ext hs)

private def reindexPiStarAlgEquiv {k k₁ : ℕ} {n : Fin k → ℕ} {n₁ : Fin k₁ → ℕ}
    (σ : Fin k ≃ Fin k₁) (hσ : ∀ i : Fin k, n₁ (σ i) = n i) :
    (∀ j : Fin k₁, Matrix (Fin (n₁ j)) (Fin (n₁ j)) ℂ) ≃⋆ₐ[ℂ]
      (∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ) where
  toFun y i := (y (σ i)).reindex (finCongr (hσ i)) (finCongr (hσ i))
  invFun x j := (x (σ.symm j)).reindex
    (finCongr ((hσ (σ.symm j)).symm.trans (congrArg n₁ (σ.apply_symm_apply j))))
    (finCongr ((hσ (σ.symm j)).symm.trans (congrArg n₁ (σ.apply_symm_apply j))))
  left_inv y := funext fun j ↦ Matrix.ext fun r s ↦
    pi_matrix_entry_congr (σ.apply_symm_apply j) y rfl rfl
  right_inv x := funext fun i ↦ Matrix.ext fun r s ↦
    pi_matrix_entry_congr (σ.symm_apply_apply i) x rfl rfl
  map_mul' y₁ y₂ := funext fun i ↦
    (Matrix.reindexRingEquiv ℂ (finCongr (hσ i))).map_mul (y₁ (σ i)) (y₂ (σ i))
  map_add' y₁ y₂ := funext fun i ↦
    (Matrix.reindexRingEquiv ℂ (finCongr (hσ i))).map_add (y₁ (σ i)) (y₂ (σ i))
  map_smul' c y := funext fun i ↦ Matrix.ext fun r s ↦ by simp [Matrix.reindex_apply]
  map_star' y := funext fun i ↦
    Matrix.conjTranspose_reindex (finCongr (hσ i)) (finCongr (hσ i)) (y (σ i))

private lemma exists_unitary_conj_of_pi_starAlgEquiv_fixing_single {k : ℕ} {n : Fin k → ℕ}
    (β : (∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ) ≃⋆ₐ[ℂ]
      (∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ))
    (hβ_single : ∀ (i l : Fin k) (M : Matrix (Fin (n i)) (Fin (n i)) ℂ),
      l ≠ i → β (Pi.single i M) l = 0) :
    ∃ w : unitary (∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ), ∀ x,
      β x = (w : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ) * x *
        star (w : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ) := by
  have hsum : ∀ x : ∀ m : Fin k, Matrix (Fin (n m)) (Fin (n m)) ℂ,
      x = ∑ m : Fin k, Pi.single m (x m) := fun x ↦ by
    funext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · exact fun m _ hmj ↦ Pi.single_eq_of_ne hmj.symm _
    · simp
  have hβ_coord : ∀ (x : ∀ m : Fin k, Matrix (Fin (n m)) (Fin (n m)) ℂ) (i : Fin k),
      β x i = β (Pi.single i (x i)) i := fun x i ↦ by
    conv_lhs => rw [hsum x, map_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single i]
    · exact fun m _ hmi ↦ hβ_single m i (x m) hmi.symm
    · simp
  let θ : ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ ≃⋆ₐ[ℂ]
      Matrix (Fin (n i)) (Fin (n i)) ℂ := fun i ↦
    { toFun := fun M ↦ β (Pi.single i M) i
      invFun := fun N ↦ β.symm (Pi.single i N) i
      left_inv := fun M ↦ by
        have hpure : β (Pi.single i M) = Pi.single i (β (Pi.single i M) i) := by
          funext l; by_cases hli : l = i
          · subst hli; simp
          · rw [hβ_single i l M hli, Pi.single_eq_of_ne hli]
        change β.symm (Pi.single i (β (Pi.single i M) i)) i = M
        rw [← hpure, β.symm_apply_apply, Pi.single_eq_same]
      right_inv := fun N ↦ by
        have h := hβ_coord (β.symm (Pi.single i N)) i
        rw [β.apply_symm_apply, Pi.single_eq_same] at h; exact h.symm
      map_mul' := fun M₁ M₂ ↦ by
        rw [show (Pi.single i (M₁ * M₂) : ∀ m, Matrix (Fin (n m)) (Fin (n m)) ℂ) =
          Pi.single i M₁ * Pi.single i M₂ from funext fun l ↦ by
            by_cases hli : l = i; · subst hli; simp
            · simp [Pi.single_eq_of_ne hli], map_mul, Pi.mul_apply]
      map_add' := fun M₁ M₂ ↦ by
        rw [Pi.single_add (f := fun m ↦ Matrix (Fin (n m)) (Fin (n m)) ℂ), map_add, Pi.add_apply]
      map_smul' := fun c M ↦ by
        rw [Pi.single_smul (f := fun m ↦ Matrix (Fin (n m)) (Fin (n m)) ℂ), map_smul, Pi.smul_apply]
      map_star' := fun M ↦ by
        rw [show (Pi.single i (star M) : ∀ m, Matrix (Fin (n m)) (Fin (n m)) ℂ) =
          star (Pi.single i M) from funext fun l ↦ by
            by_cases hli : l = i; · subst hli; simp
            · simp [Pi.single_eq_of_ne hli], map_star, Pi.star_apply] }
  choose W hW using fun i : Fin k ↦ exists_unitary_conj_of_matrix_starAlgEquiv (θ i)
  refine ⟨piUnitaryOfCoord W, fun x ↦ funext fun i ↦ ?_⟩
  change β x i = (W i : _) * x i * star (W i : _)
  rw [hβ_coord x i]; exact hW i (x i)

private noncomputable def unitaryMapBlockDagger {k : ℕ} {n : Fin k → ℕ} (J : Set (Fin k))
    (u : unitary (∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ)) :
    unitary (∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ) :=
  ⟨blockDagger J (u : _), Unitary.mem_iff.mpr
    ⟨by rw [← blockDagger_star, ← map_mul, Unitary.star_mul_self_of_mem u.2, map_one],
      by rw [← blockDagger_star, ← map_mul, Unitary.mul_star_self_of_mem u.2, map_one]⟩⟩

/-- **Artin--Wedderburn and basis invariance of `IsStandardStrongBJPreserver`**: on any complex
$C^*$-algebra `A`, `IsStandardStrongBJPreserver Φ` holds iff `Φ` has the standard representation
with respect to **any** given Artin--Wedderburn $*$-isomorphism `ψ` (`n i ≥ 1`) and **any** given
family of orthonormal bases `b`. -/
theorem isStandardStrongBJPreserver_iff_of_starAlgEquiv {A : Type*} [CStarAlgebra A]
    {k : ℕ} {n : Fin k → ℕ} [∀ i, NeZero (n i)]
    (ψ : A ≃⋆ₐ[ℂ] ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ)
    (b : ∀ i : Fin k, OrthonormalBasis (Fin (n i)) ℂ (EuclideanSpace ℂ (Fin (n i)))) {Φ : A → A} :
    IsStandardStrongBJPreserver Φ ↔
      ∃ (π : Equiv.Perm {I : TwoSidedIdeal A // IsAtom I})
        (hπ : ∀ I : {I : TwoSidedIdeal A // IsAtom I},
          Module.finrank ℂ ((π I : TwoSidedIdeal A).asIdeal.restrictScalars ℂ) =
            Module.finrank ℂ ((I : TwoSidedIdeal A).asIdeal.restrictScalars ℂ))
        (γ : ℝ) (u v : unitary A) (J : Set {I : TwoSidedIdeal A // IsAtom I}), 0 < γ ∧ ∀ a : A,
          Φ a = γ • ((u : A) * ψ.symm (blockBasisDagger b (minimalIdealEquivFin ψ '' J)
            (blockPermStarAlgEquiv
              ((minimalIdealEquivFin ψ).symm.trans (π.trans (minimalIdealEquivFin ψ)))
              (block_size_eq_of_finrank_minimalIdeal_eq ψ hπ) (ψ a))) * (v : A)) := by
  refine ⟨fun hΦ ↦ ?_, fun ⟨π, hπ, γ, u, v, J, hγ, hΦ_eq⟩ ↦
    ⟨k, n, inferInstance, ψ, b, π, hπ, γ, u, v, J, hγ, hΦ_eq⟩⟩
  obtain ⟨k₁, n₁, hn₁, ψ₁, b₁, π, hπ, γ, u₁, v₁, J, hγ, hΦ₁_eq⟩ := hΦ
  let e₀ := minimalIdealEquivFin ψ
  let e₁ := minimalIdealEquivFin ψ₁
  let σ : Fin k ≃ Fin k₁ := e₀.symm.trans e₁
  have hσ_dim : ∀ i : Fin k, n₁ (σ i) = n i := fun i ↦ by
    have hdim₀ := finrank_minimalIdealEquivFin_symm ψ i
    have hdim₁ := finrank_minimalIdealEquivFin_symm ψ₁ (σ i)
    rw [show e₁.symm (σ i) = e₀.symm i by simp [σ]] at hdim₁
    exact Nat.pow_left_injective two_ne_zero (hdim₁.symm.trans hdim₀)
  let α : (∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ) ≃⋆ₐ[ℂ]
      (∀ j : Fin k₁, Matrix (Fin (n₁ j)) (Fin (n₁ j)) ℂ) := ψ.symm.trans ψ₁
  let reind := reindexPiStarAlgEquiv σ hσ_dim
  let β := α.trans reind
  have hβ_single : ∀ (i l : Fin k) (M : Matrix (Fin (n i)) (Fin (n i)) ℂ),
      l ≠ i → β (Pi.single i M) l = 0 := by
    intro i l M hli
    have hmemA : ψ.symm (Pi.single i M) ∈ (e₀.symm i : TwoSidedIdeal A) := by
      rw [minimalIdealEquivFin_symm_apply, RingEquiv.mapTwoSidedIdeal_apply,
        TwoSidedIdeal.mem_comap]
      change ψ (ψ.symm (Pi.single i M)) ∈ piMatrixMinimalIdeal (n := n) i
      rw [ψ.apply_symm_apply, mem_piMatrixMinimalIdeal]
      exact fun m hmi ↦ by simp [Pi.single_eq_of_ne hmi]
    have hmap₁ := mapTwoSidedIdeal_minimalIdealEquivFin ψ₁ (e₀.symm i)
    change ψ₁.toRingEquiv.mapTwoSidedIdeal (e₀.symm i).1 =
      piMatrixMinimalIdeal (n := n₁) (σ i) at hmap₁
    have hα_mem : α (Pi.single i M) ∈ piMatrixMinimalIdeal (n := n₁) (σ i) := by
      rw [← hmap₁, RingEquiv.mapTwoSidedIdeal_apply, TwoSidedIdeal.mem_comap]
      change ψ₁.symm (ψ₁ (ψ.symm (Pi.single i M))) ∈ _
      rwa [ψ₁.symm_apply_apply]
    have h0 := (mem_piMatrixMinimalIdeal (σ i) _).mp hα_mem (σ l) (fun h ↦ hli (σ.injective h))
    change (α (Pi.single i M) (σ l)).reindex _ _ = 0
    rw [h0]; ext r s; simp
  let B := ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ
  obtain ⟨w, hw⟩ := exists_unitary_conj_of_pi_starAlgEquiv_fixing_single β hβ_single
  have hβ_symm : ∀ z, β.symm z = star (w : B) * z * (w : B) := fun z ↦ by
    apply EquivLike.injective β; rw [β.apply_symm_apply, hw]
    have hw1 : (w : B) * star (w : B) = 1 := Unitary.mul_star_self_of_mem w.2
    calc z = 1 * z * 1 := by rw [one_mul, mul_one]
      _ = ((w : B) * star (w : B)) * z * ((w : B) * star (w : B)) := by rw [hw1]
      _ = (w : B) * (star (w : B) * z * (w : B)) * star (w : B) := by simp only [mul_assoc]
  let πFin₀ := e₀.symm.trans (π.trans e₀)
  let πFin₁ := e₁.symm.trans (π.trans e₁)
  have hπFin₀ := block_size_eq_of_finrank_minimalIdeal_eq ψ hπ
  have hπFin₁ := block_size_eq_of_finrank_minimalIdeal_eq ψ₁ hπ
  have hσ_J : ∀ i : Fin k, σ i ∈ e₁ '' J ↔ i ∈ e₀ '' J := fun i ↦
    ⟨fun ⟨I, hIJ, hI⟩ ↦ ⟨I, hIJ, σ.injective (by simpa [σ] using hI)⟩,
      fun ⟨I, hIJ, hI⟩ ↦ ⟨I, hIJ, by simp [σ, ← hI]⟩⟩
  have hreind_dag : ∀ y, reind (blockDagger (e₁ '' J) y) =
      blockDagger (e₀ '' J) (reind y) := fun y ↦ funext fun i ↦ by
    by_cases hi : i ∈ e₀ '' J
    · have hσi : σ i ∈ e₁ '' J := (hσ_J i).mpr hi
      change (blockDagger (e₁ '' J) y (σ i)).reindex _ _ = _
      rw [blockDagger_apply_of_mem _ hσi, blockDagger_apply_of_mem _ hi]; rfl
    · have hσi : σ i ∉ e₁ '' J := mt (hσ_J i).mp hi
      change (blockDagger (e₁ '' J) y (σ i)).reindex _ _ = _
      rw [blockDagger_apply_of_notMem _ hσi, blockDagger_apply_of_notMem _ hi]
      ext r s; simp [reind, reindexPiStarAlgEquiv, Matrix.reindex_apply]
  have hreind_perm : ∀ z, reind (blockPermStarAlgEquiv πFin₁ hπFin₁ (reind.symm z)) =
      blockPermStarAlgEquiv πFin₀ hπFin₀ z := fun z ↦
    funext fun i ↦ Matrix.ext fun r s ↦
      pi_matrix_entry_congr (by simp [σ, πFin₀, πFin₁]) z rfl rfl
  let u_mid := unitaryMapBlockDagger (e₀ '' J)
    (unitaryMapStarAlgEquiv (blockPermStarAlgEquiv πFin₀ hπFin₀) w)
  let L_u := star w * u_mid
  let R_u := star L_u
  have hcore : ∀ x,
      α.symm (blockDagger (e₁ '' J) (blockPermStarAlgEquiv πFin₁ hπFin₁ (α x))) =
        (L_u : B) * blockDagger (e₀ '' J) (blockPermStarAlgEquiv πFin₀ hπFin₀ x) *
          (R_u : B) := fun x ↦ by
    have hα_x : α x = reind.symm (β x) := by
      change α x = reind.symm (reind (α x)); rw [reind.symm_apply_apply]
    have hα_symm : ∀ y, α.symm y = β.symm (reind y) := fun y ↦ by
      change α.symm y = α.symm (reind.symm (reind y)); rw [reind.symm_apply_apply]
    let eP := blockPermStarAlgEquiv πFin₀ hπFin₀
    rw [hα_x, hα_symm, hreind_dag, hreind_perm, hw x]
    change β.symm (blockDagger (e₀ '' J) (eP ((w : B) * x * star (w : B)))) = _
    rw [hβ_symm, map_mul eP, map_mul eP, map_star eP, (blockDagger (e₀ '' J)).map_mul,
      (blockDagger (e₀ '' J)).map_mul, blockDagger_star]
    simp only [eP, L_u, R_u, u_mid, unitaryMapBlockDagger, unitaryMapStarAlgEquiv,
      Unitary.coe_star, Submonoid.coe_mul, star_mul, star_star, mul_assoc]
  obtain ⟨s₁, hs₁⟩ := exists_unitary_blockBasisDagger_eq_mul_blockDagger b₁ (e₁ '' J)
  obtain ⟨s₀, hs₀⟩ := exists_unitary_blockBasisDagger_eq_mul_blockDagger b (e₀ '' J)
  let u_new : unitary A := u₁ * unitaryMapStarAlgEquiv ψ₁.symm s₁ *
    unitaryMapStarAlgEquiv ψ.symm L_u * unitaryMapStarAlgEquiv ψ.symm (star s₀)
  let v_new : unitary A := unitaryMapStarAlgEquiv ψ.symm s₀ *
    unitaryMapStarAlgEquiv ψ.symm R_u * unitaryMapStarAlgEquiv ψ₁.symm (star s₁) * v₁
  refine ⟨π, hπ, γ, u_new, v_new, J, hγ, fun a ↦ ?_⟩
  rw [hΦ₁_eq a, hs₁]
  have hψ₁_symm : ∀ y, ψ₁.symm y = ψ.symm (α.symm y) := fun y ↦ by
    apply EquivLike.injective ψ; rw [ψ.apply_symm_apply]
    apply EquivLike.injective α; rw [α.apply_symm_apply]
    change ψ₁ (ψ.symm (ψ (ψ₁.symm y))) = y; rw [ψ.symm_apply_apply, ψ₁.apply_symm_apply]
  have hψ₁_a : ψ₁ a = α (ψ a) := by
    change ψ₁ a = ψ₁ (ψ.symm (ψ a)); rw [ψ.symm_apply_apply]
  rw [map_mul, map_mul, hψ₁_a, hψ₁_symm
    (blockDagger (e₁ '' J) (blockPermStarAlgEquiv πFin₁ hπFin₁ (α (ψ a)))),
    hcore (ψ a)]
  let x₀ := blockPermStarAlgEquiv πFin₀ hπFin₀ (ψ a)
  have hs₀_1 : star (s₀ : B) * (s₀ : B) = 1 := Unitary.star_mul_self_of_mem s₀.2
  have hbd₀ : blockDagger (e₀ '' J) x₀ =
      star (s₀ : B) * blockBasisDagger b (e₀ '' J) x₀ * (s₀ : B) := by
    calc blockDagger (e₀ '' J) x₀ = 1 * blockDagger (e₀ '' J) x₀ * 1 := by
          rw [one_mul, mul_one]
      _ = (star (s₀ : B) * (s₀ : B)) * blockDagger (e₀ '' J) x₀ *
            (star (s₀ : B) * (s₀ : B)) := by rw [hs₀_1]
      _ = star (s₀ : B) * ((s₀ : B) * blockDagger (e₀ '' J) x₀ * star (s₀ : B)) *
            (s₀ : B) := by simp only [mul_assoc]
      _ = star (s₀ : B) * blockBasisDagger b (e₀ '' J) x₀ * (s₀ : B) := by rw [hs₀]
  rw [hbd₀]
  simp only [u_new, v_new, e₀, πFin₀, x₀, unitaryMapStarAlgEquiv, Unitary.coe_star,
    Submonoid.coe_mul, map_mul, mul_assoc]

/-- **Classification of additive preservers of mutual strong Birkhoff--James orthogonality on
finite-dimensional complex $C^*$-algebras**: let `A` be a finite-dimensional complex $C^*$-algebra
not $*$-isomorphic to `ℂ`, `ℂ × ℂ`, or `Matrix (Fin 2) (Fin 2) ℂ`, and let `Φ : A →+ A` be a
surjective additive homomorphism. Then `Φ` preserves mutual strong Birkhoff--James orthogonality
if and only if `IsStandardStrongBJPreserver Φ` holds. -/
theorem preservesMutualStrongBJ_iff_isStandardStrongBJPreserver
    {A : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A]
    (hC : IsEmpty (A ≃⋆ₐ[ℂ] ℂ)) (hCC : IsEmpty (A ≃⋆ₐ[ℂ] (ℂ × ℂ)))
    (hM2 : IsEmpty (A ≃⋆ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ))
    {Φ : A →+ A} (hsurj : Function.Surjective Φ) :
    PreservesMutualStrongBJ Φ ↔ IsStandardStrongBJPreserver Φ := by
  refine ⟨fun hΦ ↦ ?_, IsStandardStrongBJPreserver.preservesMutualStrongBJ⟩
  obtain ⟨k, n, hn, ⟨ψ⟩⟩ := exists_starAlgEquiv_pi_matrix (A := A)
  have hnotC : ¬ (k = 1 ∧ ∀ i : Fin k, n i = 1) :=
    (isEmpty_pi_matrix_starAlgEquiv_complex_iff (n := n)).mp
      ⟨fun e ↦ hC.false (ψ.trans e)⟩
  have hnotCC : ¬ (k = 2 ∧ ∀ i : Fin k, n i = 1) :=
    (isEmpty_pi_matrix_starAlgEquiv_prod_complex_iff (n := n)).mp
      ⟨fun e ↦ hCC.false (ψ.trans e)⟩
  have hnotM2 : ¬ (k = 1 ∧ ∀ i : Fin k, n i = 2) :=
    (isEmpty_pi_matrix_starAlgEquiv_matrix_two_iff (n := n)).mp
      ⟨fun e ↦ hM2.false (ψ.trans e)⟩
  let ΦB : (∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ) →+ (∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ) :=
    ψ.toAddMonoidHom.comp (Φ.comp ψ.symm.toAddMonoidHom)
  have hΦB_surj : Function.Surjective ΦB := ψ.surjective.comp (hsurj.comp ψ.symm.surjective)
  have hΦB_pres : PreservesMutualStrongBJ ΦB :=
    (preservesMutualStrongBJ_starAlgEquiv_conj_iff ψ.symm).mpr hΦ
  obtain ⟨πFin, hπFin, γ, uB, vB, JFin, hγ, hΦB_form⟩ :=
    (preservesMutualStrongBJ_iff_exists_smul_unitary_blockDagger_blockPerm
      hnotC hnotCC hnotM2 hΦB_surj).mp hΦB_pres
  let eIdeal := minimalIdealEquivFin ψ
  let π : Equiv.Perm {I : TwoSidedIdeal A // IsAtom I} := eIdeal.trans (πFin.trans eIdeal.symm)
  have hπ_finrank : ∀ I : {I : TwoSidedIdeal A // IsAtom I},
      Module.finrank ℂ ((π I : TwoSidedIdeal A).asIdeal.restrictScalars ℂ) =
        Module.finrank ℂ ((I : TwoSidedIdeal A).asIdeal.restrictScalars ℂ) := fun I ↦ by
    have hI : I = eIdeal.symm (eIdeal I) := (eIdeal.symm_apply_apply I).symm
    rw [show π I = eIdeal.symm (πFin (eIdeal I)) by simp [π]]
    conv_rhs => rw [hI]
    exact (finrank_minimalIdeal_eq_iff ψ πFin (eIdeal I)).mp (hπFin (eIdeal I))
  let b₀ : ∀ i : Fin k, OrthonormalBasis (Fin (n i)) ℂ (EuclideanSpace ℂ (Fin (n i))) :=
    fun i ↦ EuclideanSpace.basisFun (Fin (n i)) ℂ
  refine ⟨k, n, hn, ψ, b₀, π, hπ_finrank, γ, unitaryMapStarAlgEquiv ψ.symm uB,
    unitaryMapStarAlgEquiv ψ.symm vB, eIdeal ⁻¹' JFin, hγ, fun a ↦ ?_⟩
  have hperm_eq :
      blockPermStarAlgEquiv (eIdeal.symm.trans (π.trans eIdeal))
        (block_size_eq_of_finrank_minimalIdeal_eq ψ hπ_finrank) (ψ a) =
        blockPermStarAlgEquiv πFin hπFin (ψ a) :=
    funext fun i ↦ Matrix.ext fun r s ↦ pi_matrix_entry_congr (by simp [π]) (ψ a) rfl rfl
  rw [hperm_eq, Equiv.image_preimage eIdeal JFin, blockBasisDagger_basisFun_eq_blockDagger]
  have hΦa : Φ a = ψ.symm (ΦB (ψ a)) := by
    change Φ a = ψ.symm (ψ (Φ (ψ.symm (ψ a)))); rw [ψ.symm_apply_apply, ψ.symm_apply_apply]
  rw [hΦa, hΦB_form (ψ a), starAlgEquiv_map_real_smul, map_mul, map_mul]; rfl

/-- **Fixed Artin--Wedderburn and basis form of the main classification theorem**: for any
finite-dimensional complex $C^*$-algebra `A` not $*$-isomorphic to `ℂ`, `ℂ × ℂ`, or
`Matrix (Fin 2) (Fin 2) ℂ`, any Artin--Wedderburn $*$-isomorphism `ψ` (`n i ≥ 1`), any family of
orthonormal bases `b`, and any surjective additive homomorphism `Φ : A →+ A`, `Φ` preserves mutual
strong Birkhoff--James orthogonality iff `Φ` has the standard representation in `(ψ, b)`. -/
theorem preservesMutualStrongBJ_iff_exists_minimalIdeal_perm_smul_unitary
    {A : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A]
    (hC : IsEmpty (A ≃⋆ₐ[ℂ] ℂ)) (hCC : IsEmpty (A ≃⋆ₐ[ℂ] (ℂ × ℂ)))
    (hM2 : IsEmpty (A ≃⋆ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ))
    {k : ℕ} {n : Fin k → ℕ} [∀ i, NeZero (n i)]
    (ψ : A ≃⋆ₐ[ℂ] ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ)
    (b : ∀ i : Fin k, OrthonormalBasis (Fin (n i)) ℂ (EuclideanSpace ℂ (Fin (n i))))
    {Φ : A →+ A} (hsurj : Function.Surjective Φ) :
    PreservesMutualStrongBJ Φ ↔
      ∃ (π : Equiv.Perm {I : TwoSidedIdeal A // IsAtom I})
        (hπ : ∀ I : {I : TwoSidedIdeal A // IsAtom I},
          Module.finrank ℂ ((π I : TwoSidedIdeal A).asIdeal.restrictScalars ℂ) =
            Module.finrank ℂ ((I : TwoSidedIdeal A).asIdeal.restrictScalars ℂ))
        (γ : ℝ) (u v : unitary A) (J : Set {I : TwoSidedIdeal A // IsAtom I}), 0 < γ ∧ ∀ a : A,
          Φ a = γ • ((u : A) * ψ.symm (blockBasisDagger b (minimalIdealEquivFin ψ '' J)
            (blockPermStarAlgEquiv
              ((minimalIdealEquivFin ψ).symm.trans (π.trans (minimalIdealEquivFin ψ)))
              (block_size_eq_of_finrank_minimalIdeal_eq ψ hπ) (ψ a))) * (v : A)) :=
  (preservesMutualStrongBJ_iff_isStandardStrongBJPreserver hC hCC hM2 hsurj).trans
    (isStandardStrongBJPreserver_iff_of_starAlgEquiv ψ b)

/-- On any finite-dimensional complex $C^*$-algebra `A` not $*$-isomorphic to `ℂ`, `ℂ × ℂ`, or
`Matrix (Fin 2) (Fin 2) ℂ`, a surjective additive homomorphism `Φ : A →+ A` preserves strong
Birkhoff--James orthogonality iff it preserves mutual strong Birkhoff--James orthogonality. -/
theorem preservesStrongBJ_iff_preservesMutualStrongBJ
    {A : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A]
    (hC : IsEmpty (A ≃⋆ₐ[ℂ] ℂ)) (hCC : IsEmpty (A ≃⋆ₐ[ℂ] (ℂ × ℂ)))
    (hM2 : IsEmpty (A ≃⋆ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ))
    {Φ : A →+ A} (hsurj : Function.Surjective Φ) :
    PreservesStrongBJ Φ ↔ PreservesMutualStrongBJ Φ :=
  ⟨PreservesStrongBJ.preservesMutualStrongBJ, fun hΦ ↦
    ((preservesMutualStrongBJ_iff_isStandardStrongBJPreserver hC hCC hM2 hsurj).mp
      hΦ).preservesStrongBJ⟩

/-- **Classification of additive preservers of strong Birkhoff--James orthogonality on
finite-dimensional complex $C^*$-algebras**: under the same dimension exclusions on `A`, a
surjective additive homomorphism `Φ : A →+ A` preserves strong Birkhoff--James orthogonality if and
only if `IsStandardStrongBJPreserver Φ` holds. -/
theorem preservesStrongBJ_iff_isStandardStrongBJPreserver
    {A : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A]
    (hC : IsEmpty (A ≃⋆ₐ[ℂ] ℂ)) (hCC : IsEmpty (A ≃⋆ₐ[ℂ] (ℂ × ℂ)))
    (hM2 : IsEmpty (A ≃⋆ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ))
    {Φ : A →+ A} (hsurj : Function.Surjective Φ) :
    PreservesStrongBJ Φ ↔ IsStandardStrongBJPreserver Φ :=
  (preservesStrongBJ_iff_preservesMutualStrongBJ hC hCC hM2 hsurj).trans
    (preservesMutualStrongBJ_iff_isStandardStrongBJPreserver hC hCC hM2 hsurj)

/-- **Non-degenerate multi-block joint inhabitation witness**: the $5$-dimensional non-commutative
complex $C^*$-algebra `ℂ × Matrix (Fin 2) (Fin 2) ℂ` satisfies all three non-isomorphism hypotheses
of the main theorem and admits an explicit non-`ℂ`-linear additive surjection `Φ` (acting as
`(2 : ℝ) • z` on `ℂ` and `(2 : ℝ) • M.map (starRingEnd ℂ)` on `M_2(ℂ)`) satisfying
`PreservesStrongBJ Φ`, `PreservesMutualStrongBJ Φ`, and `IsStandardStrongBJPreserver Φ`. -/
theorem exists_nontrivial_preserver_prod_complex_matrixTwo :
    IsEmpty ((ℂ × Matrix (Fin 2) (Fin 2) ℂ) ≃⋆ₐ[ℂ] ℂ) ∧
      IsEmpty ((ℂ × Matrix (Fin 2) (Fin 2) ℂ) ≃⋆ₐ[ℂ] (ℂ × ℂ)) ∧
      IsEmpty ((ℂ × Matrix (Fin 2) (Fin 2) ℂ) ≃⋆ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) ∧
      ∃ Φ : (ℂ × Matrix (Fin 2) (Fin 2) ℂ) →+ (ℂ × Matrix (Fin 2) (Fin 2) ℂ),
        Φ (Complex.I • ((0 : ℂ), (1 : Matrix (Fin 2) (Fin 2) ℂ))) ≠
          Complex.I • Φ ((0 : ℂ), (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
        Function.Surjective Φ ∧ PreservesStrongBJ Φ ∧
        PreservesMutualStrongBJ Φ ∧ IsStandardStrongBJPreserver Φ := by
  have hdim_A : Module.finrank ℂ (ℂ × Matrix (Fin 2) (Fin 2) ℂ) = 5 := by
    simp [Module.finrank_prod, Module.finrank_matrix, Module.finrank_self]
  have hC : IsEmpty ((ℂ × Matrix (Fin 2) (Fin 2) ℂ) ≃⋆ₐ[ℂ] ℂ) := ⟨fun e ↦ by
    have h := LinearEquiv.finrank_eq e.toAlgEquiv.toLinearEquiv
    rw [hdim_A, Module.finrank_self] at h; omega⟩
  have hCC : IsEmpty ((ℂ × Matrix (Fin 2) (Fin 2) ℂ) ≃⋆ₐ[ℂ] (ℂ × ℂ)) := ⟨fun e ↦ by
    have h := LinearEquiv.finrank_eq e.toAlgEquiv.toLinearEquiv
    rw [hdim_A, Module.finrank_prod, Module.finrank_self] at h; omega⟩
  have hM2 : IsEmpty ((ℂ × Matrix (Fin 2) (Fin 2) ℂ) ≃⋆ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) := ⟨fun e ↦ by
    have h := LinearEquiv.finrank_eq e.toAlgEquiv.toLinearEquiv
    rw [hdim_A, Module.finrank_matrix, Module.finrank_self] at h; simp at h⟩
  let ψ₀ : ℂ × Matrix (Fin 2) (Fin 2) ℂ ≃+* ℂ × Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun p ↦ (p.1, p.2.map (starRingEnd ℂ))
      invFun := fun p ↦ (p.1, p.2.map (starRingEnd ℂ))
      left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp
      right_inv := fun ⟨_, _⟩ ↦ by ext <;> simp
      map_mul' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ by
        ext
        · rfl
        · rename_i r s; simp [Matrix.mul_apply]
      map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ by ext <;> simp }
  let Φ : (ℂ × Matrix (Fin 2) (Fin 2) ℂ) →+ (ℂ × Matrix (Fin 2) (Fin 2) ℂ) :=
    { toFun := fun p ↦ (2 : ℝ) • ψ₀ p
      map_zero' := by simp
      map_add' := fun p q ↦ by simp [smul_add] }
  have hnonlin : Φ (Complex.I • ((0 : ℂ), (1 : Matrix (Fin 2) (Fin 2) ℂ))) ≠
      Complex.I • Φ ((0 : ℂ), (1 : Matrix (Fin 2) (Fin 2) ℂ)) := fun h ↦ by
    have h2 := congrFun (congrFun (congrArg Prod.snd h) 0) 0
    simp only [Φ, ψ₀, AddMonoidHom.coe_mk, ZeroHom.coe_mk, RingEquiv.coe_mk, Equiv.coe_fn_mk,
      Prod.smul_snd] at h2
    change ((2 : ℝ) • (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)).map (starRingEnd ℂ)) 0 0 =
      (Complex.I • ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ).map (starRingEnd ℂ))) 0 0 at h2
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply_eq, Complex.conj_I, map_one,
      mul_one, Complex.real_smul, Complex.ofReal_ofNat, smul_eq_mul] at h2
    exact mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) Complex.I_ne_zero (by linear_combination -h2)
  have hsurj : Function.Surjective Φ := fun x ↦ ⟨ψ₀.symm ((2⁻¹ : ℝ) • x), by
    change (2 : ℝ) • ψ₀ (ψ₀.symm ((2⁻¹ : ℝ) • x)) = x
    rw [ψ₀.apply_symm_apply, smul_smul]; norm_num⟩
  have hψ₀_iso : Isometry ψ₀ := AddMonoidHomClass.isometry_of_norm ψ₀ fun ⟨z, M⟩ ↦ by
    simp [ψ₀, Prod.norm_def, Matrix.l2_opNorm_map_star]
  have hstrong : PreservesStrongBJ Φ :=
    (preservesStrongBJ_smul_pos two_pos).comp (preservesStrongBJ_ringEquiv ψ₀ hψ₀_iso)
  exact ⟨hC, hCC, hM2, Φ, hnonlin, hsurj, hstrong, hstrong.preservesMutualStrongBJ,
    (preservesStrongBJ_iff_isStandardStrongBJPreserver hC hCC hM2 hsurj).mp hstrong⟩

end AbstractMainTheorem

end Papers.arxiv_2605_08096
