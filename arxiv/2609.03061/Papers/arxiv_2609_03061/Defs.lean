module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain E. Cappell, Edward Y. Miller,
   "Maslov Indicies In Symplectic Geometry Revisited", arXiv:2609.03061,
   https://arxiv.org/abs/2609.03061. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.Matrix.Exponential.Log
public import TauCeti.Analysis.Matrix.Rpow
public import TauCeti.Analysis.Matrix.UnitaryGroup.Maslov
public import TauCeti.Geometry.Symplectic.Lagrangian.Basic
public import TauCeti.LinearAlgebra.Matrix.Realify
public import TauCeti.LinearAlgebra.TotallyReal.Euclidean

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.LinearAlgebra.Matrix.OfReal
import TauCeti.LinearAlgebra.SymplecticGroup
import TauCeti.Topology.Algebra.Matrix.Realify

/-!
# Symplectic-Unitary Retraction, Lagrangian Grassmannian, and Algebraic Iwasawa Decomposition

This module formalizes the foundational symplectic, unitary, and Lagrangian constructions and the
algebraic retraction and decomposition theorems from Sylvain E. Cappell and Edward Y. Miller,
*Maslov Indicies In Symplectic Geometry Revisited* (`arXiv:2609.03061v1`), under standard Lean
axioms:

* Standard symplectic matrix `symplecticJ`, symplectic pairing `symplecticPairing` and
  `stdSymplecticFormSum`, and the complex identification `realSumToComplex` (Section 2).
* The unitary inclusion `unitaryInclusion` ($K : U(n) \hookrightarrow \mathrm{Sp}(2n, \mathbb{R})$)
  via `Matrix.realify`, the orthogonal inclusion `orthogonalToUnitary` ($O(n) \hookrightarrow
  U(n)$), the reference Lagrangian `refLagrangian` ($L_0 = \mathbb{R}^n \oplus 0$), the transitive
  action `symplecticAct`, the homogeneous description $U(n) / O(n) \cong
  \mathrm{Lag}(\mathbb{R}^{2n})$, and the Souriau embedding `lagrangianSouriau` (Section 2).
* The Gram block `gramBlock` ($D[M] = a^t a + c^t c$), the unitary retraction `unitaryRetract`
  ($G[M] = (a + i c)(a^t a + c^t c)^{-1/2}$), Lemma 1.1
  (`symplecticAct_unitaryInclusion_unitaryRetract`, `forall_unitary_act_eq_iff`,
  `finrank_ker_toBlocks₂₁_eq`), and Theorem 5.1 (`unitaryRetract_unitaryInclusion`,
  `iwasawa_decomposition`, `isSymm_symmShearBlock`, `iwasawaDeform`).
-/

public section

noncomputable section

namespace Papers.arxiv_2609_03061

open Matrix
open scoped ComplexOrder ContDiff MatrixOrder Matrix.Norms.L2Operator

/-- Real normed algebra structure on square real matrices via the `ℓ²` operator norm. -/
local instance instL2OpNormedAlgebraReal {n : Type*} [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℝ) :=
  Matrix.l2OpNormedAlgebraReal

/-- Real normed algebra structure on square complex matrices via the `ℓ²` operator norm. -/
local instance instL2OpNormedAlgebraComplex {n : Type*} [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℂ) :=
  Matrix.l2OpNormedAlgebraReal

/-! ### Standard symplectic matrix and pairing -/

/-- The standard skew-symmetric block matrix `fromBlocks 0 1 (-1) 0` on `n ⊕ n`. -/
def symplecticJ (n : Type*) [DecidableEq n] (R : Type*) [CommRing R] :
    Matrix (n ⊕ n) (n ⊕ n) R :=
  Matrix.fromBlocks 0 1 (-1) 0

@[simp]
theorem symplecticJ_eq_neg_J (n : Type*) [DecidableEq n] (R : Type*) [CommRing R] :
    symplecticJ n R = -Matrix.J n R := by
  simp [symplecticJ, Matrix.J, Matrix.fromBlocks_neg]

theorem symplecticJ_transpose (n : Type*) [DecidableEq n] (R : Type*) [CommRing R] :
    (symplecticJ n R)ᵀ = -symplecticJ n R := by
  rw [symplecticJ_eq_neg_J, transpose_neg, J_transpose, neg_neg]

theorem symplecticJ_sq (n : Type*) [Fintype n] [DecidableEq n] (R : Type*) [CommRing R] :
    symplecticJ n R * symplecticJ n R = -1 := by
  rw [symplecticJ_eq_neg_J, neg_mul_neg, J_squared]

theorem symplecticJ_inv (n : Type*) [Fintype n] [DecidableEq n] (R : Type*) [CommRing R] :
    (symplecticJ n R)⁻¹ = -symplecticJ n R :=
  Matrix.inv_eq_right_inv (by rw [Matrix.mul_neg, symplecticJ_sq, neg_neg])

theorem mem_symplecticGroup_iff_symplecticJ {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {M : Matrix (n ⊕ n) (n ⊕ n) R} :
    M ∈ Matrix.symplecticGroup n R ↔ Mᵀ * symplecticJ n R * M = symplecticJ n R := by
  rw [SymplecticGroup.mem_iff', symplecticJ_eq_neg_J, Matrix.mul_neg, Matrix.neg_mul, neg_inj]

theorem mem_symplecticGroup_iff_mul_symplecticJ {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] {M : Matrix (n ⊕ n) (n ⊕ n) R} :
    M ∈ Matrix.symplecticGroup n R ↔ M * symplecticJ n R * Mᵀ = symplecticJ n R := by
  rw [SymplecticGroup.mem_iff, symplecticJ_eq_neg_J, Matrix.mul_neg, Matrix.neg_mul, neg_inj]

private theorem symplecticJ_mulVec_inl {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (w : n ⊕ n → R) (i : n) : (symplecticJ n R *ᵥ w) (.inl i) = w (.inr i) := by
  simp [symplecticJ, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

private theorem symplecticJ_mulVec_inr {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (w : n ⊕ n → R) (i : n) : (symplecticJ n R *ᵥ w) (.inr i) = -w (.inl i) := by
  simp [symplecticJ, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

/-- The standard symplectic bilinear pairing `(v, w) ↦ v ⬝ᵥ (symplecticJ n ℝ *ᵥ w)` on
`n ⊕ n → ℝ`. -/
def symplecticPairing (n : Type*) [Fintype n] [DecidableEq n] :
    LinearMap.BilinForm ℝ (n ⊕ n → ℝ) :=
  (symplecticJ n ℝ).toBilin'

@[simp]
theorem symplecticPairing_apply {n : Type*} [Fintype n] [DecidableEq n] (v w : n ⊕ n → ℝ) :
    symplecticPairing n v w = v ⬝ᵥ (symplecticJ n ℝ *ᵥ w) := by
  exact Matrix.toBilin'_apply' (symplecticJ n ℝ) v w

theorem symplecticPairing_eq_sum {n : Type*} [Fintype n] [DecidableEq n] (v w : n ⊕ n → ℝ) :
    symplecticPairing n v w = ∑ i : n, (v (.inl i) * w (.inr i) - v (.inr i) * w (.inl i)) := by
  rw [symplecticPairing_apply, dotProduct, Fintype.sum_sum_type]
  simp only [symplecticJ_mulVec_inl, symplecticJ_mulVec_inr, mul_neg, ← Finset.sum_add_distrib,
    sub_eq_add_neg]

/-- The standard symplectic form on `n ⊕ n → ℝ` induced by `symplecticPairing`. -/
def stdSymplecticFormSum (n : Type*) [Fintype n] [DecidableEq n] :
    TauCeti.SymplecticForm (n ⊕ n → ℝ) where
  toBilinForm := symplecticPairing n
  isAlt v := by
    change symplecticPairing n v v = 0
    rw [symplecticPairing_eq_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by ring
  nondegenerate := by
    rw [symplecticPairing, LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero,
      symplecticJ_eq_neg_J]
    exact (SymplecticGroup.symplectic_det
      (SymplecticGroup.neg_mem (SymplecticGroup.J_mem n ℝ))).ne_zero

theorem stdSymplecticFormSum_apply {n : Type*} [Fintype n] [DecidableEq n] (v w : n ⊕ n → ℝ) :
    stdSymplecticFormSum n v w = symplecticPairing n v w := by rfl

@[simp]
theorem stdSymplecticFormSum_toBilinForm (n : Type*) [Fintype n] [DecidableEq n] :
    (stdSymplecticFormSum n).toBilinForm = symplecticPairing n := by rfl

/-! ### Complex identification of `ℝ^{2n}` with `ℂ^n` -/

/-- The ℝ-linear identification `(n ⊕ n → ℝ) ≃ₗ[ℝ] (n → ℂ)` sending `(x, y)` to `x + i y`. -/
def realSumToComplex (n : Type*) : (n ⊕ n → ℝ) ≃ₗ[ℝ] (n → ℂ) where
  toFun v i := (v (.inl i) : ℂ) + (v (.inr i) : ℂ) * Complex.I
  map_add' u v := by ext i; simp; ring
  map_smul' r v := by ext i; simp [Complex.real_smul]; ring
  invFun z := Sum.elim (fun i ↦ (z i).re) (fun i ↦ (z i).im)
  left_inv v := by ext (_ | _) <;> simp
  right_inv z := by ext i; exact Complex.re_add_im (z i)

@[simp]
theorem realSumToComplex_apply {n : Type*} (v : n ⊕ n → ℝ) (i : n) :
    realSumToComplex n v i = (v (.inl i) : ℂ) + (v (.inr i) : ℂ) * Complex.I := by rfl

@[simp]
theorem realSumToComplex_symm_apply_inl {n : Type*} (z : n → ℂ) (i : n) :
    (realSumToComplex n).symm z (.inl i) = (z i).re := by rfl

@[simp]
theorem realSumToComplex_symm_apply_inr {n : Type*} (z : n → ℂ) (i : n) :
    (realSumToComplex n).symm z (.inr i) = (z i).im := by rfl

/-- The ℝ-linear identification `(n ⊕ n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℂ n` via `realSumToComplex`. -/
def realSumToEuclidean (n : Type*) : (n ⊕ n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℂ n :=
  (realSumToComplex n).trans (WithLp.linearEquiv 2 ℝ (n → ℂ)).symm

@[simp]
theorem realSumToEuclidean_apply {n : Type*} (v : n ⊕ n → ℝ) (i : n) :
    realSumToEuclidean n v i = realSumToComplex n v i := by rfl

theorem symplecticPairing_eq_im_sum {n : Type*} [Fintype n] [DecidableEq n] (v w : n ⊕ n → ℝ) :
    symplecticPairing n v w = (∑ i, star (realSumToComplex n v i) * realSumToComplex n w i).im := by
  rw [symplecticPairing_eq_sum, Complex.im_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Complex.mul_im, Complex.add_im, Complex.add_re, Complex.mul_re]; ring

theorem re_sum_star_realSumToComplex {n : Type*} [Fintype n] (v w : n ⊕ n → ℝ) :
    (∑ i, star (realSumToComplex n v i) * realSumToComplex n w i).re = v ⬝ᵥ w := by
  rw [Complex.re_sum, dotProduct, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im]

theorem symplecticPairing_eq_im_inner {n : Type*} [Fintype n] [DecidableEq n] (v w : n ⊕ n → ℝ) :
    symplecticPairing n v w = (inner ℂ (realSumToEuclidean n v) (realSumToEuclidean n w)).im := by
  rw [symplecticPairing_eq_im_sum, PiLp.inner_apply, Complex.im_sum, Complex.im_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Complex.mul_im]; ring

theorem realSumToComplex_neg_symplecticJ_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    (v : n ⊕ n → ℝ) :
    realSumToComplex n ((-symplecticJ n ℝ) *ᵥ v) = Complex.I • realSumToComplex n v := by
  ext i
  simp only [Matrix.neg_mulVec, Pi.neg_apply, realSumToComplex_apply, symplecticJ_mulVec_inl,
    symplecticJ_mulVec_inr, neg_neg, Complex.ofReal_neg, Pi.smul_apply, smul_eq_mul]
  linear_combination -(v (.inr i) : ℂ) * Complex.I_sq

theorem realSumToComplex_realify_mulVec {n : Type*} [Fintype n] (A : Matrix n n ℂ)
    (v : n ⊕ n → ℝ) :
    realSumToComplex n (A.realify *ᵥ v) = A *ᵥ realSumToComplex n v := by
  ext i
  simp only [realSumToComplex_apply, mulVec, dotProduct, Fintype.sum_sum_type,
    realify_apply_inl_inl, realify_apply_inl_inr, realify_apply_inr_inl, realify_apply_inr_inr,
    RCLike.re_eq_complex_re, RCLike.im_eq_complex_im, Complex.ofReal_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hA : A i j = ((A i j).re : ℂ) + ((A i j).im : ℂ) * Complex.I :=
    (Complex.re_add_im (A i j)).symm
  push_cast
  conv_rhs => rw [hA]
  linear_combination -((A i j).im : ℂ) * (v (.inr j) : ℂ) * Complex.I_sq

private theorem map_ofReal_mul {m l p : Type*} [Fintype l] (A : Matrix m l ℝ) (B : Matrix l p ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

/-! ### Unitary and orthogonal inclusions -/

section Inclusions

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The monoid inclusion $K : U(n) \hookrightarrow \mathrm{Sp}(2n, \mathbb{R})$ induced by
`Matrix.realify`, sending `X + i Y` to `fromBlocks X (-Y) Y X`. -/
def unitaryInclusion : Matrix.unitaryGroup n ℂ →* Matrix.symplecticGroup n ℝ where
  toFun A := ⟨(A : Matrix n n ℂ).realify, Matrix.realify_mem_symplecticGroup_iff.2 A.2⟩
  map_one' := Subtype.ext Matrix.realify_one
  map_mul' A B := Subtype.ext (Matrix.realify_mul (A : Matrix n n ℂ) (B : Matrix n n ℂ))

@[simp]
theorem coe_unitaryInclusion (A : Matrix.unitaryGroup n ℂ) :
    (unitaryInclusion A : Matrix (n ⊕ n) (n ⊕ n) ℝ) = (A : Matrix n n ℂ).realify := by rfl

theorem continuous_unitaryInclusion : Continuous (unitaryInclusion (n := n)) :=
  Continuous.subtype_mk
    ((Matrix.isClosedEmbedding_realify (m := n) (n := n) (𝕜 := ℂ)).continuous.comp
      continuous_subtype_val) _

theorem unitaryInclusion_injective : Function.Injective (unitaryInclusion (n := n)) :=
  fun _ _ h ↦ Subtype.ext (Matrix.realify_injective (congrArg Subtype.val h))

theorem mem_range_unitaryInclusion_iff {M : Matrix.symplecticGroup n ℝ} :
    M ∈ Set.range (unitaryInclusion (n := n)) ↔
      (M : Matrix (n ⊕ n) (n ⊕ n) ℝ) ∈ Matrix.orthogonalGroup (n ⊕ n) ℝ := by
  refine ⟨fun ⟨A, hA⟩ ↦ hA ▸ Matrix.realify_mem_orthogonalGroup_iff.2 A.2, fun hO ↦ ?_⟩
  have hcomm := SymplecticGroup.commute_J_of_mem_orthogonalGroup M.2 hO
  have hMfb := M.1.fromBlocks_toBlocks.symm
  have hJ : Matrix.J n ℝ *
      fromBlocks M.1.toBlocks₁₁ M.1.toBlocks₁₂ M.1.toBlocks₂₁ M.1.toBlocks₂₂ =
      fromBlocks M.1.toBlocks₁₁ M.1.toBlocks₁₂ M.1.toBlocks₂₁ M.1.toBlocks₂₂ * Matrix.J n ℝ := by
    rw [← hMfb]; exact hcomm.eq
  simp only [Matrix.J, fromBlocks_multiply, Matrix.zero_mul, Matrix.neg_mul, Matrix.one_mul,
    Matrix.mul_zero, Matrix.mul_neg, Matrix.mul_one, zero_add, add_zero] at hJ
  have h12 : M.1.toBlocks₁₂ = -M.1.toBlocks₂₁ := (congrArg toBlocks₁₁ hJ).symm
  have h22 : M.1.toBlocks₂₂ = M.1.toBlocks₁₁ := (congrArg toBlocks₂₁ hJ).symm
  let A : Matrix n n ℂ :=
    M.1.toBlocks₁₁.map Complex.ofReal + Complex.I • M.1.toBlocks₂₁.map Complex.ofReal
  have hreal : A.realify = M.1 := by
    ext (i | i) (j | j)
    · simp [A, realify_apply_inl_inl, toBlocks₁₁]
    · simpa [A, realify_apply_inl_inr, toBlocks₁₂, toBlocks₂₁] using
        (congrFun (congrFun h12 i) j).symm
    · simp [A, realify_apply_inr_inl, toBlocks₂₁]
    · simpa [A, realify_apply_inr_inr, toBlocks₂₂, toBlocks₁₁] using
        (congrFun (congrFun h22 i) j).symm
  exact ⟨⟨A, Matrix.realify_mem_orthogonalGroup_iff.1 (hreal.symm ▸ hO)⟩, Subtype.ext hreal⟩

/-- The natural monoid inclusion $O(n) \hookrightarrow U(n)$ given by extending scalars from `ℝ`
to `ℂ`. -/
def orthogonalToUnitary : Matrix.orthogonalGroup n ℝ →* Matrix.unitaryGroup n ℂ where
  toFun w := ⟨(w : Matrix n n ℝ).map Complex.ofReal, Matrix.map_ofReal_mem_unitaryGroup w.2⟩
  map_one' := Subtype.ext (Matrix.map_one Complex.ofReal rfl Complex.ofReal_one)
  map_mul' u v := Subtype.ext (map_ofReal_mul u.1 v.1)

@[simp]
theorem coe_orthogonalToUnitary (w : Matrix.orthogonalGroup n ℝ) :
    (orthogonalToUnitary w : Matrix n n ℂ) = (w : Matrix n n ℝ).map Complex.ofReal := by rfl

theorem orthogonalToUnitary_injective : Function.Injective (orthogonalToUnitary (n := n)) := by
  intro u v h
  refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
  simpa [coe_orthogonalToUnitary] using congrFun (congrFun (congrArg Subtype.val h) i) j

end Inclusions

/-! ### Reference Lagrangian, group action, and Souriau embedding -/

/-- The reference Lagrangian subspace $L_0 = \mathbb{R}^n \oplus 0 \subseteq \mathbb{R}^{2n}$. -/
def refLagrangian (n : Type*) : Submodule ℝ (n ⊕ n → ℝ) where
  carrier := {v | ∀ i, v (.inr i) = 0}
  add_mem' hv hw i := by simp [hv i, hw i]
  zero_mem' _ := rfl
  smul_mem' _ _ hv i := by simp [hv i]

@[simp]
theorem mem_refLagrangian {n : Type*} {v : n ⊕ n → ℝ} :
    v ∈ refLagrangian n ↔ ∀ i, v (.inr i) = 0 :=
  Iff.rfl

private def refLagrangianEquiv (n : Type*) : (n → ℝ) ≃ₗ[ℝ] refLagrangian n where
  toFun x := ⟨Sum.elim x 0, fun _ ↦ rfl⟩
  map_add' _ _ := by ext (_ | _) <;> simp
  map_smul' _ _ := by ext (_ | _) <;> simp
  invFun v i := v.1 (.inl i)
  left_inv _ := by ext; rfl
  right_inv v := by ext (i | i); exacts [rfl, (v.2 i).symm]

@[simp]
theorem finrank_refLagrangian (n : Type*) [Fintype n] :
    Module.finrank ℝ (refLagrangian n) = Fintype.card n := by
  rw [← (refLagrangianEquiv n).finrank_eq, Module.finrank_pi]

theorem isLagrangian_refLagrangian (n : Type*) [Fintype n] [DecidableEq n] :
    (stdSymplecticFormSum n).IsLagrangian (refLagrangian n) := by
  refine TauCeti.SymplecticForm.IsIsotropic.isLagrangian_of_finrank ?_ ?_
  · rw [TauCeti.SymplecticForm.isIsotropic_iff]
    intro v hv w hw
    change symplecticPairing n v w = 0
    rw [symplecticPairing_eq_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [hv i, hw i]
  · rw [finrank_refLagrangian, Module.finrank_pi, Fintype.card_sum, two_mul]

theorem map_realSumToComplex_refLagrangian (n : Type*) :
    (realSumToComplex n) '' (refLagrangian n : Set (n ⊕ n → ℝ)) =
      {z : n → ℂ | ∀ i, (z i).im = 0} := by
  ext z
  refine ⟨fun ⟨v, hv, h⟩ i ↦ by subst h; simp [hv i], fun hz ↦ ?_⟩
  exact ⟨(realSumToComplex n).symm z, fun i ↦ hz i, (realSumToComplex n).apply_symm_apply z⟩

theorem map_realSumToEuclidean_refLagrangian (n : Type*) :
    (refLagrangian n).map (realSumToEuclidean n).toLinearMap = TauCeti.realSubspace n := by
  ext z
  simp only [Submodule.mem_map, mem_refLagrangian, TauCeti.mem_realSubspace,
    LinearEquiv.coe_coe]
  refine ⟨fun ⟨v, hv, h⟩ i ↦ by subst h; simp [hv i], fun hz ↦ ?_⟩
  exact ⟨(realSumToEuclidean n).symm z, hz, (realSumToEuclidean n).apply_symm_apply z⟩

/-- Linear action of a `(n ⊕ n) × (n ⊕ n)` real matrix on subspaces of `n ⊕ n → ℝ`. -/
def symplecticAct {n : Type*} [Fintype n] (M : Matrix (n ⊕ n) (n ⊕ n) ℝ)
    (L : Submodule ℝ (n ⊕ n → ℝ)) : Submodule ℝ (n ⊕ n → ℝ) :=
  L.map M.mulVecLin

theorem mem_symplecticAct {n : Type*} [Fintype n] {M : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    {L : Submodule ℝ (n ⊕ n → ℝ)} {w : n ⊕ n → ℝ} :
    w ∈ symplecticAct M L ↔ ∃ v ∈ L, M *ᵥ v = w := by rfl

@[simp]
theorem symplecticAct_one {n : Type*} [Fintype n] [DecidableEq n]
    (L : Submodule ℝ (n ⊕ n → ℝ)) :
    symplecticAct (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) L = L := by
  ext v; simp [symplecticAct]

theorem symplecticAct_mul {n : Type*} [Fintype n] (M N : Matrix (n ⊕ n) (n ⊕ n) ℝ)
    (L : Submodule ℝ (n ⊕ n → ℝ)) :
    symplecticAct (M * N) L = symplecticAct M (symplecticAct N L) := by
  rw [symplecticAct, symplecticAct, symplecticAct, ← Submodule.map_comp]
  congr 1; ext v; simp [mulVec_mulVec]

section LagrangianGrassmannian

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem symplecticPairing_mulVec {M : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hM : M ∈ Matrix.symplecticGroup n ℝ) (v w : n ⊕ n → ℝ) :
    symplecticPairing n (M *ᵥ v) (M *ᵥ w) = symplecticPairing n v w := by
  calc
    symplecticPairing n (M *ᵥ v) (M *ᵥ w) = v ⬝ᵥ ((Mᵀ * symplecticJ n ℝ * M) *ᵥ w) := by
      rw [symplecticPairing_apply, dotProduct_mulVec, ← vecMul_transpose M v, vecMul_vecMul,
        ← dotProduct_mulVec, mulVec_mulVec]
    _ = symplecticPairing n v w := by
      rw [mem_symplecticGroup_iff_symplecticJ.1 hM, symplecticPairing_apply]

theorem isLagrangian_symplecticAct {M : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hM : M ∈ Matrix.symplecticGroup n ℝ) {L : Submodule ℝ (n ⊕ n → ℝ)}
    (hL : (stdSymplecticFormSum n).IsLagrangian L) :
    (stdSymplecticFormSum n).IsLagrangian (symplecticAct M L) := by
  have hinj : Function.Injective M.mulVecLin :=
    Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det M).2
      (SymplecticGroup.symplectic_det hM))
  refine TauCeti.SymplecticForm.IsIsotropic.isLagrangian_of_finrank ?_ ?_
  · rw [TauCeti.SymplecticForm.isIsotropic_iff]
    rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
    change symplecticPairing n (M *ᵥ v) (M *ᵥ w) = 0
    rw [symplecticPairing_mulVec hM]
    exact hL.symplecticForm_apply_eq_zero hv hw
  · rw [symplecticAct, ← (Submodule.equivMapOfInjective M.mulVecLin hinj L).finrank_eq]
    exact hL.two_mul_finrank

private theorem map_realSumToEuclidean_symplecticAct_realify (A : Matrix n n ℂ) :
    (symplecticAct A.realify (refLagrangian n)).map (realSumToEuclidean n).toLinearMap =
      A.realImage := by
  have hmul (v : n ⊕ n → ℝ) :
      toEuclideanCLM (𝕜 := ℂ) A (realSumToEuclidean n v) =
        realSumToEuclidean n (A.realify *ᵥ v) := by
    ext i
    rw [toEuclideanCLM_apply_apply, realSumToEuclidean_apply, realSumToComplex_realify_mulVec]
    simp [mulVec, dotProduct]
  ext z
  rw [Matrix.mem_realImage, ← map_realSumToEuclidean_refLagrangian]
  simp only [Submodule.mem_map, symplecticAct, LinearEquiv.coe_coe, mulVecLin_apply]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨realSumToEuclidean n v, ⟨v, hv, rfl⟩, hmul v⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨A.realify *ᵥ v, ⟨v, hv, rfl⟩, (hmul v).symm⟩

theorem exists_unitary_symplecticAct_refLagrangian {L : Submodule ℝ (n ⊕ n → ℝ)}
    (hL : (stdSymplecticFormSum n).IsLagrangian L) :
    ∃ A : Matrix.unitaryGroup n ℂ, symplecticAct (unitaryInclusion A) (refLagrangian n) = L := by
  let eEuc := (WithLp.linearEquiv 2 ℝ (n ⊕ n → ℝ)).symm
  let L' : Submodule ℝ (EuclideanSpace ℝ (n ⊕ n)) := L.map eEuc.toLinearMap
  have hdim : Module.finrank ℝ L' = Fintype.card n := by
    have h2 := hL.two_mul_finrank
    rw [Module.finrank_pi, Fintype.card_sum, ← two_mul] at h2
    rw [eEuc.finrank_map_eq L]
    omega
  let b : OrthonormalBasis n ℝ L' :=
    (stdOrthonormalBasis ℝ L').reindex (Fintype.equivOfCardEq (by simp [hdim]))
  let f : n → (n ⊕ n → ℝ) := fun j ↦ eEuc.symm (b j : EuclideanSpace ℝ (n ⊕ n))
  have hf_mem (j : n) : f j ∈ L := by
    obtain ⟨v, hv, hve⟩ := (b j).2
    have hv' : f j = v := by dsimp [f]; rw [← hve]; exact eEuc.symm_apply_apply v
    rw [hv']; exact hv
  have hf_dot (i j : n) : f i ⬝ᵥ f j = if i = j then 1 else 0 := by
    have hij : inner ℝ (b i) (b j) = if i = j then 1 else 0 := by
      by_cases h : i = j
      · subst h; simp [b.orthonormal.1 i]
      · simp [h, b.orthonormal.2 h]
    rw [← hij, Submodule.coe_inner, PiLp.inner_apply, dotProduct]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change f i x * f j x = f j x * f i x
    exact mul_comm _ _
  let A : Matrix n n ℂ := Matrix.of fun k j ↦ realSumToComplex n (f j) k
  have hAU : A ∈ Matrix.unitaryGroup n ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    change Aᴴ * A = 1
    ext i j
    have hsum : (Aᴴ * A) i j =
        ∑ k, star (realSumToComplex n (f i) k) * realSumToComplex n (f j) k := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, A]
    rw [hsum]
    apply Complex.ext
    · rw [re_sum_star_realSumToComplex, hf_dot]
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    · have h0 := hL.symplecticForm_apply_eq_zero (hf_mem i) (hf_mem j)
      rw [stdSymplecticFormSum_apply] at h0
      rw [← symplecticPairing_eq_im_sum, h0]
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hmul_sum (c : n → ℝ) : A.realify *ᵥ Sum.elim c 0 = ∑ j, c j • f j := by
    apply (realSumToComplex n).injective
    rw [realSumToComplex_realify_mulVec, map_sum]
    ext k
    simp only [A, mulVec, dotProduct, Matrix.of_apply, realSumToComplex_apply, Sum.elim_inl,
      Sum.elim_inr, Finset.sum_apply, Pi.smul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [smul_eq_mul, Complex.ofReal_mul]; ring
  refine ⟨⟨A, hAU⟩, le_antisymm ?_ ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    have hv_eq : v = Sum.elim (v ∘ Sum.inl) 0 := by ext (j | j); exacts [rfl, hv j]
    rw [coe_unitaryInclusion, mulVecLin_apply, hv_eq, hmul_sum]
    exact Submodule.sum_mem L fun j _ ↦ L.smul_mem _ (hf_mem j)
  · intro w hw
    let c : n → ℝ := fun j ↦ b.repr ⟨eEuc w, ⟨w, hw, rfl⟩⟩ j
    have hbw : ∑ j, c j • (b j : EuclideanSpace ℝ (n ⊕ n)) = eEuc w := by
      simpa [c] using congrArg Subtype.val (b.sum_repr ⟨eEuc w, ⟨w, hw, rfl⟩⟩)
    have hfw : ∑ j, c j • f j = w := by
      simpa [f, map_sum, map_smul] using congrArg eEuc.symm hbw
    exact ⟨Sum.elim c 0, fun _ ↦ rfl, by rw [coe_unitaryInclusion, mulVecLin_apply, hmul_sum, hfw]⟩

theorem symplecticAct_unitaryInclusion_eq_iff (A B : Matrix.unitaryGroup n ℂ) :
    symplecticAct (unitaryInclusion A) (refLagrangian n) =
        symplecticAct (unitaryInclusion B) (refLagrangian n) ↔
      ∃ w : Matrix.orthogonalGroup n ℝ, B = A * orthogonalToUnitary w := by
  constructor
  · intro h
    have hImg : (A : Matrix n n ℂ).realImage = (B : Matrix n n ℂ).realImage := by
      rw [← map_realSumToEuclidean_symplecticAct_realify,
        ← map_realSumToEuclidean_symplecticAct_realify]
      exact congrArg (Submodule.map (realSumToEuclidean n).toLinearMap) h
    have hRe (U : Matrix.unitaryGroup n ℂ) :
        (((Unitary.toUnits U : GL n ℂ) : Matrix n n ℂ)ᴴ *
          (Unitary.toUnits U : GL n ℂ)).map Complex.re = 1 := by
      have hU : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := Matrix.mem_unitaryGroup_iff'.1 U.2
      change ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)).map Complex.re = 1
      rw [hU]; ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    obtain ⟨O, hO, hBO⟩ := Matrix.exists_mem_orthogonalGroup_eq_mul_map_ofReal
      (M := Unitary.toUnits A) (M' := Unitary.toUnits B) hImg (hRe A) (hRe B)
    exact ⟨⟨O, hO⟩, Subtype.ext hBO⟩
  · rintro ⟨w, rfl⟩
    apply Submodule.map_injective_of_injective (realSumToEuclidean n).injective
    rw [coe_unitaryInclusion, coe_unitaryInclusion, map_realSumToEuclidean_symplecticAct_realify,
      map_realSumToEuclidean_symplecticAct_realify, Submonoid.coe_mul, coe_orthogonalToUnitary]
    have hwUnit : IsUnit (w : Matrix n n ℝ) :=
      (Matrix.isUnit_iff_isUnit_det _).2
        (Matrix.isUnit_det_of_left_inverse ((Matrix.mem_orthogonalGroup_iff' n ℝ).1 w.2))
    exact (Matrix.realImage_mul_map_ofReal (A : Matrix n n ℂ) hwUnit).symm

/-- The Souriau map `L ↦ A Aᵀ ∈ U(n)` on Lagrangian subspaces of `ℝ^{2n}`, sending `K(A) · L_0`
to `Matrix.UnitaryGroup.souriau A`. -/
def lagrangianSouriau {L : Submodule ℝ (n ⊕ n → ℝ)}
    (hL : (stdSymplecticFormSum n).IsLagrangian L) : Matrix.unitaryGroup n ℂ :=
  Matrix.UnitaryGroup.souriau (exists_unitary_symplecticAct_refLagrangian hL).choose

theorem lagrangianSouriau_eq_souriau {L : Submodule ℝ (n ⊕ n → ℝ)}
    (hL : (stdSymplecticFormSum n).IsLagrangian L) {A : Matrix.unitaryGroup n ℂ}
    (hA : symplecticAct (unitaryInclusion A) (refLagrangian n) = L) :
    lagrangianSouriau hL = Matrix.UnitaryGroup.souriau A := by
  let A₀ := (exists_unitary_symplecticAct_refLagrangian hL).choose
  have hA₀ := (exists_unitary_symplecticAct_refLagrangian hL).choose_spec
  obtain ⟨w, hw⟩ := (symplecticAct_unitaryInclusion_eq_iff A₀ A).1 (hA₀.trans hA.symm)
  rw [lagrangianSouriau, hw]
  symm
  refine Matrix.UnitaryGroup.souriau_mul_of_mul_transpose_eq_one A₀ (orthogonalToUnitary w) ?_
  have hwT : ((w : Matrix n n ℝ).map Complex.ofReal)ᵀ = (w : Matrix n n ℝ)ᵀ.map Complex.ofReal :=
    by ext i j; rfl
  rw [coe_orthogonalToUnitary, hwT, ← map_ofReal_mul, (Matrix.mem_orthogonalGroup_iff n ℝ).1 w.2]
  exact Matrix.map_one Complex.ofReal rfl Complex.ofReal_one

@[simp]
theorem lagrangianSouriau_unitaryInclusion (A : Matrix.unitaryGroup n ℂ) :
    lagrangianSouriau (isLagrangian_symplecticAct (unitaryInclusion A).2
      (isLagrangian_refLagrangian n)) = Matrix.UnitaryGroup.souriau A :=
  lagrangianSouriau_eq_souriau _ rfl

theorem lagrangianSouriau_injective {L₁ L₂ : Submodule ℝ (n ⊕ n → ℝ)}
    (hL₁ : (stdSymplecticFormSum n).IsLagrangian L₁)
    (hL₂ : (stdSymplecticFormSum n).IsLagrangian L₂)
    (h : lagrangianSouriau hL₁ = lagrangianSouriau hL₂) :
    L₁ = L₂ := by
  obtain ⟨A, rfl⟩ := exists_unitary_symplecticAct_refLagrangian hL₁
  obtain ⟨B, rfl⟩ := exists_unitary_symplecticAct_refLagrangian hL₂
  rw [lagrangianSouriau_eq_souriau hL₁ rfl, lagrangianSouriau_eq_souriau hL₂ rfl] at h
  let O : Matrix.unitaryGroup n ℂ := A⁻¹ * B
  have hOOt : (O : Matrix n n ℂ) * (O : Matrix n n ℂ)ᵀ = 1 := by
    have hAB : (A : Matrix n n ℂ) * (A : Matrix n n ℂ)ᵀ =
        (B : Matrix n n ℂ) * (B : Matrix n n ℂ)ᵀ := by
      simpa [Matrix.UnitaryGroup.coe_souriau] using congrArg Subtype.val h
    have hAiAm : ((A⁻¹ : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) * (A : Matrix n n ℂ) = 1 :=
      congrArg Subtype.val (inv_mul_cancel A)
    have hAt : (A : Matrix n n ℂ)ᵀ * ((A⁻¹ : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ)ᵀ = 1 := by
      rw [← transpose_mul, hAiAm, transpose_one]
    have hexp : (O : Matrix n n ℂ) * (O : Matrix n n ℂ)ᵀ =
        ((A⁻¹ : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) *
          ((B : Matrix n n ℂ) * (B : Matrix n n ℂ)ᵀ) *
          ((A⁻¹ : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ)ᵀ := by
      have hOcoe : (O : Matrix n n ℂ) =
          ((A⁻¹ : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) * (B : Matrix n n ℂ) := rfl
      rw [hOcoe, transpose_mul]; simp only [Matrix.mul_assoc]
    rw [hexp, ← hAB, ← Matrix.mul_assoc, hAiAm, one_mul, hAt]
  have hOt_eq : (O : Matrix n n ℂ)ᵀ = (O : Matrix n n ℂ)ᴴ := by
    have hOhO : (O : Matrix n n ℂ)ᴴ * (O : Matrix n n ℂ) = 1 := Matrix.mem_unitaryGroup_iff'.1 O.2
    calc
      (O : Matrix n n ℂ)ᵀ = (O : Matrix n n ℂ)ᴴ * ((O : Matrix n n ℂ) * (O : Matrix n n ℂ)ᵀ) := by
        rw [← Matrix.mul_assoc, hOhO, one_mul]
      _ = (O : Matrix n n ℂ)ᴴ := by rw [hOOt, mul_one]
  let W : Matrix n n ℝ := (O : Matrix n n ℂ).map Complex.re
  have hWO : W.map Complex.ofReal = (O : Matrix n n ℂ) := by
    ext i j
    have hij := congrArg Complex.im (congrFun (congrFun hOt_eq j) i)
    simp only [transpose_apply, conjTranspose_apply, Complex.star_def, Complex.conj_im] at hij
    apply Complex.ext <;> simp [W]; linarith
  have hW_orth : W ∈ Matrix.orthogonalGroup n ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    apply Matrix.ext fun i j ↦ Complex.ofReal_injective ?_
    have hWT : (Wᵀ).map Complex.ofReal = (O : Matrix n n ℂ)ᵀ :=
      Matrix.ext fun r s ↦ congrFun (congrFun hWO s) r
    have hij : ((W * Wᵀ).map Complex.ofReal) i j = (1 : Matrix n n ℂ) i j := by
      rw [map_ofReal_mul, hWO, hWT, hOOt]
    by_cases h' : i = j <;> simpa [Matrix.one_apply, h'] using hij
  refine (symplecticAct_unitaryInclusion_eq_iff A B).2 ⟨⟨W, hW_orth⟩, Subtype.ext ?_⟩
  calc
    (B : Matrix n n ℂ) = (A * O : Matrix.unitaryGroup n ℂ) := by simp [O]
    _ = (A : Matrix n n ℂ) * (orthogonalToUnitary ⟨W, hW_orth⟩ : Matrix n n ℂ) := by simp [hWO]

theorem detCircle_lagrangianSouriau {L : Submodule ℝ (n ⊕ n → ℝ)}
    (hL : (stdSymplecticFormSum n).IsLagrangian L) {A : Matrix.unitaryGroup n ℂ}
    (hA : symplecticAct (unitaryInclusion A) (refLagrangian n) = L) :
    Matrix.UnitaryGroup.detCircle (lagrangianSouriau hL) =
      Matrix.UnitaryGroup.detCircle A ^ 2 := by
  rw [lagrangianSouriau_eq_souriau hL hA, Matrix.UnitaryGroup.detCircle_souriau]

end LagrangianGrassmannian

/-! ### Gram block, unitary retraction, Lemma 1.1, and Theorem 5.1 -/

/-- The Gram block `D[M] = aᵀ a + cᵀ c` of the left columns of a `(n ⊕ n) × (n ⊕ n)` real
matrix `M = fromBlocks a b c d`. -/
def gramBlock {n : Type*} [Fintype n] (M : Matrix (n ⊕ n) (n ⊕ n) ℝ) : Matrix n n ℝ :=
  M.toBlocks₁₁ᵀ * M.toBlocks₁₁ + M.toBlocks₂₁ᵀ * M.toBlocks₂₁

theorem isSymm_gramBlock {n : Type*} [Fintype n] (M : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    (gramBlock M).IsSymm := by
  simp [Matrix.IsSymm, gramBlock, transpose_add, transpose_mul]

theorem posSemidef_gramBlock {n : Type*} [Fintype n] (M : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    (gramBlock M).PosSemidef := by
  simpa [gramBlock, conjTranspose_eq_transpose_of_trivial] using
    (Matrix.posSemidef_conjTranspose_mul_self M.toBlocks₁₁).add
      (Matrix.posSemidef_conjTranspose_mul_self M.toBlocks₂₁)

private def mkMatCLM {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E →ₗ[ℝ] F) :
    E →L[ℝ] F :=
  LinearMap.toContinuousLinearMap f

theorem contDiff_gramBlock {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ∞ω} :
    ContDiff ℝ k (gramBlock (n := n)) := by
  have ha := (mkMatCLM (E := Matrix (n ⊕ n) (n ⊕ n) ℝ) (F := Matrix n n ℝ)
    { toFun := toBlocks₁₁, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }).contDiff
    (n := k)
  have hc := (mkMatCLM (E := Matrix (n ⊕ n) (n ⊕ n) ℝ) (F := Matrix n n ℝ)
    { toFun := toBlocks₂₁, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }).contDiff
    (n := k)
  have ht := (mkMatCLM (E := Matrix n n ℝ) (F := Matrix n n ℝ)
    { toFun := Matrix.transpose, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }).contDiff
    (n := k)
  exact ((ht.comp ha).mul ha).add ((ht.comp hc).mul hc)

theorem continuous_gramBlock {n : Type*} [Fintype n] : Continuous (gramBlock (n := n)) := by
  classical
  exact (contDiff_gramBlock (n := n) (k := 0)).continuous

theorem isOpen_posDef_gramBlock {n : Type*} [Fintype n] :
    IsOpen {M : Matrix (n ⊕ n) (n ⊕ n) ℝ | (gramBlock M).PosDef} := by
  have heq : {M : Matrix (n ⊕ n) (n ⊕ n) ℝ | (gramBlock M).PosDef} =
      gramBlock ⁻¹' {P : Matrix n n ℝ | ∀ x : n → ℝ, x ≠ 0 → 0 < RCLike.re (star x ⬝ᵥ P *ᵥ x)} := by
    ext M
    change (gramBlock M).PosDef ↔ ∀ x : n → ℝ, x ≠ 0 → 0 < RCLike.re (star x ⬝ᵥ gramBlock M *ᵥ x)
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    simp only [RCLike.re_to_real, Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact ⟨fun h x hx ↦ h.2 hx, fun h ↦ ⟨isSymm_gramBlock M, fun x hx ↦ h x hx⟩⟩
  rw [heq]
  exact (TauCeti.isOpen_setOfPred_re_dotProduct_pos (ι := n) (𝕜 := ℝ)).preimage continuous_gramBlock

section RetractionAndIwasawa

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem symplectic_toBlocks_relations {M : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hM : M ∈ Matrix.symplecticGroup n ℝ) :
    M.toBlocks₁₁ᵀ * M.toBlocks₂₁ = M.toBlocks₂₁ᵀ * M.toBlocks₁₁ ∧
      M.toBlocks₁₂ᵀ * M.toBlocks₂₂ = M.toBlocks₂₂ᵀ * M.toBlocks₁₂ ∧
      M.toBlocks₁₁ᵀ * M.toBlocks₂₂ - M.toBlocks₂₁ᵀ * M.toBlocks₁₂ = 1 := by
  rw [← M.fromBlocks_toBlocks] at hM
  exact SymplecticGroup.fromBlocks_mem_iff.1 hM

omit [DecidableEq n] in
private theorem dotProduct_transpose_mul_mulVec (A B : Matrix n n ℝ) (v : n → ℝ) :
    v ⬝ᵥ ((Aᵀ * B) *ᵥ v) = (A *ᵥ v) ⬝ᵥ (B *ᵥ v) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

omit [DecidableEq n] in
private theorem dotProduct_self_eq_zero_iff {v : n → ℝ} : v ⬝ᵥ v = 0 ↔ v = 0 :=
  ⟨fun h ↦ funext fun i ↦ mul_self_eq_zero.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (v j)).1 h i (Finset.mem_univ i)),
    fun h ↦ by simp [h]⟩

theorem posDef_gramBlock {M : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hM : M ∈ Matrix.symplecticGroup n ℝ) :
    (gramBlock M).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by
      rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
      exact isSymm_gramBlock M,
    fun v hv ↦ ?_⟩
  change 0 < v ⬝ᵥ gramBlock M *ᵥ v
  rw [gramBlock, add_mulVec, dotProduct_add, dotProduct_transpose_mul_mulVec,
    dotProduct_transpose_mul_mulVec]
  have ha_nn : 0 ≤ (M.toBlocks₁₁ *ᵥ v) ⬝ᵥ (M.toBlocks₁₁ *ᵥ v) :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hc_nn : 0 ≤ (M.toBlocks₂₁ *ᵥ v) ⬝ᵥ (M.toBlocks₂₁ *ᵥ v) :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  by_contra! hle
  have hav : M.toBlocks₁₁ *ᵥ v = 0 := dotProduct_self_eq_zero_iff.1 (by linarith)
  have hcv : M.toBlocks₂₁ *ᵥ v = 0 := dotProduct_self_eq_zero_iff.1 (by linarith)
  have hvv : v ⬝ᵥ v = 0 := by
    calc
      v ⬝ᵥ v = v ⬝ᵥ ((1 : Matrix n n ℝ) *ᵥ v) := by simp
      _ = v ⬝ᵥ ((M.toBlocks₁₁ᵀ * M.toBlocks₂₂ - M.toBlocks₂₁ᵀ * M.toBlocks₁₂) *ᵥ v) := by
        rw [(symplectic_toBlocks_relations hM).2.2]
      _ = (M.toBlocks₁₁ *ᵥ v) ⬝ᵥ (M.toBlocks₂₂ *ᵥ v) -
            (M.toBlocks₂₁ *ᵥ v) ⬝ᵥ (M.toBlocks₁₂ *ᵥ v) := by
        rw [sub_mulVec, dotProduct_sub, dotProduct_transpose_mul_mulVec,
          dotProduct_transpose_mul_mulVec]
      _ = 0 := by simp [hav, hcv]
  exact hv (dotProduct_self_eq_zero_iff.1 hvv)

/-- The ambient matrix formula `(a + i c) (aᵀ a + cᵀ c)^(-1/2)` for the unitary retraction on
`(n ⊕ n) × (n ⊕ n)` real matrices. -/
def unitaryRetractMatrix (M : Matrix (n ⊕ n) (n ⊕ n) ℝ) : Matrix n n ℂ :=
  (M.toBlocks₁₁.map Complex.ofReal + Complex.I • M.toBlocks₂₁.map Complex.ofReal) *
    (gramBlock M ^ (-(1 / 2 : ℝ))).map Complex.ofReal

private theorem posDef_gramBlock_rpow {M : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hM : M ∈ Matrix.symplecticGroup n ℝ) (s : ℝ) : (gramBlock M ^ s).PosDef :=
  Matrix.isStrictlyPositive_iff_posDef.1 <|
    IsStrictlyPositive.rpow _ s (Matrix.isStrictlyPositive_iff_posDef.2 (posDef_gramBlock hM))

private theorem isSymm_gramBlock_rpow {M : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hM : M ∈ Matrix.symplecticGroup n ℝ) (s : ℝ) : (gramBlock M ^ s).IsSymm := by
  simpa [Matrix.IsSymm, conjTranspose_eq_transpose_of_trivial] using
    (posDef_gramBlock_rpow hM s).1

private theorem gramBlock_rpow_add {M : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hM : M ∈ Matrix.symplecticGroup n ℝ) (s t : ℝ) :
    gramBlock M ^ s * gramBlock M ^ t = gramBlock M ^ (s + t) :=
  (CFC.rpow_add (x := s) (y := t)
    (Matrix.isStrictlyPositive_iff_posDef.2 (posDef_gramBlock hM)).isUnit).symm

theorem unitaryRetractMatrix_mem_unitaryGroup {M : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hM : M ∈ Matrix.symplecticGroup n ℝ) :
    unitaryRetractMatrix M ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  let a := M.toBlocks₁₁
  let c := M.toBlocks₂₁
  let Z : Matrix n n ℂ := a.map Complex.ofReal + Complex.I • c.map Complex.ofReal
  let R := gramBlock M ^ (-(1 / 2 : ℝ))
  have hRT : Rᵀ = R := (isSymm_gramBlock_rpow hM (-(1 / 2 : ℝ))).eq
  have hRh : (R.map Complex.ofReal)ᴴ = R.map Complex.ofReal := by
    ext i j; simpa using congrFun (congrFun hRT i) j
  have haH : (a.map Complex.ofReal)ᴴ = aᵀ.map Complex.ofReal := by ext i j; simp
  have hcH : (c.map Complex.ofReal)ᴴ = cᵀ.map Complex.ofReal := by ext i j; simp
  have hac : aᵀ * c = cᵀ * a := (symplectic_toBlocks_relations hM).1
  have hZ : Zᴴ * Z = (gramBlock M).map Complex.ofReal := by
    dsimp [Z]
    rw [conjTranspose_add, conjTranspose_smul, Complex.star_def, Complex.conj_I, neg_smul,
      haH, hcH, add_mul, mul_add, mul_add, Matrix.neg_mul, Matrix.neg_mul, smul_mul_assoc,
      mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul,
      neg_neg, ← map_ofReal_mul, ← map_ofReal_mul, ← map_ofReal_mul, ← map_ofReal_mul, hac]
    ext i j; simp [gramBlock, a, c]
  have hRDR : R * gramBlock M * R = 1 := by
    have hH := Matrix.isStrictlyPositive_iff_posDef.2 (posDef_gramBlock hM)
    dsimp [R]
    nth_rw 2 [← CFC.rpow_one (gramBlock M) hH.nonneg]
    rw [gramBlock_rpow_add hM, gramBlock_rpow_add hM]
    norm_num [CFC.rpow_zero _ hH.nonneg]
  calc
    (unitaryRetractMatrix M)ᴴ * unitaryRetractMatrix M =
        R.map Complex.ofReal * (Zᴴ * Z) * R.map Complex.ofReal := by
      change (Z * R.map Complex.ofReal)ᴴ * (Z * R.map Complex.ofReal) = _
      rw [conjTranspose_mul, hRh]; simp only [Matrix.mul_assoc]
    _ = (R * gramBlock M * R).map Complex.ofReal := by rw [hZ, ← map_ofReal_mul, ← map_ofReal_mul]
    _ = 1 := by rw [hRDR]; exact Matrix.map_one Complex.ofReal rfl Complex.ofReal_one

/-- The algebraic unitary retraction $G[M] = (a + i c)(a^t a + c^t c)^{-1/2} \in U(n)$ of a
symplectic matrix $M \in \mathrm{Sp}(2n, \mathbb{R})$. -/
def unitaryRetract (M : Matrix.symplecticGroup n ℝ) : Matrix.unitaryGroup n ℂ :=
  ⟨unitaryRetractMatrix M.1, unitaryRetractMatrix_mem_unitaryGroup M.2⟩

@[simp]
theorem coe_unitaryRetract (M : Matrix.symplecticGroup n ℝ) :
    (unitaryRetract M : Matrix n n ℂ) = unitaryRetractMatrix M.1 := by rfl

theorem contDiffOn_unitaryRetractMatrix {k : ℕ∞ω} :
    ContDiffOn ℝ k (unitaryRetractMatrix (n := n))
      {M : Matrix (n ⊕ n) (n ⊕ n) ℝ | (gramBlock M).PosDef} := by
  let Ω := {M : Matrix (n ⊕ n) (n ⊕ n) ℝ | (gramBlock M).PosDef}
  let ofRealM := mkMatCLM (E := Matrix n n ℝ) (F := Matrix n n ℂ)
    { toFun := fun A ↦ A.map Complex.ofReal
      map_add' := fun A B ↦ by ext i j; simp
      map_smul' := fun r A ↦ by ext i j; simp [Complex.real_smul] }
  let mulIM := mkMatCLM (E := Matrix n n ℂ) (F := Matrix n n ℂ)
    { toFun := fun A ↦ Complex.I • A
      map_add' := fun A B ↦ smul_add _ _ _
      map_smul' := fun r A ↦ by ext i j; simp [Complex.real_smul]; ring }
  have hrpow : ContDiffOn ℝ k (fun M ↦ gramBlock M ^ (-(1 / 2 : ℝ))) Ω :=
    (Matrix.contDiffOn_rpow (n := n) (𝕜 := ℝ) (-(1 / 2 : ℝ)) (k := k)).comp
      contDiff_gramBlock.contDiffOn fun _ hM ↦ hM
  let b11 := mkMatCLM (E := Matrix (n ⊕ n) (n ⊕ n) ℝ) (F := Matrix n n ℝ)
    { toFun := toBlocks₁₁, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let b21 := mkMatCLM (E := Matrix (n ⊕ n) (n ⊕ n) ℝ) (F := Matrix n n ℝ)
    { toFun := toBlocks₂₁, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have ha := (ofRealM.comp b11).contDiff (n := k)
  have hc := (mulIM.comp (ofRealM.comp b21)).contDiff (n := k)
  exact (ha.add hc).contDiffOn.mul (ofRealM.contDiff.comp_contDiffOn hrpow)

theorem contDiffAt_unitaryRetractMatrix {k : ℕ∞ω} {M : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hM : (gramBlock M).PosDef) :
    ContDiffAt ℝ k (unitaryRetractMatrix (n := n)) M :=
  contDiffOn_unitaryRetractMatrix.contDiffAt (isOpen_posDef_gramBlock.mem_nhds hM)

theorem contDiffAt_unitaryRetractMatrix_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ∞ω} {f : E → Matrix (n ⊕ n) (n ⊕ n) ℝ} {x : E}
    (hf : ∀ p q, ContDiffAt ℝ k (fun y ↦ f y p q) x) (hM : (gramBlock (f x)).PosDef) (i j : n) :
    ContDiffAt ℝ k (fun y ↦ unitaryRetractMatrix (f y) i j) x := by
  let Eij (p q : n ⊕ n) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
    Matrix.of fun r s ↦ if p = r then if q = s then 1 else 0 else 0
  have hf_sum : f = fun y ↦ ∑ p : n ⊕ n, ∑ q : n ⊕ n, f y p q • Eij p q := by
    ext y r s
    simp only [Eij, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hf_mat : ContDiffAt ℝ k f x := by
    rw [hf_sum]
    exact ContDiffAt.sum fun p _ ↦ ContDiffAt.sum fun q _ ↦ (hf p q).smul contDiffAt_const
  let evalEntry := mkMatCLM (E := Matrix n n ℂ) (F := ℂ)
    { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact evalEntry.contDiff.contDiffAt.comp x
    ((contDiffAt_unitaryRetractMatrix hM).comp x hf_mat)

theorem continuous_unitaryRetract : Continuous (unitaryRetract (n := n)) :=
  Continuous.subtype_mk
    ((contDiffOn_unitaryRetractMatrix (n := n) (k := 0)).continuousOn.comp_continuous
      continuous_subtype_val fun M ↦ posDef_gramBlock M.2) _

theorem symplecticAct_unitaryInclusion_unitaryRetract (M : Matrix.symplecticGroup n ℝ) :
    symplecticAct (unitaryInclusion (unitaryRetract M)) (refLagrangian n) =
      symplecticAct M.1 (refLagrangian n) := by
  apply Submodule.map_injective_of_injective (realSumToEuclidean n).injective
  rw [coe_unitaryInclusion, map_realSumToEuclidean_symplecticAct_realify, coe_unitaryRetract,
    unitaryRetractMatrix]
  set F : Matrix n n ℂ :=
    M.1.toBlocks₁₁.map Complex.ofReal + Complex.I • M.1.toBlocks₂₁.map Complex.ofReal
  rw [Matrix.realImage_mul_map_ofReal F (posDef_gramBlock_rpow M.2 (-(1 / 2 : ℝ))).isUnit]
  have hF (v : n ⊕ n → ℝ) (hv : v ∈ refLagrangian n) :
      toEuclideanCLM (𝕜 := ℂ) F (realSumToEuclidean n v) =
        realSumToEuclidean n (M.1 *ᵥ v) := by
    have hv' : v = Sum.elim (v ∘ Sum.inl) 0 := by ext (j | j); exacts [rfl, hv j]
    have hM' : M.1 *ᵥ v =
        Sum.elim (M.1.toBlocks₁₁ *ᵥ (v ∘ Sum.inl)) (M.1.toBlocks₂₁ *ᵥ (v ∘ Sum.inl)) := by
      nth_rw 1 [← M.1.fromBlocks_toBlocks, hv']
      simp [fromBlocks_mulVec]
    ext i
    rw [toEuclideanCLM_apply_apply, realSumToEuclidean_apply, hM', realSumToComplex_apply]
    simp only [F, mulVec, dotProduct, Sum.elim_inl, Sum.elim_inr, Matrix.add_apply,
      Matrix.smul_apply, Matrix.map_apply, Function.comp_apply, Complex.ofReal_sum,
      Complex.ofReal_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [hv j]; ring
  ext z
  rw [Matrix.mem_realImage, ← map_realSumToEuclidean_refLagrangian]
  simp only [Submodule.mem_map, symplecticAct, LinearEquiv.coe_coe, mulVecLin_apply]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨M.1 *ᵥ v, ⟨v, hv, rfl⟩, (hF v hv).symm⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨realSumToEuclidean n v, ⟨v, hv, rfl⟩, hF v hv⟩

theorem symplecticAct_unitaryInclusion_unitaryRetract_path {X : Type*}
    (M : X → Matrix.symplecticGroup n ℝ) (t : X) :
    symplecticAct (unitaryInclusion (unitaryRetract (M t))) (refLagrangian n) =
      symplecticAct (M t).1 (refLagrangian n) :=
  symplecticAct_unitaryInclusion_unitaryRetract (M t)

theorem forall_unitary_act_eq_iff (M : Matrix.symplecticGroup n ℝ) (A : Matrix.unitaryGroup n ℂ) :
    symplecticAct (unitaryInclusion A) (refLagrangian n) =
        symplecticAct M.1 (refLagrangian n) ↔
      ∃ w : Matrix.orthogonalGroup n ℝ, A = unitaryRetract M * orthogonalToUnitary w := by
  rw [← symplecticAct_unitaryInclusion_unitaryRetract M, eq_comm,
    symplecticAct_unitaryInclusion_eq_iff]

theorem lagrangianSouriau_symplecticAct (M : Matrix.symplecticGroup n ℝ) :
    lagrangianSouriau (isLagrangian_symplecticAct M.2 (isLagrangian_refLagrangian n)) =
      Matrix.UnitaryGroup.souriau (unitaryRetract M) :=
  lagrangianSouriau_eq_souriau _ (symplecticAct_unitaryInclusion_unitaryRetract M)

theorem finrank_ker_toBlocks₂₁_eq_inf (M : Matrix.symplecticGroup n ℝ) :
    Module.finrank ℝ (LinearMap.ker M.1.toBlocks₂₁.mulVecLin) =
      Module.finrank ℝ ↥(refLagrangian n ⊓ symplecticAct M.1 (refLagrangian n)) := by
  let ι : (n → ℝ) →ₗ[ℝ] (n ⊕ n → ℝ) :=
    (refLagrangian n).subtype.comp (refLagrangianEquiv n).toLinearMap
  let f : (n → ℝ) →ₗ[ℝ] (n ⊕ n → ℝ) := M.1.mulVecLin.comp ι
  have hinj_M : Function.Injective M.1.mulVecLin :=
    Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det M.1).2
      (SymplecticGroup.symplectic_det M.2))
  have hinj_f : Function.Injective f :=
    hinj_M.comp (Subtype.val_injective.comp (refLagrangianEquiv n).injective)
  have hrange : LinearMap.range f = symplecticAct M.1 (refLagrangian n) := by
    dsimp only [f, ι]
    rw [LinearMap.range_comp, LinearMap.range_comp]
    simp [symplecticAct]
  have hcomap : (refLagrangian n).comap f = LinearMap.ker M.1.toBlocks₂₁.mulVecLin := by
    ext x
    change M.1 *ᵥ Sum.elim x 0 ∈ refLagrangian n ↔ _
    nth_rw 1 [← M.1.fromBlocks_toBlocks]
    simp [fromBlocks_mulVec, LinearMap.mem_ker, funext_iff]
  have hmap : ((refLagrangian n).comap f).map f =
      refLagrangian n ⊓ symplecticAct M.1 (refLagrangian n) := by
    rw [Submodule.map_comap_eq, hrange, inf_comm]
  rw [← hcomap, (Submodule.equivMapOfInjective f hinj_f _).finrank_eq, hmap]

theorem finrank_inf_unitaryInclusion_eq_ker_souriau (A : Matrix.unitaryGroup n ℂ) :
    Module.finrank ℝ ↥(refLagrangian n ⊓
        symplecticAct (unitaryInclusion A) (refLagrangian n)) =
      Module.finrank ℂ
        (LinearMap.ker (((Matrix.UnitaryGroup.souriau A : Matrix n n ℂ) - 1).mulVecLin)) := by
  let U : Matrix n n ℂ := A
  let W : Matrix n n ℂ := Matrix.UnitaryGroup.souriau A
  let E₁ : Submodule ℂ (n → ℂ) := LinearMap.ker ((W - 1).mulVecLin)
  have hmem_E₁ (z : n → ℂ) : z ∈ E₁ ↔ W *ᵥ z = z := by
    simp [E₁, LinearMap.mem_ker, sub_eq_zero]
  have hW_conj_mul : W * W.map (starRingEnd ℂ) = 1 := by
    have hWh : Wᴴ = W.map (starRingEnd ℂ) := by
      have hW_symm : Wᵀ = W := by simp [W, Matrix.UnitaryGroup.coe_souriau, transpose_mul]
      ext i j
      have hs := congrFun (congrFun hW_symm i) j
      simp only [conjTranspose_apply, map_apply, Complex.star_def, ← hs, transpose_apply]
    rw [← hWh]
    exact Matrix.mem_unitaryGroup_iff.1 (Matrix.UnitaryGroup.souriau A).2
  have hconj_E₁ (z : n → ℂ) (hz : z ∈ E₁) : star z ∈ E₁ := by
    rw [hmem_E₁] at hz ⊢
    have hcz : W.map (starRingEnd ℂ) *ᵥ star z = star z := by
      ext i
      simpa [mulVec, dotProduct, Complex.star_def] using congrArg (starRingEnd ℂ) (congrFun hz i)
    nth_rw 1 [← hcz]
    rw [mulVec_mulVec, hW_conj_mul, one_mulVec]
  let ofRealPi : (n → ℝ) →ₗ[ℝ] (n → ℂ) :=
    { toFun := fun r i ↦ (r i : ℂ)
      map_add' := fun r s ↦ by ext i; simp
      map_smul' := fun c r ↦ by ext i; simp [RingHom.id_apply, Complex.real_smul] }
  let Vℝ : Submodule ℝ (n → ℝ) := (E₁.restrictScalars ℝ).comap ofRealPi
  let ι : (n → ℝ) →ₗ[ℝ] (n ⊕ n → ℝ) :=
    (refLagrangian n).subtype.comp (refLagrangianEquiv n).toLinearMap
  have hUhU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.1 A.2
  have hUUh : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 A.2
  have hVℝ_eq : Vℝ = (refLagrangian n ⊓
      symplecticAct (unitaryInclusion A) (refLagrangian n)).comap ι := by
    ext r
    let x : n → ℂ := ofRealPi r
    have hstar_Uhx : star (Uᴴ *ᵥ x) = Uᵀ *ᵥ x := by
      ext i; simp [x, ofRealPi, mulVec, dotProduct]
    change x ∈ E₁ ↔ Sum.elim r 0 ∈ refLagrangian n ⊓ _
    rw [hmem_E₁]
    constructor
    · intro hWx
      have hy : Uᵀ *ᵥ x = Uᴴ *ᵥ x := by
        calc
          Uᵀ *ᵥ x = (Uᴴ * U) *ᵥ (Uᵀ *ᵥ x) := by rw [hUhU, one_mulVec]
          _ = Uᴴ *ᵥ (W *ᵥ x) := by
            simp [W, U, Matrix.UnitaryGroup.coe_souriau, mulVec_mulVec, Matrix.mul_assoc]
          _ = Uᴴ *ᵥ x := by rw [hWx]
      have him : ∀ i, ((Uᴴ *ᵥ x) i).im = 0 := fun i ↦ by
        have hi := congrArg Complex.im (congrFun (hstar_Uhx.trans hy) i)
        simp only [Pi.star_apply, Complex.star_def, Complex.conj_im] at hi; linarith
      obtain ⟨v, hv, hv_eq⟩ : Uᴴ *ᵥ x ∈ (realSumToComplex n) '' (refLagrangian n) := by
        rw [map_realSumToComplex_refLagrangian]; exact him
      refine ⟨fun _ ↦ rfl, v, hv, (realSumToComplex n).injective ?_⟩
      rw [coe_unitaryInclusion, mulVecLin_apply, realSumToComplex_realify_mulVec, hv_eq,
        mulVec_mulVec, hUUh, one_mulVec]
      ext i; simp [x, ofRealPi]
    · rintro ⟨_, v, hv, hv_eq⟩
      have hUv : U *ᵥ realSumToComplex n v = x := by
        have h1 := congrArg (realSumToComplex n) hv_eq
        rw [coe_unitaryInclusion, mulVecLin_apply, realSumToComplex_realify_mulVec] at h1
        exact h1.trans (by ext i; simp [x, ofRealPi])
      have hUhx : Uᴴ *ᵥ x = realSumToComplex n v := by rw [← hUv, mulVec_mulVec, hUhU, one_mulVec]
      have hUtx : Uᵀ *ᵥ x = realSumToComplex n v := by
        rw [← hstar_Uhx, hUhx]; ext i; simp [hv i]
      calc
        W *ᵥ x = U *ᵥ (Uᵀ *ᵥ x) := by simp [W, U, Matrix.UnitaryGroup.coe_souriau, mulVec_mulVec]
        _ = x := by rw [hUtx, hUv]
  have hinj_ι : Function.Injective ι :=
    Subtype.val_injective.comp (refLagrangianEquiv n).injective
  have hmap_Vℝ : Vℝ.map ι =
      refLagrangian n ⊓ symplecticAct (unitaryInclusion A) (refLagrangian n) := by
    have hrange_ι : LinearMap.range ι = refLagrangian n := by
      dsimp only [ι]; rw [LinearMap.range_comp]; simp
    rw [hVℝ_eq, Submodule.map_comap_eq, hrange_ι]
    exact inf_eq_right.2 inf_le_left
  let eSplit : (Vℝ × Vℝ) ≃ₗ[ℝ] E₁ :=
    { toFun := fun p ↦
        ⟨ofRealPi p.1.1 + Complex.I • ofRealPi p.2.1,
          E₁.add_mem p.1.2 (E₁.smul_mem Complex.I p.2.2)⟩
      map_add' := fun p q ↦ by ext i; simp [ofRealPi]; ring
      map_smul' := fun c p ↦ by ext i; simp [ofRealPi, Complex.real_smul]; ring
      invFun := fun z ↦
        (⟨fun i ↦ (z.1 i).re, by
            have hsum : ofRealPi (fun i ↦ (z.1 i).re) = ((2 : ℂ)⁻¹) • (z.1 + star z.1) := by
              ext i; apply Complex.ext <;> simp [ofRealPi]; ring
            change ofRealPi (fun i ↦ (z.1 i).re) ∈ E₁
            rw [hsum]; exact E₁.smul_mem _ (E₁.add_mem z.2 (hconj_E₁ z.1 z.2))⟩,
          ⟨fun i ↦ (z.1 i).im, by
            have hdiff : ofRealPi (fun i ↦ (z.1 i).im) =
                ((-(2 : ℂ)⁻¹ * Complex.I)) • (z.1 - star z.1) := by
              ext i; apply Complex.ext <;> simp [ofRealPi]; ring
            change ofRealPi (fun i ↦ (z.1 i).im) ∈ E₁
            rw [hdiff]; exact E₁.smul_mem _ (E₁.sub_mem z.2 (hconj_E₁ z.1 z.2))⟩)
      left_inv := fun p ↦ by ext i <;> simp [ofRealPi]
      right_inv := fun z ↦ by
        ext i; simp [ofRealPi, mul_comm Complex.I, Complex.re_add_im] }
  have h2dim : 2 * Module.finrank ℝ Vℝ = 2 * Module.finrank ℂ E₁ := by
    rw [two_mul, ← Module.finrank_prod, eSplit.finrank_eq, finrank_real_of_complex]
  dsimp only [E₁, W] at h2dim
  rw [← hmap_Vℝ, ← (Submodule.equivMapOfInjective ι hinj_ι Vℝ).finrank_eq]
  omega

theorem finrank_ker_toBlocks₂₁_eq (M : Matrix.symplecticGroup n ℝ) (A : Matrix.unitaryGroup n ℂ)
    (hA : symplecticAct (unitaryInclusion A) (refLagrangian n) =
      symplecticAct M.1 (refLagrangian n)) :
    Module.finrank ℝ (LinearMap.ker M.1.toBlocks₂₁.mulVecLin) =
        Module.finrank ℝ ↥(refLagrangian n ⊓ symplecticAct M.1 (refLagrangian n)) ∧
      Module.finrank ℝ ↥(refLagrangian n ⊓ symplecticAct M.1 (refLagrangian n)) =
        Module.finrank ℝ
          ↥(refLagrangian n ⊓ symplecticAct (unitaryInclusion A) (refLagrangian n)) ∧
      Module.finrank ℝ
          ↥(refLagrangian n ⊓ symplecticAct (unitaryInclusion A) (refLagrangian n)) =
        Module.finrank ℂ
          (LinearMap.ker (((Matrix.UnitaryGroup.souriau A : Matrix n n ℂ) - 1).mulVecLin)) :=
  ⟨finrank_ker_toBlocks₂₁_eq_inf M, by rw [hA], finrank_inf_unitaryInclusion_eq_ker_souriau A⟩

theorem gramBlock_unitaryInclusion (U : Matrix.unitaryGroup n ℂ) :
    gramBlock (unitaryInclusion U : Matrix (n ⊕ n) (n ⊕ n) ℝ) = 1 := by
  have hU : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := Matrix.mem_unitaryGroup_iff'.1 U.2
  ext i j
  have hij := congrArg Complex.re (congrFun (congrFun hU i) j)
  have h1 : gramBlock (unitaryInclusion U : Matrix (n ⊕ n) (n ⊕ n) ℝ) i j =
      (((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) i j).re := by
    simp [gramBlock, coe_unitaryInclusion, toBlocks₁₁, toBlocks₂₁, Matrix.mul_apply,
      Complex.re_sum, Complex.mul_re, ← Finset.sum_add_distrib]
  rw [h1, hij]; by_cases h : i = j <;> simp [Matrix.one_apply, h]

@[simp]
theorem unitaryRetract_unitaryInclusion (U : Matrix.unitaryGroup n ℂ) :
    unitaryRetract (unitaryInclusion U) = U := by
  refine Subtype.ext ?_
  rw [coe_unitaryRetract, unitaryRetractMatrix, gramBlock_unitaryInclusion, CFC.one_rpow,
    Matrix.map_one Complex.ofReal rfl Complex.ofReal_one, mul_one]
  ext i j
  simp [coe_unitaryInclusion, toBlocks₁₁, toBlocks₂₁, mul_comm Complex.I, Complex.re_add_im]

/-- The upper-triangular shear block `α[M] = D[M]⁻¹ (aᵀ b + cᵀ d)` of a `(n ⊕ n) × (n ⊕ n)`
real matrix `M = fromBlocks a b c d`. -/
def symmShearBlock (M : Matrix (n ⊕ n) (n ⊕ n) ℝ) : Matrix n n ℝ :=
  (gramBlock M)⁻¹ * (M.toBlocks₁₁ᵀ * M.toBlocks₁₂ + M.toBlocks₂₁ᵀ * M.toBlocks₂₂)

/-- The positive-definite diagonal symplectic factor
`fromBlocks (gramBlock M ^ (1/2)) 0 0 (gramBlock M ^ (-1/2))` of `M ∈ symplecticGroup n ℝ`. -/
def iwasawaDiag (M : Matrix.symplecticGroup n ℝ) : Matrix.symplecticGroup n ℝ :=
  ⟨Matrix.fromBlocks (gramBlock M.1 ^ (1 / 2 : ℝ)) 0 0 (gramBlock M.1 ^ (-(1 / 2 : ℝ))), by
    refine SymplecticGroup.fromBlocks_diagonal_mem ?_
    rw [(isSymm_gramBlock_rpow M.2 (1 / 2 : ℝ)).eq, gramBlock_rpow_add M.2]
    have hH := Matrix.isStrictlyPositive_iff_posDef.2 (posDef_gramBlock M.2)
    norm_num [CFC.rpow_zero _ hH.nonneg]⟩

@[simp]
theorem coe_iwasawaDiag (M : Matrix.symplecticGroup n ℝ) :
    (iwasawaDiag M : Matrix (n ⊕ n) (n ⊕ n) ℝ) =
      Matrix.fromBlocks (gramBlock M.1 ^ (1 / 2 : ℝ)) 0 0 (gramBlock M.1 ^ (-(1 / 2 : ℝ))) := by
  rfl

private theorem gramBlock_inv_eq_rpow_mul_rpow {M : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hM : M ∈ Matrix.symplecticGroup n ℝ) :
    (gramBlock M)⁻¹ = gramBlock M ^ (-(1 / 2 : ℝ)) * gramBlock M ^ (-(1 / 2 : ℝ)) := by
  refine Matrix.inv_eq_right_inv ?_
  have hH := Matrix.isStrictlyPositive_iff_posDef.2 (posDef_gramBlock hM)
  nth_rw 1 [← CFC.rpow_one (gramBlock M) hH.nonneg]
  rw [← Matrix.mul_assoc, gramBlock_rpow_add hM, gramBlock_rpow_add hM]
  norm_num [CFC.rpow_zero _ hH.nonneg]

private theorem matrix_iwasawa_eq (M : Matrix.symplecticGroup n ℝ) :
    M.1 = (unitaryInclusion (unitaryRetract M) : Matrix (n ⊕ n) (n ⊕ n) ℝ) *
      (iwasawaDiag M : Matrix (n ⊕ n) (n ⊕ n) ℝ) *
      Matrix.fromBlocks 1 (symmShearBlock M.1) 0 1 := by
  set a := M.1.toBlocks₁₁; set b := M.1.toBlocks₁₂
  set c := M.1.toBlocks₂₁; set d := M.1.toBlocks₂₂
  set Rplus := gramBlock M.1 ^ (1 / 2 : ℝ)
  set Rminus := gramBlock M.1 ^ (-(1 / 2 : ℝ))
  have hRmT : Rminusᵀ = Rminus := (isSymm_gramBlock_rpow M.2 (-(1 / 2 : ℝ))).eq
  have hH := Matrix.isStrictlyPositive_iff_posDef.2 (posDef_gramBlock M.2)
  have hRpRm : Rplus * Rminus = 1 := by
    rw [gramBlock_rpow_add M.2]; norm_num [CFC.rpow_zero _ hH.nonneg]
  have hRmD : Rminus * gramBlock M.1 = Rplus := by
    nth_rw 1 [← CFC.rpow_one (gramBlock M.1) hH.nonneg]
    rw [gramBlock_rpow_add M.2]
    have hexp : -(1 / 2 : ℝ) + 1 = 1 / 2 := by ring
    rw [hexp]
  have hKG : (unitaryInclusion (unitaryRetract M) : Matrix (n ⊕ n) (n ⊕ n) ℝ) =
      Matrix.fromBlocks (a * Rminus) (-(c * Rminus)) (c * Rminus) (a * Rminus) := by
    have hU : unitaryRetractMatrix M.1 =
        (a * Rminus).map Complex.ofReal + Complex.I • (c * Rminus).map Complex.ofReal := by
      rw [unitaryRetractMatrix, add_mul, smul_mul_assoc, ← map_ofReal_mul, ← map_ofReal_mul]
    ext (i | i) (j | j) <;> simp [coe_unitaryInclusion, coe_unitaryRetract, hU]
  have hKG_mul_t : (unitaryInclusion (unitaryRetract M) : Matrix (n ⊕ n) (n ⊕ n) ℝ) *
      (unitaryInclusion (unitaryRetract M) : Matrix (n ⊕ n) (n ⊕ n) ℝ)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (n ⊕ n) ℝ).1
      (Matrix.realify_mem_orthogonalGroup_iff.2 (unitaryRetract M).2)
  have hrel := symplectic_toBlocks_relations M.2
  have hKGT_M : (unitaryInclusion (unitaryRetract M) : Matrix (n ⊕ n) (n ⊕ n) ℝ)ᵀ * M.1 =
      (iwasawaDiag M : Matrix (n ⊕ n) (n ⊕ n) ℝ) *
        Matrix.fromBlocks 1 (symmShearBlock M.1) 0 1 := by
    nth_rw 1 [hKG, ← M.1.fromBlocks_toBlocks]
    rw [fromBlocks_transpose, fromBlocks_multiply, coe_iwasawaDiag, fromBlocks_multiply]
    simp only [transpose_neg, transpose_mul, hRmT, symmShearBlock,
      gramBlock_inv_eq_rpow_mul_rpow M.2, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
      add_zero, zero_add]
    have h11 : Rminus * aᵀ * a + Rminus * cᵀ * c = Rplus := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_add]
      exact hRmD
    have h12 : Rminus * aᵀ * b + Rminus * cᵀ * d =
        Rplus * (Rminus * Rminus * (aᵀ * b + cᵀ * d)) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hRpRm, one_mul, Matrix.mul_add]
      simp [Matrix.mul_assoc]
    have h21 : -(Rminus * cᵀ) * a + Rminus * aᵀ * c = 0 := by
      have h0 : -(cᵀ * a) + aᵀ * c = 0 := by rw [hrel.1, neg_add_cancel]
      calc -(Rminus * cᵀ) * a + Rminus * aᵀ * c = Rminus * (-(cᵀ * a) + aᵀ * c) := by
            simp [Matrix.mul_add, Matrix.mul_assoc]
        _ = 0 := by rw [h0, Matrix.mul_zero]
    have h22 : -(Rminus * cᵀ) * b + Rminus * aᵀ * d = Rminus := by
      have h1 : -(cᵀ * b) + aᵀ * d = 1 := by rw [← sub_eq_neg_add]; exact hrel.2.2
      calc -(Rminus * cᵀ) * b + Rminus * aᵀ * d = Rminus * (-(cᵀ * b) + aᵀ * d) := by
            simp [Matrix.mul_add, Matrix.mul_assoc]
        _ = Rminus := by rw [h1, Matrix.mul_one]
    change Matrix.fromBlocks (Rminus * aᵀ * a + Rminus * cᵀ * c)
        (Rminus * aᵀ * b + Rminus * cᵀ * d) (-(Rminus * cᵀ) * a + Rminus * aᵀ * c)
        (-(Rminus * cᵀ) * b + Rminus * aᵀ * d) = _
    rw [h11, h12, h21, h22]
  calc
    M.1 = ((unitaryInclusion (unitaryRetract M) : Matrix (n ⊕ n) (n ⊕ n) ℝ) *
            (unitaryInclusion (unitaryRetract M) : Matrix (n ⊕ n) (n ⊕ n) ℝ)ᵀ) * M.1 := by
      rw [hKG_mul_t, one_mul]
    _ = (unitaryInclusion (unitaryRetract M) : Matrix (n ⊕ n) (n ⊕ n) ℝ) *
          (iwasawaDiag M : Matrix (n ⊕ n) (n ⊕ n) ℝ) *
          Matrix.fromBlocks 1 (symmShearBlock M.1) 0 1 := by
      rw [Matrix.mul_assoc, hKGT_M, Matrix.mul_assoc]

theorem isSymm_symmShearBlock {M : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hM : M ∈ Matrix.symplecticGroup n ℝ) :
    (symmShearBlock M).IsSymm := by
  let Ms : Matrix.symplecticGroup n ℝ := ⟨M, hM⟩
  let P : Matrix.symplecticGroup n ℝ := unitaryInclusion (unitaryRetract Ms) * iwasawaDiag Ms
  have hPM : Ms.1 = P.1 * Matrix.fromBlocks 1 (symmShearBlock M) 0 1 := matrix_iwasawa_eq Ms
  have hPinv : (P⁻¹ : Matrix.symplecticGroup n ℝ).1 * P.1 = 1 :=
    congrArg Subtype.val (inv_mul_cancel P)
  have hfb : Matrix.fromBlocks 1 (symmShearBlock M) 0 1 = (P⁻¹ * Ms).1 := by
    calc
      Matrix.fromBlocks 1 (symmShearBlock M) 0 1 =
          ((P⁻¹ : Matrix.symplecticGroup n ℝ).1 * P.1) *
            Matrix.fromBlocks 1 (symmShearBlock M) 0 1 := by rw [hPinv, one_mul]
      _ = (P⁻¹ * Ms).1 := by rw [Matrix.mul_assoc, ← hPM]; rfl
  have hrel := (SymplecticGroup.fromBlocks_mem_iff.1 (hfb ▸ (P⁻¹ * Ms).2)).2.1
  simpa [Matrix.IsSymm] using hrel

theorem symmShearBlock_comm_eq {M : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hM : M ∈ Matrix.symplecticGroup n ℝ) :
    (gramBlock M)⁻¹ * (M.toBlocks₁₁ᵀ * M.toBlocks₁₂ + M.toBlocks₂₁ᵀ * M.toBlocks₂₂) =
      (M.toBlocks₁₂ᵀ * M.toBlocks₁₁ + M.toBlocks₂₂ᵀ * M.toBlocks₂₁) * (gramBlock M)⁻¹ := by
  have hDinvT : ((gramBlock M)⁻¹)ᵀ = (gramBlock M)⁻¹ := by
    rw [gramBlock_inv_eq_rpow_mul_rpow hM, transpose_mul,
      (isSymm_gramBlock_rpow hM (-(1 / 2 : ℝ))).eq]
  calc
    (gramBlock M)⁻¹ * (M.toBlocks₁₁ᵀ * M.toBlocks₁₂ + M.toBlocks₂₁ᵀ * M.toBlocks₂₂) =
        (symmShearBlock M)ᵀ := (isSymm_symmShearBlock hM).eq.symm
    _ = (M.toBlocks₁₂ᵀ * M.toBlocks₁₁ + M.toBlocks₂₂ᵀ * M.toBlocks₂₁) * (gramBlock M)⁻¹ := by
      simp [symmShearBlock, transpose_mul, transpose_add, hDinvT]

/-- The unipotent upper-triangular symplectic factor `fromBlocks 1 (symmShearBlock M) 0 1` of
`M ∈ symplecticGroup n ℝ`. -/
def iwasawaUnipotent (M : Matrix.symplecticGroup n ℝ) : Matrix.symplecticGroup n ℝ :=
  ⟨Matrix.fromBlocks 1 (symmShearBlock M.1) 0 1,
    SymplecticGroup.fromBlocks_upper_mem (isSymm_symmShearBlock M.2).eq⟩

@[simp]
theorem coe_iwasawaUnipotent (M : Matrix.symplecticGroup n ℝ) :
    (iwasawaUnipotent M : Matrix (n ⊕ n) (n ⊕ n) ℝ) =
      Matrix.fromBlocks 1 (symmShearBlock M.1) 0 1 := by rfl

theorem iwasawa_decomposition (M : Matrix.symplecticGroup n ℝ) :
    M = unitaryInclusion (unitaryRetract M) * iwasawaDiag M * iwasawaUnipotent M :=
  Subtype.ext (matrix_iwasawa_eq M)

/-- The canonical Iwasawa strong deformation retraction of `symplecticGroup n ℝ` onto the image of
`unitaryInclusion`. -/
def iwasawaDeform (M : Matrix.symplecticGroup n ℝ) (u : ℝ) : Matrix.symplecticGroup n ℝ :=
  unitaryInclusion (unitaryRetract M) *
    ⟨Matrix.fromBlocks (gramBlock M.1 ^ ((1 - u) / 2)) 0 0 (gramBlock M.1 ^ (-((1 - u) / 2))), by
      refine SymplecticGroup.fromBlocks_diagonal_mem ?_
      rw [(isSymm_gramBlock_rpow M.2 ((1 - u) / 2)).eq, gramBlock_rpow_add M.2]
      have hH := Matrix.isStrictlyPositive_iff_posDef.2 (posDef_gramBlock M.2)
      norm_num [CFC.rpow_zero _ hH.nonneg]⟩ *
    ⟨Matrix.fromBlocks 1 ((1 - u) • symmShearBlock M.1) 0 1,
      SymplecticGroup.fromBlocks_upper_mem (by rw [transpose_smul, (isSymm_symmShearBlock M.2).eq])⟩

@[simp]
theorem coe_iwasawaDeform (M : Matrix.symplecticGroup n ℝ) (u : ℝ) :
    (iwasawaDeform M u : Matrix (n ⊕ n) (n ⊕ n) ℝ) =
      (unitaryInclusion (unitaryRetract M) : Matrix (n ⊕ n) (n ⊕ n) ℝ) *
        Matrix.fromBlocks (gramBlock M.1 ^ ((1 - u) / 2)) 0 0
          (gramBlock M.1 ^ (-((1 - u) / 2))) *
        Matrix.fromBlocks 1 ((1 - u) • symmShearBlock M.1) 0 1 := by rfl

theorem continuous_iwasawaDeform :
    Continuous (fun p : Matrix.symplecticGroup n ℝ × ℝ ↦ iwasawaDeform p.1 p.2) := by
  refine Continuous.subtype_mk ?_ _
  simp only [Submonoid.coe_mul]
  have hKG : Continuous (fun p : Matrix.symplecticGroup n ℝ × ℝ ↦
      (unitaryInclusion (unitaryRetract p.1) : Matrix (n ⊕ n) (n ⊕ n) ℝ)) :=
    continuous_subtype_val.comp
      (continuous_unitaryInclusion.comp (continuous_unitaryRetract.comp continuous_fst))
  have hlog : Continuous (fun p : Matrix.symplecticGroup n ℝ × ℝ ↦
      cfc Real.log (gramBlock p.1.1)) :=
    (Matrix.contDiffOn_cfc_log (n := n) (𝕜 := ℝ) (k := 0)).continuousOn.comp_continuous
      (continuous_gramBlock.comp (continuous_subtype_val.comp continuous_fst))
      fun p ↦ posDef_gramBlock p.1.2
  have hexp : Continuous (NormedSpace.exp : Matrix n n ℝ → Matrix n n ℝ) :=
    (NormedSpace.contDiff_exp (𝕂 := ℝ) (k := (0 : ℕ∞ω))).continuous
  have hrpow (f : Matrix.symplecticGroup n ℝ × ℝ → ℝ) (hf : Continuous f) :
      Continuous (fun p : Matrix.symplecticGroup n ℝ × ℝ ↦ gramBlock p.1.1 ^ f p) :=
    (hexp.comp (hf.smul hlog)).congr fun p ↦
      ((posDef_gramBlock p.1.2).rpow_eq_exp_smul_cfc_log (f p)).symm
  have hRp := hrpow (fun p ↦ (1 - p.2) / 2) ((continuous_const.sub continuous_snd).div_const 2)
  have hRm := hrpow (fun p ↦ -((1 - p.2) / 2))
    (((continuous_const.sub continuous_snd).div_const 2).neg)
  have hdiag : Continuous (fun p : Matrix.symplecticGroup n ℝ × ℝ ↦
      Matrix.fromBlocks (gramBlock p.1.1 ^ ((1 - p.2) / 2)) 0 0
        (gramBlock p.1.1 ^ (-((1 - p.2) / 2)))) := by
    refine continuous_matrix ?_
    rintro (i | i) (j | j)
    · exact (continuous_apply j).comp ((continuous_apply i).comp hRp)
    · exact continuous_const
    · exact continuous_const
    · exact (continuous_apply j).comp ((continuous_apply i).comp hRm)
  have hDinv : Continuous (fun p : Matrix.symplecticGroup n ℝ × ℝ ↦ (gramBlock p.1.1)⁻¹) := by
    have hrm := hrpow (fun _ ↦ -(1 / 2 : ℝ)) continuous_const
    exact (hrm.mul hrm).congr fun p ↦ (gramBlock_inv_eq_rpow_mul_rpow p.1.2).symm
  have hM : Continuous (fun p : Matrix.symplecticGroup n ℝ × ℝ ↦ p.1.1) :=
    continuous_subtype_val.comp continuous_fst
  have hb11 : Continuous (fun p : Matrix.symplecticGroup n ℝ × ℝ ↦ p.1.1.toBlocks₁₁) :=
    (mkMatCLM (E := Matrix (n ⊕ n) (n ⊕ n) ℝ) (F := Matrix n n ℝ)
      { toFun := toBlocks₁₁, map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl }).continuous.comp hM
  have hb12 : Continuous (fun p : Matrix.symplecticGroup n ℝ × ℝ ↦ p.1.1.toBlocks₁₂) :=
    (mkMatCLM (E := Matrix (n ⊕ n) (n ⊕ n) ℝ) (F := Matrix n n ℝ)
      { toFun := toBlocks₁₂, map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl }).continuous.comp hM
  have hb21 : Continuous (fun p : Matrix.symplecticGroup n ℝ × ℝ ↦ p.1.1.toBlocks₂₁) :=
    (mkMatCLM (E := Matrix (n ⊕ n) (n ⊕ n) ℝ) (F := Matrix n n ℝ)
      { toFun := toBlocks₂₁, map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl }).continuous.comp hM
  have hb22 : Continuous (fun p : Matrix.symplecticGroup n ℝ × ℝ ↦ p.1.1.toBlocks₂₂) :=
    (mkMatCLM (E := Matrix (n ⊕ n) (n ⊕ n) ℝ) (F := Matrix n n ℝ)
      { toFun := toBlocks₂₂, map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl }).continuous.comp hM
  have hα : Continuous (fun p : Matrix.symplecticGroup n ℝ × ℝ ↦
      (1 - p.2) • symmShearBlock p.1.1) :=
    (continuous_const.sub continuous_snd).smul <|
      hDinv.mul ((hb11.matrix_transpose.mul hb12).add (hb21.matrix_transpose.mul hb22))
  have hunip : Continuous (fun p : Matrix.symplecticGroup n ℝ × ℝ ↦
      Matrix.fromBlocks (1 : Matrix n n ℝ) ((1 - p.2) • symmShearBlock p.1.1)
        0 (1 : Matrix n n ℝ)) := by
    refine continuous_matrix ?_
    rintro (i | i) (j | j)
    · exact continuous_const
    · exact (continuous_apply j).comp ((continuous_apply i).comp hα)
    · exact continuous_const
    · exact continuous_const
  exact (hKG.mul hdiag).mul hunip

@[simp]
theorem iwasawaDeform_zero (M : Matrix.symplecticGroup n ℝ) :
    iwasawaDeform M 0 = M := by
  refine Subtype.ext ?_
  rw [coe_iwasawaDeform]
  norm_num
  exact (matrix_iwasawa_eq M).symm

@[simp]
theorem iwasawaDeform_one (M : Matrix.symplecticGroup n ℝ) :
    iwasawaDeform M 1 = unitaryInclusion (unitaryRetract M) := by
  refine Subtype.ext ?_
  have hH := Matrix.isStrictlyPositive_iff_posDef.2 (posDef_gramBlock M.2)
  rw [coe_iwasawaDeform]
  norm_num [CFC.rpow_zero _ hH.nonneg, Matrix.fromBlocks_one]

theorem symmShearBlock_unitaryInclusion (A : Matrix.unitaryGroup n ℂ) :
    symmShearBlock (unitaryInclusion A : Matrix (n ⊕ n) (n ⊕ n) ℝ) = 0 := by
  have hrel := (symplectic_toBlocks_relations (unitaryInclusion A).2).1
  have hab_cd : (unitaryInclusion A).1.toBlocks₁₁ᵀ * (unitaryInclusion A).1.toBlocks₁₂ +
      (unitaryInclusion A).1.toBlocks₂₁ᵀ * (unitaryInclusion A).1.toBlocks₂₂ = 0 := by
    have h12 : (unitaryInclusion A).1.toBlocks₁₂ = -(unitaryInclusion A).1.toBlocks₂₁ := by
      ext i j; simp [coe_unitaryInclusion, toBlocks₁₂, toBlocks₂₁]
    have h22 : (unitaryInclusion A).1.toBlocks₂₂ = (unitaryInclusion A).1.toBlocks₁₁ := by
      ext i j; simp [coe_unitaryInclusion, toBlocks₂₂, toBlocks₁₁]
    rw [h12, h22, Matrix.mul_neg, hrel, neg_add_cancel]
  rw [symmShearBlock, hab_cd, Matrix.mul_zero]

@[simp]
theorem iwasawaDeform_unitaryInclusion (A : Matrix.unitaryGroup n ℂ) (u : ℝ) :
    iwasawaDeform (unitaryInclusion A) u = unitaryInclusion A := by
  refine Subtype.ext ?_
  rw [coe_iwasawaDeform, unitaryRetract_unitaryInclusion, gramBlock_unitaryInclusion,
    CFC.one_rpow, CFC.one_rpow, symmShearBlock_unitaryInclusion, smul_zero,
    Matrix.fromBlocks_one, mul_one, mul_one]

end RetractionAndIwasawa

end Papers.arxiv_2609_03061
