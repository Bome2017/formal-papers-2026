module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Varun Sivashankar, "Upper bound on the
   $k$-th eigenvalue of a graph", arXiv:2603.28738, https://arxiv.org/abs/2603.28738v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
public import Mathlib.GroupTheory.Perm.Fin
public import Papers.arxiv_2603_28738.Defs
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Spherical Positive-Semidefinite Kernels and Four-Tensor Embeddings

This module establishes positive semidefiniteness on the unit sphere `S^{r-1} ⊆ ℝ^r` (`r ≥ 2`) for
the quadratic polynomial kernel `f_2^r(t) = t^2 - 1 / r` and the quartic polynomial kernel
`f_4^r(t) = t^4 - 3 / (r (r + 2))`, together with the Gegenbauer polynomial identities from
Varun Sivashankar, *Upper bound on the $k$-th eigenvalue of a graph* (`arXiv:2603.28738v1`).

Both positive-semidefiniteness proofs construct explicit isometric embeddings of `S^{r-1}` into
finite-dimensional Euclidean spaces so that the kernel matrices arise as Gram matrices:
* `phiMap r u = u uᵀ - (1 / r) I_r` into `(Matrix (Fin r) (Fin r) ℝ, ⟪·, ·⟫_F)` for `f_2^r`;
* `psiMap r u = u^{⊗ 4} - Ω_r` into the space `FourTensor r` of symmetric `4`-tensors for `f_4^r`.

## Main declarations

* `Papers.arxiv_2603_28738.posSemidef_gramMatrix`: positive semidefiniteness of the Gram matrix
  `(⟪v i, v j⟫_ℝ)_{i,j}` in any real inner product space.
* `Papers.arxiv_2603_28738.IsSphericalPSD.sum_mul_mul_nonneg`: nonnegativity of the quadratic
  form `∑ i, ∑ j, c i * c j * f ⟪u i, u j⟫_ℝ` for unit vectors `u i` and `IsSphericalPSD r f`.
* `Papers.arxiv_2603_28738.frobenius_phiMap_eq_f2Kernel`,
  `Papers.arxiv_2603_28738.isSphericalPSD_f2Kernel`: Frobenius inner product identity
  `⟪φ(u), φ(v)⟫_ℝ = f_2^r(⟪u, v⟫_ℝ)` on `S^{r-1}` and spherical positive semidefiniteness of
  `f_2^r`.
* `Papers.arxiv_2603_28738.FourTensor`, `Papers.arxiv_2603_28738.IsSymmetricFourTensor`,
  `Papers.arxiv_2603_28738.tensorPow4`, `Papers.arxiv_2603_28738.isotropicFourTensorC`,
  `Papers.arxiv_2603_28738.omegaFourTensor`, `Papers.arxiv_2603_28738.psiMap`: the Euclidean
  `4`-tensor space, index-permutation symmetry predicate, and traceless `4`-tensor map `ψ`.
* `Papers.arxiv_2603_28738.inner_tensorPow4`,
  `Papers.arxiv_2603_28738.inner_tensorPow4_omegaFourTensor`,
  `Papers.arxiv_2603_28738.inner_isotropicFourTensorC_self`,
  `Papers.arxiv_2603_28738.inner_omegaFourTensor_self`,
  `Papers.arxiv_2603_28738.inner_psiMap_eq_f4Kernel`,
  `Papers.arxiv_2603_28738.isSphericalPSD_f4Kernel`: complete `4`-tensor inner-product
  computations and spherical positive semidefiniteness of `f_4^r`.
* `Papers.arxiv_2603_28738.f2Kernel_eq_unitNormalized_gegenbauerPoly`,
  `Papers.arxiv_2603_28738.f4Kernel_eq_unitNormalized_gegenbauerPoly`: decompositions of `f_2^r`
  and `f_4^r` into unit-normalized Gegenbauer polynomials `G_ℓ^{r/2-1}(t) / G_ℓ^{r/2-1}(1)` for
  `r ≥ 3`, accompanied by counterexamples `f2Kernel_two_one_ne_unnormalized_gegenbauerPoly` and
  `f2Kernel_four_one_ne_unnormalized_gegenbauerPoly` for unnormalized `G_2^{r/2-1}`.

## Source correspondence

* `main.tex` lines 160-197, `\label{lem:psd2}`
  (`frobenius_phiMap_eq_f2Kernel`, `isSphericalPSD_f2Kernel`)
* `main.tex` lines 202-208 & 605-736, `\label{lem:psd4}` and
  Appendix (`FourTensor`, `IsSymmetricFourTensor`, `tensorPow4`, `isotropicFourTensorC`,
  `omegaFourTensor`, `psiMap`, `inner_psiMap_eq_f4Kernel`, `isSphericalPSD_f4Kernel`)
* `main.tex` lines 210-217, Remark 2.4
  (`f2Kernel_eq_unitNormalized_gegenbauerPoly`, `f4Kernel_eq_unitNormalized_gegenbauerPoly`)

## Formalization Notes

In `main.tex` lines 212-216 (Remark 2.4), `G_ℓ^λ` is introduced via
the standard generating function `(1 - 2 t x + x^2)^{-λ} = ∑_{ℓ ≥ 0} G_ℓ^λ(t) x^ℓ`, for which
`G_ℓ^λ(1) = binom(ℓ + 2λ - 1, ℓ)`, while line 216 writes `f_2^r = ((r - 1) / r) G_2^{r/2-1}` and
`f_4^r = ((r - 1)(r + 1) / ((r + 2)(r + 4))) G_4^{r/2-1} + (6 / (r + 4)) f_2^r` using the
unit-normalized convention `G_ℓ^λ(1) = 1` (valid for `r ≥ 3`, whereas `G_2^0 = 0` at `r = 2`).
Both the exact unit-normalized identities for `r ≥ 3` and the concrete unnormalized discrepancies
at `r = 2` and `r = 4` are formalized below; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2603_28738

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Gram Matrices and Quadratic Forms for Spherical PSD Kernels -/

/-- For any finite family of vectors `v : ι → E` in a real inner product space, the quadratic form
of the Gram matrix `(⟪v i, v j⟫_ℝ)_{i,j}` at `x : ι → ℝ` equals `‖∑ i, x i • v i‖^2`. -/
theorem dotProduct_gramMatrix_mulVec {E ι : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] (v : ι → E) (x : ι → ℝ) :
    x ⬝ᵥ (Matrix.of fun i j : ι ↦ inner ℝ (v i) (v j)) *ᵥ x = ‖∑ i : ι, x i • v i‖ ^ 2 := by
  rw [sq, ← real_inner_self_eq_norm_mul_norm, inner_sum]
  simp only [sum_inner, real_inner_smul_left, real_inner_smul_right, dotProduct, Matrix.mulVec,
    Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_comm (v j) (v i)]
  ring

/-- The Gram matrix `(⟪v i, v j⟫_ℝ)_{i,j}` of any finite family of vectors in a real inner product
space is positive semidefinite. -/
theorem posSemidef_gramMatrix {E ι : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Finite ι] (v : ι → E) :
    Matrix.PosSemidef (Matrix.of fun i j : ι ↦ inner ℝ (v i) (v j)) := by
  cases nonempty_fintype ι
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, real_inner_comm]
  · rw [star_trivial, dotProduct_gramMatrix_mulVec]
    exact sq_nonneg _

/-- Any scalar function `f : ℝ → ℝ` realized on unit vectors `u, v ∈ S^{r-1}` as an inner product
`⟪Φ u, Φ v⟫_ℝ` in a real inner product space is positive semidefinite on `S^{r-1}`. -/
theorem isSphericalPSD_of_inner_eq {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℕ} {f : ℝ → ℝ} (Φ : EuclideanSpace ℝ (Fin r) → E)
    (hΦ : ∀ u v : EuclideanSpace ℝ (Fin r), ‖u‖ = 1 → ‖v‖ = 1 →
      inner ℝ (Φ u) (Φ v) = f (inner ℝ u v)) :
    IsSphericalPSD r f := by
  rw [isSphericalPSD_iff]
  intro n u hu
  have hgram :
      (Matrix.of fun i j : Fin n ↦ f (inner ℝ (u i) (u j))) =
        Matrix.of fun i j : Fin n ↦ inner ℝ (Φ (u i)) (Φ (u j)) := by
    ext i j
    have hui : ‖u i‖ = 1 := by simpa using hu i
    have huj : ‖u j‖ = 1 := by simpa using hu j
    simp [hΦ (u i) (u j) hui huj]
  rw [hgram]
  exact posSemidef_gramMatrix (fun i : Fin n ↦ Φ (u i))

/-- Universe-polymorphic finite-index positive semidefiniteness of kernel matrices associated to a
spherical positive-semidefinite function `f`. -/
theorem IsSphericalPSD.posSemidef {r : ℕ} {f : ℝ → ℝ} (hf : IsSphericalPSD r f)
    {ι : Type*} [Finite ι] {u : ι → EuclideanSpace ℝ (Fin r)} (hu : ∀ i, ‖u i‖ = 1) :
    Matrix.PosSemidef (Matrix.of fun i j : ι ↦ f (inner ℝ (u i) (u j))) := by
  cases nonempty_fintype ι
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hfin := isSphericalPSD_iff.mp hf (Fintype.card ι) (u ∘ e.symm) fun j ↦ by
    simp [hu (e.symm j)]
  have hre := hfin.submatrix e
  convert hre using 1
  ext i j
  simp

/-- If `f` is positive semidefinite on `S^{r-1}`, then for every finite family of unit vectors
`u : ι → S^{r-1}` and real weights `c : ι → ℝ`, the double sum `∑ i, ∑ j, c i * c j * f ⟪u i, u j⟫`
is nonnegative. -/
theorem IsSphericalPSD.sum_mul_mul_nonneg {r : ℕ} {f : ℝ → ℝ} (hf : IsSphericalPSD r f)
    {ι : Type*} [Fintype ι] {u : ι → EuclideanSpace ℝ (Fin r)} (hu : ∀ i, ‖u i‖ = 1)
    (c : ι → ℝ) :
    0 ≤ ∑ i : ι, ∑ j : ι, c i * c j * f (inner ℝ (u i) (u j)) := by
  have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hf.posSemidef hu)).2 c
  rw [star_trivial] at hpsd
  refine hpsd.trans_eq ?_
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-! ### 2. Quadratic Spherical Kernel `f_2^r` and Matrix Embedding `φ` -/

private theorem euclidean_inner_eq_sum_mul {r : ℕ} (u v : EuclideanSpace ℝ (Fin r)) :
    inner ℝ u v = ∑ a : Fin r, u.ofLp a * v.ofLp a := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp [mul_comm]

private theorem euclidean_sum_sq_eq_norm_sq {r : ℕ} (u : EuclideanSpace ℝ (Fin r)) :
    (∑ a : Fin r, u.ofLp a * u.ofLp a) = ‖u‖ ^ 2 := by
  rw [← euclidean_inner_eq_sum_mul, real_inner_self_eq_norm_sq]

/-- The matrix `φ(u) = u uᵀ - (1 / r) I_r` is symmetric for every `u ∈ ℝ^r`. -/
@[simp]
theorem transpose_phiMap (r : ℕ) (u : EuclideanSpace ℝ (Fin r)) :
    (phiMap r u)ᵀ = phiMap r u := by
  ext a b
  simp [phiMap_apply, Matrix.one_apply, mul_comm, eq_comm]

/-- For `r ≥ 1` and unit vectors `u, v ∈ ℝ^r`, the trace `tr((φ u)ᵀ (φ v))` equals
`f_2^r(⟪u, v⟫_ℝ)`. -/
theorem trace_transpose_phiMap_mul_phiMap_of_norm_eq_one {r : ℕ} (hr : 1 ≤ r)
    {u v : EuclideanSpace ℝ (Fin r)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ((phiMap r u)ᵀ * phiMap r v).trace = f2Kernel r (inner ℝ u v) := by
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  have htr_uv :
      (Matrix.vecMulVec u.ofLp u.ofLp * Matrix.vecMulVec v.ofLp v.ofLp).trace =
        inner ℝ u v ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      euclidean_inner_eq_sum_mul, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  have htr_u : (Matrix.vecMulVec u.ofLp u.ofLp).trace = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply,
      euclidean_sum_sq_eq_norm_sq, hu, one_pow]
  have htr_v : (Matrix.vecMulVec v.ofLp v.ofLp).trace = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply,
      euclidean_sum_sq_eq_norm_sq, hv, one_pow]
  rw [transpose_phiMap, phiMap_def, phiMap_def]
  simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, htr_uv, htr_u, htr_v,
    smul_eq_mul, f2Kernel_apply]
  field_simp
  ring

/-- For `r ≥ 1` and unit vectors `u, v ∈ ℝ^r` (`‖u‖ = 1`, `‖v‖ = 1`), the Frobenius inner product
`⟪φ(u), φ(v)⟫_ℝ` equals `f_2^r(⟪u, v⟫_ℝ)`. -/
theorem frobenius_phiMap_eq_f2Kernel_of_norm_eq_one {r : ℕ} (hr : 1 ≤ r)
    {u v : EuclideanSpace ℝ (Fin r)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ⟪phiMap r u, phiMap r v⟫_ℝ = f2Kernel r (inner ℝ u v) := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  exact trace_transpose_phiMap_mul_phiMap_of_norm_eq_one hr hu hv

/-- For `r ≥ 2` and `u, v ∈ S^{r-1}`, `tr((φ u)ᵀ (φ v)) = f_2^r(⟪u, v⟫_ℝ)`. -/
theorem trace_transpose_phiMap_mul_phiMap {r : ℕ} (hr : 2 ≤ r)
    {u v : EuclideanSpace ℝ (Fin r)}
    (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1)
    (hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1) :
    ((phiMap r u)ᵀ * phiMap r v).trace = f2Kernel r (inner ℝ u v) :=
  trace_transpose_phiMap_mul_phiMap_of_norm_eq_one (by omega)
    (by simpa using hu) (by simpa using hv)

/-- For `r ≥ 2` and `u, v ∈ S^{r-1}`, the Frobenius inner product `⟪φ(u), φ(v)⟫_ℝ` equals
`f_2^r(⟪u, v⟫_ℝ)`. -/
theorem frobenius_phiMap_eq_f2Kernel {r : ℕ} (hr : 2 ≤ r)
    {u v : EuclideanSpace ℝ (Fin r)}
    (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1)
    (hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1) :
    ⟪phiMap r u, phiMap r v⟫_ℝ = f2Kernel r (inner ℝ u v) :=
  frobenius_phiMap_eq_f2Kernel_of_norm_eq_one (by omega)
    (by simpa using hu) (by simpa using hv)

/-- For `r ≥ 2`, the quadratic polynomial kernel `f_2^r(t) = t^2 - 1 / r` is positive semidefinite
on the unit sphere `S^{r-1}`. -/
theorem isSphericalPSD_f2Kernel {r : ℕ} (hr : 2 ≤ r) : IsSphericalPSD r (f2Kernel r) :=
  isSphericalPSD_of_inner_eq (phiMap r) fun _ _ hu hv ↦
    frobenius_phiMap_eq_f2Kernel_of_norm_eq_one (by omega) hu hv

/-! ### 3. Symmetric Four-Tensors and Quartic Spherical Kernel `f_4^r` -/

/-- The real Euclidean space of `4`-tensors of shape `r × r × r × r`, endowed with the entrywise
Frobenius inner product `⟪T, S⟫_ℝ = ∑_{i,j,k,l} T_{ijkl} S_{ijkl}`. -/
abbrev FourTensor (r : ℕ) : Type :=
  EuclideanSpace ℝ (Fin r × Fin r × Fin r × Fin r)

/-- Canonical equivalence between `4`-tuples `Fin 4 → Fin r` and `Fin r × Fin r × Fin r × Fin r`. -/
def fourIndexEquiv (r : ℕ) : (Fin 4 → Fin r) ≃ Fin r × Fin r × Fin r × Fin r where
  toFun f := (f 0, f 1, f 2, f 3)
  invFun := fun (i, j, k, l) m ↦
    match m with
    | ⟨0, _⟩ => i
    | ⟨1, _⟩ => j
    | ⟨2, _⟩ => k
    | ⟨3, _⟩ => l
  left_inv f := by
    funext m
    fin_cases m <;> rfl
  right_inv := fun ⟨_, _, _, _⟩ ↦ rfl

@[simp]
theorem fourIndexEquiv_apply (r : ℕ) (f : Fin 4 → Fin r) :
    fourIndexEquiv r f = (f 0, f 1, f 2, f 3) := by
  rfl

/-- Action of a permutation `σ : Equiv.Perm (Fin 4)` on `4`-tensor indices `(i, j, k, l)`. -/
def permuteFourIndex {r : ℕ} (σ : Equiv.Perm (Fin 4))
    (idx : Fin r × Fin r × Fin r × Fin r) : Fin r × Fin r × Fin r × Fin r :=
  fourIndexEquiv r ((fourIndexEquiv r).symm idx ∘ σ)

theorem permuteFourIndex_def {r : ℕ} (σ : Equiv.Perm (Fin 4))
    (idx : Fin r × Fin r × Fin r × Fin r) :
    permuteFourIndex σ idx = fourIndexEquiv r ((fourIndexEquiv r).symm idx ∘ σ) := by
  rfl

/-- A `4`-tensor `T` is symmetric if its entries are invariant under every permutation
`σ : Equiv.Perm (Fin 4)` of the four indices. -/
def IsSymmetricFourTensor {r : ℕ} (T : FourTensor r) : Prop :=
  ∀ (σ : Equiv.Perm (Fin 4)) (idx : Fin r × Fin r × Fin r × Fin r),
    T.ofLp (permuteFourIndex σ idx) = T.ofLp idx

theorem isSymmetricFourTensor_def {r : ℕ} (T : FourTensor r) :
    IsSymmetricFourTensor T =
      ∀ (σ : Equiv.Perm (Fin 4)) (idx : Fin r × Fin r × Fin r × Fin r),
        T.ofLp (permuteFourIndex σ idx) = T.ofLp idx := by
  rfl

@[simp, grind =]
theorem isSymmetricFourTensor_iff {r : ℕ} {T : FourTensor r} :
    IsSymmetricFourTensor T ↔
      ∀ (σ : Equiv.Perm (Fin 4)) (idx : Fin r × Fin r × Fin r × Fin r),
        T.ofLp (permuteFourIndex σ idx) = T.ofLp idx := by
  rfl

private theorem isSymmetricFourTensor_iff_comp {r : ℕ} {T : FourTensor r} :
    IsSymmetricFourTensor T ↔
      ∀ (σ : Equiv.Perm (Fin 4)) (f : Fin 4 → Fin r),
        T.ofLp (fourIndexEquiv r (f ∘ σ)) = T.ofLp (fourIndexEquiv r f) := by
  rw [isSymmetricFourTensor_iff]
  constructor
  · intro h σ f
    have h1 := h σ (fourIndexEquiv r f)
    rwa [permuteFourIndex_def, Equiv.symm_apply_apply] at h1
  · intro h σ idx
    rw [permuteFourIndex_def]
    simpa using h σ ((fourIndexEquiv r).symm idx)

/-- Scalar multiples of symmetric `4`-tensors are symmetric. -/
theorem IsSymmetricFourTensor.smul {r : ℕ} {T : FourTensor r} (c : ℝ)
    (hT : IsSymmetricFourTensor T) : IsSymmetricFourTensor (c • T) := by
  rw [isSymmetricFourTensor_iff] at hT ⊢
  intro σ idx
  simp [hT σ idx]

/-- Differences of symmetric `4`-tensors are symmetric. -/
theorem IsSymmetricFourTensor.sub {r : ℕ} {T S : FourTensor r}
    (hT : IsSymmetricFourTensor T) (hS : IsSymmetricFourTensor S) :
    IsSymmetricFourTensor (T - S) := by
  rw [isSymmetricFourTensor_iff] at hT hS ⊢
  intro σ idx
  simp [hT σ idx, hS σ idx]

/-- The `4`-fold tensor power `u^{⊗ 4}` of `u ∈ ℝ^r`, with entry `u_i u_j u_k u_l` at
`(i, j, k, l)`. -/
noncomputable def tensorPow4 (r : ℕ) (u : EuclideanSpace ℝ (Fin r)) : FourTensor r :=
  WithLp.toLp 2 fun idx : Fin r × Fin r × Fin r × Fin r ↦
    u.ofLp idx.1 * u.ofLp idx.2.1 * u.ofLp idx.2.2.1 * u.ofLp idx.2.2.2

theorem tensorPow4_def (r : ℕ) (u : EuclideanSpace ℝ (Fin r)) :
    tensorPow4 r u =
      WithLp.toLp 2 fun idx : Fin r × Fin r × Fin r × Fin r ↦
        u.ofLp idx.1 * u.ofLp idx.2.1 * u.ofLp idx.2.2.1 * u.ofLp idx.2.2.2 := by
  rfl

@[simp, grind =]
theorem tensorPow4_ofLp_apply (r : ℕ) (u : EuclideanSpace ℝ (Fin r)) (i j k l : Fin r) :
    (tensorPow4 r u).ofLp (i, j, k, l) = u.ofLp i * u.ofLp j * u.ofLp k * u.ofLp l := by
  rfl

/-- The unnormalized isotropic symmetric `4`-tensor `C` with entries
`C_{ijkl} = δ_{ij} δ_{kl} + δ_{ik} δ_{jl} + δ_{il} δ_{jk}`. -/
noncomputable def isotropicFourTensorC (r : ℕ) : FourTensor r :=
  WithLp.toLp 2 fun idx : Fin r × Fin r × Fin r × Fin r ↦
    (if idx.1 = idx.2.1 then (1 : ℝ) else 0) *
      (if idx.2.2.1 = idx.2.2.2 then (1 : ℝ) else 0) +
    (if idx.1 = idx.2.2.1 then (1 : ℝ) else 0) *
      (if idx.2.1 = idx.2.2.2 then (1 : ℝ) else 0) +
    (if idx.1 = idx.2.2.2 then (1 : ℝ) else 0) *
      (if idx.2.1 = idx.2.2.1 then (1 : ℝ) else 0)

theorem isotropicFourTensorC_def (r : ℕ) :
    isotropicFourTensorC r =
      WithLp.toLp 2 fun idx : Fin r × Fin r × Fin r × Fin r ↦
        (if idx.1 = idx.2.1 then (1 : ℝ) else 0) *
          (if idx.2.2.1 = idx.2.2.2 then (1 : ℝ) else 0) +
        (if idx.1 = idx.2.2.1 then (1 : ℝ) else 0) *
          (if idx.2.1 = idx.2.2.2 then (1 : ℝ) else 0) +
        (if idx.1 = idx.2.2.2 then (1 : ℝ) else 0) *
          (if idx.2.1 = idx.2.2.1 then (1 : ℝ) else 0) := by
  rfl

@[simp, grind =]
theorem isotropicFourTensorC_ofLp_apply (r : ℕ) (i j k l : Fin r) :
    (isotropicFourTensorC r).ofLp (i, j, k, l) =
      (if i = j then (1 : ℝ) else 0) * (if k = l then (1 : ℝ) else 0) +
      (if i = k then (1 : ℝ) else 0) * (if j = l then (1 : ℝ) else 0) +
      (if i = l then (1 : ℝ) else 0) * (if j = k then (1 : ℝ) else 0) := by
  rfl

/-- The normalized isotropic symmetric `4`-tensor `Ω = (1 / (r (r + 2))) • C`. -/
noncomputable def omegaFourTensor (r : ℕ) : FourTensor r :=
  (1 / ((r : ℝ) * ((r : ℝ) + 2))) • isotropicFourTensorC r

theorem omegaFourTensor_def (r : ℕ) :
    omegaFourTensor r = (1 / ((r : ℝ) * ((r : ℝ) + 2))) • isotropicFourTensorC r := by
  rfl

@[simp, grind =]
theorem omegaFourTensor_ofLp_apply (r : ℕ) (i j k l : Fin r) :
    (omegaFourTensor r).ofLp (i, j, k, l) =
      (1 / ((r : ℝ) * ((r : ℝ) + 2))) * (isotropicFourTensorC r).ofLp (i, j, k, l) := by
  simp [omegaFourTensor_def]

/-- The harmonic `4`-tensor embedding `ψ(u) = u^{⊗ 4} - Ω`. -/
noncomputable def psiMap (r : ℕ) (u : EuclideanSpace ℝ (Fin r)) : FourTensor r :=
  tensorPow4 r u - omegaFourTensor r

theorem psiMap_def (r : ℕ) (u : EuclideanSpace ℝ (Fin r)) :
    psiMap r u = tensorPow4 r u - omegaFourTensor r := by
  rfl

@[simp, grind =]
theorem psiMap_ofLp_apply (r : ℕ) (u : EuclideanSpace ℝ (Fin r)) (i j k l : Fin r) :
    (psiMap r u).ofLp (i, j, k, l) =
      (tensorPow4 r u).ofLp (i, j, k, l) - (omegaFourTensor r).ofLp (i, j, k, l) := by
  simp [psiMap_def]

/-- For every `u ∈ ℝ^r`, the `4`-fold tensor power `u^{⊗ 4}` is a symmetric `4`-tensor. -/
theorem isSymmetricFourTensor_tensorPow4 (r : ℕ) (u : EuclideanSpace ℝ (Fin r)) :
    IsSymmetricFourTensor (tensorPow4 r u) := by
  rw [isSymmetricFourTensor_iff_comp]
  intro σ f
  have hprod : ∀ g : Fin 4 → Fin r,
      (tensorPow4 r u).ofLp (fourIndexEquiv r g) = ∏ m : Fin 4, u.ofLp (g m) := by
    intro g
    simp [Fin.prod_univ_four]
  rw [hprod, hprod]
  exact Equiv.prod_comp σ fun m ↦ u.ofLp (f m)

/-- The isotropic `4`-tensor `C` is symmetric under all permutations of its four indices. -/
theorem isSymmetricFourTensor_isotropicFourTensorC (r : ℕ) :
    IsSymmetricFourTensor (isotropicFourTensorC r) := by
  rw [isSymmetricFourTensor_iff_comp]
  intro σ
  induction σ using Equiv.Perm.swap_induction_on with
  | one =>
    intro f
    rfl
  | swap_mul τ a b _ ih =>
    intro f
    have hcomp : f ∘ ⇑(Equiv.swap a b * τ) = (f ∘ ⇑(Equiv.swap a b)) ∘ ⇑τ := rfl
    rw [hcomp, ih (f ∘ ⇑(Equiv.swap a b))]
    have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by fin_cases a <;> decide
    have hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by fin_cases b <;> decide
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      simp only [Fin.isValue, fourIndexEquiv_apply, isotropicFourTensorC_ofLp_apply,
        Function.comp_apply, Equiv.swap_apply_def, Fin.reduceEq, ↓reduceIte,
        @eq_comm _ (f 1) (f 0), @eq_comm _ (f 2) (f 0), @eq_comm _ (f 2) (f 1),
        @eq_comm _ (f 3) (f 0), @eq_comm _ (f 3) (f 1), @eq_comm _ (f 3) (f 2)] <;>
      ring

/-- The normalized isotropic `4`-tensor `Ω` is symmetric under all index permutations. -/
theorem isSymmetricFourTensor_omegaFourTensor (r : ℕ) :
    IsSymmetricFourTensor (omegaFourTensor r) := by
  rw [omegaFourTensor_def]
  exact (isSymmetricFourTensor_isotropicFourTensorC r).smul _

/-- For every `u ∈ ℝ^r`, `ψ(u) = u^{⊗ 4} - Ω` is a symmetric `4`-tensor. -/
theorem isSymmetricFourTensor_psiMap (r : ℕ) (u : EuclideanSpace ℝ (Fin r)) :
    IsSymmetricFourTensor (psiMap r u) := by
  rw [psiMap_def]
  exact (isSymmetricFourTensor_tensorPow4 r u).sub (isSymmetricFourTensor_omegaFourTensor r)

/-! ### 4. Four-Tensor Inner Product Identities and Proof of PSD for `f_4^r` -/

/-- Expansion of the Frobenius inner product on `FourTensor r` as an iterated `4`-fold sum over
indices `i, j, k, l : Fin r`. -/
theorem fourTensor_inner_eq_sum {r : ℕ} (T S : FourTensor r) :
    inner ℝ T S =
      ∑ i : Fin r, ∑ j : Fin r, ∑ k : Fin r, ∑ l : Fin r,
        T.ofLp (i, j, k, l) * S.ofLp (i, j, k, l) := by
  rw [PiLp.inner_apply]
  simp only [Fintype.sum_prod_type, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- For all `u, v ∈ ℝ^r`, the Frobenius inner product `⟪u^{⊗ 4}, v^{⊗ 4}⟫_ℝ` equals
`⟪u, v⟫_ℝ ^ 4`. -/
theorem inner_tensorPow4 (r : ℕ) (u v : EuclideanSpace ℝ (Fin r)) :
    inner ℝ (tensorPow4 r u) (tensorPow4 r v) = (inner ℝ u v) ^ 4 := by
  rw [fourTensor_inner_eq_sum, euclidean_inner_eq_sum_mul]
  have hterm :
      (∑ i : Fin r, ∑ j : Fin r, ∑ k : Fin r, ∑ l : Fin r,
          (tensorPow4 r u).ofLp (i, j, k, l) * (tensorPow4 r v).ofLp (i, j, k, l)) =
        (∑ i : Fin r, u.ofLp i * v.ofLp i) *
          ((∑ j : Fin r, u.ofLp j * v.ofLp j) *
            ((∑ k : Fin r, u.ofLp k * v.ofLp k) *
              (∑ l : Fin r, u.ofLp l * v.ofLp l))) := by
    simp only [tensorPow4_ofLp_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [hterm]
  ring

/-- For every `u ∈ ℝ^r`, `⟪u^{⊗ 4}, C⟫_ℝ = 3 ‖u‖^4`. -/
theorem inner_tensorPow4_isotropicFourTensorC (r : ℕ) (u : EuclideanSpace ℝ (Fin r)) :
    inner ℝ (tensorPow4 r u) (isotropicFourTensorC r) = 3 * ‖u‖ ^ 4 := by
  rw [fourTensor_inner_eq_sum]
  have h1 :
      (∑ i : Fin r, ∑ j : Fin r, ∑ k : Fin r, ∑ l : Fin r,
          u.ofLp i * u.ofLp j * u.ofLp k * u.ofLp l *
            ((if i = j then (1 : ℝ) else 0) * (if k = l then (1 : ℝ) else 0))) = ‖u‖ ^ 4 := by
    have hsplit :
        (∑ i : Fin r, ∑ j : Fin r, ∑ k : Fin r, ∑ l : Fin r,
            u.ofLp i * u.ofLp j * u.ofLp k * u.ofLp l *
              ((if i = j then (1 : ℝ) else 0) * (if k = l then (1 : ℝ) else 0))) =
          (∑ i : Fin r, ∑ j : Fin r, u.ofLp i * u.ofLp j * (if i = j then (1 : ℝ) else 0)) *
            (∑ k : Fin r, ∑ l : Fin r,
              u.ofLp k * u.ofLp l * (if k = l then (1 : ℝ) else 0)) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    rw [hsplit]
    simp only [mul_boole, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      euclidean_sum_sq_eq_norm_sq]
    ring
  have h2 :
      (∑ i : Fin r, ∑ j : Fin r, ∑ k : Fin r, ∑ l : Fin r,
          u.ofLp i * u.ofLp j * u.ofLp k * u.ofLp l *
            ((if i = k then (1 : ℝ) else 0) * (if j = l then (1 : ℝ) else 0))) = ‖u‖ ^ 4 := by
    have hsplit :
        (∑ i : Fin r, ∑ j : Fin r, ∑ k : Fin r, ∑ l : Fin r,
            u.ofLp i * u.ofLp j * u.ofLp k * u.ofLp l *
              ((if i = k then (1 : ℝ) else 0) * (if j = l then (1 : ℝ) else 0))) =
          ∑ i : Fin r, ∑ j : Fin r,
            (∑ k : Fin r, u.ofLp i * u.ofLp k * (if i = k then (1 : ℝ) else 0)) *
              (∑ l : Fin r, u.ofLp j * u.ofLp l * (if j = l then (1 : ℝ) else 0)) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    rw [hsplit]
    simp only [mul_boole, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul,
      ← Finset.mul_sum, euclidean_sum_sq_eq_norm_sq]
    ring
  have h3 :
      (∑ i : Fin r, ∑ j : Fin r, ∑ k : Fin r, ∑ l : Fin r,
          u.ofLp i * u.ofLp j * u.ofLp k * u.ofLp l *
            ((if i = l then (1 : ℝ) else 0) * (if j = k then (1 : ℝ) else 0))) = ‖u‖ ^ 4 := by
    have hsplit :
        (∑ i : Fin r, ∑ j : Fin r, ∑ k : Fin r, ∑ l : Fin r,
            u.ofLp i * u.ofLp j * u.ofLp k * u.ofLp l *
              ((if i = l then (1 : ℝ) else 0) * (if j = k then (1 : ℝ) else 0))) =
          ∑ i : Fin r, ∑ j : Fin r,
            (∑ k : Fin r, u.ofLp j * u.ofLp k * (if j = k then (1 : ℝ) else 0)) *
              (∑ l : Fin r, u.ofLp i * u.ofLp l * (if i = l then (1 : ℝ) else 0)) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    rw [hsplit]
    simp only [mul_boole, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul,
      ← Finset.mul_sum, euclidean_sum_sq_eq_norm_sq]
    ring
  simp only [tensorPow4_ofLp_apply, isotropicFourTensorC_ofLp_apply, mul_add,
    Finset.sum_add_distrib, h1, h2, h3]
  ring

/-- For every unit vector `u ∈ ℝ^r` (`‖u‖ = 1`), `⟪u^{⊗ 4}, Ω⟫_ℝ = 3 / (r (r + 2))`. -/
theorem inner_tensorPow4_omegaFourTensor {r : ℕ} {u : EuclideanSpace ℝ (Fin r)} (hu : ‖u‖ = 1) :
    inner ℝ (tensorPow4 r u) (omegaFourTensor r) = 3 / ((r : ℝ) * ((r : ℝ) + 2)) := by
  rw [omegaFourTensor_def, real_inner_smul_right, inner_tensorPow4_isotropicFourTensorC, hu]
  ring

/-- Squared Frobenius norm identity `⟪C, C⟫_ℝ = 3 r (r + 2)` for the isotropic `4`-tensor `C`. -/
theorem inner_isotropicFourTensorC_self (r : ℕ) :
    inner ℝ (isotropicFourTensorC r) (isotropicFourTensorC r) = 3 * (r : ℝ) * ((r : ℝ) + 2) := by
  rw [fourTensor_inner_eq_sum]
  have hpt : ∀ i j k l : Fin r,
      (isotropicFourTensorC r).ofLp (i, j, k, l) * (isotropicFourTensorC r).ofLp (i, j, k, l) =
        (if i = j then (1 : ℝ) else 0) * (if k = l then (1 : ℝ) else 0) +
        (if i = k then (1 : ℝ) else 0) * (if j = l then (1 : ℝ) else 0) +
        (if i = l then (1 : ℝ) else 0) * (if j = k then (1 : ℝ) else 0) +
        6 * ((if i = j then (1 : ℝ) else 0) *
          (if i = k then (1 : ℝ) else 0) *
          (if i = l then (1 : ℝ) else 0)) := by
    intro i j k l
    simp only [isotropicFourTensorC_ofLp_apply]
    by_cases hij : i = j <;> by_cases hik : i = k <;> by_cases hil : i = l <;>
      by_cases hjk : j = k <;> by_cases hjl : j = l <;> by_cases hkl : k = l <;>
      subst_vars <;> simp_all
    norm_num
  simp only [hpt, Finset.sum_add_distrib]
  have hs1 :
      (∑ i : Fin r, ∑ j : Fin r, ∑ k : Fin r, ∑ l : Fin r,
          (if i = j then (1 : ℝ) else 0) * (if k = l then (1 : ℝ) else 0)) = (r : ℝ) ^ 2 := by
    simp [Finset.sum_ite_eq, sq]
  have hs2 :
      (∑ i : Fin r, ∑ j : Fin r, ∑ k : Fin r, ∑ l : Fin r,
          (if i = k then (1 : ℝ) else 0) * (if j = l then (1 : ℝ) else 0)) = (r : ℝ) ^ 2 := by
    simp [Finset.sum_ite_eq, sq]
  have hs3 :
      (∑ i : Fin r, ∑ j : Fin r, ∑ k : Fin r, ∑ l : Fin r,
          (if i = l then (1 : ℝ) else 0) * (if j = k then (1 : ℝ) else 0)) = (r : ℝ) ^ 2 := by
    simp [Finset.sum_ite_eq, sq]
  have hm :
      (∑ i : Fin r, ∑ j : Fin r, ∑ k : Fin r, ∑ l : Fin r,
          6 * ((if i = j then (1 : ℝ) else 0) *
            (if i = k then (1 : ℝ) else 0) *
            (if i = l then (1 : ℝ) else 0))) = 6 * (r : ℝ) := by
    simp [Finset.sum_ite_eq, mul_comm]
  rw [hs1, hs2, hs3, hm]
  ring

/-- For `r ≥ 2`, the normalized isotropic `4`-tensor `Ω` satisfies
`⟪Ω, Ω⟫_ℝ = 3 / (r (r + 2))`. -/
theorem inner_omegaFourTensor_self {r : ℕ} (hr : 2 ≤ r) :
    inner ℝ (omegaFourTensor r) (omegaFourTensor r) = 3 / ((r : ℝ) * ((r : ℝ) + 2)) := by
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  have hr2 : (r : ℝ) + 2 ≠ 0 := by positivity
  rw [omegaFourTensor_def, real_inner_smul_left, real_inner_smul_right,
    inner_isotropicFourTensorC_self]
  field_simp

/-- For `r ≥ 2` and unit vectors `u, v ∈ ℝ^r` (`‖u‖ = 1`, `‖v‖ = 1`), the `4`-tensor Frobenius
inner product `⟪ψ(u), ψ(v)⟫_ℝ` equals `f_4^r(⟪u, v⟫_ℝ)`. -/
theorem inner_psiMap_eq_f4Kernel {r : ℕ} (hr : 2 ≤ r) {u v : EuclideanSpace ℝ (Fin r)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    inner ℝ (psiMap r u) (psiMap r v) = f4Kernel r (inner ℝ u v) := by
  rw [psiMap_def, psiMap_def, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_comm (tensorPow4 r v) (omegaFourTensor r),
    inner_tensorPow4, inner_tensorPow4_omegaFourTensor hu, inner_tensorPow4_omegaFourTensor hv,
    inner_omegaFourTensor_self hr, f4Kernel_apply]
  ring

/-- For `r ≥ 2` and `u, v ∈ S^{r-1}`, `⟪ψ(u), ψ(v)⟫_ℝ = f_4^r(⟪u, v⟫_ℝ)`. -/
theorem inner_psiMap_eq_f4Kernel_of_mem_sphere {r : ℕ} (hr : 2 ≤ r)
    {u v : EuclideanSpace ℝ (Fin r)}
    (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1)
    (hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1) :
    inner ℝ (psiMap r u) (psiMap r v) = f4Kernel r (inner ℝ u v) :=
  inner_psiMap_eq_f4Kernel hr (by simpa using hu) (by simpa using hv)

/-- For `r ≥ 2`, the quartic polynomial kernel `f_4^r(t) = t^4 - 3 / (r (r + 2))` is positive
semidefinite on the unit sphere `S^{r-1}`. -/
theorem isSphericalPSD_f4Kernel {r : ℕ} (hr : 2 ≤ r) : IsSphericalPSD r (f4Kernel r) :=
  isSphericalPSD_of_inner_eq (psiMap r) fun _ _ hu hv ↦ inner_psiMap_eq_f4Kernel hr hu hv

/-! ### 5. Gegenbauer Polynomial Decompositions and Normalization Discrepancy -/

private theorem eval_gegenbauerPoly_two (lam t : ℝ) :
    (Polynomial.gegenbauerPoly ℝ lam 2).eval t = lam * (2 * (lam + 1) * t ^ 2 - 1) := by
  have h0 := Polynomial.eval_gegenbauerPoly_recurrence ℝ lam 0 t
  simp only [Nat.zero_add, Nat.cast_zero, Polynomial.gegenbauerPoly_one,
    Polynomial.gegenbauerPoly_zero, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one] at h0
  linear_combination -h0 / 2

private theorem eval_gegenbauerPoly_four (lam t : ℝ) :
    (Polynomial.gegenbauerPoly ℝ lam 4).eval t =
      lam * (lam + 1) / 6 * (4 * (lam + 2) * (lam + 3) * t ^ 4 - 12 * (lam + 2) * t ^ 2 + 3) := by
  have h1 := Polynomial.eval_gegenbauerPoly_recurrence ℝ lam 1 t
  simp only [Nat.reduceAdd, Nat.cast_one, eval_gegenbauerPoly_two, Polynomial.gegenbauerPoly_one,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at h1
  have h3 :
      (Polynomial.gegenbauerPoly ℝ lam 3).eval t =
        2 * lam * (lam + 1) / 3 * (2 * (lam + 2) * t ^ 3 - 3 * t) := by
    linear_combination -h1 / 3
  have h2 := Polynomial.eval_gegenbauerPoly_recurrence ℝ lam 2 t
  simp only [Nat.reduceAdd, Nat.cast_ofNat, h3, eval_gegenbauerPoly_two] at h2
  linear_combination -h2 / 4

/-- For `r ≥ 3`, the parameter `λ = r / 2 - 1` is strictly positive and the classical Gegenbauer
polynomial `G_ℓ^{r/2-1}` satisfies `G_ℓ^{r/2-1}(1) > 0` for every degree `ℓ : ℕ`. -/
theorem eval_one_gegenbauerPoly_half_sub_one_pos {r : ℕ} (hr : 3 ≤ r) (l : ℕ) :
    0 < (Polynomial.gegenbauerPoly ℝ ((r : ℝ) / 2 - 1) l).eval 1 := by
  refine Polynomial.eval_one_gegenbauerPoly_pos ?_ l
  have hr' : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  linarith

/-- For `r ≥ 3`, `f_2^r(t)` equals `((r - 1) / r)` times the unit-normalized degree-`2` Gegenbauer
polynomial `G_2^{r/2-1}(t) / G_2^{r/2-1}(1)`. -/
theorem f2Kernel_eq_unitNormalized_gegenbauerPoly {r : ℕ} (hr : 3 ≤ r) (t : ℝ) :
    f2Kernel r t =
      (((r : ℝ) - 1) / (r : ℝ)) *
        ((Polynomial.gegenbauerPoly ℝ ((r : ℝ) / 2 - 1) 2).eval t /
          (Polynomial.gegenbauerPoly ℝ ((r : ℝ) / 2 - 1) 2).eval 1) := by
  have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr0 : (r : ℝ) ≠ 0 := by linarith
  have hr1 : (r : ℝ) - 1 ≠ 0 := by linarith
  have hr2 : (r : ℝ) - 2 ≠ 0 := by linarith
  have hev_t :
      (Polynomial.gegenbauerPoly ℝ ((r : ℝ) / 2 - 1) 2).eval t =
        ((r : ℝ) - 2) * ((r : ℝ) * t ^ 2 - 1) / 2 := by
    rw [eval_gegenbauerPoly_two]
    ring
  have hev_1 :
      (Polynomial.gegenbauerPoly ℝ ((r : ℝ) / 2 - 1) 2).eval 1 =
        ((r : ℝ) - 2) * ((r : ℝ) - 1) / 2 := by
    rw [eval_gegenbauerPoly_two]
    ring
  rw [f2Kernel_apply, hev_t, hev_1]
  field_simp

/-- For `r ≥ 3`, `f_4^r(t)` decomposes into positive multiples of the unit-normalized degree-`4`
Gegenbauer polynomial `G_4^{r/2-1}(t) / G_4^{r/2-1}(1)` and `f_2^r(t)`. -/
theorem f4Kernel_eq_unitNormalized_gegenbauerPoly {r : ℕ} (hr : 3 ≤ r) (t : ℝ) :
    f4Kernel r t =
      (((r : ℝ) - 1) * ((r : ℝ) + 1) / (((r : ℝ) + 2) * ((r : ℝ) + 4))) *
        ((Polynomial.gegenbauerPoly ℝ ((r : ℝ) / 2 - 1) 4).eval t /
          (Polynomial.gegenbauerPoly ℝ ((r : ℝ) / 2 - 1) 4).eval 1) +
        (6 / ((r : ℝ) + 4)) * f2Kernel r t := by
  have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr0 : (r : ℝ) ≠ 0 := by linarith
  have hrm1 : (r : ℝ) - 1 ≠ 0 := by linarith
  have hrm2 : (r : ℝ) - 2 ≠ 0 := by linarith
  have hrp1 : (r : ℝ) + 1 ≠ 0 := by linarith
  have hr2 : (r : ℝ) + 2 ≠ 0 := by linarith
  have hr4 : (r : ℝ) + 4 ≠ 0 := by linarith
  have hev_t :
      (Polynomial.gegenbauerPoly ℝ ((r : ℝ) / 2 - 1) 4).eval t =
        ((r : ℝ) - 2) * (r : ℝ) *
          (((r : ℝ) + 2) * ((r : ℝ) + 4) * t ^ 4 - 6 * ((r : ℝ) + 2) * t ^ 2 + 3) / 24 := by
    rw [eval_gegenbauerPoly_four]
    ring
  have hev_1 :
      (Polynomial.gegenbauerPoly ℝ ((r : ℝ) / 2 - 1) 4).eval 1 =
        ((r : ℝ) - 2) * (r : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) + 1) / 24 := by
    rw [eval_gegenbauerPoly_four]
    ring
  rw [f4Kernel_apply, f2Kernel_apply, hev_t, hev_1]
  field_simp
  ring

/-- At `r = 2` (`λ = 0`) and `t = 1`, the unnormalized generating-function Gegenbauer polynomial
satisfies `G_2^0(1) = 0`, whereas `f_2^2(1) = 1 / 2`. -/
theorem f2Kernel_two_one_ne_unnormalized_gegenbauerPoly :
    f2Kernel 2 1 ≠
      ((2 - 1 : ℝ) / 2) * (Polynomial.gegenbauerPoly ℝ ((2 : ℝ) / 2 - 1) 2).eval 1 := by
  rw [f2Kernel_apply, eval_gegenbauerPoly_two]
  norm_num

/-- At `r = 4` (`λ = 1`) and `t = 1`, the unnormalized generating-function Gegenbauer polynomial
satisfies `((4 - 1) / 4) G_2^1(1) = 9 / 4 ≠ 3 / 4 = f_2^4(1)`. -/
theorem f2Kernel_four_one_ne_unnormalized_gegenbauerPoly :
    f2Kernel 4 1 ≠
      ((4 - 1 : ℝ) / 4) * (Polynomial.gegenbauerPoly ℝ ((4 : ℝ) / 2 - 1) 2).eval 1 := by
  rw [f2Kernel_apply, eval_gegenbauerPoly_two]
  norm_num

end Papers.arxiv_2603_28738
