module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haripada Sau, "On de Branges--Rovnyak
   Kernels Admitting a Complete Pick Factor", arXiv:2606.09680,
   https://arxiv.org/abs/2606.09680. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_09680/README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov

/-!
# Positive Semi-Definite Kernels and Kolmogorov Decomposition

This module defines positive semi-definite scalar kernels, normalized and non-vanishing kernels,
and normalized and non-vanishing Hilbert-space feature maps, establishes closure properties of
positive semi-definite kernels (sum, non-negative scalar multiple, Schur product, pullback, powers,
and geometric series), and proves the universe-preserving Kolmogorov decomposition and kernel
Cauchy--Schwarz inequality.

## Main declarations

- `IsPosSemidefKernel`: positive semi-definiteness of a scalar kernel `k : X → X → ℂ`.
- `IsNormalizedAt`: basepoint normalization `k x x₀ = 1` at `x₀ : X`.
- `IsNonvanishingKernel`: non-vanishing property `k x y ≠ 0` for all `x, y : X`.
- `IsNonvanishingVec`, `IsNormalizedVecAt`: Hilbert-space feature map counterparts.
- `exists_kolmogorov_decomposition`: realization `k x y = ⟪u y, u x⟫_ℂ` in a Hilbert space.
- `IsPosSemidefKernel.norm_sq_le`: kernel Cauchy--Schwarz inequality.

## Source correspondence

In `deBR.tex` (`arXiv:2606.09680v1`):

- Section 1.1: `IsPosSemidefKernel`, `IsNormalizedAt`, `IsNonvanishingKernel`.
- Section 2 (Definition 2.2, Kolmogorov decomposition): `IsNonvanishingVec`, `IsNormalizedVecAt`,
  `exists_kolmogorov_decomposition`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2606_09680

universe u

/-! ### Positive semi-definite, normalized, and non-vanishing kernels -/

/-- A function `k : X → X → ℂ` is a positive semi-definite kernel (`k ⪰ 0`) if for every finite
tuple `x : Fin n → X`, the Gram matrix `(k (x i) (x j))` is positive semi-definite. -/
def IsPosSemidefKernel {X : Type*} (k : X → X → ℂ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → X), Matrix.PosSemidef (Matrix.of fun i j ↦ k (x i) (x j))

lemma isPosSemidefKernel_def {X : Type*} (k : X → X → ℂ) :
    IsPosSemidefKernel k =
      ∀ (n : ℕ) (x : Fin n → X), Matrix.PosSemidef (Matrix.of fun i j ↦ k (x i) (x j)) := by rfl

@[simp, grind =]
lemma isPosSemidefKernel_iff {X : Type*} {k : X → X → ℂ} :
    IsPosSemidefKernel k ↔
      ∀ (n : ℕ) (x : Fin n → X), Matrix.PosSemidef (Matrix.of fun i j ↦ k (x i) (x j)) := by rfl

/-- A kernel `k : X → X → ℂ` is normalized at `x₀ : X` if `k x x₀ = 1` for every `x : X`. -/
def IsNormalizedAt {X : Type*} (k : X → X → ℂ) (x₀ : X) : Prop :=
  ∀ x : X, k x x₀ = 1

lemma isNormalizedAt_def {X : Type*} (k : X → X → ℂ) (x₀ : X) :
    IsNormalizedAt k x₀ = ∀ x : X, k x x₀ = 1 := by rfl

@[simp, grind =]
lemma isNormalizedAt_iff {X : Type*} {k : X → X → ℂ} {x₀ : X} :
    IsNormalizedAt k x₀ ↔ ∀ x : X, k x x₀ = 1 := by rfl

/-- A kernel `k : X → X → ℂ` is non-vanishing if `k x y ≠ 0` for all `x, y : X`. -/
def IsNonvanishingKernel {X : Type*} (k : X → X → ℂ) : Prop :=
  ∀ x y : X, k x y ≠ 0

lemma isNonvanishingKernel_def {X : Type*} (k : X → X → ℂ) :
    IsNonvanishingKernel k = ∀ x y : X, k x y ≠ 0 := by rfl

@[simp, grind =]
lemma isNonvanishingKernel_iff {X : Type*} {k : X → X → ℂ} :
    IsNonvanishingKernel k ↔ ∀ x y : X, k x y ≠ 0 := by rfl

/-- A Hilbert-space-valued function `u : X → H` is non-vanishing if its associated kernel
`(x, y) ↦ ⟪u y, u x⟫_ℂ` is non-vanishing on `X × X`. -/
def IsNonvanishingVec {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u : X → H) : Prop :=
  ∀ x y : X, ⟪u y, u x⟫_ℂ ≠ 0

lemma isNonvanishingVec_def {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u : X → H) : IsNonvanishingVec u = ∀ x y : X, ⟪u y, u x⟫_ℂ ≠ 0 := by rfl

@[simp, grind =]
lemma isNonvanishingVec_iff {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {u : X → H} : IsNonvanishingVec u ↔ ∀ x y : X, ⟪u y, u x⟫_ℂ ≠ 0 := by rfl

/-- A Hilbert-space-valued function `u : X → H` is normalized at `x₀ : X` if `⟪u x₀, u x⟫_ℂ = 1`
for all `x : X`. -/
def IsNormalizedVecAt {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u : X → H) (x₀ : X) : Prop :=
  ∀ x : X, ⟪u x₀, u x⟫_ℂ = 1

lemma isNormalizedVecAt_def {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u : X → H) (x₀ : X) : IsNormalizedVecAt u x₀ = ∀ x : X, ⟪u x₀, u x⟫_ℂ = 1 := by rfl

@[simp, grind =]
lemma isNormalizedVecAt_iff {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {u : X → H} {x₀ : X} : IsNormalizedVecAt u x₀ ↔ ∀ x : X, ⟪u x₀, u x⟫_ℂ = 1 := by rfl

section KernelProperties

variable {X : Type*} {k k₁ k₂ : X → X → ℂ}

lemma IsPosSemidefKernel.congr (hk : IsPosSemidefKernel k₁) (h : ∀ x y, k₁ x y = k₂ x y) :
    IsPosSemidefKernel k₂ := by
  intro n x
  have heq : (Matrix.of fun i j ↦ k₂ (x i) (x j)) = (Matrix.of fun i j ↦ k₁ (x i) (x j)) := by
    ext i j; exact (h _ _).symm
  rw [heq]
  exact hk n x

lemma IsNormalizedAt.congr {x₀ : X} (hk : IsNormalizedAt k₁ x₀) (h : ∀ x y, k₁ x y = k₂ x y) :
    IsNormalizedAt k₂ x₀ :=
  fun x ↦ (h x x₀).symm.trans (hk x)

lemma IsNonvanishingKernel.congr (hk : IsNonvanishingKernel k₁) (h : ∀ x y, k₁ x y = k₂ x y) :
    IsNonvanishingKernel k₂ :=
  fun x y ↦ h x y ▸ hk x y

lemma isPosSemidefKernel_iff_fintype :
    IsPosSemidefKernel k ↔
      ∀ (ι : Type) [Fintype ι] (x : ι → X),
        Matrix.PosSemidef (Matrix.of fun i j ↦ k (x i) (x j)) := by
  refine ⟨fun hk ι _ x ↦ ?_, fun hk n x ↦ hk (Fin n) x⟩
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hsub := hk (Fintype.card ι) (x ∘ e)
  rwa [← Matrix.posSemidef_submatrix_equiv e]

/-- Hermitian symmetry `k y x = conj (k x y)` of a positive semi-definite kernel. -/
lemma IsPosSemidefKernel.conj_symm (hk : IsPosSemidefKernel k) (x y : X) :
    k y x = starRingEnd ℂ (k x y) := by
  have hM := (hk 2 ![x, y]).isHermitian
  have h10 := congr_fun (congr_fun hM 1) 0
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_one,
    Matrix.cons_val_zero, Matrix.cons_val_fin_one] at h10
  exact h10.symm

/-- Diagonal entries of a positive semi-definite kernel have zero imaginary part. -/
lemma IsPosSemidefKernel.diag_im_zero (hk : IsPosSemidefKernel k) (x : X) :
    (k x x).im = 0 := by
  have h := hk.conj_symm x x
  have him := congr_arg Complex.im h
  simp only [Complex.conj_im] at him
  linarith

/-- Diagonal entries of a positive semi-definite kernel have non-negative real part. -/
lemma IsPosSemidefKernel.diag_re_nonneg (hk : IsPosSemidefKernel k) (x : X) :
    0 ≤ (k x x).re := by
  have hM := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hk 1 ![x])).2 ![1]
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_one] using (Complex.nonneg_iff.mp hM).1

lemma IsPosSemidefKernel.diag_eq_re (hk : IsPosSemidefKernel k) (x : X) :
    k x x = ((k x x).re : ℂ) :=
  Complex.ext rfl (hk.diag_im_zero x)

lemma IsPosSemidefKernel.diag_re_pos_of_ne_zero (hk : IsPosSemidefKernel k) {x : X}
    (hx : k x x ≠ 0) : 0 < (k x x).re := by
  refine lt_of_le_of_ne (hk.diag_re_nonneg x) fun h0 ↦ hx ?_
  rw [hk.diag_eq_re x, ← h0, Complex.ofReal_zero]

lemma IsNormalizedAt.apply_right {x₀ : X} (hnorm : IsNormalizedAt k x₀) (x : X) :
    k x x₀ = 1 :=
  hnorm x

lemma IsNormalizedAt.apply_left {x₀ : X} (hnorm : IsNormalizedAt k x₀)
    (hk : IsPosSemidefKernel k) (x : X) : k x₀ x = 1 := by
  rw [hk.conj_symm, hnorm x, map_one]

lemma IsNormalizedAt.apply_diag {x₀ : X} (hnorm : IsNormalizedAt k x₀) : k x₀ x₀ = 1 :=
  hnorm x₀

lemma IsNormalizedAt.mul {x₀ : X} (h₁ : IsNormalizedAt k₁ x₀) (h₂ : IsNormalizedAt k₂ x₀) :
    IsNormalizedAt (fun x y ↦ k₁ x y * k₂ x y) x₀ := by
  intro x
  simp [h₁ x, h₂ x]

lemma IsNonvanishingKernel.apply (hnv : IsNonvanishingKernel k) (x y : X) : k x y ≠ 0 :=
  hnv x y

lemma IsNonvanishingKernel.mul (h₁ : IsNonvanishingKernel k₁) (h₂ : IsNonvanishingKernel k₂) :
    IsNonvanishingKernel fun x y ↦ k₁ x y * k₂ x y :=
  fun x y ↦ mul_ne_zero (h₁ x y) (h₂ x y)

lemma IsNonvanishingVec.apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {u : X → H} (hu : IsNonvanishingVec u) (x y : X) :
    ⟪u y, u x⟫_ℂ ≠ 0 :=
  hu x y

lemma IsNonvanishingVec.isNonvanishingKernel {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {u : X → H} (hu : IsNonvanishingVec u) :
    IsNonvanishingKernel fun x y ↦ ⟪u y, u x⟫_ℂ :=
  hu

lemma IsNonvanishingVec.apply_ne_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {u : X → H} (hu : IsNonvanishingVec u) (x : X) : u x ≠ 0 := by
  intro hx
  exact hu x x (by simp [hx])

lemma IsNormalizedVecAt.apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {u : X → H} {x₀ : X} (hu : IsNormalizedVecAt u x₀) (x : X) :
    ⟪u x₀, u x⟫_ℂ = 1 :=
  hu x

lemma IsNormalizedVecAt.isNormalizedAt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {u : X → H} {x₀ : X} (hu : IsNormalizedVecAt u x₀) :
    IsNormalizedAt (fun x y ↦ ⟪u y, u x⟫_ℂ) x₀ :=
  hu

lemma IsNormalizedVecAt.norm_base {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {u : X → H} {x₀ : X} (hu : IsNormalizedVecAt u x₀) : ‖u x₀‖ = 1 := by
  have h1 : (⟪u x₀, u x₀⟫_ℂ).re = 1 := by
    rw [hu x₀]
    simp
  have h2 : ⟪u x₀, u x₀⟫_ℂ = ((‖u x₀‖ ^ 2 : ℝ) : ℂ) := by
    simp [inner_self_eq_norm_sq_to_K]
  rw [h2, Complex.ofReal_re] at h1
  nlinarith [norm_nonneg (u x₀)]

lemma IsPosSemidefKernel.add (hk₁ : IsPosSemidefKernel k₁) (hk₂ : IsPosSemidefKernel k₂) :
    IsPosSemidefKernel fun x y ↦ k₁ x y + k₂ x y := by
  intro n x
  exact (hk₁ n x).add (hk₂ n x)

lemma IsPosSemidefKernel.smul_nonneg {c : ℝ} (hc : 0 ≤ c) (hk : IsPosSemidefKernel k) :
    IsPosSemidefKernel fun x y ↦ (c : ℂ) * k x y := by
  intro n x
  have hc' : (0 : ℂ) ≤ (c : ℂ) := Complex.nonneg_iff.mpr ⟨by simpa using hc, by simp⟩
  exact (hk n x).smul hc'

/-- Schur product theorem: the pointwise product of two positive semi-definite kernels is a
positive semi-definite kernel. -/
lemma IsPosSemidefKernel.mul (hk₁ : IsPosSemidefKernel k₁) (hk₂ : IsPosSemidefKernel k₂) :
    IsPosSemidefKernel fun x y ↦ k₁ x y * k₂ x y := by
  intro n x
  exact (hk₁ n x).hadamard (hk₂ n x)

lemma IsPosSemidefKernel.comp {Y : Type*} (hk : IsPosSemidefKernel k) (f : Y → X) :
    IsPosSemidefKernel fun y₁ y₂ ↦ k (f y₁) (f y₂) := by
  intro n y
  exact hk n (f ∘ y)

/-- Any Hilbert-space map `u : X → H` induces a positive semi-definite kernel
`(x, y) ↦ ⟪u y, u x⟫_ℂ`. -/
lemma isPosSemidefKernel_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u : X → H) : IsPosSemidefKernel fun x y ↦ ⟪u y, u x⟫_ℂ := by
  intro n x
  have hgram : (Matrix.gram ℂ (u ∘ x)).PosSemidef := Matrix.posSemidef_gram ℂ (u ∘ x)
  have heq : (Matrix.of fun i j ↦ ⟪u (x j), u (x i)⟫_ℂ) = (Matrix.gram ℂ (u ∘ x))ᵀ := by
    ext i j
    simp [Matrix.gram]
  rw [heq]
  exact hgram.transpose

lemma isPosSemidefKernel_const_one : IsPosSemidefKernel fun _ _ : X ↦ (1 : ℂ) := by
  simpa using isPosSemidefKernel_inner (fun _ : X ↦ (1 : ℂ))

lemma IsPosSemidefKernel.pow (hk : IsPosSemidefKernel k) (m : ℕ) :
    IsPosSemidefKernel fun x y ↦ k x y ^ m := by
  induction m with
  | zero => simpa using isPosSemidefKernel_const_one
  | succ m ih => simpa [pow_succ'] using hk.mul ih

/-- If `u : X → H` satisfies `‖u x‖ < 1` for all `x : X`, then `(x, y) ↦ (1 - ⟪u y, u x⟫_ℂ)⁻¹`
is a positive semi-definite kernel. -/
lemma isPosSemidefKernel_inv_one_sub_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {u : X → H} (hu : ∀ x, ‖u x‖ < 1) :
    IsPosSemidefKernel fun x y ↦ (1 - ⟪u y, u x⟫_ℂ)⁻¹ := by
  have hnorm_lt : ∀ x y : X, ‖⟪u y, u x⟫_ℂ‖ < 1 := by
    intro x y
    calc ‖⟪u y, u x⟫_ℂ‖ ≤ ‖u y‖ * ‖u x‖ := norm_inner_le_norm _ _
      _ < 1 * 1 := mul_lt_mul'' (hu y) (hu x) (norm_nonneg _) (norm_nonneg _)
      _ = 1 := mul_one 1
  intro n x
  have hlim : Filter.Tendsto
      (fun N : ℕ ↦ ∑ m ∈ Finset.range N, Matrix.of fun i j ↦ ⟪u (x j), u (x i)⟫_ℂ ^ m)
      Filter.atTop (nhds (Matrix.of fun i j ↦ (1 - ⟪u (x j), u (x i)⟫_ℂ)⁻¹)) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    have hsum := (hasSum_geometric_of_norm_lt_one (hnorm_lt (x i) (x j))).tendsto_sum_nat
    have hfn :
        (fun N : ℕ ↦ (∑ m ∈ Finset.range N, Matrix.of fun a b ↦ ⟪u (x b), u (x a)⟫_ℂ ^ m) i j) =
          fun N : ℕ ↦ ∑ m ∈ Finset.range N, ⟪u (x j), u (x i)⟫_ℂ ^ m := by
      ext N
      simp only [Matrix.sum_apply, Matrix.of_apply]
    rw [hfn]
    simpa [Matrix.of_apply] using hsum
  refine isClosed_setOfPred_posSemidef.mem_of_tendsto hlim (Filter.Eventually.of_forall fun N ↦ ?_)
  refine Matrix.posSemidef_sum (Finset.range N) fun m _ ↦ ?_
  exact (isPosSemidefKernel_inner u).pow m n x

lemma isNonvanishingKernel_inv_one_sub_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {u : X → H} (hu : ∀ x, ‖u x‖ < 1) :
    IsNonvanishingKernel fun x y ↦ (1 - ⟪u y, u x⟫_ℂ)⁻¹ := by
  intro x y
  apply inv_ne_zero
  intro h0
  have h1 : ⟪u y, u x⟫_ℂ = 1 := (sub_eq_zero.mp h0).symm
  have hlt : ‖⟪u y, u x⟫_ℂ‖ < 1 := by
    calc ‖⟪u y, u x⟫_ℂ‖ ≤ ‖u y‖ * ‖u x‖ := norm_inner_le_norm _ _
      _ < 1 * 1 := mul_lt_mul'' (hu y) (hu x) (norm_nonneg _) (norm_nonneg _)
      _ = 1 := mul_one 1
  rw [h1, norm_one] at hlt
  exact lt_irrefl 1 hlt

lemma IsPosSemidefKernel.matrix_posSemidef {X : Type u} {k : X → X → ℂ}
    (hk : IsPosSemidefKernel k) : (Matrix.of k).PosSemidef := by
  refine ⟨?_, fun vv ↦ ?_⟩
  · ext x y
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def]
    rw [hk.conj_symm x y, starRingEnd_self_apply]
  · let s : Finset X := vv.support
    let e : Fin s.card ≃ s := (Finset.equivFin s).symm
    let x : Fin s.card → X := fun i ↦ (e i).1
    let v : Fin s.card →₀ ℂ := Finsupp.equivFunOnFinite.symm fun i ↦ vv (e i).1
    have hM := (hk s.card x).2 v
    have hsum : (vv.sum fun a xa ↦ vv.sum fun b yb ↦ star xa * Matrix.of k a b * yb) =
        (v.sum fun i xi ↦
          v.sum fun j xj ↦ star xi * (Matrix.of fun a b ↦ k (x a) (x b)) i j * xj) := by
      rw [Finsupp.sum,
        Finsupp.sum_fintype v _
          (fun _ ↦ by simp only [star_zero, zero_mul, Finsupp.sum, Finset.sum_const_zero]),
        ← Finset.sum_coe_sort s, ← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finsupp.sum, Finsupp.sum_fintype v _ (fun _ ↦ by simp only [mul_zero]),
        ← Finset.sum_coe_sort s, ← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.of_apply]
      rfl
    rw [hsum]
    exact hM

end KernelProperties

/-! ### Kolmogorov decomposition -/

/-- **Kolmogorov decomposition**: every positive semi-definite kernel `k : X → X → ℂ` on
`X : Type u` admits a Hilbert space `U : Type u` and a map `u : X → U` such that
`k x y = ⟪u y, u x⟫_ℂ` for all `x, y : X`. -/
theorem exists_kolmogorov_decomposition {X : Type u} {k : X → X → ℂ}
    (hk : IsPosSemidefKernel k) :
    ∃ (U : Type u) (_ : NormedAddCommGroup U) (_ : InnerProductSpace ℂ U) (_ : CompleteSpace U)
      (u : X → U), ∀ x y : X, k x y = ⟪u y, u x⟫_ℂ := by
  have hK : (Matrix.of k)ᵀ.PosSemidef := hk.matrix_posSemidef.transpose
  refine ⟨hK.KolmogorovSpace, inferInstance, inferInstance, inferInstance,
    fun x ↦ hK.kolmogorovFeature x, fun x y ↦ ?_⟩
  rw [hK.inner_kolmogorovFeature y x, Matrix.transpose_apply, Matrix.of_apply]

/-- Cauchy--Schwarz inequality `‖k x y‖ ^ 2 ≤ (k x x).re * (k y y).re` for a positive semi-definite
kernel. -/
theorem IsPosSemidefKernel.norm_sq_le {X : Type*} {k : X → X → ℂ}
    (hk : IsPosSemidefKernel k) (x y : X) :
    ‖k x y‖ ^ 2 ≤ (k x x).re * (k y y).re := by
  rcases exists_kolmogorov_decomposition hk with ⟨U, _, _, _, u, hu⟩
  have hcs : ‖⟪u y, u x⟫_ℂ‖ ^ 2 ≤ (‖u x‖ * ‖u y‖) ^ 2 := by
    have h1 := norm_inner_le_norm (𝕜 := ℂ) (u y) (u x)
    nlinarith [norm_nonneg ⟪u y, u x⟫_ℂ, mul_nonneg (norm_nonneg (u x)) (norm_nonneg (u y))]
  have hxx : (k x x).re = ‖u x‖ ^ 2 := by
    rw [hu x x]
    have h' : ⟪u x, u x⟫_ℂ = ((‖u x‖ ^ 2 : ℝ) : ℂ) := by simp [inner_self_eq_norm_sq_to_K]
    rw [h', Complex.ofReal_re]
  have hyy : (k y y).re = ‖u y‖ ^ 2 := by
    rw [hu y y]
    have h' : ⟪u y, u y⟫_ℂ = ((‖u y‖ ^ 2 : ℝ) : ℂ) := by simp [inner_self_eq_norm_sq_to_K]
    rw [h', Complex.ofReal_re]
  rw [hu x y, hxx, hyy]
  linarith [show (‖u x‖ * ‖u y‖) ^ 2 = ‖u x‖ ^ 2 * ‖u y‖ ^ 2 by ring]

end Papers.arxiv_2606_09680
