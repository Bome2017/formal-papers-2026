module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junjie Guo, "Forward Tangent-Centered
   Sinkhorn DRO: Exact Nominal Recovery from Optimal Transport to KL", arXiv:2610.30144 (v1),
   https://arxiv.org/abs/2610.30144v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30144.PlanGeometry
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Data.Matrix.Scaling.Basic

/-!
# Local Riemannian Metric and Fisher Information Lower Bound

Proves positive definiteness of $M_{\gamma, p}$ on $\mathcal{T}$, Moore–Penrose pseudoinversion
$H_{\gamma, p} = \gamma M_{\gamma, p}^\dagger$, and the Fisher information lower bound
(`thm:hessian`) for `arXiv:2610.30144v1`.

## Main declarations

* `Papers.arxiv_2610_30144.localCovarianceM_quadraticForm_pos`,
  `Papers.arxiv_2610_30144.localMetricH_quadraticForm_pos`, and
  `Papers.arxiv_2610_30144.inv_smul_localCovarianceM_mulVec_localMetricH`: positive definiteness
  and Moore–Penrose pseudoinversion on $\mathcal{T}$ (`thm:hessian`).
* `Papers.arxiv_2610_30144.fisher_information_le_localMetricH`: Fisher information lower bound.

## Source correspondence

* `main.tex`.
* `appendix.tex`.

## Formalization notes

None.
-/

public section

open Finset Real
open scoped BigOperators Matrix Topology RealInnerProductSpace

namespace Papers.arxiv_2610_30144

section CovarianceAndPseudoinverse

variable {m : ℕ}

lemma symm_quadraticForm_eq_dot_mulVec {M : Matrix (Fin m) (Fin m) ℝ}
    (hM_symm : Mᵀ = M) (w : Fin m → ℝ) :
    (∑ j, ∑ k, w j * (M j k * w k)) = ∑ j, w j * (M.mulVec w j) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : M.mulVec w k = ∑ j, M j k * w j := by
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have ht := congrFun (congrFun hM_symm j) k
    simp only [Matrix.transpose_apply] at ht
    rw [ht]
  calc ∑ j, w j * (M j k * w k)
    _ = (∑ j, M j k * w j) * w k := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = w k * M.mulVec w k := by rw [← hk]; ring

lemma sub_mean_mem_tangentSpace [NeZero m] (v : Fin m → ℝ) :
    (fun j ↦ v j - (∑ k, v k) / (m : ℝ)) ∈ tangentSpace m := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [mem_tangentSpace_iff]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [hm_ne]; ring

/-- Scaling relation $z^{\mathsf T} M_{\gamma, p}(u) z = \gamma z^{\mathsf T}
\nabla^2 A_{\gamma, p}(u) z$. -/
lemma localCovarianceM_quadraticForm_eq_mul_hessian (C : Matrix (Fin m) (Fin m) ℝ)
    (γ : ℝ) (p u z : Fin m → ℝ) :
    (∑ j, ∑ k, z j * (localCovarianceM C γ p u j k * z k)) =
      γ * ∑ j, ∑ k, z j * (hessianLogPartitionA C γ p u j k * z k) := by
  simp only [localCovarianceM_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Entrywise formula for $M_{\gamma, p}(u)$ when $\gamma > 0$. -/
lemma localCovarianceM_apply_of_pos (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ)
    (p u : Fin m → ℝ) (j k : Fin m) :
    localCovarianceM C γ p u j k =
      ∑ i, p i * ((if j = k then condSoftmax C γ u j i else 0) -
        condSoftmax C γ u j i * condSoftmax C γ u k i) := by
  rw [localCovarianceM_apply, hessianLogPartitionA_apply, ← mul_assoc,
    mul_inv_cancel₀ hγ.ne', one_mul]

/-- Symmetry $M_{\gamma, p}(u)^{\mathsf T} = M_{\gamma, p}(u)$. -/
theorem localCovarianceM_transpose (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (p u : Fin m → ℝ) :
    (localCovarianceM C γ p u)ᵀ = localCovarianceM C γ p u := by
  ext j k
  simp only [Matrix.transpose_apply, localCovarianceM_apply, hessianLogPartitionA_apply]
  refine congrArg (fun s ↦ γ * (γ⁻¹ * s))
    (Finset.sum_congr rfl fun i _ ↦ congrArg (p i * ·) ?_)
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte]
  · simp only [hjk, Ne.symm hjk, ↓reduceIte, mul_comm]

/-- $M_{\gamma, p}(u)$ is Hermitian (symmetric). -/
theorem localCovarianceM_isHermitian (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (p u : Fin m → ℝ) :
    (localCovarianceM C γ p u).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact localCovarianceM_transpose C γ p u

/-- Each row of $M_{\gamma, p}(u)$ sums to zero. -/
theorem sum_localCovarianceM_row [NeZero m] (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (p u : Fin m → ℝ) (j : Fin m) :
    ∑ k, localCovarianceM C γ p u j k = 0 := by
  simp only [localCovarianceM_apply, hessianLogPartitionA_apply, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ ?_))
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_condSoftmax, mul_one]
  have hdiag : ∑ k, (if j = k then condSoftmax C γ u j i else 0) = condSoftmax C γ u j i := by
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Ne.symm hkj]) (by simp)]; simp
  rw [hdiag, sub_self, mul_zero]

/-- Each column of $M_{\gamma, p}(u)$ sums to zero. -/
theorem sum_localCovarianceM_col [NeZero m] (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (p u : Fin m → ℝ) (k : Fin m) :
    ∑ j, localCovarianceM C γ p u j k = 0 := by
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (sum_localCovarianceM_row C γ p u k)
  simpa using (congrFun (congrFun (localCovarianceM_transpose C γ p u) j) k).symm

/-- For every $v \in \mathbb{R}^m$, $M_{\gamma, p}(u) v \in \mathcal{T}$. -/
theorem localCovarianceM_mulVec_mem_tangentSpace [NeZero m] (C : Matrix (Fin m) (Fin m) ℝ)
    (γ : ℝ) (p u v : Fin m → ℝ) :
    (localCovarianceM C γ p u).mulVec v ∈ tangentSpace m := by
  rw [mem_tangentSpace_iff]
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_localCovarianceM_col, zero_mul, Finset.sum_const_zero]

/-- $M_{\gamma, p}(u) \mathbf{1} = 0$. -/
theorem localCovarianceM_mulVec_onesVec [NeZero m] (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (p u : Fin m → ℝ) : (localCovarianceM C γ p u).mulVec (onesVec m) = 0 := by
  ext j; simp only [Matrix.mulVec, dotProduct, onesVec_apply, mul_one, Pi.zero_apply]
  exact sum_localCovarianceM_row C γ p u j

/-- Quadratic form of $M_{\gamma, p}(u)$ equals the $p$-weighted conditional variance
for $\gamma > 0$. -/
theorem localCovarianceM_quadraticForm [NeZero m] (C : Matrix (Fin m) (Fin m) ℝ)
    {γ : ℝ} (hγ : 0 < γ) (p u z : Fin m → ℝ) :
    (∑ j, ∑ k, z j * (localCovarianceM C γ p u j k * z k)) =
      ∑ i, p i * ∑ j, condSoftmax C γ u j i * (z j - ∑ l, condSoftmax C γ u l i * z l) ^ 2 := by
  rw [localCovarianceM_quadraticForm_eq_mul_hessian, hessianLogPartitionA_quadraticForm,
    ← mul_assoc, mul_inv_cancel₀ hγ.ne', one_mul]

/-- Nullspace characterization: for $\gamma > 0$ and $p \in \Delta_m^\circ$,
$M_{\gamma, p}(u) v = 0 \iff v \in \mathrm{span}\{\mathbf{1}\}$. -/
theorem localCovarianceM_mulVec_eq_zero_iff (C : Matrix (Fin m) (Fin m) ℝ)
    {γ : ℝ} (hγ : 0 < γ) {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m) (u v : Fin m → ℝ) :
    (localCovarianceM C γ p u).mulVec v = 0 ↔ ∃ c : ℝ, ∀ j, v j = c := by
  have : NeZero m := neZero_of_mem_simplex (interiorSimplex_subset_simplex m hp)
  constructor
  · intro h0
    have hqf0 : (∑ j, ∑ k, v j * (localCovarianceM C γ p u j k * v k)) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hvj : (localCovarianceM C γ p u).mulVec v j = 0 := congrFun h0 j
      simp only [Matrix.mulVec, dotProduct] at hvj
      rw [← Finset.mul_sum, hvj, mul_zero]
    rw [localCovarianceM_quadraticForm_eq_mul_hessian] at hqf0
    exact (hessianLogPartitionA_quadraticForm_eq_zero_iff C hγ hp u v).1
      ((mul_eq_zero.mp hqf0).resolve_left hγ.ne')
  · rintro ⟨c, hc⟩
    ext j
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hrow : ∑ k, localCovarianceM C γ p u j k * c = 0 := by
      rw [← Finset.sum_mul, sum_localCovarianceM_row, zero_mul]
    calc ∑ k, localCovarianceM C γ p u j k * v k
      _ = ∑ k, localCovarianceM C γ p u j k * c := Finset.sum_congr rfl fun k _ ↦ by rw [hc k]
      _ = 0 := hrow

/-- Positive definiteness of $M_{\gamma, p}(u)$ on $\mathcal{T}$ (`thm:hessian`):
for $\gamma > 0$, $p \in \Delta_m^\circ$, and $v \in \mathcal{T} \setminus \{0\}$,
$v^{\mathsf T} M_{\gamma, p}(u) v > 0$. -/
theorem localCovarianceM_quadraticForm_pos (C : Matrix (Fin m) (Fin m) ℝ)
    {γ : ℝ} (hγ : 0 < γ) {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m) (u : Fin m → ℝ)
    {v : Fin m → ℝ} (hv : v ∈ tangentSpace m) (hv0 : v ≠ 0) :
    0 < ∑ j, ∑ k, v j * (localCovarianceM C γ p u j k * v k) := by
  have : NeZero m := neZero_of_mem_simplex (interiorSimplex_subset_simplex m hp)
  rw [localCovarianceM_quadraticForm_eq_mul_hessian]
  refine mul_pos hγ (lt_of_le_of_ne
    (hessianLogPartitionA_quadraticForm_nonneg C hγ (interiorSimplex_subset_simplex m hp) u v)
    fun h0 ↦ ?_)
  obtain ⟨c, hc⟩ := (hessianLogPartitionA_quadraticForm_eq_zero_iff C hγ hp u v).1 h0.symm
  have hmc : (m : ℝ) * c = 0 := by
    calc (m : ℝ) * c = ∑ j, v j := by simp [hc]
      _ = 0 := mem_tangentSpace_iff.1 hv
  have hc0 : c = 0 := (mul_eq_zero.mp hmc).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne m))
  exact hv0 (funext fun j ↦ by simp [hc j, hc0])

lemma matrixMoorePenrose_mulVec_toLp (M : Matrix (Fin m) (Fin m) ℝ) (w : Fin m → ℝ) :
    WithLp.toLp 2 ((matrixMoorePenrose M).mulVec w) =
      LinearMap.moorePenroseInverse M.toEuclideanLin (WithLp.toLp 2 w) := by
  have hw : WithLp.toLp 2 w = ∑ k : Fin m, w k • WithLp.toLp 2 (Pi.single k (1 : ℝ)) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hinner (j : Fin m) (y : EuclideanSpace ℝ (Fin m)) :
      inner ℝ (WithLp.toLp 2 (Pi.single j (1 : ℝ))) y = (WithLp.ofLp y) j := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.single_apply]
  ext j
  simp only [Matrix.mulVec, dotProduct, matrixMoorePenrose_apply]
  rw [hw]
  simp only [map_sum, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, hinner j]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

lemma matrixMoorePenrose_toEuclideanLin (M : Matrix (Fin m) (Fin m) ℝ) :
    (matrixMoorePenrose M).toEuclideanLin = LinearMap.moorePenroseInverse M.toEuclideanLin := by
  ext x
  have hx : x = WithLp.toLp 2 (WithLp.ofLp x) := rfl
  rw [hx, Matrix.toEuclideanLin, Matrix.toLpLin_apply, matrixMoorePenrose_mulVec_toLp]

/-- If `M` is Hermitian, its Moore–Penrose pseudoinverse `matrixMoorePenrose M` is Hermitian. -/
theorem matrixMoorePenrose_isHermitian {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsHermitian) :
    (matrixMoorePenrose M).IsHermitian := by
  rw [← Matrix.isSymmetric_toEuclideanLin_iff, matrixMoorePenrose_toEuclideanLin]
  have hsymm : M.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  have hadj : (LinearMap.moorePenroseInverse M.toEuclideanLin).adjoint =
      LinearMap.moorePenroseInverse M.toEuclideanLin := by
    rw [← LinearMap.moorePenroseInverse_adjoint, hsymm.adjoint_eq]
  intro x y; rw [← LinearMap.adjoint_inner_right, hadj]

/-- Symmetry $(M^\dagger)^{\mathsf T} = M^\dagger$ when $M$ is Hermitian. -/
theorem matrixMoorePenrose_transpose_of_isHermitian {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) : (matrixMoorePenrose M)ᵀ = matrixMoorePenrose M := by
  have hh := matrixMoorePenrose_isHermitian hM
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hh

/-- $M_{\gamma, p}(u)^\dagger \mathbf{1} = 0$ for $\gamma > 0$ and $p \in \Delta_m^\circ$. -/
theorem matrixMoorePenrose_localCovarianceM_mulVec_onesVec (C : Matrix (Fin m) (Fin m) ℝ)
    {γ : ℝ} (_hγ : 0 < γ) {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m) (u : Fin m → ℝ) :
    (matrixMoorePenrose (localCovarianceM C γ p u)).mulVec (onesVec m) = 0 := by
  have : NeZero m := neZero_of_mem_simplex (interiorSimplex_subset_simplex m hp)
  set M := localCovarianceM C γ p u
  set T := M.toEuclideanLin
  set Tinv := LinearMap.moorePenroseInverse T
  have hmp : T.IsMoorePenroseInverse Tinv := T.isMoorePenroseInverse_moorePenroseInverse
  have hTsymm : T.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (localCovarianceM_isHermitian C γ p u)
  let x : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (onesVec m)
  have hTx : T x = 0 := by
    simp only [x, T, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    exact congrArg (WithLp.toLp 2) (localCovarianceM_mulVec_onesVec C γ p u)
  have hTTinvx : T (Tinv x) = 0 := by
    refine ext_inner_right ℝ fun y ↦ ?_
    calc inner ℝ (T (Tinv x)) y = inner ℝ x (T (Tinv y)) := hmp.isSymmetric_comp x y
      _ = inner ℝ (T x) (Tinv y) := (hTsymm x (Tinv y)).symm
      _ = 0 := by rw [hTx]; exact inner_zero_left (𝕜 := ℝ) (Tinv y)
      _ = inner ℝ 0 y := (inner_zero_left (𝕜 := ℝ) y).symm
  have hTinvx : Tinv x = 0 := by rw [← hmp.apply_apply_apply' x, hTTinvx, map_zero]
  exact congrArg WithLp.ofLp ((matrixMoorePenrose_mulVec_toLp M (onesVec m)).trans hTinvx)

/-- For every $w \in \mathbb{R}^m$, $M_{\gamma, p}(u)^\dagger w \in \mathcal{T}$. -/
theorem matrixMoorePenrose_localCovarianceM_mulVec_mem_tangentSpace
    (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ) {p : Fin m → ℝ}
    (hp : p ∈ interiorSimplex m) (u w : Fin m → ℝ) :
    (matrixMoorePenrose (localCovarianceM C γ p u)).mulVec w ∈ tangentSpace m := by
  set M := localCovarianceM C γ p u
  set Tinv := LinearMap.moorePenroseInverse M.toEuclideanLin
  have hTinvsymm : Tinv.IsSymmetric := by
    dsimp only [Tinv]
    rw [← matrixMoorePenrose_toEuclideanLin, Matrix.isSymmetric_toEuclideanLin_iff]
    exact matrixMoorePenrose_isHermitian (localCovarianceM_isHermitian C γ p u)
  have hones : Tinv (WithLp.toLp 2 (onesVec m)) = 0 := by
    rw [← matrixMoorePenrose_mulVec_toLp,
      matrixMoorePenrose_localCovarianceM_mulVec_onesVec C hγ hp u]; rfl
  rw [mem_tangentSpace_iff]
  have hinner :
      inner ℝ (WithLp.toLp 2 (onesVec m)) (WithLp.toLp 2 ((matrixMoorePenrose M).mulVec w)) =
        ∑ j, (matrixMoorePenrose M).mulVec w j := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, onesVec_apply]
  rw [← hinner, matrixMoorePenrose_mulVec_toLp, ← hTinvsymm, hones, inner_zero_left]

/-- $M_{\gamma, p}(u)^\dagger (M_{\gamma, p}(u) v) = v$ for all $v \in \mathcal{T}$
(`thm:hessian`). -/
theorem matrixMoorePenrose_mulVec_localCovarianceM (C : Matrix (Fin m) (Fin m) ℝ)
    {γ : ℝ} (hγ : 0 < γ) {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m) (u : Fin m → ℝ)
    {v : Fin m → ℝ} (hv : v ∈ tangentSpace m) :
    (matrixMoorePenrose (localCovarianceM C γ p u)).mulVec
      ((localCovarianceM C γ p u).mulVec v) = v := by
  have : NeZero m := neZero_of_mem_simplex (interiorSimplex_subset_simplex m hp)
  set M := localCovarianceM C γ p u
  set T := M.toEuclideanLin
  set Tinv := LinearMap.moorePenroseInverse T
  have hmp : T.IsMoorePenroseInverse Tinv := T.isMoorePenroseInverse_moorePenroseInverse
  let w : Fin m → ℝ := (matrixMoorePenrose M).mulVec (M.mulVec v)
  let y : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 v - Tinv (T (WithLp.toLp 2 v))
  have hy_ofLp : WithLp.ofLp y = v - w := by
    have hwlp : WithLp.toLp 2 w = Tinv (T (WithLp.toLp 2 v)) := by
      rw [matrixMoorePenrose_mulVec_toLp]; rfl
    simp [y, ← hwlp]
  have hMdiff : M.mulVec (v - w) = 0 := by
    have hTy : T y = 0 := by simp only [y, map_sub, hmp.apply_apply_apply, sub_self]
    have hlp : WithLp.toLp 2 (M.mulVec (WithLp.ofLp y)) = 0 := by
      simpa [T, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hTy
    rw [← hy_ofLp]; exact congrArg WithLp.ofLp hlp
  obtain ⟨c, hc⟩ := (localCovarianceM_mulVec_eq_zero_iff C hγ hp u (v - w)).1 hMdiff
  have hsum_w : ∑ j, w j = 0 := mem_tangentSpace_iff.1
    (matrixMoorePenrose_localCovarianceM_mulVec_mem_tangentSpace C hγ hp u _)
  have hmc : (m : ℝ) * c = 0 := by
    calc (m : ℝ) * c = ∑ j, (v - w) j := by simp [hc]
      _ = ∑ j, v j - ∑ j, w j := by simp [Pi.sub_apply, Finset.sum_sub_distrib]
      _ = 0 := by linarith [mem_tangentSpace_iff.1 hv]
  have hc0 : c = 0 := (mul_eq_zero.mp hmc).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne m))
  ext j; have := hc j; simp only [Pi.sub_apply, hc0] at this; linarith

/-- $M_{\gamma, p}(u) (M_{\gamma, p}(u)^\dagger v) = v$ for all $v \in \mathcal{T}$
(`thm:hessian`). -/
theorem localCovarianceM_mulVec_matrixMoorePenrose (C : Matrix (Fin m) (Fin m) ℝ)
    {γ : ℝ} (hγ : 0 < γ) {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m) (u : Fin m → ℝ)
    {v : Fin m → ℝ} (hv : v ∈ tangentSpace m) :
    (localCovarianceM C γ p u).mulVec
      ((matrixMoorePenrose (localCovarianceM C γ p u)).mulVec v) = v := by
  have : NeZero m := neZero_of_mem_simplex (interiorSimplex_subset_simplex m hp)
  set M := localCovarianceM C γ p u
  let f : tangentSpace m →ₗ[ℝ] tangentSpace m :=
    { toFun := fun x ↦ ⟨M.mulVec x.1, localCovarianceM_mulVec_mem_tangentSpace C γ p u x.1⟩
      map_add' := fun x y ↦ Subtype.ext (Matrix.mulVec_add M x.1 y.1)
      map_smul' := fun a x ↦ Subtype.ext (Matrix.mulVec_smul M a x.1) }
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have h0 : M.mulVec (x.1 - y.1) = 0 := by
      rw [Matrix.mulVec_sub, sub_eq_zero]; exact congrArg Subtype.val hxy
    have hleft := matrixMoorePenrose_mulVec_localCovarianceM C hγ hp u
      ((tangentSpace m).sub_mem x.2 y.2)
    rw [h0, Matrix.mulVec_zero] at hleft
    exact Subtype.ext (sub_eq_zero.mp hleft.symm)
  obtain ⟨z, hz⟩ := (LinearMap.injective_iff_surjective.mp hf_inj) ⟨v, hv⟩
  have hval : M.mulVec z.1 = v := congrArg Subtype.val hz
  rw [← hval, matrixMoorePenrose_mulVec_localCovarianceM C hγ hp u z.2]

/-- Symmetry $H_{\gamma, p}(u)^{\mathsf T} = H_{\gamma, p}(u)$. -/
theorem localMetricH_transpose (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) (p u : Fin m → ℝ) :
    (localMetricH C γ p u)ᵀ = localMetricH C γ p u := by
  rw [localMetricH_def, Matrix.transpose_smul,
    matrixMoorePenrose_transpose_of_isHermitian (localCovarianceM_isHermitian C γ p u)]

/-- $H_{\gamma, p}(u) \mathbf{1} = 0$ for $\gamma > 0$ and $p \in \Delta_m^\circ$. -/
theorem localMetricH_mulVec_onesVec (C : Matrix (Fin m) (Fin m) ℝ)
    {γ : ℝ} (hγ : 0 < γ) {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m) (u : Fin m → ℝ) :
    (localMetricH C γ p u).mulVec (onesVec m) = 0 := by
  rw [localMetricH_def, Matrix.smul_mulVec,
    matrixMoorePenrose_localCovarianceM_mulVec_onesVec C hγ hp u, smul_zero]

/-- For every $w \in \mathbb{R}^m$, $H_{\gamma, p}(u) w \in \mathcal{T}$. -/
theorem localMetricH_mulVec_mem_tangentSpace (C : Matrix (Fin m) (Fin m) ℝ)
    {γ : ℝ} (hγ : 0 < γ) {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m) (u w : Fin m → ℝ) :
    (localMetricH C γ p u).mulVec w ∈ tangentSpace m := by
  rw [localMetricH_def, Matrix.smul_mulVec]
  exact (tangentSpace m).smul_mem γ
    (matrixMoorePenrose_localCovarianceM_mulVec_mem_tangentSpace C hγ hp u w)

/-- Right inversion $(\gamma^{-1} M_{\gamma, p}(u)) H_{\gamma, p}(u) v = v$ on $\mathcal{T}$
(`thm:hessian`). -/
theorem inv_smul_localCovarianceM_mulVec_localMetricH (C : Matrix (Fin m) (Fin m) ℝ)
    {γ : ℝ} (hγ : 0 < γ) {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m) (u : Fin m → ℝ)
    {v : Fin m → ℝ} (hv : v ∈ tangentSpace m) :
    (γ⁻¹ • localCovarianceM C γ p u).mulVec ((localMetricH C γ p u).mulVec v) = v := by
  rw [localMetricH_def, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul,
    smul_smul, inv_mul_cancel₀ hγ.ne', one_smul]
  exact localCovarianceM_mulVec_matrixMoorePenrose C hγ hp u hv

/-- Left inversion $H_{\gamma, p}(u) (\gamma^{-1} M_{\gamma, p}(u) v) = v$ on $\mathcal{T}$
(`thm:hessian`). -/
theorem localMetricH_mulVec_inv_smul_localCovarianceM (C : Matrix (Fin m) (Fin m) ℝ)
    {γ : ℝ} (hγ : 0 < γ) {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m) (u : Fin m → ℝ)
    {v : Fin m → ℝ} (hv : v ∈ tangentSpace m) :
    (localMetricH C γ p u).mulVec ((γ⁻¹ • localCovarianceM C γ p u).mulVec v) = v := by
  rw [localMetricH_def, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul,
    smul_smul, mul_inv_cancel₀ hγ.ne', one_smul]
  exact matrixMoorePenrose_mulVec_localCovarianceM C hγ hp u hv

/-- Relation $v^{\mathsf T} H_{\gamma, p}(u) v = \gamma w^{\mathsf T} M_{\gamma, p}(u) w$
for $v \in \mathcal{T}$ and $w = M_{\gamma, p}(u)^\dagger v$. -/
lemma localMetricH_quadraticForm_eq_mul_localCovarianceM (C : Matrix (Fin m) (Fin m) ℝ)
    {γ : ℝ} (hγ : 0 < γ) {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m) (u : Fin m → ℝ)
    {v : Fin m → ℝ} (hv : v ∈ tangentSpace m) :
    (∑ j, ∑ k, v j * (localMetricH C γ p u j k * v k)) =
      γ * ∑ j, ∑ k, ((matrixMoorePenrose (localCovarianceM C γ p u)).mulVec v) j *
        (localCovarianceM C γ p u j k *
          ((matrixMoorePenrose (localCovarianceM C γ p u)).mulVec v) k) := by
  set M := localCovarianceM C γ p u
  set w := (matrixMoorePenrose M).mulVec v
  have hMw : M.mulVec w = v := localCovarianceM_mulVec_matrixMoorePenrose C hγ hp u hv
  rw [symm_quadraticForm_eq_dot_mulVec (localCovarianceM_transpose C γ p u) w,
    hMw, localMetricH_def]
  simp only [Matrix.smul_apply, smul_eq_mul, w, Matrix.mulVec, dotProduct, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Positive definiteness of $H_{\gamma, p}(u)$ on $\mathcal{T}$ (`thm:hessian`):
for $\gamma > 0$, $p \in \Delta_m^\circ$, and $v \in \mathcal{T} \setminus \{0\}$,
$v^{\mathsf T} H_{\gamma, p}(u) v > 0$. -/
theorem localMetricH_quadraticForm_pos (C : Matrix (Fin m) (Fin m) ℝ)
    {γ : ℝ} (hγ : 0 < γ) {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m) (u : Fin m → ℝ)
    {v : Fin m → ℝ} (hv : v ∈ tangentSpace m) (hv0 : v ≠ 0) :
    0 < ∑ j, ∑ k, v j * (localMetricH C γ p u j k * v k) := by
  have hw0 : (matrixMoorePenrose (localCovarianceM C γ p u)).mulVec v ≠ 0 := fun hw ↦ hv0 (by
    rw [← localCovarianceM_mulVec_matrixMoorePenrose C hγ hp u hv, hw, Matrix.mulVec_zero])
  rw [localMetricH_quadraticForm_eq_mul_localCovarianceM C hγ hp u hv]
  exact mul_pos hγ (localCovarianceM_quadraticForm_pos C hγ hp u
    (matrixMoorePenrose_localCovarianceM_mulVec_mem_tangentSpace C hγ hp u v) hw0)

end CovarianceAndPseudoinverse

section FisherLowerBound

variable {m : ℕ}

/-- Fisher information lower bound (`thm:hessian`):
for $p \in \Delta_m^\circ$, $\gamma > 0$, and $v \in \mathcal{T}$,
$v^{\mathsf T} H_{\gamma, p} v \ge \gamma \sum_j v_j^2 / p_j$. -/
theorem fisher_information_le_localMetricH {p : Fin m → ℝ}
    (hp : p ∈ interiorSimplex m) (C : Matrix (Fin m) (Fin m) ℝ)
    {γ : ℝ} (hγ : 0 < γ) {v : Fin m → ℝ} (hv : v ∈ tangentSpace m) :
    γ * ∑ j, v j ^ 2 / p j ≤
      ∑ j, ∑ k, v j * (localMetricH C γ p (semiDualPotential C γ p p) j k * v k) := by
  have : NeZero m := neZero_of_mem_simplex (interiorSimplex_subset_simplex m hp)
  obtain ⟨hp0, _⟩ := mem_interiorSimplex_iff.1 hp
  set u := semiDualPotential C γ p p
  set M := localCovarianceM C γ p u
  set w := (matrixMoorePenrose M).mulVec v
  have hMw : M.mulVec w = v := localCovarianceM_mulVec_matrixMoorePenrose C hγ hp u hv
  have hgrad (j : Fin m) : ∑ i, p i * condSoftmax C γ u j i = p j := by
    simpa [gradLogPartitionA_def, u] using
      congrFun (gradLogPartitionA_semiDualPotential hp hp C hγ) j
  let μ (i : Fin m) : ℝ := ∑ l, condSoftmax C γ u l i * w l
  have hrow_cov (j : Fin m) : ∑ i, p i * condSoftmax C γ u j i * (w j - μ i) = v j := by
    rw [← congrFun hMw j]
    simp only [Matrix.mulVec, dotProduct, localCovarianceM_apply_of_pos C hγ, M]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdiag : (∑ k, p i * (if j = k then condSoftmax C γ u j i else 0) * w k) =
        p i * condSoftmax C γ u j i * w j := by
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Ne.symm hkj]) (by simp)]; simp
    have hoff : (∑ k, p i * (condSoftmax C γ u j i * condSoftmax C γ u k i) * w k) =
        p i * condSoftmax C γ u j i * μ i := by
      dsimp only [μ]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, hdiag, hoff]
  let a (x : Fin m × Fin m) : ℝ :=
    Real.sqrt (p x.2 * condSoftmax C γ u x.1 x.2) * (w x.1 - μ x.2)
  let b (x : Fin m × Fin m) : ℝ :=
    Real.sqrt (p x.2 * condSoftmax C γ u x.1 x.2) * (v x.1 / p x.1)
  have hpos_wt (j i : Fin m) : 0 ≤ p i * condSoftmax C γ u j i :=
    mul_nonneg (hp0 i).le (condSoftmax_pos C γ u j i).le
  have hab : ∑ x : Fin m × Fin m, a x * b x = ∑ j, v j ^ 2 / p j := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hterm (i : Fin m) :
        a (j, i) * b (j, i) = (p i * condSoftmax C γ u j i * (w j - μ i)) * (v j / p j) := by
      dsimp only [a, b]
      calc (Real.sqrt (p i * condSoftmax C γ u j i) * (w j - μ i)) *
            (Real.sqrt (p i * condSoftmax C γ u j i) * (v j / p j))
        _ = Real.sqrt (p i * condSoftmax C γ u j i) ^ 2 * (w j - μ i) * (v j / p j) := by ring
        _ = (p i * condSoftmax C γ u j i * (w j - μ i)) * (v j / p j) := by
            rw [Real.sq_sqrt (hpos_wt j i)]
    simp_rw [hterm, ← Finset.sum_mul, hrow_cov j]; ring
  have ha2 : ∑ x : Fin m × Fin m, a x ^ 2 = ∑ j, ∑ k, w j * (M j k * w k) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, localCovarianceM_quadraticForm C hγ p u w]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [a, μ]; rw [mul_pow, Real.sq_sqrt (hpos_wt j i)]; ring
  have hb2 : ∑ x : Fin m × Fin m, b x ^ 2 = ∑ j, v j ^ 2 / p j := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hterm (i : Fin m) : b (j, i) ^ 2 = (p i * condSoftmax C γ u j i) * (v j / p j) ^ 2 := by
      dsimp only [b]; rw [mul_pow, Real.sq_sqrt (hpos_wt j i)]
    simp_rw [hterm, ← Finset.sum_mul, hgrad j]; field_simp [(hp0 j).ne']
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m × Fin m)) a b
  rw [hab, ha2, hb2] at hcs
  rw [localMetricH_quadraticForm_eq_mul_localCovarianceM C hγ hp u hv]
  set S : ℝ := ∑ j, v j ^ 2 / p j
  set Q : ℝ := ∑ j, ∑ k, w j * (M j k * w k)
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ div_nonneg (sq_nonneg _) (hp0 j).le
  have hQ_nonneg : 0 ≤ Q := by
    dsimp only [Q, M]; rw [localCovarianceM_quadraticForm C hγ p u w]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp0 i).le
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (condSoftmax_pos C γ u j i).le (sq_nonneg _))
  rcases eq_or_lt_of_le hS_nonneg with hS0 | hSpos
  · rw [← hS0, mul_zero]; exact mul_nonneg hγ.le hQ_nonneg
  · exact mul_le_mul_of_nonneg_left (by nlinarith) hγ.le

end FisherLowerBound

end Papers.arxiv_2610_30144

end
