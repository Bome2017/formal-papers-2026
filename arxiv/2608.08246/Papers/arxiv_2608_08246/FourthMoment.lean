module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel M. Pellegrino, Anselmo Raposo,
   "Hilbertian Kahane--Salem--Zygmund Inequalities: Extremizers and Quantitative Gaps",
   arXiv:2608.08246, https://arxiv.org/abs/2608.08246. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08246.Defs

import Mathlib.Algebra.Order.Field.Pointwise
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Slice Pencil Representations, Spherical Moments, and the Fourth-Moment Defect Estimate

This module formalizes the operator-norm representation of unimodular trilinear forms via their
matrix slice pencils, universal Hilbertian lower bounds for unimodular multilinear and trilinear
forms, orthogonal invariance and second/fourth moments of the normalized spherical probability
measure, the fourth-moment Gram defect inequality with its exact equality characterization and
integral defect gap, and the orthogonal-multiplication characterization of trilinear extremizers,
all proved in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2608_08246.trilinearForm_apply_eq_inner_slicePencil`,
  `Papers.arxiv_2608_08246.norm_eq_sSup_closedBall_slicePencil`,
  `Papers.arxiv_2608_08246.norm_eq_sSup_sphere_slicePencil`,
  `Papers.arxiv_2608_08246.matrixOpNorm_slicePencil_le`,
  `Papers.arxiv_2608_08246.matrixOpNorm_sliceMatrix_le_norm`: inner-product and operator-norm
  representations of trilinear forms in terms of their linear pencil of matrix slices.
* `Papers.arxiv_2608_08246.trace_sq_mul_transpose_le_card_mul_matrixOpNorm_pow_four`,
  `Papers.arxiv_2608_08246.sqrt_le_norm_of_isUnimodularForm`,
  `Papers.arxiv_2608_08246.sqrt_le_kszLambdaMulti`,
  `Papers.arxiv_2608_08246.sqrt_le_matrixOpNorm_of_isSignMatrix`,
  `Papers.arxiv_2608_08246.sqrt_le_norm_of_isUnimodularTrilinearForm`,
  `Papers.arxiv_2608_08246.sqrt_le_kszLambda`,
  `Papers.arxiv_2608_08246.one_le_kszK`: fourth-power Gram trace bound and universal coordinate /
  Hilbertian lower bounds.
* `Papers.arxiv_2608_08246.integral_sphereProbMeasure_prod_pow_eq_zero_of_odd`,
  `Papers.arxiv_2608_08246.integral_sphereProbMeasure_mul`,
  `Papers.arxiv_2608_08246.integral_sphereProbMeasure_pow_four`,
  `Papers.arxiv_2608_08246.integral_sphereProbMeasure_sq_mul_sq`: odd-monomial vanishing and
  explicit second and fourth moments on the unit Euclidean sphere.
* `Papers.arxiv_2608_08246.fourth_moment_defect_le`,
  `Papers.arxiv_2608_08246.norm_eq_sqrt_iff_slice_relations`,
  `Papers.arxiv_2608_08246.kszLambda_fourth_moment_gap`: fourth-moment defect inequality,
  characterization of $\sqrt{n}$-extremal trilinear forms, and explicit integral defect gap.
* `Papers.arxiv_2608_08246.kszLambda_eq_sqrt_iff_exists_signMatrices`,
  `Papers.arxiv_2608_08246.slice_relations_iff_orthogonal_multiplication`,
  `Papers.arxiv_2608_08246.kszLambda_eq_sqrt_iff_exists_orthogonal_multiplication`:
  characterizations of $\Lambda(r, m, n) = \sqrt{n}$ via anticommuting Gram relations and
  norm-preserving orthogonal multiplications with sign coefficients.

## Source correspondence

* Section 2.1: inner-product expansion $\langle M(x)z, y \rangle = A(x, y, z)$ and spherical
  operator-norm representation $\|A\| = \sup_{\|x\|_2 = 1} \|M(x)\|_{\mathrm{op}}$.
* Section 2.3: universal Hilbertian lower bound $\Lambda(r, m, n) \ge \sqrt{n}$, spherical
  monomial moments on $S^{r-1}$, fourth-moment defect bound, equality condition, and integral gap.
* Section 5.1: orthogonal-multiplication characterization of $\Lambda(r, m, n) = \sqrt{n}$.
* Section 6: universal $k$-linear lower bound
  $\Lambda_k(d_1, \dots, d_k) \ge \max_j \sqrt{d_j}$.

## Formalization Notes

None.
-/

public section

open scoped Matrix InnerProductSpace Pointwise

namespace Papers.arxiv_2608_08246

/-! ### 1. Slice pencil inner-product and operator-norm representations -/

section SlicePencilNorm

/-- Evaluation of a trilinear form $A$ on $(x, y, z)$ equals the Euclidean inner product
$\langle M(x) z, y \rangle$ of the associated linear slice pencil $M(x) = \sum_i x_i M_i$. -/
theorem trilinearForm_apply_eq_inner_slicePencil {r m n : ℕ} (A : TrilinearForm r m n)
    (x : EuclideanSpace ℝ (Fin r)) (y : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n)) :
    A (trilinearArgs x y z) = ⟪Matrix.toEuclideanLin (slicePencil A x) z, y⟫_ℝ := by
  conv_lhs => rw [← trilinearFormOfSlices_sliceMatrix A]
  rw [trilinearFormOfSlices_trilinearArgs, PiLp.inner_apply]
  have hcoord : ∀ j : Fin m, (Matrix.toEuclideanLin (slicePencil A x) z).ofLp j =
      ∑ i : Fin r, ∑ k : Fin n, x.ofLp i * sliceMatrix A i j k * z.ofLp k := fun j ↦ by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      slicePencil_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hrhs : (∑ j : Fin m, inner ℝ ((Matrix.toEuclideanLin (slicePencil A x) z).ofLp j)
        (y.ofLp j)) =
      ∑ j : Fin m, ∑ i : Fin r, ∑ k : Fin n,
        sliceMatrix A i j k * x.ofLp i * y.ofLp j * z.ofLp k := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, hcoord j, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrhs, Finset.sum_comm]

private theorem prod_norm_trilinearArgs {r m n : ℕ} (x : EuclideanSpace ℝ (Fin r))
    (y : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n)) :
    (∏ j : Fin 3, ‖trilinearArgs x y z j‖) = ‖x‖ * ‖y‖ * ‖z‖ := by
  rw [Fin.prod_univ_three]
  change ‖(trilinearArgs x y z 0 : EuclideanSpace ℝ (Fin r))‖ *
      ‖(trilinearArgs x y z 1 : EuclideanSpace ℝ (Fin m))‖ *
      ‖(trilinearArgs x y z 2 : EuclideanSpace ℝ (Fin n))‖ = _
  rw [trilinearArgs_zero, trilinearArgs_one, trilinearArgs_two]; rfl

private theorem abs_trilinearForm_trilinearArgs_le {r m n : ℕ} (A : TrilinearForm r m n)
    (x : EuclideanSpace ℝ (Fin r)) (y : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n)) :
    |A (trilinearArgs x y z)| ≤ ‖A‖ * ‖x‖ * ‖y‖ * ‖z‖ := by
  have h := A.le_opNorm (trilinearArgs x y z)
  rw [Real.norm_eq_abs, prod_norm_trilinearArgs] at h
  exact h.trans_eq (by ring)

/-- The Euclidean operator norm of the slice pencil $M(x)$ is at most $\|A\| \|x\|_2$. -/
theorem matrixOpNorm_slicePencil_le {r m n : ℕ} (A : TrilinearForm r m n)
    (x : EuclideanSpace ℝ (Fin r)) :
    matrixOpNorm (slicePencil A x) ≤ ‖A‖ * ‖x‖ := by
  rw [matrixOpNorm_le_iff (mul_nonneg (norm_nonneg A) (norm_nonneg x))]
  intro z
  set v := Matrix.toEuclideanLin (slicePencil A x) z
  by_cases hv : v = 0
  · rw [hv, norm_zero]; positivity
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let y : EuclideanSpace ℝ (Fin m) := ‖v‖⁻¹ • v
    have hy_norm : ‖y‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']
    have hinner : ⟪v, y⟫_ℝ = ‖v‖ := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hv_pos.ne', one_mul]
    have hbound := abs_trilinearForm_trilinearArgs_le A x y z
    rw [hy_norm, mul_one, trilinearForm_apply_eq_inner_slicePencil] at hbound
    exact (le_abs_self _).trans (hinner ▸ hbound)

/-- Each individual matrix slice $M_i$ of $A$ has Euclidean operator norm at most $\|A\|$. -/
theorem matrixOpNorm_sliceMatrix_le_norm {r m n : ℕ} (A : TrilinearForm r m n) (i : Fin r) :
    matrixOpNorm (sliceMatrix A i) ≤ ‖A‖ := by
  rw [← slicePencil_single A i]
  simpa using matrixOpNorm_slicePencil_le A (EuclideanSpace.single i (1 : ℝ))

private theorem norm_trilinearForm_le_of_sphere_bound {r m n : ℕ} (A : TrilinearForm r m n)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1,
      matrixOpNorm (slicePencil A x) ≤ C) :
    ‖A‖ ≤ C := by
  refine A.opNorm_le_bound hC (forall_trilinearArgs.mpr fun x y z ↦ ?_)
  rw [Real.norm_eq_abs, prod_norm_trilinearArgs]
  by_cases hx : x = 0
  · rw [trilinearForm_apply_eq_inner_slicePencil, hx, slicePencil_zero, norm_zero]; simp
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : EuclideanSpace ℝ (Fin r) := ‖x‖⁻¹ • x
    have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hx_pos), inv_mul_cancel₀ hx_pos.ne']
    have hx_eq : x = ‖x‖ • u := by rw [smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]
    have hop : matrixOpNorm (slicePencil A x) ≤ C * ‖x‖ := by
      conv_lhs => rw [hx_eq, slicePencil_smul, matrixOpNorm_smul, Real.norm_eq_abs,
        abs_of_pos hx_pos, mul_comm]
      exact mul_le_mul_of_nonneg_right (hbound u hu_mem) hx_pos.le
    calc
      |A (trilinearArgs x y z)|
        = |⟪Matrix.toEuclideanLin (slicePencil A x) z, y⟫_ℝ| := by
            rw [trilinearForm_apply_eq_inner_slicePencil]
      _ ≤ ‖Matrix.toEuclideanLin (slicePencil A x) z‖ * ‖y‖ := abs_real_inner_le_norm _ _
      _ ≤ (matrixOpNorm (slicePencil A x) * ‖z‖) * ‖y‖ :=
            mul_le_mul_of_nonneg_right (norm_toEuclideanLin_le_matrixOpNorm _ _) (norm_nonneg y)
      _ ≤ ((C * ‖x‖) * ‖z‖) * ‖y‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hop (norm_nonneg z)) (norm_nonneg y)
      _ = C * (‖x‖ * ‖y‖ * ‖z‖) := by ring

/-- The norm of a trilinear form $A$ equals $\sup_{\|x\|_2 \le 1} \|M(x)\|_{\mathrm{op}}$. -/
theorem norm_eq_sSup_closedBall_slicePencil {r m n : ℕ} (A : TrilinearForm r m n) :
    ‖A‖ = sSup ((fun x ↦ matrixOpNorm (slicePencil A x)) '' Metric.closedBall 0 1) := by
  let S := (fun x ↦ matrixOpNorm (slicePencil A x)) ''
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin r)) 1
  have h0_mem : (0 : EuclideanSpace ℝ (Fin r)) ∈ Metric.closedBall 0 1 := by simp
  have hbdd : BddAbove S := ⟨‖A‖, by
    rintro _ ⟨x, hx, rfl⟩
    exact (matrixOpNorm_slicePencil_le A x).trans
      (mul_le_of_le_one_right (norm_nonneg A) (mem_closedBall_zero_iff.mp hx))⟩
  apply le_antisymm
  · exact norm_trilinearForm_le_of_sphere_bound A (le_csSup hbdd ⟨0, h0_mem, by simp⟩)
      fun x hx ↦ le_csSup hbdd ⟨x, Metric.sphere_subset_closedBall hx, rfl⟩
  · refine csSup_le ⟨0, 0, h0_mem, by simp⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (matrixOpNorm_slicePencil_le A x).trans
      (mul_le_of_le_one_right (norm_nonneg A) (mem_closedBall_zero_iff.mp hx))

/-- For $r \ge 1$, the norm of a trilinear form $A$ equals the spherical supremum
$\sup_{\|x\|_2 = 1} \|M(x)\|_{\mathrm{op}}$. -/
theorem norm_eq_sSup_sphere_slicePencil {r m n : ℕ} (hr : 0 < r) (A : TrilinearForm r m n) :
    ‖A‖ = sSup ((fun x ↦ matrixOpNorm (slicePencil A x)) '' Metric.sphere 0 1) := by
  let S := (fun x ↦ matrixOpNorm (slicePencil A x)) ''
    Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1
  let x₀ : EuclideanSpace ℝ (Fin r) := EuclideanSpace.single ⟨0, hr⟩ (1 : ℝ)
  have hx₀ : x₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1 := by simp [x₀]
  have hbdd : BddAbove S := ⟨‖A‖, by
    rintro _ ⟨x, hx, rfl⟩
    simpa [mem_sphere_zero_iff_norm.mp hx] using matrixOpNorm_slicePencil_le A x⟩
  apply le_antisymm
  · exact norm_trilinearForm_le_of_sphere_bound A
      ((matrixOpNorm_nonneg (slicePencil A x₀)).trans (le_csSup hbdd ⟨x₀, hx₀, rfl⟩))
      fun x hx ↦ le_csSup hbdd ⟨x, hx, rfl⟩
  · refine csSup_le ⟨matrixOpNorm (slicePencil A x₀), x₀, hx₀, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    simpa [mem_sphere_zero_iff_norm.mp hx] using matrixOpNorm_slicePencil_le A x

end SlicePencilNorm

/-! ### 2. Fourth-power Gram trace bound and universal lower bounds -/

section UniversalLowerBounds

/-- For any real $m \times n$ matrix $M$, the squared Gram matrix $M M^T$ satisfies
$\mathrm{tr}((M M^T)^2) \le |m| \, \|M\|_{\mathrm{op}}^4$. -/
theorem trace_sq_mul_transpose_le_card_mul_matrixOpNorm_pow_four {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] (M : Matrix m n ℝ) :
    ((M * Mᵀ) * (M * Mᵀ)).trace ≤ (Fintype.card m : ℝ) * matrixOpNorm M ^ 4 := by
  classical
  let T : Matrix m m ℝ := M * Mᵀ
  have hT_symm : Tᵀ = T := by simp [T, Matrix.transpose_mul]
  have htrace : (T * T).trace = matrixHSNorm T ^ 2 := by
    rw [matrixHSNorm_sq_eq_trace_transpose_mul, hT_symm]
  have hhs : matrixHSNorm T ≤ √(Fintype.card m : ℝ) * matrixOpNorm M ^ 2 := calc
    matrixHSNorm T = matrixHSNorm ((1 : Matrix m m ℝ) * T) := by rw [Matrix.one_mul]
    _ ≤ matrixHSNorm (1 : Matrix m m ℝ) * matrixOpNorm T :=
          matrixHSNorm_mul_le_hsNorm_mul_opNorm (1 : Matrix m m ℝ) T
    _ = √(Fintype.card m : ℝ) * matrixOpNorm M ^ 2 := by
          rw [matrixHSNorm_one, matrixOpNorm_mul_transpose_self]
  rw [htrace]
  calc
    matrixHSNorm T ^ 2 ≤ (√(Fintype.card m : ℝ) * matrixOpNorm M ^ 2) ^ 2 :=
      pow_le_pow_left₀ (matrixHSNorm_nonneg T) hhs 2
    _ = (Fintype.card m : ℝ) * matrixOpNorm M ^ 4 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring

/-- Every unimodular $k$-linear form on $\ell_2^{d_1} \times \cdots \times \ell_2^{d_k}$ with
positive dimensions $d_j > 0$ has norm at least $\sqrt{d_{j_0}}$ for every mode $j_0$. -/
theorem sqrt_le_norm_of_isUnimodularForm {k : ℕ} {d : Fin k → ℕ} (hd : ∀ j, 0 < d j)
    {A : MultilinearForm k d} (hA : IsUnimodularForm A) (j₀ : Fin k) :
    √(d j₀ : ℝ) ≤ ‖A‖ := by
  classical
  let base : ∀ j : Fin k, EuclideanSpace ℝ (Fin (d j)) :=
    fun j ↦ EuclideanSpace.single ⟨0, hd j⟩ (1 : ℝ)
  let s : Fin (d j₀) → ℝ := fun i ↦
    A (Function.update base j₀ (EuclideanSpace.single i (1 : ℝ)))
  have hs_sq : ∀ i : Fin (d j₀), s i ^ 2 = 1 := fun i ↦ by
    have hidx : Function.update base j₀ (EuclideanSpace.single i (1 : ℝ)) =
        fun j ↦ EuclideanSpace.single (Function.update (fun j ↦ (⟨0, hd j⟩ : Fin (d j))) j₀ i j)
          (1 : ℝ) := by
      funext j; by_cases hj : j = j₀
      · subst hj; simp
      · simp [base, hj]
    have hpm : s i = 1 ∨ s i = -1 := by
      change A (Function.update base j₀ (EuclideanSpace.single i (1 : ℝ))) = 1 ∨
        A (Function.update base j₀ (EuclideanSpace.single i (1 : ℝ))) = -1
      rw [hidx]; exact isUnimodularForm_iff.mp hA _
    rcases hpm with h | h <;> simp [h]
  have hdj_pos : (0 : ℝ) < d j₀ := Nat.cast_pos.mpr (hd j₀)
  let u : EuclideanSpace ℝ (Fin (d j₀)) :=
    (√(d j₀ : ℝ))⁻¹ • ∑ i : Fin (d j₀), s i • EuclideanSpace.single i (1 : ℝ)
  have hu_coord : ∀ i : Fin (d j₀), u.ofLp i = (√(d j₀ : ℝ))⁻¹ * s i := fun i ↦ by
    simp [u, Pi.single_apply]
  have hu_norm_sq : ‖u‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin (d j₀), ‖u.ofLp i‖ ^ 2 = ((d j₀ : ℝ))⁻¹ := fun i ↦ by
      rw [Real.norm_eq_abs, sq_abs, hu_coord i, mul_pow, hs_sq i, mul_one, inv_pow,
        Real.sq_sqrt hdj_pos.le]
    simp_rw [hterm]; simp [hdj_pos.ne']
  have hu_norm : ‖u‖ = 1 := by nlinarith [norm_nonneg u]
  let v : ∀ j : Fin k, EuclideanSpace ℝ (Fin (d j)) := Function.update base j₀ u
  have hv_prod : (∏ j : Fin k, ‖v j‖) = 1 := by
    refine Finset.prod_eq_one fun j _ ↦ ?_
    by_cases hj : j = j₀
    · subst hj; simpa [v] using hu_norm
    · simp [v, base, hj]
  have heval : A v = √(d j₀ : ℝ) := by
    change A (Function.update base j₀
      ((√(d j₀ : ℝ))⁻¹ • ∑ i : Fin (d j₀), s i • EuclideanSpace.single i (1 : ℝ))) = _
    rw [A.map_update_smul, smul_eq_mul]
    have hmap_sum : A (Function.update base j₀
        (∑ i : Fin (d j₀), s i • EuclideanSpace.single i (1 : ℝ))) =
        ∑ i : Fin (d j₀), A (Function.update base j₀ (s i • EuclideanSpace.single i (1 : ℝ))) :=
      A.toMultilinearMap.map_update_sum Finset.univ j₀
        (fun i ↦ s i • EuclideanSpace.single i (1 : ℝ)) base
    have hterm : ∀ i : Fin (d j₀),
        A (Function.update base j₀ (s i • EuclideanSpace.single i (1 : ℝ))) = 1 := fun i ↦ by
      rw [A.map_update_smul, smul_eq_mul]; simpa [s, sq] using hs_sq i
    rw [hmap_sum]; simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    calc
      (√(d j₀ : ℝ))⁻¹ * (d j₀ : ℝ)
        = (√(d j₀ : ℝ))⁻¹ * (√(d j₀ : ℝ) * √(d j₀ : ℝ)) := by rw [Real.mul_self_sqrt hdj_pos.le]
      _ = √(d j₀ : ℝ) := inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hdj_pos).ne' _
  have hle := A.le_opNorm v
  rw [hv_prod, mul_one, Real.norm_eq_abs, heval, abs_of_nonneg (Real.sqrt_nonneg _)] at hle
  exact hle

/-- Universal coordinate lower bound $\Lambda_k(d_1, \dots, d_k) \ge \sqrt{d_{j_0}}$ for positive
mode dimensions $d_j > 0$. -/
theorem sqrt_le_kszLambdaMulti {k : ℕ} {d : Fin k → ℕ} (hd : ∀ j, 0 < d j) (j₀ : Fin k) :
    √(d j₀ : ℝ) ≤ kszLambdaMulti d := by
  rcases exists_isUnimodularForm_norm_eq_kszLambdaMulti d with ⟨A, hA, hnorm⟩
  exact hnorm ▸ sqrt_le_norm_of_isUnimodularForm hd hA j₀

/-- Every $m \times n$ sign matrix with $m > 0$ has Euclidean operator norm at least $\sqrt{n}$. -/
theorem sqrt_le_matrixOpNorm_of_isSignMatrix {m n : ℕ} (hm : 0 < m)
    {M : Matrix (Fin m) (Fin n) ℝ} (hM : IsSignMatrix M) :
    √(n : ℝ) ≤ matrixOpNorm M := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hle : matrixHSNorm M ≤ √(m : ℝ) * matrixOpNorm M := calc
    matrixHSNorm M = matrixHSNorm ((1 : Matrix (Fin m) (Fin m) ℝ) * M) := by rw [Matrix.one_mul]
    _ ≤ matrixHSNorm (1 : Matrix (Fin m) (Fin m) ℝ) * matrixOpNorm M :=
          matrixHSNorm_mul_le_hsNorm_mul_opNorm (1 : Matrix (Fin m) (Fin m) ℝ) M
    _ = √(m : ℝ) * matrixOpNorm M := by rw [matrixHSNorm_one, Fintype.card_fin]
  have hsq := pow_le_pow_left₀ (matrixHSNorm_nonneg M) hle 2
  rw [hM.matrixHSNorm_sq, Fintype.card_fin, Fintype.card_fin, mul_pow,
    Real.sq_sqrt hm_pos.le] at hsq
  exact (Real.sqrt_le_sqrt (le_of_mul_le_mul_left hsq hm_pos)).trans_eq
    (Real.sqrt_sq (matrixOpNorm_nonneg M))

/-- Every unimodular trilinear form on $\ell_2^r \times \ell_2^m \times \ell_2^n$ with $r, m > 0$
has norm at least $\sqrt{n}$. -/
theorem sqrt_le_norm_of_isUnimodularTrilinearForm {r m n : ℕ} (hr : 0 < r) (hm : 0 < m)
    {A : TrilinearForm r m n} (hA : IsUnimodularTrilinearForm A) :
    √(n : ℝ) ≤ ‖A‖ :=
  (sqrt_le_matrixOpNorm_of_isSignMatrix hm
    (isUnimodularTrilinearForm_iff_forall_isSignMatrix_sliceMatrix.mp hA ⟨0, hr⟩)).trans
    (matrixOpNorm_sliceMatrix_le_norm A ⟨0, hr⟩)

/-- Universal Hilbertian lower bound $\Lambda(r, m, n) \ge \sqrt{n}$ for $r, m > 0$. -/
theorem sqrt_le_kszLambda {r m n : ℕ} (hr : 0 < r) (hm : 0 < m) :
    √(n : ℝ) ≤ kszLambda r m n := by
  rcases exists_isUnimodularTrilinearForm_norm_eq_kszLambda r m n with ⟨A, hA, hnorm⟩
  exact hnorm ▸ sqrt_le_norm_of_isUnimodularTrilinearForm hr hm hA

/-- For $r, m, n > 0$, the normalized trilinear KSZ constant satisfies $K(r, m, n) \ge 1$. -/
theorem one_le_kszK {r m n : ℕ} (hr : 0 < r) (hm : 0 < m) (hn : 0 < n) :
    1 ≤ kszK r m n := by
  rw [kszK_def, one_le_div (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))]
  exact sqrt_le_kszLambda hr hm

end UniversalLowerBounds

/-! ### 3. Orthogonal invariance and polynomial moments on the unit sphere -/

section SphericalMoments

private abbrev Sphere (r : ℕ) : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1

private noncomputable def sphereEquivOfLinearIsometry {r : ℕ}
    (L : EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r)) : Sphere r ≃ₜ Sphere r where
  toFun x := ⟨L x.1, by simp [norm_eq_of_mem_sphere x]⟩
  invFun x := ⟨L.symm x.1, by simp [norm_eq_of_mem_sphere x]⟩
  left_inv x := Subtype.ext (L.symm_apply_apply x.1)
  right_inv x := Subtype.ext (L.apply_symm_apply x.1)
  continuous_toFun := (L.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (L.symm.continuous.comp continuous_subtype_val).subtype_mk _

@[simp]
private theorem sphereEquivOfLinearIsometry_coe {r : ℕ}
    (L : EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r)) (x : Sphere r) :
    (sphereEquivOfLinearIsometry L x : EuclideanSpace ℝ (Fin r)) = L x.1 := rfl

private theorem measurePreserving_sphereEquivOfLinearIsometry {r : ℕ}
    (L : EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r)) :
    MeasureTheory.MeasurePreserving (sphereEquivOfLinearIsometry L)
      (sphereProbMeasure r) (sphereProbMeasure r) := by
  let E := EuclideanSpace ℝ (Fin r)
  let g := sphereEquivOfLinearIsometry L
  have htoSphere : MeasureTheory.Measure.map g
      (MeasureTheory.Measure.toSphere (MeasureTheory.volume : MeasureTheory.Measure E)) =
      MeasureTheory.Measure.toSphere (MeasureTheory.volume : MeasureTheory.Measure E) := by
    ext s hs
    rw [MeasureTheory.Measure.map_apply g.continuous.measurable hs,
      MeasureTheory.Measure.toSphere_apply' _ (hs.preimage g.continuous.measurable),
      MeasureTheory.Measure.toSphere_apply' _ hs]
    congr 1
    have himg : ((↑) '' (g ⁻¹' s) : Set E) = L.symm '' ((↑) '' s : Set E) := by
      ext u; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨g x, ⟨g x, hx, rfl⟩, L.symm_apply_apply x.1⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨g.symm y, by simpa [g] using hy, rfl⟩
    have hcone : Set.Ioo (0 : ℝ) 1 • (L.symm '' ((↑) '' s : Set E)) =
        L ⁻¹' (Set.Ioo (0 : ℝ) 1 • ((↑) '' s : Set E)) := by
      ext y; constructor
      · rintro ⟨t, ht, _, ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨t, ht, v, hv, by rw [map_smul, L.apply_symm_apply]⟩
      · rintro ⟨t, ht, v, hv, hLy⟩
        dsimp at hLy
        refine ⟨t, ht, L.symm v, ⟨v, hv, rfl⟩, L.injective ?_⟩
        rw [map_smul, L.apply_symm_apply, hLy]
    rw [himg, hcone]
    have hmap := L.toMeasurableEquiv.map_apply
      (μ := (MeasureTheory.volume : MeasureTheory.Measure E))
      (Set.Ioo (0 : ℝ) 1 • ((↑) '' s : Set E))
    simpa only [LinearIsometryEquiv.coe_toMeasurableEquiv, L.measurePreserving.map_eq] using
      hmap.symm
  refine ⟨g.continuous.measurable, ?_⟩
  ext s hs
  rw [sphereProbMeasure_def, MeasureTheory.Measure.map_apply g.continuous.measurable hs,
    smul_apply, smul_apply,
    ← MeasureTheory.Measure.map_apply g.continuous.measurable hs, htoSphere]

private theorem integral_sphereProbMeasure_comp_linearIsometryEquiv {r : ℕ}
    (L : EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r)) (f : Sphere r → ℝ) :
    ∫ x, f (sphereEquivOfLinearIsometry L x) ∂sphereProbMeasure r =
      ∫ x, f x ∂sphereProbMeasure r :=
  (measurePreserving_sphereEquivOfLinearIsometry L).integral_comp
    (sphereEquivOfLinearIsometry L).measurableEmbedding f

private theorem integrable_sphereProbMeasure_of_continuous {r : ℕ}
    {f : Sphere r → ℝ} (hf : Continuous f) :
    MeasureTheory.Integrable f (sphereProbMeasure r) := by
  have : MeasureTheory.IsFiniteMeasure (sphereProbMeasure r) := by
    rw [sphereProbMeasure_def]; infer_instance
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private theorem integral_sphere_add {r : ℕ} {f g : Sphere r → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    ∫ x, (f x + g x) ∂sphereProbMeasure r =
      ∫ x, f x ∂sphereProbMeasure r + ∫ x, g x ∂sphereProbMeasure r :=
  MeasureTheory.integral_add (integrable_sphereProbMeasure_of_continuous hf)
    (integrable_sphereProbMeasure_of_continuous hg)

private theorem integral_sphere_finsetSum {r : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → Sphere r → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    ∫ x, (∑ i ∈ s, f i x) ∂sphereProbMeasure r =
      ∑ i ∈ s, ∫ x, f i x ∂sphereProbMeasure r :=
  MeasureTheory.integral_finsetSum s fun i hi ↦
    integrable_sphereProbMeasure_of_continuous (hf i hi)

private noncomputable def coordFlip {r : ℕ} (i₀ : Fin r) :
    EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r) where
  toFun x := WithLp.toLp 2 (fun k ↦ if k = i₀ then -x.ofLp k else x.ofLp k)
  invFun x := WithLp.toLp 2 (fun k ↦ if k = i₀ then -x.ofLp k else x.ofLp k)
  left_inv x := by ext k; by_cases hk : k = i₀ <;> simp [hk]
  right_inv x := by ext k; by_cases hk : k = i₀ <;> simp [hk]
  map_add' x y := by
    ext k; by_cases hk : k = i₀
    · subst hk; simp; ring
    · simp [hk]
  map_smul' c x := by ext k; by_cases hk : k = i₀ <;> simp [hk]
  norm_map' x := by
    have hsq : ‖(WithLp.toLp 2 (fun k : Fin r ↦ if k = i₀ then -x.ofLp k else x.ofLp k) :
        EuclideanSpace ℝ (Fin r))‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun k _ ↦ by by_cases hk : k = i₀ <;> simp [hk]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

@[simp]
private theorem coordFlip_ofLp {r : ℕ} (i₀ k : Fin r) (x : EuclideanSpace ℝ (Fin r)) :
    (coordFlip i₀ x).ofLp k = if k = i₀ then -x.ofLp k else x.ofLp k := rfl

private noncomputable def coordPerm {r : ℕ} (σ : Equiv.Perm (Fin r)) :
    EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r) where
  toFun x := WithLp.toLp 2 (fun k ↦ x.ofLp (σ k))
  invFun x := WithLp.toLp 2 (fun k ↦ x.ofLp (σ.symm k))
  left_inv x := by ext k; simp
  right_inv x := by ext k; simp
  map_add' x y := by ext k; simp
  map_smul' c x := by ext k; simp
  norm_map' x := by
    have hsq : ‖(WithLp.toLp 2 (fun k : Fin r ↦ x.ofLp (σ k)) :
        EuclideanSpace ℝ (Fin r))‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Equiv.sum_comp σ (fun k ↦ ‖x.ofLp k‖ ^ 2)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

@[simp]
private theorem coordPerm_ofLp {r : ℕ} (σ : Equiv.Perm (Fin r)) (k : Fin r)
    (x : EuclideanSpace ℝ (Fin r)) :
    (coordPerm σ x).ofLp k = x.ofLp (σ k) := rfl

private noncomputable def planeRotFun {r : ℕ} (i j : Fin r) (x : EuclideanSpace ℝ (Fin r)) :
    EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 (fun k ↦
    if k = i then (x.ofLp i + x.ofLp j) / √2
    else if k = j then (x.ofLp i - x.ofLp j) / √2 else x.ofLp k)

private theorem planeRotFun_involutive {r : ℕ} {i j : Fin r} (hij : i ≠ j)
    (x : EuclideanSpace ℝ (Fin r)) :
    planeRotFun i j (planeRotFun i j x) = x := by
  have h2 : √(2 : ℝ) * √(2 : ℝ) = 2 := Real.mul_self_sqrt (by norm_num)
  ext k; by_cases hki : k = i
  · subst hki; simp only [planeRotFun, WithLp.ofLp_toLp, ite_true, hij.symm, ite_false]
    rw [← add_div, div_div, h2]; ring
  · by_cases hkj : k = j
    · subst hkj; simp only [planeRotFun, WithLp.ofLp_toLp, hki, hij, ite_false, ite_true]
      rw [← sub_div, div_div, h2]; ring
    · simp [planeRotFun, hki, hkj]

private noncomputable def planeRot {r : ℕ} {i j : Fin r} (hij : i ≠ j) :
    EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r) where
  toFun := planeRotFun i j
  invFun := planeRotFun i j
  left_inv := planeRotFun_involutive hij
  right_inv := planeRotFun_involutive hij
  map_add' x y := by
    ext k; by_cases hki : k = i
    · subst hki; simp [planeRotFun]; ring
    · by_cases hkj : k = j
      · subst hkj; simp [planeRotFun, hki]; ring
      · simp [planeRotFun, hki, hkj]
  map_smul' c x := by
    ext k; by_cases hki : k = i
    · subst hki; simp [planeRotFun]; ring
    · by_cases hkj : k = j
      · subst hkj; simp [planeRotFun, hki]; ring
      · simp [planeRotFun, hki, hkj]
  norm_map' x := by
    have hsq2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    let y := planeRotFun i j x
    have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase (Finset.univ.erase i) _
          (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
      symm
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase (Finset.univ.erase i) _
          (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
      have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, y.ofLp k ^ 2 =
          ∑ k ∈ (Finset.univ.erase i).erase j, x.ofLp k ^ 2 :=
        Finset.sum_congr rfl fun k hk ↦ by
          simp [y, planeRotFun, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1,
            (Finset.mem_erase.mp hk).1]
      have hyi : y.ofLp i ^ 2 = (x.ofLp i + x.ofLp j) ^ 2 / 2 := by
        simp [y, planeRotFun, div_pow, hsq2]
      have hyj : y.ofLp j ^ 2 = (x.ofLp i - x.ofLp j) ^ 2 / 2 := by
        simp [y, planeRotFun, hij.symm, div_pow, hsq2]
      rw [hrest, hyi, hyj]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem integral_sphereProbMeasure_eq_zero_of_coordFlip_neg {r : ℕ} (i₀ : Fin r)
    {f : Sphere r → ℝ} (hf : ∀ x, f (sphereEquivOfLinearIsometry (coordFlip i₀) x) = -f x) :
    ∫ x, f x ∂sphereProbMeasure r = 0 := by
  have h := integral_sphereProbMeasure_comp_linearIsometryEquiv (coordFlip i₀) f
  simp_rw [hf] at h; rw [MeasureTheory.integral_neg] at h; linarith

/-- Any coordinate monomial on $S^{r-1}$ in which at least one coordinate has an odd exponent
has spherical integral zero. -/
theorem integral_sphereProbMeasure_prod_pow_eq_zero_of_odd {r : ℕ} {e : Fin r → ℕ}
    (hodd : ∃ i : Fin r, Odd (e i)) :
    ∫ x, (∏ i : Fin r, ((x : EuclideanSpace ℝ (Fin r)).ofLp i) ^ (e i))
      ∂sphereProbMeasure r = 0 := by
  rcases hodd with ⟨i₀, hi₀⟩
  refine integral_sphereProbMeasure_eq_zero_of_coordFlip_neg i₀ fun x ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  symm
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hrest : (∏ i ∈ Finset.univ.erase i₀, ((coordFlip i₀ x.1).ofLp i) ^ (e i)) =
      ∏ i ∈ Finset.univ.erase i₀, (x.1.ofLp i) ^ (e i) :=
    Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]
  simp only [sphereEquivOfLinearIsometry_coe]; rw [hrest]; simp [hi₀.neg_pow]

/-- Second-moment orthogonality on $S^{r-1}$:
$\int_{S^{r-1}} x_i x_j \, d\sigma(x) = \frac{1}{r} \delta_{ij}$. -/
theorem integral_sphereProbMeasure_mul {r : ℕ} (i j : Fin r) :
    ∫ x, ((x : EuclideanSpace ℝ (Fin r)).ofLp i) *
      ((x : EuclideanSpace ℝ (Fin r)).ofLp j) ∂sphereProbMeasure r =
      if i = j then 1 / (r : ℝ) else 0 := by
  have hr : 0 < r := i.pos
  have : NeZero r := ⟨hr.ne'⟩
  split_ifs with hij
  · subst hij
    have hsymm : ∀ k : Fin r,
        ∫ x, (x.1.ofLp k) * (x.1.ofLp k) ∂sphereProbMeasure r =
          ∫ x, (x.1.ofLp i) * (x.1.ofLp i) ∂sphereProbMeasure r := fun k ↦ by
      simpa using (integral_sphereProbMeasure_comp_linearIsometryEquiv
        (coordPerm (Equiv.swap k i)) (fun x ↦ (x.1.ofLp k) * (x.1.ofLp k))).symm
    have hsum_one : ∀ x : Sphere r, (∑ k : Fin r, (x.1.ofLp k) * (x.1.ofLp k)) = 1 := fun x ↦ by
      have hsq := EuclideanSpace.norm_sq_eq x.1
      rw [norm_eq_of_mem_sphere x, one_pow] at hsq
      simpa [Real.norm_eq_abs, sq_abs, sq] using hsq.symm
    have h1 : (1 : ℝ) = (r : ℝ) * ∫ x, (x.1.ofLp i) * (x.1.ofLp i) ∂sphereProbMeasure r := calc
      (1 : ℝ) = ∫ _ : Sphere r, (1 : ℝ) ∂sphereProbMeasure r := by simp
      _ = ∫ x, (∑ k : Fin r, (x.1.ofLp k) * (x.1.ofLp k)) ∂sphereProbMeasure r := by
            simp_rw [hsum_one]
      _ = ∑ k : Fin r, ∫ x, (x.1.ofLp k) * (x.1.ofLp k) ∂sphereProbMeasure r :=
            integral_sphere_finsetSum Finset.univ fun _ _ ↦ by fun_prop
      _ = ∑ _ : Fin r, ∫ x, (x.1.ofLp i) * (x.1.ofLp i) ∂sphereProbMeasure r :=
            Finset.sum_congr rfl fun k _ ↦ hsymm k
      _ = (r : ℝ) * ∫ x, (x.1.ofLp i) * (x.1.ofLp i) ∂sphereProbMeasure r := by simp
    exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr hr.ne') (by linarith)
  · exact integral_sphereProbMeasure_eq_zero_of_coordFlip_neg i fun x ↦ by simp [Ne.symm hij]

private theorem integral_sphereProbMeasure_pow_four_eq_three_mul_sq_mul_sq {r : ℕ}
    {i j : Fin r} (hij : i ≠ j) :
    ∫ x, (x.1.ofLp i) ^ 4 ∂sphereProbMeasure r =
      3 * ∫ x, (x.1.ofLp i) ^ 2 * (x.1.ofLp j) ^ 2 ∂sphereProbMeasure r := by
  have hsymm : ∫ x, (x.1.ofLp j) ^ 4 ∂sphereProbMeasure r =
      ∫ x, (x.1.ofLp i) ^ 4 ∂sphereProbMeasure r := by
    simpa using (integral_sphereProbMeasure_comp_linearIsometryEquiv
      (coordPerm (Equiv.swap j i)) (fun x ↦ (x.1.ofLp j) ^ 4)).symm
  have hodd31 : ∫ x, (x.1.ofLp i) ^ 3 * (x.1.ofLp j) ∂sphereProbMeasure r = 0 :=
    integral_sphereProbMeasure_eq_zero_of_coordFlip_neg j fun x ↦ by simp [hij]
  have hodd13 : ∫ x, (x.1.ofLp i) * (x.1.ofLp j) ^ 3 ∂sphereProbMeasure r = 0 :=
    integral_sphereProbMeasure_eq_zero_of_coordFlip_neg j fun x ↦ by
      have hcube : (-x.1.ofLp j) ^ 3 = -(x.1.ofLp j ^ 3) := by ring
      simp [hij, hcube]
  have h2_pow : √(2 : ℝ) ^ 4 = 4 := by
    calc √(2 : ℝ) ^ 4 = (√(2 : ℝ) ^ 2) ^ 2 := by ring
      _ = 4 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hexpand : ∀ x : Sphere r,
      ((sphereEquivOfLinearIsometry (planeRot hij) x).1.ofLp i) ^ 4 =
        (1 / 4 : ℝ) * (((x.1.ofLp i) ^ 4 + (x.1.ofLp j) ^ 4) +
          (4 * ((x.1.ofLp i) ^ 3 * (x.1.ofLp j)) + 4 * ((x.1.ofLp i) * (x.1.ofLp j) ^ 3)) +
          6 * ((x.1.ofLp i) ^ 2 * (x.1.ofLp j) ^ 2)) := fun x ↦ by
    change ((planeRotFun i j x.1).ofLp i) ^ 4 = _
    simp only [planeRotFun, WithLp.ofLp_toLp, ite_true, div_pow, h2_pow]; ring
  have hrot := (integral_sphereProbMeasure_comp_linearIsometryEquiv
    (planeRot hij) (fun x ↦ (x.1.ofLp i) ^ 4)).symm
  simp_rw [hexpand] at hrot
  rw [MeasureTheory.integral_const_mul,
    integral_sphere_add (by fun_prop) (by fun_prop),
    integral_sphere_add (by fun_prop) (by fun_prop),
    integral_sphere_add (by fun_prop) (by fun_prop),
    integral_sphere_add (by fun_prop) (by fun_prop),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, hsymm, hodd31, hodd13] at hrot
  linarith

/-- Mixed fourth moment on $S^{r-1}$ for distinct coordinates $i \ne j$:
$\int_{S^{r-1}} x_i^2 x_j^2 \, d\sigma(x) = \frac{1}{r(r+2)}$. -/
theorem integral_sphereProbMeasure_sq_mul_sq {r : ℕ} {i j : Fin r} (hij : i ≠ j) :
    ∫ x, ((x : EuclideanSpace ℝ (Fin r)).ofLp i) ^ 2 *
      ((x : EuclideanSpace ℝ (Fin r)).ofLp j) ^ 2 ∂sphereProbMeasure r =
      1 / ((r : ℝ) * ((r : ℝ) + 2)) := by
  have hr : 0 < r := i.pos
  have : NeZero r := ⟨hr.ne'⟩
  set a : ℝ := ∫ x, (x.1.ofLp i) ^ 4 ∂sphereProbMeasure r
  set b : ℝ := ∫ x, (x.1.ofLp i) ^ 2 * (x.1.ofLp j) ^ 2 ∂sphereProbMeasure r
  have ha_symm : ∀ k : Fin r, ∫ x, (x.1.ofLp k) ^ 4 ∂sphereProbMeasure r = a := fun k ↦ by
    simpa [a] using (integral_sphereProbMeasure_comp_linearIsometryEquiv
      (coordPerm (Equiv.swap k i)) (fun x ↦ (x.1.ofLp k) ^ 4)).symm
  have hb_symm : ∀ {k l : Fin r}, k ≠ l →
      ∫ x, (x.1.ofLp k) ^ 2 * (x.1.ofLp l) ^ 2 ∂sphereProbMeasure r = b := by
    intro k l hkl
    let π₁ : Equiv.Perm (Fin r) := Equiv.swap k i
    have hπ₁k : π₁ k = i := Equiv.swap_apply_left k i
    have hπ₁l_ne : π₁ l ≠ i := hπ₁k ▸ π₁.injective.ne hkl.symm
    let π : Equiv.Perm (Fin r) := π₁.trans (Equiv.swap (π₁ l) j)
    have hπk : π k = i := by
      change Equiv.swap (π₁ l) j (π₁ k) = i
      rw [hπ₁k]; exact Equiv.swap_apply_of_ne_of_ne hπ₁l_ne.symm hij
    have hπl : π l = j := Equiv.swap_apply_left (π₁ l) j
    simpa [b, hπk, hπl] using (integral_sphereProbMeasure_comp_linearIsometryEquiv
      (coordPerm π) (fun x ↦ (x.1.ofLp k) ^ 2 * (x.1.ofLp l) ^ 2)).symm
  have ha_eq_3b : a = 3 * b := integral_sphereProbMeasure_pow_four_eq_three_mul_sq_mul_sq hij
  have hsum_one : ∀ x : Sphere r,
      (∑ k : Fin r, ∑ l : Fin r, (x.1.ofLp k) ^ 2 * (x.1.ofLp l) ^ 2) = 1 := fun x ↦ by
    have hsq := EuclideanSpace.norm_sq_eq x.1
    rw [norm_eq_of_mem_sphere x, one_pow] at hsq
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    calc
      (∑ k : Fin r, ∑ l : Fin r, (x.1.ofLp k) ^ 2 * (x.1.ofLp l) ^ 2)
        = (∑ k : Fin r, (x.1.ofLp k) ^ 2) ^ 2 := by
            rw [sq, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      _ = 1 := by rw [← hsq, one_pow]
  have hval_kl : ∀ k l : Fin r,
      ∫ x, (x.1.ofLp k) ^ 2 * (x.1.ofLp l) ^ 2 ∂sphereProbMeasure r =
        b + if l = k then a - b else 0 := fun k l ↦ by
    by_cases hlk : l = k
    · subst hlk
      have hp4 : ∀ x : Sphere r, (x.1.ofLp l) ^ 2 * (x.1.ofLp l) ^ 2 = (x.1.ofLp l) ^ 4 :=
        fun _ ↦ by ring
      simp_rw [hp4, ha_symm l, ite_true]; ring
    · rw [hb_symm (Ne.symm hlk)]; simp [hlk]
  have htotal : (1 : ℝ) = (r : ℝ) * ((r : ℝ) * b + (a - b)) := calc
    (1 : ℝ) = ∫ _ : Sphere r, (1 : ℝ) ∂sphereProbMeasure r := by simp
    _ = ∫ x, (∑ k : Fin r, ∑ l : Fin r, (x.1.ofLp k) ^ 2 * (x.1.ofLp l) ^ 2)
        ∂sphereProbMeasure r := by simp_rw [hsum_one]
    _ = ∑ k : Fin r, ∫ x, (∑ l : Fin r, (x.1.ofLp k) ^ 2 * (x.1.ofLp l) ^ 2)
        ∂sphereProbMeasure r := integral_sphere_finsetSum Finset.univ fun _ _ ↦ by fun_prop
    _ = ∑ k : Fin r, ∑ l : Fin r, ∫ x, (x.1.ofLp k) ^ 2 * (x.1.ofLp l) ^ 2 ∂sphereProbMeasure r :=
          Finset.sum_congr rfl fun _ _ ↦
            integral_sphere_finsetSum Finset.univ fun _ _ ↦ by fun_prop
    _ = ∑ k : Fin r, ∑ l : Fin r, (b + if l = k then a - b else 0) :=
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ hval_kl k l
    _ = (r : ℝ) * ((r : ℝ) * b + (a - b)) := by simp [Finset.sum_add_distrib]; ring
  have hdenom_pos : 0 < (r : ℝ) * ((r : ℝ) + 2) := by
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr; positivity
  exact eq_div_of_mul_eq hdenom_pos.ne' (by nlinarith)

/-- Pure fourth moment on $S^{r-1}$:
$\int_{S^{r-1}} x_i^4 \, d\sigma(x) = \frac{3}{r(r+2)}$. -/
theorem integral_sphereProbMeasure_pow_four {r : ℕ} (i : Fin r) :
    ∫ x, ((x : EuclideanSpace ℝ (Fin r)).ofLp i) ^ 4 ∂sphereProbMeasure r =
      3 / ((r : ℝ) * ((r : ℝ) + 2)) := by
  have hr : 0 < r := i.pos
  have : NeZero r := ⟨hr.ne'⟩
  by_cases hr1 : r = 1
  · subst hr1
    have hconst : ∀ x : Sphere 1, (x.1.ofLp i) ^ 4 = 1 := fun x ↦ by
      have hsq := EuclideanSpace.norm_sq_eq x.1
      rw [norm_eq_of_mem_sphere x, one_pow, Fin.sum_univ_one] at hsq
      rw [Subsingleton.elim i 0]; simp only [Real.norm_eq_abs, sq_abs] at hsq; nlinarith
    simp_rw [hconst]; norm_num
  · have hr2 : 2 ≤ r := by omega
    let j : Fin r := if i.val = 0 then ⟨1, hr2⟩ else ⟨0, hr⟩
    have hij : i ≠ j := by
      intro heq; have hval := congrArg Fin.val heq
      by_cases hi0 : i.val = 0 <;> simp [j, hi0] at hval
    rw [integral_sphereProbMeasure_pow_four_eq_three_mul_sq_mul_sq hij,
      integral_sphereProbMeasure_sq_mul_sq hij]
    ring

end SphericalMoments

/-! ### 4. Fourth-moment defect estimate, equality characterization, and integral gap -/

section FourthMomentEstimate

private def gramRemainder {r m n : ℕ} (M : Fin r → Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin r)) : Matrix (Fin m) (Fin m) ℝ :=
  ∑ i : Fin r, (x.ofLp i) ^ 2 • diagDefect n (M i) +
    ∑ i : Fin r, ∑ j ∈ Finset.univ.filter (i < ·),
      (x.ofLp i * x.ofLp j) • pairDefect (M i) (M j)

private theorem isSymm_gramRemainder {r m n : ℕ} (M : Fin r → Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin r)) : (gramRemainder M x).IsSymm := by
  rw [Matrix.IsSymm, gramRemainder, Matrix.transpose_add, Matrix.transpose_sum,
    Matrix.transpose_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Matrix.transpose_smul, (isSymm_diagDefect n (M i)).eq]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Matrix.transpose_smul, (isSymm_pairDefect (M i) (M j)).eq]

private theorem sum_smul_mul_transpose_eq_gramRemainder {r m n : ℕ}
    (M : Fin r → Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin r)) :
    (∑ i : Fin r, x.ofLp i • M i) * (∑ i : Fin r, x.ofLp i • M i)ᵀ =
      (‖x‖ ^ 2 * (n : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ) + gramRemainder M x := by
  ext a b
  have hlhs : ((∑ i : Fin r, x.ofLp i • M i) * (∑ i : Fin r, x.ofLp i • M i)ᵀ) a b =
      ∑ i : Fin r, ∑ j : Fin r, x.ofLp i * x.ofLp j * (M i * (M j)ᵀ) a b := by
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hnorm : ‖x‖ ^ 2 = ∑ i : Fin r, (x.ofLp i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  rw [Matrix.add_apply, hlhs]
  simp only [gramRemainder, diagDefect_def, pairDefect_def, hnorm, Matrix.add_apply,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Finset.sum_mul]
  have hsplit : (∑ i : Fin r, ∑ j : Fin r, x.ofLp i * x.ofLp j * (M i * (M j)ᵀ) a b) =
      (∑ i : Fin r, (x.ofLp i) ^ 2 * (M i * (M i)ᵀ) a b) +
        (∑ i : Fin r, ∑ j ∈ Finset.univ.filter (i < ·),
          x.ofLp i * x.ofLp j * (M i * (M j)ᵀ) a b) +
        (∑ i : Fin r, ∑ j ∈ Finset.univ.filter (· < i),
          x.ofLp i * x.ofLp j * (M i * (M j)ᵀ) a b) := by
    have hinner : ∀ i : Fin r,
        (∑ j : Fin r, x.ofLp i * x.ofLp j * (M i * (M j)ᵀ) a b) =
          (x.ofLp i) ^ 2 * (M i * (M i)ᵀ) a b +
            (∑ j ∈ Finset.univ.filter (i < ·), x.ofLp i * x.ofLp j * (M i * (M j)ᵀ) a b) +
            (∑ j ∈ Finset.univ.filter (· < i), x.ofLp i * x.ofLp j * (M i * (M j)ᵀ) a b) := by
      intro i
      let f : Fin r → ℝ := fun j ↦ x.ofLp i * x.ofLp j * (M i * (M j)ᵀ) a b
      have hdisj : Disjoint (Finset.univ.filter (i < ·)) (Finset.univ.filter (· < i)) :=
        Finset.disjoint_left.mpr fun _ hj1 hj2 ↦
          lt_asymm (Finset.mem_filter.mp hj1).2 (Finset.mem_filter.mp hj2).2
      have hunion : Finset.univ.erase i =
          Finset.univ.filter (i < ·) ∪ Finset.univ.filter (· < i) := by
        ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          Finset.mem_filter, true_and]; exact ne_iff_lt_or_gt.trans or_comm
      rw [(Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)).symm, hunion,
        Finset.sum_union hdisj, add_assoc]
      simp [f, sq]
    simp_rw [hinner, Finset.sum_add_distrib]
  have hlower : (∑ i : Fin r, ∑ j ∈ Finset.univ.filter (· < i),
        x.ofLp i * x.ofLp j * (M i * (M j)ᵀ) a b) =
      ∑ i : Fin r, ∑ j ∈ Finset.univ.filter (i < ·),
        x.ofLp i * x.ofLp j * (M j * (M i)ᵀ) a b := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    split_ifs <;> ring
  rw [hsplit, hlower]
  have hdiag_cancel : (∑ i : Fin r, (x.ofLp i) ^ 2 * (n : ℝ) * (1 : Matrix (Fin m) (Fin m) ℝ) a b) +
      (∑ i : Fin r, (x.ofLp i) ^ 2 *
        ((M i * (M i)ᵀ) a b - (n : ℝ) * (1 : Matrix (Fin m) (Fin m) ℝ) a b)) =
      ∑ i : Fin r, (x.ofLp i) ^ 2 * (M i * (M i)ᵀ) a b := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hpair_comb : (∑ i : Fin r, ∑ j ∈ Finset.univ.filter (i < ·),
        x.ofLp i * x.ofLp j * (M i * (M j)ᵀ) a b) +
      (∑ i : Fin r, ∑ j ∈ Finset.univ.filter (i < ·),
        x.ofLp i * x.ofLp j * (M j * (M i)ᵀ) a b) =
      ∑ i : Fin r, ∑ j ∈ Finset.univ.filter (i < ·),
        x.ofLp i * x.ofLp j * ((M i * (M j)ᵀ) a b + (M j * (M i)ᵀ) a b) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

private theorem gramRemainder_eq_zero_iff_sliceDefect_eq_zero {r m n : ℕ}
    (M : Fin r → Matrix (Fin m) (Fin n) ℝ) :
    (∀ x : EuclideanSpace ℝ (Fin r), gramRemainder M x = 0) ↔ sliceDefect M = 0 := by
  rw [sliceDefect_eq_zero_iff]
  constructor
  · intro hR0
    have hdiag : ∀ i : Fin r, diagDefect n (M i) = 0 := fun i ↦ by
      have hi := hR0 (EuclideanSpace.single i (1 : ℝ))
      rw [gramRemainder] at hi
      have h1 : (∑ k : Fin r, ((EuclideanSpace.single i (1 : ℝ)).ofLp k) ^ 2 •
          diagDefect n (M k)) = diagDefect n (M i) := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki; simp [hki]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ i))
      have h2 : (∑ k : Fin r, ∑ l ∈ Finset.univ.filter (k < ·),
          ((EuclideanSpace.single i (1 : ℝ)).ofLp k *
            (EuclideanSpace.single i (1 : ℝ)).ofLp l) • pairDefect (M k) (M l)) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l hl ↦ by
          by_cases hki : k = i
          · subst hki; simp [(Finset.mem_filter.mp hl).2.ne']
          · simp [hki]
      rwa [h1, h2, add_zero] at hi
    refine ⟨hdiag, fun i j hij ↦ ?_⟩
    let u := EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j (1 : ℝ)
    have hij_R := hR0 u; rw [gramRemainder] at hij_R
    have h1 : (∑ k : Fin r, (u.ofLp k) ^ 2 • diagDefect n (M k)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [hdiag k, smul_zero]
    have h2 : (∑ k : Fin r, ∑ l ∈ Finset.univ.filter (k < ·),
        (u.ofLp k * u.ofLp l) • pairDefect (M k) (M l)) = pairDefect (M i) (M j) := by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp [u, hij.ne, hij.ne']
        · intro l hl hlj; simp [u, (Finset.mem_filter.mp hl).2.ne', hlj]
        · intro hmem; exact False.elim (hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩))
      · intro k _ hki
        refine Finset.sum_eq_zero fun l hl ↦ ?_
        have hkl : k < l := (Finset.mem_filter.mp hl).2
        by_cases hkj : k = j
        · subst hkj; simp [u, hkl.ne', (hij.trans hkl).ne']
        · simp [u, hki, hkj]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ i))
    rwa [h1, h2, zero_add] at hij_R
  · rintro ⟨hdiag, hpair⟩ x
    rw [gramRemainder]
    have h1 : (∑ i : Fin r, (x.ofLp i) ^ 2 • diagDefect n (M i)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hdiag i, smul_zero]
    have h2 : (∑ i : Fin r, ∑ j ∈ Finset.univ.filter (i < ·),
        (x.ofLp i * x.ofLp j) • pairDefect (M i) (M j)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ by
        rw [hpair i j (Finset.mem_filter.mp hj).2, smul_zero]
    rw [h1, h2, add_zero]

private theorem integral_sphereProbMeasure_quadratic_sq {r : ℕ} (hr : 0 < r)
    (c : Fin r → ℝ) (d : Fin r → Fin r → ℝ) :
    ∫ x, (∑ i : Fin r, (x.1.ofLp i) ^ 2 * c i +
        ∑ i : Fin r, ∑ j ∈ Finset.univ.filter (i < ·),
          (x.1.ofLp i * x.1.ofLp j) * d i j) ^ 2 ∂sphereProbMeasure r =
      (2 * ∑ i : Fin r, c i ^ 2 + (∑ i : Fin r, c i) ^ 2 +
        ∑ i : Fin r, ∑ j ∈ Finset.univ.filter (i < ·), d i j ^ 2) /
        ((r : ℝ) * ((r : ℝ) + 2)) := by
  have : NeZero r := ⟨hr.ne'⟩
  let S : Finset (Fin r × Fin r) := Finset.univ.filter (fun p ↦ p.1 < p.2)
  have hsum_S : ∀ g : Fin r → Fin r → ℝ,
      (∑ i : Fin r, ∑ j ∈ Finset.univ.filter (i < ·), g i j) = ∑ p ∈ S, g p.1 p.2 := fun _ ↦ by
    simp only [S, Finset.sum_filter, Fintype.sum_prod_type]
  let U : Sphere r → ℝ := fun x ↦ ∑ i : Fin r, (x.1.ofLp i) ^ 2 * c i
  let V : Sphere r → ℝ := fun x ↦ ∑ p ∈ S, (x.1.ofLp p.1 * x.1.ofLp p.2) * d p.1 p.2
  have hU_cont : Continuous U := by dsimp only [U]; fun_prop
  have hV_cont : Continuous V := by dsimp only [V]; fun_prop
  have hUV_zero : ∫ x, U x * V x ∂sphereProbMeasure r = 0 := by
    have hexp : ∀ x, U x * V x = ∑ i : Fin r, ∑ p ∈ S,
        (c i * d p.1 p.2) * ((x.1.ofLp i) ^ 2 * x.1.ofLp p.1 * x.1.ofLp p.2) := fun x ↦ by
      simp only [U, V, Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hexp]; rw [integral_sphere_finsetSum _ fun _ _ ↦ by fun_prop]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_sphere_finsetSum _ fun _ _ ↦ by fun_prop]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    rw [MeasureTheory.integral_const_mul]
    suffices h0 : ∫ x, (x.1.ofLp i) ^ 2 * x.1.ofLp p.1 * x.1.ofLp p.2 ∂sphereProbMeasure r = 0 by
      rw [h0, mul_zero]
    by_cases hip2 : i = p.2
    · exact integral_sphereProbMeasure_eq_zero_of_coordFlip_neg p.1 fun x ↦ by
        simp [hip2 ▸ hp_lt.ne', hp_lt.ne']
    · exact integral_sphereProbMeasure_eq_zero_of_coordFlip_neg p.2 fun x ↦ by
        simp [hip2, hp_lt.ne]
  have hU2_val : ∫ x, U x ^ 2 ∂sphereProbMeasure r =
      (2 * ∑ i : Fin r, c i ^ 2 + (∑ i : Fin r, c i) ^ 2) / ((r : ℝ) * ((r : ℝ) + 2)) := by
    have hexp : ∀ x, U x ^ 2 = ∑ i : Fin r, ∑ j : Fin r,
        (c i * c j) * ((x.1.ofLp i) ^ 2 * (x.1.ofLp j) ^ 2) := fun x ↦ by
      simp only [U, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hexp]; rw [integral_sphere_finsetSum _ fun _ _ ↦ by fun_prop]
    have hij_int : ∀ i j : Fin r,
        ∫ x, (c i * c j) * ((x.1.ofLp i) ^ 2 * (x.1.ofLp j) ^ 2) ∂sphereProbMeasure r =
          (c i * c j * (1 + if j = i then 2 else 0)) / ((r : ℝ) * ((r : ℝ) + 2)) := fun i j ↦ by
      rw [MeasureTheory.integral_const_mul]
      by_cases hji : j = i
      · subst hji
        have hp4 : ∀ x : Sphere r, (x.1.ofLp j) ^ 2 * (x.1.ofLp j) ^ 2 = (x.1.ofLp j) ^ 4 :=
          fun _ ↦ by ring
        simp_rw [hp4, integral_sphereProbMeasure_pow_four j, ite_true]; ring
      · rw [integral_sphereProbMeasure_sq_mul_sq (Ne.symm hji)]
        simp only [hji, ite_false, add_zero]; ring
    have hrow : ∀ i : Fin r,
        ∫ x, (∑ j : Fin r, (c i * c j) * ((x.1.ofLp i) ^ 2 * (x.1.ofLp j) ^ 2))
          ∂sphereProbMeasure r =
          ∑ j : Fin r, (c i * c j * (1 + if j = i then 2 else 0)) /
            ((r : ℝ) * ((r : ℝ) + 2)) := fun i ↦ by
      rw [integral_sphere_finsetSum _ fun _ _ ↦ by fun_prop]
      exact Finset.sum_congr rfl fun j _ ↦ hij_int i j
    simp_rw [hrow, ← Finset.sum_div]; congr 1
    have hsplit_j : ∀ i : Fin r,
        (∑ j : Fin r, c i * c j * (1 + if j = i then 2 else 0)) =
          c i * (∑ j : Fin r, c j) + 2 * c i ^ 2 := fun i ↦ by
      have hterm : ∀ j : Fin r, c i * c j * (1 + if j = i then 2 else 0) =
          c i * c j + if j = i then 2 * c i ^ 2 else 0 := fun j ↦ by
        by_cases hji : j = i
        · subst hji; simp; ring
        · simp [hji]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]; simp
    simp_rw [hsplit_j, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]; ring
  have hV2_val : ∫ x, V x ^ 2 ∂sphereProbMeasure r =
      (∑ i : Fin r, ∑ j ∈ Finset.univ.filter (i < ·), d i j ^ 2) /
        ((r : ℝ) * ((r : ℝ) + 2)) := by
    rw [hsum_S]
    have hexp : ∀ x, V x ^ 2 = ∑ p ∈ S, ∑ q ∈ S,
        (d p.1 p.2 * d q.1 q.2) *
          (x.1.ofLp p.1 * x.1.ofLp p.2 * x.1.ofLp q.1 * x.1.ofLp q.2) := fun x ↦ by
      simp only [V, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hexp]; rw [integral_sphere_finsetSum _ fun _ _ ↦ by fun_prop]
    have hrow : ∀ p ∈ S,
        ∫ x, (∑ q ∈ S, (d p.1 p.2 * d q.1 q.2) *
          (x.1.ofLp p.1 * x.1.ofLp p.2 * x.1.ofLp q.1 * x.1.ofLp q.2)) ∂sphereProbMeasure r =
          d p.1 p.2 ^ 2 / ((r : ℝ) * ((r : ℝ) + 2)) := by
      intro p hp
      have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      rw [integral_sphere_finsetSum _ fun _ _ ↦ by fun_prop, Finset.sum_eq_single p]
      · rw [MeasureTheory.integral_const_mul]
        have hsq_term : ∀ x : Sphere r,
            x.1.ofLp p.1 * x.1.ofLp p.2 * x.1.ofLp p.1 * x.1.ofLp p.2 =
              (x.1.ofLp p.1) ^ 2 * (x.1.ofLp p.2) ^ 2 := fun _ ↦ by ring
        simp_rw [hsq_term, integral_sphereProbMeasure_sq_mul_sq hp_lt.ne]; ring
      · intro q hq hqp
        have hq_lt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
        rw [MeasureTheory.integral_const_mul]
        suffices h0 : ∫ x, x.1.ofLp p.1 * x.1.ofLp p.2 * x.1.ofLp q.1 * x.1.ofLp q.2
            ∂sphereProbMeasure r = 0 by rw [h0, mul_zero]
        by_cases hp1 : p.1 ≠ q.1 ∧ p.1 ≠ q.2
        · exact integral_sphereProbMeasure_eq_zero_of_coordFlip_neg p.1 fun x ↦ by
            simp [hp_lt.ne', hp1.1.symm, hp1.2.symm]
        · have hp2 : p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by
            have hp_v : p.1.val < p.2.val := hp_lt
            have hq_v : q.1.val < q.2.val := hq_lt
            have hne_pair : p.1.val ≠ q.1.val ∨ p.2.val ≠ q.2.val := by
              by_contra hboth; push Not at hboth
              exact hqp (Prod.ext (Fin.ext hboth.1) (Fin.ext hboth.2)).symm
            have hp1_eq : p.1.val = q.1.val ∨ p.1.val = q.2.val := by
              by_contra hnot; push Not at hnot
              exact hp1 ⟨fun h ↦ hnot.1 (congrArg Fin.val h),
                fun h ↦ hnot.2 (congrArg Fin.val h)⟩
            exact ⟨fun h ↦ by have := congrArg Fin.val h; omega,
              fun h ↦ by have := congrArg Fin.val h; omega⟩
          exact integral_sphereProbMeasure_eq_zero_of_coordFlip_neg p.2 fun x ↦ by
            simp [hp_lt.ne, hp2.1.symm, hp2.2.symm]
      · intro hmem; exact False.elim (hmem hp)
    rw [Finset.sum_congr rfl hrow, ← Finset.sum_div]
  have hsq_uv : ∀ x : Sphere r,
      (∑ i : Fin r, (x.1.ofLp i) ^ 2 * c i +
        ∑ i : Fin r, ∑ j ∈ Finset.univ.filter (i < ·),
          (x.1.ofLp i * x.1.ofLp j) * d i j) ^ 2 =
        (U x ^ 2 + 2 * (U x * V x)) + V x ^ 2 := fun x ↦ by
    rw [hsum_S (fun i j ↦ (x.1.ofLp i * x.1.ofLp j) * d i j)]
    change (U x + V x) ^ 2 = _; ring
  simp_rw [hsq_uv]
  rw [integral_sphere_add (by fun_prop) (by fun_prop),
    integral_sphere_add (by fun_prop) (by fun_prop),
    MeasureTheory.integral_const_mul, hUV_zero, mul_zero, add_zero, hU2_val, hV2_val, ← add_div]

private theorem sliceDefect_eq_zero_iff_slice_relations {r m n : ℕ}
    (M : Fin r → Matrix (Fin m) (Fin n) ℝ) :
    sliceDefect M = 0 ↔
      ∀ i j : Fin r,
        M i * (M j)ᵀ + M j * (M i)ᵀ =
          (if i = j then 2 * (n : ℝ) else 0) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  rw [sliceDefect_eq_zero_iff]
  constructor
  · rintro ⟨hdiag, hpair⟩ i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · have h0 := hpair i j hij; rw [pairDefect_def] at h0; simp [hij.ne, h0]
    · have h0 := hdiag i; rw [diagDefect_def, sub_eq_zero] at h0
      simp only [ite_true]; rw [h0, ← add_smul]; ring_nf
    · have h0 := hpair j i hji; rw [pairDefect_comm, pairDefect_def] at h0; simp [hji.ne', h0]
  · intro hrel; refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · have hii := hrel i i; simp only [ite_true] at hii
      rw [diagDefect_def, sub_eq_zero]; ext a b
      have hab := congrFun (congrFun hii a) b
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hab ⊢; linarith
    · have hij_eq := hrel i j; simp only [hij.ne, ite_false, zero_smul] at hij_eq
      rwa [pairDefect_def]

private theorem sum_move_third_to_first {α β γ : Type*} (s : Finset α) (t : Finset β)
    (u : Finset γ) (f : α → β → γ → ℝ) :
    (∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, f a b c) = ∑ c ∈ u, ∑ a ∈ s, ∑ b ∈ t, f a b c :=
  (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

/-- Fourth-moment Gram defect inequality: for any unimodular trilinear form $A$ on
$\ell_2^r \times \ell_2^m \times \ell_2^n$ with $r, m > 0$ and matrix slices $M_1, \dots, M_r$,
$\|A\|^4 \ge n^2 + \frac{\mathcal{D}(M_1, \dots, M_r)}{m r (r + 2)}$. -/
theorem fourth_moment_defect_le {r m n : ℕ} (hr : 0 < r) (hm : 0 < m)
    {A : TrilinearForm r m n} (hA : IsUnimodularTrilinearForm A) :
    (n : ℝ) ^ 2 + sliceDefect (sliceMatrix A) / ((m : ℝ) * (r : ℝ) * ((r : ℝ) + 2)) ≤
      ‖A‖ ^ 4 := by
  have : NeZero r := ⟨hr.ne'⟩
  let M := sliceMatrix A
  have hsign : ∀ i : Fin r, IsSignMatrix (M i) :=
    isUnimodularTrilinearForm_iff_forall_isSignMatrix_sliceMatrix.mp hA
  have htr_diag : ∀ i : Fin r, (diagDefect n (M i)).trace = 0 := fun i ↦ by
    rw [diagDefect_def, Matrix.trace_sub, ← matrixHSNorm_sq_eq_trace_mul_transpose,
      (hsign i).matrixHSNorm_sq, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      Fintype.card_fin, smul_eq_mul]; ring
  have hT_sphere : ∀ x : Sphere r, slicePencil A x.1 * (slicePencil A x.1)ᵀ =
      (n : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) + gramRemainder M x.1 := fun x ↦ by
    rw [slicePencil_def, sum_smul_mul_transpose_eq_gramRemainder M x.1,
      norm_eq_of_mem_sphere x, one_pow, one_mul]
  have htr_sq : ∀ x : Sphere r,
      ((slicePencil A x.1 * (slicePencil A x.1)ᵀ) *
        (slicePencil A x.1 * (slicePencil A x.1)ᵀ)).trace =
        ((m : ℝ) * (n : ℝ) ^ 2 + 2 * (n : ℝ) * (gramRemainder M x.1).trace) +
          matrixHSNorm (gramRemainder M x.1) ^ 2 := fun x ↦ by
    rw [hT_sphere x]
    set R := gramRemainder M x.1
    have hR_symm : Rᵀ = R := isSymm_gramRemainder M x.1
    have hexp : ((n : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) + R) *
        ((n : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) + R) =
        ((n : ℝ) ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ) + (2 * (n : ℝ)) • R + R * R := by
      rw [mul_add, add_mul, add_mul, smul_mul_smul_comm, mul_smul_comm, smul_mul_assoc,
        one_mul, mul_one]
      ext a b; simp [Matrix.add_apply, Matrix.smul_apply]; ring
    have hRR : (R * R).trace = matrixHSNorm R ^ 2 := by
      rw [matrixHSNorm_sq_eq_trace_transpose_mul, hR_symm]
    rw [hexp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, hRR, smul_eq_mul, smul_eq_mul]; ring
  have hint_trR : ∫ x, (gramRemainder M x.1).trace ∂sphereProbMeasure r = 0 := by
    have htrR : ∀ x : Sphere r, (gramRemainder M x.1).trace =
        ∑ i : Fin r, ∑ j ∈ Finset.univ.filter (i < ·),
          (x.1.ofLp i * x.1.ofLp j) * (pairDefect (M i) (M j)).trace := fun x ↦ by
      simp [gramRemainder, Matrix.trace_add, Matrix.trace_sum, Matrix.trace_smul, htr_diag]
    simp_rw [htrR]; rw [integral_sphere_finsetSum _ fun _ _ ↦ by fun_prop]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_sphere_finsetSum _ fun _ _ ↦ by fun_prop]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [MeasureTheory.integral_mul_const, integral_sphereProbMeasure_mul i j]
    simp [(Finset.mem_filter.mp hj).2.ne]
  have hint_hsR : ∫ x, matrixHSNorm (gramRemainder M x.1) ^ 2 ∂sphereProbMeasure r =
      sliceDefect M / ((r : ℝ) * ((r : ℝ) + 2)) := by
    have hhs : ∀ x : Sphere r, matrixHSNorm (gramRemainder M x.1) ^ 2 =
        ∑ a : Fin m, ∑ b : Fin m,
          (∑ i : Fin r, (x.1.ofLp i) ^ 2 * diagDefect n (M i) a b +
            ∑ i : Fin r, ∑ j ∈ Finset.univ.filter (i < ·),
              (x.1.ofLp i * x.1.ofLp j) * pairDefect (M i) (M j) a b) ^ 2 := fun x ↦ by
      rw [matrixHSNorm_sq]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      simp [gramRemainder, Real.norm_eq_abs, sq_abs, Matrix.add_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul]
    simp_rw [hhs]; rw [integral_sphere_finsetSum _ fun _ _ ↦ by fun_prop]
    have hrow : ∀ a : Fin m,
        ∫ x, (∑ b : Fin m, (∑ i : Fin r, (x.1.ofLp i) ^ 2 * diagDefect n (M i) a b +
            ∑ i : Fin r, ∑ j ∈ Finset.univ.filter (i < ·),
              (x.1.ofLp i * x.1.ofLp j) * pairDefect (M i) (M j) a b) ^ 2) ∂sphereProbMeasure r =
          ∑ b : Fin m,
            (2 * ∑ i : Fin r, (diagDefect n (M i) a b) ^ 2 +
              (∑ i : Fin r, diagDefect n (M i) a b) ^ 2 +
              ∑ i : Fin r, ∑ j ∈ Finset.univ.filter (i < ·),
                (pairDefect (M i) (M j) a b) ^ 2) / ((r : ℝ) * ((r : ℝ) + 2)) := fun a ↦ by
      rw [integral_sphere_finsetSum _ fun _ _ ↦ by fun_prop]
      exact Finset.sum_congr rfl fun b _ ↦
        integral_sphereProbMeasure_quadratic_sq hr
          (fun i ↦ diagDefect n (M i) a b) (fun i j ↦ pairDefect (M i) (M j) a b)
    simp_rw [hrow, ← Finset.sum_div]; congr 1
    rw [sliceDefect_def]
    simp only [matrixHSNorm_sq, Real.norm_eq_abs, sq_abs, Matrix.sum_apply, Finset.sum_add_distrib,
      Finset.mul_sum]
    rw [sum_move_third_to_first, (sum_move_third_to_first _ _ _ _).trans
      (Finset.sum_congr rfl fun i _ ↦ sum_move_third_to_first _ _ _ _)]
  have hpointwise : ∀ x : Sphere r,
      ((slicePencil A x.1 * (slicePencil A x.1)ᵀ) *
        (slicePencil A x.1 * (slicePencil A x.1)ᵀ)).trace ≤ (m : ℝ) * ‖A‖ ^ 4 := fun x ↦ by
    have hop : matrixOpNorm (slicePencil A x.1) ≤ ‖A‖ := by
      simpa [norm_eq_of_mem_sphere x] using matrixOpNorm_slicePencil_le A x.1
    have htr := trace_sq_mul_transpose_le_card_mul_matrixOpNorm_pow_four (slicePencil A x.1)
    rw [Fintype.card_fin] at htr
    exact htr.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (matrixOpNorm_nonneg _) hop 4) (Nat.cast_nonneg m))
  have hint_trR_cont : Continuous (fun x : Sphere r ↦ (gramRemainder M x.1).trace) := by
    simp only [Matrix.trace, Matrix.diag_apply, gramRemainder, Matrix.add_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]; fun_prop
  have hint_hsR_cont : Continuous (fun x : Sphere r ↦ matrixHSNorm (gramRemainder M x.1) ^ 2) := by
    simp only [matrixHSNorm_sq, gramRemainder, Matrix.add_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]; fun_prop
  have hint_lhs : MeasureTheory.Integrable
      (fun x : Sphere r ↦ ((slicePencil A x.1 * (slicePencil A x.1)ᵀ) *
        (slicePencil A x.1 * (slicePencil A x.1)ᵀ)).trace) (sphereProbMeasure r) := by
    simp_rw [htr_sq]
    exact integrable_sphereProbMeasure_of_continuous (by fun_prop)
  have hint_le : ∫ x, ((slicePencil A x.1 * (slicePencil A x.1)ᵀ) *
      (slicePencil A x.1 * (slicePencil A x.1)ᵀ)).trace ∂sphereProbMeasure r ≤
      (m : ℝ) * ‖A‖ ^ 4 :=
    (MeasureTheory.integral_mono hint_lhs (MeasureTheory.integrable_const _) hpointwise).trans_eq
      (by simp)
  have hint_eval : ∫ x, ((slicePencil A x.1 * (slicePencil A x.1)ᵀ) *
      (slicePencil A x.1 * (slicePencil A x.1)ᵀ)).trace ∂sphereProbMeasure r =
      (m : ℝ) * (n : ℝ) ^ 2 + sliceDefect M / ((r : ℝ) * ((r : ℝ) + 2)) := by
    simp_rw [htr_sq]
    rw [integral_sphere_add (by fun_prop) (by fun_prop),
      integral_sphere_add (by fun_prop) (by fun_prop),
      MeasureTheory.integral_const_mul (2 * (n : ℝ)), hint_trR, hint_hsR]; simp
  rw [hint_eval] at hint_le
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hdiv : ((m : ℝ) * (n : ℝ) ^ 2 + sliceDefect M / ((r : ℝ) * ((r : ℝ) + 2))) / (m : ℝ) =
      (n : ℝ) ^ 2 + sliceDefect M / ((m : ℝ) * (r : ℝ) * ((r : ℝ) + 2)) := by
    rw [add_div, mul_div_cancel_left₀ _ hm_pos.ne', div_div]; ring
  rw [← hdiv]; exact (div_le_iff₀ hm_pos).mpr (by linarith)

/-- Equality characterization in the fourth-moment estimate: for $r, m > 0$, a unimodular
trilinear form $A$ satisfies $\|A\| = \sqrt{n}$ if and only if its slices satisfy
$M_i M_j^T + M_j M_i^T = 2 n \delta_{ij} I_m$ for all $i, j$. -/
theorem norm_eq_sqrt_iff_slice_relations {r m n : ℕ} (hr : 0 < r) (hm : 0 < m)
    {A : TrilinearForm r m n} (hA : IsUnimodularTrilinearForm A) :
    ‖A‖ = √(n : ℝ) ↔
      ∀ i j : Fin r,
        sliceMatrix A i * (sliceMatrix A j)ᵀ + sliceMatrix A j * (sliceMatrix A i)ᵀ =
          (if i = j then 2 * (n : ℝ) else 0) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  rw [← sliceDefect_eq_zero_iff_slice_relations]
  constructor
  · intro hnorm
    have h4 : ‖A‖ ^ 4 = (n : ℝ) ^ 2 := by
      rw [hnorm]
      calc √(n : ℝ) ^ 4 = (√(n : ℝ) ^ 2) ^ 2 := by ring
        _ = (n : ℝ) ^ 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg n)]
    have hle := fourth_moment_defect_le hr hm hA; rw [h4] at hle
    have hdenom_pos : 0 < (m : ℝ) * (r : ℝ) * ((r : ℝ) + 2) := by
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr; positivity
    have hnonpos : sliceDefect (sliceMatrix A) / ((m : ℝ) * (r : ℝ) * ((r : ℝ) + 2)) ≤ 0 := by
      linarith
    have hle0 : sliceDefect (sliceMatrix A) ≤ 0 := by
      by_contra hpos; push Not at hpos
      exact not_lt_of_ge hnonpos (div_pos hpos hdenom_pos)
    exact le_antisymm hle0 (sliceDefect_nonneg _)
  · intro hdef0
    have hR0 := (gramRemainder_eq_zero_iff_sliceDefect_eq_zero (sliceMatrix A)).mpr hdef0
    have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
    have hop_sphere : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1,
        matrixOpNorm (slicePencil A x) = √(n : ℝ) := by
      intro x hx; rw [mem_sphere_zero_iff_norm] at hx
      have hgram : slicePencil A x * (slicePencil A x)ᵀ =
          (n : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
        rw [slicePencil_def, sum_smul_mul_transpose_eq_gramRemainder, hx, one_pow, one_mul,
          hR0 x, add_zero]
      have hsq : matrixOpNorm (slicePencil A x) ^ 2 = √(n : ℝ) ^ 2 := by
        rw [← matrixOpNorm_mul_transpose_self, hgram, matrixOpNorm_smul, matrixOpNorm_one, mul_one,
          Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n), Real.sq_sqrt (Nat.cast_nonneg n)]
      exact (sq_eq_sq₀ (matrixOpNorm_nonneg _) (Real.sqrt_nonneg _)).mp hsq
    rw [norm_eq_sSup_sphere_slicePencil hr A]
    have himg : ((fun x ↦ matrixOpNorm (slicePencil A x)) ''
        Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1) = {√(n : ℝ)} := by
      ext val; simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨by rintro ⟨x, hx, rfl⟩; exact hop_sphere x hx, by
        rintro rfl
        exact ⟨EuclideanSpace.single ⟨0, hr⟩ (1 : ℝ), by simp, hop_sphere _ (by simp)⟩⟩
    rw [himg, csSup_singleton]

private theorem exists_int_eq_sliceDefect_of_isSignMatrix {r m n : ℕ}
    {M : Fin r → Matrix (Fin m) (Fin n) ℝ} (hM : ∀ i, IsSignMatrix (M i)) :
    ∃ z : ℤ, (z : ℝ) = sliceDefect M := by
  let RZ : Subring ℝ := (Int.castRingHom ℝ).range
  have hM_mem : ∀ (i : Fin r) (a : Fin m) (b : Fin n), M i a b ∈ RZ := fun i a b ↦ by
    rcases isSignMatrix_iff.mp (hM i) a b with h | h
    · rw [h]; exact RZ.one_mem
    · rw [h]; exact RZ.neg_mem RZ.one_mem
  have hmul_mem : ∀ (i j : Fin r) (a b : Fin m), (M i * (M j)ᵀ) a b ∈ RZ := fun i j a b ↦ by
    rw [Matrix.mul_apply]; exact RZ.sum_mem fun k _ ↦ RZ.mul_mem (hM_mem i a k) (hM_mem j b k)
  have hdiag_mem : ∀ (i : Fin r) (a b : Fin m), diagDefect n (M i) a b ∈ RZ := fun i a b ↦ by
    rw [diagDefect_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    refine RZ.sub_mem (hmul_mem i i a b) (RZ.mul_mem ⟨n, by simp⟩ ?_)
    by_cases hab : a = b <;> simp [Matrix.one_apply, hab, RZ.one_mem, RZ.zero_mem]
  have hpair_mem : ∀ (i j : Fin r) (a b : Fin m), pairDefect (M i) (M j) a b ∈ RZ :=
    fun i j a b ↦ by
      rw [pairDefect_def, Matrix.add_apply]; exact RZ.add_mem (hmul_mem i j a b) (hmul_mem j i a b)
  have hhs_mem : ∀ {X : Matrix (Fin m) (Fin m) ℝ}, (∀ a b, X a b ∈ RZ) →
      matrixHSNorm X ^ 2 ∈ RZ := fun hX ↦ by
    rw [matrixHSNorm_sq]; refine RZ.sum_mem fun a _ ↦ RZ.sum_mem fun b _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, sq]; exact RZ.mul_mem (hX a b) (hX a b)
  rw [sliceDefect_def]; refine RZ.add_mem (RZ.add_mem ?_ ?_) ?_
  · exact RZ.mul_mem ⟨2, by simp⟩ (RZ.sum_mem fun i _ ↦ hhs_mem (hdiag_mem i))
  · refine hhs_mem fun a b ↦ ?_; rw [Matrix.sum_apply]; exact RZ.sum_mem fun i _ ↦ hdiag_mem i a b
  · exact RZ.sum_mem fun i _ ↦ RZ.sum_mem fun j _ ↦ hhs_mem (hpair_mem i j)

/-- Integral fourth-moment defect gap: when $r, m > 0$ and no $r$-tuple of $m \times n$ sign
matrices satisfies the anticommuting Gram relations $M_i M_j^T + M_j M_i^T = 2 n \delta_{ij} I_m$,
$\Lambda(r, m, n) \ge \left(n^2 + \frac{1}{m r (r + 2)}\right)^{1/4} > \sqrt{n}$. -/
theorem kszLambda_fourth_moment_gap {r m n : ℕ} (hr : 0 < r) (hm : 0 < m)
    (hno : ¬ ∃ M : Fin r → Matrix (Fin m) (Fin n) ℝ,
      (∀ i, IsSignMatrix (M i)) ∧
        ∀ i j : Fin r,
          M i * (M j)ᵀ + M j * (M i)ᵀ =
            (if i = j then 2 * (n : ℝ) else 0) • (1 : Matrix (Fin m) (Fin m) ℝ)) :
    ((n : ℝ) ^ 2 + 1 / ((m : ℝ) * (r : ℝ) * ((r : ℝ) + 2))) ^ ((1 : ℝ) / 4) ≤
        kszLambda r m n ∧
      √(n : ℝ) < ((n : ℝ) ^ 2 + 1 / ((m : ℝ) * (r : ℝ) * ((r : ℝ) + 2))) ^ ((1 : ℝ) / 4) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hdenom_pos : 0 < (m : ℝ) * (r : ℝ) * ((r : ℝ) + 2) := by positivity
  constructor
  · rcases exists_isUnimodularTrilinearForm_norm_eq_kszLambda r m n with ⟨A, hA, hnorm⟩
    have hsign : ∀ i, IsSignMatrix (sliceMatrix A i) :=
      isUnimodularTrilinearForm_iff_forall_isSignMatrix_sliceMatrix.mp hA
    have hdef_ne : sliceDefect (sliceMatrix A) ≠ 0 := fun h0 ↦
      hno ⟨sliceMatrix A, hsign, (sliceDefect_eq_zero_iff_slice_relations _).mp h0⟩
    rcases exists_int_eq_sliceDefect_of_isSignMatrix hsign with ⟨z, hz⟩
    have hz_pos : 0 < (z : ℝ) := by
      have hnn := sliceDefect_nonneg (sliceMatrix A)
      rw [← hz] at hnn hdef_ne; exact lt_of_le_of_ne hnn hdef_ne.symm
    have hz_ge_one : (1 : ℝ) ≤ sliceDefect (sliceMatrix A) := by
      have hz_int : 1 ≤ z := by have := Int.cast_pos.mp hz_pos; omega
      rw [← hz]; exact_mod_cast hz_int
    have h4 : (n : ℝ) ^ 2 + 1 / ((m : ℝ) * (r : ℝ) * ((r : ℝ) + 2)) ≤ ‖A‖ ^ 4 := calc
      (n : ℝ) ^ 2 + 1 / ((m : ℝ) * (r : ℝ) * ((r : ℝ) + 2))
        ≤ (n : ℝ) ^ 2 +
            sliceDefect (sliceMatrix A) / ((m : ℝ) * (r : ℝ) * ((r : ℝ) + 2)) := by gcongr
      _ ≤ ‖A‖ ^ 4 := fourth_moment_defect_le hr hm hA
    have hrpow := Real.rpow_le_rpow (by positivity) h4 (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 4)
    have hnorm4 : (‖A‖ ^ 4) ^ ((1 : ℝ) / 4) = ‖A‖ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg A)]; norm_num
    rwa [hnorm4, hnorm] at hrpow
  · have hsqrt_eq : √(n : ℝ) = ((n : ℝ) ^ 2) ^ ((1 : ℝ) / 4) := by
      have h4 : √(n : ℝ) ^ (4 : ℕ) = (n : ℝ) ^ 2 := by
        calc √(n : ℝ) ^ 4 = (√(n : ℝ) ^ 2) ^ 2 := by ring
          _ = (n : ℝ) ^ 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg n)]
      rw [← h4, ← Real.rpow_natCast, ← Real.rpow_mul (Real.sqrt_nonneg _)]; norm_num
    rw [hsqrt_eq]
    refine Real.rpow_lt_rpow (sq_nonneg _) ?_ (by norm_num : (0 : ℝ) < (1 : ℝ) / 4)
    have hc_pos : 0 < 1 / ((m : ℝ) * (r : ℝ) * ((r : ℝ) + 2)) := div_pos one_pos hdenom_pos
    linarith

end FourthMomentEstimate

/-! ### 5. Orthogonal-multiplication characterization of trilinear extremizers -/

section OrthogonalMultiplication

/-- For $r, m > 0$, $\Lambda(r, m, n) = \sqrt{n}$ if and only if there exist $m \times n$ sign
matrices $M_1, \dots, M_r$ satisfying $M_i M_j^T + M_j M_i^T = 2 n \delta_{ij} I_m$. -/
theorem kszLambda_eq_sqrt_iff_exists_signMatrices {r m n : ℕ} (hr : 0 < r) (hm : 0 < m) :
    kszLambda r m n = √(n : ℝ) ↔
      ∃ M : Fin r → Matrix (Fin m) (Fin n) ℝ,
        (∀ i, IsSignMatrix (M i)) ∧
          ∀ i j : Fin r,
            M i * (M j)ᵀ + M j * (M i)ᵀ =
              (if i = j then 2 * (n : ℝ) else 0) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  constructor
  · intro hEq
    rcases exists_isUnimodularTrilinearForm_norm_eq_kszLambda r m n with ⟨A, hA, hnorm⟩
    exact ⟨sliceMatrix A, isUnimodularTrilinearForm_iff_forall_isSignMatrix_sliceMatrix.mp hA,
      (norm_eq_sqrt_iff_slice_relations hr hm hA).mp (hnorm.trans hEq)⟩
  · rintro ⟨M, hM, hrel⟩
    let A := trilinearFormOfSlices M
    have hA : IsUnimodularTrilinearForm A :=
      isUnimodularTrilinearForm_trilinearFormOfSlices.mpr hM
    have hnorm : ‖A‖ = √(n : ℝ) :=
      (norm_eq_sqrt_iff_slice_relations hr hm hA).mpr fun i j ↦ by simpa [A] using hrel i j
    exact le_antisymm (hnorm ▸ kszLambda_le_norm hA) (sqrt_le_kszLambda hr hm)

private theorem norm_sq_toEuclideanLin_transpose {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    ‖Matrix.toEuclideanLin Bᵀ y‖ ^ 2 = ⟪Matrix.toEuclideanLin (B * Bᵀ) y, y⟫_ℝ := by
  have hadj : LinearMap.adjoint (Matrix.toEuclideanLin B) = Matrix.toEuclideanLin Bᵀ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rw [← real_inner_self_eq_norm_sq, ← hadj, LinearMap.adjoint_inner_left, hadj, real_inner_comm]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

private theorem eq_zero_of_isSymm_forall_inner_toEuclideanLin_eq_zero {m : ℕ}
    {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.IsSymm)
    (hquad : ∀ y : EuclideanSpace ℝ (Fin m), ⟪Matrix.toEuclideanLin S y, y⟫_ℝ = 0) :
    S = 0 := by
  have hsym : ∀ x y : EuclideanSpace ℝ (Fin m),
      ⟪Matrix.toEuclideanLin S x, y⟫_ℝ = 0 := fun x y ↦ by
    have hxy := hquad (x + y)
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hquad x, hquad y] at hxy
    have hadj : ⟪Matrix.toEuclideanLin S y, x⟫_ℝ = ⟪Matrix.toEuclideanLin S x, y⟫_ℝ := by
      conv_lhs => rw [← hS.eq, ← Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left,
        real_inner_comm]
    linarith
  ext a b
  simpa [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct] using hsym (EuclideanSpace.single b (1 : ℝ)) (EuclideanSpace.single a (1 : ℝ))

/-- Equivalence between the matrix Gram relations $M_i M_j^T + M_j M_i^T = 2 n \delta_{ij} I_m$
and the orthogonal-multiplication norm identity $\|M(x)^T y\|_2 = \sqrt{n} \|x\|_2 \|y\|_2$. -/
theorem slice_relations_iff_orthogonal_multiplication {r m n : ℕ}
    (M : Fin r → Matrix (Fin m) (Fin n) ℝ) :
    (∀ i j : Fin r,
        M i * (M j)ᵀ + M j * (M i)ᵀ =
          (if i = j then 2 * (n : ℝ) else 0) • (1 : Matrix (Fin m) (Fin m) ℝ)) ↔
      ∀ (x : EuclideanSpace ℝ (Fin r)) (y : EuclideanSpace ℝ (Fin m)),
        ‖Matrix.toEuclideanLin (∑ i : Fin r, x.ofLp i • M i)ᵀ y‖ = √(n : ℝ) * ‖x‖ * ‖y‖ := by
  rw [← sliceDefect_eq_zero_iff_slice_relations, ← gramRemainder_eq_zero_iff_sliceDefect_eq_zero]
  constructor
  · intro hR0 x y
    have hgram : (∑ i : Fin r, x.ofLp i • M i) * (∑ i : Fin r, x.ofLp i • M i)ᵀ =
        (‖x‖ ^ 2 * (n : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
      rw [sum_smul_mul_transpose_eq_gramRemainder M x, hR0 x, add_zero]
    have hone : Matrix.toEuclideanLin (1 : Matrix (Fin m) (Fin m) ℝ) y = y := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
    have hsq : ‖Matrix.toEuclideanLin (∑ i : Fin r, x.ofLp i • M i)ᵀ y‖ ^ 2 =
        (√(n : ℝ) * ‖x‖ * ‖y‖) ^ 2 := by
      rw [norm_sq_toEuclideanLin_transpose, hgram, map_smul, LinearMap.smul_apply, hone,
        real_inner_smul_left, real_inner_self_eq_norm_sq, mul_pow, mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg n)]
      ring
    have hrhs_nn : 0 ≤ √(n : ℝ) * ‖x‖ * ‖y‖ :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x)) (norm_nonneg y)
    exact (sq_eq_sq₀ (norm_nonneg _) hrhs_nn).mp hsq
  · intro horth x
    refine eq_zero_of_isSymm_forall_inner_toEuclideanLin_eq_zero
      (isSymm_gramRemainder M x) fun y ↦ ?_
    have hone : Matrix.toEuclideanLin (1 : Matrix (Fin m) (Fin m) ℝ) y = y := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
    have hsq : ‖Matrix.toEuclideanLin (∑ i : Fin r, x.ofLp i • M i)ᵀ y‖ ^ 2 =
        (‖x‖ ^ 2 * (n : ℝ)) * ‖y‖ ^ 2 := by
      rw [horth x y, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
    rw [norm_sq_toEuclideanLin_transpose, sum_smul_mul_transpose_eq_gramRemainder M x,
      map_add, LinearMap.add_apply, inner_add_left, map_smul, LinearMap.smul_apply, hone,
      real_inner_smul_left, real_inner_self_eq_norm_sq] at hsq
    linarith

/-- Combined orthogonal-multiplication characterization: for $r, m > 0$,
$\Lambda(r, m, n) = \sqrt{n}$ if and only if there exist $m \times n$ sign matrices
$M_1, \dots, M_r$ such that $\|M(x)^T y\|_2 = \sqrt{n} \|x\|_2 \|y\|_2$ for all $x \in \ell_2^r$
and $y \in \ell_2^m$. -/
theorem kszLambda_eq_sqrt_iff_exists_orthogonal_multiplication {r m n : ℕ}
    (hr : 0 < r) (hm : 0 < m) :
    kszLambda r m n = √(n : ℝ) ↔
      ∃ M : Fin r → Matrix (Fin m) (Fin n) ℝ,
        (∀ i, IsSignMatrix (M i)) ∧
          ∀ (x : EuclideanSpace ℝ (Fin r)) (y : EuclideanSpace ℝ (Fin m)),
            ‖Matrix.toEuclideanLin (∑ i : Fin r, x.ofLp i • M i)ᵀ y‖ =
              √(n : ℝ) * ‖x‖ * ‖y‖ :=
  (kszLambda_eq_sqrt_iff_exists_signMatrices hr hm).trans
    (exists_congr fun M ↦ and_congr_right fun _ ↦ slice_relations_iff_orthogonal_multiplication M)

end OrthogonalMultiplication

end Papers.arxiv_2608_08246
