module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Badahmane, Issa Ezzagouri, Xian-Ming
   GU, "A randomized global GMRES method for linear systems with multiple right-hand sides",
   arXiv:2602.14786v3, https://arxiv.org/abs/2602.14786. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Spectral ($2 \to 2$ Operator) Norm and Condition Number Helpers

Defines the true matrix spectral norm `l2OperatorNorm` under isolated `Matrix.Norms.L2Operator`
(strictly separated from `Matrix.Norms.Frobenius`), bridges it to the canonical spectral condition
number `Matrix.l2CondNumber` from `PaperLib.Analysis.Matrix.Perturbation`, and proves
real-to-complex invariance and spectral-to-Frobenius submultiplicativity
$\|Z Y\|_F \le \|Z\|_2 \|Y\|_F$.

## Main definitions

- `Papers.arxiv_2602_14786.l2OperatorNorm`: spectral ($2 \to 2$ operator) norm $\|Z\|_2$.

## Main results

- `Papers.arxiv_2602_14786.l2OperatorNorm_one`: $\|I\|_2 = 1$ on any nonempty finite index type.
- `Papers.arxiv_2602_14786.l2CondNumber_eq_l2OperatorNorm_mul_inv`:
  bridges `Matrix.l2CondNumber` (from `PaperLib.Analysis.Matrix.Perturbation`) to
  `l2OperatorNorm Z * l2OperatorNorm Z⁻¹`.
- `Papers.arxiv_2602_14786.l2OperatorNorm_map_ofReal`: $\|Z_{\mathbb{C}}\|_2 = \|Z\|_2$.
- `Papers.arxiv_2602_14786.frobenius_norm_mul_le_l2OperatorNorm_mul`:
  $\|Z Y\|_F \le \|Z\|_2 \|Y\|_F$.
-/

public section

namespace Papers.arxiv_2602_14786

open scoped InnerProductSpace Matrix

section SpectralNorm

open scoped Matrix.Norms.L2Operator

variable {n m 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [Fintype m] [DecidableEq m]

/-- The spectral ($2 \to 2$ operator) norm $\|Z\|_2$ of a matrix $Z$, defined under
`Matrix.Norms.L2Operator` alone so it is strictly distinct from the Frobenius norm `‖·‖` under
`Matrix.Norms.Frobenius`. -/
@[nolint defsWithUnderscore]
noncomputable def l2OperatorNorm (Z : Matrix n m 𝕜) : ℝ :=
  ‖Z‖

/-- `l2OperatorNorm` agrees with the `Matrix.Norms.L2Operator` norm `‖Z‖`. -/
theorem l2OperatorNorm_eq_opNorm (Z : Matrix n m 𝕜) :
    l2OperatorNorm Z = ‖Z‖ := by rfl

/-- Non-negativity of `l2OperatorNorm`. -/
theorem l2OperatorNorm_nonneg (Z : Matrix n m 𝕜) : 0 ≤ l2OperatorNorm Z :=
  norm_nonneg Z

/-- Operator bound `‖Z.toEuclideanLin x‖ ≤ l2OperatorNorm Z * ‖x‖`. -/
theorem norm_toEuclideanLin_le_l2OperatorNorm (Z : Matrix n m 𝕜) (x : EuclideanSpace 𝕜 m) :
    ‖Z.toEuclideanLin x‖ ≤ l2OperatorNorm Z * ‖x‖ := by
  simpa [l2OperatorNorm_eq_opNorm, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
    Matrix.l2_opNorm_mulVec Z x

/-- On any nonempty index type, the spectral norm of the identity matrix is `1`
(unlike the Frobenius norm, which equals `√(Fintype.card n)`). -/
theorem l2OperatorNorm_one [Nonempty m] :
    l2OperatorNorm (1 : Matrix m m 𝕜) = 1 := by
  rw [l2OperatorNorm_eq_opNorm, Matrix.l2_opNorm_def, LinearEquiv.trans_apply]
  have h1 : (1 : Matrix m m 𝕜).toEuclideanLin.toContinuousLinearMap =
      ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 m) := by
    ext x i
    simp [Matrix.toEuclideanLin]
  rw [h1, ContinuousLinearMap.norm_id]

/-- `Matrix.l2CondNumber` equals `l2OperatorNorm Z * l2OperatorNorm Z⁻¹`. -/
theorem l2CondNumber_eq_l2OperatorNorm_mul_inv (Z : Matrix m m 𝕜) :
    Z.l2CondNumber = l2OperatorNorm Z * l2OperatorNorm Z⁻¹ := by
  rw [Matrix.l2CondNumber_def, l2OperatorNorm_eq_opNorm, l2OperatorNorm_eq_opNorm]

/-- Complexifying a real matrix preserves its spectral ($2 \to 2$ operator) norm. -/
theorem l2OperatorNorm_map_ofReal (Z : Matrix n m ℝ) :
    l2OperatorNorm (Z.map (algebraMap ℝ ℂ)) = l2OperatorNorm Z := by
  rw [l2OperatorNorm_eq_opNorm, l2OperatorNorm_eq_opNorm]
  apply le_antisymm
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Z) fun v ↦ ?_
    let vr : EuclideanSpace ℝ m := WithLp.toLp 2 fun j ↦ (v.ofLp j).re
    let vi : EuclideanSpace ℝ m := WithLp.toLp 2 fun j ↦ (v.ofLp j).im
    have hre : ∀ i : n, ((Z.map (algebraMap ℝ ℂ)).toEuclideanLin v).ofLp i =
        Complex.ofReal ((Z.toEuclideanLin vr).ofLp i) +
          Complex.I * Complex.ofReal ((Z.toEuclideanLin vi).ofLp i) := fun i ↦ by
      apply Complex.ext
      · simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, vr]
      · simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, vi]
    have hnorm_lhs : ‖(Z.map (algebraMap ℝ ℂ)).toEuclideanLin v‖ ^ 2 =
        ‖Z.toEuclideanLin vr‖ ^ 2 + ‖Z.toEuclideanLin vi‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, ← Complex.normSq_eq_norm_sq, hre, Complex.normSq_apply]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Real.norm_eq_abs, sq]
    have hnorm_v : ‖v‖ ^ 2 = ‖vr‖ ^ 2 + ‖vi‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [vr, vi, Real.norm_eq_abs, sq]
    have h1 : ‖Z.toEuclideanLin vr‖ ≤ ‖Z‖ * ‖vr‖ :=
      norm_toEuclideanLin_le_l2OperatorNorm Z vr
    have h2 : ‖Z.toEuclideanLin vi‖ ≤ ‖Z‖ * ‖vi‖ :=
      norm_toEuclideanLin_le_l2OperatorNorm Z vi
    have hsq : ‖(Z.map (algebraMap ℝ ℂ)).toEuclideanLin v‖ ^ 2 ≤ (‖Z‖ * ‖v‖) ^ 2 := by
      rw [hnorm_lhs, mul_pow, hnorm_v, mul_add]
      have h1sq : ‖Z.toEuclideanLin vr‖ ^ 2 ≤ ‖Z‖ ^ 2 * ‖vr‖ ^ 2 := by
        rw [← mul_pow]
        exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr h1
      have h2sq : ‖Z.toEuclideanLin vi‖ ^ 2 ≤ ‖Z‖ ^ 2 * ‖vi‖ ^ 2 := by
        rw [← mul_pow]
        exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr h2
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (Z.map (algebraMap ℝ ℂ))) fun x ↦ ?_
    let xc : EuclideanSpace ℂ m := WithLp.toLp 2 fun j ↦ Complex.ofReal (x.ofLp j)
    have hxc_norm : ‖xc‖ = ‖x‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      simp [EuclideanSpace.norm_sq_eq, xc]
    have hZx_norm : ‖(Z.map (algebraMap ℝ ℂ)).toEuclideanLin xc‖ = ‖Z.toEuclideanLin x‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      simp only [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hentry : ((Z.map (algebraMap ℝ ℂ)).toEuclideanLin xc).ofLp i =
          Complex.ofReal ((Z.toEuclideanLin x).ofLp i) := by
        apply Complex.ext
        · simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, xc]
        · simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, xc]
      rw [hentry, Complex.norm_real]
    have hbound := norm_toEuclideanLin_le_l2OperatorNorm (Z.map (algebraMap ℝ ℂ)) xc
    rw [l2OperatorNorm_eq_opNorm, hZx_norm, hxc_norm] at hbound
    exact hbound

end SpectralNorm

section SpectralFrobenius

open scoped Matrix.Norms.Frobenius

variable {n m s 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [Fintype m] [DecidableEq m] [Fintype s]

private lemma frobenius_norm_sq_eq_sum_norm_sq_entries {a b : Type*} [Fintype a] [Fintype b]
    (X : Matrix a b 𝕜) : ‖X‖ ^ 2 = ∑ i : a, ∑ j : b, ‖X i j‖ ^ 2 := by
  have h : (‖X‖ ^ 2 : ℝ) = RCLike.re (⟪X, X⟫_𝕜) := by
    rw [inner_self_eq_norm_sq]
  rw [h, Matrix.frobenius_inner_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_self_eq_norm_sq]

/-- Spectral-to-Frobenius submultiplicativity: $\|Z Y\|_F^2 \le \|Z\|_2^2 \|Y\|_F^2$. -/
theorem frobenius_norm_sq_mul_le_l2OperatorNorm_sq (Z : Matrix n m 𝕜) (Y : Matrix m s 𝕜) :
    ‖Z * Y‖ ^ 2 ≤ l2OperatorNorm Z ^ 2 * ‖Y‖ ^ 2 := by
  have hZY : ‖Z * Y‖ ^ 2 = ∑ j : s, ‖Z.toEuclideanLin (WithLp.toLp 2 fun i ↦ Y i j)‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_norm_sq_entries, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  have hY : ‖Y‖ ^ 2 = ∑ j : s, ‖(WithLp.toLp 2 fun i ↦ Y i j : EuclideanSpace 𝕜 m)‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_norm_sq_entries, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
  rw [hZY, hY, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (l2OperatorNorm_nonneg Z) (norm_nonneg _))).mpr
    (norm_toEuclideanLin_le_l2OperatorNorm Z _)

/-- Spectral-to-Frobenius submultiplicativity: $\|Z Y\|_F \le \|Z\|_2 \|Y\|_F$. -/
theorem frobenius_norm_mul_le_l2OperatorNorm_mul (Z : Matrix n m 𝕜) (Y : Matrix m s 𝕜) :
    ‖Z * Y‖ ≤ l2OperatorNorm Z * ‖Y‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (l2OperatorNorm_nonneg Z) (norm_nonneg _))).mp ?_
  rw [mul_pow]
  exact frobenius_norm_sq_mul_le_l2OperatorNorm_sq Z Y

end SpectralFrobenius

end Papers.arxiv_2602_14786
