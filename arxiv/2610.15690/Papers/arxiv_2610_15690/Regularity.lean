module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanjie Dong, "Notes on Uniform Policy Score
   Bounds and Lipschitz Continuity for Truncated Gaussian, Product Cauchy, Boltzmann, and
   Softmax Policies", arXiv:2610.15690 (v1), https://arxiv.org/abs/2610.15690v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.NuclearNorm
public import PaperLib.Probability.PopoviciuVariance
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Policy Score Regularity Requirements and Shared Matrix, Calculus, and Variance Infrastructure

This module formalizes Section 1 of Yanjie Dong, *"Notes on Uniform Policy Score Bounds and
Lipschitz Continuity for Truncated Gaussian, Product Cauchy, Boltzmann, and Softmax Policies"*
(`arXiv:2610.15690v1`), together with the shared matrix-norm, Frobenius-gradient, variance-bound,
and derivative-to-Lipschitz infrastructure used across Sections 2–5.

## Main declarations

- **Frobenius inner product and rank-one outer products**: `frobeniusInner` (`_def`, `_apply`,
  `_eq_frobeniusBilin`, `_comm`, bilinearity, single-entry evaluations), `rankOneMatrix` (`_def`,
  `_apply`, algebra rules, `frobeniusInner_rankOneMatrix_left`,
  `frobeniusInner_rankOneMatrix_right`).
- **Rank-one nuclear norm and nuclear–spectral trace duality**: `nuclearNorm_rankOneMatrix`,
  `abs_frobeniusInner_le_opNorm_mul_nuclearNorm`, `isGreatest_abs_frobeniusInner_unitBall`,
  `nuclearNorm_eq_sSup_abs_frobeniusInner`, `nuclearNorm_le_of_forall_abs_frobeniusInner_le`.
- **Row, column, and scalar matrix norm reductions**: `rowVec`, `nuclearNorm_row_eq_norm`,
  `l2_opNorm_row_eq_norm`, `nuclearNorm_row_eq_l2_opNorm`, `colVec`, `nuclearNorm_col_eq_norm`,
  `l2_opNorm_col_eq_norm`, `nuclearNorm_col_eq_l2_opNorm`, `nuclearNorm_fin_one_eq_abs`,
  `l2_opNorm_fin_one_eq_abs`.
- **Frobenius matrix gradient, policy score, and the two regularity requirements**:
  `frobeniusInnerCLM`, `HasFrobeniusGradAt`, `frobeniusGrad`, `HasEuclideanGradAt`, `euclideanGrad`,
  `toEuclideanLinApplyCLM`, `hasFDerivAt_toEuclideanLin_apply`,
  `HasEuclideanGradAt.comp_toEuclideanLin`, `policyScore`, `HasUniformScoreBound`,
  `HasScoreLipschitz`, `SatisfiesScoreRegularity`.
- **Symmetric positive-semidefinite quadratic-form operator-norm bound and scalar variance bounds**:
  `norm_toEuclideanLin_le_of_quadratic_bounds`, `l2_opNorm_le_of_quadratic_bounds`,
  `variance_le_sub_mul_sub_of_mem_Icc`, `sub_mul_sub_le_sq_div_four`,
  `variance_le_sq_div_four_of_mem_Icc`, `scalar_variance_bounds_of_mem_Icc`,
  `sum_variance_le_sub_mul_sub`, `sum_variance_le_sq_div_four`.
- **Global nuclear-to-operator Lipschitz engine from derivative bounds**:
  `nuclearNorm_sub_le_of_hasFDerivAt_le`, `hasScoreLipschitz_of_hasFDerivAt_le`, `paramSegment`,
  `sub_apply_eq_intervalIntegral_paramSegment`, `sub_eq_intervalIntegral_paramSegment`.

## Source correspondence

- Section 1 (`\section{The two regularity requirements}`, lines 31–58) and Section 2 (line 275):
  - Frobenius inner product `\ip{U}{V} = \mathrm{tr}(U^\top V)`: `frobeniusInner`.
  - Policy score `S_W(s, a) := \nabla_W \log \pi_W(a \mid s)`: `policyScore`, `frobeniusGrad`,
    `HasFrobeniusGradAt`.
  - Uniform score bound (`\label{eq:target-bounded}`, Equation (1)): `HasUniformScoreBound`.
  - Global score Lipschitz continuity (`\label{eq:target-lipschitz}`, Equation (2)):
    `HasScoreLipschitz`.
  - Combined regularity pair: `SatisfiesScoreRegularity`.
  - Row, column, and scalar norm reductions (lines 44–46, 275): `nuclearNorm_row_eq_norm`,
    `l2_opNorm_row_eq_norm`, `nuclearNorm_row_eq_l2_opNorm`, `nuclearNorm_col_eq_norm`,
    `l2_opNorm_col_eq_norm`, `nuclearNorm_col_eq_l2_opNorm`, `nuclearNorm_fin_one_eq_abs`,
    `l2_opNorm_fin_one_eq_abs`.
- Section 2 shared tools (lines 178–208, 237–248):
  - Scalar variance inequality (`\label{eq:scalar-variance}`, Equation (12)):
    `variance_le_sub_mul_sub_of_mem_Icc`, `sub_mul_sub_le_sq_div_four`,
    `variance_le_sq_div_four_of_mem_Icc`, `scalar_variance_bounds_of_mem_Icc`,
    `sum_variance_le_sub_mul_sub`, `sum_variance_le_sq_div_four`.
  - Quadratic-form to spectral-norm bound (`\label{eq:covariance}`, Equation (13)):
    `norm_toEuclideanLin_le_of_quadratic_bounds`, `l2_opNorm_le_of_quadratic_bounds`.
  - Rank-one nuclear norm (`\label{eq:rank-one}`, Equation (14)): `rankOneMatrix`,
    `nuclearNorm_rankOneMatrix`.
  - Segment-integral FTC and derivative-to-Lipschitz bound (lines 237–248):
    `nuclearNorm_sub_le_of_hasFDerivAt_le`, `hasScoreLipschitz_of_hasFDerivAt_le`, `paramSegment`,
    `sub_apply_eq_intervalIntegral_paramSegment`, `sub_eq_intervalIntegral_paramSegment`.
- Section 4 shared tools (lines 473–490):
  - Nuclear–spectral trace duality (`\label{eq:dual-norm}`, Equation (28)):
    `abs_frobeniusInner_le_opNorm_mul_nuclearNorm`, `nuclearNorm_eq_sSup_abs_frobeniusInner`,
    `nuclearNorm_le_of_forall_abs_frobeniusInner_le`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Matrix InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2610_15690

/-! ### 1. Frobenius Inner Product and Rank-One Outer Products -/

section FrobeniusInner

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The Frobenius inner product `\langle U, V \rangle_{\mathrm{F}} = \mathrm{tr}(U^\top V)` of two
real matrices `U, V : Matrix ι κ ℝ`. -/
def frobeniusInner (U V : Matrix ι κ ℝ) : ℝ := (Uᵀ * V).trace

/-- Definitional expansion of `frobeniusInner` as `(Uᵀ * V).trace`. -/
theorem frobeniusInner_def (U V : Matrix ι κ ℝ) : frobeniusInner U V = (Uᵀ * V).trace := rfl

/-- Bridge between `frobeniusInner` and `Matrix.frobeniusBilin`. -/
theorem frobeniusInner_eq_frobeniusBilin (U V : Matrix ι κ ℝ) :
    frobeniusInner U V = Matrix.frobeniusBilin ι κ U V :=
  (Matrix.frobeniusBilin_eq_trace_transpose_mul U V).symm

/-- Entrywise double-sum expansion of `frobeniusInner`. -/
theorem frobeniusInner_apply (U V : Matrix ι κ ℝ) :
    frobeniusInner U V = ∑ i : ι, ∑ j : κ, U i j * V i j := by
  rw [frobeniusInner_eq_frobeniusBilin, Matrix.frobeniusBilin_apply]

/-- Symmetry of the Frobenius inner product. -/
theorem frobeniusInner_comm (U V : Matrix ι κ ℝ) : frobeniusInner U V = frobeniusInner V U := by
  simp only [frobeniusInner_apply, mul_comm]

/-- Left additivity of `frobeniusInner`. -/
@[simp] theorem frobeniusInner_add_left (U₁ U₂ V : Matrix ι κ ℝ) :
    frobeniusInner (U₁ + U₂) V = frobeniusInner U₁ V + frobeniusInner U₂ V := by
  rw [frobeniusInner_eq_frobeniusBilin, map_add, LinearMap.add_apply,
    ← frobeniusInner_eq_frobeniusBilin, ← frobeniusInner_eq_frobeniusBilin]

/-- Right additivity of `frobeniusInner`. -/
@[simp] theorem frobeniusInner_add_right (U V₁ V₂ : Matrix ι κ ℝ) :
    frobeniusInner U (V₁ + V₂) = frobeniusInner U V₁ + frobeniusInner U V₂ := by
  rw [frobeniusInner_eq_frobeniusBilin, map_add,
    ← frobeniusInner_eq_frobeniusBilin, ← frobeniusInner_eq_frobeniusBilin]

/-- Left scalar linearity of `frobeniusInner`. -/
@[simp] theorem frobeniusInner_smul_left (c : ℝ) (U V : Matrix ι κ ℝ) :
    frobeniusInner (c • U) V = c * frobeniusInner U V := by
  rw [frobeniusInner_eq_frobeniusBilin, map_smul, LinearMap.smul_apply, smul_eq_mul,
    ← frobeniusInner_eq_frobeniusBilin]

/-- Right scalar linearity of `frobeniusInner`. -/
@[simp] theorem frobeniusInner_smul_right (c : ℝ) (U V : Matrix ι κ ℝ) :
    frobeniusInner U (c • V) = c * frobeniusInner U V := by
  rw [frobeniusInner_eq_frobeniusBilin, map_smul, smul_eq_mul, ← frobeniusInner_eq_frobeniusBilin]

/-- Left negation rule for `frobeniusInner`. -/
@[simp] theorem frobeniusInner_neg_left (U V : Matrix ι κ ℝ) :
    frobeniusInner (-U) V = -frobeniusInner U V := by
  rw [frobeniusInner_eq_frobeniusBilin, map_neg, LinearMap.neg_apply,
    ← frobeniusInner_eq_frobeniusBilin]

/-- Right negation rule for `frobeniusInner`. -/
@[simp] theorem frobeniusInner_neg_right (U V : Matrix ι κ ℝ) :
    frobeniusInner U (-V) = -frobeniusInner U V := by
  rw [frobeniusInner_eq_frobeniusBilin, map_neg, ← frobeniusInner_eq_frobeniusBilin]

/-- Left subtraction rule for `frobeniusInner`. -/
@[simp] theorem frobeniusInner_sub_left (U₁ U₂ V : Matrix ι κ ℝ) :
    frobeniusInner (U₁ - U₂) V = frobeniusInner U₁ V - frobeniusInner U₂ V := by
  rw [sub_eq_add_neg, frobeniusInner_add_left, frobeniusInner_neg_left, sub_eq_add_neg]

/-- Right subtraction rule for `frobeniusInner`. -/
@[simp] theorem frobeniusInner_sub_right (U V₁ V₂ : Matrix ι κ ℝ) :
    frobeniusInner U (V₁ - V₂) = frobeniusInner U V₁ - frobeniusInner U V₂ := by
  rw [sub_eq_add_neg, frobeniusInner_add_right, frobeniusInner_neg_right, sub_eq_add_neg]

/-- Left zero rule for `frobeniusInner`. -/
@[simp, grind =] theorem frobeniusInner_zero_left (V : Matrix ι κ ℝ) : frobeniusInner 0 V = 0 := by
  rw [frobeniusInner_eq_frobeniusBilin, map_zero, LinearMap.zero_apply]

/-- Right zero rule for `frobeniusInner`. -/
@[simp, grind =] theorem frobeniusInner_zero_right (U : Matrix ι κ ℝ) : frobeniusInner U 0 = 0 := by
  rw [frobeniusInner_eq_frobeniusBilin, map_zero]

/-- Frobenius inner product with a single-entry matrix `Matrix.single i j c` on the left. -/
@[simp, grind =] theorem frobeniusInner_single_left [DecidableEq ι] [DecidableEq κ]
    (i : ι) (j : κ) (c : ℝ) (V : Matrix ι κ ℝ) :
    frobeniusInner (Matrix.single i j c) V = c * V i j := by
  rw [frobeniusInner_apply, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [Matrix.single]
    · intro j' _ hj'; simp [Matrix.single, hj'.symm]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  · intro i' _ hi'
    exact Finset.sum_eq_zero fun j' _ ↦ by simp [Matrix.single, hi'.symm]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Frobenius inner product with a single-entry matrix `Matrix.single i j c` on the right. -/
@[simp, grind =] theorem frobeniusInner_single_right [DecidableEq ι] [DecidableEq κ]
    (U : Matrix ι κ ℝ) (i : ι) (j : κ) (c : ℝ) :
    frobeniusInner U (Matrix.single i j c) = U i j * c := by
  rw [frobeniusInner_comm, frobeniusInner_single_left, mul_comm]

end FrobeniusInner

section RankOneMatrix

/-- The rank-one outer product matrix `u v^\top : Matrix ι κ ℝ` of two Euclidean vectors
`u : EuclideanSpace ℝ ι` and `v : EuclideanSpace ℝ κ`. -/
def rankOneMatrix {ι κ : Type*} (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ) :
    Matrix ι κ ℝ :=
  Matrix.vecMulVec u.ofLp v.ofLp

/-- Definitional expansion of `rankOneMatrix` as `Matrix.vecMulVec u.ofLp v.ofLp`. -/
theorem rankOneMatrix_def {ι κ : Type*} (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ) :
    rankOneMatrix u v = Matrix.vecMulVec u.ofLp v.ofLp := rfl

/-- Entrywise formula for `rankOneMatrix u v`. -/
@[simp, grind =] theorem rankOneMatrix_apply {ι κ : Type*}
    (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ) (i : ι) (j : κ) :
    rankOneMatrix u v i j = u i * v j := rfl

/-- Left zero rule for `rankOneMatrix`. -/
@[simp, grind =] theorem rankOneMatrix_zero_left {ι κ : Type*} (v : EuclideanSpace ℝ κ) :
    rankOneMatrix (0 : EuclideanSpace ℝ ι) v = 0 := by ext i j; simp

/-- Right zero rule for `rankOneMatrix`. -/
@[simp, grind =] theorem rankOneMatrix_zero_right {ι κ : Type*} (u : EuclideanSpace ℝ ι) :
    rankOneMatrix u (0 : EuclideanSpace ℝ κ) = 0 := by ext i j; simp

/-- Left negation rule for `rankOneMatrix`. -/
@[simp] theorem rankOneMatrix_neg_left {ι κ : Type*}
    (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ) :
    rankOneMatrix (-u) v = -rankOneMatrix u v := by ext i j; simp

/-- Right negation rule for `rankOneMatrix`. -/
@[simp] theorem rankOneMatrix_neg_right {ι κ : Type*}
    (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ) :
    rankOneMatrix u (-v) = -rankOneMatrix u v := by ext i j; simp

/-- Left scalar multiplication rule for `rankOneMatrix`. -/
@[simp] theorem rankOneMatrix_smul_left {ι κ : Type*} (c : ℝ)
    (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ) :
    rankOneMatrix (c • u) v = c • rankOneMatrix u v := by ext i j; simp [mul_assoc]

/-- Right scalar multiplication rule for `rankOneMatrix`. -/
@[simp] theorem rankOneMatrix_smul_right {ι κ : Type*} (c : ℝ)
    (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ) :
    rankOneMatrix u (c • v) = c • rankOneMatrix u v := by ext i j; simp [mul_left_comm]

/-- Left addition rule for `rankOneMatrix`. -/
theorem rankOneMatrix_add_left {ι κ : Type*}
    (u₁ u₂ : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ) :
    rankOneMatrix (u₁ + u₂) v = rankOneMatrix u₁ v + rankOneMatrix u₂ v := by
  ext i j; simp [add_mul]

/-- Left subtraction rule for `rankOneMatrix`. -/
theorem rankOneMatrix_sub_left {ι κ : Type*}
    (u₁ u₂ : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ) :
    rankOneMatrix (u₁ - u₂) v = rankOneMatrix u₁ v - rankOneMatrix u₂ v := by
  ext i j; simp [sub_mul]

/-- Pairing a rank-one matrix `u v^\top` on the left with `U` in the Frobenius inner product gives
the Euclidean inner product `\langle u, U v \rangle`. -/
theorem frobeniusInner_rankOneMatrix_left {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ) (U : Matrix ι κ ℝ) :
    frobeniusInner (rankOneMatrix u v) U = ⟪u, U.toEuclideanLin v⟫_ℝ := by
  simp only [frobeniusInner_apply, rankOneMatrix_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Pairing `U` with a rank-one matrix `u v^\top` on the right in the Frobenius inner product gives
`\langle u, U v \rangle`. -/
theorem frobeniusInner_rankOneMatrix_right {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (U : Matrix ι κ ℝ) (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ) :
    frobeniusInner U (rankOneMatrix u v) = ⟪u, U.toEuclideanLin v⟫_ℝ := by
  rw [frobeniusInner_comm, frobeniusInner_rankOneMatrix_left]

end RankOneMatrix

/-! ### 2. Rank-One Nuclear Norm and Nuclear–Spectral Trace Duality -/

section NuclearDuality

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Exact nuclear norm of a rank-one outer product:
`\lVert u v^\top \rVert_* = \lVert u \rVert_2 \lVert v \rVert_2`. -/
theorem nuclearNorm_rankOneMatrix (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ) :
    (rankOneMatrix u v).nuclearNorm = ‖u‖ * ‖v‖ := by
  simpa only [rankOneMatrix_def, WithLp.toLp_ofLp] using
    Matrix.nuclearNorm_vecMulVec u.ofLp v.ofLp

/-- **Nuclear–spectral trace duality inequality**:
`|\langle V, X \rangle_{\mathrm{F}}| \le \lVert V \rVert_{\mathrm{op}} \lVert X \rVert_*`. -/
theorem abs_frobeniusInner_le_opNorm_mul_nuclearNorm (V X : Matrix ι κ ℝ) :
    |frobeniusInner V X| ≤ ‖V‖ * X.nuclearNorm :=
  Matrix.abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm V X

/-- The nuclear norm of `X` is the maximum of `|\langle V, X \rangle_{\mathrm{F}}|` over the
spectral-norm unit ball `\{V \mid \lVert V \rVert_{\mathrm{op}} \le 1\}`. -/
theorem isGreatest_abs_frobeniusInner_unitBall (X : Matrix ι κ ℝ) :
    IsGreatest {t : ℝ | ∃ V : Matrix ι κ ℝ, ‖V‖ ≤ 1 ∧ t = |frobeniusInner V X|}
      X.nuclearNorm := by
  refine ⟨?_, fun t ⟨V, hV, ht⟩ ↦ ht ▸ ?_⟩
  · obtain ⟨V, hV, htr⟩ := Matrix.exists_polar_factor_trace_eq X
    exact ⟨V, hV, by rw [frobeniusInner_def, htr, abs_of_nonneg (Matrix.nuclearNorm_nonneg X)]⟩
  · exact (abs_frobeniusInner_le_opNorm_mul_nuclearNorm V X).trans
      (mul_le_of_le_one_left (Matrix.nuclearNorm_nonneg X) hV)

/-- **Variational nuclear–spectral duality identity**:
`\lVert X \rVert_* = \sup_{\lVert V \rVert_{\mathrm{op}} \le 1}
|\langle V, X \rangle_{\mathrm{F}}|`. -/
theorem nuclearNorm_eq_sSup_abs_frobeniusInner (X : Matrix ι κ ℝ) :
    X.nuclearNorm = sSup {t : ℝ | ∃ V : Matrix ι κ ℝ, ‖V‖ ≤ 1 ∧ t = |frobeniusInner V X|} :=
  (isGreatest_abs_frobeniusInner_unitBall X).csSup_eq.symm

/-- Dual upper-bound criterion for the nuclear norm: if
`|\langle V, X \rangle_{\mathrm{F}}| \le C \lVert V \rVert_{\mathrm{op}}` for every matrix `V` with
`0 ≤ C`, then `\lVert X \rVert_* \le C`. -/
theorem nuclearNorm_le_of_forall_abs_frobeniusInner_le {X : Matrix ι κ ℝ} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ V : Matrix ι κ ℝ, |frobeniusInner V X| ≤ C * ‖V‖) :
    X.nuclearNorm ≤ C := by
  obtain ⟨V, hV, htr⟩ := Matrix.exists_polar_factor_trace_eq X
  calc
    X.nuclearNorm = |frobeniusInner V X| := by
      rw [frobeniusInner_def, htr, abs_of_nonneg (Matrix.nuclearNorm_nonneg X)]
    _ ≤ C * ‖V‖ := h V
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left hV hC
    _ = C := mul_one C

end NuclearDuality

/-! ### 3. Row, Column, and Scalar Matrix Norm Reductions -/

section RowColScalarNorms

private lemma norm_unit_fin_one : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]; simp
  nlinarith [norm_nonneg (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))]

/-- The Euclidean vector in `EuclideanSpace ℝ κ` extracted from a `1 × κ` row matrix
`W : Matrix (Fin 1) κ ℝ`. -/
def rowVec {κ : Type*} (W : Matrix (Fin 1) κ ℝ) : EuclideanSpace ℝ κ :=
  WithLp.toLp 2 (fun j ↦ W 0 j)

/-- Definitional expansion of `rowVec`. -/
theorem rowVec_def {κ : Type*} (W : Matrix (Fin 1) κ ℝ) :
    rowVec W = WithLp.toLp 2 (fun j ↦ W 0 j) := rfl

/-- Coordinate evaluation of `rowVec`. -/
@[simp, grind =] theorem rowVec_apply {κ : Type*} (W : Matrix (Fin 1) κ ℝ) (j : κ) :
    rowVec W j = W 0 j := rfl

private lemma eq_rankOneMatrix_rowVec {κ : Type*} (W : Matrix (Fin 1) κ ℝ) :
    W = rankOneMatrix (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) (rowVec W) := by
  ext i j; rw [Fin.eq_zero i]; simp [rankOneMatrix_apply]

/-- For a row matrix `W : Matrix (Fin 1) κ ℝ`, its nuclear norm equals the Euclidean norm of its
row vector `rowVec W`. -/
theorem nuclearNorm_row_eq_norm {κ : Type*} [Fintype κ] [DecidableEq κ]
    (W : Matrix (Fin 1) κ ℝ) : W.nuclearNorm = ‖rowVec W‖ := by
  conv_lhs => rw [eq_rankOneMatrix_rowVec W]
  rw [nuclearNorm_rankOneMatrix, norm_unit_fin_one, one_mul]

/-- For a row matrix `W : Matrix (Fin 1) κ ℝ`, its spectral (operator) norm equals the Euclidean
norm of its row vector `rowVec W`. -/
theorem l2_opNorm_row_eq_norm {κ : Type*} [Fintype κ] [DecidableEq κ]
    (W : Matrix (Fin 1) κ ℝ) : ‖W‖ = ‖rowVec W‖ := by
  refine le_antisymm ((Matrix.l2_opNorm_le_nuclearNorm W).trans_eq (nuclearNorm_row_eq_norm W)) ?_
  by_cases hzero : ‖rowVec W‖ = 0
  · rw [hzero]; exact norm_nonneg W
  · have h_app : W.toEuclideanLin (rowVec W) =
        (‖rowVec W‖ ^ 2) • WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) := by
      ext i
      rw [Fin.eq_zero i, ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, rowVec, PiLp.smul_apply,
        smul_eq_mul, mul_one, RCLike.inner_apply, conj_trivial]
    have h_le : ‖W.toEuclideanLin (rowVec W)‖ ≤ ‖W‖ * ‖rowVec W‖ :=
      ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) W).le_opNorm (rowVec W)
    rw [h_app, norm_smul, Real.norm_eq_abs, abs_sq, norm_unit_fin_one, mul_one, sq] at h_le
    exact le_of_mul_le_mul_right h_le (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero))

/-- For a row matrix `W : Matrix (Fin 1) κ ℝ`, its nuclear norm and spectral norm coincide. -/
theorem nuclearNorm_row_eq_l2_opNorm {κ : Type*} [Fintype κ] [DecidableEq κ]
    (W : Matrix (Fin 1) κ ℝ) : W.nuclearNorm = ‖W‖ := by
  rw [nuclearNorm_row_eq_norm, l2_opNorm_row_eq_norm]

/-- The Euclidean vector in `EuclideanSpace ℝ ι` extracted from an `ι × 1` column matrix
`W : Matrix ι (Fin 1) ℝ`. -/
def colVec {ι : Type*} (W : Matrix ι (Fin 1) ℝ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ W i 0)

/-- Definitional expansion of `colVec`. -/
theorem colVec_def {ι : Type*} (W : Matrix ι (Fin 1) ℝ) :
    colVec W = WithLp.toLp 2 (fun i ↦ W i 0) := rfl

/-- Coordinate evaluation of `colVec`. -/
@[simp, grind =] theorem colVec_apply {ι : Type*} (W : Matrix ι (Fin 1) ℝ) (i : ι) :
    colVec W i = W i 0 := rfl

private lemma eq_rankOneMatrix_colVec {ι : Type*} (W : Matrix ι (Fin 1) ℝ) :
    W = rankOneMatrix (colVec W) (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) := by
  ext i j; rw [Fin.eq_zero j]; simp [rankOneMatrix_apply]

/-- For a column matrix `W : Matrix ι (Fin 1) ℝ`, its nuclear norm equals the Euclidean norm of its
column vector `colVec W`. -/
theorem nuclearNorm_col_eq_norm {ι : Type*} [Fintype ι] (W : Matrix ι (Fin 1) ℝ) :
    W.nuclearNorm = ‖colVec W‖ := by
  conv_lhs => rw [eq_rankOneMatrix_colVec W]
  rw [nuclearNorm_rankOneMatrix, norm_unit_fin_one, mul_one]

/-- For a column matrix `W : Matrix ι (Fin 1) ℝ`, its spectral (operator) norm equals the Euclidean
norm of its column vector `colVec W`. -/
theorem l2_opNorm_col_eq_norm {ι : Type*} [Fintype ι] (W : Matrix ι (Fin 1) ℝ) :
    ‖W‖ = ‖colVec W‖ := by
  refine le_antisymm ((Matrix.l2_opNorm_le_nuclearNorm W).trans_eq (nuclearNorm_col_eq_norm W)) ?_
  let e : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  have h_app : W.toEuclideanLin e = colVec W := by
    ext i
    simp [e, colVec, Matrix.toEuclideanLin, Matrix.toLpLin_toLp, Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct]
  have h_le : ‖W.toEuclideanLin e‖ ≤ ‖W‖ * ‖e‖ :=
    ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) W).le_opNorm e
  rwa [h_app, norm_unit_fin_one, mul_one] at h_le

/-- For a column matrix `W : Matrix ι (Fin 1) ℝ`, its nuclear norm and spectral norm coincide. -/
theorem nuclearNorm_col_eq_l2_opNorm {ι : Type*} [Fintype ι] (W : Matrix ι (Fin 1) ℝ) :
    W.nuclearNorm = ‖W‖ := by
  rw [nuclearNorm_col_eq_norm, l2_opNorm_col_eq_norm]

private lemma norm_euclideanSpace_fin_one (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  have hsq : ‖v‖ ^ 2 = |v 0| ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]; simp [sq]
  exact (sq_eq_sq₀ (norm_nonneg v) (abs_nonneg (v 0))).mp hsq

/-- For a `1 × 1` scalar matrix `W : Matrix (Fin 1) (Fin 1) ℝ`, its nuclear norm equals `|W 0 0|`.
-/
theorem nuclearNorm_fin_one_eq_abs (W : Matrix (Fin 1) (Fin 1) ℝ) : W.nuclearNorm = |W 0 0| := by
  rw [nuclearNorm_row_eq_norm, norm_euclideanSpace_fin_one, rowVec_apply]

/-- For a `1 × 1` scalar matrix `W : Matrix (Fin 1) (Fin 1) ℝ`, its spectral norm equals `|W 0 0|`.
-/
theorem l2_opNorm_fin_one_eq_abs (W : Matrix (Fin 1) (Fin 1) ℝ) : ‖W‖ = |W 0 0| := by
  rw [l2_opNorm_row_eq_norm, norm_euclideanSpace_fin_one, rowVec_apply]

end RowColScalarNorms

/-! ### 4. Frobenius Matrix Gradient, Policy Score, and Regularity Requirements -/

section FrobeniusGradientAndScore

variable {ι κ : Type*}

/-- The continuous linear functional `U ↦ \langle G, U \rangle_{\mathrm{F}}` on `Matrix ι κ ℝ`
representing the Frobenius inner product with `G`. -/
noncomputable def frobeniusInnerCLM [Fintype ι] [Fintype κ] (G : Matrix ι κ ℝ) :
    Matrix ι κ ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (Matrix.frobeniusBilin ι κ G)

/-- Definitional expansion of `frobeniusInnerCLM`. -/
theorem frobeniusInnerCLM_def [Fintype ι] [Fintype κ] (G : Matrix ι κ ℝ) :
    frobeniusInnerCLM G = LinearMap.toContinuousLinearMap (Matrix.frobeniusBilin ι κ G) := rfl

/-- Evaluation of `frobeniusInnerCLM G` at `U`. -/
@[simp, grind =] theorem frobeniusInnerCLM_apply [Fintype ι] [Fintype κ] (G U : Matrix ι κ ℝ) :
    frobeniusInnerCLM G U = frobeniusInner G U :=
  (frobeniusInner_eq_frobeniusBilin G U).symm

/-- Additivity of `frobeniusInnerCLM`. -/
@[simp] theorem frobeniusInnerCLM_add [Fintype ι] [Fintype κ] (G₁ G₂ : Matrix ι κ ℝ) :
    frobeniusInnerCLM (G₁ + G₂) = frobeniusInnerCLM G₁ + frobeniusInnerCLM G₂ := by
  ext U; simp only [add_apply, frobeniusInnerCLM_apply, frobeniusInner_add_left]

/-- Subtraction rule for `frobeniusInnerCLM`. -/
@[simp] theorem frobeniusInnerCLM_sub [Fintype ι] [Fintype κ] (G₁ G₂ : Matrix ι κ ℝ) :
    frobeniusInnerCLM (G₁ - G₂) = frobeniusInnerCLM G₁ - frobeniusInnerCLM G₂ := by
  ext U; simp only [sub_apply, frobeniusInnerCLM_apply, frobeniusInner_sub_left]

/-- Negation rule for `frobeniusInnerCLM`. -/
@[simp] theorem frobeniusInnerCLM_neg [Fintype ι] [Fintype κ] (G : Matrix ι κ ℝ) :
    frobeniusInnerCLM (-G) = -frobeniusInnerCLM G := by
  ext U; simp only [neg_apply, frobeniusInnerCLM_apply, frobeniusInner_neg_left]

/-- Scalar multiplication rule for `frobeniusInnerCLM`. -/
@[simp] theorem frobeniusInnerCLM_smul [Fintype ι] [Fintype κ] (c : ℝ) (G : Matrix ι κ ℝ) :
    frobeniusInnerCLM (c • G) = c • frobeniusInnerCLM G := by
  ext U; simp only [smul_apply, frobeniusInnerCLM_apply, frobeniusInner_smul_left, smul_eq_mul]

/-- Zero rule for `frobeniusInnerCLM`. -/
@[simp] theorem frobeniusInnerCLM_zero [Fintype ι] [Fintype κ] :
    frobeniusInnerCLM (0 : Matrix ι κ ℝ) = 0 := by
  ext U; simp only [zero_apply, frobeniusInnerCLM_apply, frobeniusInner_zero_left]

/-- A scalar function `f : Matrix ι κ ℝ → ℝ` has Frobenius matrix gradient `G` at `W` if its
Fréchet derivative at `W` is the linear functional `U ↦ \langle G, U \rangle_{\mathrm{F}}`. -/
def HasFrobeniusGradAt [Fintype ι] [Fintype κ]
    (f : Matrix ι κ ℝ → ℝ) (G : Matrix ι κ ℝ) (W : Matrix ι κ ℝ) : Prop :=
  HasFDerivAt f (frobeniusInnerCLM G) W

/-- Definitional expansion of `HasFrobeniusGradAt`. -/
theorem hasFrobeniusGradAt_def [Fintype ι] [Fintype κ]
    (f : Matrix ι κ ℝ → ℝ) (G W : Matrix ι κ ℝ) :
    HasFrobeniusGradAt f G W = HasFDerivAt f (frobeniusInnerCLM G) W := rfl

/-- Characterization of `HasFrobeniusGradAt` via `HasFDerivAt`. -/
@[simp, grind =] theorem hasFrobeniusGradAt_iff [Fintype ι] [Fintype κ]
    (f : Matrix ι κ ℝ → ℝ) (G W : Matrix ι κ ℝ) :
    HasFrobeniusGradAt f G W ↔ HasFDerivAt f (frobeniusInnerCLM G) W := Iff.rfl

/-- The Frobenius matrix gradient `\nabla_W f(W)` of `f : Matrix ι κ ℝ → ℝ` at `W`, extracted by
evaluating `fderiv ℝ f W` along the standard matrix basis elements `Matrix.single i j 1`. -/
noncomputable def frobeniusGrad [DecidableEq ι] [DecidableEq κ]
    (f : Matrix ι κ ℝ → ℝ) (W : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ f W (Matrix.single i j 1)

/-- Definitional expansion of `frobeniusGrad`. -/
theorem frobeniusGrad_def [DecidableEq ι] [DecidableEq κ]
    (f : Matrix ι κ ℝ → ℝ) (W : Matrix ι κ ℝ) :
    frobeniusGrad f W = Matrix.of fun i j ↦ fderiv ℝ f W (Matrix.single i j 1) := rfl

/-- Entrywise evaluation of `frobeniusGrad`. -/
@[simp, grind =] theorem frobeniusGrad_apply [DecidableEq ι] [DecidableEq κ]
    (f : Matrix ι κ ℝ → ℝ) (W : Matrix ι κ ℝ) (i : ι) (j : κ) :
    frobeniusGrad f W i j = fderiv ℝ f W (Matrix.single i j 1) := rfl

/-- If `HasFrobeniusGradAt f G W`, then `fderiv ℝ f W U = frobeniusInner G U`. -/
theorem HasFrobeniusGradAt.fderiv_apply [Fintype ι] [Fintype κ]
    {f : Matrix ι κ ℝ → ℝ} {G W : Matrix ι κ ℝ}
    (h : HasFrobeniusGradAt f G W) (U : Matrix ι κ ℝ) :
    fderiv ℝ f W U = frobeniusInner G U := by
  rw [HasFDerivAt.fderiv h, frobeniusInnerCLM_apply]

/-- If `HasFrobeniusGradAt f G W`, then `frobeniusGrad f W = G`. -/
theorem HasFrobeniusGradAt.frobeniusGrad_eq [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {f : Matrix ι κ ℝ → ℝ} {G W : Matrix ι κ ℝ} (h : HasFrobeniusGradAt f G W) :
    frobeniusGrad f W = G := by
  ext i j; rw [frobeniusGrad_apply, h.fderiv_apply, frobeniusInner_single_right, mul_one]

/-- Frobenius gradient of a constant function is `0`. -/
theorem hasFrobeniusGradAt_const [Fintype ι] [Fintype κ] (c : ℝ) (W : Matrix ι κ ℝ) :
    HasFrobeniusGradAt (fun _ : Matrix ι κ ℝ ↦ c) 0 W := by
  rw [hasFrobeniusGradAt_iff, frobeniusInnerCLM_zero]; exact hasFDerivAt_const c W

/-- Sum rule for `HasFrobeniusGradAt`. -/
theorem HasFrobeniusGradAt.add [Fintype ι] [Fintype κ]
    {f₁ f₂ : Matrix ι κ ℝ → ℝ} {G₁ G₂ W : Matrix ι κ ℝ}
    (h₁ : HasFrobeniusGradAt f₁ G₁ W) (h₂ : HasFrobeniusGradAt f₂ G₂ W) :
    HasFrobeniusGradAt (fun W' ↦ f₁ W' + f₂ W') (G₁ + G₂) W := by
  classical rw [hasFrobeniusGradAt_iff, frobeniusInnerCLM_add]; exact HasFDerivAt.add h₁ h₂

/-- Difference rule for `HasFrobeniusGradAt`. -/
theorem HasFrobeniusGradAt.sub [Fintype ι] [Fintype κ]
    {f₁ f₂ : Matrix ι κ ℝ → ℝ} {G₁ G₂ W : Matrix ι κ ℝ}
    (h₁ : HasFrobeniusGradAt f₁ G₁ W) (h₂ : HasFrobeniusGradAt f₂ G₂ W) :
    HasFrobeniusGradAt (fun W' ↦ f₁ W' - f₂ W') (G₁ - G₂) W := by
  classical rw [hasFrobeniusGradAt_iff, frobeniusInnerCLM_sub]; exact HasFDerivAt.sub h₁ h₂

/-- Negation rule for `HasFrobeniusGradAt`. -/
theorem HasFrobeniusGradAt.neg [Fintype ι] [Fintype κ]
    {f : Matrix ι κ ℝ → ℝ} {G W : Matrix ι κ ℝ} (h : HasFrobeniusGradAt f G W) :
    HasFrobeniusGradAt (fun W' ↦ -f W') (-G) W := by
  classical rw [hasFrobeniusGradAt_iff, frobeniusInnerCLM_neg]; exact HasFDerivAt.neg h

/-- Scalar multiple rule for `HasFrobeniusGradAt`. -/
theorem HasFrobeniusGradAt.const_smul [Fintype ι] [Fintype κ]
    {f : Matrix ι κ ℝ → ℝ} {G W : Matrix ι κ ℝ} (c : ℝ) (h : HasFrobeniusGradAt f G W) :
    HasFrobeniusGradAt (fun W' ↦ c * f W') (c • G) W := by
  classical rw [hasFrobeniusGradAt_iff, frobeniusInnerCLM_smul]; exact HasFDerivAt.const_smul h c

/-- Division by a constant rule for `HasFrobeniusGradAt`. -/
theorem HasFrobeniusGradAt.div_const [Fintype ι] [Fintype κ]
    {f : Matrix ι κ ℝ → ℝ} {G W : Matrix ι κ ℝ} (h : HasFrobeniusGradAt f G W) (c : ℝ) :
    HasFrobeniusGradAt (fun W' ↦ f W' / c) (c⁻¹ • G) W := by
  simpa only [div_eq_inv_mul] using h.const_smul c⁻¹

/-- Logarithmic chain rule for `HasFrobeniusGradAt`: if `f` has Frobenius gradient `G` at `W` and
`f W ≠ 0`, then `W' ↦ Real.log (f W')` has Frobenius gradient `(f W)⁻¹ • G` at `W`. -/
theorem HasFrobeniusGradAt.log [Fintype ι] [Fintype κ]
    {f : Matrix ι κ ℝ → ℝ} {G W : Matrix ι κ ℝ} (h : HasFrobeniusGradAt f G W) (hf : f W ≠ 0) :
    HasFrobeniusGradAt (fun W' ↦ Real.log (f W')) ((f W)⁻¹ • G) W := by
  classical
  rw [hasFrobeniusGradAt_iff, frobeniusInnerCLM_smul]
  exact (Real.hasStrictDerivAt_log hf).hasDerivAt.comp_hasFDerivAt W h

/-- The linear functional `W' ↦ \langle W', F \rangle_{\mathrm{F}}` has Frobenius gradient `F` at
every matrix `W`. -/
theorem hasFrobeniusGradAt_frobeniusInner_const [Fintype ι] [Fintype κ] (F W : Matrix ι κ ℝ) :
    HasFrobeniusGradAt (fun W' : Matrix ι κ ℝ ↦ frobeniusInner W' F) F W := by
  have heq : (fun W' : Matrix ι κ ℝ ↦ frobeniusInner W' F) = frobeniusInnerCLM F := by
    ext W'; rw [frobeniusInnerCLM_apply, frobeniusInner_comm]
  rw [hasFrobeniusGradAt_iff, heq]; exact (frobeniusInnerCLM F).hasFDerivAt

/-- A scalar function `g : EuclideanSpace ℝ ι → ℝ` has Euclidean gradient `v` at `μ` if its Fréchet
derivative at `μ` is `innerSL ℝ v`. -/
def HasEuclideanGradAt [Fintype ι]
    (g : EuclideanSpace ℝ ι → ℝ) (v : EuclideanSpace ℝ ι) (μ : EuclideanSpace ℝ ι) : Prop :=
  HasFDerivAt g (innerSL ℝ v) μ

/-- Definitional expansion of `HasEuclideanGradAt`. -/
theorem hasEuclideanGradAt_def [Fintype ι]
    (g : EuclideanSpace ℝ ι → ℝ) (v μ : EuclideanSpace ℝ ι) :
    HasEuclideanGradAt g v μ = HasFDerivAt g (innerSL ℝ v) μ := rfl

/-- Characterization of `HasEuclideanGradAt` via `HasFDerivAt`. -/
@[simp, grind =] theorem hasEuclideanGradAt_iff [Fintype ι]
    (g : EuclideanSpace ℝ ι → ℝ) (v μ : EuclideanSpace ℝ ι) :
    HasEuclideanGradAt g v μ ↔ HasFDerivAt g (innerSL ℝ v) μ := Iff.rfl

/-- The Euclidean gradient `\nabla_\mu g(\mu)` of `g : EuclideanSpace ℝ ι → ℝ` at `μ`. -/
noncomputable def euclideanGrad [DecidableEq ι]
    (g : EuclideanSpace ℝ ι → ℝ) (μ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ fderiv ℝ g μ (EuclideanSpace.single i 1))

/-- Definitional expansion of `euclideanGrad`. -/
theorem euclideanGrad_def [DecidableEq ι]
    (g : EuclideanSpace ℝ ι → ℝ) (μ : EuclideanSpace ℝ ι) :
    euclideanGrad g μ = WithLp.toLp 2 (fun i ↦ fderiv ℝ g μ (EuclideanSpace.single i 1)) := rfl

/-- Coordinate evaluation of `euclideanGrad`. -/
@[simp, grind =] theorem euclideanGrad_apply [DecidableEq ι]
    (g : EuclideanSpace ℝ ι → ℝ) (μ : EuclideanSpace ℝ ι) (i : ι) :
    euclideanGrad g μ i = fderiv ℝ g μ (EuclideanSpace.single i 1) := rfl

/-- If `HasEuclideanGradAt g v μ`, then `fderiv ℝ g μ h = ⟪v, h⟫_ℝ`. -/
theorem HasEuclideanGradAt.fderiv_apply [Fintype ι]
    {g : EuclideanSpace ℝ ι → ℝ} {v μ : EuclideanSpace ℝ ι}
    (h : HasEuclideanGradAt g v μ) (x : EuclideanSpace ℝ ι) :
    fderiv ℝ g μ x = ⟪v, x⟫_ℝ := by
  rw [HasFDerivAt.fderiv h, innerSL_apply_apply]

/-- If `HasEuclideanGradAt g v μ`, then `euclideanGrad g μ = v`. -/
theorem HasEuclideanGradAt.euclideanGrad_eq [Fintype ι] [DecidableEq ι]
    {g : EuclideanSpace ℝ ι → ℝ} {v μ : EuclideanSpace ℝ ι} (h : HasEuclideanGradAt g v μ) :
    euclideanGrad g μ = v := by
  ext i; rw [euclideanGrad_apply, h.fderiv_apply, PiLp.inner_apply]; simp

/-- Sum rule for `HasEuclideanGradAt`. -/
theorem HasEuclideanGradAt.add [Fintype ι]
    {g₁ g₂ : EuclideanSpace ℝ ι → ℝ} {v₁ v₂ μ : EuclideanSpace ℝ ι}
    (h₁ : HasEuclideanGradAt g₁ v₁ μ) (h₂ : HasEuclideanGradAt g₂ v₂ μ) :
    HasEuclideanGradAt (fun x ↦ g₁ x + g₂ x) (v₁ + v₂) μ := by
  rw [hasEuclideanGradAt_iff, map_add]; exact HasFDerivAt.add h₁ h₂

/-- Difference rule for `HasEuclideanGradAt`. -/
theorem HasEuclideanGradAt.sub [Fintype ι]
    {g₁ g₂ : EuclideanSpace ℝ ι → ℝ} {v₁ v₂ μ : EuclideanSpace ℝ ι}
    (h₁ : HasEuclideanGradAt g₁ v₁ μ) (h₂ : HasEuclideanGradAt g₂ v₂ μ) :
    HasEuclideanGradAt (fun x ↦ g₁ x - g₂ x) (v₁ - v₂) μ := by
  rw [hasEuclideanGradAt_iff, map_sub]; exact HasFDerivAt.sub h₁ h₂

/-- Negation rule for `HasEuclideanGradAt`. -/
theorem HasEuclideanGradAt.neg [Fintype ι]
    {g : EuclideanSpace ℝ ι → ℝ} {v μ : EuclideanSpace ℝ ι} (h : HasEuclideanGradAt g v μ) :
    HasEuclideanGradAt (fun x ↦ -g x) (-v) μ := by
  rw [hasEuclideanGradAt_iff, map_neg]; exact HasFDerivAt.neg h

/-- Scalar multiple rule for `HasEuclideanGradAt`. -/
theorem HasEuclideanGradAt.const_smul [Fintype ι]
    {g : EuclideanSpace ℝ ι → ℝ} {v μ : EuclideanSpace ℝ ι}
    (c : ℝ) (h : HasEuclideanGradAt g v μ) :
    HasEuclideanGradAt (fun x ↦ c * g x) (c • v) μ := by
  rw [hasEuclideanGradAt_iff, map_smul]; exact HasFDerivAt.const_smul h c

/-- Logarithmic chain rule for `HasEuclideanGradAt`. -/
theorem HasEuclideanGradAt.log [Fintype ι]
    {g : EuclideanSpace ℝ ι → ℝ} {v μ : EuclideanSpace ℝ ι}
    (h : HasEuclideanGradAt g v μ) (hg : g μ ≠ 0) :
    HasEuclideanGradAt (fun x ↦ Real.log (g x)) ((g μ)⁻¹ • v) μ := by
  rw [hasEuclideanGradAt_iff, map_smul]
  exact (Real.hasStrictDerivAt_log hg).hasDerivAt.comp_hasFDerivAt μ h

/-- The continuous linear evaluation map `U ↦ U.toEuclideanLin φ` sending a parameter matrix
`U : Matrix ι κ ℝ` to the Euclidean vector `U φ : EuclideanSpace ℝ ι`. -/
noncomputable def toEuclideanLinApplyCLM [Fintype ι] [Fintype κ] [DecidableEq κ]
    (φ : EuclideanSpace ℝ κ) : Matrix ι κ ℝ →L[ℝ] EuclideanSpace ℝ ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun U ↦ U.toEuclideanLin φ
      map_add' := fun U₁ U₂ ↦ by simp
      map_smul' := fun c U ↦ by simp }

/-- Definitional evaluation of `toEuclideanLinApplyCLM`. -/
@[simp, grind =] theorem toEuclideanLinApplyCLM_apply [Fintype ι] [Fintype κ] [DecidableEq κ]
    (φ : EuclideanSpace ℝ κ) (U : Matrix ι κ ℝ) :
    toEuclideanLinApplyCLM φ U = U.toEuclideanLin φ := rfl

/-- The linear mean map `W ↦ W.toEuclideanLin φ` has Fréchet derivative
`toEuclideanLinApplyCLM φ` at every `W : Matrix ι κ ℝ`. -/
theorem hasFDerivAt_toEuclideanLin_apply [Fintype ι] [Fintype κ] [DecidableEq κ]
    (φ : EuclideanSpace ℝ κ) (W : Matrix ι κ ℝ) :
    HasFDerivAt (fun W' : Matrix ι κ ℝ ↦ W'.toEuclideanLin φ) (toEuclideanLinApplyCLM φ) W :=
  (toEuclideanLinApplyCLM φ).hasFDerivAt

/-- **Chain rule through a linear mean `μ_W = W φ`**: if `g : EuclideanSpace ℝ ι → ℝ` has
Euclidean gradient `v` at `W.toEuclideanLin φ`, then `W' ↦ g (W'.toEuclideanLin φ)` has Frobenius
matrix gradient `rankOneMatrix v φ = v φ^\top` at `W`. -/
theorem HasEuclideanGradAt.comp_toEuclideanLin [Fintype ι] [Fintype κ] [DecidableEq κ]
    {g : EuclideanSpace ℝ ι → ℝ} {v : EuclideanSpace ℝ ι}
    (φ : EuclideanSpace ℝ κ) (W : Matrix ι κ ℝ)
    (hg : HasEuclideanGradAt g v (W.toEuclideanLin φ)) :
    HasFrobeniusGradAt (fun W' : Matrix ι κ ℝ ↦ g (W'.toEuclideanLin φ))
      (rankOneMatrix v φ) W := by
  rw [hasFrobeniusGradAt_iff]
  have hcomp : HasFDerivAt (fun W' : Matrix ι κ ℝ ↦ g (W'.toEuclideanLin φ))
      ((innerSL ℝ v).comp (toEuclideanLinApplyCLM φ)) W :=
    HasFDerivAt.comp W hg (hasFDerivAt_toEuclideanLin_apply φ W)
  have hclm : (innerSL ℝ v).comp (toEuclideanLinApplyCLM φ) =
      frobeniusInnerCLM (rankOneMatrix v φ) := by
    ext U
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, toEuclideanLinApplyCLM_apply,
      frobeniusInnerCLM_apply, frobeniusInner_rankOneMatrix_left]
  rwa [← hclm]

/-- The **policy score** `S_W(s, a) := \nabla_W \log \pi_W(a \mid s)` of a parameterized policy
density `\pi : Matrix ι κ ℝ → S → A → ℝ` with respect to the Frobenius inner product. -/
noncomputable def policyScore {S A : Type*} [DecidableEq ι] [DecidableEq κ]
    (π : Matrix ι κ ℝ → S → A → ℝ) (W : Matrix ι κ ℝ) (s : S) (a : A) : Matrix ι κ ℝ :=
  frobeniusGrad (fun W' ↦ Real.log (π W' s a)) W

/-- Definitional expansion of `policyScore`. -/
theorem policyScore_def {S A : Type*} [DecidableEq ι] [DecidableEq κ]
    (π : Matrix ι κ ℝ → S → A → ℝ) (W : Matrix ι κ ℝ) (s : S) (a : A) :
    policyScore π W s a = frobeniusGrad (fun W' ↦ Real.log (π W' s a)) W := rfl

/-- If `W' ↦ Real.log (π W' s a)` has Frobenius gradient `G` at `W`, then
`policyScore π W s a = G`. -/
theorem HasFrobeniusGradAt.policyScore_eq {S A : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {π : Matrix ι κ ℝ → S → A → ℝ} {G W : Matrix ι κ ℝ} {s : S} {a : A}
    (h : HasFrobeniusGradAt (fun W' ↦ Real.log (π W' s a)) G W) : policyScore π W s a = G :=
  h.frobeniusGrad_eq

/-- If `W' ↦ π W' s a` has Frobenius gradient `G` at `W` and `π W s a ≠ 0`, then
`policyScore π W s a = (π W s a)⁻¹ • G`. -/
theorem HasFrobeniusGradAt.policyScore_eq_of_density {S A : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {π : Matrix ι κ ℝ → S → A → ℝ} {G W : Matrix ι κ ℝ} {s : S} {a : A}
    (h : HasFrobeniusGradAt (fun W' ↦ π W' s a) G W) (hπ : π W s a ≠ 0) :
    policyScore π W s a = (π W s a)⁻¹ • G :=
  (h.log hπ).policyScore_eq

/-- **First regularity requirement (uniform score boundedness)**:
`\lVert S_W(s, a) \rVert_* \le R` uniformly over all parameters `W`, states `s`, and supported
actions `a ∈ supp`. -/
def HasUniformScoreBound {S A : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (Score : Matrix ι κ ℝ → S → A → Matrix ι κ ℝ) (supp : Set A) (R : ℝ) : Prop :=
  ∀ (W : Matrix ι κ ℝ) (s : S) (a : A), a ∈ supp → (Score W s a).nuclearNorm ≤ R

/-- Definitional expansion of `HasUniformScoreBound`. -/
theorem hasUniformScoreBound_def {S A : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (Score : Matrix ι κ ℝ → S → A → Matrix ι κ ℝ) (supp : Set A) (R : ℝ) :
    HasUniformScoreBound Score supp R =
      (∀ (W : Matrix ι κ ℝ) (s : S) (a : A), a ∈ supp → (Score W s a).nuclearNorm ≤ R) := rfl

/-- Unfolding characterization of `HasUniformScoreBound`. -/
@[simp, grind =] theorem hasUniformScoreBound_iff {S A : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (Score : Matrix ι κ ℝ → S → A → Matrix ι κ ℝ) (supp : Set A) (R : ℝ) :
    HasUniformScoreBound Score supp R ↔
      ∀ (W : Matrix ι κ ℝ) (s : S) (a : A), a ∈ supp → (Score W s a).nuclearNorm ≤ R :=
  Iff.rfl

/-- **Second regularity requirement (global nuclear-to-operator score Lipschitz continuity)**:
`\lVert S_W(s, a) - S_{W'}(s, a) \rVert_* \le L \lVert W - W' \rVert_{\mathrm{op}}` uniformly over
all parameters `W, W'`, states `s`, and supported actions `a ∈ supp`. -/
def HasScoreLipschitz {S A : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (Score : Matrix ι κ ℝ → S → A → Matrix ι κ ℝ) (supp : Set A) (L : ℝ) : Prop :=
  ∀ (W W' : Matrix ι κ ℝ) (s : S) (a : A), a ∈ supp →
    (Score W s a - Score W' s a).nuclearNorm ≤ L * ‖W - W'‖

/-- Definitional expansion of `HasScoreLipschitz`. -/
theorem hasScoreLipschitz_def {S A : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (Score : Matrix ι κ ℝ → S → A → Matrix ι κ ℝ) (supp : Set A) (L : ℝ) :
    HasScoreLipschitz Score supp L =
      (∀ (W W' : Matrix ι κ ℝ) (s : S) (a : A), a ∈ supp →
        (Score W s a - Score W' s a).nuclearNorm ≤ L * ‖W - W'‖) := rfl

/-- Unfolding characterization of `HasScoreLipschitz`. -/
@[simp, grind =] theorem hasScoreLipschitz_iff {S A : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (Score : Matrix ι κ ℝ → S → A → Matrix ι κ ℝ) (supp : Set A) (L : ℝ) :
    HasScoreLipschitz Score supp L ↔
      ∀ (W W' : Matrix ι κ ℝ) (s : S) (a : A), a ∈ supp →
        (Score W s a - Score W' s a).nuclearNorm ≤ L * ‖W - W'‖ :=
  Iff.rfl

/-- **Combined score regularity requirements**: uniform score bound `R` and global score Lipschitz
constant `L` over `supp`. -/
def SatisfiesScoreRegularity {S A : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (Score : Matrix ι κ ℝ → S → A → Matrix ι κ ℝ) (supp : Set A) (R L : ℝ) : Prop :=
  HasUniformScoreBound Score supp R ∧ HasScoreLipschitz Score supp L

/-- Definitional expansion of `SatisfiesScoreRegularity`. -/
theorem satisfiesScoreRegularity_def {S A : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (Score : Matrix ι κ ℝ → S → A → Matrix ι κ ℝ) (supp : Set A) (R L : ℝ) :
    SatisfiesScoreRegularity Score supp R L =
      (HasUniformScoreBound Score supp R ∧ HasScoreLipschitz Score supp L) := rfl

/-- Unfolding characterization of `SatisfiesScoreRegularity`. -/
@[simp, grind =] theorem satisfiesScoreRegularity_iff {S A : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (Score : Matrix ι κ ℝ → S → A → Matrix ι κ ℝ) (supp : Set A) (R L : ℝ) :
    SatisfiesScoreRegularity Score supp R L ↔
      HasUniformScoreBound Score supp R ∧ HasScoreLipschitz Score supp L :=
  Iff.rfl

end FrobeniusGradientAndScore

/-! ### 5. Positive-Semidefinite Quadratic-Form Bound and Scalar Variance Inequality -/

section QuadraticAndVarianceBounds

/-- Symmetry of the Euclidean bilinear form `⟪x, M.toEuclideanLin y⟫_ℝ` for a symmetric matrix
`M : Matrix ι ι ℝ`. -/
theorem inner_toEuclideanLin_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) (x y : EuclideanSpace ℝ ι) :
    ⟪x, M.toEuclideanLin y⟫_ℝ = ⟪y, M.toEuclideanLin x⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hij : M i j = M j i := by
    simpa only [Matrix.transpose_apply] using congrFun (congrFun hM j) i
  rw [hij]; ring

/-- Cauchy–Schwarz inequality for a symmetric positive-semidefinite quadratic form:
if `M.IsSymm` and `∀ v, 0 ≤ ⟪v, M.toEuclideanLin v⟫_ℝ`, then
`⟪x, M.toEuclideanLin y⟫_ℝ ^ 2 ≤ ⟪x, M.toEuclideanLin x⟫_ℝ * ⟪y, M.toEuclideanLin y⟫_ℝ`. -/
theorem sq_inner_toEuclideanLin_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (h_nonneg : ∀ v : EuclideanSpace ℝ ι, 0 ≤ ⟪v, M.toEuclideanLin v⟫_ℝ)
    (x y : EuclideanSpace ℝ ι) :
    ⟪x, M.toEuclideanLin y⟫_ℝ ^ 2 ≤
      ⟪x, M.toEuclideanLin x⟫_ℝ * ⟪y, M.toEuclideanLin y⟫_ℝ := by
  have hquad (t : ℝ) :
      0 ≤ ⟪x, M.toEuclideanLin x⟫_ℝ + 2 * t * ⟪x, M.toEuclideanLin y⟫_ℝ +
        t ^ 2 * ⟪y, M.toEuclideanLin y⟫_ℝ := by
    have ht := h_nonneg (x + t • y)
    have hexp : ⟪x + t • y, M.toEuclideanLin (x + t • y)⟫_ℝ =
        ⟪x, M.toEuclideanLin x⟫_ℝ + 2 * t * ⟪x, M.toEuclideanLin y⟫_ℝ +
          t ^ 2 * ⟪y, M.toEuclideanLin y⟫_ℝ := by
      rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, inner_toEuclideanLin_symm hM y x]
      ring
    linarith
  by_cases hy : ⟪y, M.toEuclideanLin y⟫_ℝ = 0
  · have hxy : ⟪x, M.toEuclideanLin y⟫_ℝ = 0 := by
      by_contra hne
      have hbad := hquad (-(⟪x, M.toEuclideanLin x⟫_ℝ + 1) / (2 * ⟪x, M.toEuclideanLin y⟫_ℝ))
      rw [hy, mul_zero, add_zero] at hbad
      have hsimpl :
          2 * (-(⟪x, M.toEuclideanLin x⟫_ℝ + 1) / (2 * ⟪x, M.toEuclideanLin y⟫_ℝ)) *
            ⟪x, M.toEuclideanLin y⟫_ℝ = -(⟪x, M.toEuclideanLin x⟫_ℝ + 1) := by
        field_simp [hne]
      linarith
    simp [hy, hxy]
  · have hy_pos : 0 < ⟪y, M.toEuclideanLin y⟫_ℝ := lt_of_le_of_ne (h_nonneg y) (Ne.symm hy)
    have hopt := hquad (-⟪x, M.toEuclideanLin y⟫_ℝ / ⟪y, M.toEuclideanLin y⟫_ℝ)
    have hmul := mul_nonneg hy_pos.le hopt
    have hident : ⟪y, M.toEuclideanLin y⟫_ℝ *
        (⟪x, M.toEuclideanLin x⟫_ℝ +
          2 * (-⟪x, M.toEuclideanLin y⟫_ℝ / ⟪y, M.toEuclideanLin y⟫_ℝ) *
            ⟪x, M.toEuclideanLin y⟫_ℝ +
          (-⟪x, M.toEuclideanLin y⟫_ℝ / ⟪y, M.toEuclideanLin y⟫_ℝ) ^ 2 *
            ⟪y, M.toEuclideanLin y⟫_ℝ) =
        ⟪x, M.toEuclideanLin x⟫_ℝ * ⟪y, M.toEuclideanLin y⟫_ℝ -
          ⟪x, M.toEuclideanLin y⟫_ℝ ^ 2 := by
      field_simp [hy]; ring
    linarith

/-- If a symmetric matrix `M : Matrix ι ι ℝ` satisfies `0 ≼ M ≼ c I` in the quadratic-form sense
(`0 ≤ ⟪v, M v⟫_ℝ ≤ c ‖v‖^2` for all `v`, with `0 ≤ c`), then `‖M.toEuclideanLin v‖ ≤ c * ‖v‖` for
every vector `v`. -/
theorem norm_toEuclideanLin_le_of_quadratic_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {c : ℝ} (hM : M.IsSymm) (hc : 0 ≤ c)
    (h_nonneg : ∀ v : EuclideanSpace ℝ ι, 0 ≤ ⟪v, M.toEuclideanLin v⟫_ℝ)
    (h_le : ∀ v : EuclideanSpace ℝ ι, ⟪v, M.toEuclideanLin v⟫_ℝ ≤ c * ‖v‖ ^ 2)
    (v : EuclideanSpace ℝ ι) : ‖M.toEuclideanLin v‖ ≤ c * ‖v‖ := by
  let y : EuclideanSpace ℝ ι := M.toEuclideanLin v
  by_cases hy : ‖y‖ = 0
  · change ‖y‖ ≤ c * ‖v‖; rw [hy]; exact mul_nonneg hc (norm_nonneg v)
  · have hy_pos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy)
    have hcs := sq_inner_toEuclideanLin_le hM h_nonneg v y
    have hvy : ⟪v, M.toEuclideanLin y⟫_ℝ = ‖y‖ ^ 2 := by
      rw [inner_toEuclideanLin_symm hM v y, real_inner_self_eq_norm_sq]
    have hbound : (‖y‖ ^ 2) ^ 2 ≤ (c * ‖v‖ * ‖y‖) ^ 2 := by
      rw [← hvy]
      calc
        ⟪v, M.toEuclideanLin y⟫_ℝ ^ 2
            ≤ ⟪v, M.toEuclideanLin v⟫_ℝ * ⟪y, M.toEuclideanLin y⟫_ℝ := hcs
        _ ≤ (c * ‖v‖ ^ 2) * (c * ‖y‖ ^ 2) :=
            mul_le_mul (h_le v) (h_le y) (h_nonneg y) (mul_nonneg hc (sq_nonneg ‖v‖))
        _ = (c * ‖v‖ * ‖y‖) ^ 2 := by ring
    have hsq_le : ‖y‖ ^ 2 ≤ c * ‖v‖ * ‖y‖ :=
      le_of_sq_le_sq hbound (mul_nonneg (mul_nonneg hc (norm_nonneg v)) (norm_nonneg y))
    rw [sq] at hsq_le
    exact le_of_mul_le_mul_right hsq_le hy_pos

/-- If a symmetric matrix `M : Matrix ι ι ℝ` satisfies `0 ≼ M ≼ c I` in the quadratic-form sense
(`0 ≤ ⟪v, M v⟫_ℝ ≤ c ‖v‖^2` for all `v`, with `0 ≤ c`), then its spectral norm satisfies
`‖M‖ ≤ c`. -/
theorem l2_opNorm_le_of_quadratic_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {c : ℝ} (hM : M.IsSymm) (hc : 0 ≤ c)
    (h_nonneg : ∀ v : EuclideanSpace ℝ ι, 0 ≤ ⟪v, M.toEuclideanLin v⟫_ℝ)
    (h_le : ∀ v : EuclideanSpace ℝ ι, ⟪v, M.toEuclideanLin v⟫_ℝ ≤ c * ‖v‖ ^ 2) :
    ‖M‖ ≤ c := by
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hc
    (norm_toEuclideanLin_le_of_quadratic_bounds hM hc h_nonneg h_le)

/-- **Bhatia–Davis scalar variance inequality**: if a random variable `Y` on a probability space
`(Ω, μ)` lies a.e. in `[α, β]`, then `\mathrm{Var}(Y) ≤ (β - \mathbb{E}[Y])(\mathbb{E}[Y] - α)`. -/
theorem variance_le_sub_mul_sub_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {α β : ℝ} {Y : Ω → ℝ}
    (hmem : ∀ᵐ ω ∂μ, Y ω ∈ Set.Icc α β) (hY : AEMeasurable Y μ) :
    Var[Y; μ] ≤ (β - μ[Y]) * (μ[Y] - α) :=
  variance_le_sub_mul_sub hmem hY

/-- Elementary AM–GM quadratic bound `(β - y) * (y - α) ≤ (β - α) ^ 2 / 4` for all real `α, β, y`.
-/
theorem sub_mul_sub_le_sq_div_four (α β y : ℝ) : (β - y) * (y - α) ≤ (β - α) ^ 2 / 4 := by
  linarith [sq_nonneg (y - (α + β) / 2)]

/-- **Popoviciu scalar variance inequality**: if a random variable `Y` on a probability space
`(Ω, μ)` lies a.e. in `[α, β]`, then `\mathrm{Var}(Y) ≤ (β - α)^2 / 4`. -/
theorem variance_le_sq_div_four_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {α β : ℝ} {Y : Ω → ℝ}
    (hmem : ∀ᵐ ω ∂μ, Y ω ∈ Set.Icc α β) (hY : AEMeasurable Y μ) :
    Var[Y; μ] ≤ (β - α) ^ 2 / 4 :=
  (variance_le_sub_mul_sub_of_mem_Icc hmem hY).trans (sub_mul_sub_le_sq_div_four α β (μ[Y]))

/-- Combined scalar variance inequality chain:
`\mathrm{Var}(Y) ≤ (β - \mathbb{E}[Y])(\mathbb{E}[Y] - α) ≤ (β - α)^2 / 4`. -/
theorem scalar_variance_bounds_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {α β : ℝ} {Y : Ω → ℝ}
    (hmem : ∀ᵐ ω ∂μ, Y ω ∈ Set.Icc α β) (hY : AEMeasurable Y μ) :
    Var[Y; μ] ≤ (β - μ[Y]) * (μ[Y] - α) ∧
      (β - μ[Y]) * (μ[Y] - α) ≤ (β - α) ^ 2 / 4 ∧
      Var[Y; μ] ≤ (β - α) ^ 2 / 4 :=
  ⟨variance_le_sub_mul_sub_of_mem_Icc hmem hY,
    sub_mul_sub_le_sq_div_four α β (μ[Y]),
    variance_le_sq_div_four_of_mem_Icc hmem hY⟩

/-- Finite-sum Bhatia–Davis variance bound for a discrete probability vector `p : ι → ℝ` and
bounded values `v i ∈ [α, β]`. -/
theorem sum_variance_le_sub_mul_sub {ι : Type*} [Fintype ι] {p v : ι → ℝ} {α β : ℝ}
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1) (hv : ∀ i, v i ∈ Set.Icc α β) :
    ∑ i, p i * (v i - ∑ j, p j * v j) ^ 2 ≤
      (β - ∑ j, p j * v j) * (∑ j, p j * v j - α) :=
  ProbabilityTheory.finset_variance_le_sub_mul_sub (s := Finset.univ)
    (fun i _ ↦ hp_nn i) hp_sum (fun i _ ↦ hv i)

/-- Finite-sum Popoviciu variance bound for a discrete probability vector `p : ι → ℝ` and bounded
values `v i ∈ [α, β]`. -/
theorem sum_variance_le_sq_div_four {ι : Type*} [Fintype ι] {p v : ι → ℝ} {α β : ℝ}
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1) (hv : ∀ i, v i ∈ Set.Icc α β) :
    ∑ i, p i * (v i - ∑ j, p j * v j) ^ 2 ≤ (β - α) ^ 2 / 4 :=
  (sum_variance_le_sub_mul_sub hp_nn hp_sum hv).trans
    (sub_mul_sub_le_sq_div_four α β (∑ j, p j * v j))

end QuadraticAndVarianceBounds

/-! ### 6. Global Nuclear-to-Operator Lipschitz Engine and Segment-Integral FTC -/

section LipschitzEngine

variable {ι κ : Type*}

/-- **Global nuclear-to-operator Lipschitz theorem from uniform Fréchet derivative bounds**:
if `Score : Matrix ι κ ℝ → Matrix ι κ ℝ` has Fréchet derivative `DScore W` at every `W` and
`\lVert DScore(W)[U] \rVert_* \le L \lVert U \rVert_{\mathrm{op}}` for all `W, U` with `0 ≤ L`, then
`\lVert Score(W) - Score(W') \rVert_* \le L \lVert W - W' \rVert_{\mathrm{op}}` for all `W, W'`. -/
theorem nuclearNorm_sub_le_of_hasFDerivAt_le [Fintype ι] [Fintype κ] [DecidableEq κ]
    {Score : Matrix ι κ ℝ → Matrix ι κ ℝ}
    {DScore : Matrix ι κ ℝ → Matrix ι κ ℝ →L[ℝ] Matrix ι κ ℝ} {L : ℝ}
    (hL : 0 ≤ L)
    (hderiv : ∀ W, HasFDerivAt Score (DScore W) W)
    (hbound : ∀ W U, (DScore W U).nuclearNorm ≤ L * ‖U‖)
    (W W' : Matrix ι κ ℝ) :
    (Score W - Score W').nuclearNorm ≤ L * ‖W - W'‖ := by
  refine nuclearNorm_le_of_forall_abs_frobeniusInner_le
    (mul_nonneg hL (norm_nonneg (W - W'))) fun V ↦ ?_
  let g : Matrix ι κ ℝ → ℝ := fun Z ↦ frobeniusInnerCLM V (Score Z)
  have hg_deriv (Z : Matrix ι κ ℝ) :
      HasFDerivAt g ((frobeniusInnerCLM V).comp (DScore Z)) Z :=
    (frobeniusInnerCLM V).hasFDerivAt.comp Z (hderiv Z)
  have hg_diff : Differentiable ℝ g := fun Z ↦ (hg_deriv Z).differentiableAt
  have hg_norm (Z : Matrix ι κ ℝ) : ‖fderiv ℝ g Z‖ ≤ L * ‖V‖ := by
    rw [(hg_deriv Z).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hL (norm_nonneg V)) fun U ↦ ?_
    rw [ContinuousLinearMap.comp_apply, frobeniusInnerCLM_apply, Real.norm_eq_abs]
    calc
      |frobeniusInner V (DScore Z U)|
          ≤ ‖V‖ * (DScore Z U).nuclearNorm :=
            abs_frobeniusInner_le_opNorm_mul_nuclearNorm V (DScore Z U)
      _ ≤ ‖V‖ * (L * ‖U‖) := mul_le_mul_of_nonneg_left (hbound Z U) (norm_nonneg V)
      _ = L * ‖V‖ * ‖U‖ := by ring
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
    (s := Set.univ) (fun Z _ ↦ hg_diff Z) (fun Z _ ↦ hg_norm Z) convex_univ
    (Set.mem_univ W') (Set.mem_univ W)
  simpa only [g, frobeniusInnerCLM_apply, ← frobeniusInner_sub_right, Real.norm_eq_abs,
    mul_right_comm L ‖V‖ ‖W - W'‖] using hmv

/-- Lifting `nuclearNorm_sub_le_of_hasFDerivAt_le` directly to `HasScoreLipschitz`. -/
theorem hasScoreLipschitz_of_hasFDerivAt_le {S A : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {Score : Matrix ι κ ℝ → S → A → Matrix ι κ ℝ}
    {DScore : S → A → Matrix ι κ ℝ → Matrix ι κ ℝ →L[ℝ] Matrix ι κ ℝ}
    {supp : Set A} {L : ℝ} (hL : 0 ≤ L)
    (hderiv : ∀ (s : S) (a : A), a ∈ supp → ∀ W,
      HasFDerivAt (fun W' ↦ Score W' s a) (DScore s a W) W)
    (hbound : ∀ (s : S) (a : A), a ∈ supp → ∀ W U,
      (DScore s a W U).nuclearNorm ≤ L * ‖U‖) :
    HasScoreLipschitz Score supp L :=
  fun W W' s a ha ↦
    nuclearNorm_sub_le_of_hasFDerivAt_le hL (hderiv s a ha) (hbound s a ha) W W'

/-- The affine parameter segment `W_t = W' + t • (W - W')` joining `W'` at `t = 0` to `W` at
`t = 1`. -/
def paramSegment (W' W : Matrix ι κ ℝ) (t : ℝ) : Matrix ι κ ℝ := W' + t • (W - W')

/-- Definitional expansion of `paramSegment`. -/
theorem paramSegment_def (W' W : Matrix ι κ ℝ) (t : ℝ) :
    paramSegment W' W t = W' + t • (W - W') := rfl

/-- Left endpoint of `paramSegment`: `paramSegment W' W 0 = W'`. -/
@[simp, grind =] theorem paramSegment_zero (W' W : Matrix ι κ ℝ) : paramSegment W' W 0 = W' := by
  simp [paramSegment]

/-- Right endpoint of `paramSegment`: `paramSegment W' W 1 = W`. -/
@[simp, grind =] theorem paramSegment_one (W' W : Matrix ι κ ℝ) : paramSegment W' W 1 = W := by
  simp [paramSegment]

/-- Continuous linear functional evaluating entry `(i, j)` of a matrix `M : Matrix ι κ ℝ`. -/
def entryApplyCLM (i : ι) (j : κ) : Matrix ι κ ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (ι := κ) (φ := fun _ ↦ ℝ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (ι := ι) (φ := fun _ ↦ κ → ℝ) i)

/-- Evaluation of `entryApplyCLM i j`. -/
@[simp, grind =] theorem entryApplyCLM_apply (i : ι) (j : κ) (M : Matrix ι κ ℝ) :
    entryApplyCLM i j M = M i j := rfl

/-- Time derivative of `paramSegment W' W` at `t` is `W - W'`. -/
theorem hasDerivAt_paramSegment [Finite ι] [Finite κ] (W' W : Matrix ι κ ℝ) (t : ℝ) :
    HasDerivAt (paramSegment W' W) (W - W') t := by
  cases nonempty_fintype ι; cases nonempty_fintype κ; classical
  change HasDerivAt (fun s : ℝ ↦ W' + s • (W - W')) (W - W') t
  simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const (W - W')).const_add W'

/-- **Entrywise segment-integral Fundamental Theorem of Calculus**:
if `Score` has Fréchet derivative `DScore` along the segment `paramSegment W' W t` for `t ∈ [0, 1]`
and `t ↦ DScore (paramSegment W' W t) (W - W')` is continuous on `[0, 1]`, then
`(Score W - Score W') i j = ∫ t in 0..1, DScore (paramSegment W' W t) (W - W') i j`. -/
theorem sub_apply_eq_intervalIntegral_paramSegment [Finite ι] [Finite κ]
    {Score : Matrix ι κ ℝ → Matrix ι κ ℝ}
    {DScore : Matrix ι κ ℝ → Matrix ι κ ℝ →L[ℝ] Matrix ι κ ℝ}
    (W W' : Matrix ι κ ℝ)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasFDerivAt Score (DScore (paramSegment W' W t)) (paramSegment W' W t))
    (hcont : ContinuousOn (fun t : ℝ ↦ DScore (paramSegment W' W t) (W - W')) (Set.Icc 0 1))
    (i : ι) (j : κ) :
    (Score W - Score W') i j =
      ∫ t in (0 : ℝ)..1, DScore (paramSegment W' W t) (W - W') i j := by
  cases nonempty_fintype ι; cases nonempty_fintype κ; classical
  let g : ℝ → ℝ := fun t ↦ entryApplyCLM i j (Score (paramSegment W' W t))
  let g' : ℝ → ℝ := fun t ↦ entryApplyCLM i j (DScore (paramSegment W' W t) (W - W'))
  have hg_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (g' t) t := by
    rw [Set.uIcc_of_le zero_le_one]
    intro t ht
    have hcomp : HasDerivAt (fun s ↦ Score (paramSegment W' W s))
        (DScore (paramSegment W' W t) (W - W')) t :=
      HasFDerivAt.comp_hasDerivAt t (hderiv t ht) (hasDerivAt_paramSegment W' W t)
    exact HasFDerivAt.comp_hasDerivAt t (entryApplyCLM i j).hasFDerivAt hcomp
  have hg_cont : ContinuousOn g' (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact (entryApplyCLM i j).continuous.comp_continuousOn hcont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv (hg_cont.intervalIntegrable)
  simpa only [g, g', paramSegment_one, paramSegment_zero, entryApplyCLM_apply,
    Matrix.sub_apply] using hftc.symm

/-- **Matrix segment-integral Fundamental Theorem of Calculus**:
`Score W - Score W' = ∫ t in 0..1, DScore (paramSegment W' W t) (W - W')`. -/
theorem sub_eq_intervalIntegral_paramSegment [Finite ι] [Finite κ]
    {Score : Matrix ι κ ℝ → Matrix ι κ ℝ}
    {DScore : Matrix ι κ ℝ → Matrix ι κ ℝ →L[ℝ] Matrix ι κ ℝ}
    (W W' : Matrix ι κ ℝ)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasFDerivAt Score (DScore (paramSegment W' W t)) (paramSegment W' W t))
    (hcont : ContinuousOn (fun t : ℝ ↦ DScore (paramSegment W' W t) (W - W')) (Set.Icc 0 1)) :
    Score W - Score W' =
      Matrix.of fun i j ↦ ∫ t in (0 : ℝ)..1, DScore (paramSegment W' W t) (W - W') i j := by
  ext i j; exact sub_apply_eq_intervalIntegral_paramSegment W W' hderiv hcont i j

end LipschitzEngine

end Papers.arxiv_2610_15690
