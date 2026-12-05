module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihao Xia, Min Tao, "Bridging
   Identification and Second-Order Acceleration: A Fast Alternating Minimization Framework for
   Composite Optimization", arXiv:2606.24600 (v1), https://arxiv.org/abs/2606.24600v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24600.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Matrix.Mul

/-!
# Hessian Lipschitz Ratio Example and Counterexample

Formalization of Appendix A Theorem 8 (`\ell_1 / \ell_2`-regularized least squares) and its
missing-`\lambda` counterexample for `arXiv:2606.24600v1`, together with higher-order norm
differentiation helpers on finite-dimensional real inner product spaces.

## Main declarations

* `Papers.arxiv_2606_24600.normHessOp`, `Papers.arxiv_2606_24600.normThirdCLM`,
  `Papers.arxiv_2606_24600.hasFDerivAt_norm_pos`,
  `Papers.arxiv_2606_24600.hasFDerivAt_norm_grad`,
  `Papers.arxiv_2606_24600.hasFDerivAt_normHessOp`,
  `Papers.arxiv_2606_24600.norm_normThirdCLM_le`,
  `Papers.arxiv_2606_24600.strictLipModRel_le_of_subspace_mvt_cont`:
  higher-order derivatives of the Euclidean norm and subspace mean-value Lipschitz bounds.
* `Papers.arxiv_2606_24600.l1DivL2LeastSquaresObj`,
  `Papers.arxiv_2606_24600.l1_div_l2_leastSquares_strictLipModRel`:
  Appendix A Theorem 8 (with the missing `λ` factor restored).
* `Papers.arxiv_2606_24600.errata_l1_div_l2_missing_lambda`:
  counterexample showing the unscaled bound in Appendix A Theorem 8 fails without `λ`.

## Source correspondence

Read against `cubic20260620updater.tex` (`arXiv:2606.24600v1`):

* Appendix A Theorem 8 (lines 3159–3191): `l1DivL2LeastSquaresObj`,
  `l1_div_l2_leastSquares_strictLipModRel`, `errata_l1_div_l2_missing_lambda`.

## Formalization Notes

Appendix A Theorem 8 (line 3162) omits the positive scaling factor `λ` in the upper bound on
`lip ∇²_S F(x)`. See `errata_l1_div_l2_missing_lambda` and `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2606_24600

/-! ### Calculus Helpers on Finite-Dimensional Real Inner Product Spaces -/

section CalculusHelpers

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Rank-one linear operator `w ↦ ⟪v, w⟫_ℝ • u` on a real inner product space. -/
private def rankOne (u v : V) : V →L[ℝ] V :=
  (InnerProductSpace.toDual ℝ V v).smulRight u

@[simp]
private theorem rankOne_apply (u v w : V) :
    rankOne u v w = ⟪v, w⟫_ℝ • u := rfl

private theorem norm_rankOne_le (u v : V) :
    ‖rankOne u v‖ ≤ ‖u‖ * ‖v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg u) (norm_nonneg v)) ?_
  intro w
  rw [rankOne_apply, norm_smul, Real.norm_eq_abs]
  calc |⟪v, w⟫_ℝ| * ‖u‖ ≤ (‖v‖ * ‖w‖) * ‖u‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm v w) (norm_nonneg u)
    _ = ‖u‖ * ‖v‖ * ‖w‖ := by ring

private def rankOneRightCLM (u : V) : V →L[ℝ] (V →L[ℝ] V) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ rankOne u v
      map_add' := fun v₁ v₂ ↦ by ext w; simp [inner_add_left, add_smul]
      map_smul' := fun c v ↦ by ext w; simp [inner_smul_left, mul_smul] }

@[simp]
private theorem rankOneRightCLM_apply (u v : V) :
    rankOneRightCLM u v = rankOne u v := rfl

private def rankOneLeftCLM (v : V) : V →L[ℝ] (V →L[ℝ] V) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ rankOne u v
      map_add' := fun u₁ u₂ ↦ by ext w; simp [smul_add]
      map_smul' := fun c u ↦ by
        ext w
        simp only [RingHom.id_apply, rankOne_apply, smul_apply]
        rw [smul_comm] }

@[simp]
private theorem rankOneLeftCLM_apply (v u : V) :
    rankOneLeftCLM v u = rankOne u v := rfl

private theorem hasFDerivAt_rankOne_diag (y : V) :
    HasFDerivAt (fun z : V ↦ rankOne z z) (rankOneLeftCLM y + rankOneRightCLM y) y := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
  filter_upwards [Metric.ball_mem_nhds (0 : V) hc] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have heq : rankOne (y + h) (y + h) - rankOne y y - (rankOneLeftCLM y + rankOneRightCLM y) h =
      rankOne h h := by
    ext w
    simp [inner_add_left, smul_add, add_smul]
    abel
  rw [heq]
  exact (norm_rankOne_le h h).trans (mul_le_mul_of_nonneg_right hh.le (norm_nonneg h))

/-- Fréchet derivative of the Euclidean norm `z ↦ ‖z‖` at `y ≠ 0`. -/
theorem hasFDerivAt_norm_pos {y : V} (hy : y ≠ 0) :
    HasFDerivAt (fun z : V ↦ ‖z‖) ((1 / ‖y‖) • InnerProductSpace.toDual ℝ V y) y := by
  have hsq : HasFDerivAt (fun z : V ↦ ⟪z, z⟫_ℝ) ((2 : ℝ) • InnerProductSpace.toDual ℝ V y) y := by
    refine ((hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y)).congr_fderiv ?_
    ext h
    simp [fderivInnerCLM_apply, real_inner_comm]
    ring
  have hsqrt := hsq.sqrt (inner_self_ne_zero.2 hy)
  have heq : (fun z : V ↦ Real.sqrt ⟪z, z⟫_ℝ) = (fun z : V ↦ ‖z‖) := by
    ext z; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg z)]
  rw [heq] at hsqrt
  refine hsqrt.congr_fderiv ?_
  ext h
  rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg y)]
  simp only [smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul]
  field_simp [norm_ne_zero_iff.2 hy]

/-- Derivative of `z ↦ 1 / ‖z‖ ^ k` at `y ≠ 0` for `1 ≤ k`. -/
private theorem hasFDerivAt_inv_norm_pow (k : ℕ) (hk : 1 ≤ k) {y : V} (hy : y ≠ 0) :
    HasFDerivAt (fun z : V ↦ (1 / ‖z‖ ^ k))
      ((-(k / ‖y‖ ^ (k + 2))) • InnerProductSpace.toDual ℝ V y) y := by
  have hinv : HasFDerivAt (fun z : V ↦ ‖z‖⁻¹)
      ((-(1 / ‖y‖ ^ 3)) • InnerProductSpace.toDual ℝ V y) y := by
    refine ((hasFDerivAt_inv (norm_ne_zero_iff.2 hy)).comp y
      (hasFDerivAt_norm_pos hy)).congr_fderiv ?_
    ext h
    simp
    field_simp [norm_ne_zero_iff.2 hy]
  have hpow := hinv.pow k
  have heq : (fun z : V ↦ ‖z‖⁻¹ ^ k) = (fun z : V ↦ 1 / ‖z‖ ^ k) := by
    ext z; rw [one_div, inv_pow]
  rw [heq] at hpow
  refine hpow.congr_fderiv ?_
  ext h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp [pow_succ, inv_pow]
  field_simp [norm_ne_zero_iff.2 hy]

/-- Second-derivative operator `∇²(‖·‖)(y)` at `y ≠ 0`. -/
def normHessOp (y : V) : V →L[ℝ] V :=
  (1 / ‖y‖) • ContinuousLinearMap.id ℝ V - (1 / ‖y‖ ^ 3) • rankOne y y

/-- Third-derivative directional operator `∇³(‖·‖)(y)[h]` at `y ≠ 0`. -/
private def normThirdOp (y h : V) : V →L[ℝ] V :=
  (-(⟪y, h⟫_ℝ / ‖y‖ ^ 3)) • ContinuousLinearMap.id ℝ V +
    (3 * ⟪y, h⟫_ℝ / ‖y‖ ^ 5) • rankOne y y -
    (1 / ‖y‖ ^ 3) • (rankOne h y + rankOne y h)

/-- Third-derivative continuous bilinear operator `∇³(‖·‖)(y)` at `y ≠ 0`. -/
def normThirdCLM (y : V) : V →L[ℝ] (V →L[ℝ] V) :=
  ((-(1 / ‖y‖ ^ 3)) • InnerProductSpace.toDual ℝ V y).smulRight (ContinuousLinearMap.id ℝ V) +
    ((3 / ‖y‖ ^ 5) • InnerProductSpace.toDual ℝ V y).smulRight (rankOne y y) -
    (1 / ‖y‖ ^ 3) • (rankOneLeftCLM y + rankOneRightCLM y)

private theorem normThirdCLM_apply (y h : V) :
    normThirdCLM y h = normThirdOp y h := by
  ext w
  simp only [normThirdCLM, normThirdOp, sub_apply, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, rankOne_apply, ContinuousLinearMap.smulRight_apply,
    InnerProductSpace.toDual_apply_apply, rankOneLeftCLM_apply, rankOneRightCLM_apply,
    smul_eq_mul]
  module

/-- Fréchet derivative of the normalized vector field `z ↦ (1 / ‖z‖) • z` at `y ≠ 0`. -/
theorem hasFDerivAt_norm_grad {y : V} (hy : y ≠ 0) :
    HasFDerivAt (fun z : V ↦ (1 / ‖z‖) • z) (normHessOp y) y := by
  have h1 : HasFDerivAt (fun z : V ↦ 1 / ‖z‖)
      ((-(1 / ‖y‖ ^ 3)) • InnerProductSpace.toDual ℝ V y) y := by
    simpa using hasFDerivAt_inv_norm_pow 1 le_rfl hy
  refine (h1.smul (hasFDerivAt_id y)).congr_fderiv ?_
  ext h
  simp [normHessOp, rankOne, sub_eq_add_neg]
  module

/-- Fréchet derivative of `normHessOp` at `y ≠ 0`. -/
theorem hasFDerivAt_normHessOp {y : V} (hy : y ≠ 0) :
    HasFDerivAt normHessOp (normThirdCLM y) y := by
  have h1 : HasFDerivAt (fun z : V ↦ 1 / ‖z‖)
      ((-(1 / ‖y‖ ^ 3)) • InnerProductSpace.toDual ℝ V y) y := by
    simpa using hasFDerivAt_inv_norm_pow 1 le_rfl hy
  have h3 : HasFDerivAt (fun z : V ↦ 1 / ‖z‖ ^ 3)
      ((-(3 / ‖y‖ ^ 5)) • InnerProductSpace.toDual ℝ V y) y := by
    simpa using hasFDerivAt_inv_norm_pow 3 (by decide) hy
  refine ((h1.smul_const (ContinuousLinearMap.id ℝ V)).sub
    (h3.smul (hasFDerivAt_rankOne_diag y))).congr_fderiv ?_
  ext h w
  simp [normThirdCLM, rankOne, rankOneLeftCLM, rankOneRightCLM, sub_eq_add_neg]
  module

/-- Operator norm bound `‖∇³(‖·‖)(y)‖ ≤ 6 / ‖y‖²` for `y ≠ 0`. -/
theorem norm_normThirdCLM_le {y : V} (hy : y ≠ 0) :
    ‖normThirdCLM y‖ ≤ 6 / ‖y‖ ^ 2 := by
  have hr : 0 < ‖y‖ := norm_pos_iff.2 hy
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  rw [normThirdCLM_apply]
  have hyh := abs_real_inner_le_norm y h
  have h1 : ‖(-(⟪y, h⟫_ℝ / ‖y‖ ^ 3)) • ContinuousLinearMap.id ℝ V‖ ≤ ‖h‖ / ‖y‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_div, abs_of_pos (pow_pos hr 3)]
    calc |⟪y, h⟫_ℝ| / ‖y‖ ^ 3 * ‖ContinuousLinearMap.id ℝ V‖
        ≤ (‖y‖ * ‖h‖) / ‖y‖ ^ 3 * 1 := by gcongr; exact ContinuousLinearMap.norm_id_le
      _ = ‖h‖ / ‖y‖ ^ 2 := by field_simp [hr.ne']
  have h2 : ‖(3 * ⟪y, h⟫_ℝ / ‖y‖ ^ 5) • rankOne y y‖ ≤ 3 * ‖h‖ / ‖y‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_pos (pow_pos hr 5)]
    calc 3 * |⟪y, h⟫_ℝ| / ‖y‖ ^ 5 * ‖rankOne y y‖
        ≤ 3 * (‖y‖ * ‖h‖) / ‖y‖ ^ 5 * (‖y‖ * ‖y‖) := by gcongr; exact norm_rankOne_le y y
      _ = 3 * ‖h‖ / ‖y‖ ^ 2 := by field_simp [hr.ne']
  have h3 : ‖(1 / ‖y‖ ^ 3) • (rankOne h y + rankOne y h)‖ ≤ 2 * ‖h‖ / ‖y‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos zero_lt_one (pow_pos hr 3))]
    calc (1 / ‖y‖ ^ 3) * ‖rankOne h y + rankOne y h‖
        ≤ (1 / ‖y‖ ^ 3) * (‖h‖ * ‖y‖ + ‖y‖ * ‖h‖) := by
          gcongr
          exact (norm_add_le _ _).trans (add_le_add (norm_rankOne_le h y) (norm_rankOne_le y h))
      _ = 2 * ‖h‖ / ‖y‖ ^ 2 := by field_simp [hr.ne']; ring
  calc ‖normThirdOp y h‖
      ≤ ‖_‖ + ‖_‖ + ‖_‖ := (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖h‖ / ‖y‖ ^ 2 + 3 * ‖h‖ / ‖y‖ ^ 2 + 2 * ‖h‖ / ‖y‖ ^ 2 := add_le_add (add_le_add h1 h2) h3
    _ = 6 / ‖y‖ ^ 2 * ‖h‖ := by ring

/-- Second-derivative operator `∇²(z ↦ ⟪a, z⟫_ℝ / ‖z‖)(y)` at `y ≠ 0`. -/
private def ratioHessOp (a y : V) : V →L[ℝ] V :=
  -(1 / ‖y‖ ^ 3) • (rankOne a y + rankOne y a + ⟪a, y⟫_ℝ • ContinuousLinearMap.id ℝ V) +
    (3 * ⟪a, y⟫_ℝ / ‖y‖ ^ 5) • rankOne y y

/-- Third-derivative directional operator `∇³(z ↦ ⟪a, z⟫_ℝ / ‖z‖)(y)[h]` at `y ≠ 0`. -/
private def ratioThirdOp (a y h : V) : V →L[ℝ] V :=
  (3 * ⟪y, h⟫_ℝ / ‖y‖ ^ 5) •
      (rankOne a y + rankOne y a + ⟪a, y⟫_ℝ • ContinuousLinearMap.id ℝ V) -
    (1 / ‖y‖ ^ 3) •
      (rankOne a h + rankOne h a + ⟪a, h⟫_ℝ • ContinuousLinearMap.id ℝ V) +
    (3 * ⟪a, h⟫_ℝ / ‖y‖ ^ 5) • rankOne y y +
    (3 * ⟪a, y⟫_ℝ / ‖y‖ ^ 5) • (rankOne h y + rankOne y h) -
    (15 * ⟪a, y⟫_ℝ * ⟪y, h⟫_ℝ / ‖y‖ ^ 7) • rankOne y y

private def ratioThirdCLM (a y : V) : V →L[ℝ] (V →L[ℝ] V) :=
  ((3 / ‖y‖ ^ 5) • InnerProductSpace.toDual ℝ V y).smulRight
      (rankOne a y + rankOne y a + ⟪a, y⟫_ℝ • ContinuousLinearMap.id ℝ V) -
    (1 / ‖y‖ ^ 3) •
      (rankOneRightCLM a + rankOneLeftCLM a +
        (InnerProductSpace.toDual ℝ V a).smulRight (ContinuousLinearMap.id ℝ V)) +
    ((3 / ‖y‖ ^ 5) • InnerProductSpace.toDual ℝ V a).smulRight (rankOne y y) +
    (3 * ⟪a, y⟫_ℝ / ‖y‖ ^ 5) • (rankOneLeftCLM y + rankOneRightCLM y) -
    ((15 * ⟪a, y⟫_ℝ / ‖y‖ ^ 7) • InnerProductSpace.toDual ℝ V y).smulRight (rankOne y y)

private theorem ratioThirdCLM_apply (a y h : V) : ratioThirdCLM a y h = ratioThirdOp a y h := by
  ext w
  simp only [ratioThirdCLM, ratioThirdOp, sub_apply, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, rankOne_apply, ContinuousLinearMap.smulRight_apply,
    InnerProductSpace.toDual_apply_apply, rankOneLeftCLM_apply, rankOneRightCLM_apply,
    smul_eq_mul]
  module

private theorem hasFDerivAt_ratio (a : V) {y : V} (hy : y ≠ 0) :
    HasFDerivAt (fun z : V ↦ ⟪a, z⟫_ℝ / ‖z‖)
      (InnerProductSpace.toDual ℝ V ((1 / ‖y‖) • a - (⟪a, y⟫_ℝ / ‖y‖ ^ 3) • y)) y := by
  have ha : HasFDerivAt (fun z : V ↦ ⟪a, z⟫_ℝ) (InnerProductSpace.toDual ℝ V a) y :=
    (InnerProductSpace.toDual ℝ V a).hasFDerivAt
  have hinv : HasFDerivAt (fun z : V ↦ 1 / ‖z‖)
      ((-(1 / ‖y‖ ^ 3)) • InnerProductSpace.toDual ℝ V y) y := by
    simpa using hasFDerivAt_inv_norm_pow 1 le_rfl hy
  have heq : (fun z : V ↦ ⟪a, z⟫_ℝ / ‖z‖) = (fun z : V ↦ ⟪a, z⟫_ℝ * (1 / ‖z‖)) := by
    ext z; rw [div_eq_mul_inv, one_div]
  rw [heq]; refine (ha.mul hinv).congr_fderiv ?_; ext h
  simp only [add_apply, smul_apply, InnerProductSpace.toDual_apply_apply, inner_sub_left,
    inner_smul_left, conj_trivial, smul_eq_mul]; ring

private theorem hasFDerivAt_ratio_grad (a : V) {y : V} (hy : y ≠ 0) :
    HasFDerivAt (fun z : V ↦ (1 / ‖z‖) • a - (⟪a, z⟫_ℝ / ‖z‖ ^ 3) • z)
      (ratioHessOp a y) y := by
  have hinv1 : HasFDerivAt (fun z : V ↦ 1 / ‖z‖)
      ((-(1 / ‖y‖ ^ 3)) • InnerProductSpace.toDual ℝ V y) y := by
    simpa using hasFDerivAt_inv_norm_pow 1 le_rfl hy
  have hinv3 : HasFDerivAt (fun z : V ↦ 1 / ‖z‖ ^ 3)
      ((-(3 / ‖y‖ ^ 5)) • InnerProductSpace.toDual ℝ V y) y := by
    simpa using hasFDerivAt_inv_norm_pow 3 (by decide) hy
  have ha : HasFDerivAt (fun z : V ↦ ⟪a, z⟫_ℝ) (InnerProductSpace.toDual ℝ V a) y :=
    (InnerProductSpace.toDual ℝ V a).hasFDerivAt
  have heq : (fun z : V ↦ (1 / ‖z‖) • a - (⟪a, z⟫_ℝ / ‖z‖ ^ 3) • z) =
      (fun z : V ↦ (1 / ‖z‖) • a - (⟪a, z⟫_ℝ * (1 / ‖z‖ ^ 3)) • z) := by
    ext z; simp [div_eq_mul_inv]
  rw [heq]
  refine ((hinv1.smul_const a).sub ((ha.mul hinv3).smul (hasFDerivAt_id y))).congr_fderiv ?_
  ext h; simp [ratioHessOp, rankOne, sub_eq_add_neg]; module

private theorem hasFDerivAt_ratioHessOp (a : V) {y : V} (hy : y ≠ 0) :
    HasFDerivAt (ratioHessOp a) (ratioThirdCLM a y) y := by
  have ha : HasFDerivAt (fun z : V ↦ ⟪a, z⟫_ℝ) (InnerProductSpace.toDual ℝ V a) y :=
    (InnerProductSpace.toDual ℝ V a).hasFDerivAt
  have hinv3 : HasFDerivAt (fun z : V ↦ 1 / ‖z‖ ^ 3)
      ((-(3 / ‖y‖ ^ 5)) • InnerProductSpace.toDual ℝ V y) y := by
    simpa using hasFDerivAt_inv_norm_pow 3 (by decide) hy
  have hinv5 : HasFDerivAt (fun z : V ↦ 1 / ‖z‖ ^ 5)
      ((-(5 / ‖y‖ ^ 7)) • InnerProductSpace.toDual ℝ V y) y := by
    simpa using hasFDerivAt_inv_norm_pow 5 (by decide) hy
  have hmid := ((rankOneRightCLM a).hasFDerivAt.add (rankOneLeftCLM a).hasFDerivAt).add
    (ha.smul_const (ContinuousLinearMap.id ℝ V))
  have heq : ratioHessOp a =
      (fun z : V ↦ (-(1 / ‖z‖ ^ 3)) •
        (rankOne a z + rankOne z a + ⟪a, z⟫_ℝ • ContinuousLinearMap.id ℝ V) +
        (3 * ⟪a, z⟫_ℝ * (1 / ‖z‖ ^ 5)) • rankOne z z) := by
    ext z; simp [ratioHessOp, div_eq_mul_inv]
  rw [heq]
  refine ((hinv3.neg.smul hmid).add (((ha.const_mul 3).mul hinv5).smul
    (hasFDerivAt_rankOne_diag y))).congr_fderiv ?_
  ext h w; simp [ratioThirdCLM, rankOne, rankOneLeftCLM, rankOneRightCLM, sub_eq_add_neg]; module

private theorem norm_ratioThirdCLM_le {a y : V} (hy : y ≠ 0) {C : ℝ} (hC : ‖a‖ ≤ C) :
    ‖ratioThirdCLM a y‖ ≤ 36 * C / ‖y‖ ^ 3 := by
  have hr : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hC0 : 0 ≤ C := (norm_nonneg a).trans hC
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  rw [ratioThirdCLM_apply]
  have hay := (abs_real_inner_le_norm a y).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg y))
  have hah := (abs_real_inner_le_norm a h).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg h))
  have hyh := abs_real_inner_le_norm y h
  have hsym : ∀ u : V,
      ‖rankOne a u + rankOne u a + ⟪a, u⟫_ℝ • ContinuousLinearMap.id ℝ V‖ ≤ 3 * (C * ‖u‖) := by
    intro u
    calc ‖rankOne a u + rankOne u a + ⟪a, u⟫_ℝ • ContinuousLinearMap.id ℝ V‖
        ≤ ‖rankOne a u‖ + ‖rankOne u a‖ + |⟪a, u⟫_ℝ| * ‖ContinuousLinearMap.id ℝ V‖ := by
          rw [← Real.norm_eq_abs, ← norm_smul]
          exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ C * ‖u‖ + ‖u‖ * C + (C * ‖u‖) * 1 := by
          gcongr
          · exact (norm_rankOne_le a u).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg u))
          · exact (norm_rankOne_le u a).trans (mul_le_mul_of_nonneg_left hC (norm_nonneg u))
          · exact (abs_real_inner_le_norm a u).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg u))
          · exact ContinuousLinearMap.norm_id_le
      _ = 3 * (C * ‖u‖) := by ring
  have ht1 : ‖(3 * ⟪y, h⟫_ℝ / ‖y‖ ^ 5) •
      (rankOne a y + rankOne y a + ⟪a, y⟫_ℝ • ContinuousLinearMap.id ℝ V)‖ ≤
      9 * C * ‖h‖ / ‖y‖ ^ 3 := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_pos (pow_pos hr 5)]
    calc 3 * |⟪y, h⟫_ℝ| / ‖y‖ ^ 5 *
          ‖rankOne a y + rankOne y a + ⟪a, y⟫_ℝ • ContinuousLinearMap.id ℝ V‖
        ≤ 3 * (‖y‖ * ‖h‖) / ‖y‖ ^ 5 * (3 * (C * ‖y‖)) := by gcongr; exact hsym y
      _ = 9 * C * ‖h‖ / ‖y‖ ^ 3 := by field_simp [hr.ne']; ring
  have ht2 : ‖(1 / ‖y‖ ^ 3) •
      (rankOne a h + rankOne h a + ⟪a, h⟫_ℝ • ContinuousLinearMap.id ℝ V)‖ ≤
      3 * C * ‖h‖ / ‖y‖ ^ 3 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos zero_lt_one (pow_pos hr 3))]
    calc (1 / ‖y‖ ^ 3) * ‖rankOne a h + rankOne h a + ⟪a, h⟫_ℝ • ContinuousLinearMap.id ℝ V‖
        ≤ (1 / ‖y‖ ^ 3) * (3 * (C * ‖h‖)) := by gcongr; exact hsym h
      _ = 3 * C * ‖h‖ / ‖y‖ ^ 3 := by ring
  have ht3 : ‖(3 * ⟪a, h⟫_ℝ / ‖y‖ ^ 5) • rankOne y y‖ ≤ 3 * C * ‖h‖ / ‖y‖ ^ 3 := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_pos (pow_pos hr 5)]
    calc 3 * |⟪a, h⟫_ℝ| / ‖y‖ ^ 5 * ‖rankOne y y‖
        ≤ 3 * (C * ‖h‖) / ‖y‖ ^ 5 * (‖y‖ * ‖y‖) := by gcongr; exact norm_rankOne_le y y
      _ = 3 * C * ‖h‖ / ‖y‖ ^ 3 := by field_simp [hr.ne']
  have ht4 : ‖(3 * ⟪a, y⟫_ℝ / ‖y‖ ^ 5) • (rankOne h y + rankOne y h)‖ ≤
      6 * C * ‖h‖ / ‖y‖ ^ 3 := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_pos (pow_pos hr 5)]
    calc 3 * |⟪a, y⟫_ℝ| / ‖y‖ ^ 5 * ‖rankOne h y + rankOne y h‖
        ≤ 3 * (C * ‖y‖) / ‖y‖ ^ 5 * (‖h‖ * ‖y‖ + ‖y‖ * ‖h‖) := by
          gcongr
          exact (norm_add_le _ _).trans (add_le_add (norm_rankOne_le h y) (norm_rankOne_le y h))
      _ = 6 * C * ‖h‖ / ‖y‖ ^ 3 := by field_simp [hr.ne']; ring
  have ht5 : ‖(15 * ⟪a, y⟫_ℝ * ⟪y, h⟫_ℝ / ‖y‖ ^ 7) • rankOne y y‖ ≤
      15 * C * ‖h‖ / ‖y‖ ^ 3 := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 15), abs_of_pos (pow_pos hr 7)]
    calc 15 * |⟪a, y⟫_ℝ| * |⟪y, h⟫_ℝ| / ‖y‖ ^ 7 * ‖rankOne y y‖
        ≤ 15 * (C * ‖y‖) * (‖y‖ * ‖h‖) / ‖y‖ ^ 7 * (‖y‖ * ‖y‖) := by
          gcongr; exact norm_rankOne_le y y
      _ = 15 * C * ‖h‖ / ‖y‖ ^ 3 := by field_simp [hr.ne']
  calc ‖ratioThirdOp a y h‖
      ≤ ‖_‖ + ‖_‖ + ‖_‖ + ‖_‖ + ‖_‖ :=
        (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl))
          le_rfl)
    _ ≤ 9 * C * ‖h‖ / ‖y‖ ^ 3 + 3 * C * ‖h‖ / ‖y‖ ^ 3 + 3 * C * ‖h‖ / ‖y‖ ^ 3 +
        6 * C * ‖h‖ / ‖y‖ ^ 3 + 15 * C * ‖h‖ / ‖y‖ ^ 3 :=
        add_le_add (add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4) ht5
    _ = 36 * C / ‖y‖ ^ 3 * ‖h‖ := by ring

/-- Bridge from subspace third-derivative bounds on a ball to `strictLipModRel` along
`supportManifold x`. -/
private theorem strictLipModRel_le_of_subspace_mvt {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EReal) (x : EuclideanSpace ℝ (Fin n))
    {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M)
    (T : EuclideanSpace ℝ (supportSet x) →
      (EuclideanSpace ℝ (supportSet x) →L[ℝ]
        (EuclideanSpace ℝ (supportSet x) →L[ℝ] EuclideanSpace ℝ (supportSet x))))
    (hgrad_diff : ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (supportSet x)) δ,
      DifferentiableAt ℝ (gradient (restrictedSlice F (supportSet x) x)) u)
    (hderiv : ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (supportSet x)) δ,
      HasFDerivAt (fun v ↦ fderiv ℝ (gradient (restrictedSlice F (supportSet x) x)) v) (T u) u)
    (hbound : ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (supportSet x)) δ, ‖T u‖ ≤ M) :
    strictLipModRel (fun z ↦ restrictedHess F (supportSet x) z) (supportManifold x) x ≤ M := by
  let S := supportSet x
  let H : EuclideanSpace ℝ S → (EuclideanSpace ℝ S →L[ℝ] EuclideanSpace ℝ S) :=
    fun v ↦ fderiv ℝ (gradient (restrictedSlice F S x)) v
  have hmvt : ∀ u₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ S) δ,
      ∀ u₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ S) δ,
        ‖H u₁ - H u₂‖ ≤ M * ‖u₁ - u₂‖ := fun u₁ hu₁ u₂ hu₂ ↦
    (convex_closedBall (0 : EuclideanSpace ℝ S) δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun u hu ↦ (hderiv u hu).hasFDerivWithinAt) hbound hu₂ hu₁
  refine strictLipModRel_le_of_ball_lipschitz hM hδ fun x₁ hx₁ x₂ hx₂ ↦ ?_
  have hsub : ∀ z ∈ supportManifold x, supportSet (z - x) ⊆ S := by
    intro z hz i hi
    rw [mem_supportSet_iff, PiLp.sub_apply] at hi
    by_contra hiS
    have hz0 : z.ofLp i = 0 := by
      by_contra hne
      have : i ∈ supportSet z := mem_supportSet_iff.2 hne
      rw [hz] at this; exact hiS this
    have hx0 : x.ofLp i = 0 := by by_contra hne; exact hiS (mem_supportSet_iff.2 hne)
    exact hi (by simp [hz0, hx0])
  have hhess_eq : ∀ z ∈ Metric.closedBall x δ ∩ supportManifold x,
      restrictedHess F S z = H (supportProj S (z - x)) := by
    intro z hz
    have hsz := hsub z hz.2
    have hemb : x + supportEmbed S (supportProj S (z - x)) = z := by
      rw [supportEmbed_supportProj_eq_self hsz, add_sub_cancel]
    have hu : supportProj S (z - x) ∈ Metric.closedBall (0 : EuclideanSpace ℝ S) δ := by
      rw [Metric.mem_closedBall, dist_zero_right, ← norm_supportEmbed S _,
        supportEmbed_supportProj_eq_self hsz]
      simpa [dist_eq_norm] using hz.1
    conv_lhs => rw [← hemb]
    rw [restrictedHess_def]
    have hfun : gradient (restrictedSlice F S (x + supportEmbed S (supportProj S (z - x)))) =
        (gradient (restrictedSlice F S x)) ∘
          (fun v : EuclideanSpace ℝ S ↦ supportProj S (z - x) + v) := by
      ext v
      have h1 := restrictedGrad_add_supportEmbed F S x (supportProj S (z - x) + v)
      have h2 := restrictedGrad_add_supportEmbed F S
        (x + supportEmbed S (supportProj S (z - x))) v
      rw [restrictedGrad_def] at h1 h2
      rw [← h2, Function.comp_apply, ← h1, map_add, add_assoc]
    have hshift : HasFDerivAt (fun v : EuclideanSpace ℝ S ↦ supportProj S (z - x) + v)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ S)) 0 :=
      (hasFDerivAt_id (0 : EuclideanSpace ℝ S)).const_add _
    rw [hfun, fderiv_comp (0 : EuclideanSpace ℝ S)
      (by simpa using hgrad_diff _ hu) hshift.differentiableAt,
      hshift.fderiv, ContinuousLinearMap.comp_id, add_zero]
  rw [dist_eq_norm, hhess_eq x₁ hx₁, hhess_eq x₂ hx₂, norm_sub_rev]
  have hu₁ : supportProj S (x₁ - x) ∈ Metric.closedBall (0 : EuclideanSpace ℝ S) δ := by
    rw [Metric.mem_closedBall, dist_zero_right, ← norm_supportEmbed S _,
      supportEmbed_supportProj_eq_self (hsub x₁ hx₁.2)]
    simpa [dist_eq_norm] using hx₁.1
  have hu₂ : supportProj S (x₂ - x) ∈ Metric.closedBall (0 : EuclideanSpace ℝ S) δ := by
    rw [Metric.mem_closedBall, dist_zero_right, ← norm_supportEmbed S _,
      supportEmbed_supportProj_eq_self (hsub x₂ hx₂.2)]
    simpa [dist_eq_norm] using hx₂.1
  calc ‖H (supportProj S (x₂ - x)) - H (supportProj S (x₁ - x))‖
      ≤ M * ‖supportProj S (x₂ - x) - supportProj S (x₁ - x)‖ := hmvt _ hu₂ _ hu₁
    _ = M * dist x₁ x₂ := by
      congr 1
      rw [dist_eq_norm, ← norm_supportEmbed S _, map_sub,
        supportEmbed_supportProj_eq_self (hsub x₂ hx₂.2),
        supportEmbed_supportProj_eq_self (hsub x₁ hx₁.2),
        sub_sub_sub_cancel_right, norm_sub_rev]

/-- Continuous-modulus subspace third-derivative bound for `strictLipModRel` along
`supportManifold x`. -/
theorem strictLipModRel_le_of_subspace_mvt_cont {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EReal) (x : EuclideanSpace ℝ (Fin n))
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (B : EuclideanSpace ℝ (supportSet x) → ℝ)
    (hB0 : 0 ≤ B 0) (hB_cont : ContinuousAt B 0)
    (T : EuclideanSpace ℝ (supportSet x) →
      EuclideanSpace ℝ (supportSet x) →L[ℝ]
        (EuclideanSpace ℝ (supportSet x) →L[ℝ] EuclideanSpace ℝ (supportSet x)))
    (hgrad_diff : ∀ u ∈ Metric.ball (0 : EuclideanSpace ℝ (supportSet x)) δ₀,
      DifferentiableAt ℝ (gradient (restrictedSlice F (supportSet x) x)) u)
    (hderiv : ∀ u ∈ Metric.ball (0 : EuclideanSpace ℝ (supportSet x)) δ₀,
      HasFDerivAt (fun v ↦ fderiv ℝ (gradient (restrictedSlice F (supportSet x) x)) v) (T u) u)
    (hbound : ∀ u ∈ Metric.ball (0 : EuclideanSpace ℝ (supportSet x)) δ₀, ‖T u‖ ≤ B u) :
    strictLipModRel (fun z ↦ restrictedHess F (supportSet x) z) (supportManifold x) x ≤ B 0 := by
  rw [← not_lt]
  intro hlt
  obtain ⟨M, hlt1, hlt2⟩ := exists_between hlt
  have hM_pos : 0 < M := lt_of_le_of_lt hB0 hlt1
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₀))
      (hB_cont.eventually (gt_mem_nhds hlt1)))
  have hsub :
      Metric.closedBall (0 : EuclideanSpace ℝ (supportSet x)) (δ₁ / 2) ⊆ Metric.ball 0 δ₁ :=
    Metric.closedBall_subset_ball (half_lt_self hδ₁)
  exact not_le_of_gt hlt2 (strictLipModRel_le_of_subspace_mvt F x (half_pos hδ₁) hM_pos.le T
    (fun u hu ↦ hgrad_diff u (hball₁ (hsub hu)).1)
    (fun u hu ↦ hderiv u (hball₁ (hsub hu)).1)
    (fun u hu ↦ (hbound u (hball₁ (hsub hu)).1).trans (hball₁ (hsub hu)).2.le))

end CalculusHelpers

/-! ### Appendix A Theorem 8 (`ℓ₁/ℓ₂`-Regularized Least Squares) and Missing-`λ` Erratum -/

section Theorem8

/-- Extended-real objective `F(x) = λ (‖x‖₁ / ‖x‖₂) + (1 / 2) ‖A x - b‖₂²` from Appendix A
Theorem 8. -/
@[expose] def l1DivL2LeastSquaresObj {m n : ℕ} (lam : ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  ((lam * ((∑ i, |x.ofLp i|) / ‖x‖) +
      (1 / 2) * ‖(WithLp.toLp 2 (A.mulVec x.ofLp)) - b‖ ^ 2 : ℝ) : EReal)

/-- Defining formula for `l1DivL2LeastSquaresObj`. -/
theorem l1DivL2LeastSquaresObj_def {m n : ℕ} (lam : ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    l1DivL2LeastSquaresObj lam A b x =
      ((lam * ((∑ i, |x.ofLp i|) / ‖x‖) +
          (1 / 2) * ‖(WithLp.toLp 2 (A.mulVec x.ofLp)) - b‖ ^ 2 : ℝ) : EReal) := rfl

/-- **Appendix A Theorem 8 (corrected with factor `λ`)**: for `λ > 0` and `x ≠ 0` with
`S = supp(x)`, the relative strict Hessian Lipschitz modulus of
`F(z) = λ (‖z‖₁ / ‖z‖₂) + (1 / 2) ‖A z - b‖₂²` at `x` along `M(x)` is at most
`36 λ √(‖x‖₀) / ‖x‖³`. -/
theorem l1_div_l2_leastSquares_strictLipModRel {m n : ℕ} {lam : ℝ}
    (hlam : 0 < lam) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    strictLipModRel
      (fun z ↦ restrictedHess (l1DivL2LeastSquaresObj lam A b) (supportSet x) z)
      (supportManifold x) x ≤
      36 * lam * Real.sqrt (supportCard x) / ‖x‖ ^ 3 := by
  set S := supportSet x
  let x₀ : EuclideanSpace ℝ S := supportProj S x
  have hx₀_emb : supportEmbed S x₀ = x :=
    supportEmbed_supportProj_eq_self (Subset.rfl)
  have hx₀_norm : ‖x₀‖ = ‖x‖ := by rw [← norm_supportEmbed S x₀, hx₀_emb]
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0; apply hx; rw [← hx₀_emb, h0, map_zero]
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hx; ext i; by_contra hne
    have : i ∈ S := mem_supportSet_iff.2 hne
    rw [hemp] at this; exact Finset.notMem_empty i this
  let a : EuclideanSpace ℝ S :=
    WithLp.toLp 2 fun i : S ↦ if 0 < x₀.ofLp i then (1 : ℝ) else -1
  have ha_norm : ‖a‖ = Real.sqrt (supportCard x) := by
    have hsq : ‖a‖ ^ 2 = (supportCard x : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ i : S, a.ofLp i ^ 2 = 1 := fun i ↦ by
        simp only [a]; split_ifs <;> norm_num
      simp [hterm, supportCard_def, S]
    rw [← hsq, Real.sqrt_sq (norm_nonneg a)]
  let δ_coord : ℝ := S.inf' hSne fun i ↦ |x.ofLp i|
  have hδ_coord : 0 < δ_coord := by
    rw [Finset.lt_inf'_iff]; intro i hi; exact abs_pos.2 (mem_supportSet_iff.1 hi)
  let δ₀ : ℝ := min (‖x₀‖ / 2) δ_coord
  have hδ₀ : 0 < δ₀ := lt_min (half_pos (norm_pos_iff.2 hx₀_ne)) hδ_coord
  let LA : EuclideanSpace ℝ S →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun u ↦ WithLp.toLp 2 (A.mulVec (supportEmbed S u).ofLp)
        map_add' := fun u₁ u₂ ↦ by ext i; simp [Matrix.mulVec_add]
        map_smul' := fun c u ↦ by ext i; simp [Matrix.mulVec_smul] }
  let c₀ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (A.mulVec x.ofLp) - b
  let Q : EuclideanSpace ℝ S →L[ℝ] EuclideanSpace ℝ S :=
    (ContinuousLinearMap.adjoint LA).comp LA
  let q₀ : EuclideanSpace ℝ S := ContinuousLinearMap.adjoint LA c₀
  let G : EuclideanSpace ℝ S → EuclideanSpace ℝ S :=
    fun u ↦ lam • ((1 / ‖x₀ + u‖) • a - (⟪a, x₀ + u⟫_ℝ / ‖x₀ + u‖ ^ 3) • (x₀ + u)) +
      (Q u + q₀)
  let H₀ : EuclideanSpace ℝ S → (EuclideanSpace ℝ S →L[ℝ] EuclideanSpace ℝ S) :=
    fun u ↦ lam • ratioHessOp a (x₀ + u) + Q
  let T : EuclideanSpace ℝ S →
      (EuclideanSpace ℝ S →L[ℝ] (EuclideanSpace ℝ S →L[ℝ] EuclideanSpace ℝ S)) :=
    fun u ↦ lam • ratioThirdCLM a (x₀ + u)
  have hu_ne : ∀ u ∈ Metric.ball (0 : EuclideanSpace ℝ S) δ₀, x₀ + u ≠ 0 := by
    intro u hu h0
    rw [Metric.mem_ball, dist_zero_right] at hu
    have hle : ‖x₀‖ ≤ ‖u‖ := by
      have : x₀ = -u := eq_neg_of_add_eq_zero_left h0
      rw [this, norm_neg]
    have : ‖u‖ < ‖x₀‖ / 2 := hu.trans_le (min_le_left _ _)
    linarith [norm_nonneg x₀]
  have hslice_eq : ∀ u ∈ Metric.ball (0 : EuclideanSpace ℝ S) δ₀,
      restrictedSlice (l1DivL2LeastSquaresObj lam A b) S x u =
        lam * (⟪a, x₀ + u⟫_ℝ / ‖x₀ + u‖) + (1 / 2) * ⟪LA u + c₀, LA u + c₀⟫_ℝ := by
    intro u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    simp only [restrictedSlice_def, l1DivL2LeastSquaresObj_def, EReal.toReal_coe]
    have hnorm_eq : ‖x + supportEmbed S u‖ = ‖x₀ + u‖ := by
      rw [← hx₀_emb, ← map_add, norm_supportEmbed]
    have hl1 : (∑ j : Fin n, |(x + supportEmbed S u).ofLp j|) = ⟪a, x₀ + u⟫_ℝ := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        refine (Finset.sum_bij (fun (i : S) _ ↦ i.1) (fun i _ ↦ i.2)
          (fun i _ j _ h ↦ Subtype.ext h)
          (fun j hj ↦ ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩)
          (fun i _ ↦ ?_)).symm
        have hcoord : (x + supportEmbed S u).ofLp i.1 = x₀.ofLp i + u.ofLp i := by
          simp [x₀, i.2]
        rw [hcoord, PiLp.add_apply]
        have hub : |u.ofLp i| < |x₀.ofLp i| := by
          calc |u.ofLp i| = ‖u.ofLp i‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖u‖ := PiLp.norm_apply_le u i
            _ < δ₀ := hu
            _ ≤ δ_coord := min_le_right _ _
            _ ≤ |x.ofLp i.1| := Finset.inf'_le _ i.2
            _ = |x₀.ofLp i| := rfl
        by_cases hpos : 0 < x₀.ofLp i
        · have hsum_pos : 0 < x₀.ofLp i + u.ofLp i := by
            rw [abs_of_pos hpos] at hub; linarith [neg_abs_le (u.ofLp i)]
          rw [abs_of_pos hsum_pos]; simp [a, hpos, mul_comm]
        · have hx_ne : x₀.ofLp i ≠ 0 := mem_supportSet_iff.1 i.2
          have hneg : x₀.ofLp i < 0 := lt_of_le_of_ne (not_lt.1 hpos) hx_ne
          have hsum_neg : x₀.ofLp i + u.ofLp i < 0 := by
            rw [abs_of_neg hneg] at hub; linarith [le_abs_self (u.ofLp i)]
          rw [abs_of_neg hsum_neg]; simp [a, hpos, mul_comm]
      · intro j _ hjS
        have hx0 : x.ofLp j = 0 := by
          by_contra hne; exact hjS (mem_supportSet_iff.2 hne)
        simp [hx0, supportEmbed_apply_notMem u hjS]
    have hquad : ‖(WithLp.toLp 2 (A.mulVec (x + supportEmbed S u).ofLp)) - b‖ ^ 2 =
        ⟪LA u + c₀, LA u + c₀⟫_ℝ := by
      have hvec : (WithLp.toLp 2 (A.mulVec (x + supportEmbed S u).ofLp)) - b = LA u + c₀ := by
        ext j
        have hadd : (x + supportEmbed S u).ofLp = x.ofLp + (supportEmbed S u).ofLp := rfl
        rw [hadd, Matrix.mulVec_add]
        simp only [LA, c₀, PiLp.sub_apply, PiLp.add_apply, Pi.add_apply,
          LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
        ring
      rw [hvec, real_inner_self_eq_norm_sq]
    rw [hnorm_eq, hl1, hquad]
  have hfderiv1 : ∀ u ∈ Metric.ball (0 : EuclideanSpace ℝ S) δ₀,
      HasFDerivAt (restrictedSlice (l1DivL2LeastSquaresObj lam A b) S x)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ S) (G u)) u := by
    intro u hu
    have hshift : HasFDerivAt (fun v : EuclideanSpace ℝ S ↦ x₀ + v)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ S)) u := (hasFDerivAt_id u).const_add x₀
    have haff : HasFDerivAt (fun v : EuclideanSpace ℝ S ↦ LA v + c₀) LA u :=
      LA.hasFDerivAt.add_const c₀
    have hquad : HasFDerivAt (fun v : EuclideanSpace ℝ S ↦ (1 / 2 : ℝ) * ⟪LA v + c₀, LA v + c₀⟫_ℝ)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ S) (Q u + q₀)) u := by
      have hQq : Q u + q₀ = ContinuousLinearMap.adjoint LA (LA u + c₀) := by
        simp [Q, q₀, map_add]
      convert (haff.inner ℝ haff).const_mul (1 / 2 : ℝ) using 1
      ext h; rw [hQq]
      simp only [smul_apply, ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
        fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, smul_eq_mul,
        ContinuousLinearMap.adjoint_inner_left]
      linarith [real_inner_comm (LA u + c₀) (LA h)]
    refine ((((hasFDerivAt_ratio a (hu_ne u hu)).comp u hshift).const_mul lam).add
      hquad).congr_of_eventuallyEq
      (by filter_upwards [Metric.isOpen_ball.mem_nhds hu] with v hv; exact hslice_eq v hv)
      |>.congr_fderiv ?_
    ext h
    simp only [G, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, InnerProductSpace.toDual_apply_apply, inner_add_left,
      inner_smul_left, conj_trivial, smul_eq_mul]
  have hgrad_eq : ∀ u ∈ Metric.ball (0 : EuclideanSpace ℝ S) δ₀,
      gradient (restrictedSlice (l1DivL2LeastSquaresObj lam A b) S x) u = G u := fun u hu ↦ by
    rw [gradient, (hfderiv1 u hu).fderiv, LinearIsometryEquiv.symm_apply_apply]
  have hfderiv2 : ∀ u ∈ Metric.ball (0 : EuclideanSpace ℝ S) δ₀, HasFDerivAt G (H₀ u) u := by
    intro u hu
    have hshift : HasFDerivAt (fun v : EuclideanSpace ℝ S ↦ x₀ + v)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ S)) u := (hasFDerivAt_id u).const_add x₀
    refine ((((hasFDerivAt_ratio_grad a (hu_ne u hu)).comp u hshift).const_smul lam).add
      (Q.hasFDerivAt.add_const q₀)).congr_fderiv ?_
    ext h; simp [H₀]
  have hhess_eq : ∀ u ∈ Metric.ball (0 : EuclideanSpace ℝ S) δ₀,
      fderiv ℝ (gradient (restrictedSlice (l1DivL2LeastSquaresObj lam A b) S x)) u = H₀ u := by
    intro u hu
    have hev : gradient (restrictedSlice (l1DivL2LeastSquaresObj lam A b) S x) =ᶠ[nhds u] G := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hu] with v hv; exact hgrad_eq v hv
    rw [hev.fderiv_eq, (hfderiv2 u hu).fderiv]
  have hfderiv3 : ∀ u ∈ Metric.ball (0 : EuclideanSpace ℝ S) δ₀,
      HasFDerivAt
        (fun v ↦ fderiv ℝ (gradient (restrictedSlice (l1DivL2LeastSquaresObj lam A b) S x)) v)
        (T u) u := by
    intro u hu
    have hshift : HasFDerivAt (fun v : EuclideanSpace ℝ S ↦ x₀ + v)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ S)) u := (hasFDerivAt_id u).const_add x₀
    have hev : (fun v ↦ fderiv ℝ
        (gradient (restrictedSlice (l1DivL2LeastSquaresObj lam A b) S x)) v) =ᶠ[nhds u] H₀ := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hu] with v hv; exact hhess_eq v hv
    refine (((((hasFDerivAt_ratioHessOp a (hu_ne u hu)).comp u hshift).const_smul lam).add_const
      Q).congr_of_eventuallyEq hev).congr_fderiv ?_
    ext h; simp [T]
  let B : EuclideanSpace ℝ S → ℝ :=
    fun u ↦ 36 * lam * Real.sqrt (supportCard x) / ‖x₀ + u‖ ^ 3
  have hB0 : B 0 = 36 * lam * Real.sqrt (supportCard x) / ‖x‖ ^ 3 := by simp [B, hx₀_norm]
  rw [← hB0]
  refine strictLipModRel_le_of_subspace_mvt_cont (l1DivL2LeastSquaresObj lam A b) x hδ₀ B
    (by dsimp [B]; positivity) ?_ T
    (fun u hu ↦ (hfderiv2 u hu).differentiableAt.congr_of_eventuallyEq (by
      filter_upwards [Metric.isOpen_ball.mem_nhds hu] with v hv; exact hgrad_eq v hv))
    hfderiv3
    (fun u hu ↦ by
      dsimp [B]
      simp only [T, norm_smul, Real.norm_eq_abs, abs_of_pos hlam]
      calc lam * ‖ratioThirdCLM a (x₀ + u)‖
          ≤ lam * (36 * Real.sqrt (supportCard x) / ‖x₀ + u‖ ^ 3) :=
            mul_le_mul_of_nonneg_left (norm_ratioThirdCLM_le (hu_ne u hu) ha_norm.le) hlam.le
        _ = 36 * lam * Real.sqrt (supportCard x) / ‖x₀ + u‖ ^ 3 := by ring)
  refine continuousAt_const.div ((continuous_const.add continuous_id).norm.pow 3).continuousAt ?_
  simpa [hx₀_norm] using pow_ne_zero 3 (norm_ne_zero_iff.2 hx)

/-- **Erratum counterexample for Appendix A Theorem 8 (line 3162)**: omitting the factor `λ` in
`36 √(‖x‖₀) / ‖x‖³` fails on `ℝ²` at `x = (1, 1)ᵀ`, `A = 0`, `b = 0`, and `λ = 100`. -/
theorem errata_l1_div_l2_missing_lambda :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let lam : ℝ := 100
    0 < lam ∧ x ≠ 0 ∧
      36 * Real.sqrt (supportCard x) / ‖x‖ ^ 3 <
        strictLipModRel
          (fun z ↦ restrictedHess (l1DivL2LeastSquaresObj lam (0 : Matrix (Fin 1) (Fin 2) ℝ) 0)
            (supportSet x) z)
          (supportManifold x) x := by
  intro x lam
  have hx_ne : x ≠ 0 := by
    intro h0; have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0
    norm_num [x] at this
  have hsupp : supportSet x = Finset.univ := by ext i; fin_cases i <;> simp [x]
  have hcard : supportCard x = 2 := by simp [supportCard_def, hsupp]
  have hx_norm : ‖x‖ = Real.sqrt 2 := by
    have hsq : ‖x‖ ^ 2 = 2 := by simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, x]; norm_num
    rw [← hsq, Real.sqrt_sq (norm_nonneg x)]
  have hclaimed : 36 * Real.sqrt (supportCard x) / ‖x‖ ^ 3 = 18 := by
    rw [hcard, hx_norm]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpos : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
    calc 36 * Real.sqrt 2 / Real.sqrt 2 ^ 3
        = 36 * Real.sqrt 2 / (Real.sqrt 2 ^ 2 * Real.sqrt 2) := by ring
      _ = 36 * Real.sqrt 2 / (2 * Real.sqrt 2) := by rw [hsq]
      _ = 18 := by field_simp [hpos]; ring
  refine ⟨by norm_num, hx_ne, ?_⟩
  rw [hclaimed]
  set F := l1DivL2LeastSquaresObj lam (0 : Matrix (Fin 1) (Fin 2) ℝ) 0
  set S := supportSet x
  let a : EuclideanSpace ℝ S := WithLp.toLp 2 fun _ : S ↦ (1 : ℝ)
  let v : EuclideanSpace ℝ S := WithLp.toLp 2 fun i : S ↦ if i.1 = 0 then (1 : ℝ) else -1
  have ha_norm : ‖a‖ = Real.sqrt 2 := by
    have hsq : ‖a‖ ^ 2 = 2 := by simp [EuclideanSpace.norm_sq_eq, a, S, hsupp]
    rw [← hsq, Real.sqrt_sq (norm_nonneg a)]
  have hv_norm : ‖v‖ = Real.sqrt 2 := by
    have hsq : ‖v‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ i : S, v.ofLp i ^ 2 = 1 := fun i ↦ by simp only [v]; split_ifs <;> norm_num
      simp [hterm, S, hsupp]
    rw [← hsq, Real.sqrt_sq (norm_nonneg v)]
  have hhess_pos : ∀ z : EuclideanSpace ℝ (Fin 2), 0 < z.ofLp 0 → 0 < z.ofLp 1 →
      restrictedHess F S z = lam • ratioHessOp a (supportProj S z) := by
    intro z hz0 hz1
    have hz_ne : supportProj S z ≠ 0 := by
      intro h0
      have := congr_arg (fun w : EuclideanSpace ℝ S ↦ w.ofLp ⟨0, by simp [S, hsupp]⟩) h0
      simp only [supportProj_apply, PiLp.zero_apply] at this; linarith
    have h0_mem : (0 : Fin 2) ∈ S := by simp [S, hsupp]
    have h1_mem : (1 : Fin 2) ∈ S := by simp [S, hsupp]
    let r := min (z.ofLp 0 / 2) (z.ofLp 1 / 2)
    have hr : 0 < r := lt_min (half_pos hz0) (half_pos hz1)
    have hslice : ∀ u ∈ Metric.ball (0 : EuclideanSpace ℝ S) r,
        restrictedSlice F S z u = lam * (⟪a, supportProj S z + u⟫_ℝ / ‖supportProj S z + u‖) := by
      intro u hu; rw [Metric.mem_ball, dist_zero_right] at hu
      have hu0 : |u.ofLp ⟨0, h0_mem⟩| < z.ofLp 0 / 2 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u ⟨0, h0_mem⟩).trans_lt
          (hu.trans_le (min_le_left _ _))
      have hu1 : |u.ofLp ⟨1, h1_mem⟩| < z.ofLp 1 / 2 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u ⟨1, h1_mem⟩).trans_lt
          (hu.trans_le (min_le_right _ _))
      have hp0 : 0 < (z + supportEmbed S u).ofLp 0 := by
        simp only [PiLp.add_apply, supportEmbed_apply_mem u h0_mem]
        linarith [neg_abs_le (u.ofLp ⟨0, h0_mem⟩)]
      have hp1 : 0 < (z + supportEmbed S u).ofLp 1 := by
        simp only [PiLp.add_apply, supportEmbed_apply_mem u h1_mem]
        linarith [neg_abs_le (u.ofLp ⟨1, h1_mem⟩)]
      simp only [restrictedSlice_def, F, l1DivL2LeastSquaresObj_def, EReal.toReal_coe,
        Matrix.zero_mulVec, WithLp.toLp_zero, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, add_zero]
      have hnorm_z : ‖z + supportEmbed S u‖ = ‖supportProj S z + u‖ := by
        have hzs : supportEmbed S (supportProj S z) = z := by
          rw [hsupp]; exact supportEmbed_supportProj_eq_self (Finset.subset_univ _)
        conv_lhs => rw [← hzs, ← map_add, norm_supportEmbed]
      have hl1_z : (∑ i : Fin 2, |(z + supportEmbed S u).ofLp i|) = ⟪a, supportProj S z + u⟫_ℝ := by
        rw [Fin.sum_univ_two, abs_of_pos hp0, abs_of_pos hp1]
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        have hunivS : (Finset.univ : Finset S) = insert ⟨0, h0_mem⟩ {⟨1, h1_mem⟩} := by
          ext ⟨i, hi⟩; fin_cases i <;> simp
        rw [hunivS, Finset.sum_insert (by simp), Finset.sum_singleton]
        simp [a, supportEmbed_apply_mem u h0_mem, supportEmbed_apply_mem u h1_mem, mul_comm]
      rw [hnorm_z, hl1_z]
    have hopen_ne : {u : EuclideanSpace ℝ S | supportProj S z + u ≠ 0} ∈ nhds 0 :=
      (continuous_const.add continuous_id).isOpen_preimage _ isOpen_ne |>.mem_nhds
        (by simpa using hz_ne)
    let gfun : EuclideanSpace ℝ S → EuclideanSpace ℝ S :=
      fun u ↦ lam • ((1 / ‖supportProj S z + u‖) • a -
        (⟪a, supportProj S z + u⟫_ℝ / ‖supportProj S z + u‖ ^ 3) • (supportProj S z + u))
    have hgrad_ev : gradient (restrictedSlice F S z) =ᶠ[nhds (0 : EuclideanSpace ℝ S)] gfun := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr), hopen_ne] with u hu hne
      have h1 := (((hasFDerivAt_ratio a hne).comp u
        ((hasFDerivAt_id u).const_add (supportProj S z))).const_mul lam).congr_of_eventuallyEq
        (by filter_upwards [Metric.isOpen_ball.mem_nhds hu] with w hw; exact hslice w hw)
      rw [gradient, h1.fderiv]; ext w; simp [gfun, smul_eq_mul]
    have hrat0 : HasFDerivAt (fun w ↦ (1 / ‖w‖) • a - (⟪a, w⟫_ℝ / ‖w‖ ^ 3) • w)
        (ratioHessOp a (supportProj S z)) (supportProj S z + 0) := by
      simpa using hasFDerivAt_ratio_grad a hz_ne
    rw [restrictedHess_def, hgrad_ev.fderiv_eq]
    exact ((hrat0.comp 0 ((hasFDerivAt_id (0 : EuclideanSpace ℝ S)).const_add
      (supportProj S z))).const_smul lam).fderiv
  clear_value F
  have hne_set :
      (relLipConstSet (fun z ↦ restrictedHess F S z) (supportManifold x) x).Nonempty := by
    let M₀ : ℝ := 100 * (36 * Real.sqrt 2 / (1 / 2 : ℝ) ^ 3)
    have hball_pos : ∀ z ∈ Metric.closedBall x (1 / 2), 0 < z.ofLp 0 ∧ 0 < z.ofLp 1 := by
      intro z hz
      have h0 : |z.ofLp 0 - x.ofLp 0| ≤ 1 / 2 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (z - x) 0).trans (by simpa [dist_eq_norm] using hz)
      have h1 : |z.ofLp 1 - x.ofLp 1| ≤ 1 / 2 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (z - x) 1).trans (by simpa [dist_eq_norm] using hz)
      simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      exact ⟨by linarith [neg_abs_le (z.ofLp 0 - 1)], by linarith [neg_abs_le (z.ofLp 1 - 1)]⟩
    have hw_lb : ∀ w ∈ Metric.closedBall (supportProj S x) (1 / 2), (1 / 2 : ℝ) ≤ ‖w‖ := by
      intro w hw
      have h0 : |w.ofLp ⟨0, by simp [S, hsupp]⟩ - (supportProj S x).ofLp ⟨0, by simp [S, hsupp]⟩| ≤
          1 / 2 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (w - supportProj S x)
          ⟨0, by simp [S, hsupp]⟩).trans (by simpa [dist_eq_norm] using hw)
      simp only [supportProj_apply, x, Matrix.cons_val_zero] at h0
      have hw0 : (1 / 2 : ℝ) ≤ |w.ofLp ⟨0, by simp [S, hsupp]⟩| := by
        linarith [neg_abs_le (w.ofLp ⟨0, by simp [S, hsupp]⟩ - 1),
          le_abs_self (w.ofLp ⟨0, by simp [S, hsupp]⟩)]
      exact hw0.trans (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w ⟨0, by simp [S, hsupp]⟩)
    have hmvt : ∀ w₁ ∈ Metric.closedBall (supportProj S x) (1 / 2),
        ∀ w₂ ∈ Metric.closedBall (supportProj S x) (1 / 2),
          ‖lam • ratioHessOp a w₁ - lam • ratioHessOp a w₂‖ ≤ M₀ * ‖w₁ - w₂‖ :=
      fun w₁ hw₁ w₂ hw₂ ↦
        (convex_closedBall (supportProj S x) (1 / 2)).norm_image_sub_le_of_norm_hasFDerivWithin_le
          (f := fun w ↦ lam • ratioHessOp a w) (f' := fun w ↦ lam • ratioThirdCLM a w) (C := M₀)
        (fun w hw ↦ ((hasFDerivAt_ratioHessOp a (norm_pos_iff.1
          (lt_of_lt_of_le (by norm_num) (hw_lb w hw)))).const_smul lam).hasFDerivWithinAt)
        (fun w hw ↦ by
          dsimp [M₀]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < lam)]
          exact mul_le_mul_of_nonneg_left ((norm_ratioThirdCLM_le
            (norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) (hw_lb w hw))) ha_norm.le).trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity)
              (pow_le_pow_left₀ (by norm_num) (hw_lb w hw) 3))) (by norm_num))
        hw₂ hw₁
    refine ⟨M₀, by positivity, 1 / 2, by norm_num, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
    have hpz : ∀ z ∈ Metric.closedBall x (1 / 2),
        supportProj S z ∈ Metric.closedBall (supportProj S x) (1 / 2) := by
      intro z hz
      rw [Metric.mem_closedBall, dist_eq_norm, ← map_sub, ← norm_supportEmbed S _,
        supportEmbed_supportProj_eq_self (by rw [hsupp]; exact Finset.subset_univ _)]
      simpa [dist_eq_norm] using hz
    dsimp only; rw [dist_eq_norm, hhess_pos z₁ (hball_pos z₁ hz₁.1).1 (hball_pos z₁ hz₁.1).2,
      hhess_pos z₂ (hball_pos z₂ hz₂.1).1 (hball_pos z₂ hz₂.1).2]
    refine (hmvt _ (hpz z₁ hz₁.1) _ (hpz z₂ hz₂.1)).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [dist_eq_norm, ← map_sub, ← norm_supportEmbed S _,
      supportEmbed_supportProj_eq_self (by rw [hsupp]; exact Finset.subset_univ _)]
  refine (by norm_num : (18 : ℝ) < 25).trans_le (le_csInf hne_set fun M hM ↦ ?_)
  obtain ⟨hM0, δ, hδ, hlip⟩ := hM
  let t : ℝ := min (δ / 2) (1 / 4)
  have ht_pos : 0 < t := lt_min (half_pos hδ) (by norm_num)
  have ht_le_δ : t * 2 ≤ δ := by linarith [min_le_left (δ / 2) (1 / 4)]
  have ht_le_quarter : t ≤ 1 / 4 := min_le_right _ _
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 + t, 1 - t]
  have hy0 : 0 < y.ofLp 0 := by simp [y]; linarith
  have hy1 : 0 < y.ofLp 1 := by simp [y]; linarith
  have hy_man : y ∈ supportManifold x := by
    rw [mem_supportManifold_iff]; change supportSet y = S; rw [hsupp]
    ext i; fin_cases i <;> simp [hy0.ne', hy1.ne']
  have hy_dist : ‖y - x‖ = t * Real.sqrt 2 := by
    have hsq : ‖y - x‖ ^ 2 = (t * Real.sqrt 2) ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs,
        sq_abs, y, x, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
    have hpos : 0 ≤ t * Real.sqrt 2 := mul_nonneg ht_pos.le (Real.sqrt_nonneg _)
    nlinarith [norm_nonneg (y - x)]
  have hy_ball : y ∈ Metric.closedBall x δ := by
    rw [Metric.mem_closedBall, dist_eq_norm, hy_dist]
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    nlinarith
  have hdiff_le : ‖restrictedHess F S y - restrictedHess F S x‖ ≤ M * (t * Real.sqrt 2) := by
    rw [← dist_eq_norm, ← hy_dist, ← dist_eq_norm]
    exact hlip y ⟨hy_ball, hy_man⟩ x
      ⟨Metric.mem_closedBall_self hδ.le, self_mem_supportManifold x⟩
  let py : EuclideanSpace ℝ S := supportProj S y
  let px : EuclideanSpace ℝ S := supportProj S x
  have hsumS :
      ∀ f : S → ℝ, ∑ i : S, f i = f ⟨0, by simp [S, hsupp]⟩ + f ⟨1, by simp [S, hsupp]⟩ := by
    intro f
    have h01 : (⟨0, by simp [S, hsupp]⟩ : S) ≠ ⟨1, by simp [S, hsupp]⟩ := by intro h; cases h
    have hunivS :
        (Finset.univ : Finset S) = insert ⟨0, by simp [S, hsupp]⟩ {⟨1, by simp [S, hsupp]⟩} := by
      ext ⟨i, hi⟩; fin_cases i <;> simp
    rw [hunivS, Finset.sum_insert (by simp [h01]), Finset.sum_singleton]
  have hav : ⟪a, v⟫_ℝ = 0 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]; rw [hsumS]; simp [a, v]
  have hva : ⟪v, a⟫_ℝ = 0 := by rw [real_inner_comm, hav]
  have haa : ⟪a, a⟫_ℝ = 2 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]; rw [hsumS]; simp [a]; norm_num
  have hapx : ⟪a, px⟫_ℝ = 2 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [hsumS]; simp [a, px, x]; norm_num
  have hpxv : ⟪px, v⟫_ℝ = 0 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]; rw [hsumS]; simp [px, x, v]
  have hapy : ⟪a, py⟫_ℝ = 2 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [hsumS]; simp [a, py, y]; ring
  have hpya : ⟪py, a⟫_ℝ = 2 := by rw [real_inner_comm, hapy]
  have hpyv : ⟪py, v⟫_ℝ = 2 * t := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [hsumS]; simp [py, y, v]; ring
  have hpy_sq : ‖py‖ ^ 2 = 2 + 2 * t ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, hsumS]
    simp only [py, supportProj_apply, y, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    ring
  have hpy_nonneg : 0 ≤ ‖py‖ := norm_nonneg py
  have hquad_x : ⟪ratioHessOp a px v, a⟫_ℝ = 0 := by
    simp only [ratioHessOp, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      rankOne_apply, inner_add_left, inner_smul_left, conj_trivial, hav, hva, hapx, hpxv]
    ring
  have hquad_y : ⟪ratioHessOp a py v, a⟫_ℝ = t * (-4 / ‖py‖ ^ 3 + 24 / ‖py‖ ^ 5) := by
    simp only [ratioHessOp, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      rankOne_apply, inner_add_left, inner_smul_left, conj_trivial, hav, hva, haa, hapy, hpya, hpyv]
    ring
  have hpair_ge : 100 * t ≤ ⟪(restrictedHess F S y - restrictedHess F S x) v, a⟫_ℝ := by
    rw [hhess_pos y hy0 hy1, hhess_pos x (by norm_num [x]) (by norm_num [x]),
      sub_apply, smul_apply, smul_apply, inner_sub_left,
      inner_smul_left, inner_smul_left, conj_trivial]
    change 100 * t ≤ lam * ⟪ratioHessOp a py v, a⟫_ℝ - lam * ⟪ratioHessOp a px v, a⟫_ℝ
    rw [hquad_x, hquad_y]
    simp only [lam, mul_zero, sub_zero]
    generalize hr : ‖py‖ = r at hpy_sq hpy_nonneg
    clear_value x lam S a v y py px t
    have hr_pos : 0 < r :=
      lt_of_le_of_ne hpy_nonneg (Ne.symm (sq_pos_iff.1 (by rw [hpy_sq]; positivity)))
    have ht_sq : t ^ 2 ≤ 1 / 16 :=
      (pow_le_pow_left₀ ht_pos.le ht_le_quarter 2).trans (by norm_num)
    have hr2_lt : r ^ 2 < 9 / 4 := by linarith [hpy_sq, ht_sq]
    have hr_lt2 : r < 2 := by nlinarith [sq_nonneg (r - 2), hr2_lt, hpy_nonneg]
    have hr5_le : r ^ 5 + 4 * r ^ 2 ≤ 24 := by
      have hr4 : r ^ 4 < 81 / 16 := by
        calc r ^ 4 = r ^ 2 * r ^ 2 := by ring
          _ < (9 / 4) * (9 / 4) := mul_self_lt_mul_self (sq_nonneg r) hr2_lt
          _ = 81 / 16 := by norm_num
      have hr5 : r ^ 5 ≤ 81 / 8 := by
        calc r ^ 5 = r ^ 4 * r := by ring
          _ ≤ (81 / 16) * 2 := mul_le_mul hr4.le hr_lt2.le hr_pos.le (by norm_num)
          _ = 81 / 8 := by norm_num
      linarith
    have hcoeff_ge1 : 1 ≤ -4 / r ^ 3 + 24 / r ^ 5 := by
      refine sub_nonneg.1 ?_
      have hrew : -4 / r ^ 3 + 24 / r ^ 5 - 1 = (24 - (r ^ 5 + 4 * r ^ 2)) / r ^ 5 := by
        field_simp [hr_pos.ne']; ring
      rw [hrew]
      exact div_nonneg (by linarith) (pow_nonneg hr_pos.le 5)
    calc 100 * t = 100 * (t * 1) := by ring
      _ ≤ 100 * (t * (-4 / r ^ 3 + 24 / r ^ 5)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcoeff_ge1 ht_pos.le) (by norm_num)
  have hpair_le : ⟪(restrictedHess F S y - restrictedHess F S x) v, a⟫_ℝ ≤ 4 * M * t := by
    calc ⟪(restrictedHess F S y - restrictedHess F S x) v, a⟫_ℝ
        ≤ ‖(restrictedHess F S y - restrictedHess F S x) v‖ * ‖a‖ := real_inner_le_norm _ _
      _ ≤ (‖restrictedHess F S y - restrictedHess F S x‖ * ‖v‖) * ‖a‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg a)
      _ ≤ (M * (t * Real.sqrt 2) * Real.sqrt 2) * Real.sqrt 2 := by
          rw [hv_norm, ha_norm]; gcongr
      _ = M * t * (Real.sqrt 2 ^ 2 * Real.sqrt 2) := by ring
      _ = M * t * (2 * Real.sqrt 2) := by rw [Real.sq_sqrt (by norm_num)]
      _ ≤ M * t * (2 * 2) := by
          have hsqrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsqrt2 (by norm_num)) (mul_nonneg hM0 ht_pos.le)
      _ = 4 * M * t := by ring
  generalize hpair_val : ⟪(restrictedHess F S y - restrictedHess F S x) v, a⟫_ℝ = pairVal
    at hpair_ge hpair_le
  exact le_of_mul_le_mul_right (by linarith [hpair_ge, hpair_le] : 25 * t ≤ M * t) ht_pos

end Theorem8

end Papers.arxiv_2606_24600

