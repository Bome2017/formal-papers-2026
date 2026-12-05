module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xin Nie, "(In)finiteness of slopes for Monge-Ampère equations at flat boundary pieces",
arXiv:2610.12165, https://arxiv.org/abs/2610.12165. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Analysis.Convex.MongeAmpere.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Convex.Function.Topology
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Explicit Monge–Ampère Barriers and Matrix Schur-Complement Criteria

Formalization of Section 5.1
of Xin Nie, *(In)finiteness of slopes for Monge-Ampère equations at flat boundary pieces*
(arXiv:2610.12165), with convexity and Aleksandrov Monge–Ampère measure bridges.

## Main declarations

* `Papers.arxiv_2610_12165.det_fromBlocks_symm`,
  `Papers.arxiv_2610_12165.posDef_fromBlocks_iff`,
  `Papers.arxiv_2610_12165.det_smul_add_smul_vecMulVec`,
  `Papers.arxiv_2610_12165.posDef_smul_add_smul_vecMulVec_iff`:
  Schur-complement determinant and positive-definiteness criteria for block and rank-one updates.
* `Papers.arxiv_2610_12165.barrierOne`, `Papers.arxiv_2610_12165.barrierOne_def`,
  `Papers.arxiv_2610_12165.barrierOne_apply`,
  `Papers.arxiv_2610_12165.exists_barrierOne_hessian_posDef_and_det_le`,
  `Papers.arxiv_2610_12165.convexOn_barrierOne`,
  `Papers.arxiv_2610_12165.withDensity_le_mongeAmpereMeasure_barrierOne`,
  `Papers.arxiv_2610_12165.exists_barrierOne`:
  Pogorelov-type barrier `(‖y‖ ^ 2 + Λ) * ‖z‖ ^ β`.
* `Papers.arxiv_2610_12165.barrierTwo`, `Papers.arxiv_2610_12165.barrierTwo_def`,
  `Papers.arxiv_2610_12165.barrierTwo_apply`,
  `Papers.arxiv_2610_12165.contDiffAt_top_barrierTwo`,
  `Papers.arxiv_2610_12165.exists_barrierTwo_hessian_posDef_and_det_le`,
  `Papers.arxiv_2610_12165.convexOn_barrierTwo`,
  `Papers.arxiv_2610_12165.withDensity_le_mongeAmpereMeasure_barrierTwo`,
  `Papers.arxiv_2610_12165.exists_barrierTwo`:
  coordinate-product barrier `(‖y‖ ^ 2 - Λ) * (∏ i, z i) ^ γ`.

## Source correspondence

* `Infiniteness_of_slopes.tex`, Section 5.1 (lines 1138–1299):
  `\label{lemma_LA}`, and `\label{lemma_barrier2}`.

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2610_12165

open Matrix
open scoped Matrix

/-- Schur-complement determinant formula for a `2 × 2` block matrix whose off-diagonal blocks are
transposes of each other, when the top-left block is invertible. -/
theorem det_fromBlocks_symm {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {C : Matrix κ κ ℝ} (hdet : A.det ≠ 0) :
    (Matrix.fromBlocks A B Bᵀ C).det = A.det * (C - Bᵀ * A⁻¹ * B).det := by
  let _ : Invertible A := invertibleOfIsUnitDet A (isUnit_iff_ne_zero.2 hdet)
  rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv]

/-- A `2 × 2` block matrix with transpose-matched off-diagonal blocks `B` and `Bᵀ` is positive
definite if and only if its top-left block `A` and Schur complement `C - Bᵀ * A⁻¹ * B` are both
positive definite. -/
theorem posDef_fromBlocks_iff {ι κ : Type*} [Fintype ι] [Finite κ] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {C : Matrix κ κ ℝ} :
    (Matrix.fromBlocks A B Bᵀ C).PosDef ↔ A.PosDef ∧ (C - Bᵀ * A⁻¹ * B).PosDef := by
  classical
  have _ : Fintype κ := Fintype.ofFinite κ
  constructor
  · intro hM
    have hA : A.PosDef := hM.submatrix Sum.inl_injective
    let _ : Invertible A := hA.isUnit.invertible
    have hS_semi : (C - Bᵀ * A⁻¹ * B).PosSemidef := by
      simpa [conjTranspose_eq_transpose_of_trivial] using (PosDef.fromBlocks₁₁ B C hA).1
        (by simpa [conjTranspose_eq_transpose_of_trivial] using hM.posSemidef)
    have hdet : A.det * (C - Bᵀ * A⁻¹ * B).det ≠ 0 := by
      rw [← det_fromBlocks_symm hA.det_pos.ne']; exact hM.det_pos.ne'
    exact ⟨hA, hS_semi.posDef_iff_det_ne_zero.2 (right_ne_zero_of_mul hdet)⟩
  · rintro ⟨hA, hS⟩
    let _ : Invertible A := hA.isUnit.invertible
    have hM_semi : (Matrix.fromBlocks A B Bᵀ C).PosSemidef := by
      simpa [conjTranspose_eq_transpose_of_trivial] using (PosDef.fromBlocks₁₁ B C hA).2
        (by simpa [conjTranspose_eq_transpose_of_trivial] using hS.posSemidef)
    exact hM_semi.posDef_iff_det_ne_zero.2 <| by
      rw [det_fromBlocks_symm hA.det_pos.ne']; exact (mul_pos hA.det_pos hS.det_pos).ne'

/-- Determinant of a rank-one perturbation `p • A + q • vecMulVec v v` of an invertible matrix
`A` on a nonempty finite index type. -/
theorem det_smul_add_smul_vecMulVec {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hdet : A.det ≠ 0) (p q : ℝ) (v : ι → ℝ) :
    (p • A + q • Matrix.vecMulVec v v).det =
      p ^ (Fintype.card ι - 1) * (p + q * (v ⬝ᵥ (A⁻¹ *ᵥ v))) * A.det := by
  by_cases hp : p = 0
  · subst hp
    by_cases hcard : Fintype.card ι = 1
    · obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.1 hcard
      let _ : Unique ι := ⟨⟨i₀⟩, hi₀⟩
      have hAi : A⁻¹ default default * A default default = 1 := by
        have h00 := congrFun (congrFun (Matrix.mul_nonsing_inv A
          (isUnit_iff_ne_zero.2 hdet)) default) default
        simp only [Matrix.mul_apply, Fintype.sum_unique, Matrix.one_apply_eq] at h00; linarith
      simp only [zero_smul, zero_add, hcard, Nat.sub_self, pow_zero, one_mul, Matrix.det_unique,
        dotProduct, Matrix.mulVec, Fintype.sum_unique, Matrix.smul_apply, Matrix.vecMulVec_apply,
        smul_eq_mul]
      calc q * (v default * v default)
          = q * (v default * v default) * (A⁻¹ default default * A default default) := by
            rw [hAi, mul_one]
        _ = q * (v default * (A⁻¹ default default * v default)) * A default default := by ring
    · have hgt : 1 < Fintype.card ι := lt_of_le_of_ne Fintype.card_pos (Ne.symm hcard)
      rw [zero_pow (by omega : Fintype.card ι - 1 ≠ 0), zero_mul, zero_mul, zero_smul, zero_add,
        Matrix.det_smul]
      suffices hzero : (Matrix.vecMulVec v v).det = 0 by rw [hzero, mul_zero]
      obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.1 hgt
      by_cases hvi : v i = 0
      · exact Matrix.det_eq_zero_of_row_eq_zero i fun k ↦ by simp [Matrix.vecMulVec_apply, hvi]
      · let w : ι → ℝ := v j • Pi.single i 1 - v i • Pi.single j 1
        have hw_ne : w ≠ 0 := fun hw ↦ by
          have hwk := congrFun hw j; simp [w, hij.symm, hvi] at hwk
        have hdot : v ⬝ᵥ w = 0 := by
          simp [w, dotProduct_sub, dotProduct_smul, dotProduct_single]; ring
        exact Matrix.exists_mulVec_eq_zero_iff.1
          ⟨w, hw_ne, by simp [Matrix.vecMulVec_mulVec, hdot]⟩
  · have hsplit : p • A + q • Matrix.vecMulVec v v =
        p • (A + Matrix.replicateCol Unit ((q / p) • v) * Matrix.replicateRow Unit v) := by
      ext i j; simp [Matrix.vecMulVec_apply, Matrix.mul_apply]; field_simp
    have hp_pow : p ^ Fintype.card ι = p ^ (Fintype.card ι - 1) * p := by
      conv_lhs => rw [← Nat.sub_add_cancel (Fintype.card_pos (α := ι)), pow_succ]
    rw [hsplit, Matrix.det_smul,
      Matrix.det_add_replicateCol_mul_replicateRow (isUnit_iff_ne_zero.2 hdet),
      Matrix.det_unique (1 + Matrix.replicateRow Unit v * A⁻¹ *
        Matrix.replicateCol Unit ((q / p) • v)), hp_pow]
    simp only [Matrix.add_apply, Matrix.one_apply_eq]
    rw [Matrix.mul_assoc (Matrix.replicateRow Unit v) A⁻¹, ← Matrix.replicateCol_mulVec,
      Matrix.replicateRow_mul_replicateCol_apply, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    field_simp

/-- When `A` is positive definite and `0 < p`, a symmetric rank-one perturbation
`p • A + q • vecMulVec v v` is positive definite if and only if its determinant is positive. -/
theorem posDef_smul_add_smul_vecMulVec_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {p : ℝ} (hp : 0 < p) (q : ℝ) (v : ι → ℝ) :
    (p • A + q • Matrix.vecMulVec v v).PosDef ↔
      0 < (p • A + q • Matrix.vecMulVec v v).det := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp only [Matrix.det_isEmpty, zero_lt_one, iff_true]
    exact ⟨Matrix.ext fun i _ ↦ isEmptyElim i,
      fun _ hx ↦ (hx (Finsupp.ext fun i ↦ isEmptyElim i)).elim⟩
  refine ⟨fun h ↦ h.det_pos, fun hdet ↦ ?_⟩
  rw [det_smul_add_smul_vecMulVec hA.det_pos.ne' p q v] at hdet
  have hpq : 0 < p + q * (v ⬝ᵥ (A⁻¹ *ᵥ v)) :=
    (mul_pos_iff_of_pos_left (mul_pos (pow_pos hp (Fintype.card ι - 1)) hA.det_pos)).1 (by
      linarith [show (p ^ (Fintype.card ι - 1) * A.det) * (p + q * (v ⬝ᵥ (A⁻¹ *ᵥ v))) =
        p ^ (Fintype.card ι - 1) * (p + q * (v ⬝ᵥ (A⁻¹ *ᵥ v))) * A.det by ring])
  have hsymm : (p • A + q • Matrix.vecMulVec v v).IsHermitian := by
    ext i j; have hAij := hA.isHermitian.apply i j
    simp only [Matrix.conjTranspose_apply, star_trivial] at hAij ⊢
    simp [hAij, Matrix.vecMulVec_apply, mul_comm (v j) (v i)]
  refine PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
  have hAx : 0 < x ⬝ᵥ (A *ᵥ x) := by simpa [star_trivial] using hA.dotProduct_mulVec_pos hx
  rw [show star x ⬝ᵥ ((p • A + q • Matrix.vecMulVec v v) *ᵥ x) =
      p * (x ⬝ᵥ (A *ᵥ x)) + q * (v ⬝ᵥ x) ^ 2 by
    simp only [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul, op_smul_eq_smul, dotProduct_comm x v]; ring]
  rcases le_or_gt 0 q with hq | hq
  · exact add_pos_of_pos_of_nonneg (mul_pos hp hAx) (mul_nonneg hq (sq_nonneg _))
  · have hCS := hA.star_dotProduct_mulVec_mul_le x (A⁻¹ *ᵥ v)
    have hAA : A *ᵥ (A⁻¹ *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.2 hA.det_pos.ne'),
        Matrix.one_mulVec]
    simp only [star_trivial, hAA, dotProduct_comm x v] at hCS
    have hCS' : (v ⬝ᵥ x) ^ 2 ≤ (x ⬝ᵥ (A *ᵥ x)) * (v ⬝ᵥ (A⁻¹ *ᵥ v)) := by
      rw [dotProduct_comm v (A⁻¹ *ᵥ v)]; simpa [sq] using hCS
    have hq_le := mul_le_mul_of_nonpos_left hCS' hq.le
    calc 0 < (p + q * (v ⬝ᵥ (A⁻¹ *ᵥ v))) * (x ⬝ᵥ (A *ᵥ x)) := mul_pos hpq hAx
      _ ≤ p * (x ⬝ᵥ (A *ᵥ x)) + q * (v ⬝ᵥ x) ^ 2 := by linarith

open MeasureTheory Set Filter Metric InnerProductSpace
open scoped Gradient Topology ENNReal

private abbrev ProdEuclid (d m : ℕ) :=
  WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))
private noncomputable def stdProdBasis (d m : ℕ) :
    OrthonormalBasis (Fin d ⊕ Fin m) ℝ (ProdEuclid d m) :=
  (EuclideanSpace.basisFun (Fin d) ℝ).prod (EuclideanSpace.basisFun (Fin m) ℝ)
private noncomputable def fstL (d m : ℕ) : ProdEuclid d m →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))
private noncomputable def sndL (d m : ℕ) : ProdEuclid d m →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))
private noncomputable def inlL (d m : ℕ) : EuclideanSpace ℝ (Fin d) →L[ℝ] ProdEuclid d m :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin m))).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))
private noncomputable def inrL (d m : ℕ) : EuclideanSpace ℝ (Fin m) →L[ℝ] ProdEuclid d m :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin m))).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))

private lemma inv_smul_one {d : ℕ} {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) :=
  Matrix.inv_eq_right_inv <| by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]

private lemma sum_sq_ofLp {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) :
    ∑ k : Fin m, z.ofLp k * z.ofLp k = ‖z‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct]

private lemma posDef_toMatrix_pos_inner {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (b : OrthonormalBasis ι ℝ E) {T : E →L[ℝ] E}
    (hT : (LinearMap.toMatrix b.toBasis b.toBasis (T : E →ₗ[ℝ] E)).PosDef)
    {v : E} (hv : v ≠ 0) : 0 < ⟪T v, v⟫_ℝ := by
  let M := LinearMap.toMatrix b.toBasis b.toBasis (T : E →ₗ[ℝ] E)
  let x : ι → ℝ := WithLp.ofLp (b.repr v)
  have hx : x ≠ 0 := fun h ↦ hv (b.repr.injective (by ext i; simpa [x] using congrFun h i))
  have hmul : M *ᵥ x = WithLp.ofLp (b.repr (T v)) := by
    ext i; rw [Matrix.mulVec, dotProduct, b.repr_apply_apply]
    have hsum : T v = ∑ j, x j • T (b j) := by
      simpa [x, map_sum, map_smul] using (congrArg T (b.sum_repr v)).symm
    conv_rhs => rw [hsum, inner_sum]
    simp only [inner_smul_right, M, LinearMap.toMatrix_apply, b.coe_toBasis,
      b.coe_toBasis_repr_apply, b.repr_apply_apply, ContinuousLinearMap.coe_coe]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hpos := hT.dotProduct_mulVec_pos hx; rw [hmul, star_trivial] at hpos
  rwa [show ⟪T v, v⟫_ℝ = x ⬝ᵥ WithLp.ofLp (b.repr (T v)) by
    rw [real_inner_comm, ← b.repr.inner_map_map v (T v), EuclideanSpace.inner_eq_star_dotProduct]
    simp [x, dotProduct_comm]]

private lemma toMatrix_stdProdBasis_eq_fromBlocks {d m : ℕ}
    (H : ProdEuclid d m →L[ℝ] ProdEuclid d m) (A : Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin m) ℝ) (C : Matrix (Fin m) (Fin d) ℝ) (D : Matrix (Fin m) (Fin m) ℝ)
    (hAA : ∀ i j, (H (stdProdBasis d m (Sum.inl j))).fst i = A i j)
    (hAB : ∀ i j, (H (stdProdBasis d m (Sum.inr j))).fst i = B i j)
    (hCA : ∀ i j, (H (stdProdBasis d m (Sum.inl j))).snd i = C i j)
    (hCD : ∀ i j, (H (stdProdBasis d m (Sum.inr j))).snd i = D i j) :
    LinearMap.toMatrix (stdProdBasis d m).toBasis (stdProdBasis d m).toBasis (H : _ →ₗ[ℝ] _) =
      Matrix.fromBlocks A B C D := by
  ext (i | i) (j | j)
  all_goals
    first
      | (change _ = A i j; rw [← hAA i j])
      | (change _ = B i j; rw [← hAB i j])
      | (change _ = C i j; rw [← hCA i j])
      | (change _ = D i j; rw [← hCD i j])
    simp [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, stdProdBasis, WithLp.prod_inner_apply,
      EuclideanSpace.inner_single_left]

private lemma barrier_mul_det_lower {C P L M : ℝ} (hC : 0 < C) (hM : 0 < M)
    (hP : 1 ≤ P) (hlin : M / C ≤ L) : M ≤ C * P * L := by
  calc M = C * 1 * (M / C) := by field_simp [hC.ne']
    _ ≤ C * P * L := by gcongr

/-! ### Barrier 1 -/

/-- The Pogorelov-type barrier `(‖x.fst‖ ^ 2 + Λ) * ‖x.snd‖ ^ β` on `ℝ^d × ℝ^m`. -/
def barrierOne (d m : ℕ) (Λ β : ℝ)
    (x : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))) : ℝ :=
  (‖x.fst‖ ^ 2 + Λ) * ‖x.snd‖ ^ β

/-- Unfolding formula for `barrierOne`. -/
theorem barrierOne_def (d m : ℕ) (Λ β : ℝ) :
    barrierOne d m Λ β = fun x : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
      (‖x.fst‖ ^ 2 + Λ) * ‖x.snd‖ ^ β := by rfl

@[simp, grind =]
theorem barrierOne_apply (d m : ℕ) (Λ β : ℝ)
    (x : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))) :
    barrierOne d m Λ β x = (‖x.fst‖ ^ 2 + Λ) * ‖x.snd‖ ^ β := by rfl

private lemma continuous_barrierOne {d m : ℕ} (Λ : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    Continuous (barrierOne d m Λ β) := by
  rw [barrierOne_def]; exact (((fstL d m).continuous.norm.pow 2).add continuous_const).mul
    ((Real.continuous_rpow_const hβ).comp (sndL d m).continuous.norm)

private lemma contDiffAt_barrierOne {d m : ℕ} (Λ β : ℝ) {x : ProdEuclid d m} (hx : x.snd ≠ 0) :
    ContDiffAt ℝ 2 (barrierOne d m Λ β) x := by
  rw [barrierOne_def]
  exact ((((contDiff_norm_sq ℝ).comp (fstL d m).contDiff).add contDiff_const).contDiffAt).mul
    (((contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.2 hx)).comp x
      (sndL d m).contDiff.contDiffAt)

private noncomputable def gradOne (d m : ℕ) (Λ β : ℝ) (x : ProdEuclid d m) : ProdEuclid d m :=
  WithLp.toLp 2 ((2 * ‖x.snd‖ ^ β) • x.fst, (β * (‖x.fst‖ ^ 2 + Λ) * ‖x.snd‖ ^ (β - 2)) • x.snd)

private lemma hasGradientAt_barrierOne {d m : ℕ} (Λ β : ℝ) {x : ProdEuclid d m}
    (hx : x.snd ≠ 0) : HasGradientAt (barrierOne d m Λ β) (gradOne d m Λ β x) x := by
  have h1 :=
    ((hasStrictFDerivAt_norm_sq x.fst).hasFDerivAt.comp x (fstL d m).hasFDerivAt).add_const Λ
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (h1.mul ((TauCeti.hasFDerivAt_norm_rpow_of_ne β hx).comp x
    (sndL d m).hasFDerivAt)).congr_fderiv ?_
  ext v; simp [gradOne, fstL, sndL, WithLp.prod_inner_apply, real_inner_smul_left]; ring

private noncomputable def hessianOneCLM (d m : ℕ) (Λ β : ℝ) (x : ProdEuclid d m) :
    ProdEuclid d m →L[ℝ] ProdEuclid d m :=
  let dA := ((2 * β * ‖x.snd‖ ^ (β - 2)) • innerSL ℝ x.snd).comp (sndL d m)
  let dB := ((2 * β * ‖x.snd‖ ^ (β - 2)) • innerSL ℝ x.fst).comp (fstL d m) +
    ((β * (β - 2) * (‖x.fst‖ ^ 2 + Λ) * ‖x.snd‖ ^ (β - 4)) • innerSL ℝ x.snd).comp (sndL d m)
  inlL d m ∘L ((2 * ‖x.snd‖ ^ β) • fstL d m + dA.smulRight x.fst) +
    inrL d m ∘L ((β * (‖x.fst‖ ^ 2 + Λ) * ‖x.snd‖ ^ (β - 2)) • sndL d m + dB.smulRight x.snd)

private lemma hasFDerivAt_gradient_barrierOne {d m : ℕ} (Λ β : ℝ) {x : ProdEuclid d m}
    (hx : x.snd ≠ 0) : HasFDerivAt (∇ (barrierOne d m Λ β)) (hessianOneCLM d m Λ β x) x := by
  have hA : HasFDerivAt (fun y : ProdEuclid d m ↦ 2 * ‖y.snd‖ ^ β)
      (((2 * β * ‖x.snd‖ ^ (β - 2)) • innerSL ℝ x.snd).comp (sndL d m)) x :=
    (((TauCeti.hasFDerivAt_norm_rpow_of_ne β hx).comp x
      (sndL d m).hasFDerivAt).const_mul 2).congr_fderiv (by ext v; simp [sndL]; ring)
  have hB1 : HasFDerivAt (fun y : ProdEuclid d m ↦ β * (‖y.fst‖ ^ 2 + Λ))
      (((2 * β) • innerSL ℝ x.fst).comp (fstL d m)) x :=
    ((((hasStrictFDerivAt_norm_sq x.fst).hasFDerivAt.comp x
      (fstL d m).hasFDerivAt).add_const Λ).const_mul β).congr_fderiv
      (by ext v; simp [fstL]; ring)
  have hB2 : HasFDerivAt (fun y : ProdEuclid d m ↦ ‖y.snd‖ ^ (β - 2))
      ((((β - 2) * ‖x.snd‖ ^ (β - 4)) • innerSL ℝ x.snd).comp (sndL d m)) x := by
    have := (TauCeti.hasFDerivAt_norm_rpow_of_ne (β - 2) hx).comp x (sndL d m).hasFDerivAt
    rwa [show (β - 2) - 2 = β - 4 by ring] at this
  have hB : HasFDerivAt (fun y : ProdEuclid d m ↦ β * (‖y.fst‖ ^ 2 + Λ) * ‖y.snd‖ ^ (β - 2))
      (((2 * β * ‖x.snd‖ ^ (β - 2)) • innerSL ℝ x.fst).comp (fstL d m) +
        ((β * (β - 2) * (‖x.fst‖ ^ 2 + Λ) * ‖x.snd‖ ^ (β - 4)) •
          innerSL ℝ x.snd).comp (sndL d m)) x :=
    (hB1.mul hB2).congr_fderiv (by ext v; simp [fstL, sndL]; ring)
  have hgrad : HasFDerivAt (gradOne d m Λ β) (hessianOneCLM d m Λ β x) x := by
    refine (((inlL d m).hasFDerivAt.comp x (hA.smul (fstL d m).hasFDerivAt)).add
      ((inrL d m).hasFDerivAt.comp x (hB.smul (sndL d m).hasFDerivAt))).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ ?_)
    apply (WithLp.equiv 2 _).injective; ext i <;> simp [gradOne, inlL, inrL, fstL, sndL]
  refine hgrad.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_ne.preimage (sndL d m).continuous).mem_nhds hx] with y hy
  exact (hasGradientAt_barrierOne Λ β hy).gradient

private lemma toMatrix_hessianOneCLM {d m : ℕ} (Λ β : ℝ) {x : ProdEuclid d m} (hx : x.snd ≠ 0) :
    LinearMap.toMatrix (stdProdBasis d m).toBasis (stdProdBasis d m).toBasis
        (hessianOneCLM d m Λ β x : _ →ₗ[ℝ] _) =
      Matrix.fromBlocks ((2 * ‖x.snd‖ ^ β) • (1 : Matrix (Fin d) (Fin d) ℝ))
        ((2 * β * ‖x.snd‖ ^ (β - 2)) • Matrix.vecMulVec x.fst.ofLp x.snd.ofLp)
        ((2 * β * ‖x.snd‖ ^ (β - 2)) • Matrix.vecMulVec x.fst.ofLp x.snd.ofLp)ᵀ
        ((β * ‖x.snd‖ ^ (β - 2)) • ((‖x.fst‖ ^ 2 + Λ) • (1 : Matrix (Fin m) (Fin m) ℝ) +
          ((β - 2) * (‖x.fst‖ ^ 2 + Λ) / ‖x.snd‖ ^ 2) •
            Matrix.vecMulVec x.snd.ofLp x.snd.ofLp)) := by
  have hn : 0 < ‖x.snd‖ := norm_pos_iff.2 hx
  have h42 : ‖x.snd‖ ^ (β - 4) = ‖x.snd‖ ^ (β - 2) / ‖x.snd‖ ^ 2 := by
    rw [← Real.rpow_two ‖x.snd‖, ← Real.rpow_sub hn]; ring_nf
  refine toMatrix_stdProdBasis_eq_fromBlocks (hessianOneCLM d m Λ β x) _ _ _ _ ?_ ?_ ?_ ?_
  · intro i j; by_cases hij : i = j <;> simp [hessianOneCLM, stdProdBasis, inlL, inrL, fstL, sndL,
      hij, EuclideanSpace.inner_single_right]
  · intro i j; simp [hessianOneCLM, stdProdBasis, inlL, inrL, fstL, sndL,
      EuclideanSpace.inner_single_right, Matrix.vecMulVec_apply]; ring
  · intro i j; simp [hessianOneCLM, stdProdBasis, inlL, inrL, fstL, sndL,
      EuclideanSpace.inner_single_right, Matrix.vecMulVec_apply]; ring
  · intro i j; by_cases hij : i = j <;> simp [hessianOneCLM, stdProdBasis, inlL, inrL, fstL, sndL,
      hij, EuclideanSpace.inner_single_right, Matrix.vecMulVec_apply, h42] <;> ring

private lemma barrierOne_hessian_schur {d m : ℕ} (Λ β : ℝ) {x : ProdEuclid d m}
    (hx : x.snd ≠ 0) :
    ((β * ‖x.snd‖ ^ (β - 2)) • ((‖x.fst‖ ^ 2 + Λ) • (1 : Matrix (Fin m) (Fin m) ℝ) +
        ((β - 2) * (‖x.fst‖ ^ 2 + Λ) / ‖x.snd‖ ^ 2) • Matrix.vecMulVec x.snd.ofLp x.snd.ofLp)) -
      ((2 * β * ‖x.snd‖ ^ (β - 2)) • Matrix.vecMulVec x.fst.ofLp x.snd.ofLp)ᵀ *
        ((2 * ‖x.snd‖ ^ β) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ *
        ((2 * β * ‖x.snd‖ ^ (β - 2)) • Matrix.vecMulVec x.fst.ofLp x.snd.ofLp) =
      (β * ‖x.snd‖ ^ (β - 2)) • ((‖x.fst‖ ^ 2 + Λ) • (1 : Matrix (Fin m) (Fin m) ℝ) +
        (((β - 2) * Λ - (β + 2) * ‖x.fst‖ ^ 2) / ‖x.snd‖ ^ 2) •
          Matrix.vecMulVec x.snd.ofLp x.snd.ofLp) := by
  have hn : 0 < ‖x.snd‖ := norm_pos_iff.2 hx
  have hpow : (‖x.snd‖ ^ (β - 2)) ^ 2 / (2 * ‖x.snd‖ ^ β) =
      ‖x.snd‖ ^ (β - 2) / (2 * ‖x.snd‖ ^ 2) := by
    rw [← Real.rpow_two (‖x.snd‖ ^ (β - 2)), ← Real.rpow_mul hn.le, ← Real.rpow_two ‖x.snd‖]
    have hsub : ‖x.snd‖ ^ ((β - 2) * 2) / ‖x.snd‖ ^ β =
        ‖x.snd‖ ^ (β - 2) / ‖x.snd‖ ^ (2 : ℝ) := by
      rw [← Real.rpow_sub hn, ← Real.rpow_sub hn]; ring_nf
    calc ‖x.snd‖ ^ ((β - 2) * 2) / (2 * ‖x.snd‖ ^ β)
        = (‖x.snd‖ ^ ((β - 2) * 2) / ‖x.snd‖ ^ β) / 2 := by ring
      _ = (‖x.snd‖ ^ (β - 2) / ‖x.snd‖ ^ (2 : ℝ)) / 2 := by rw [hsub]
      _ = _ := by ring
  rw [inv_smul_one (by positivity)]; ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
    Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul,
    mul_ite, mul_zero, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hcross : ∑ k : Fin d, 2 * β * ‖x.snd‖ ^ (β - 2) * (x.fst k * x.snd i) *
      (2 * ‖x.snd‖ ^ β)⁻¹ * (2 * β * ‖x.snd‖ ^ (β - 2) * (x.fst k * x.snd j)) =
      (4 * β ^ 2 * ((‖x.snd‖ ^ (β - 2)) ^ 2 / (2 * ‖x.snd‖ ^ β)) *
        ∑ k : Fin d, x.fst.ofLp k * x.fst.ofLp k) * (x.snd i * x.snd j) := by
    simp only [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hcross, sum_sq_ofLp x.fst, hpow]; ring

private lemma barrierOne_hessian_det {d m : ℕ} (hm : 0 < m) (Λ β : ℝ) {x : ProdEuclid d m}
    (hx : x.snd ≠ 0) :
    (fderiv ℝ (∇ (barrierOne d m Λ β)) x).det = 2 ^ d * β ^ m * (‖x.fst‖ ^ 2 + Λ) ^ (m - 1) *
      ((β - 1) * Λ - (β + 1) * ‖x.fst‖ ^ 2) * ‖x.snd‖ ^ ((d + m : ℝ) * β - 2 * m) := by
  have _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hn : 0 < ‖x.snd‖ := norm_pos_iff.2 hx
  have hAdet : ((2 * ‖x.snd‖ ^ β) • (1 : Matrix (Fin d) (Fin d) ℝ)).det ≠ 0 := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]; positivity
  rw [(hasFDerivAt_gradient_barrierOne Λ β hx).fderiv, ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (stdProdBasis d m).toBasis, toMatrix_hessianOneCLM Λ β hx,
    det_fromBlocks_symm hAdet, barrierOne_hessian_schur Λ β hx]
  simp_rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  rw [det_smul_add_smul_vecMulVec (by simp : (1 : Matrix (Fin m) (Fin m) ℝ).det ≠ 0),
    inv_one, Matrix.det_one, mul_one, Fintype.card_fin,
    show x.snd.ofLp ⬝ᵥ ((1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ x.snd.ofLp) = ‖x.snd‖ ^ 2 by
      rw [Matrix.one_mulVec, dotProduct, sum_sq_ofLp],
    mul_pow, mul_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hn.ne')]
  have hpow : (‖x.snd‖ ^ β) ^ d * (‖x.snd‖ ^ (β - 2)) ^ m =
      ‖x.snd‖ ^ ((d + m : ℝ) * β - 2 * m) := by
    rw [← Real.rpow_natCast (‖x.snd‖ ^ β) d, ← Real.rpow_mul hn.le,
      ← Real.rpow_natCast (‖x.snd‖ ^ (β - 2)) m, ← Real.rpow_mul hn.le, ← Real.rpow_add hn]
    congr 1; ring
  rw [← hpow]; ring

private lemma barrierOne_hessian_posDef {d m : ℕ} (hm : 0 < m) {Λ β R : ℝ}
    (hΛ : 0 < Λ) (hβ : 1 < β) (hΛR : (β + 1) * R ^ 2 ≤ (β - 1) * Λ)
    {x : ProdEuclid d m} (hx1 : ‖x.fst‖ < R) (hx2 : x.snd ≠ 0) :
    (LinearMap.toMatrix (stdProdBasis d m).toBasis (stdProdBasis d m).toBasis
      (fderiv ℝ (∇ (barrierOne d m Λ β)) x : _ →ₗ[ℝ] _)).PosDef := by
  have _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [(hasFDerivAt_gradient_barrierOne Λ β hx2).fderiv, toMatrix_hessianOneCLM Λ β hx2,
    posDef_fromBlocks_iff, barrierOne_hessian_schur Λ β hx2]
  have hn : 0 < ‖x.snd‖ := norm_pos_iff.2 hx2
  refine ⟨Matrix.PosDef.one.smul (by positivity), Matrix.PosDef.smul ?_ (by positivity)⟩
  rw [posDef_smul_add_smul_vecMulVec_iff Matrix.PosDef.one (by positivity),
    det_smul_add_smul_vecMulVec (by simp : (1 : Matrix (Fin m) (Fin m) ℝ).det ≠ 0),
    inv_one, Matrix.det_one, mul_one,
    show x.snd.ofLp ⬝ᵥ ((1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ x.snd.ofLp) = ‖x.snd‖ ^ 2 by
      rw [Matrix.one_mulVec, dotProduct, sum_sq_ofLp],
    div_mul_cancel₀ _ (pow_ne_zero 2 hn.ne')]
  have hR2 : ‖x.fst‖ ^ 2 < R ^ 2 :=
    (sq_lt_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hx1.le)).2 hx1
  have hlin : 0 < (β - 1) * Λ - (β + 1) * ‖x.fst‖ ^ 2 := by nlinarith
  rw [show ‖x.fst‖ ^ 2 + Λ + ((β - 2) * Λ - (β + 2) * ‖x.fst‖ ^ 2) =
    (β - 1) * Λ - (β + 1) * ‖x.fst‖ ^ 2 by ring]
  exact mul_pos (pow_pos (by positivity) _) hlin

private lemma barrierOne_beta_spec {d m : ℕ} (hm : 0 < m) {α : ℝ}
    (hα : (2 : ℝ) * d - (d + m) < α) :
    1 < (α + 2 * m) / (d + m) ∧ (d + m : ℝ) * ((α + 2 * m) / (d + m)) - 2 * m = α := by
  have hdm : (0 : ℝ) < d + m := by positivity
  refine ⟨by rw [one_lt_div hdm]; linarith, by field_simp [hdm.ne']; ring⟩

private lemma barrierOne_det_le {d m : ℕ} (hm : 0 < m) {α M R Λ : ℝ}
    (hα : (2 : ℝ) * d - (d + m) < α) (hM : 0 < M) (hΛ : 1 ≤ Λ)
    (hΛR : ((α + 2 * m) / (d + m) + 1) * R ^ 2 +
        M / (2 ^ d * ((α + 2 * m) / (d + m)) ^ m) ≤ ((α + 2 * m) / (d + m) - 1) * Λ)
    {x : ProdEuclid d m} (hx1 : ‖x.fst‖ < R) (hx2 : x.snd ≠ 0) :
    M * ‖x.snd‖ ^ α ≤ (fderiv ℝ (∇ (barrierOne d m Λ ((α + 2 * m) / (d + m)))) x).det := by
  obtain ⟨hβ, hexp⟩ := barrierOne_beta_spec hm hα
  set β := (α + 2 * m) / (d + m)
  rw [barrierOne_hessian_det hm Λ β hx2, hexp]
  have hR2 : ‖x.fst‖ ^ 2 < R ^ 2 :=
    (sq_lt_sq₀ (norm_nonneg _) (lt_of_le_of_lt (norm_nonneg _) hx1).le).2 hx1
  exact mul_le_mul_of_nonneg_right (barrier_mul_det_lower (by positivity) hM
    (one_le_pow₀ (by linarith [sq_nonneg ‖x.fst‖])) (by nlinarith))
    (Real.rpow_nonneg (norm_nonneg _) _)

private lemma convexOn_barrierOne_open {d m : ℕ} (hm : 0 < m) {Λ β R : ℝ}
    (hΛ : 0 < Λ) (hβ : 1 < β) (hΛR : (β + 1) * R ^ 2 ≤ (β - 1) * Λ)
    {U : Set (ProdEuclid d m)} (hUo : IsOpen U) (hUc : Convex ℝ U)
    (hUR : U ⊆ {x | ‖x.fst‖ < R ∧ x.snd ≠ 0}) : ConvexOn ℝ U (barrierOne d m Λ β) := by
  refine TauCeti.convexOn_of_hasFDerivAt_gradient hUc hUo
    (fun x hx ↦ (contDiffAt_barrierOne Λ β (hUR hx).2).differentiableAt two_ne_zero)
    (fun x hx ↦ hasFDerivAt_gradient_barrierOne Λ β (hUR hx).2) fun x hx v ↦ ?_
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · rw [← (hasFDerivAt_gradient_barrierOne Λ β (hUR hx).2).fderiv]
    exact (posDef_toMatrix_pos_inner _
      (barrierOne_hessian_posDef hm hΛ hβ hΛR (hUR hx).1 (hUR hx).2) hv).le

/-- `barrierOne d m Λ β` is convex on `closure U` for any open convex
`U ⊆ {x | ‖x.fst‖ < R ∧ x.snd ≠ 0}` when `0 < Λ`, `1 < β`, and
`(β + 1) * R ^ 2 ≤ (β - 1) * Λ`. -/
theorem convexOn_barrierOne {d m : ℕ} {Λ β R : ℝ}
    (hΛ : 0 < Λ) (hβ : 1 < β) (hΛR : (β + 1) * R ^ 2 ≤ (β - 1) * Λ)
    {U : Set (WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)))}
    (hUo : IsOpen U) (hUc : Convex ℝ U) (hUR : U ⊆ {x | ‖x.fst‖ < R ∧ x.snd ≠ 0}) :
    ConvexOn ℝ (closure U) (barrierOne d m Λ β) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hUempty : U = ∅ := by
      ext x; simp only [Set.mem_empty_iff_false, iff_false]
      exact fun hx ↦ (hUR hx).2 (Subsingleton.elim _ _)
    rw [hUempty, closure_empty]; exact ⟨convex_empty, fun _ hx ↦ hx.elim⟩
  exact (convexOn_barrierOne_open hm hΛ hβ hΛR hUo hUc hUR).closure_of_continuousOn
    (continuous_barrierOne Λ (by linarith : 0 ≤ β)).continuousOn

/-- Aleksandrov Monge–Ampère density comparison for `barrierOne` on any open convex
`U ⊆ {x | ‖x.fst‖ < R ∧ x.snd ≠ 0}`. -/
theorem withDensity_le_mongeAmpereMeasure_barrierOne {d m : ℕ} (hm : 0 < m)
    {α M R Λ : ℝ} (hα : (2 : ℝ) * d - (d + m) < α) (hM : 0 < M) (hΛ : 1 ≤ Λ)
    (hΛR : ((α + 2 * m) / (d + m) + 1) * R ^ 2 +
        M / (2 ^ d * ((α + 2 * m) / (d + m)) ^ m) ≤ ((α + 2 * m) / (d + m) - 1) * Λ)
    {U : Set (WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)))}
    [DecidablePred (· ∈ U)] (hUo : IsOpen U) (hUc : Convex ℝ U)
    (hUR : U ⊆ {x | ‖x.fst‖ < R ∧ x.snd ≠ 0}) :
    (volume.restrict U).withDensity (fun x ↦ ENNReal.ofReal (M * ‖x.snd‖ ^ α)) ≤
      TauCeti.mongeAmpereMeasure volume
        (fun x ↦ if x ∈ U then (barrierOne d m Λ ((α + 2 * m) / (d + m)) x : EReal) else ⊤) := by
  obtain ⟨hβ, _⟩ := barrierOne_beta_spec hm hα
  set β := (α + 2 * m) / (d + m)
  have hC0 : (0 : ℝ) < 2 ^ d * β ^ m := by positivity
  rw [TauCeti.mongeAmpereMeasure_ite_eq_withDensity_det volume hUo
    (convexOn_barrierOne_open hm (by linarith) hβ (by linarith [div_pos hM hC0]) hUo hUc hUR)
    (fun x hx ↦ ((contDiffAt_barrierOne Λ β (hUR hx).2).differentiableAt
      two_ne_zero).differentiableWithinAt)
    (fun x hx ↦ (hasFDerivAt_gradient_barrierOne Λ β
      (hUR hx).2).differentiableAt.differentiableWithinAt)]
  refine withDensity_mono (ae_restrict_of_forall_mem hUo.measurableSet fun x hx ↦ ?_)
  exact ENNReal.ofReal_le_ofReal (barrierOne_det_le hm hα hM hΛ hΛR (hUR hx).1 (hUR hx).2)

/-- Combined subsolution statement for `barrierOne`: produces `Λ > 0` satisfying both the
pointwise Hessian/determinant bounds and the convexity/Monge–Ampère measure inequalities on every
open convex `U ⊆ {x | ‖x.fst‖ < R ∧ x.snd ≠ 0}`. -/
theorem exists_barrierOne {d m : ℕ} (hm : 0 < m)
    {α M R : ℝ} (hα : (2 : ℝ) * d - (d + m) < α) (hM : 0 < M) (hR : 0 < R) :
    let β := (α + 2 * m) / (d + m)
    ∃ Λ > 0,
      (∀ x : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)),
        ‖x.fst‖ < R → x.snd ≠ 0 → ContDiffAt ℝ 2 (barrierOne d m Λ β) x ∧
          (LinearMap.toMatrix
            ((EuclideanSpace.basisFun (Fin d) ℝ).prod (EuclideanSpace.basisFun (Fin m) ℝ)).toBasis
            ((EuclideanSpace.basisFun (Fin d) ℝ).prod (EuclideanSpace.basisFun (Fin m) ℝ)).toBasis
            (fderiv ℝ (∇ (barrierOne d m Λ β)) x : _ →ₗ[ℝ] _)).PosDef ∧
          (∀ v, v ≠ 0 → 0 < ⟪fderiv ℝ (∇ (barrierOne d m Λ β)) x v, v⟫_ℝ) ∧
          M * ‖x.snd‖ ^ α ≤ (fderiv ℝ (∇ (barrierOne d m Λ β)) x).det) ∧
      ∀ (U : Set (WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))))
        [DecidablePred (· ∈ U)], IsOpen U → Convex ℝ U → U ⊆ {x | ‖x.fst‖ < R ∧ x.snd ≠ 0} →
          ConvexOn ℝ (closure U) (barrierOne d m Λ β) ∧
          (volume.restrict U).withDensity (fun x ↦ ENNReal.ofReal (M * ‖x.snd‖ ^ α)) ≤
            TauCeti.mongeAmpereMeasure volume
              (fun x ↦ if x ∈ U then (barrierOne d m Λ β x : EReal) else ⊤) := by
  intro β; obtain ⟨hβ, _⟩ := barrierOne_beta_spec hm hα
  have hC0 : (0 : ℝ) < 2 ^ d * β ^ m := by positivity
  let Λ : ℝ := max 1 (((β + 1) * R ^ 2 + M / (2 ^ d * β ^ m)) / (β - 1))
  have hΛ1 : 1 ≤ Λ := le_max_left _ _
  have hΛ : 0 < Λ := lt_max_of_lt_right (div_pos (add_pos
    (mul_pos (by linarith) (sq_pos_of_pos hR)) (div_pos hM hC0)) (by linarith))
  have hΛR : (β + 1) * R ^ 2 + M / (2 ^ d * β ^ m) ≤ (β - 1) * Λ := by
    have hle := le_max_right 1 (((β + 1) * R ^ 2 + M / (2 ^ d * β ^ m)) / (β - 1))
    rw [div_le_iff₀ (by linarith)] at hle; linarith
  refine ⟨Λ, hΛ, fun x hx1 hx2 ↦ ?_, fun U _ hUo hUc hUR ↦
    ⟨convexOn_barrierOne hΛ hβ (by linarith [div_pos hM hC0]) hUo hUc hUR,
      withDensity_le_mongeAmpereMeasure_barrierOne hm hα hM hΛ1 hΛR hUo hUc hUR⟩⟩
  have hpd := barrierOne_hessian_posDef hm hΛ hβ (by linarith [div_pos hM hC0]) hx1 hx2
  exact ⟨contDiffAt_barrierOne Λ β hx2, hpd, fun v hv ↦ posDef_toMatrix_pos_inner _ hpd hv,
    barrierOne_det_le hm hα hM hΛ1 hΛR hx1 hx2⟩

/-- **Pogorelov-type barrier.** Given `0 < m`, `α > 2d - (d + m)`,
`M > 0`, and `R > 0`, setting `β = (α + 2m) / (d + m) > 1`, there exists `Λ > 0` such that
`barrierOne d m Λ β` is `C²`, has positive definite Hessian, and satisfies
`det D²f ≥ M ‖z‖ ^ α` wherever `‖y‖ < R` and `z ≠ 0`. -/
theorem exists_barrierOne_hessian_posDef_and_det_le {d m : ℕ} (hm : 0 < m)
    {α M R : ℝ} (hα : (2 : ℝ) * d - (d + m) < α) (hM : 0 < M) (hR : 0 < R) :
    let β := (α + 2 * m) / (d + m)
    ∃ Λ > 0, ∀ x : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)),
      ‖x.fst‖ < R → x.snd ≠ 0 → ContDiffAt ℝ 2 (barrierOne d m Λ β) x ∧
        (LinearMap.toMatrix
          ((EuclideanSpace.basisFun (Fin d) ℝ).prod (EuclideanSpace.basisFun (Fin m) ℝ)).toBasis
          ((EuclideanSpace.basisFun (Fin d) ℝ).prod (EuclideanSpace.basisFun (Fin m) ℝ)).toBasis
          (fderiv ℝ (∇ (barrierOne d m Λ β)) x : _ →ₗ[ℝ] _)).PosDef ∧
        (∀ v, v ≠ 0 → 0 < ⟪fderiv ℝ (∇ (barrierOne d m Λ β)) x v, v⟫_ℝ) ∧
        M * ‖x.snd‖ ^ α ≤ (fderiv ℝ (∇ (barrierOne d m Λ β)) x).det := by
  obtain ⟨Λ, hΛ, hpt, _⟩ := exists_barrierOne hm hα hM hR; exact ⟨Λ, hΛ, hpt⟩

/-! ### Barrier 2 -/

/-- The coordinate-product barrier `(‖x.fst‖ ^ 2 - Λ) * (∏ i, x.snd i) ^ γ` on `ℝ^d × ℝ^m`. -/
def barrierTwo (d m : ℕ) (Λ γ : ℝ)
    (x : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))) : ℝ :=
  (‖x.fst‖ ^ 2 - Λ) * (∏ i : Fin m, x.snd i) ^ γ

/-- Unfolding formula for `barrierTwo`. -/
theorem barrierTwo_def (d m : ℕ) (Λ γ : ℝ) :
    barrierTwo d m Λ γ = fun x : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
      (‖x.fst‖ ^ 2 - Λ) * (∏ i : Fin m, x.snd i) ^ γ := by rfl

@[simp, grind =]
theorem barrierTwo_apply (d m : ℕ) (Λ γ : ℝ)
    (x : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))) :
    barrierTwo d m Λ γ x = (‖x.fst‖ ^ 2 - Λ) * (∏ i : Fin m, x.snd i) ^ γ := by rfl

private lemma continuous_barrierTwo {d m : ℕ} (Λ : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    Continuous (barrierTwo d m Λ γ) := by
  rw [barrierTwo_def]
  exact (((fstL d m).continuous.norm.pow 2).sub continuous_const).mul
    ((Real.continuous_rpow_const hγ).comp
      (contDiff_prod (𝕜 := ℝ) (n := 1) fun i _ ↦
        ((EuclideanSpace.proj i).comp (sndL d m)).contDiff).continuous)

/-- `barrierTwo d m Λ γ` is `C^∞` at every point with strictly positive transverse coordinates. -/
theorem contDiffAt_top_barrierTwo {d m : ℕ} (Λ γ : ℝ)
    {x : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))}
    (hx : ∀ i : Fin m, 0 < x.snd i) : ContDiffAt ℝ (⊤ : ℕ∞) (barrierTwo d m Λ γ) x := by
  have hprod : ContDiff ℝ (⊤ : ℕ∞) (fun y : ProdEuclid d m ↦ ∏ i : Fin m, y.snd i) :=
    contDiff_prod fun i _ ↦ ((EuclideanSpace.proj i).comp (sndL d m)).contDiff
  rw [barrierTwo_def]
  exact ((((contDiff_norm_sq ℝ).comp (fstL d m).contDiff).sub contDiff_const).contDiffAt).mul
    (hprod.contDiffAt.rpow_const_of_ne (Finset.prod_pos fun i _ ↦ hx i).ne')

private lemma contDiffAt_barrierTwo {d m : ℕ} (Λ γ : ℝ) {x : ProdEuclid d m}
    (hx : ∀ i : Fin m, 0 < x.snd i) : ContDiffAt ℝ 2 (barrierTwo d m Λ γ) x :=
  (contDiffAt_top_barrierTwo Λ γ hx).of_le (by simp)

private lemma isOpen_setOf_forall_pos_snd (d m : ℕ) :
    IsOpen {x : ProdEuclid d m | ∀ i : Fin m, 0 < x.snd i} := by
  rw [Set.ofPred_forall]; exact isOpen_iInter_of_finite fun i ↦
    isOpen_lt continuous_const ((EuclideanSpace.proj i).comp (sndL d m)).continuous

private lemma prod_rpow_eq_exp_sum_log {m : ℕ} (γ : ℝ) {z : EuclideanSpace ℝ (Fin m)}
    (hz : ∀ i : Fin m, 0 < z i) :
    (∏ i : Fin m, z i) ^ γ = Real.exp (γ * ∑ i : Fin m, Real.log (z i)) := by
  rw [Real.rpow_def_of_pos (Finset.prod_pos fun i _ ↦ hz i),
    Real.log_prod fun i _ ↦ (hz i).ne', mul_comm]

private noncomputable def gradTwo (d m : ℕ) (Λ γ : ℝ) (x : ProdEuclid d m) : ProdEuclid d m :=
  WithLp.toLp 2 ((2 * (∏ i : Fin m, x.snd i) ^ γ) • x.fst,
    (γ * (‖x.fst‖ ^ 2 - Λ) * (∏ i : Fin m, x.snd i) ^ γ) •
      WithLp.toLp 2 (fun i : Fin m ↦ (x.snd i)⁻¹))

private lemma hasFDerivAt_prod_rpow_snd {d m : ℕ} (γ : ℝ) {x : ProdEuclid d m}
    (hx : ∀ i : Fin m, 0 < x.snd i) :
    HasFDerivAt (fun y : ProdEuclid d m ↦ (∏ i : Fin m, y.snd i) ^ γ)
      ((γ * (∏ i : Fin m, x.snd i) ^ γ) •
        ∑ i : Fin m, (x.snd i)⁻¹ • ((EuclideanSpace.proj i).comp (sndL d m))) x := by
  have hlog : ∀ i : Fin m, HasFDerivAt (fun y : ProdEuclid d m ↦ Real.log (y.snd i))
      ((x.snd i)⁻¹ • ((EuclideanSpace.proj i).comp (sndL d m))) x := fun i ↦ by
    convert (Real.hasDerivAt_log (hx i).ne').comp_hasFDerivAt x
      ((EuclideanSpace.proj i).comp (sndL d m)).hasFDerivAt using 1
    ext v; simp [sndL]
  have hsum : HasFDerivAt (fun y : ProdEuclid d m ↦ γ * ∑ i : Fin m, Real.log (y.snd i))
      (γ • ∑ i : Fin m, (x.snd i)⁻¹ • ((EuclideanSpace.proj i).comp (sndL d m))) x :=
    (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hlog i).const_mul γ
  have hexp := (Real.hasDerivAt_exp (γ * ∑ i : Fin m, Real.log (x.snd i))).comp_hasFDerivAt x hsum
  rw [← prod_rpow_eq_exp_sum_log γ hx] at hexp
  refine (hexp.congr_of_eventuallyEq ?_).congr_fderiv (by ext v; simp [sndL, smul_eq_mul]; ring)
  filter_upwards [(isOpen_setOf_forall_pos_snd d m).mem_nhds hx] with y hy
  exact prod_rpow_eq_exp_sum_log γ hy

private lemma hasGradientAt_barrierTwo {d m : ℕ} (Λ γ : ℝ) {x : ProdEuclid d m}
    (hx : ∀ i : Fin m, 0 < x.snd i) :
    HasGradientAt (barrierTwo d m Λ γ) (gradTwo d m Λ γ x) x := by
  have h1 :=
    ((hasStrictFDerivAt_norm_sq x.fst).hasFDerivAt.comp x (fstL d m).hasFDerivAt).sub_const Λ
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (h1.mul (hasFDerivAt_prod_rpow_snd γ hx)).congr_fderiv ?_
  ext v; rw [toDual_apply_apply, WithLp.prod_inner_apply]
  simp only [gradTwo, WithLp.ofLp_fst, WithLp.ofLp_snd, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, sum_apply, fstL, sndL, WithLp.fstL_apply, WithLp.sndL_apply,
    innerSL_apply_apply, EuclideanSpace.coe_proj, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    Function.comp_apply, Finset.mul_sum]
  rw [add_comm]; congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring

private noncomputable def hessianTwoCLM (d m : ℕ) (Λ γ : ℝ) (x : ProdEuclid d m) :
    ProdEuclid d m →L[ℝ] ProdEuclid d m :=
  let P := (∏ i : Fin m, x.snd i) ^ γ
  let L_inv := ∑ i : Fin m, (x.snd i)⁻¹ • ((EuclideanSpace.proj i).comp (sndL d m))
  let dA := (2 * γ * P) • L_inv
  let dC := (2 * γ * P) • ((innerSL ℝ x.fst).comp (fstL d m)) +
    (γ ^ 2 * (‖x.fst‖ ^ 2 - Λ) * P) • L_inv
  let dInv := (EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun i ↦ (-((x.snd i) ^ 2)⁻¹) • ((EuclideanSpace.proj i).comp (sndL d m))
  inlL d m ∘L ((2 * P) • fstL d m + dA.smulRight x.fst) +
    inrL d m ∘L ((γ * (‖x.fst‖ ^ 2 - Λ) * P) • dInv +
      dC.smulRight (WithLp.toLp 2 (fun i : Fin m ↦ (x.snd i)⁻¹)))

private lemma hasFDerivAt_gradient_barrierTwo {d m : ℕ} (Λ γ : ℝ) {x : ProdEuclid d m}
    (hx : ∀ i : Fin m, 0 < x.snd i) :
    HasFDerivAt (∇ (barrierTwo d m Λ γ)) (hessianTwoCLM d m Λ γ x) x := by
  let P := (∏ i : Fin m, x.snd i) ^ γ
  let L_inv := ∑ i : Fin m, (x.snd i)⁻¹ • ((EuclideanSpace.proj i).comp (sndL d m))
  have hP := hasFDerivAt_prod_rpow_snd γ hx
  have hA : HasFDerivAt (fun y : ProdEuclid d m ↦ 2 * (∏ i : Fin m, y.snd i) ^ γ)
      ((2 * γ * P) • L_inv) x :=
    (hP.const_mul 2).congr_fderiv (by ext v; simp [P, L_inv, sndL, smul_smul, mul_assoc])
  have hNorm : HasFDerivAt (fun y : ProdEuclid d m ↦ γ * (‖y.fst‖ ^ 2 - Λ))
      ((2 * γ) • ((innerSL ℝ x.fst).comp (fstL d m))) x :=
    ((((hasStrictFDerivAt_norm_sq x.fst).hasFDerivAt.comp x
      (fstL d m).hasFDerivAt).sub_const Λ).const_mul γ).congr_fderiv (by ext v; simp [fstL]; ring)
  have hC : HasFDerivAt
      (fun y : ProdEuclid d m ↦ γ * (‖y.fst‖ ^ 2 - Λ) * (∏ i : Fin m, y.snd i) ^ γ)
      ((2 * γ * P) • ((innerSL ℝ x.fst).comp (fstL d m)) +
        (γ ^ 2 * (‖x.fst‖ ^ 2 - Λ) * P) • L_inv) x :=
    (hNorm.mul hP).congr_fderiv (by ext v; simp [P, L_inv, fstL, sndL]; ring)
  have hInv : HasFDerivAt (fun y : ProdEuclid d m ↦ WithLp.toLp 2 (fun i : Fin m ↦ (y.snd i)⁻¹))
      ((EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.pi fun i ↦
          (-((x.snd i) ^ 2)⁻¹) • ((EuclideanSpace.proj i).comp (sndL d m))) x := by
    refine (EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp x ?_
    rw [hasFDerivAt_pi]
    exact fun i ↦ ((hasDerivAt_inv (hx i).ne').comp_hasFDerivAt x
      ((EuclideanSpace.proj i).comp (sndL d m)).hasFDerivAt).congr_fderiv (by ext v; simp [sndL])
  have hgrad : HasFDerivAt (gradTwo d m Λ γ) (hessianTwoCLM d m Λ γ x) x := by
    refine (((inlL d m).hasFDerivAt.comp x (hA.smul (fstL d m).hasFDerivAt)).add
      ((inrL d m).hasFDerivAt.comp x (hC.smul hInv))).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ ?_)
    apply (WithLp.equiv 2 _).injective; ext i <;> simp [gradTwo, inlL, inrL, fstL]
  refine hgrad.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_setOf_forall_pos_snd d m).mem_nhds hx] with y hy
  exact (hasGradientAt_barrierTwo Λ γ hy).gradient

private lemma toMatrix_hessianTwoCLM {d m : ℕ} (Λ γ : ℝ) {x : ProdEuclid d m} :
    LinearMap.toMatrix (stdProdBasis d m).toBasis (stdProdBasis d m).toBasis
        (hessianTwoCLM d m Λ γ x : _ →ₗ[ℝ] _) =
      Matrix.fromBlocks ((2 * (∏ i : Fin m, x.snd i) ^ γ) • (1 : Matrix (Fin d) (Fin d) ℝ))
        ((2 * γ * (∏ i : Fin m, x.snd i) ^ γ) • Matrix.vecMulVec x.fst.ofLp (fun j ↦ (x.snd j)⁻¹))
        ((2 * γ * (∏ i : Fin m, x.snd i) ^ γ) • Matrix.vecMulVec x.fst.ofLp (fun j ↦ (x.snd j)⁻¹))ᵀ
        ((γ * (‖x.fst‖ ^ 2 - Λ) * (∏ i : Fin m, x.snd i) ^ γ) •
          (γ • Matrix.vecMulVec (fun i ↦ (x.snd i)⁻¹) (fun i ↦ (x.snd i)⁻¹) -
            Matrix.diagonal (fun i ↦ ((x.snd i)⁻¹) ^ 2))) := by
  refine toMatrix_stdProdBasis_eq_fromBlocks (hessianTwoCLM d m Λ γ x) _ _ _ _ ?_ ?_ ?_ ?_
  · intro i j; by_cases hij : i = j <;>
      simp [hessianTwoCLM, stdProdBasis, inlL, inrL, fstL, sndL, hij,
        EuclideanSpace.inner_single_right]
  · intro i j; simp [hessianTwoCLM, stdProdBasis, inlL, inrL, fstL, sndL,
      Matrix.vecMulVec_apply]; ring
  · intro i j; simp [hessianTwoCLM, stdProdBasis, inlL, inrL, fstL, sndL,
      EuclideanSpace.inner_single_right, Matrix.vecMulVec_apply]; ring
  · intro i j; by_cases hij : i = j <;>
      simp [hessianTwoCLM, stdProdBasis, inlL, inrL, fstL, sndL, hij,
        Matrix.vecMulVec_apply] <;> ring

private lemma barrierTwo_hessian_schur {d m : ℕ} (Λ γ : ℝ) {x : ProdEuclid d m}
    (hx : ∀ i : Fin m, 0 < x.snd i) :
    ((γ * (‖x.fst‖ ^ 2 - Λ) * (∏ i : Fin m, x.snd i) ^ γ) •
        (γ • Matrix.vecMulVec (fun i ↦ (x.snd i)⁻¹) (fun i ↦ (x.snd i)⁻¹) -
          Matrix.diagonal (fun i ↦ ((x.snd i)⁻¹) ^ 2))) -
      ((2 * γ * (∏ i : Fin m, x.snd i) ^ γ) •
          Matrix.vecMulVec x.fst.ofLp (fun j ↦ (x.snd j)⁻¹))ᵀ *
        ((2 * (∏ i : Fin m, x.snd i) ^ γ) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ *
        ((2 * γ * (∏ i : Fin m, x.snd i) ^ γ) •
          Matrix.vecMulVec x.fst.ofLp (fun j ↦ (x.snd j)⁻¹)) =
      (γ * (∏ i : Fin m, x.snd i) ^ γ) •
        ((Λ - ‖x.fst‖ ^ 2) • Matrix.diagonal (fun i ↦ ((x.snd i)⁻¹) ^ 2) +
          (-(γ * (‖x.fst‖ ^ 2 + Λ))) •
            Matrix.vecMulVec (fun i ↦ (x.snd i)⁻¹) (fun i ↦ (x.snd i)⁻¹)) := by
  have hP_pos : 0 < (∏ i : Fin m, x.snd i) ^ γ :=
    Real.rpow_pos_of_pos (Finset.prod_pos fun i _ ↦ hx i) _
  rw [inv_smul_one (by positivity)]; ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply,
    Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, smul_eq_mul,
    mul_ite, mul_zero, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  set P := (∏ i : Fin m, x.snd i) ^ γ; have hP0 : P ≠ 0 := hP_pos.ne'
  have hcross : ∑ k : Fin d, 2 * γ * P * (x.fst k * (x.snd i)⁻¹) * (2 * P)⁻¹ *
      (2 * γ * P * (x.fst k * (x.snd j)⁻¹)) =
      (2 * γ ^ 2 * P * ∑ k : Fin d, x.fst.ofLp k * x.fst.ofLp k) * ((x.snd i)⁻¹ * (x.snd j)⁻¹) := by
    simp only [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by field_simp
  rw [hcross, sum_sq_ofLp x.fst]; by_cases hij : i = j <;> simp [hij] <;> ring

private lemma barrierTwo_diag_dot {m : ℕ} {z : EuclideanSpace ℝ (Fin m)}
    (hz : ∀ i : Fin m, 0 < z i) :
    (fun i : Fin m ↦ (z i)⁻¹) ⬝ᵥ
      ((Matrix.diagonal (fun i : Fin m ↦ ((z i)⁻¹) ^ 2))⁻¹ *ᵥ fun i : Fin m ↦ (z i)⁻¹) =
      (m : ℝ) := by
  have hinv : (Matrix.diagonal (fun i : Fin m ↦ ((z i)⁻¹) ^ 2))⁻¹ =
      Matrix.diagonal (fun i : Fin m ↦ (z i) ^ 2) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · simp [h, inv_mul_cancel₀ (pow_ne_zero 2 (hz j).ne')]
    · rfl
  rw [hinv]; simp only [dotProduct, Matrix.mulVec_diagonal]
  have h1 : ∀ i : Fin m, (z i)⁻¹ * (z i ^ 2 * (z i)⁻¹) = 1 := fun i ↦ by field_simp [(hz i).ne']
  simp [h1]

private lemma barrierTwo_hessian_det {d m : ℕ} (hm : 0 < m) (Λ γ : ℝ) {x : ProdEuclid d m}
    (hx : ∀ i : Fin m, 0 < x.snd i) :
    (fderiv ℝ (∇ (barrierTwo d m Λ γ)) x).det = 2 ^ d * γ ^ m * (Λ - ‖x.fst‖ ^ 2) ^ (m - 1) *
      ((1 - m * γ) * Λ - (1 + m * γ) * ‖x.fst‖ ^ 2) *
      (∏ i : Fin m, x.snd i) ^ ((d + m : ℝ) * γ - 2) := by
  have _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hP_pos : 0 < ∏ i : Fin m, x.snd i := Finset.prod_pos fun i _ ↦ hx i
  have hPγ_pos : 0 < (∏ i : Fin m, x.snd i) ^ γ := Real.rpow_pos_of_pos hP_pos _
  have hAdet : ((2 * (∏ i : Fin m, x.snd i) ^ γ) • (1 : Matrix (Fin d) (Fin d) ℝ)).det ≠ 0 := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]; positivity
  rw [(hasFDerivAt_gradient_barrierTwo Λ γ hx).fderiv, ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (stdProdBasis d m).toBasis, toMatrix_hessianTwoCLM Λ γ,
    det_fromBlocks_symm hAdet, barrierTwo_hessian_schur Λ γ hx]
  let D : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal (fun i : Fin m ↦ ((x.snd i)⁻¹) ^ 2)
  have hD_pos : D.PosDef := Matrix.PosDef.diagonal fun i ↦ sq_pos_of_pos (inv_pos.2 (hx i))
  have hD_det : D.det = (∏ i : Fin m, x.snd i) ^ (-2 : ℝ) := by
    rw [Matrix.det_diagonal, Finset.prod_pow, Finset.prod_inv_distrib, inv_pow,
      ← Real.rpow_natCast, ← Real.rpow_neg hP_pos.le]; norm_num
  simp_rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  rw [det_smul_add_smul_vecMulVec hD_pos.det_pos.ne', barrierTwo_diag_dot hx, hD_det,
    Fintype.card_fin, mul_pow, mul_pow]
  have hpow : ((∏ i : Fin m, x.snd i) ^ γ) ^ d * ((∏ i : Fin m, x.snd i) ^ γ) ^ m *
      (∏ i : Fin m, x.snd i) ^ (-2 : ℝ) = (∏ i : Fin m, x.snd i) ^ ((d + m : ℝ) * γ - 2) := by
    rw [← Real.rpow_natCast (_ ^ γ) d, ← Real.rpow_mul hP_pos.le,
      ← Real.rpow_natCast (_ ^ γ) m, ← Real.rpow_mul hP_pos.le,
      ← Real.rpow_add hP_pos, ← Real.rpow_add hP_pos]
    congr 1; ring
  rw [← hpow]; ring

private lemma barrierTwo_hessian_posDef {d m : ℕ} (hm : 0 < m) {Λ γ R : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : (m : ℝ) * γ < 1) (hΛR : (1 + m * γ) * R ^ 2 ≤ (1 - m * γ) * Λ)
    {x : ProdEuclid d m} (hx1 : ‖x.fst‖ < R) (hx2 : ∀ i : Fin m, 0 < x.snd i) :
    (LinearMap.toMatrix (stdProdBasis d m).toBasis (stdProdBasis d m).toBasis
      (fderiv ℝ (∇ (barrierTwo d m Λ γ)) x : _ →ₗ[ℝ] _)).PosDef := by
  have _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hP_pos : 0 < ∏ i : Fin m, x.snd i := Finset.prod_pos fun i _ ↦ hx2 i
  rw [(hasFDerivAt_gradient_barrierTwo Λ γ hx2).fderiv, toMatrix_hessianTwoCLM Λ γ,
    posDef_fromBlocks_iff, barrierTwo_hessian_schur Λ γ hx2]
  refine ⟨Matrix.PosDef.one.smul (by positivity), Matrix.PosDef.smul ?_ (by positivity)⟩
  let D : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal (fun i : Fin m ↦ ((x.snd i)⁻¹) ^ 2)
  have hD_pos : D.PosDef := Matrix.PosDef.diagonal fun i ↦ sq_pos_of_pos (inv_pos.2 (hx2 i))
  have hR2 : ‖x.fst‖ ^ 2 < R ^ 2 :=
    (sq_lt_sq₀ (norm_nonneg _) (lt_of_le_of_lt (norm_nonneg _) hx1).le).2 hx1
  have hR2_le_Λ : R ^ 2 ≤ Λ := by
    have hmg : 0 ≤ m * γ := by positivity
    exact le_of_mul_le_mul_left ((by nlinarith [sq_nonneg R] :
      (1 - m * γ) * R ^ 2 ≤ (1 + m * γ) * R ^ 2).trans hΛR) (by linarith)
  have hp_pos : 0 < Λ - ‖x.fst‖ ^ 2 := by linarith
  rw [posDef_smul_add_smul_vecMulVec_iff hD_pos hp_pos,
    det_smul_add_smul_vecMulVec hD_pos.det_pos.ne', barrierTwo_diag_dot hx2]
  have hlin : 0 < (1 - m * γ) * Λ - (1 + m * γ) * ‖x.fst‖ ^ 2 := by
    have : 0 < (1 + m * γ) * (R ^ 2 - ‖x.fst‖ ^ 2) := mul_pos (by positivity) (by linarith)
    linarith
  rw [show (Λ - ‖x.fst‖ ^ 2) + -(γ * (‖x.fst‖ ^ 2 + Λ)) * (m : ℝ) =
    (1 - m * γ) * Λ - (1 + m * γ) * ‖x.fst‖ ^ 2 by ring]
  exact mul_pos (mul_pos (pow_pos hp_pos _) hlin) hD_pos.det_pos

private lemma barrierTwo_beta_spec {d m : ℕ} (hm : 0 < m) {α : ℝ}
    (hα_lo : (2 : ℝ) * d - 2 * (d + m) < α) (hα_hi : α < (2 : ℝ) * d - (d + m)) :
    let β := (α + 2 * m) / (d + m)
    let γ := β / m
    0 < β ∧ β < 1 ∧ 0 < γ ∧ (m : ℝ) * γ = β ∧
      γ = (α + 2 * m) / ((d + m) * m) ∧ (d + m : ℝ) * γ - 2 = α / m := by
  have hdm : (0 : ℝ) < d + m := by positivity
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hβ₀ : 0 < (α + 2 * m) / (d + m) := div_pos (by linarith) hdm
  refine ⟨hβ₀, (div_lt_one hdm).2 (by linarith), div_pos hβ₀ hm_real,
    mul_div_cancel₀ _ hm_real.ne', div_div _ _ _, by field_simp [hdm.ne', hm_real.ne']; ring⟩

private lemma barrierTwo_det_le {d m : ℕ} (hm : 0 < m) {α M R Λ : ℝ}
    (hα_lo : (2 : ℝ) * d - 2 * (d + m) < α) (hα_hi : α < (2 : ℝ) * d - (d + m))
    (hM : 0 < M) (hΛ : R ^ 2 + 1 ≤ Λ)
    (hΛR : (1 + (α + 2 * m) / (d + m)) * R ^ 2 +
        M / (2 ^ d * ((α + 2 * m) / ((d + m) * m)) ^ m) ≤ (1 - (α + 2 * m) / (d + m)) * Λ)
    {x : ProdEuclid d m} (hx1 : ‖x.fst‖ < R) (hx2 : ∀ i : Fin m, 0 < x.snd i) :
    M * (∏ i : Fin m, x.snd i) ^ (α / m) ≤
      (fderiv ℝ (∇ (barrierTwo d m Λ ((α + 2 * m) / ((d + m) * m)))) x).det := by
  obtain ⟨_, _, hγ₀, hmγ, hγ_eq, hexp⟩ := barrierTwo_beta_spec hm hα_lo hα_hi
  set β := (α + 2 * m) / (d + m); set γ := β / m
  rw [← hγ_eq, barrierTwo_hessian_det hm Λ γ hx2, hmγ, hexp]
  have hR2 : ‖x.fst‖ ^ 2 < R ^ 2 :=
    (sq_lt_sq₀ (norm_nonneg _) (lt_of_le_of_lt (norm_nonneg _) hx1).le).2 hx1
  refine mul_le_mul_of_nonneg_right (barrier_mul_det_lower (by positivity) hM
    (one_le_pow₀ (by linarith)) (by rw [← hγ_eq] at hΛR; nlinarith))
    (Real.rpow_nonneg (Finset.prod_pos fun i _ ↦ hx2 i).le _)

private lemma closure_setOf_norm_fst_lt_and_forall_pos_snd (d m : ℕ) {R : ℝ} (hR : 0 < R) :
    closure {x : ProdEuclid d m | ‖x.fst‖ < R ∧ ∀ i : Fin m, 0 < x.snd i} =
      {x : ProdEuclid d m | ‖x.fst‖ ≤ R ∧ ∀ i : Fin m, 0 ≤ x.snd i} := by
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin m))).toHomeomorph
  let e₂ := (EuclideanSpace.equiv (Fin m) ℝ).toHomeomorph
  have hS : {x : ProdEuclid d m | ‖x.fst‖ < R ∧ ∀ i : Fin m, 0 < x.snd i} = e ⁻¹'
      (Metric.ball 0 R ×ˢ (e₂ ⁻¹' (Set.univ.pi fun _ ↦ Set.Ioi (0 : ℝ)))) := by
    ext x; simp [e, e₂, Metric.mem_ball, dist_zero_right]
  have hT : {x : ProdEuclid d m | ‖x.fst‖ ≤ R ∧ ∀ i : Fin m, 0 ≤ x.snd i} = e ⁻¹'
      (Metric.closedBall 0 R ×ˢ (e₂ ⁻¹' (Set.univ.pi fun _ ↦ Set.Ici (0 : ℝ)))) := by
    ext x; simp [e, e₂, Metric.mem_closedBall, dist_zero_right, Pi.le_def]
  rw [hS, hT, ← e.preimage_closure, closure_prod_eq, closure_ball 0 hR.ne',
    ← e₂.preimage_closure, closure_pi_set]; simp [closure_Ioi]

private lemma convexOn_barrierTwo_of_subset {d m : ℕ} (hm : 0 < m) {Λ γ R : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : (m : ℝ) * γ < 1) (hΛR : (1 + m * γ) * R ^ 2 ≤ (1 - m * γ) * Λ)
    {U : Set (ProdEuclid d m)} (hUo : IsOpen U) (hUc : Convex ℝ U)
    (hUR : U ⊆ {x | ‖x.fst‖ < R ∧ ∀ i : Fin m, 0 < x.snd i}) :
    ConvexOn ℝ U (barrierTwo d m Λ γ) := by
  refine TauCeti.convexOn_of_hasFDerivAt_gradient hUc hUo
    (fun x hx ↦ (contDiffAt_barrierTwo Λ γ (hUR hx).2).differentiableAt two_ne_zero)
    (fun x hx ↦ hasFDerivAt_gradient_barrierTwo Λ γ (hUR hx).2) fun x hx v ↦ ?_
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · rw [← (hasFDerivAt_gradient_barrierTwo Λ γ (hUR hx).2).fderiv]
    exact (posDef_toMatrix_pos_inner _
      (barrierTwo_hessian_posDef hm hγ₀ hγ₁ hΛR (hUR hx).1 (hUR hx).2) hv).le

/-- `barrierTwo d m Λ γ` is convex on `{x | ‖x.fst‖ ≤ R ∧ ∀ i, 0 ≤ x.snd i}` when `0 < m`,
`0 < R`, `0 < γ`, `m * γ < 1`, and `(1 + m * γ) * R ^ 2 ≤ (1 - m * γ) * Λ`. -/
theorem convexOn_barrierTwo {d m : ℕ} (hm : 0 < m) {Λ γ R : ℝ} (hR : 0 < R) (hγ₀ : 0 < γ)
    (hγ₁ : (m : ℝ) * γ < 1) (hΛR : (1 + m * γ) * R ^ 2 ≤ (1 - m * γ) * Λ) :
    ConvexOn ℝ {x : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) |
      ‖x.fst‖ ≤ R ∧ ∀ i : Fin m, 0 ≤ x.snd i} (barrierTwo d m Λ γ) := by
  let S : Set (ProdEuclid d m) := {x | ‖x.fst‖ < R ∧ ∀ i : Fin m, 0 < x.snd i}
  have hS_open : IsOpen S :=
    (isOpen_lt (fstL d m).continuous.norm continuous_const).inter (isOpen_setOf_forall_pos_snd d m)
  have hS_conv : Convex ℝ S := convex_iff_add_mem.2 fun x hx y hy a b ha hb hab ↦ ⟨by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · obtain rfl : b = 1 := by linarith
      simpa using hy.1
    · calc ‖(a • x + b • y).fst‖ ≤ ‖a • x.fst‖ + ‖b • y.fst‖ := norm_add_le _ _
        _ = a * ‖x.fst‖ + b * ‖y.fst‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ < a * R + b * R := add_lt_add_of_lt_of_le
            (mul_lt_mul_of_pos_left hx.1 ha') (mul_le_mul_of_nonneg_left hy.1.le hb)
        _ = R := by linear_combination R * hab, fun i ↦ by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · obtain rfl : b = 1 := by linarith
      simpa using hy.2 i
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hx.2 i)) (mul_nonneg hb (hy.2 i).le)⟩
  rw [← closure_setOf_norm_fst_lt_and_forall_pos_snd d m hR]
  exact (convexOn_barrierTwo_of_subset hm hγ₀ hγ₁ hΛR hS_open hS_conv Subset.rfl
    ).closure_of_continuousOn (continuous_barrierTwo Λ hγ₀.le).continuousOn

/-- Aleksandrov Monge–Ampère density comparison for `barrierTwo` on any open convex
`U ⊆ {x | ‖x.fst‖ < R ∧ ∀ i, 0 < x.snd i}`. -/
theorem withDensity_le_mongeAmpereMeasure_barrierTwo {d m : ℕ} (hm : 0 < m)
    {α M R Λ : ℝ} (hα_lo : (2 : ℝ) * d - 2 * (d + m) < α)
    (hα_hi : α < (2 : ℝ) * d - (d + m)) (hM : 0 < M) (hΛ : R ^ 2 + 1 ≤ Λ)
    (hΛR : (1 + (α + 2 * m) / (d + m)) * R ^ 2 +
        M / (2 ^ d * ((α + 2 * m) / ((d + m) * m)) ^ m) ≤ (1 - (α + 2 * m) / (d + m)) * Λ)
    {U : Set (WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)))}
    [DecidablePred (· ∈ U)] (hUo : IsOpen U) (hUc : Convex ℝ U)
    (hUR : U ⊆ {x | ‖x.fst‖ < R ∧ ∀ i : Fin m, 0 < x.snd i}) :
    (volume.restrict U).withDensity
        (fun x ↦ ENNReal.ofReal (M * (∏ i : Fin m, x.snd i) ^ (α / m))) ≤
      TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ U then
        (barrierTwo d m Λ ((α + 2 * m) / ((d + m) * m)) x : EReal) else ⊤) := by
  obtain ⟨_, _, hγ₀, hmγ, hγ_eq, _⟩ := barrierTwo_beta_spec hm hα_lo hα_hi
  set β := (α + 2 * m) / (d + m); set γ := β / m
  have hC0 : (0 : ℝ) < 2 ^ d * γ ^ m := by positivity
  have hΛR' : (1 + m * γ) * R ^ 2 ≤ (1 - m * γ) * Λ := by
    rw [hmγ]; have : 0 < M / (2 ^ d * γ ^ m) := div_pos hM hC0; rw [hγ_eq] at this; linarith
  rw [← hγ_eq, TauCeti.mongeAmpereMeasure_ite_eq_withDensity_det volume hUo
    (convexOn_barrierTwo_of_subset hm hγ₀ (by rwa [hmγ]) hΛR' hUo hUc hUR)
    (fun x hx ↦ ((contDiffAt_barrierTwo Λ γ (hUR hx).2).differentiableAt
      two_ne_zero).differentiableWithinAt)
    (fun x hx ↦ (hasFDerivAt_gradient_barrierTwo Λ γ
      (hUR hx).2).differentiableAt.differentiableWithinAt)]
  refine withDensity_mono (ae_restrict_of_forall_mem hUo.measurableSet fun x hx ↦ ?_)
  rw [hγ_eq]; exact ENNReal.ofReal_le_ofReal (barrierTwo_det_le hm hα_lo hα_hi hM hΛ hΛR
    (hUR hx).1 (hUR hx).2)

/-- Combined subsolution statement for `barrierTwo`: produces `Λ > R ^ 2` satisfying the
pointwise Hessian/determinant bounds, convexity on `{‖y‖ ≤ R ∧ ∀ i, 0 ≤ z i}`, and the
Aleksandrov Monge–Ampère measure inequality on every open convex
`U ⊆ {x | ‖x.fst‖ < R ∧ ∀ i, 0 < x.snd i}`. -/
theorem exists_barrierTwo {d m : ℕ} (hm : 0 < m)
    {α M R : ℝ} (hα_lo : (2 : ℝ) * d - 2 * (d + m) < α)
    (hα_hi : α < (2 : ℝ) * d - (d + m)) (hM : 0 < M) (hR : 0 < R) :
    let β := (α + 2 * m) / (d + m)
    let γ := β / m
    ∃ Λ > R ^ 2,
      (∀ x : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)),
        ‖x.fst‖ < R → (∀ i : Fin m, 0 < x.snd i) → ContDiffAt ℝ 2 (barrierTwo d m Λ γ) x ∧
          (LinearMap.toMatrix
            ((EuclideanSpace.basisFun (Fin d) ℝ).prod (EuclideanSpace.basisFun (Fin m) ℝ)).toBasis
            ((EuclideanSpace.basisFun (Fin d) ℝ).prod (EuclideanSpace.basisFun (Fin m) ℝ)).toBasis
            (fderiv ℝ (∇ (barrierTwo d m Λ γ)) x : _ →ₗ[ℝ] _)).PosDef ∧
          (∀ v, v ≠ 0 → 0 < ⟪fderiv ℝ (∇ (barrierTwo d m Λ γ)) x v, v⟫_ℝ) ∧
          M * (∏ i : Fin m, x.snd i) ^ (α / m) ≤ (fderiv ℝ (∇ (barrierTwo d m Λ γ)) x).det) ∧
      ConvexOn ℝ {x : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) |
        ‖x.fst‖ ≤ R ∧ ∀ i : Fin m, 0 ≤ x.snd i} (barrierTwo d m Λ γ) ∧
      ∀ (U : Set (WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))))
        [DecidablePred (· ∈ U)], IsOpen U → Convex ℝ U →
          U ⊆ {x | ‖x.fst‖ < R ∧ ∀ i : Fin m, 0 < x.snd i} →
          (volume.restrict U).withDensity
              (fun x ↦ ENNReal.ofReal (M * (∏ i : Fin m, x.snd i) ^ (α / m))) ≤
            TauCeti.mongeAmpereMeasure volume
              (fun x ↦ if x ∈ U then (barrierTwo d m Λ γ x : EReal) else ⊤) := by
  intro β γ; obtain ⟨_, _, hγ₀, hmγ, hγ_eq, _⟩ := barrierTwo_beta_spec hm hα_lo hα_hi
  have hC0 : (0 : ℝ) < 2 ^ d * γ ^ m := by positivity
  let Λ : ℝ := max (R ^ 2 + 1) (((1 + β) * R ^ 2 + M / (2 ^ d * γ ^ m)) / (1 - β))
  have hΛ_lo : R ^ 2 + 1 ≤ Λ := le_max_left _ _
  have hΛR : (1 + β) * R ^ 2 + M / (2 ^ d * γ ^ m) ≤ (1 - β) * Λ := by
    have hle := le_max_right (R ^ 2 + 1) (((1 + β) * R ^ 2 + M / (2 ^ d * γ ^ m)) / (1 - β))
    rw [div_le_iff₀ (by linarith)] at hle; linarith
  have hΛR' : (1 + m * γ) * R ^ 2 ≤ (1 - m * γ) * Λ := by rw [hmγ]; linarith [div_pos hM hC0]
  refine ⟨Λ, lt_of_lt_of_le (lt_add_one _) hΛ_lo, fun x hx1 hx2 ↦ ?_,
    convexOn_barrierTwo hm hR hγ₀ (by rwa [hmγ]) hΛR', fun U _ hUo hUc hUR ↦ ?_⟩
  · have hpd := barrierTwo_hessian_posDef hm hγ₀ (by rwa [hmγ]) hΛR' hx1 hx2
    refine ⟨contDiffAt_barrierTwo Λ γ hx2, hpd, fun v hv ↦ posDef_toMatrix_pos_inner _ hpd hv, ?_⟩
    dsimp only [γ, β] at hΛR ⊢; rw [hγ_eq]; rw [hγ_eq] at hΛR
    exact barrierTwo_det_le hm hα_lo hα_hi hM hΛ_lo hΛR hx1 hx2
  · dsimp only [γ, β] at hΛR ⊢; rw [hγ_eq]
    exact withDensity_le_mongeAmpereMeasure_barrierTwo hm hα_lo hα_hi hM hΛ_lo
      (by rwa [← hγ_eq]) hUo hUc hUR

/-- **Second barrier.** Given `0 < m`,
`2d - 2(d + m) < α < 2d - (d + m)`, `M > 0`, and `R > 0`, setting `β = (α + 2m) / (d + m) ∈ (0, 1)`
and `γ = β / m`, there exists `Λ > R ^ 2` such that `barrierTwo d m Λ γ` is `C²`, has positive
definite Hessian, and satisfies `det D²f ≥ M (∏ i, z i) ^ (α / m)` wherever `‖y‖ < R` and
`∀ i, 0 < z i`. -/
theorem exists_barrierTwo_hessian_posDef_and_det_le {d m : ℕ} (hm : 0 < m)
    {α M R : ℝ} (hα_lo : (2 : ℝ) * d - 2 * (d + m) < α)
    (hα_hi : α < (2 : ℝ) * d - (d + m)) (hM : 0 < M) (hR : 0 < R) :
    let β := (α + 2 * m) / (d + m); let γ := β / m
    ∃ Λ > R ^ 2, ∀ x : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)),
      ‖x.fst‖ < R → (∀ i : Fin m, 0 < x.snd i) → ContDiffAt ℝ 2 (barrierTwo d m Λ γ) x ∧
        (LinearMap.toMatrix
          ((EuclideanSpace.basisFun (Fin d) ℝ).prod (EuclideanSpace.basisFun (Fin m) ℝ)).toBasis
          ((EuclideanSpace.basisFun (Fin d) ℝ).prod (EuclideanSpace.basisFun (Fin m) ℝ)).toBasis
          (fderiv ℝ (∇ (barrierTwo d m Λ γ)) x : _ →ₗ[ℝ] _)).PosDef ∧
        (∀ v, v ≠ 0 → 0 < ⟪fderiv ℝ (∇ (barrierTwo d m Λ γ)) x v, v⟫_ℝ) ∧
        M * (∏ i : Fin m, x.snd i) ^ (α / m) ≤ (fderiv ℝ (∇ (barrierTwo d m Λ γ)) x).det := by
  obtain ⟨Λ, hΛ, hpt, _, _⟩ := exists_barrierTwo hm hα_lo hα_hi hM hR; exact ⟨Λ, hΛ, hpt⟩

end Papers.arxiv_2610_12165
end
