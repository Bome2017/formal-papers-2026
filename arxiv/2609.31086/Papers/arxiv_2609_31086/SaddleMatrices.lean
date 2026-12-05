module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Veronica Centorrino, Rawan Hoteit, Efe C.
   Balta, John Lygeros, "SPPID: Saddle-Point PID for Constrained Optimization", arXiv:2609.31086
   (v1), https://arxiv.org/abs/2609.31086. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Contraction
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.Block

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Analysis.Matrix.Loewner.Kantorovich
import PaperLib.Analysis.Matrix.MetricEquivalence
import PaperLib.Optimization.Conic.SProcedure
import PaperLib.Optimization.NonlinearProgramming.NullSpaceProjection
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Logarithmic Norms and Linear Matrix Inequalities for Saddle-Point Matrices

Appendix A of Veronica Centorrino, Rawan Hoteit, Efe C. Balta, and John Lygeros,
*SPPID: Saddle-Point PID for Constrained Optimization* (`arXiv:2609.31086v1`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), establishing weighted
logarithmic-norm bounds for equality- and inequality-constrained saddle-point dynamics.

## Main declarations

- **Loewner, spectral, and weighted logarithmic-norm helpers**:
  `smul_one_le_inv_of_le_smul_one`, `inv_le_smul_one_of_smul_one_le`, `transpose_mul_mul_mono`,
  `transpose_mul_mul_le_smul_transpose_mul`, `smul_transpose_mul_le_transpose_mul_mul`,
  `le_l2_opNorm_smul_one_of_isSymm`, `transpose_mul_self_le_smul_one_of_mul_transpose_le`,
  `sq_le_smul_self_of_le_smul_one`, `card_le_of_mul_transpose_posDef`, `weightedLogNormOn`,
  `weightedLogNormOn_def`, `weightedLogNormOn_eq`, `lmi_iff_forall_inner_le`,
  `lmi_iff_weightedLogNormOn_le`.
- **Scaled saddle matrices**: `saddleMatrix`, `saddleMatrix_def`, `saddleAlpha`,
  `saddleAlpha_def`, `saddleCeq`, `saddleCeq_def`, `saddleMetricP`, `saddleMetricP_def`,
  `saddleAlpha_pos`, `saddleCeq_pos`, `saddleMetricP_posDef`, `saddle_lmi`,
  `saddle_weightedLogNormOn_le`, `saddle_inner_le`.
- **Qu–Li inequality and generalized saddle matrices**: `quLi_lemma_six`, `genSaddleMatrix`,
  `genSaddleMatrix_def`, `genSaddleX`, `genSaddleX_def`, `genSaddleGamma`, `genSaddleGamma_def`,
  `genSaddleMetricP`, `genSaddleMetricP_def`, `genSaddleCin`, `genSaddleCin_def`,
  `genSaddleX_nonneg`, `genSaddleGamma_pos`, `genSaddleCin_pos`, `genSaddleMetricP_posDef`,
  `genSaddle_lmi`, `genSaddle_weightedLogNormOn_le`, `genSaddle_inner_le`.
- **Concrete non-vacuity witnesses**: `saddle_witness_fin2_fin1` (non-diagonal `n = 2, p = 1`,
  non-commuting `M` and `B`) and `genSaddle_witness_fin3_fin2` (non-diagonal `n = 3, m = 2`,
  non-commuting `B`, `Cᵀ * C`, and `G`).

## Source correspondence

- `sections/appendix.tex`, Lemma A.1: `saddleMatrix`, `saddleAlpha`,
  `saddleCeq`, `saddleMetricP`, `saddleMetricP_posDef`, `saddle_lmi`,
  `saddle_weightedLogNormOn_le`, `saddle_inner_le`.
- `sections/appendix.tex` (citing Qu and Li, 2019, Lemma 6): `quLi_lemma_six`.
- `sections/appendix.tex`, Lemma A.2: `genSaddleMatrix`,
  `genSaddleX`, `genSaddleGamma`, `genSaddleMetricP`, `genSaddleCin`, `genSaddleMetricP_posDef`,
  `genSaddle_lmi`, `genSaddle_weightedLogNormOn_le`, `genSaddle_inner_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_31086

open Matrix
open scoped InnerProductSpace MatrixOrder

noncomputable section

/-! ### 1. Loewner Order, Congruence, Spectral, and Weighted Log-Norm Helpers -/

section LoewnerHelpers

private lemma smul_one_inv {n : Type*} [Fintype n] [DecidableEq n] (c : ℝ) :
    (c • (1 : Matrix n n ℝ))⁻¹ = c⁻¹ • (1 : Matrix n n ℝ) := by
  by_cases hc : c = 0
  · simp [hc]
  · let _ : Invertible c := invertibleOfNonzero hc
    rw [Matrix.inv_smul (1 : Matrix n n ℝ) c (by simp : IsUnit (1 : Matrix n n ℝ).det),
      inv_one, invOf_eq_inv]

private lemma posSemidef_fromBlocks_zero₂₂ {m n : Type*} [Finite m] [Finite n]
    {D : Matrix n n ℝ} (hD : D.PosSemidef) :
    (Matrix.fromBlocks (0 : Matrix m m ℝ) 0 0 D).PosSemidef := by
  classical
  have := Fintype.ofFinite m; have := Fintype.ofFinite n
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr ?_, fun v ↦ ?_⟩
  · simp only [Matrix.IsSymm, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
      (Matrix.isHermitian_iff_isSymm.mp hD.isHermitian).eq]
  · have hsum : v ⬝ᵥ ((Matrix.fromBlocks (0 : Matrix m m ℝ) 0 0 D) *ᵥ v) =
        (v ∘ Sum.inr) ⬝ᵥ D *ᵥ (v ∘ Sum.inr) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, zero_mul, mul_zero, add_zero, zero_add, Finset.sum_const_zero,
        Function.comp_apply]
    rw [star_trivial, hsum]
    simpa only [star_trivial] using hD.dotProduct_mulVec_nonneg (v ∘ Sum.inr)

private lemma posDef_fromBlocks_iff₂₂ {m n : Type*} [Finite m] [Fintype n] [DecidableEq n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) {D : Matrix n n ℝ} (hD : D.PosDef) :
    (Matrix.fromBlocks A B Bᵀ D).PosDef ↔ (A - B * D⁻¹ * Bᵀ).PosDef := by
  rw [show Matrix.fromBlocks A B Bᵀ D = -Matrix.fromBlocks (-A) (-B) (-B)ᵀ (-D) by
      rw [Matrix.fromBlocks_neg, neg_neg, neg_neg, Matrix.transpose_neg, neg_neg, neg_neg],
    show A - B * D⁻¹ * Bᵀ = -((-A) + (-B) * D⁻¹ * (-B)ᵀ) by
      simp only [Matrix.neg_mul, Matrix.transpose_neg, Matrix.mul_neg, neg_neg, sub_eq_add_neg,
        neg_add]]
  exact Matrix.neg_fromBlocks_posDef_iff_of_posDef₂₂ (-A) (-B) hD

private lemma posSemidef_fromBlocks_iff₂₂ {m n : Type*} [Finite m]
    [Fintype n] [DecidableEq n] (A : Matrix m m ℝ) (B : Matrix m n ℝ)
    {D : Matrix n n ℝ} (hD : D.PosDef) :
    (Matrix.fromBlocks A B Bᵀ D).PosSemidef ↔ (A - B * D⁻¹ * Bᵀ).PosSemidef := by
  let _ : Invertible D := hD.isUnit.invertible
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hD.fromBlocks₂₂ A B

private lemma isSymm_of_le_smul_one {n : Type*} [DecidableEq n] {A : Matrix n n ℝ} {a : ℝ}
    (hle : A ≤ a • (1 : Matrix n n ℝ)) : A.IsSymm := by
  simpa using (show (a • (1 : Matrix n n ℝ)).IsSymm by
    rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_one]).sub
    (Matrix.isHermitian_iff_isSymm.mp (Matrix.le_iff.mp hle).isHermitian)

private lemma smul_le_smul_of_nonneg_mat {n : Type*} {c : ℝ} (hc : 0 ≤ c)
    {A B : Matrix n n ℝ} (hab : A ≤ B) : c • A ≤ c • B := by
  rw [Matrix.le_iff, ← smul_sub]; exact (Matrix.le_iff.mp hab).smul hc

private lemma smul_le_smul_of_nonneg_left_mat {n : Type*} {a b : ℝ} (hab : a ≤ b)
    {M : Matrix n n ℝ} (hM : 0 ≤ M) : a • M ≤ b • M := by
  rw [Matrix.le_iff, ← sub_smul]; exact hM.posSemidef.smul (sub_nonneg.mpr hab)

private lemma scalar_le_of_smul_one_le_smul_one {n : Type*} [DecidableEq n]
    [Nonempty n] {A : Matrix n n ℝ} {aMin aMax : ℝ}
    (hlo : aMin • (1 : Matrix n n ℝ) ≤ A) (hhi : A ≤ aMax • (1 : Matrix n n ℝ)) :
    aMin ≤ aMax := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have hdiag := (Matrix.le_iff.mp (hlo.trans hhi)).diag_nonneg (i := i₀)
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_nonneg] at hdiag
  simpa using hdiag

/-- Loewner inversion lower bound: if `M.PosDef` and `M ≤ mMax • 1`, then `mMax⁻¹ • 1 ≤ M⁻¹`. -/
theorem smul_one_le_inv_of_le_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.PosDef) {mMax : ℝ} (hle : M ≤ mMax • (1 : Matrix n n ℝ)) :
    mMax⁻¹ • (1 : Matrix n n ℝ) ≤ M⁻¹ := by
  simpa only [smul_one_inv] using hM.inv_le_inv hle

/-- Loewner inversion upper bound: if `0 < mMin` and `mMin • 1 ≤ M`, then `M⁻¹ ≤ mMin⁻¹ • 1`. -/
theorem inv_le_smul_one_of_smul_one_le {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} {mMin : ℝ} (hmMin : 0 < mMin)
    (hle : mMin • (1 : Matrix n n ℝ) ≤ M) :
    M⁻¹ ≤ mMin⁻¹ • (1 : Matrix n n ℝ) := by
  simpa only [smul_one_inv] using (Matrix.PosDef.one.smul hmMin).inv_le_inv hle

/-- Congruence preserves the Loewner order on real matrices: `A ≤ B → Xᵀ * A * X ≤ Xᵀ * B * X`. -/
theorem transpose_mul_mul_mono {m n : Type*} [Fintype m] [Finite n]
    {A B : Matrix m m ℝ} (hab : A ≤ B) (X : Matrix m n ℝ) :
    Xᵀ * A * X ≤ Xᵀ * B * X := by
  rw [Matrix.le_iff] at hab ⊢
  rw [show Xᵀ * B * X - Xᵀ * A * X = Xᴴ * (B - A) * X by
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul]]
  exact hab.conjTranspose_mul_mul_same X

/-- Upper congruence Loewner bound: `A ≤ a • 1 → Xᵀ * A * X ≤ a • (Xᵀ * X)`. -/
theorem transpose_mul_mul_le_smul_transpose_mul {m n : Type*} [Fintype m] [Finite n]
    [DecidableEq m] {A : Matrix m m ℝ} {a : ℝ} (hle : A ≤ a • (1 : Matrix m m ℝ))
    (X : Matrix m n ℝ) : Xᵀ * A * X ≤ a • (Xᵀ * X) := by
  simpa only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] using transpose_mul_mul_mono hle X

/-- Lower congruence Loewner bound: `a • 1 ≤ A → a • (Xᵀ * X) ≤ Xᵀ * A * X`. -/
theorem smul_transpose_mul_le_transpose_mul_mul {m n : Type*} [Fintype m] [Finite n]
    [DecidableEq m] {A : Matrix m m ℝ} {a : ℝ} (hle : a • (1 : Matrix m m ℝ) ≤ A)
    (X : Matrix m n ℝ) : a • (Xᵀ * X) ≤ Xᵀ * A * X := by
  simpa only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] using transpose_mul_mul_mono hle X

section SpectralOrderHelpers

open scoped Matrix.Norms.L2Operator

/-- Every real symmetric matrix `M` is bounded above in the Loewner order by `‖M‖ • 1`. -/
theorem le_l2_opNorm_smul_one_of_isSymm {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℝ} (hM : M.IsSymm) : M ≤ ‖M‖ • (1 : Matrix m m ℝ) := by
  have hI_herm : (‖M‖ • (1 : Matrix m m ℝ)).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_one]
  rw [Matrix.le_iff_forall_inner_toEuclideanLin_le (Matrix.isHermitian_iff_isSymm.mpr hM) hI_herm]
  intro x
  rw [map_smul, LinearMap.smul_apply, inner_smul_right,
    show (1 : Matrix m m ℝ).toEuclideanLin x = x by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply],
    real_inner_self_eq_norm_sq]
  exact ((real_inner_le_norm x _).trans (mul_le_mul_of_nonneg_left
    (Matrix.norm_toEuclideanLin_le M x) (norm_nonneg x))).trans_eq (by ring)

private lemma l2_opNorm_le_of_nonneg_le_smul_one {m : Type*} [Fintype m] [DecidableEq m]
    {B : Matrix m m ℝ} (hB : 0 ≤ B) {b : ℝ} (hb : 0 ≤ b)
    (hle : B ≤ b • (1 : Matrix m m ℝ)) : ‖B‖ ≤ b :=
  (Matrix.l2_opNorm_le_of_le hB.posSemidef hle).trans <| by
    rw [norm_smul, Real.norm_of_nonneg hb]
    exact (mul_le_mul_of_nonneg_left Matrix.l2_opNorm_one_le hb).trans_eq (mul_one b)

/-- Gram symmetry transfer: if `0 ≤ a` and `A * Aᵀ ≤ a • 1`, then `Aᵀ * A ≤ a • 1`. -/
theorem transpose_mul_self_le_smul_one_of_mul_transpose_le {p n : Type*}
    [Fintype p] [DecidableEq p] [Fintype n] [DecidableEq n]
    {A : Matrix p n ℝ} {a : ℝ} (ha : 0 ≤ a) (hle : A * Aᵀ ≤ a • (1 : Matrix p p ℝ)) :
    Aᵀ * A ≤ a • (1 : Matrix n n ℝ) := by
  have hAAt_psd : (A * Aᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
      Matrix.posSemidef_conjTranspose_mul_self Aᵀ
  have hnorm_sq : ‖A‖ ^ 2 ≤ a := by
    have hconj := Matrix.l2_opNorm_conjTranspose_mul_self Aᵀ
    have htr : ‖Aᵀ‖ = ‖A‖ := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.l2_opNorm_conjTranspose A
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose, htr, ← sq]
      at hconj
    exact hconj.symm ▸ l2_opNorm_le_of_nonneg_le_smul_one hAAt_psd.nonneg ha hle
  rw [Matrix.le_iff_forall_inner_toEuclideanLin_le
    (by rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul,
      Matrix.transpose_transpose])
    (by rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_smul,
      Matrix.transpose_one])]; intro x
  rw [map_smul, LinearMap.smul_apply, inner_smul_right,
    show (1 : Matrix n n ℝ).toEuclideanLin x = x by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply],
    real_inner_self_eq_norm_sq,
    show ⟪x, (Aᵀ * A).toEuclideanLin x⟫_ℝ = ‖A.toEuclideanLin x‖ ^ 2 by
      rw [show (Aᵀ * A).toEuclideanLin x = Aᵀ.toEuclideanLin (A.toEuclideanLin x) by
          simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply],
        ← Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
        real_inner_self_eq_norm_sq]]
  exact ((pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec x) 2).trans_eq (by ring)).trans
    (mul_le_mul_of_nonneg_right hnorm_sq (sq_nonneg _))

/-- Loewner square bound: if `0 ≤ B` and `B ≤ b • 1`, then `B * B ≤ b • B`. -/
theorem sq_le_smul_self_of_le_smul_one {m : Type*} [Fintype m] [DecidableEq m]
    {B : Matrix m m ℝ} (hB0 : 0 ≤ B) {b : ℝ} (hle : B ≤ b • (1 : Matrix m m ℝ)) :
    B * B ≤ b • B := by
  by_cases hm : Nonempty m
  · have hb : 0 ≤ b := by
      obtain ⟨i₀⟩ := hm; simpa using (Matrix.le_iff.mp (hB0.trans hle)).diag_nonneg (i := i₀)
    have hnormB := l2_opNorm_le_of_nonneg_le_smul_one hB0 hb hle
    have hB_symm := isSymm_of_le_smul_one hle
    rw [Matrix.le_iff_forall_inner_toEuclideanLin_le
      (by rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul, hB_symm.eq])
      (by rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_smul, hB_symm.eq])]
    intro x
    have hsq : ⟪x, (B * B).toEuclideanLin x⟫_ℝ = ‖B.toEuclideanLin x‖ ^ 2 := by
      rw [show (B * B).toEuclideanLin x = B.toEuclideanLin (B.toEuclideanLin x) by
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]]
      nth_rewrite 1 [← hB_symm.eq]
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
        real_inner_self_eq_norm_sq]
    have hwn := Matrix.norm_toEuclideanLin_sq_le_l2_opNorm_mul_weightedNorm_sq hB0.posSemidef x
    rw [Matrix.weightedNorm_sq_of_posSemidef hB0.posSemidef] at hwn
    have hquad_nn : 0 ≤ ⟪x, B.toEuclideanLin x⟫_ℝ :=
      Matrix.weightedNorm_sq_of_posSemidef hB0.posSemidef x ▸ sq_nonneg (Matrix.weightedNorm B x)
    rw [hsq, map_smul, LinearMap.smul_apply, inner_smul_right]
    exact hwn.trans (mul_le_mul_of_nonneg_right hnormB hquad_nn)
  · rw [not_nonempty_iff] at hm; rw [Subsingleton.elim (B * B) (b • B)]

end SpectralOrderHelpers

/-- Full row rank dimension bound: if `0 < aMin` and `aMin • 1 ≤ A * Aᵀ`, then `p ≤ n`. -/
theorem card_le_of_mul_transpose_posDef {p n : ℕ} {A : Matrix (Fin p) (Fin n) ℝ}
    {aMin : ℝ} (haMin : 0 < aMin) (hle : aMin • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ A * Aᵀ) :
    p ≤ n := by
  have hinj : Function.Injective Aᵀ.mulVecLin := fun u v huv ↦ by
    rw [← sub_eq_zero]; by_contra hne
    have hdiff : Aᵀ *ᵥ (u - v) = 0 := by
      change Aᵀ.mulVecLin (u - v) = 0; rw [map_sub, huv, sub_self]
    have hpos := (Matrix.posDef_of_smul_one_le haMin hle).dotProduct_mulVec_pos hne
    have hzero : star (u - v) ⬝ᵥ (A * Aᵀ) *ᵥ (u - v) = 0 := by
      rw [star_trivial, ← Matrix.mulVec_mulVec, hdiff, Matrix.mulVec_zero, dotProduct_zero]
    linarith
  simpa only [Module.finrank_pi, Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_injective hinj

section WeightedLogNorm

/-- The `P`-weighted Euclidean logarithmic norm associated with a positive-definite real matrix `P`
on a finite index type, delegating to `Matrix.PosDef.weightedLogNorm` (and `0` otherwise). -/
def weightedLogNormOn {ι : Type*} [Fintype ι] (P S : Matrix ι ι ℝ) : ℝ :=
  let _ := Classical.propDecidable P.PosDef
  if hP : P.PosDef then hP.weightedLogNorm S else 0

/-- Definitional expansion of `weightedLogNormOn`. -/
theorem weightedLogNormOn_def {ι : Type*} [Fintype ι] (P S : Matrix ι ι ℝ) :
    weightedLogNormOn P S =
      let _ := Classical.propDecidable P.PosDef
      if hP : P.PosDef then hP.weightedLogNorm S else 0 := rfl

/-- For positive-definite `P`, `weightedLogNormOn P S` equals `hP.weightedLogNorm S`. -/
@[simp]
theorem weightedLogNormOn_eq {ι : Type*} [Fintype ι]
    {P : Matrix ι ι ℝ} (hP : P.PosDef) (S : Matrix ι ι ℝ) :
    weightedLogNormOn P S = hP.weightedLogNorm S := by
  rw [weightedLogNormOn_def]
  exact dite_eq_left hP

/-- Characterization of the LMI `Sᵀ * P + P * S ≤ (2 * b) • P` via the `P`-bilinear pairing. -/
theorem lmi_iff_forall_inner_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P.IsSymm) (S : Matrix ι ι ℝ) (b : ℝ) :
    Sᵀ * P + P * S ≤ (2 * b) • P ↔
      ∀ z : EuclideanSpace ℝ ι,
        ⟪z, (P * S).toEuclideanLin z⟫_ℝ ≤ b * ⟪z, P.toEuclideanLin z⟫_ℝ := by
  have hS_symm : (Sᵀ * P + P * S).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hP.eq, add_comm]
  have hb_symm : ((2 * b) • P).IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_smul, hP.eq]
  rw [Matrix.le_iff_forall_inner_toEuclideanLin_le
    (Matrix.isHermitian_iff_isSymm.mpr hS_symm) (Matrix.isHermitian_iff_isSymm.mpr hb_symm)]
  refine forall_congr' fun z ↦ ?_
  have hcross : ⟪z, (Sᵀ * P).toEuclideanLin z⟫_ℝ = ⟪z, (P * S).toEuclideanLin z⟫_ℝ := by
    rw [show (Sᵀ * P).toEuclideanLin z = Sᵀ.toEuclideanLin (P.toEuclideanLin z) by
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply],
      show (P * S).toEuclideanLin z = P.toEuclideanLin (S.toEuclideanLin z) by
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply],
      ← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
      Matrix.inner_toEuclideanLin_comm (Matrix.isHermitian_iff_isSymm.mpr hP), real_inner_comm]
  rw [show ⟪z, (Sᵀ * P + P * S).toEuclideanLin z⟫_ℝ = 2 * ⟪z, (P * S).toEuclideanLin z⟫_ℝ by
    rw [map_add, LinearMap.add_apply, inner_add_right, hcross]; ring,
    map_smul, LinearMap.smul_apply, inner_smul_right]
  constructor <;> intro h <;> linarith

/-- Equivalence between the Lyapunov LMI `Sᵀ * P + P * S ≤ (2 * b) • P` and the `P`-weighted
logarithmic-norm bound `weightedLogNormOn P S ≤ b` for positive-definite `P`. -/
theorem lmi_iff_weightedLogNormOn_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hP : P.PosDef) (S : Matrix ι ι ℝ) (b : ℝ) :
    Sᵀ * P + P * S ≤ (2 * b) • P ↔ weightedLogNormOn P S ≤ b := by
  classical
  rw [weightedLogNormOn_eq hP, add_comm (Sᵀ * P) (P * S), hP.weightedLogNorm_le_iff S b]

end WeightedLogNorm

end LoewnerHelpers

/-! ### 2. Scaled Saddle-Point Matrices -/

section ScaledSaddleMatrices

/-- The scaled saddle-point matrix `[[-(M⁻¹ * B), -(M⁻¹ * Aᵀ)], [Θ * A, 0]]` on `Fin n ⊕ Fin p`.
-/
def saddleMatrix {n p : ℕ} (M B : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin p) (Fin n) ℝ) (Θ : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin n ⊕ Fin p) (Fin n ⊕ Fin p) ℝ :=
  Matrix.fromBlocks (-(M⁻¹ * B)) (-(M⁻¹ * Aᵀ)) (Θ * A) 0

/-- Definitional expansion of `saddleMatrix`. -/
theorem saddleMatrix_def {n p : ℕ} (M B : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin p) (Fin n) ℝ) (Θ : Matrix (Fin p) (Fin p) ℝ) :
    saddleMatrix M B A Θ = Matrix.fromBlocks (-(M⁻¹ * B)) (-(M⁻¹ * Aᵀ)) (Θ * A) 0 := by rfl

/-- The off-diagonal coupling weight `(1 / 2) * min (mMin / bMax) (θMax⁻¹ * (bMin / aMax))`. -/
def saddleAlpha (mMin bMin bMax aMax θMax : ℝ) : ℝ :=
  (1 / 2 : ℝ) * min (mMin / bMax) (θMax⁻¹ * (bMin / aMax))

/-- Definitional expansion of `saddleAlpha`. -/
theorem saddleAlpha_def (mMin bMin bMax aMax θMax : ℝ) :
    saddleAlpha mMin bMin bMax aMax θMax =
      (1 / 2 : ℝ) * min (mMin / bMax) (θMax⁻¹ * (bMin / aMax)) := by rfl

/-- The certified contraction rate `c_eq = (1 / 2) * α * θMin * (aMin / mMax)`. -/
def saddleCeq (mMax aMin θMin α : ℝ) : ℝ :=
  (1 / 2 : ℝ) * α * θMin * (aMin / mMax)

/-- Definitional expansion of `saddleCeq`. -/
theorem saddleCeq_def (mMax aMin θMin α : ℝ) :
    saddleCeq mMax aMin θMin α = (1 / 2 : ℝ) * α * θMin * (aMin / mMax) := by rfl

/-- The symmetric contraction metric `P = [[M, α • Aᵀ], [α • A, Θ⁻¹]]` on `Fin n ⊕ Fin p`. -/
def saddleMetricP {n p : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin p) (Fin n) ℝ) (Θ : Matrix (Fin p) (Fin p) ℝ) (α : ℝ) :
    Matrix (Fin n ⊕ Fin p) (Fin n ⊕ Fin p) ℝ :=
  Matrix.fromBlocks M (α • Aᵀ) (α • A) Θ⁻¹

/-- Definitional expansion of `saddleMetricP`. -/
theorem saddleMetricP_def {n p : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin p) (Fin n) ℝ) (Θ : Matrix (Fin p) (Fin p) ℝ) (α : ℝ) :
    saddleMetricP M A Θ α = Matrix.fromBlocks M (α • Aᵀ) (α • A) Θ⁻¹ := by rfl

/-- Strict positivity of `saddleAlpha` under positive spectral bounds. -/
theorem saddleAlpha_pos {mMin bMin bMax aMax θMax : ℝ}
    (hmMin : 0 < mMin) (hbMin : 0 < bMin) (hbMax : 0 < bMax)
    (haMax : 0 < aMax) (hθMax : 0 < θMax) :
    0 < saddleAlpha mMin bMin bMax aMax θMax := by rw [saddleAlpha_def]; positivity

/-- Strict positivity of `saddleCeq` under positive parameters. -/
theorem saddleCeq_pos {mMax aMin θMin α : ℝ}
    (hmMax : 0 < mMax) (haMin : 0 < aMin) (hθMin : 0 < θMin) (hα : 0 < α) :
    0 < saddleCeq mMax aMin θMin α := by rw [saddleCeq_def]; positivity

/-- Positive definiteness of the scaled saddle metric `saddleMetricP`. -/
theorem saddleMetricP_posDef {n p : ℕ}
    {M B : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin p) (Fin n) ℝ}
    {Θ : Matrix (Fin p) (Fin p) ℝ}
    {mMin bMin bMax aMax θMin θMax : ℝ}
    (hmMin : 0 < mMin) (hbMin : 0 < bMin) (hbMax : 0 < bMax)
    (haMax : 0 < aMax) (hθMin : 0 < θMin) (hθMax : 0 < θMax)
    (hM_lo : mMin • 1 ≤ M) (hB_lo : bMin • 1 ≤ B) (hB_hi : B ≤ bMax • 1)
    (hA_hi : A * Aᵀ ≤ aMax • 1) (hΘ_lo : θMin • 1 ≤ Θ) (hΘ_hi : Θ ≤ θMax • 1) :
    (saddleMetricP M A Θ (saddleAlpha mMin bMin bMax aMax θMax)).PosDef := by
  let α : ℝ := saddleAlpha mMin bMin bMax aMax θMax
  have hΘ_pd := Matrix.posDef_of_smul_one_le hθMin hΘ_lo
  rw [saddleMetricP_def, show α • A = (α • Aᵀ)ᵀ by
    rw [Matrix.transpose_smul, Matrix.transpose_transpose]]
  refine (posDef_fromBlocks_iff₂₂ M (α • Aᵀ) hΘ_pd.inv).mpr ?_
  by_cases hn : n = 0
  · subst hn
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    exact ⟨by ext i; exact i.elim0, fun x hx ↦ (hx (Subsingleton.elim x 0)).elim⟩
  · have : NeZero n := ⟨hn⟩
    have hΘinv_inv : (Θ⁻¹)⁻¹ = Θ :=
      Matrix.nonsing_inv_nonsing_inv Θ ((Matrix.isUnit_iff_isUnit_det Θ).mp hΘ_pd.isUnit)
    have hb_le := scalar_le_of_smul_one_le_smul_one hB_lo hB_hi
    have hAtΘA_le : Aᵀ * Θ * A ≤ (θMax * aMax) • (1 : Matrix (Fin n) (Fin n) ℝ) :=
      (transpose_mul_mul_le_smul_transpose_mul hΘ_hi A).trans <|
        (smul_le_smul_of_nonneg_mat hθMax.le
          (transpose_mul_self_le_smul_one_of_mul_transpose_le haMax.le hA_hi)).trans_eq
          (smul_smul ..)
    have hα_pos := saddleAlpha_pos hmMin hbMin hbMax haMax hθMax
    have h2α_sq : (2 * α) ^ 2 ≤ mMin / (θMax * aMax) := by
      rw [show 2 * α = min (mMin / bMax) (θMax⁻¹ * (bMin / aMax)) by
        dsimp only [α]; rw [saddleAlpha_def]; ring, sq]
      exact ((mul_le_mul (min_le_left _ _) (min_le_right _ _) (by positivity)
        (by positivity)).trans_eq (by ring)).trans <|
        ((mul_le_mul_of_nonneg_left ((div_le_one hbMax).mpr hb_le) (by positivity)).trans_eq
          (mul_one _))
    have hα_sq_lt : α ^ 2 * θMax * aMax < mMin := by
      have hmul := mul_le_mul_of_nonneg_right h2α_sq (by positivity : 0 ≤ θMax * aMax)
      rw [div_mul_cancel₀ _ (mul_pos hθMax haMax).ne'] at hmul
      have hpos : 0 < α ^ 2 * θMax * aMax := by positivity
      linarith
    rw [show (α • Aᵀ) * (Θ⁻¹)⁻¹ * (α • Aᵀ)ᵀ = (α ^ 2) • (Aᵀ * Θ * A) by
      rw [hΘinv_inv, Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.smul_mul, smul_smul, ← sq]]
    exact Matrix.posDef_of_smul_one_le (sub_pos.mpr hα_sq_lt)
      (sub_smul mMin (α ^ 2 * θMax * aMax) (1 : Matrix (Fin n) (Fin n) ℝ) ▸
        sub_le_sub hM_lo (by simpa only [smul_smul, mul_assoc] using
          smul_le_smul_of_nonneg_mat (sq_nonneg α) hAtΘA_le))

private lemma saddle_expand {n p : ℕ}
    {M B : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin p) (Fin n) ℝ}
    {Θ : Matrix (Fin p) (Fin p) ℝ}
    (hM_symm : M.IsSymm) (hB_symm : B.IsSymm) (hΘ_symm : Θ.IsSymm)
    (hMM : M * M⁻¹ = 1) (hMinvM : M⁻¹ * M = 1) (hΘΘ : Θ * Θ⁻¹ = 1) (hΘinvΘ : Θ⁻¹ * Θ = 1)
    (α cEq : ℝ) :
    let S := saddleMatrix M B A Θ
    let P := saddleMetricP M A Θ α
    let Q₁₁ := (2 : ℝ) • B - (2 * α) • (Aᵀ * Θ * A) - (2 * cEq) • M
    let Q₁₂ := α • (B * M⁻¹) - (2 * cEq * α) • 1
    let Q₂₁ := A * (α • (M⁻¹ * B) - (2 * cEq * α) • 1)
    let Q₂₂ := (2 * α) • (A * M⁻¹ * Aᵀ) - (2 * cEq) • Θ⁻¹
    (-Sᵀ) * P - P * S - (2 * cEq) • P = Matrix.fromBlocks Q₁₁ (Q₁₂ * Aᵀ) Q₂₁ Q₂₂ := by
  intro S P Q₁₁ Q₁₂ Q₂₁ Q₂₂
  dsimp only [S, P]
  have hMinv_symm : M⁻¹.IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hM_symm.eq]
  have hnegST : -(saddleMatrix M B A Θ)ᵀ =
      Matrix.fromBlocks (B * M⁻¹) (-(Aᵀ * Θ)) (A * M⁻¹) 0 := by
    rw [saddleMatrix_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]
    simp only [Matrix.transpose_neg, Matrix.transpose_mul, hB_symm.eq, hMinv_symm.eq,
      hΘ_symm.eq, Matrix.transpose_transpose, Matrix.transpose_zero, neg_neg, neg_zero]
  have h1 : (-(saddleMatrix M B A Θ)ᵀ) * saddleMetricP M A Θ α =
      Matrix.fromBlocks (B - α • (Aᵀ * Θ * A)) (α • (B * M⁻¹ * Aᵀ) - Aᵀ)
        A (α • (A * M⁻¹ * Aᵀ)) := by
    rw [hnegST, saddleMetricP_def, Matrix.fromBlocks_multiply]
    congr 1
    · rw [Matrix.mul_assoc B M⁻¹ M, hMinvM, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_smul,
        Matrix.mul_assoc, sub_eq_add_neg]
    · rw [Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_assoc Aᵀ Θ Θ⁻¹, hΘΘ, Matrix.mul_one,
        sub_eq_add_neg]
    · rw [Matrix.zero_mul, add_zero, Matrix.mul_assoc A M⁻¹ M, hMinvM, Matrix.mul_one]
    · simp only [Matrix.zero_mul, add_zero, Matrix.mul_smul, Matrix.mul_assoc]
  have h2 : saddleMetricP M A Θ α * saddleMatrix M B A Θ =
      Matrix.fromBlocks (-B + α • (Aᵀ * Θ * A)) (-Aᵀ)
        (-((α • A) * (M⁻¹ * B)) + A) (-((α • A) * (M⁻¹ * Aᵀ))) := by
    rw [saddleMetricP_def, saddleMatrix_def, Matrix.fromBlocks_multiply]
    congr 1
    · rw [Matrix.mul_neg, ← Matrix.mul_assoc M, hMM, Matrix.one_mul, Matrix.smul_mul,
        Matrix.mul_assoc]
    · rw [Matrix.mul_neg, ← Matrix.mul_assoc M, hMM, Matrix.one_mul, Matrix.mul_zero, add_zero]
    · rw [Matrix.mul_neg, ← Matrix.mul_assoc Θ⁻¹ Θ A, hΘinvΘ, Matrix.one_mul]
    · simp only [Matrix.mul_neg, Matrix.mul_zero, add_zero]
  rw [h1, h2, saddleMetricP_def]
  ext (i | i) (j | j)
  · simp only [Matrix.sub_apply, Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.neg_apply,
      Matrix.smul_apply, smul_eq_mul, Q₁₁]; ring
  · simp only [Matrix.sub_apply, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul, Q₁₂, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc]; ring
  · simp only [Matrix.sub_apply, Matrix.fromBlocks_apply₂₁, Matrix.add_apply, Matrix.neg_apply,
      Matrix.smul_apply, smul_eq_mul, Q₂₁, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_assoc]
    have hsub : (A * (M⁻¹ * B)) i j = ((A * M⁻¹) * B) i j := by rw [Matrix.mul_assoc]
    linarith
  · simp only [Matrix.sub_apply, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul, Q₂₂, Matrix.smul_mul, Matrix.mul_assoc]; ring

/-- Linear matrix inequality for scaled saddle-point matrices:
`Sᵀ * P + P * S ≤ -(2 * c_eq) • P`. -/
theorem saddle_lmi {n p : ℕ} [NeZero p]
    {M B : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin p) (Fin n) ℝ}
    {Θ : Matrix (Fin p) (Fin p) ℝ}
    {mMin mMax bMin bMax aMin aMax θMin θMax : ℝ}
    (hmMin : 0 < mMin) (hmMax : 0 < mMax) (hbMin : 0 < bMin) (hbMax : 0 < bMax)
    (haMin : 0 < aMin) (haMax : 0 < aMax) (hθMin : 0 < θMin) (hθMax : 0 < θMax)
    (hM_symm : M.IsSymm) (hB_symm : B.IsSymm) (hΘ_symm : Θ.IsSymm)
    (hM_lo : mMin • 1 ≤ M) (hM_hi : M ≤ mMax • 1)
    (hB_lo : bMin • 1 ≤ B) (hB_hi : B ≤ bMax • 1)
    (hA_lo : aMin • 1 ≤ A * Aᵀ) (hA_hi : A * Aᵀ ≤ aMax • 1)
    (hΘ_lo : θMin • 1 ≤ Θ) (hΘ_hi : Θ ≤ θMax • 1) :
    let S := saddleMatrix M B A Θ
    let α := saddleAlpha mMin bMin bMax aMax θMax
    let cEq := saddleCeq mMax aMin θMin α
    let P := saddleMetricP M A Θ α
    Sᵀ * P + P * S ≤ -(2 * cEq) • P := by
  intro S α cEq P
  have hM_pd := Matrix.posDef_of_smul_one_le hmMin hM_lo
  have hΘ_pd := Matrix.posDef_of_smul_one_le hθMin hΘ_lo
  have hMu := (Matrix.isUnit_iff_isUnit_det M).mp hM_pd.isUnit
  have hΘu := (Matrix.isUnit_iff_isUnit_det Θ).mp hΘ_pd.isUnit
  have hMM := Matrix.mul_nonsing_inv M hMu; have hMinvM := Matrix.nonsing_inv_mul M hMu
  have hMinv_symm : M⁻¹.IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hM_symm.eq]
  have hα_pos := saddleAlpha_pos hmMin hbMin hbMax haMax hθMax
  have hcEq_pos := saddleCeq_pos hmMax haMin hθMin hα_pos
  have hα_le1 : α ≤ (1 / 2 : ℝ) * (mMin / bMax) := by
    dsimp only [α]; rw [saddleAlpha_def]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
  have hα_le2 : α ≤ (1 / 2 : ℝ) * (θMax⁻¹ * (bMin / aMax)) := by
    dsimp only [α]; rw [saddleAlpha_def]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
  have ha_le := scalar_le_of_smul_one_le_smul_one hA_lo hA_hi
  have hθ_le := scalar_le_of_smul_one_le_smul_one hΘ_lo hΘ_hi
  have hb_psd : 0 ≤ B := (Matrix.PosSemidef.one.smul hbMin.le).nonneg.trans hB_lo
  have hAtΘA_hi : Aᵀ * Θ * A ≤ (θMax * aMax) • (1 : Matrix (Fin n) (Fin n) ℝ) :=
    (transpose_mul_mul_le_smul_transpose_mul hΘ_hi A).trans <|
      (smul_le_smul_of_nonneg_mat hθMax.le
        (transpose_mul_self_le_smul_one_of_mul_transpose_le haMax.le hA_hi)).trans_eq (smul_smul ..)
  let Q₁₁ : Matrix (Fin n) (Fin n) ℝ := (2 : ℝ) • B - (2 * α) • (Aᵀ * Θ * A) - (2 * cEq) • M
  let Q₁₂ : Matrix (Fin n) (Fin n) ℝ := α • (B * M⁻¹) - (2 * cEq * α) • 1
  let Q₂₁ : Matrix (Fin p) (Fin n) ℝ := A * (α • (M⁻¹ * B) - (2 * cEq * α) • 1)
  let Q₂₂ : Matrix (Fin p) (Fin p) ℝ := (2 * α) • (A * M⁻¹ * Aᵀ) - (2 * cEq) • Θ⁻¹
  have hQ_expand := saddle_expand (A := A) hM_symm hB_symm hΘ_symm hMM hMinvM
    (Matrix.mul_nonsing_inv Θ hΘu) (Matrix.nonsing_inv_mul Θ hΘu) α cEq
  have hQ22_lo : α • (A * M⁻¹ * Aᵀ) ≤ Q₂₂ := by
    have hAMinvAt_lo : (aMin / mMax) • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ A * M⁻¹ * Aᵀ :=
      ((show (aMin / mMax) • (1 : Matrix (Fin p) (Fin p) ℝ) = mMax⁻¹ • (aMin • 1) by
        rw [smul_smul, div_eq_inv_mul]) ▸
        smul_le_smul_of_nonneg_mat (inv_nonneg.mpr hmMax.le) hA_lo).trans <| by
          simpa only [Matrix.transpose_transpose] using
            smul_transpose_mul_le_transpose_mul_mul (smul_one_le_inv_of_le_smul_one hM_pd hM_hi) Aᵀ
    have hhalf_ge : cEq • Θ⁻¹ ≤ ((1 / 2 : ℝ) * α) • (A * M⁻¹ * Aᵀ) := by
      have h1 : cEq • Θ⁻¹ ≤ (cEq * θMin⁻¹) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
        simpa only [smul_smul] using
          smul_le_smul_of_nonneg_mat hcEq_pos.le (inv_le_smul_one_of_smul_one_le hθMin hΘ_lo)
      have hmid : (cEq * θMin⁻¹) • (1 : Matrix (Fin p) (Fin p) ℝ) =
          (((1 / 2 : ℝ) * α) * (aMin / mMax)) • 1 := by
        dsimp only [cEq]; rw [saddleCeq_def]; congr 1; field_simp [hθMin.ne']
      have h2 : (((1 / 2 : ℝ) * α) * (aMin / mMax)) • (1 : Matrix (Fin p) (Fin p) ℝ) ≤
          ((1 / 2 : ℝ) * α) • (A * M⁻¹ * Aᵀ) := by
        simpa only [smul_smul] using
          smul_le_smul_of_nonneg_mat (by positivity : 0 ≤ (1 / 2 : ℝ) * α) hAMinvAt_lo
      exact h1.trans (hmid ▸ h2)
    rw [Matrix.le_iff, show Q₂₂ - α • (A * M⁻¹ * Aᵀ) =
        (2 : ℝ) • (((1 / 2 : ℝ) * α) • (A * M⁻¹ * Aᵀ) - cEq • Θ⁻¹) by
      dsimp only [Q₂₂]; ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring]
    exact (Matrix.le_iff.mp hhalf_ge).smul zero_le_two
  let H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks Q₁₁ Q₁₂ Q₁₂ᵀ (α • M⁻¹)
  have hQ12T : Q₁₂ᵀ = α • (M⁻¹ * B) - (2 * cEq * α) • 1 := by
    dsimp only [Q₁₂]; rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul,
      Matrix.transpose_mul, hMinv_symm.eq, hB_symm.eq, Matrix.transpose_one]
  have hcongr_le : Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 0 A * H *
      Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 0 Aᵀ ≤
      (-Sᵀ) * P - P * S - (2 * cEq) • P := by
    rw [hQ_expand, show Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 0 A * H *
        Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 0 Aᵀ =
        Matrix.fromBlocks Q₁₁ (Q₁₂ * Aᵀ) Q₂₁ (α • (A * M⁻¹ * Aᵀ)) by
      dsimp only [H]; rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, smul_zero,
        add_zero, zero_add, hQ12T, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc A M⁻¹ Aᵀ],
      Matrix.le_iff, show Matrix.fromBlocks Q₁₁ (Q₁₂ * Aᵀ) Q₂₁ Q₂₂ -
        Matrix.fromBlocks Q₁₁ (Q₁₂ * Aᵀ) Q₂₁ (α • (A * M⁻¹ * Aᵀ)) =
        Matrix.fromBlocks 0 0 0 (Q₂₂ - α • (A * M⁻¹ * Aᵀ)) by ext (i | i) (j | j) <;> simp]
    exact posSemidef_fromBlocks_zero₂₂ (Matrix.le_iff.mp hQ22_lo)
  have hH_psd : H.PosSemidef := by
    rw [posSemidef_fromBlocks_iff₂₂ Q₁₁ Q₁₂ (hM_pd.inv.smul hα_pos)]
    have hinv : (α • M⁻¹)⁻¹ = α⁻¹ • M := by
      let _ : Invertible α := invertibleOfNonzero hα_pos.ne'
      rw [Matrix.inv_smul M⁻¹ α ((Matrix.isUnit_iff_isUnit_det M⁻¹).mp hM_pd.inv.isUnit),
        invOf_eq_inv, Matrix.nonsing_inv_nonsing_inv M hMu]
    have hquad : Q₁₂ * (α • M⁻¹)⁻¹ * Q₁₂ᵀ =
        α • (B * M⁻¹ * B) - (4 * α * cEq) • B + (4 * α * cEq ^ 2) • M := by
      have hα_ne : α ≠ 0 := hα_pos.ne'
      rw [hinv]; dsimp only [Q₁₂]; rw [hQ12T,
        show (α • (B * M⁻¹) - (2 * cEq * α) • (1 : Matrix (Fin n) (Fin n) ℝ)) * (α⁻¹ • M) =
          B - (2 * cEq) • M by
        rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_assoc B M⁻¹ M, hMinvM, Matrix.mul_one, smul_smul, smul_smul,
          show α * α⁻¹ = 1 by field_simp [hα_ne],
          show 2 * cEq * α * α⁻¹ = 2 * cEq by field_simp [hα_ne], one_smul]]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one]
      rw [← Matrix.mul_assoc M M⁻¹ B, hMM, Matrix.one_mul, ← Matrix.mul_assoc B M⁻¹ B]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hschur_eq : Q₁₁ - Q₁₂ * (α • M⁻¹)⁻¹ * Q₁₂ᵀ =
        ((2 : ℝ) • B - α • (B * M⁻¹ * B) - ((2 * α) • (Aᵀ * Θ * A) + (2 * cEq) • M)) +
          (4 * α * cEq) • (B - cEq • M) := by
      rw [hquad]; dsimp only [Q₁₁]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hineq1 : (2 * α) • (Aᵀ * Θ * A) + (2 * cEq) • M ≤ (2 : ℝ) • B - α • (B * M⁻¹ * B) := by
      have hrhs : (2 * α) • (Aᵀ * Θ * A) + (2 * cEq) • M ≤
          ((3 / 2 : ℝ) * bMin) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
        have hsum_coef : 2 * α * θMax * aMax + 2 * cEq * mMax ≤ (3 / 2 : ℝ) * bMin := by
          have hfrac : (θMin * aMin) / (2 * θMax * aMax) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [mul_le_mul hθ_le ha_le haMin.le hθMax.le]
          rw [show 2 * cEq * mMax = α * θMin * aMin by
              dsimp only [cEq]; rw [saddleCeq_def]; field_simp [hmMax.ne'],
            show 2 * α * θMax * aMax + α * θMin * aMin = α * (2 * θMax * aMax + θMin * aMin)
              by ring]
          calc α * (2 * θMax * aMax + θMin * aMin)
              ≤ ((1 / 2 : ℝ) * (θMax⁻¹ * (bMin / aMax))) * (2 * θMax * aMax + θMin * aMin) :=
                  mul_le_mul_of_nonneg_right hα_le2 (by positivity)
            _ = bMin * (1 + (θMin * aMin) / (2 * θMax * aMax)) := by
                  field_simp [hθMax.ne', haMax.ne']
            _ ≤ (3 / 2 : ℝ) * bMin := by nlinarith
        exact ((add_le_add
          (by simpa only [smul_smul, mul_assoc] using
            smul_le_smul_of_nonneg_mat (by positivity : 0 ≤ 2 * α) hAtΘA_hi)
          (by simpa only [smul_smul] using
            smul_le_smul_of_nonneg_mat (by positivity : 0 ≤ 2 * cEq) hM_hi)).trans
          (add_smul (2 * α * θMax * aMax) (2 * cEq * mMax)
            (1 : Matrix (Fin n) (Fin n) ℝ) ▸
            smul_le_smul_of_nonneg_left_mat hsum_coef Matrix.PosSemidef.one.nonneg))
      have hlhs : ((3 / 2 : ℝ) * bMin) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤
          (2 : ℝ) • B - α • (B * M⁻¹ * B) := by
        have hBM1 : B * M⁻¹ * B ≤ mMin⁻¹ • (B * B) := by
          simpa only [hB_symm.eq] using
            transpose_mul_mul_le_smul_transpose_mul (inv_le_smul_one_of_smul_one_le hmMin hM_lo) B
        have hBM : B * M⁻¹ * B ≤ (mMin⁻¹ * bMax) • B := by
          simpa only [smul_smul] using hBM1.trans (smul_le_smul_of_nonneg_mat
            (inv_nonneg.mpr hmMin.le) (sq_le_smul_self_of_le_smul_one hb_psd hB_hi))
        have hαBM1 : α • (B * M⁻¹ * B) ≤ (α * (mMin⁻¹ * bMax)) • B := by
          simpa only [smul_smul] using smul_le_smul_of_nonneg_mat hα_pos.le hBM
        have hαBM : α • (B * M⁻¹ * B) ≤ (1 / 2 : ℝ) • B := hαBM1.trans
          (smul_le_smul_of_nonneg_left_mat ((mul_le_mul_of_nonneg_right hα_le1
            (by positivity : 0 ≤ mMin⁻¹ * bMax)).trans_eq (by
              field_simp [hmMin.ne', hbMax.ne'])) hb_psd)
        have hB32 : ((3 / 2 : ℝ) * bMin) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ (3 / 2 : ℝ) • B := by
          simpa only [smul_smul] using smul_le_smul_of_nonneg_mat (by norm_num) hB_lo
        exact hB32.trans ((by rw [← sub_smul]; norm_num :
          (2 : ℝ) • B - (1 / 2 : ℝ) • B = (3 / 2 : ℝ) • B) ▸ sub_le_sub_left hαBM ((2 : ℝ) • B))
      exact hrhs.trans hlhs
    have hineq2 : cEq • M ≤ B := by
      have hcEq_mMax : cEq * mMax ≤ bMin := by
        dsimp only [cEq]; rw [saddleCeq_def, show (1 / 2 : ℝ) * α * θMin * (aMin / mMax) * mMax =
          (1 / 2 : ℝ) * α * θMin * aMin by field_simp [hmMax.ne']]
        calc (1 / 2 : ℝ) * α * θMin * aMin
            ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (θMax⁻¹ * (bMin / aMax))) * θMin * aMin := by gcongr
          _ = (1 / 4 : ℝ) * bMin * ((θMin / θMax) * (aMin / aMax)) := by ring
          _ ≤ (1 / 4 : ℝ) * bMin * (1 * 1) := mul_le_mul_of_nonneg_left (mul_le_mul
              ((div_le_one hθMax).mpr hθ_le) ((div_le_one haMax).mpr ha_le) (by positivity)
              zero_le_one) (by positivity)
          _ ≤ bMin := by linarith
      have hcM : cEq • M ≤ (cEq * mMax) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
        simpa only [smul_smul] using smul_le_smul_of_nonneg_mat hcEq_pos.le hM_hi
      exact (hcM.trans (smul_le_smul_of_nonneg_left_mat hcEq_mMax
        Matrix.PosSemidef.one.nonneg)).trans hB_lo
    rw [hschur_eq]
    exact (Matrix.le_iff.mp hineq1).add ((Matrix.le_iff.mp hineq2).smul (by positivity))
  have hcongr_psd : (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 0 A * H *
      Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 0 Aᵀ).PosSemidef := by
    rw [← show (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 0 Aᵀ)ᵀ =
        Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 0 A by
      simp only [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
        Matrix.transpose_transpose], ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hH_psd.conjTranspose_mul_mul_same _
  rw [Matrix.le_iff, show -(2 * cEq) • P - (Sᵀ * P + P * S) = (-Sᵀ) * P - P * S - (2 * cEq) • P
    by rw [Matrix.neg_mul]; ext i j; simp only [Matrix.sub_apply, Matrix.add_apply,
      Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring]
  simpa only [sub_zero] using Matrix.le_iff.mp (hcongr_psd.nonneg.trans hcongr_le)

/-- Weighted logarithmic-norm form of the scaled saddle-matrix bound:
`weightedLogNormOn P S ≤ -cEq`. -/
theorem saddle_weightedLogNormOn_le {n p : ℕ} [NeZero p]
    {M B : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin p) (Fin n) ℝ}
    {Θ : Matrix (Fin p) (Fin p) ℝ}
    {mMin mMax bMin bMax aMin aMax θMin θMax : ℝ}
    (hmMin : 0 < mMin) (hmMax : 0 < mMax) (hbMin : 0 < bMin) (hbMax : 0 < bMax)
    (haMin : 0 < aMin) (haMax : 0 < aMax) (hθMin : 0 < θMin) (hθMax : 0 < θMax)
    (hM_symm : M.IsSymm) (hB_symm : B.IsSymm) (hΘ_symm : Θ.IsSymm)
    (hM_lo : mMin • 1 ≤ M) (hM_hi : M ≤ mMax • 1)
    (hB_lo : bMin • 1 ≤ B) (hB_hi : B ≤ bMax • 1)
    (hA_lo : aMin • 1 ≤ A * Aᵀ) (hA_hi : A * Aᵀ ≤ aMax • 1)
    (hΘ_lo : θMin • 1 ≤ Θ) (hΘ_hi : Θ ≤ θMax • 1) :
    let S := saddleMatrix M B A Θ
    let α := saddleAlpha mMin bMin bMax aMax θMax
    let cEq := saddleCeq mMax aMin θMin α
    let P := saddleMetricP M A Θ α
    weightedLogNormOn P S ≤ -cEq := by
  intro S α cEq P
  have hP := saddleMetricP_posDef hmMin hbMin hbMax haMax hθMin hθMax
    hM_lo hB_lo hB_hi hA_hi hΘ_lo hΘ_hi
  have hlmi := saddle_lmi hmMin hmMax hbMin hbMax haMin haMax hθMin hθMax
    hM_symm hB_symm hΘ_symm hM_lo hM_hi hB_lo hB_hi hA_lo hA_hi hΘ_lo hΘ_hi
  exact (lmi_iff_weightedLogNormOn_le hP S (-cEq)).mp
    (by simpa only [mul_neg, neg_smul] using hlmi)

/-- Quadratic-form formulation of the scaled saddle-matrix bound. -/
theorem saddle_inner_le {n p : ℕ} [NeZero p]
    {M B : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin p) (Fin n) ℝ}
    {Θ : Matrix (Fin p) (Fin p) ℝ}
    {mMin mMax bMin bMax aMin aMax θMin θMax : ℝ}
    (hmMin : 0 < mMin) (hmMax : 0 < mMax) (hbMin : 0 < bMin) (hbMax : 0 < bMax)
    (haMin : 0 < aMin) (haMax : 0 < aMax) (hθMin : 0 < θMin) (hθMax : 0 < θMax)
    (hM_symm : M.IsSymm) (hB_symm : B.IsSymm) (hΘ_symm : Θ.IsSymm)
    (hM_lo : mMin • 1 ≤ M) (hM_hi : M ≤ mMax • 1)
    (hB_lo : bMin • 1 ≤ B) (hB_hi : B ≤ bMax • 1)
    (hA_lo : aMin • 1 ≤ A * Aᵀ) (hA_hi : A * Aᵀ ≤ aMax • 1)
    (hΘ_lo : θMin • 1 ≤ Θ) (hΘ_hi : Θ ≤ θMax • 1) :
    let S := saddleMatrix M B A Θ
    let α := saddleAlpha mMin bMin bMax aMax θMax
    let cEq := saddleCeq mMax aMin θMin α
    let P := saddleMetricP M A Θ α
    ∀ z : EuclideanSpace ℝ (Fin n ⊕ Fin p),
      ⟪z, (P * S).toEuclideanLin z⟫_ℝ ≤ -cEq * ⟪z, P.toEuclideanLin z⟫_ℝ := by
  intro S α cEq P
  have hP := saddleMetricP_posDef hmMin hbMin hbMax haMax hθMin hθMax
    hM_lo hB_lo hB_hi hA_hi hΘ_lo hΘ_hi
  have hlmi := saddle_lmi hmMin hmMax hbMin hbMax haMin haMax hθMin hθMax
    hM_symm hB_symm hΘ_symm hM_lo hM_hi hB_lo hB_hi hA_lo hA_hi hΘ_lo hΘ_hi
  exact (lmi_iff_forall_inner_le (Matrix.isHermitian_iff_isSymm.mp hP.isHermitian) S (-cEq)).mp
    (by simpa only [mul_neg, neg_smul] using hlmi)

end ScaledSaddleMatrices

/-! ### 3. Qu–Li Inequality and Generalized Saddle-Point Matrices -/

section GeneralizedSaddleMatrices

/-- Qu–Li symmetric matrix inequality: for positive semidefinite `X ≤ lam • 1` and symmetric
`0 ≤ G ≤ 1`, `(3 / 2 : ℝ) • X ≤ X * G + G * X + (2 * lam) • (1 - G)`. -/
theorem quLi_lemma_six {m : Type*} [Fintype m] [DecidableEq m]
    {X G : Matrix m m ℝ} (hX : X.PosSemidef) (hG_symm : G.IsSymm)
    (hG0 : 0 ≤ G) (hG1 : G ≤ 1) {lam : ℝ} (hXlam : X ≤ lam • (1 : Matrix m m ℝ)) :
    (3 / 2 : ℝ) • X ≤ X * G + G * X + (2 * lam) • (1 - G) := by
  by_cases hm : Nonempty m
  · have hlam_nn : 0 ≤ lam := by
      obtain ⟨i₀⟩ := hm
      simpa using (Matrix.le_iff.mp (hX.nonneg.trans hXlam)).diag_nonneg (i := i₀)
    have hGG_le : G * G ≤ G := by
      simpa only [one_smul] using sq_le_smul_self_of_le_smul_one hG0
        (by simpa only [one_smul] using hG1 : G ≤ (1 : ℝ) • 1)
    have hX_symm := Matrix.isHermitian_iff_isSymm.mp hX.isHermitian
    have hsymm : (X * G + G * X + (2 * lam) • (1 - G) - (3 / 2 : ℝ) • X).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_add,
        Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_smul,
        Matrix.transpose_sub, Matrix.transpose_one, hX_symm.eq, hG_symm.eq, add_comm (G * X)]
    rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr hsymm, fun v ↦ ?_⟩
    rw [star_trivial]; let u : m → ℝ := (1 - G) *ᵥ v
    have hGv : G *ᵥ v = v - u := by
      dsimp only [u]; rw [Matrix.sub_mulVec, Matrix.one_mulVec]; ext i; simp
    have hsym_X : ∀ a b : m → ℝ, a ⬝ᵥ X *ᵥ b = b ⬝ᵥ X *ᵥ a := fun a b ↦ by
      rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hX_symm.eq, dotProduct_comm]
    have hXG : v ⬝ᵥ (X * G) *ᵥ v = v ⬝ᵥ X *ᵥ v - v ⬝ᵥ X *ᵥ u := by
      rw [← Matrix.mulVec_mulVec, hGv, Matrix.mulVec_sub, dotProduct_sub]
    have hGX : v ⬝ᵥ (G * X) *ᵥ v = v ⬝ᵥ X *ᵥ v - v ⬝ᵥ X *ᵥ u := by
      rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, ← Matrix.mulVec_transpose, hG_symm.eq, hGv,
        sub_dotProduct, hsym_X u v]
    have hcomp : 0 ≤ (v - (2 : ℝ) • u) ⬝ᵥ X *ᵥ (v - (2 : ℝ) • u) := by
      simpa only [star_trivial] using hX.dotProduct_mulVec_nonneg (v - (2 : ℝ) • u)
    have hcomp_exp : (v - (2 : ℝ) • u) ⬝ᵥ X *ᵥ (v - (2 : ℝ) • u) =
        v ⬝ᵥ X *ᵥ v - 4 * (v ⬝ᵥ X *ᵥ u) + 4 * (u ⬝ᵥ X *ᵥ u) := by
      simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym_X u v]; ring
    have hu_X : u ⬝ᵥ X *ᵥ u ≤ lam * (u ⬝ᵥ u) := by
      have hd := (Matrix.le_iff.mp hXlam).dotProduct_mulVec_nonneg u
      rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul] at hd; linarith
    have hGG_diff : v ⬝ᵥ (1 - G) *ᵥ v - u ⬝ᵥ u = v ⬝ᵥ (G - G * G) *ᵥ v := by
      rw [show u ⬝ᵥ u = v ⬝ᵥ ((1 - G) * (1 - G)) *ᵥ v by
          dsimp only [u]; rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_sub,
            Matrix.transpose_one, hG_symm.eq, dotProduct_comm _ v, Matrix.mulVec_mulVec],
        ← dotProduct_sub, ← Matrix.sub_mulVec, show (1 - G) - (1 - G) * (1 - G) = G - G * G by
          rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
          ext i j; simp]
    have hGG_nn : 0 ≤ v ⬝ᵥ (G - G * G) *ᵥ v := by
      simpa only [star_trivial] using (Matrix.le_iff.mp hGG_le).dotProduct_mulVec_nonneg v
    rw [show v ⬝ᵥ (X * G + G * X + (2 * lam) • (1 - G) - (3 / 2 : ℝ) • X) *ᵥ v =
        (v ⬝ᵥ (X * G) *ᵥ v + v ⬝ᵥ (G * X) *ᵥ v) +
          (2 * lam) * (v ⬝ᵥ (1 - G) *ᵥ v) - (3 / 2 : ℝ) * (v ⬝ᵥ X *ᵥ v) by
      simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_sub,
        dotProduct_add, dotProduct_smul, smul_eq_mul], hXG, hGX]
    nlinarith
  · rw [not_nonempty_iff] at hm
    rw [Subsingleton.elim ((3 / 2 : ℝ) • X) (X * G + G * X + (2 * lam) • (1 - G))]

/-- The generalized saddle-point matrix
`[[-B - α • (Cᵀ * G * C), -(Cᵀ * G)], [(β * α) • (G * C), -(β • (1 - G))]]` on `Fin n ⊕ Fin m`.
-/
def genSaddleMatrix {n m : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (G : Matrix (Fin m) (Fin m) ℝ) (α β : ℝ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (-B - α • (Cᵀ * G * C)) (-(Cᵀ * G)) ((β * α) • (G * C)) (-(β • (1 - G)))

/-- Definitional expansion of `genSaddleMatrix`. -/
theorem genSaddleMatrix_def {n m : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (G : Matrix (Fin m) (Fin m) ℝ) (α β : ℝ) :
    genSaddleMatrix B C G α β =
      Matrix.fromBlocks (-B - α • (Cᵀ * G * C)) (-(Cᵀ * G))
        ((β * α) • (G * C)) (-(β • (1 - G))) := by rfl

/-- Auxiliary bound scalar
`x = α * cMax + (3 * β * cMin) / (4 * cMax) + β * √(cMax / cMin)`. -/
def genSaddleX (cMin cMax α β : ℝ) : ℝ :=
  α * cMax + (3 * β * cMin) / (4 * cMax) + β * Real.sqrt (cMax / cMin)

/-- Definitional expansion of `genSaddleX`. -/
theorem genSaddleX_def (cMin cMax α β : ℝ) :
    genSaddleX cMin cMax α β =
      α * cMax + (3 * β * cMin) / (4 * cMax) + β * Real.sqrt (cMax / cMin) := by rfl

/-- Metric parameter `γ` for the generalized saddle-point matrix. -/
def genSaddleGamma (bMin bMax cMin cMax α β ε : ℝ) : ℝ :=
  let x := genSaddleX cMin cMax α β
  max β (max (α * cMax) ((2 / 3 : ℝ) * bMax + (3 * α * β * cMin) / (8 * bMin) +
    (2 / 3 : ℝ) * (x * (x + 2 * bMax) / bMin))) + ε

/-- Definitional expansion of `genSaddleGamma`. -/
theorem genSaddleGamma_def (bMin bMax cMin cMax α β ε : ℝ) :
    genSaddleGamma bMin bMax cMin cMax α β ε =
      max β (max (α * cMax) ((2 / 3 : ℝ) * bMax + (3 * α * β * cMin) / (8 * bMin) +
        (2 / 3 : ℝ) * (genSaddleX cMin cMax α β *
          (genSaddleX cMin cMax α β + 2 * bMax) / bMin))) + ε := by rfl

/-- The generalized saddle-point metric `P = [[γ • 1, Cᵀ], [C, (γ / (α * β)) • 1]]`. -/
def genSaddleMetricP {n m : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) (α β γ : ℝ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (γ • 1) Cᵀ C ((γ / (α * β)) • 1)

/-- Definitional expansion of `genSaddleMetricP`. -/
theorem genSaddleMetricP_def {n m : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) (α β γ : ℝ) :
    genSaddleMetricP C α β γ = Matrix.fromBlocks (γ • 1) Cᵀ C ((γ / (α * β)) • 1) := by rfl

/-- The certified contraction rate `c_in = (3 * α * β * cMin) / (8 * γ)`. -/
def genSaddleCin (cMin α β γ : ℝ) : ℝ := (3 * α * β * cMin) / (8 * γ)

/-- Definitional expansion of `genSaddleCin`. -/
theorem genSaddleCin_def (cMin α β γ : ℝ) :
    genSaddleCin cMin α β γ = (3 * α * β * cMin) / (8 * γ) := by rfl

/-- Nonnegativity of `genSaddleX` under positive parameters. -/
theorem genSaddleX_nonneg {cMin cMax α β : ℝ}
    (hcMin : 0 < cMin) (hcMax : 0 < cMax) (hα : 0 < α) (hβ : 0 < β) :
    0 ≤ genSaddleX cMin cMax α β := by rw [genSaddleX_def]; positivity

/-- Strict positivity of `genSaddleGamma` under positive `β` and `ε`. -/
theorem genSaddleGamma_pos {bMin bMax cMin cMax α β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    0 < genSaddleGamma bMin bMax cMin cMax α β ε := by
  rw [genSaddleGamma_def]; linarith [le_max_left β (max (α * cMax) ((2 / 3 : ℝ) * bMax +
    (3 * α * β * cMin) / (8 * bMin) + (2 / 3 : ℝ) *
    (genSaddleX cMin cMax α β * (genSaddleX cMin cMax α β + 2 * bMax) / bMin)))]

/-- Strict positivity of `genSaddleCin` under positive parameters. -/
theorem genSaddleCin_pos {cMin α β γ : ℝ}
    (hcMin : 0 < cMin) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    0 < genSaddleCin cMin α β γ := by rw [genSaddleCin_def]; positivity

private lemma genSaddleGamma_bounds {bMin bMax cMin cMax α β ε : ℝ} (hε : 0 < ε) :
    let γ := genSaddleGamma bMin bMax cMin cMax α β ε
    let x := genSaddleX cMin cMax α β
    β < γ ∧ α * cMax < γ ∧
      (2 / 3 : ℝ) * bMax + (3 * α * β * cMin) / (8 * bMin) +
        (2 / 3 : ℝ) * (x * (x + 2 * bMax) / bMin) < γ := by
  intro γ x; dsimp only [γ, x]; rw [genSaddleGamma_def]
  exact ⟨lt_add_of_le_of_pos (le_max_left _ _) hε,
    lt_add_of_le_of_pos ((le_max_left _ _).trans (le_max_right _ _)) hε,
    lt_add_of_le_of_pos ((le_max_right _ _).trans (le_max_right _ _)) hε⟩

/-- Positive definiteness of `genSaddleMetricP`. -/
theorem genSaddleMetricP_posDef {n m : ℕ}
    {C : Matrix (Fin m) (Fin n) ℝ} {bMin bMax cMin cMax α β ε : ℝ}
    (hcMax : 0 < cMax) (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε)
    (hC_hi : C * Cᵀ ≤ cMax • (1 : Matrix (Fin m) (Fin m) ℝ)) :
    let γ := genSaddleGamma bMin bMax cMin cMax α β ε
    (genSaddleMetricP C α β γ).PosDef := by
  intro γ
  obtain ⟨hγ_gt_β, hγ_gt_αc, _⟩ :=
    genSaddleGamma_bounds (bMin := bMin) (bMax := bMax) (cMin := cMin) (cMax := cMax)
      (α := α) (β := β) hε
  have hγ_pos : 0 < γ := hβ.trans hγ_gt_β
  have hschur_lo : (γ - (α * β * cMax) / γ) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤
      γ • (1 : Matrix (Fin n) (Fin n) ℝ) - ((α * β) / γ) • (Cᵀ * C) := by
    rw [sub_smul]; refine sub_le_sub_left ?_ _
    simpa only [smul_smul, show ((α * β) / γ) * cMax = (α * β * cMax) / γ by ring] using
      smul_le_smul_of_nonneg_mat (by positivity : 0 ≤ (α * β) / γ)
        (transpose_mul_self_le_smul_one_of_mul_transpose_le hcMax.le hC_hi)
  have hcoef_pos : 0 < γ - (α * β * cMax) / γ := by
    rw [sub_pos, div_lt_iff₀ hγ_pos]
    linarith [mul_lt_mul' hγ_gt_αc.le hγ_gt_β (by positivity) hγ_pos]
  rw [genSaddleMetricP_def]; nth_rewrite 2 [← Matrix.transpose_transpose C]
  exact (posDef_fromBlocks_iff₂₂ (γ • (1 : Matrix (Fin n) (Fin n) ℝ)) Cᵀ
    (Matrix.PosDef.one.smul (by positivity))).mpr (by
    rw [smul_one_inv, inv_div, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    exact Matrix.posDef_of_smul_one_le hcoef_pos hschur_lo)

private lemma genSaddle_expand {n m : ℕ}
    {B : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin m) (Fin n) ℝ}
    {G : Matrix (Fin m) (Fin m) ℝ} {α β γ cIn : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hB_symm : B.IsSymm) (hG_symm : G.IsSymm) :
    let Sbar := genSaddleMatrix B C G α β
    let P := genSaddleMetricP C α β γ
    let Q₃ := α • (Cᵀ * G * C) - (2 * cIn) • 1
    let Q₁₁ := (2 * γ) • B + (2 * α * (γ - β)) • (Cᵀ * G * C) - (2 * cIn * γ) • 1
    let Q₁₂ := (B + Q₃) * Cᵀ + β • (Cᵀ * (1 - G))
    let Q₂₂ := G * (C * Cᵀ) + (C * Cᵀ) * G + (2 * γ / α) • (1 - G) -
      (2 * cIn * γ / (α * β)) • 1
    (-Sbarᵀ) * P - P * Sbar - (2 * cIn) • P = Matrix.fromBlocks Q₁₁ Q₁₂ Q₁₂ᵀ Q₂₂ := by
  intro Sbar P Q₃ Q₁₁ Q₁₂ Q₂₂
  dsimp only [Sbar, P]
  have hQ₃_symm : Q₃.IsSymm := by
    dsimp only [Q₃]; rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hG_symm.eq, Matrix.transpose_one, Matrix.mul_assoc]
  have hQ₁₂T : Q₁₂ᵀ = C * (B + Q₃) + β • ((1 - G) * C) := by
    dsimp only [Q₁₂]
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_add, hB_symm.eq, hQ₃_symm.eq, Matrix.transpose_smul,
      Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one, hG_symm.eq,
      Matrix.transpose_transpose]
  have hnegST : -(genSaddleMatrix B C G α β)ᵀ =
      Matrix.fromBlocks (B + α • (Cᵀ * G * C)) (-((β * α) • (Cᵀ * G)))
        (G * C) (β • (1 - G)) := by
    rw [genSaddleMatrix_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]
    congr 1
    · rw [Matrix.transpose_sub, Matrix.transpose_neg, Matrix.transpose_smul, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_transpose, hB_symm.eq, hG_symm.eq, Matrix.mul_assoc]
      ext i j; simp; ring
    · rw [Matrix.transpose_smul, Matrix.transpose_mul, hG_symm.eq]
    · rw [Matrix.transpose_neg, Matrix.transpose_mul, hG_symm.eq, Matrix.transpose_transpose,
        neg_neg]
    · rw [Matrix.transpose_neg, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_one,
        hG_symm.eq, neg_neg]
  rw [hnegST, genSaddleMetricP_def, genSaddleMatrix_def, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  ext (i | i) (j | j)
  · simp only [Matrix.sub_apply, Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc, Q₁₁]; ring
  · simp only [Matrix.sub_apply, Matrix.fromBlocks_apply₁₂, Matrix.add_apply, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc, Q₁₂, Q₃,
      Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub]; field_simp [hα, hβ]; ring
  · rw [hQ₁₂T]; simp only [Matrix.sub_apply, Matrix.fromBlocks_apply₂₁, Matrix.add_apply,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc, Q₃,
      Matrix.mul_add, Matrix.mul_sub]; field_simp [hα, hβ]; ring
  · simp only [Matrix.sub_apply, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc, Q₂₂]
    field_simp [hα, hβ]; ring

section GenSaddleSchur

open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_mul_four {a b c d e : ℕ}
    (M₁ : Matrix (Fin a) (Fin b) ℝ) (M₂ : Matrix (Fin b) (Fin c) ℝ)
    (M₃ : Matrix (Fin c) (Fin d) ℝ) (M₄ : Matrix (Fin d) (Fin e) ℝ) :
    ‖M₁ * M₂ * M₃ * M₄‖ ≤ ‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖ :=
  (Matrix.l2_opNorm_mul _ _).trans <| mul_le_mul_of_nonneg_right
    ((Matrix.l2_opNorm_mul _ _).trans <| mul_le_mul_of_nonneg_right
      (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)) (norm_nonneg _)

private lemma genSaddle_q12_quad_le {n m : ℕ} [NeZero n]
    {B : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin m) (Fin n) ℝ}
    {G : Matrix (Fin m) (Fin m) ℝ} {bMax cMin cMax α β γ cIn : ℝ}
    (hcMin : 0 < cMin) (hcMax : 0 < cMax) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hγ_ge_αc : α * cMax ≤ γ) (hcIn_eq : cIn = (3 * α * β * cMin) / (8 * γ))
    (hB_symm : B.IsSymm) (hB0 : 0 ≤ B) (hB_hi : B ≤ bMax • 1)
    (hG_symm : G.IsSymm) (hG0 : 0 ≤ G) (hG1 : G ≤ 1)
    (hC_lo : cMin • 1 ≤ C * Cᵀ) (hC_hi : C * Cᵀ ≤ cMax • 1) :
    let Q₃ := α • (Cᵀ * G * C) - (2 * cIn) • 1
    let Q₁₂ := (B + Q₃) * Cᵀ + β • (Cᵀ * (1 - G))
    let x := genSaddleX cMin cMax α β
    Q₁₂ * (C * Cᵀ)⁻¹ * Q₁₂ᵀ ≤
      bMax • B + (x * (x + 2 * bMax)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  intro Q₃ Q₁₂ x
  have hbMax : 0 ≤ bMax := by
    obtain ⟨i₀⟩ := (inferInstance : Nonempty (Fin n))
    simpa using (Matrix.le_iff.mp (hB0.trans hB_hi)).diag_nonneg (i := i₀)
  have hCCt_pd := Matrix.posDef_of_smul_one_le hcMin hC_lo
  have hCCt_inv_symm : (C * Cᵀ)⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv,
      (Matrix.isHermitian_iff_isSymm.mp hCCt_pd.isHermitian).eq]
  have hCCtu : IsUnit (C * Cᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hCCt_pd.isUnit
  have hGram : Optimization.HasGramBounds C cMin cMax := by
    refine (Optimization.hasGramBounds_iff C cMin cMax).mpr ⟨hcMin, hcMax, fun u ↦ ⟨?_, ?_⟩⟩
    · have h := (Matrix.le_iff.mp hC_lo).dotProduct_mulVec_nonneg u
      rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul] at h; linarith
    · have h := (Matrix.le_iff.mp hC_hi).dotProduct_mulVec_nonneg u
      rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul] at h; linarith
  have hnorm_ImG : ‖(1 : Matrix (Fin m) (Fin m) ℝ) - G‖ ≤ 1 := l2_opNorm_le_of_nonneg_le_smul_one
    (Matrix.le_iff.mpr (by simpa using Matrix.le_iff.mp hG1)) zero_le_one
    (by rw [Matrix.le_iff, one_smul]; simpa only [sub_sub_cancel] using hG0.posSemidef)
  have hnorm_C := Optimization.l2_opNorm_le_sqrt_of_hasGramBounds hGram
  have hnorm_B := l2_opNorm_le_of_nonneg_le_smul_one hB0 hbMax hB_hi
  let qBound : ℝ := α * cMax + (3 * β * cMin) / (4 * cMax)
  have hQ₃_symm : Q₃.IsSymm := by
    dsimp only [Q₃]; rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hG_symm.eq, Matrix.transpose_one, Matrix.mul_assoc]
  have hnorm_Q₃ : ‖Q₃‖ ≤ qBound := by
    have hCGC_psd : (Cᵀ * G * C).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hG0.posSemidef.conjTranspose_mul_mul_same C
    have hCGC_le : Cᵀ * G * C ≤ cMax • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      have hG1' : G ≤ (1 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) := by simpa only [one_smul] using hG1
      have h1 : Cᵀ * G * C ≤ (1 : ℝ) • (Cᵀ * C) := by
        simpa only [Matrix.mul_one] using transpose_mul_mul_le_smul_transpose_mul hG1' C
      have h1' : Cᵀ * G * C ≤ Cᵀ * C := by simpa only [one_smul] using h1
      exact h1'.trans (transpose_mul_self_le_smul_one_of_mul_transpose_le hcMax.le hC_hi)
    have h2cIn_le : 2 * cIn ≤ (3 * β * cMin) / (4 * cMax) := by
      rw [hcIn_eq, show 2 * ((3 * α * β * cMin) / (8 * γ)) = (3 * α * β * cMin) / (4 * γ) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hγ_ge_αc (by positivity : 0 ≤ 12 * β * cMin)]
    dsimp only [Q₃]
    calc ‖α • (Cᵀ * G * C) - (2 * cIn) • (1 : Matrix (Fin n) (Fin n) ℝ)‖
        ≤ ‖α • (Cᵀ * G * C)‖ + ‖(2 * cIn) • (1 : Matrix (Fin n) (Fin n) ℝ)‖ := norm_sub_le _ _
      _ = α * ‖Cᵀ * G * C‖ + (2 * cIn) * ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hα.le,
              Real.norm_of_nonneg (by rw [hcIn_eq]; positivity)]
      _ ≤ α * cMax + (3 * β * cMin) / (4 * cMax) * 1 := add_le_add
            (mul_le_mul_of_nonneg_left
              (l2_opNorm_le_of_nonneg_le_smul_one hCGC_psd.nonneg hcMax.le hCGC_le) hα.le)
            (mul_le_mul h2cIn_le Matrix.l2_opNorm_one_le (norm_nonneg _) (by positivity))
      _ = qBound := by ring
  have hnorm_pinv : ‖Cᵀ * (C * Cᵀ)⁻¹‖ ≤ (Real.sqrt cMin)⁻¹ := by
    rw [Matrix.l2_opNorm_def]
    exact ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (Real.sqrt_nonneg _)) fun u ↦
      Optimization.norm_transpose_mul_inv_mul_toLp_le hGram u
  have hnorm_CCt_inv := Optimization.l2_opNorm_inv_mul_transpose_le hGram
  let T₁ : Matrix (Fin n) (Fin m) ℝ := (B + Q₃) * Cᵀ
  let T₂ : Matrix (Fin n) (Fin m) ℝ := β • (Cᵀ * (1 - G))
  have hterm1 : T₁ * (C * Cᵀ)⁻¹ * T₁ᵀ ≤
      bMax • B + (2 * bMax * qBound + qBound ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    have hproj_le : Cᵀ * (C * Cᵀ)⁻¹ * C ≤ (1 : Matrix (Fin n) (Fin n) ℝ) := by
      let Pproj : Matrix (Fin n) (Fin n) ℝ := 1 - Cᵀ * (C * Cᵀ)⁻¹ * C
      have hP_symm : Pproj.IsSymm := by
        dsimp only [Pproj]; rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_one,
          Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hCCt_inv_symm.eq,
          Matrix.mul_assoc]
      have hP_idem : Pprojᵀ * Pproj = Pproj := by
        rw [hP_symm.eq]; dsimp only [Pproj]
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          show (Cᵀ * (C * Cᵀ)⁻¹ * C) * (Cᵀ * (C * Cᵀ)⁻¹ * C) = Cᵀ * (C * Cᵀ)⁻¹ * C by
            calc (Cᵀ * (C * Cᵀ)⁻¹ * C) * (Cᵀ * (C * Cᵀ)⁻¹ * C)
                = Cᵀ * (C * Cᵀ)⁻¹ * ((C * Cᵀ) * (C * Cᵀ)⁻¹) * C := by simp only [Matrix.mul_assoc]
              _ = Cᵀ * (C * Cᵀ)⁻¹ * C := by rw [Matrix.mul_nonsing_inv _ hCCtu, Matrix.mul_one]]
        simp
      have hpsd : Pproj.PosSemidef := by
        rw [← hP_idem]; simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.posSemidef_conjTranspose_mul_self Pproj
      exact Matrix.le_iff.mpr hpsd
    have hle1 : T₁ * (C * Cᵀ)⁻¹ * T₁ᵀ ≤ (B + Q₃) * (B + Q₃) := by
      have hBQ_symm : (B + Q₃)ᵀ = B + Q₃ := by rw [Matrix.transpose_add, hB_symm.eq, hQ₃_symm.eq]
      rw [show T₁ * (C * Cᵀ)⁻¹ * T₁ᵀ = (B + Q₃)ᵀ * (Cᵀ * (C * Cᵀ)⁻¹ * C) * (B + Q₃) by
        dsimp only [T₁]; rw [Matrix.transpose_mul, Matrix.transpose_transpose, hBQ_symm]
        simp only [Matrix.mul_assoc], hBQ_symm]
      simpa only [one_smul, hBQ_symm] using transpose_mul_mul_le_smul_transpose_mul
        (by simpa only [one_smul] using hproj_le : Cᵀ * (C * Cᵀ)⁻¹ * C ≤ (1 : ℝ) • 1) (B + Q₃)
    have hBQ_split : (B + Q₃) * (B + Q₃) = B * B + (B * Q₃ + Q₃ * B + Q₃ * Q₃) := by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]; ext i j
      simp only [Matrix.add_apply]; ring
    have hrem_symm : (B * Q₃ + Q₃ * B + Q₃ * Q₃).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_mul, hB_symm.eq, hQ₃_symm.eq, add_comm (Q₃ * B)]
    have hrem_norm : ‖B * Q₃ + Q₃ * B + Q₃ * Q₃‖ ≤ 2 * bMax * qBound + qBound ^ 2 :=
      (norm_add_le _ _).trans <| (add_le_add (norm_add_le _ _) (Matrix.l2_opNorm_mul _ _)).trans <|
        (add_le_add (add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)) le_rfl).trans
          ((by gcongr : ‖B‖ * ‖Q₃‖ + ‖Q₃‖ * ‖B‖ + ‖Q₃‖ * ‖Q₃‖ ≤
            bMax * qBound + qBound * bMax + qBound * qBound).trans_eq (by ring))
    exact hle1.trans (hBQ_split ▸ add_le_add (sq_le_smul_self_of_le_smul_one hB0 hB_hi)
      ((le_l2_opNorm_smul_one_of_isSymm hrem_symm).trans
        (smul_le_smul_of_nonneg_left_mat hrem_norm Matrix.PosSemidef.one.nonneg)))
  have hterm2 : T₁ * (C * Cᵀ)⁻¹ * T₂ᵀ + T₂ * (C * Cᵀ)⁻¹ * T₁ᵀ ≤
      (2 * β * (bMax + qBound) * Real.sqrt (cMax / cMin)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    have hT₂_sym : T₂ * (C * Cᵀ)⁻¹ * T₁ᵀ = (T₁ * (C * Cᵀ)⁻¹ * T₂ᵀ)ᵀ := by
      rw [eq_comm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hCCt_inv_symm.eq, Matrix.mul_assoc]
    have hnorm_half : ‖T₁ * (C * Cᵀ)⁻¹ * T₂ᵀ‖ ≤ β * (bMax + qBound) * Real.sqrt (cMax / cMin) := by
      rw [show T₁ * (C * Cᵀ)⁻¹ * T₂ᵀ = β • ((B + Q₃) * (Cᵀ * (C * Cᵀ)⁻¹) * (1 - G) * C) by
          dsimp only [T₁, T₂]; rw [Matrix.transpose_smul, Matrix.transpose_mul,
            Matrix.transpose_sub, Matrix.transpose_one, hG_symm.eq, Matrix.transpose_transpose,
            Matrix.mul_smul]; simp only [Matrix.mul_assoc],
        norm_smul, Real.norm_of_nonneg hβ.le]
      have hBQ_norm := (norm_add_le B Q₃).trans (add_le_add hnorm_B hnorm_Q₃)
      have hprod : ‖B + Q₃‖ * ‖Cᵀ * (C * Cᵀ)⁻¹‖ * ‖1 - G‖ * ‖C‖ ≤
          (bMax + qBound) * Real.sqrt (cMax / cMin) :=
        (by gcongr; exact hnorm_C.1 : ‖B + Q₃‖ * ‖Cᵀ * (C * Cᵀ)⁻¹‖ * ‖1 - G‖ * ‖C‖ ≤
          (bMax + qBound) * (Real.sqrt cMin)⁻¹ * 1 * Real.sqrt cMax).trans_eq
          (by rw [Real.sqrt_div hcMax.le]; ring)
      exact (mul_le_mul_of_nonneg_left ((l2_opNorm_mul_four _ _ _ _).trans hprod) hβ.le).trans_eq
        (by ring)
    have hnorm_sym : ‖T₂ * (C * Cᵀ)⁻¹ * T₁ᵀ‖ ≤ β * (bMax + qBound) * Real.sqrt (cMax / cMin) := by
      rw [hT₂_sym, ← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
      exact hnorm_half
    exact (le_l2_opNorm_smul_one_of_isSymm (by
      rw [hT₂_sym, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_transpose,
        add_comm])).trans (smul_le_smul_of_nonneg_left_mat ((norm_add_le _ _).trans (by linarith))
      Matrix.PosSemidef.one.nonneg)
  have hterm3 : T₂ * (C * Cᵀ)⁻¹ * T₂ᵀ ≤
      (β ^ 2 * (cMax / cMin)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    have hnorm : ‖T₂ * (C * Cᵀ)⁻¹ * T₂ᵀ‖ ≤ β ^ 2 * (cMax / cMin) := by
      rw [show T₂ * (C * Cᵀ)⁻¹ * T₂ᵀ = (β ^ 2) • (Cᵀ * (1 - G) * (C * Cᵀ)⁻¹ * (1 - G) * C) by
          dsimp only [T₂]; rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_sub,
            Matrix.transpose_one, hG_symm.eq, Matrix.transpose_transpose, Matrix.smul_mul,
            Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]; simp only [Matrix.mul_assoc],
        norm_smul, Real.norm_of_nonneg (sq_nonneg β)]
      exact mul_le_mul_of_nonneg_left
        (((l2_opNorm_mul_four (Cᵀ * (1 - G)) (C * Cᵀ)⁻¹ (1 - G) C).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)) (norm_nonneg _)) (norm_nonneg _))).trans <|
          (by gcongr; exacts [hnorm_C.2, hnorm_C.1] :
            ‖Cᵀ‖ * ‖1 - G‖ * ‖(C * Cᵀ)⁻¹‖ * ‖1 - G‖ * ‖C‖ ≤
              Real.sqrt cMax * 1 * cMin⁻¹ * 1 * Real.sqrt cMax).trans_eq <| by
            rw [mul_one, mul_one, mul_assoc, mul_comm cMin⁻¹, ← mul_assoc,
              Real.mul_self_sqrt hcMax.le, div_eq_mul_inv]) (sq_nonneg β)
    exact (le_l2_opNorm_smul_one_of_isSymm (by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hCCt_inv_symm.eq, Matrix.mul_assoc])).trans
      (smul_le_smul_of_nonneg_left_mat hnorm Matrix.PosSemidef.one.nonneg)
  have hcoef_eq : (2 * bMax * qBound + qBound ^ 2) +
      2 * β * (bMax + qBound) * Real.sqrt (cMax / cMin) + β ^ 2 * (cMax / cMin) =
      x * (x + 2 * bMax) := by
    rw [show x = qBound + β * Real.sqrt (cMax / cMin) by
        dsimp only [x, qBound]; rw [genSaddleX_def],
      show (qBound + β * Real.sqrt (cMax / cMin)) *
          (qBound + β * Real.sqrt (cMax / cMin) + 2 * bMax) =
        qBound ^ 2 + 2 * bMax * qBound + 2 * β * (bMax + qBound) * Real.sqrt (cMax / cMin) +
          β ^ 2 * Real.sqrt (cMax / cMin) ^ 2 by ring, Real.sq_sqrt (div_pos hcMax hcMin).le]; ring
  calc Q₁₂ * (C * Cᵀ)⁻¹ * Q₁₂ᵀ
      = T₁ * (C * Cᵀ)⁻¹ * T₁ᵀ + (T₁ * (C * Cᵀ)⁻¹ * T₂ᵀ + T₂ * (C * Cᵀ)⁻¹ * T₁ᵀ) +
          T₂ * (C * Cᵀ)⁻¹ * T₂ᵀ := by
          rw [show Q₁₂ = T₁ + T₂ from rfl, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add,
            Matrix.add_mul, Matrix.add_mul]; abel
    _ ≤ (bMax • B + (2 * bMax * qBound + qBound ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) +
          (2 * β * (bMax + qBound) * Real.sqrt (cMax / cMin)) • 1 +
          (β ^ 2 * (cMax / cMin)) • 1 := add_le_add (add_le_add hterm1 hterm2) hterm3
    _ = bMax • B + (x * (x + 2 * bMax)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
          rw [← hcoef_eq]; ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          ring

end GenSaddleSchur

/-- Linear matrix inequality for generalized saddle-point matrices:
`Sbarᵀ * P + P * Sbar ≤ -(2 * c_in) • P`. -/
theorem genSaddle_lmi {n m : ℕ} [NeZero n]
    {B : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin m) (Fin n) ℝ}
    {G : Matrix (Fin m) (Fin m) ℝ} {bMin bMax cMin cMax α β ε : ℝ}
    (hbMin : 0 < bMin) (hbMax : 0 < bMax) (hcMin : 0 < cMin) (hcMax : 0 < cMax)
    (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε) (hB_symm : B.IsSymm) (hG_symm : G.IsSymm)
    (hG0 : 0 ≤ G) (hG1 : G ≤ 1)
    (hB_lo : bMin • 1 ≤ B) (hB_hi : B ≤ bMax • 1)
    (hC_lo : cMin • 1 ≤ C * Cᵀ) (hC_hi : C * Cᵀ ≤ cMax • 1) :
    let Sbar := genSaddleMatrix B C G α β
    let γ := genSaddleGamma bMin bMax cMin cMax α β ε
    let cIn := genSaddleCin cMin α β γ
    let P := genSaddleMetricP C α β γ
    Sbarᵀ * P + P * Sbar ≤ -(2 * cIn) • P := by
  intro Sbar γ cIn P
  let x : ℝ := genSaddleX cMin cMax α β
  let rest := (2 / 3 : ℝ) * bMax + (3 * α * β * cMin) / (8 * bMin) +
    (2 / 3 : ℝ) * (x * (x + 2 * bMax) / bMin)
  have hx_nn := genSaddleX_nonneg hcMin hcMax hα hβ
  obtain ⟨hγ_gt_β, hγ_gt_αc, hγ_gt_main⟩ :=
    genSaddleGamma_bounds (bMin := bMin) (bMax := bMax) (cMin := cMin) (cMax := cMax)
      (α := α) (β := β) hε
  have hγ_pos : 0 < γ := hβ.trans hγ_gt_β
  have hb_psd : 0 ≤ B := (Matrix.PosSemidef.one.smul hbMin.le).nonneg.trans hB_lo
  have hCCt_pd := Matrix.posDef_of_smul_one_le hcMin hC_lo
  have hCCtu : IsUnit (C * Cᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hCCt_pd.isUnit
  let Q₃ : Matrix (Fin n) (Fin n) ℝ := α • (Cᵀ * G * C) - (2 * cIn) • 1
  let Q₁₁ : Matrix (Fin n) (Fin n) ℝ :=
    (2 * γ) • B + (2 * α * (γ - β)) • (Cᵀ * G * C) - (2 * cIn * γ) • 1
  let Q₁₂ : Matrix (Fin n) (Fin m) ℝ := (B + Q₃) * Cᵀ + β • (Cᵀ * (1 - G))
  let Q₂₂ : Matrix (Fin m) (Fin m) ℝ :=
    G * (C * Cᵀ) + (C * Cᵀ) * G + (2 * γ / α) • (1 - G) - (2 * cIn * γ / (α * β)) • 1
  have hQ_expand := genSaddle_expand (C := C) (G := G) (γ := γ) (cIn := cIn)
    hα.ne' hβ.ne' hB_symm hG_symm
  have hQ₂₂_lo : (3 / 4 : ℝ) • (C * Cᵀ) ≤ Q₂₂ := by
    have hQuLi := quLi_lemma_six hCCt_pd.posSemidef hG_symm hG0 hG1 (lam := γ / α)
      (hC_hi.trans (smul_le_smul_of_nonneg_left_mat ((le_div_iff₀ hα).mpr (by linarith))
        Matrix.PosSemidef.one.nonneg))
    have hcIn_eq : 2 * cIn * γ / (α * β) = (3 / 4 : ℝ) * cMin := by
      dsimp only [cIn]; rw [genSaddleCin_def]; field_simp [hα.ne', hβ.ne', hγ_pos.ne']; ring
    have hstep1 : (3 / 2 : ℝ) • (C * Cᵀ) - (2 * cIn * γ / (α * β)) • 1 ≤ Q₂₂ := by
      rw [show 2 * (γ / α) = 2 * γ / α by ring] at hQuLi; dsimp only [Q₂₂]
      exact sub_le_sub_right (by simpa only [add_comm (G * (C * Cᵀ)) ((C * Cᵀ) * G)] using hQuLi) _
    have hstep2 : (3 / 4 : ℝ) • (C * Cᵀ) ≤
        (3 / 2 : ℝ) • (C * Cᵀ) - (2 * cIn * γ / (α * β)) • 1 := by
      rw [hcIn_eq, Matrix.le_iff, show (3 / 2 : ℝ) • (C * Cᵀ) - ((3 / 4 : ℝ) * cMin) •
          (1 : Matrix (Fin m) (Fin m) ℝ) - (3 / 4 : ℝ) • (C * Cᵀ) =
          (3 / 4 : ℝ) • (C * Cᵀ) - ((3 / 4 : ℝ) * cMin) • 1 by
        ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring]
      exact Matrix.le_iff.mp (by simpa only [smul_smul] using
        smul_le_smul_of_nonneg_mat (by norm_num) hC_lo)
    exact hstep2.trans hstep1
  have hblocks_ge : Matrix.fromBlocks Q₁₁ Q₁₂ Q₁₂ᵀ ((3 / 4 : ℝ) • (C * Cᵀ)) ≤
      Matrix.fromBlocks Q₁₁ Q₁₂ Q₁₂ᵀ Q₂₂ := by
    rw [Matrix.le_iff, show Matrix.fromBlocks Q₁₁ Q₁₂ Q₁₂ᵀ Q₂₂ - Matrix.fromBlocks Q₁₁ Q₁₂ Q₁₂ᵀ
        ((3 / 4 : ℝ) • (C * Cᵀ)) = Matrix.fromBlocks 0 0 0 (Q₂₂ - (3 / 4 : ℝ) • (C * Cᵀ)) by
      ext (i | i) (j | j) <;> simp]
    exact posSemidef_fromBlocks_zero₂₂ (Matrix.le_iff.mp hQ₂₂_lo)
  have hQ₁₂_quad_le := genSaddle_q12_quad_le hcMin hcMax hα hβ hγ_pos hγ_gt_αc.le
    (genSaddleCin_def cMin α β γ) hB_symm hb_psd hB_hi hG_symm hG0 hG1 hC_lo hC_hi
  have hQ₁₁_lo : (2 * γ) • B - (2 * cIn * γ) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ Q₁₁ := by
    have hCGC_psd : (Cᵀ * G * C).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hG0.posSemidef.conjTranspose_mul_mul_same C
    dsimp only [Q₁₁]; rw [Matrix.le_iff, show (2 * γ) • B + (2 * α * (γ - β)) • (Cᵀ * G * C) -
        (2 * cIn * γ) • 1 - ((2 * γ) • B - (2 * cIn * γ) • (1 : Matrix (Fin n) (Fin n) ℝ)) =
        (2 * α * (γ - β)) • (Cᵀ * G * C) by
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply]; ring]
    exact hCGC_psd.smul (by have := sub_nonneg.mpr hγ_gt_β.le; positivity)
  have h43 : (4 / 3 : ℝ) • (Q₁₂ * (C * Cᵀ)⁻¹ * Q₁₂ᵀ) ≤ ((4 / 3 : ℝ) * bMax) • B +
      ((4 / 3 : ℝ) * (x * (x + 2 * bMax))) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    simpa only [smul_add, smul_smul] using smul_le_smul_of_nonneg_mat (by norm_num) hQ₁₂_quad_le
  have hB_coef_nn : 0 ≤ 2 * γ - (4 / 3 : ℝ) * bMax := by
    change rest < γ at hγ_gt_main; dsimp only [rest] at hγ_gt_main
    linarith [show 0 ≤ (3 * α * β * cMin) / (8 * bMin) by positivity,
      show 0 ≤ (2 / 3 : ℝ) * (x * (x + 2 * bMax) / bMin) by positivity]
  have h2cInγ : 2 * cIn * γ = (3 * α * β * cMin) / 4 := by
    dsimp only [cIn]; rw [genSaddleCin_def]; field_simp [hγ_pos.ne']; ring
  have hscalar_nn : 0 ≤ (2 * γ - (4 / 3 : ℝ) * bMax) * bMin -
      (3 * α * β * cMin) / 4 - (4 / 3 : ℝ) * (x * (x + 2 * bMax)) := by
    rw [show (2 * γ - (4 / 3 : ℝ) * bMax) * bMin - (3 * α * β * cMin) / 4 -
        (4 / 3 : ℝ) * (x * (x + 2 * bMax)) = 2 * bMin * (γ - rest) by
      dsimp only [rest]; field_simp [hbMin.ne']; ring]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hγ_gt_main.le)
  have hschur_ge : (0 : Matrix (Fin n) (Fin n) ℝ) ≤
      Q₁₁ - (4 / 3 : ℝ) • (Q₁₂ * (C * Cᵀ)⁻¹ * Q₁₂ᵀ) := by
    calc (0 : Matrix (Fin n) (Fin n) ℝ)
        ≤ ((2 * γ - (4 / 3 : ℝ) * bMax) * bMin - (3 * α * β * cMin) / 4 -
            (4 / 3 : ℝ) * (x * (x + 2 * bMax))) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
            simpa only [zero_smul] using
              smul_le_smul_of_nonneg_left_mat hscalar_nn Matrix.PosSemidef.one.nonneg
      _ = ((2 * γ - (4 / 3 : ℝ) * bMax) * bMin) • (1 : Matrix (Fin n) (Fin n) ℝ) -
            ((3 * α * β * cMin) / 4 + (4 / 3 : ℝ) * (x * (x + 2 * bMax))) • 1 := by
            ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
      _ ≤ (2 * γ - (4 / 3 : ℝ) * bMax) • B - ((2 * cIn * γ) • 1 +
            ((4 / 3 : ℝ) * (x * (x + 2 * bMax))) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
            refine sub_le_sub ?_ (by rw [h2cInγ, add_smul])
            simpa only [smul_smul] using smul_le_smul_of_nonneg_mat hB_coef_nn hB_lo
      _ = ((2 * γ) • B - (2 * cIn * γ) • (1 : Matrix (Fin n) (Fin n) ℝ)) -
            (((4 / 3 : ℝ) * bMax) • B + ((4 / 3 : ℝ) * (x * (x + 2 * bMax))) •
              (1 : Matrix (Fin n) (Fin n) ℝ)) := by
            ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
            ring
      _ ≤ Q₁₁ - (4 / 3 : ℝ) • (Q₁₂ * (C * Cᵀ)⁻¹ * Q₁₂ᵀ) := sub_le_sub hQ₁₁_lo h43
  have hblocks_psd : (Matrix.fromBlocks Q₁₁ Q₁₂ Q₁₂ᵀ ((3 / 4 : ℝ) • (C * Cᵀ))).PosSemidef := by
    rw [posSemidef_fromBlocks_iff₂₂ Q₁₁ Q₁₂ (hCCt_pd.smul (by norm_num)),
      show ((3 / 4 : ℝ) • (C * Cᵀ))⁻¹ = (4 / 3 : ℝ) • (C * Cᵀ)⁻¹ by
        let _ : Invertible (3 / 4 : ℝ) := invertibleOfNonzero (by norm_num)
        rw [Matrix.inv_smul (C * Cᵀ) (3 / 4 : ℝ) hCCtu, invOf_eq_inv]; norm_num,
      Matrix.mul_smul, Matrix.smul_mul]
    simpa only [sub_zero] using Matrix.le_iff.mp hschur_ge
  rw [Matrix.le_iff, show -(2 * cIn) • P - (Sbarᵀ * P + P * Sbar) =
      (-Sbarᵀ) * P - P * Sbar - (2 * cIn) • P by
    rw [Matrix.neg_mul]; ext i j; simp only [Matrix.sub_apply, Matrix.add_apply,
      Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring, hQ_expand]
  exact (hblocks_psd.nonneg.trans hblocks_ge).posSemidef

/-- Weighted logarithmic-norm form of the generalized saddle-matrix bound:
`weightedLogNormOn P Sbar ≤ -cIn`. -/
theorem genSaddle_weightedLogNormOn_le {n m : ℕ} [NeZero n]
    {B : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin m) (Fin n) ℝ}
    {G : Matrix (Fin m) (Fin m) ℝ} {bMin bMax cMin cMax α β ε : ℝ}
    (hbMin : 0 < bMin) (hbMax : 0 < bMax) (hcMin : 0 < cMin) (hcMax : 0 < cMax)
    (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε) (hB_symm : B.IsSymm) (hG_symm : G.IsSymm)
    (hG0 : 0 ≤ G) (hG1 : G ≤ 1)
    (hB_lo : bMin • 1 ≤ B) (hB_hi : B ≤ bMax • 1)
    (hC_lo : cMin • 1 ≤ C * Cᵀ) (hC_hi : C * Cᵀ ≤ cMax • 1) :
    let Sbar := genSaddleMatrix B C G α β
    let γ := genSaddleGamma bMin bMax cMin cMax α β ε
    let cIn := genSaddleCin cMin α β γ
    let P := genSaddleMetricP C α β γ
    weightedLogNormOn P Sbar ≤ -cIn := by
  intro Sbar γ cIn P
  have hP := genSaddleMetricP_posDef (bMin := bMin) (bMax := bMax) (cMin := cMin) hcMax hα hβ hε
    hC_hi
  have hlmi := genSaddle_lmi hbMin hbMax hcMin hcMax hα hβ hε hB_symm hG_symm hG0 hG1 hB_lo hB_hi
    hC_lo hC_hi
  exact (lmi_iff_weightedLogNormOn_le hP Sbar (-cIn)).mp
    (by simpa only [mul_neg, neg_smul] using hlmi)

/-- Quadratic-form formulation of the generalized saddle-matrix bound. -/
theorem genSaddle_inner_le {n m : ℕ} [NeZero n]
    {B : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin m) (Fin n) ℝ}
    {G : Matrix (Fin m) (Fin m) ℝ} {bMin bMax cMin cMax α β ε : ℝ}
    (hbMin : 0 < bMin) (hbMax : 0 < bMax) (hcMin : 0 < cMin) (hcMax : 0 < cMax)
    (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε) (hB_symm : B.IsSymm) (hG_symm : G.IsSymm)
    (hG0 : 0 ≤ G) (hG1 : G ≤ 1)
    (hB_lo : bMin • 1 ≤ B) (hB_hi : B ≤ bMax • 1)
    (hC_lo : cMin • 1 ≤ C * Cᵀ) (hC_hi : C * Cᵀ ≤ cMax • 1) :
    let Sbar := genSaddleMatrix B C G α β
    let γ := genSaddleGamma bMin bMax cMin cMax α β ε
    let cIn := genSaddleCin cMin α β γ
    let P := genSaddleMetricP C α β γ
    ∀ z : EuclideanSpace ℝ (Fin n ⊕ Fin m),
      ⟪z, (P * Sbar).toEuclideanLin z⟫_ℝ ≤ -cIn * ⟪z, P.toEuclideanLin z⟫_ℝ := by
  intro Sbar γ cIn P
  have hP := genSaddleMetricP_posDef (bMin := bMin) (bMax := bMax) (cMin := cMin) hcMax hα hβ hε
    hC_hi
  have hlmi := genSaddle_lmi hbMin hbMax hcMin hcMax hα hβ hε hB_symm hG_symm hG0 hG1 hB_lo hB_hi
    hC_lo hC_hi
  exact (lmi_iff_forall_inner_le (Matrix.isHermitian_iff_isSymm.mp hP.isHermitian) Sbar (-cIn)).mp
    (by simpa only [mul_neg, neg_smul] using hlmi)

end GeneralizedSaddleMatrices

/-! ### 4. Concrete Non-Vacuity Matrix Witnesses -/

section Witnesses

private lemma finTwo_posSemidef_of_nonneg {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm)
    (h : ∀ x : Fin 2 → ℝ, 0 ≤ x 0 * (A 0 0 * x 0 + A 0 1 * x 1) +
      x 1 * (A 1 0 * x 0 + A 1 1 * x 1)) : A.PosSemidef :=
  Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_iff_isSymm.mpr hA, fun x ↦ by
    simpa only [star_trivial, dotProduct, Fin.sum_univ_two, Matrix.mulVec] using h x⟩

private lemma finThree_posSemidef_of_nonneg {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm)
    (h : ∀ x : Fin 3 → ℝ, 0 ≤ x 0 * (A 0 0 * x 0 + A 0 1 * x 1 + A 0 2 * x 2) +
      x 1 * (A 1 0 * x 0 + A 1 1 * x 1 + A 1 2 * x 2) +
      x 2 * (A 2 0 * x 0 + A 2 1 * x 1 + A 2 2 * x 2)) : A.PosSemidef :=
  Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_iff_isSymm.mpr hA, fun x ↦ by
    simpa only [star_trivial, dotProduct, Fin.sum_univ_three, Matrix.mulVec, add_assoc] using h x⟩

/-- Non-vacuity witness for scaled saddle matrices in dimension `n = 2, p = 1` using
non-diagonal, non-commuting matrices `M = [[2, 1], [1, 2]]` and `B = [[5, 2], [2, 2]]`,
constraint matrix `A = [[1, 1]]`, and `Θ = [[2]]`. -/
theorem saddle_witness_fin2_fin1 :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![5, 2], ![2, 2]]
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
    let Θ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
    let α : ℝ := saddleAlpha 1 1 6 2 2
    let cEq : ℝ := saddleCeq 3 2 2 α
    let S := saddleMatrix M B A Θ
    let P := saddleMetricP M A Θ α
    M * B ≠ B * M ∧ M 0 1 ≠ 0 ∧ B 0 1 ≠ 0 ∧ 0 < α ∧ 0 < cEq ∧
      P.PosDef ∧ Sᵀ * P + P * S ≤ -(2 * cEq) • P ∧ weightedLogNormOn P S ≤ -cEq := by
  intro M B A Θ α cEq S P
  have hM_symm : M.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  have hB_symm : B.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hΘ_symm : Θ.IsSymm := by ext i j; fin_cases i; fin_cases j; simp [Θ]
  have hM_lo : (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ M := Matrix.le_iff.mpr
    (finTwo_posSemidef_of_nonneg (hM_symm.sub (Matrix.isSymm_one.smul 1)) fun x ↦ by
      simp [M]; nlinarith [sq_nonneg (x 0 + x 1)])
  have hM_hi : M ≤ (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := Matrix.le_iff.mpr
    (finTwo_posSemidef_of_nonneg ((Matrix.isSymm_one.smul 3).sub hM_symm) fun x ↦ by
      simp [M]; nlinarith [sq_nonneg (x 0 - x 1)])
  have hB_lo : (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ B := Matrix.le_iff.mpr
    (finTwo_posSemidef_of_nonneg (hB_symm.sub (Matrix.isSymm_one.smul 1)) fun x ↦ by
      simp [B]; nlinarith [sq_nonneg (2 * x 0 + x 1)])
  have hB_hi : B ≤ (6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := Matrix.le_iff.mpr
    (finTwo_posSemidef_of_nonneg ((Matrix.isSymm_one.smul 6).sub hB_symm) fun x ↦ by
      simp [B]; nlinarith [sq_nonneg (x 0 - 2 * x 1)])
  have hAAt_eq : A * Aᵀ = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [A, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hΘ_eq : Θ = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [Θ]
  obtain ⟨h2, h3, h6⟩ : (0 : ℝ) < 2 ∧ (0 : ℝ) < 3 ∧ (0 : ℝ) < 6 := by norm_num
  have hα : 0 < α := saddleAlpha_pos one_pos one_pos h6 h2 h2
  refine ⟨fun h ↦ ?_, by simp [M], by simp [B], hα, saddleCeq_pos h3 h2 h2 hα,
    saddleMetricP_posDef one_pos one_pos h6 h2 h2 h2 hM_lo hB_lo hB_hi
      (le_of_eq hAAt_eq) (le_of_eq hΘ_eq.symm) (le_of_eq hΘ_eq),
    saddle_lmi one_pos h3 one_pos h6 h2 h2 h2 h2 hM_symm hB_symm hΘ_symm hM_lo hM_hi hB_lo hB_hi
      (le_of_eq hAAt_eq.symm) (le_of_eq hAAt_eq) (le_of_eq hΘ_eq.symm) (le_of_eq hΘ_eq),
    saddle_weightedLogNormOn_le one_pos h3 one_pos h6 h2 h2 h2 h2 hM_symm hB_symm hΘ_symm
      hM_lo hM_hi hB_lo hB_hi (le_of_eq hAAt_eq.symm) (le_of_eq hAAt_eq)
      (le_of_eq hΘ_eq.symm) (le_of_eq hΘ_eq)⟩
  have h01 := congrFun (congrFun h 0) 1
  simp [M, B, Matrix.mul_apply, Fin.sum_univ_two] at h01; norm_num at h01

/-- Non-vacuity witness for generalized saddle-point matrices in dimension `n = 3, m = 2` using
non-diagonal, non-commuting matrices `B`, `C`, and `G`. -/
theorem genSaddle_witness_fin3_fin2 :
    let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![5, 2, 0], ![2, 2, 0], ![0, 0, 4]]
    let C : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 1, 0], ![0, 1, 1]]
    let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![4 / 5, 2 / 5], ![2 / 5, 1 / 5]]
    let γ : ℝ := genSaddleGamma 1 6 1 3 1 1 1
    let cIn : ℝ := genSaddleCin 1 1 1 γ
    let Sbar := genSaddleMatrix B C G 1 1
    let P := genSaddleMetricP C 1 1 γ
    B * (Cᵀ * C) ≠ (Cᵀ * C) * B ∧ G * (C * Cᵀ) ≠ (C * Cᵀ) * G ∧
      B 0 1 ≠ 0 ∧ G 0 1 ≠ 0 ∧ 0 < γ ∧ 0 < cIn ∧ P.PosDef ∧
      Sbarᵀ * P + P * Sbar ≤ -(2 * cIn) • P ∧ weightedLogNormOn P Sbar ≤ -cIn := by
  intro B C G γ cIn Sbar P
  have hB_symm : B.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hG_symm : G.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [G]
  have hG0 : 0 ≤ G := Matrix.nonneg_iff_posSemidef.mpr
    (finTwo_posSemidef_of_nonneg hG_symm fun x ↦ by simp [G]; nlinarith [sq_nonneg (2 * x 0 + x 1)])
  have hG1 : G ≤ 1 := Matrix.le_iff.mpr
    (finTwo_posSemidef_of_nonneg (Matrix.isSymm_one.sub hG_symm) fun x ↦ by
      simp [G]; nlinarith [sq_nonneg (x 0 - 2 * x 1)])
  have hB_lo : (1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ≤ B := Matrix.le_iff.mpr
    (finThree_posSemidef_of_nonneg (hB_symm.sub (Matrix.isSymm_one.smul 1)) fun x ↦ by
      simp [B]; nlinarith [sq_nonneg (2 * x 0 + x 1), sq_nonneg (x 2)])
  have hB_hi : B ≤ (6 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := Matrix.le_iff.mpr
    (finThree_posSemidef_of_nonneg ((Matrix.isSymm_one.smul 6).sub hB_symm) fun x ↦ by
      simp [B]; nlinarith [sq_nonneg (x 0 - 2 * x 1), sq_nonneg (x 2)])
  have hCCt : C * Cᵀ = Matrix.of ![![(2 : ℝ), 1], ![1, 2]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [C, Matrix.mul_apply, Fin.sum_univ_three] <;>
      norm_num
  have hCCt_symm : (C * Cᵀ).IsSymm := by rw [hCCt]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hC_lo : (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ C * Cᵀ := Matrix.le_iff.mpr
    (finTwo_posSemidef_of_nonneg (hCCt_symm.sub (Matrix.isSymm_one.smul 1)) fun x ↦ by
      rw [hCCt]; simp; nlinarith [sq_nonneg (x 0 + x 1)])
  have hC_hi : C * Cᵀ ≤ (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := Matrix.le_iff.mpr
    (finTwo_posSemidef_of_nonneg ((Matrix.isSymm_one.smul 3).sub hCCt_symm) fun x ↦ by
      rw [hCCt]; simp; nlinarith [sq_nonneg (x 0 - x 1)])
  obtain ⟨h3, h6⟩ : (0 : ℝ) < 3 ∧ (0 : ℝ) < 6 := by norm_num
  have hγ : 0 < γ := genSaddleGamma_pos one_pos one_pos
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, by simp [B], by simp [G], hγ,
    genSaddleCin_pos one_pos one_pos one_pos hγ,
    genSaddleMetricP_posDef h3 one_pos one_pos one_pos hC_hi,
    genSaddle_lmi one_pos h6 one_pos h3 one_pos one_pos one_pos
      hB_symm hG_symm hG0 hG1 hB_lo hB_hi hC_lo hC_hi,
    genSaddle_weightedLogNormOn_le one_pos h6 one_pos h3 one_pos one_pos
      one_pos hB_symm hG_symm hG0 hG1 hB_lo hB_hi hC_lo hC_hi⟩
  · have h21 := congrFun (congrFun h 2) 1
    simp [B, C, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two] at h21
  · have h01 := congrFun (congrFun h 0) 1; rw [hCCt] at h01
    simp [G, Matrix.mul_apply, Fin.sum_univ_two] at h01; norm_num at h01

end Witnesses

end

end Papers.arxiv_2609_31086
