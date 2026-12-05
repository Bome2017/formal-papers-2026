module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Peregudin, Ngoc Tuan Dinh, "Minimal
   Experiments for Robust Stabilization: Information, Spectral Geometry, and Duration",
   arXiv:2610.02187 (v1), https://arxiv.org/abs/2610.02187v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Cholesky
public import PaperLib.Analysis.Matrix.LeastSingularValue
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2610_02187.Model
public import Papers.arxiv_2610_02187.RecordMargin

import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Conditional Measured-State Enclosure and Data-Normalization Coordinate Pullback

Formalizes the conditional least-squares fit `\eqref{eq:conditional-fit}`, the rank
characterization of `σ_⊥`, Lemma `\ref{lem:measured}` (`\eqref{eq:measured-enclosure}` and
`\eqref{eq:measured-test}`, Appendix `\ref{app:measured}`), and the Section 4-A data-normalization
coordinate pullback and data-only certificate constructors for `arXiv:2610.02187v1`.

## Main declarations

- `regressorMat`, `lsFitAB`, `lsFitA`, `lsFitB`, `lsFitY`, `inputNullProj`, `sigmaPerp`,
  `enclosureRadius`: conditional least-squares fit, input null-space projector, orthogonal state
  singular value `σ_⊥`, and enclosure radius `η`.
- `sigmaPerp_pos_iff_rank_eq`: `0 < σ_⊥ ↔ rank [X̃; U] = n + rank U`.
- `measured_enclosure_norm_le`, `compatibilitySet_subset_algCompatibilitySet_enclosure`,
  `isCertifiable_enclosure_iff`, `measured_certificate_of_enclosure_lt_recordMargin`,
  `lemma_measured`: Lemma `\ref{lem:measured}` (enclosure bound, exactness of `η < r_rec(X̃, Ŷ)`
  for the enclosing set, and explicit measured-record certificate).
- `mem_compatibilitySet_coordTransform`, `isCertificate_pullback`,
  `mem_algCompatibilitySet_coordTransform`, `isCertificate_alg_pullback`, `dataNormFactor`,
  `dataNormalizedExactCert`, `dataNormalizedMeasuredCert`: data-normalization coordinate pullback
  and data-only certificate procedures.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.02187v1`):
- Section 4-A (`\eqref{eq:conditional-fit}`, Lemma `\ref{lem:measured}`,
  `\eqref{eq:measured-enclosure}`, `\eqref{eq:measured-test}`, and data-normalization pullback).
- Appendix D.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_02187

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-! ### 1. Conditional Least-Squares Fit and Input Null-Space Projector -/

section ConditionalFit

/-- Stacked state-input regressor matrix `Z = [X̃; U]`. -/
def regressorMat {n m T : ℕ} (Xtilde : Matrix (Fin n) (Fin T) ℝ)
    (U : Matrix (Fin m) (Fin T) ℝ) : Matrix (Fin n ⊕ Fin m) (Fin T) ℝ :=
  Matrix.fromRows Xtilde U

lemma regressorMat_def {n m T : ℕ} (Xtilde : Matrix (Fin n) (Fin T) ℝ)
    (U : Matrix (Fin m) (Fin T) ℝ) :
    regressorMat Xtilde U = Matrix.fromRows Xtilde U := by rfl

/-- Joint least-squares parameter fit `[Â B̂] = Ỹ Z†`. -/
def lsFitAB {n m T : ℕ} (Xtilde Ytilde : Matrix (Fin n) (Fin T) ℝ)
    (U : Matrix (Fin m) (Fin T) ℝ) : Matrix (Fin n) (Fin n ⊕ Fin m) ℝ :=
  Ytilde * (regressorMat Xtilde U).pinv

lemma lsFitAB_def {n m T : ℕ} (Xtilde Ytilde : Matrix (Fin n) (Fin T) ℝ)
    (U : Matrix (Fin m) (Fin T) ℝ) :
    lsFitAB Xtilde Ytilde U = Ytilde * (regressorMat Xtilde U).pinv := by rfl

/-- State-matrix block `Â` of the conditional least-squares fit `[Â B̂]`. -/
def lsFitA {n m T : ℕ} (Xtilde Ytilde : Matrix (Fin n) (Fin T) ℝ)
    (U : Matrix (Fin m) (Fin T) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (lsFitAB Xtilde Ytilde U).submatrix id Sum.inl

lemma lsFitA_def {n m T : ℕ} (Xtilde Ytilde : Matrix (Fin n) (Fin T) ℝ)
    (U : Matrix (Fin m) (Fin T) ℝ) :
    lsFitA Xtilde Ytilde U = (lsFitAB Xtilde Ytilde U).submatrix id Sum.inl := by rfl

/-- Input-matrix block `B̂` of the conditional least-squares fit `[Â B̂]`. -/
def lsFitB {n m T : ℕ} (Xtilde Ytilde : Matrix (Fin n) (Fin T) ℝ)
    (U : Matrix (Fin m) (Fin T) ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  (lsFitAB Xtilde Ytilde U).submatrix id Sum.inr

lemma lsFitB_def {n m T : ℕ} (Xtilde Ytilde : Matrix (Fin n) (Fin T) ℝ)
    (U : Matrix (Fin m) (Fin T) ℝ) :
    lsFitB Xtilde Ytilde U = (lsFitAB Xtilde Ytilde U).submatrix id Sum.inr := by rfl

lemma fromCols_lsFitA_lsFitB {n m T : ℕ} (Xtilde Ytilde : Matrix (Fin n) (Fin T) ℝ)
    (U : Matrix (Fin m) (Fin T) ℝ) :
    Matrix.fromCols (lsFitA Xtilde Ytilde U) (lsFitB Xtilde Ytilde U) =
      lsFitAB Xtilde Ytilde U := by
  ext i (j | j) <;> simp [lsFitA_def, lsFitB_def]

/-- Fitted successor block `Ŷ = [Â B̂] Z = Ỹ Z† Z`. -/
def lsFitY {n m T : ℕ} (Xtilde Ytilde : Matrix (Fin n) (Fin T) ℝ)
    (U : Matrix (Fin m) (Fin T) ℝ) : Matrix (Fin n) (Fin T) ℝ :=
  lsFitAB Xtilde Ytilde U * regressorMat Xtilde U

lemma lsFitY_def {n m T : ℕ} (Xtilde Ytilde : Matrix (Fin n) (Fin T) ℝ)
    (U : Matrix (Fin m) (Fin T) ℝ) :
    lsFitY Xtilde Ytilde U = lsFitAB Xtilde Ytilde U * regressorMat Xtilde U := by rfl

lemma lsFitY_eq {n m T : ℕ} (Xtilde Ytilde : Matrix (Fin n) (Fin T) ℝ)
    (U : Matrix (Fin m) (Fin T) ℝ) :
    lsFitY Xtilde Ytilde U =
      lsFitA Xtilde Ytilde U * Xtilde + lsFitB Xtilde Ytilde U * U := by
  rw [lsFitY_def, ← fromCols_lsFitA_lsFitB, regressorMat_def, Matrix.fromCols_mul_fromRows]

/-- Orthogonal projector `P_U = I - U† U` onto `(row U)⊥`. -/
def inputNullProj {m T : ℕ} (U : Matrix (Fin m) (Fin T) ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  1 - U.pinv * U

lemma inputNullProj_def {m T : ℕ} (U : Matrix (Fin m) (Fin T) ℝ) :
    inputNullProj U = 1 - U.pinv * U := by rfl

private lemma l2OpNorm_le_one_of_symm_idempotent {k : Type*} [Fintype k] [DecidableEq k]
    {P : Matrix k k ℝ} (hsym : P.IsSymm) (hidem : P * P = P) : ‖P‖ ≤ 1 := by
  rw [← Matrix.posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one]
  have h1 : (1 - P)ᴴ * (1 - P) = 1 - Pᴴ * P := by
    rw [conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial,
      transpose_sub, transpose_one, hsym.eq, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
      Matrix.mul_one, hidem]
    abel
  exact h1 ▸ Matrix.posSemidef_conjTranspose_mul_self (1 - P)

lemma mul_inputNullProj {m T : ℕ} (U : Matrix (Fin m) (Fin T) ℝ) :
    U * inputNullProj U = 0 := by
  rw [inputNullProj_def, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
    Matrix.mul_pinv_mul_self, sub_self]

lemma isSymm_inputNullProj {m T : ℕ} (U : Matrix (Fin m) (Fin T) ℝ) :
    (inputNullProj U).IsSymm := by
  rw [inputNullProj_def, Matrix.IsSymm, transpose_sub, transpose_one]
  have hH : (U.pinv * U)ᵀ = U.pinv * U := by
    simpa [conjTranspose_eq_transpose_of_trivial] using (Matrix.isHermitian_pinv_mul U).eq
  rw [hH]

lemma inputNullProj_mul_self {m T : ℕ} (U : Matrix (Fin m) (Fin T) ℝ) :
    inputNullProj U * inputNullProj U = inputNullProj U := by
  rw [inputNullProj_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
    ← Matrix.mul_assoc (U.pinv * U) U.pinv U, Matrix.pinv_mul_self_mul_pinv]
  abel

lemma l2OpNorm_inputNullProj_le_one {m T : ℕ} (U : Matrix (Fin m) (Fin T) ℝ) :
    ‖inputNullProj U‖ ≤ 1 :=
  l2OpNorm_le_one_of_symm_idempotent (isSymm_inputNullProj U) (inputNullProj_mul_self U)

/-- Least row singular value `σ_⊥ = σ_min(X̃ (I - U† U))` measuring state-row independence from
the row space of `U`. -/
def sigmaPerp {n m T : ℕ} (Xtilde : Matrix (Fin n) (Fin T) ℝ)
    (U : Matrix (Fin m) (Fin T) ℝ) : ℝ :=
  Matrix.leastSingularValue (Xtilde * inputNullProj U)

lemma sigmaPerp_def {n m T : ℕ} (Xtilde : Matrix (Fin n) (Fin T) ℝ)
    (U : Matrix (Fin m) (Fin T) ℝ) :
    sigmaPerp Xtilde U = Matrix.leastSingularValue (Xtilde * inputNullProj U) := by rfl

lemma sigmaPerp_nonneg {n m T : ℕ} (Xtilde : Matrix (Fin n) (Fin T) ℝ)
    (U : Matrix (Fin m) (Fin T) ℝ) :
    0 ≤ sigmaPerp Xtilde U :=
  Matrix.leastSingularValue_nonneg _

/-- Measured-state enclosure radius `η = (δ_w + (1 + ‖Â‖) δ_v) / (1 - δ_v / σ_⊥)`. -/
def enclosureRadius (δw δv : ℝ) {n m T : ℕ} (Xtilde Ytilde : Matrix (Fin n) (Fin T) ℝ)
    (U : Matrix (Fin m) (Fin T) ℝ) : ℝ :=
  (δw + (1 + ‖lsFitA Xtilde Ytilde U‖) * δv) / (1 - δv / sigmaPerp Xtilde U)

lemma enclosureRadius_def (δw δv : ℝ) {n m T : ℕ} (Xtilde Ytilde : Matrix (Fin n) (Fin T) ℝ)
    (U : Matrix (Fin m) (Fin T) ℝ) :
    enclosureRadius δw δv Xtilde Ytilde U =
      (δw + (1 + ‖lsFitA Xtilde Ytilde U‖) * δv) / (1 - δv / sigmaPerp Xtilde U) := by rfl

lemma enclosureRadius_nonneg {n m T : ℕ} {δw δv : ℝ} (hδw : 0 ≤ δw) (hδv : 0 ≤ δv)
    {Xtilde Ytilde : Matrix (Fin n) (Fin T) ℝ} {U : Matrix (Fin m) (Fin T) ℝ}
    (hδv_lt : δv < sigmaPerp Xtilde U) :
    0 ≤ enclosureRadius δw δv Xtilde Ytilde U := by
  rw [enclosureRadius_def]
  have hσ : 0 < sigmaPerp Xtilde U := lt_of_le_of_lt hδv hδv_lt
  have hden : 0 < 1 - δv / sigmaPerp Xtilde U := by
    rw [sub_pos, div_lt_one hσ]; exact hδv_lt
  have hnum : 0 ≤ δw + (1 + ‖lsFitA Xtilde Ytilde U‖) * δv := by positivity
  exact div_nonneg hnum hden.le

end ConditionalFit

/-! ### 2. Rank Characterization of `sigmaPerp` -/

section RankCharacterization

private lemma rank_fromRows_of_mul_transpose_eq_zero {n m T : ℕ}
    {A : Matrix (Fin n) (Fin T) ℝ} {B : Matrix (Fin m) (Fin T) ℝ} (hAB : A * Bᵀ = 0) :
    (Matrix.fromRows A B).rank = A.rank + B.rank := by
  rw [← Matrix.rank_transpose (Matrix.fromRows A B), transpose_fromRows,
    ← Matrix.rank_transpose A, ← Matrix.rank_transpose B]
  simp only [Matrix.rank]
  have hrange :
      LinearMap.range (Matrix.fromCols Aᵀ Bᵀ).mulVecLin =
        LinearMap.range Aᵀ.mulVecLin ⊔ LinearMap.range Bᵀ.mulVecLin := by
    ext y
    simp only [LinearMap.mem_range, Submodule.mem_sup]
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨Aᵀ *ᵥ (w ∘ Sum.inl), ⟨w ∘ Sum.inl, rfl⟩,
        Bᵀ *ᵥ (w ∘ Sum.inr), ⟨w ∘ Sum.inr, rfl⟩, ?_⟩
      ext t
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    · rintro ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, rfl⟩
      refine ⟨Sum.elim u v, ?_⟩
      ext t
      simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Fintype.sum_sum_type, mul_comm]
  have hinf : LinearMap.range Aᵀ.mulVecLin ⊓ LinearMap.range Bᵀ.mulVecLin = ⊥ := by
    rw [eq_bot_iff]
    rintro z ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    change Aᵀ *ᵥ u = z at hu
    change Bᵀ *ᵥ v = z at hv
    have hzz : z ⬝ᵥ z = 0 := by
      calc z ⬝ᵥ z = (Aᵀ *ᵥ u) ⬝ᵥ (Bᵀ *ᵥ v) := by rw [hu, hv]
        _ = (u ᵥ* A) ⬝ᵥ (Bᵀ *ᵥ v) := by rw [← Matrix.vecMul_transpose, transpose_transpose]
        _ = u ⬝ᵥ (A *ᵥ (Bᵀ *ᵥ v)) := by rw [← Matrix.dotProduct_mulVec]
        _ = u ⬝ᵥ (A * Bᵀ) *ᵥ v := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hAB, Matrix.zero_mulVec, dotProduct_zero]
    rw [Submodule.mem_bot]
    have hnorm0 : l2VecNorm z = 0 := by
      have hsq : l2VecNorm z ^ 2 = 0 := by rw [l2VecNorm_sq_eq_dotProduct, hzz]
      exact eq_zero_of_pow_eq_zero hsq
    exact (l2VecNorm_eq_zero_iff z).mp hnorm0
  rw [hrange]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range Aᵀ.mulVecLin) (LinearMap.range Bᵀ.mulVecLin)
  rw [hinf, finrank_bot, add_zero] at hsum
  exact hsum

lemma rank_regressorMat_eq {n m T : ℕ} (Xtilde : Matrix (Fin n) (Fin T) ℝ)
    (U : Matrix (Fin m) (Fin T) ℝ) :
    (regressorMat Xtilde U).rank = (Xtilde * inputNullProj U).rank + U.rank := by
  let E : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ := fromBlocks 1 (-(Xtilde * U.pinv)) 0 1
  let Einv : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ := fromBlocks 1 (Xtilde * U.pinv) 0 1
  have hEinvE : Einv * E = 1 := by
    dsimp [E, Einv]
    rw [fromBlocks_multiply, ← fromBlocks_one]
    simp
  have hEZ : E * regressorMat Xtilde U = Matrix.fromRows (Xtilde * inputNullProj U) U := by
    have htop : (1 : Matrix (Fin n) (Fin n) ℝ) * Xtilde + (-(Xtilde * U.pinv)) * U =
        Xtilde * inputNullProj U := by
      rw [Matrix.one_mul, Matrix.neg_mul, Matrix.mul_assoc, ← sub_eq_add_neg, inputNullProj_def,
        Matrix.mul_sub, Matrix.mul_one]
    have hbot : (0 : Matrix (Fin m) (Fin n) ℝ) * Xtilde + (1 : Matrix (Fin m) (Fin m) ℝ) * U =
        U := by rw [Matrix.zero_mul, Matrix.one_mul, zero_add]
    ext (i | i) t
    · calc (E * regressorMat Xtilde U) (Sum.inl i) t
          = ((1 : Matrix (Fin n) (Fin n) ℝ) * Xtilde + (-(Xtilde * U.pinv)) * U) i t := by
              simp [E, regressorMat_def, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
        _ = (Xtilde * inputNullProj U) i t := congrFun (congrFun htop i) t
    · calc (E * regressorMat Xtilde U) (Sum.inr i) t
          = ((0 : Matrix (Fin m) (Fin n) ℝ) * Xtilde + (1 : Matrix (Fin m) (Fin m) ℝ) * U) i t := by
              simp [E, regressorMat_def, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
        _ = U i t := congrFun (congrFun hbot i) t
  have hrank_eq :
      (regressorMat Xtilde U).rank = (Matrix.fromRows (Xtilde * inputNullProj U) U).rank := by
    refine le_antisymm ?_ ?_
    · calc (regressorMat Xtilde U).rank
          = (Einv * (E * regressorMat Xtilde U)).rank := by
              rw [← Matrix.mul_assoc, hEinvE, Matrix.one_mul]
        _ ≤ (E * regressorMat Xtilde U).rank := Matrix.rank_mul_le_right _ _
        _ = (Matrix.fromRows (Xtilde * inputNullProj U) U).rank := by rw [hEZ]
    · rw [← hEZ]
      exact Matrix.rank_mul_le_right _ _
  have horth : (Xtilde * inputNullProj U) * Uᵀ = 0 := by
    have h1 : inputNullProj U * Uᵀ = 0 := by
      have h0 : (U * inputNullProj U)ᵀ = 0 := by rw [mul_inputNullProj, transpose_zero]
      rwa [transpose_mul, (isSymm_inputNullProj U).eq] at h0
    rw [Matrix.mul_assoc, h1, Matrix.mul_zero]
  rw [hrank_eq, rank_fromRows_of_mul_transpose_eq_zero horth]

/-- Rank characterization of `σ_⊥ > 0`: for `n ≥ 1`, `σ_⊥ > 0` if and only if
`rank [X̃; U] = n + rank U`. -/
theorem sigmaPerp_pos_iff_rank_eq {n m T : ℕ} [NeZero n]
    (Xtilde : Matrix (Fin n) (Fin T) ℝ) (U : Matrix (Fin m) (Fin T) ℝ) :
    0 < sigmaPerp Xtilde U ↔ (regressorMat Xtilde U).rank = n + U.rank := by
  rw [sigmaPerp_def, Matrix.leastSingularValue_pos_iff_rank_eq_card, Fintype.card_fin,
    rank_regressorMat_eq]
  omega

end RankCharacterization

/-! ### 3. Conditional Measured-State Enclosure (Lemma 4 / Appendix D) -/

section MeasuredEnclosure

private lemma mul_pinv_eq_one_of_leastSingularValue_pos {n T : ℕ} [NeZero n]
    {M : Matrix (Fin n) (Fin T) ℝ} (hM : 0 < Matrix.leastSingularValue M) :
    M * M.pinv = 1 := by
  have hpd : (M * Mᵀ).PosDef := (Matrix.leastSingularValue_pos_iff_posDef_mul_transpose M).mp hM
  have hunit : IsUnit (M * Mᴴ) := by
    rw [conjTranspose_eq_transpose_of_trivial, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact hpd.det_pos.ne'
  have hinj : Function.Injective M.vecMul :=
    (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective M).mp hunit
  rw [Matrix.pinv_eq_of_vecMul_injective hinj, ← Matrix.mul_assoc]
  exact Matrix.mul_nonsing_inv (M * Mᴴ) ((Matrix.isUnit_iff_isUnit_det _).mp hunit)

private lemma l2OpNorm_pinv_mul_le_one {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b]
    (M : Matrix a b ℝ) : ‖M.pinv * M‖ ≤ 1 := by
  refine l2OpNorm_le_one_of_symm_idempotent ?_ ?_
  · simpa [Matrix.IsSymm, conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isHermitian_pinv_mul M).eq
  · rw [← Matrix.mul_assoc (M.pinv * M) M.pinv M, Matrix.pinv_mul_self_mul_pinv]

/-- Measured-state enclosure bound: for every compatible pair `(A', B') ∈ Σ_{δ_w, δ_v}(x̃, U)`
under `0 ≤ δ_v < σ_⊥`, `‖([A' B'] - [Â B̂]) Z‖ ≤ η`. -/
theorem measured_enclosure_norm_le {n m T : ℕ} [NeZero n] {δw δv : ℝ}
    (hδv : 0 ≤ δv)
    {xTilde : Matrix (Fin n) (Fin (T + 1)) ℝ} {U : Matrix (Fin m) (Fin T) ℝ}
    (hδv_lt : δv < sigmaPerp (prevBlock xTilde) U)
    {A' : Matrix (Fin n) (Fin n) ℝ} {B' : Matrix (Fin n) (Fin m) ℝ}
    (hmem : (A', B') ∈ compatibilitySet δw δv xTilde U) :
    ‖(Matrix.fromCols A' B' - lsFitAB (prevBlock xTilde) (nextBlock xTilde) U) *
      regressorMat (prevBlock xTilde) U‖ ≤
        enclosureRadius δw δv (prevBlock xTilde) (nextBlock xTilde) U := by
  set Xtilde := prevBlock xTilde
  set Ytilde := nextBlock xTilde
  set Z := regressorMat Xtilde U
  set ABhat := lsFitAB Xtilde Ytilde U
  set Ahat := lsFitA Xtilde Ytilde U
  set Bhat := lsFitB Xtilde Ytilde U
  set PU := inputNullProj U
  set Δ := Matrix.fromCols A' B' - ABhat
  set σ := sigmaPerp Xtilde U
  have hσ_pos : 0 < σ := lt_of_le_of_lt hδv hδv_lt
  obtain ⟨x', W', V', _, hdyn, hmeas, hW, hV⟩ := mem_compatibilitySet_iff.mp hmem
  let Vm := prevBlock V'
  let Vp := nextBlock V'
  have hVm : ‖Vm‖ ≤ δv := (l2OpNorm_prevBlock_le V').trans hV
  have hVp : ‖Vp‖ ≤ δv := (l2OpNorm_nextBlock_le V').trans hV
  have hprev_eq : prevBlock x' = Xtilde - Vm := by
    have h := congrArg prevBlock hmeas
    rw [prevBlock_add] at h
    exact eq_sub_of_add_eq h.symm
  have hnext_eq : nextBlock x' = Ytilde - Vp := by
    have h := congrArg nextBlock hmeas
    rw [nextBlock_add] at h
    exact eq_sub_of_add_eq h.symm
  have hres : A' * Xtilde + B' * U - Ytilde = A' * Vm - W' - Vp := by
    rw [hnext_eq, hprev_eq, Matrix.mul_sub] at hdyn
    have h1 : Ytilde - Vp = A' * Xtilde - A' * Vm + B' * U + W' := hdyn
    calc A' * Xtilde + B' * U - Ytilde
        = (A' * Xtilde - A' * Vm + B' * U + W') - Ytilde + A' * Vm - W' := by abel
      _ = (Ytilde - Vp) - Ytilde + A' * Vm - W' := by rw [← h1]
      _ = A' * Vm - W' - Vp := by abel
  have hΔZ_eq : Δ * Z = (A' * Vm - W' - Vp) * (Z.pinv * Z) := by
    have h1 : Matrix.fromCols A' B' * Z = (A' * Xtilde + B' * U) * (Z.pinv * Z) := by
      calc Matrix.fromCols A' B' * Z
          = Matrix.fromCols A' B' * (Z * Z.pinv * Z) := by rw [Matrix.mul_pinv_mul_self]
        _ = (Matrix.fromCols A' B' * Z) * (Z.pinv * Z) := by simp only [Matrix.mul_assoc]
        _ = (A' * Xtilde + B' * U) * (Z.pinv * Z) := by
            rw [show Z = Matrix.fromRows Xtilde U from rfl, Matrix.fromCols_mul_fromRows]
    have h2 : ABhat * Z = Ytilde * (Z.pinv * Z) := by
      rw [show ABhat = Ytilde * Z.pinv from rfl, Matrix.mul_assoc]
    rw [show Δ * Z = Matrix.fromCols A' B' * Z - ABhat * Z from Matrix.sub_mul _ _ _,
      h1, h2, ← Matrix.sub_mul, hres]
  have hΔZ_expand : Δ * Z = (A' - Ahat) * Xtilde + (B' - Bhat) * U := by
    have hΔ_cols : Δ = Matrix.fromCols (A' - Ahat) (B' - Bhat) := by
      dsimp [Δ, ABhat, Ahat, Bhat]
      rw [← fromCols_lsFitA_lsFitB Xtilde Ytilde U]
      ext i (j | j) <;> simp
    rw [hΔ_cols, show Z = Matrix.fromRows Xtilde U from rfl, Matrix.fromCols_mul_fromRows]
  have hA_sub : A' - Ahat = Δ * Z * PU * (Xtilde * PU).pinv := by
    have hpinv : (Xtilde * PU) * (Xtilde * PU).pinv = 1 :=
      mul_pinv_eq_one_of_leastSingularValue_pos hσ_pos
    symm
    calc Δ * Z * PU * (Xtilde * PU).pinv
        = ((A' - Ahat) * Xtilde + (B' - Bhat) * U) * PU * (Xtilde * PU).pinv := by
            rw [hΔZ_expand]
      _ = ((A' - Ahat) * (Xtilde * PU) + (B' - Bhat) * (U * PU)) * (Xtilde * PU).pinv := by
            rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = (A' - Ahat) * ((Xtilde * PU) * (Xtilde * PU).pinv) := by
            rw [mul_inputNullProj U, Matrix.mul_zero, add_zero, Matrix.mul_assoc]
      _ = A' - Ahat := by rw [hpinv, Matrix.mul_one]
  have hA_sub_norm : ‖A' - Ahat‖ ≤ ‖Δ * Z‖ / σ := by
    have hpinv_le : ‖(Xtilde * PU).pinv‖ ≤ σ⁻¹ :=
      Matrix.l2OpNorm_pinv_le_inv_leastSingularValue hσ_pos
    have hPU_le : ‖PU‖ ≤ 1 := l2OpNorm_inputNullProj_le_one U
    rw [hA_sub, div_eq_mul_inv]
    calc ‖Δ * Z * PU * (Xtilde * PU).pinv‖
        ≤ ‖Δ * Z * PU‖ * ‖(Xtilde * PU).pinv‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Δ * Z‖ * ‖PU‖) * σ⁻¹ :=
          mul_le_mul (Matrix.l2_opNorm_mul _ _) hpinv_le (norm_nonneg _) (by positivity)
      _ ≤ (‖Δ * Z‖ * 1) * σ⁻¹ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hPU_le (norm_nonneg _)) (inv_nonneg.mpr hσ_pos.le)
      _ = ‖Δ * Z‖ * σ⁻¹ := by rw [mul_one]
  have hA'_norm : ‖A'‖ ≤ ‖Ahat‖ + ‖Δ * Z‖ / σ := by
    have htri : ‖A'‖ ≤ ‖Ahat‖ + ‖A' - Ahat‖ := by
      simpa only [add_sub_cancel] using norm_add_le Ahat (A' - Ahat)
    linarith
  have hΔZ_le : ‖Δ * Z‖ ≤ δw + (1 + ‖Ahat‖) * δv + (δv / σ) * ‖Δ * Z‖ := by
    have hproj : ‖Z.pinv * Z‖ ≤ 1 := l2OpNorm_pinv_mul_le_one Z
    have h1 : ‖Δ * Z‖ ≤ ‖A' * Vm - W' - Vp‖ := by
      rw [hΔZ_eq]
      exact (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) hproj)
    have h2 : ‖A' * Vm - W' - Vp‖ ≤ ‖A' * Vm‖ + ‖W'‖ + ‖Vp‖ := by
      have ha := norm_sub_le (A' * Vm - W') Vp
      have hb := norm_sub_le (A' * Vm) W'
      linarith
    have h3 : ‖A' * Vm‖ ≤ (‖Ahat‖ + ‖Δ * Z‖ / σ) * δv := by
      calc ‖A' * Vm‖ ≤ ‖A'‖ * ‖Vm‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖Ahat‖ + ‖Δ * Z‖ / σ) * δv :=
            mul_le_mul hA'_norm hVm (norm_nonneg _) (by positivity)
    have hmul_eq : (‖Ahat‖ + ‖Δ * Z‖ / σ) * δv = ‖Ahat‖ * δv + (δv / σ) * ‖Δ * Z‖ := by ring
    linarith
  have hden : 0 < 1 - δv / σ := by rw [sub_pos, div_lt_one hσ_pos]; exact hδv_lt
  rw [enclosureRadius_def, le_div_iff₀ hden]
  nlinarith

/-- Containment of the measured compatibility set in the enclosing algebraic compatibility set
`Σ_η(X̃, Ŷ, U)`. -/
theorem compatibilitySet_subset_algCompatibilitySet_enclosure {n m T : ℕ} [NeZero n]
    {δw δv : ℝ} (hδv : 0 ≤ δv)
    {xTilde : Matrix (Fin n) (Fin (T + 1)) ℝ} {U : Matrix (Fin m) (Fin T) ℝ}
    (hδv_lt : δv < sigmaPerp (prevBlock xTilde) U) :
    compatibilitySet δw δv xTilde U ⊆
      algCompatibilitySet
        (enclosureRadius δw δv (prevBlock xTilde) (nextBlock xTilde) U)
        (prevBlock xTilde)
        (lsFitY (prevBlock xTilde) (nextBlock xTilde) U) U := by
  rintro ⟨A', B'⟩ hmem
  rw [mem_algCompatibilitySet_iff]
  have hneg :
      lsFitY (prevBlock xTilde) (nextBlock xTilde) U - A' * prevBlock xTilde - B' * U =
        -((Matrix.fromCols A' B' - lsFitAB (prevBlock xTilde) (nextBlock xTilde) U) *
          regressorMat (prevBlock xTilde) U) := by
    rw [lsFitY_def, Matrix.sub_mul, regressorMat_def, Matrix.fromCols_mul_fromRows]
    abel
  rw [hneg, norm_neg]
  exact measured_enclosure_norm_le hδv hδv_lt hmem

/-- Exact certifiability test for the enclosing algebraic set `Σ_η(X̃, Ŷ, U)`. -/
theorem isCertifiable_enclosure_iff {n m T : ℕ} [NeZero n] {δw δv : ℝ}
    (hδw : 0 ≤ δw) (hδv : 0 ≤ δv)
    {Xtilde Ytilde : Matrix (Fin n) (Fin T) ℝ} {U : Matrix (Fin m) (Fin T) ℝ}
    (hδv_lt : δv < sigmaPerp Xtilde U) :
    IsCertifiable (algCompatibilitySet (enclosureRadius δw δv Xtilde Ytilde U)
      Xtilde (lsFitY Xtilde Ytilde U) U) ↔
        enclosureRadius δw δv Xtilde Ytilde U < recordMargin Xtilde (lsFitY Xtilde Ytilde U) :=
  isCertifiable_algCompatibilitySet_iff_lt_recordMargin_of_exactFit
    (enclosureRadius_nonneg hδw hδv hδv_lt) (lsFitY_eq Xtilde Ytilde U)

/-- Explicit certificate for the measured compatibility set `Σ_{δ_w, δ_v}(x̃, U)` whenever
`η < r_{\mathrm{rec}}(X̃, Ŷ)`. -/
theorem measured_certificate_of_enclosure_lt_recordMargin {n m T : ℕ} [NeZero n]
    {δw δv : ℝ} (hδw : 0 ≤ δw) (hδv : 0 ≤ δv)
    {xTilde : Matrix (Fin n) (Fin (T + 1)) ℝ} {U : Matrix (Fin m) (Fin T) ℝ}
    (hδv_lt : δv < sigmaPerp (prevBlock xTilde) U)
    (hη_lt : enclosureRadius δw δv (prevBlock xTilde) (nextBlock xTilde) U <
      recordMargin (prevBlock xTilde) (lsFitY (prevBlock xTilde) (nextBlock xTilde) U)) :
    let Xtilde := prevBlock xTilde
    let Yhat := lsFitY (prevBlock xTilde) (nextBlock xTilde) U
    let η := enclosureRadius δw δv (prevBlock xTilde) (nextBlock xTilde) U
    IsCertificate (compatibilitySet δw δv xTilde U)
      (exactRecordCertificate Xtilde Yhat U η).1
      (exactRecordCertificate Xtilde Yhat U η).2 := by
  dsimp only
  have hcert := exactRecordCertificate_isCertificate
    (prevBlock xTilde) (lsFitY (prevBlock xTilde) (nextBlock xTilde) U) U
    (enclosureRadius_nonneg hδw hδv hδv_lt) hη_lt
  exact hcert.mono_subset (compatibilitySet_subset_algCompatibilitySet_enclosure hδv hδv_lt)

/-- Combined conditional measured-state enclosure result: enclosure bound, containment in
`Σ_η(X̃, Ŷ, U)`, exact certifiability test `η < r_{\mathrm{rec}}(X̃, Ŷ)` for the enclosing set, and
explicit certificate for `Σ_{δ_w, δ_v}(x̃, U)` when the test holds and the set is nonempty. -/
theorem lemma_measured {n m T : ℕ} [NeZero n] {δw δv : ℝ}
    (hδw : 0 ≤ δw) (hδv : 0 ≤ δv)
    {xTilde : Matrix (Fin n) (Fin (T + 1)) ℝ} {U : Matrix (Fin m) (Fin T) ℝ}
    (hne : (compatibilitySet δw δv xTilde U).Nonempty)
    (hδv_lt : δv < sigmaPerp (prevBlock xTilde) U) :
    let Xtilde := prevBlock xTilde
    let Ytilde := nextBlock xTilde
    let Yhat := lsFitY Xtilde Ytilde U
    let η := enclosureRadius δw δv Xtilde Ytilde U
    (∀ p ∈ compatibilitySet δw δv xTilde U,
      ‖(Matrix.fromCols p.1 p.2 - lsFitAB Xtilde Ytilde U) * regressorMat Xtilde U‖ ≤ η) ∧
    compatibilitySet δw δv xTilde U ⊆ algCompatibilitySet η Xtilde Yhat U ∧
    (IsCertifiable (algCompatibilitySet η Xtilde Yhat U) ↔ η < recordMargin Xtilde Yhat) ∧
    (η < recordMargin Xtilde Yhat →
      IsCertificate (compatibilitySet δw δv xTilde U)
        (exactRecordCertificate Xtilde Yhat U η).1
        (exactRecordCertificate Xtilde Yhat U η).2 ∧
      IsCertifiable (compatibilitySet δw δv xTilde U)) := by
  dsimp only
  refine ⟨fun ⟨A', B'⟩ hmem ↦ measured_enclosure_norm_le hδv hδv_lt hmem,
    compatibilitySet_subset_algCompatibilitySet_enclosure hδv hδv_lt,
    isCertifiable_enclosure_iff hδw hδv hδv_lt, fun hη ↦ ?_⟩
  have hcert := measured_certificate_of_enclosure_lt_recordMargin hδw hδv hδv_lt hη
  exact ⟨hcert, isCertifiable_iff.mpr ⟨hne, _, _, hcert⟩⟩

end MeasuredEnclosure

/-! ### 4. Data-Normalization Coordinate Pullback and Data-Only Certificates -/

section DataNormalization

private lemma prevBlock_mul_left {n T : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin (T + 1)) ℝ) :
    prevBlock (M * X) = M * prevBlock X := by
  ext i t
  simp [prevBlock_apply, Matrix.mul_apply]

private lemma nextBlock_mul_left {n T : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin (T + 1)) ℝ) :
    nextBlock (M * X) = M * nextBlock X := by
  ext i t
  simp [nextBlock_apply, Matrix.mul_apply]

private lemma isUnit_inv_of_isUnit {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsUnit S) :
    IsUnit S⁻¹ := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_nonsing_inv]
  exact ((Matrix.isUnit_iff_isUnit_det S).mp hS).ringInverse

private lemma posDef_cong_of_isUnit {n : ℕ} {M S : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hS : IsUnit S) : (Sᵀ * M * S).PosDef := by
  have hherm : (Sᵀ * M * S).IsHermitian := by
    have hMT : Mᵀ = M := by simpa [conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.eq
    change (Sᵀ * M * S)ᴴ = Sᵀ * M * S
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul, transpose_transpose,
      hMT, Matrix.mul_assoc]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun x hx ↦ ?_
  have hSx : S *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
    have h1 : S⁻¹ *ᵥ (S *ᵥ x) = x := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det S).mp hS),
        Matrix.one_mulVec]
    simpa [h0] using h1.symm
  have hdot : x ⬝ᵥ (Sᵀ * M * S) *ᵥ x = (S *ᵥ x) ⬝ᵥ M *ᵥ (S *ᵥ x) := by
    simp only [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simpa only [star_trivial, hdot] using hM.dotProduct_mulVec_pos hSx

private lemma lyap_pullback_posDef {n m : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsUnit S)
    {A' : Matrix (Fin n) (Fin n) ℝ} {B' : Matrix (Fin n) (Fin m) ℝ}
    {K_c : Matrix (Fin m) (Fin n) ℝ} {P_c : Matrix (Fin n) (Fin n) ℝ}
    (hlyap : (P_c - (S⁻¹ * A' * S + S⁻¹ * B' * K_c)ᵀ * P_c *
      (S⁻¹ * A' * S + S⁻¹ * B' * K_c)).PosDef) :
    ((S⁻¹)ᵀ * P_c * S⁻¹ - (A' + B' * (K_c * S⁻¹))ᵀ * ((S⁻¹)ᵀ * P_c * S⁻¹) *
      (A' + B' * (K_c * S⁻¹))).PosDef := by
  have hSSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS)
  have hcl : (S⁻¹ * A' * S + S⁻¹ * B' * K_c) * S⁻¹ = S⁻¹ * (A' + B' * (K_c * S⁻¹)) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc (S⁻¹ * A') S S⁻¹, hSSinv, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  have heq : (S⁻¹)ᵀ * (P_c - (S⁻¹ * A' * S + S⁻¹ * B' * K_c)ᵀ * P_c *
        (S⁻¹ * A' * S + S⁻¹ * B' * K_c)) * S⁻¹ =
      (S⁻¹)ᵀ * P_c * S⁻¹ - (A' + B' * (K_c * S⁻¹))ᵀ * ((S⁻¹)ᵀ * P_c * S⁻¹) *
        (A' + B' * (K_c * S⁻¹)) := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    calc (S⁻¹)ᵀ * ((S⁻¹ * A' * S + S⁻¹ * B' * K_c)ᵀ * P_c *
            (S⁻¹ * A' * S + S⁻¹ * B' * K_c)) * S⁻¹
        = ((S⁻¹ * A' * S + S⁻¹ * B' * K_c) * S⁻¹)ᵀ * P_c *
            ((S⁻¹ * A' * S + S⁻¹ * B' * K_c) * S⁻¹) := by
            rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (S⁻¹ * (A' + B' * (K_c * S⁻¹)))ᵀ * P_c * (S⁻¹ * (A' + B' * (K_c * S⁻¹))) := by
            rw [hcl]
      _ = (A' + B' * (K_c * S⁻¹))ᵀ * ((S⁻¹)ᵀ * P_c * S⁻¹) * (A' + B' * (K_c * S⁻¹)) := by
            rw [transpose_mul]; simp only [Matrix.mul_assoc]
  exact heq ▸ posDef_cong_of_isUnit hlyap (isUnit_inv_of_isUnit hS)

/-- State coordinate change `x_c = S⁻¹ x` maps `Σ_{δ_w, δ_v}(x̃, U)` into
`Σ_{‖S⁻¹‖ δ_w, ‖S⁻¹‖ δ_v}(S⁻¹ x̃, U)`. -/
theorem mem_compatibilitySet_coordTransform {n m T : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsUnit S) {δw δv : ℝ}
    {xTilde : Matrix (Fin n) (Fin (T + 1)) ℝ} {U : Matrix (Fin m) (Fin T) ℝ}
    {A' : Matrix (Fin n) (Fin n) ℝ} {B' : Matrix (Fin n) (Fin m) ℝ}
    (hmem : (A', B') ∈ compatibilitySet δw δv xTilde U) :
    (S⁻¹ * A' * S, S⁻¹ * B') ∈
      compatibilitySet (‖S⁻¹‖ * δw) (‖S⁻¹‖ * δv) (S⁻¹ * xTilde) U := by
  have hSSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS)
  obtain ⟨x', W', V', hx0, hdyn, hmeas, hW, hV⟩ := mem_compatibilitySet_iff.mp hmem
  refine mem_compatibilitySet_iff.mpr ⟨S⁻¹ * x', S⁻¹ * W', S⁻¹ * V', ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simp [Matrix.mul_apply, hx0]
  · rw [nextBlock_mul_left, prevBlock_mul_left, hdyn, Matrix.mul_add, Matrix.mul_add,
      ← Matrix.mul_assoc (S⁻¹ * A' * S), Matrix.mul_assoc (S⁻¹ * A') S S⁻¹, hSSinv,
      Matrix.mul_one, Matrix.mul_assoc S⁻¹ A', Matrix.mul_assoc S⁻¹ B']
  · rw [hmeas, Matrix.mul_add]
  · exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left hW (norm_nonneg _))
  · exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left hV (norm_nonneg _))

/-- Pullback of a certificate `(K_c, P_c)` from normalized coordinates `x_c = S⁻¹ x` to
physical coordinates: `(K_c S⁻¹, (S⁻¹)ᵀ P_c S⁻¹)` certifies `Σ_{δ_w, δ_v}(x̃, U)`. -/
theorem isCertificate_pullback {n m T : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsUnit S) {δw δv : ℝ}
    {xTilde : Matrix (Fin n) (Fin (T + 1)) ℝ} {U : Matrix (Fin m) (Fin T) ℝ}
    {K_c : Matrix (Fin m) (Fin n) ℝ} {P_c : Matrix (Fin n) (Fin n) ℝ}
    (hcert : IsCertificate
      (compatibilitySet (‖S⁻¹‖ * δw) (‖S⁻¹‖ * δv) (S⁻¹ * xTilde) U) K_c P_c) :
    IsCertificate (compatibilitySet δw δv xTilde U) (K_c * S⁻¹) ((S⁻¹)ᵀ * P_c * S⁻¹) := by
  rw [isCertificate_iff] at hcert ⊢
  refine ⟨posDef_cong_of_isUnit hcert.1 (isUnit_inv_of_isUnit hS), fun ⟨A', B'⟩ hmem ↦ ?_⟩
  exact lyap_pullback_posDef hS
    (hcert.2 (S⁻¹ * A' * S, S⁻¹ * B') (mem_compatibilitySet_coordTransform hS hmem))

/-- Algebraic compatibility set coordinate transformation under `x_c = S⁻¹ x`. -/
theorem mem_algCompatibilitySet_coordTransform {n m T : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsUnit S) {δw : ℝ}
    {X Y : Matrix (Fin n) (Fin T) ℝ} {U : Matrix (Fin m) (Fin T) ℝ}
    {A' : Matrix (Fin n) (Fin n) ℝ} {B' : Matrix (Fin n) (Fin m) ℝ}
    (hmem : (A', B') ∈ algCompatibilitySet δw X Y U) :
    (S⁻¹ * A' * S, S⁻¹ * B') ∈
      algCompatibilitySet (‖S⁻¹‖ * δw) (S⁻¹ * X) (S⁻¹ * Y) U := by
  have hSSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS)
  rw [mem_algCompatibilitySet_iff] at hmem ⊢
  have heq : S⁻¹ * Y - S⁻¹ * A' * S * (S⁻¹ * X) - S⁻¹ * B' * U =
      S⁻¹ * (Y - A' * X - B' * U) := by
    rw [Matrix.mul_sub, Matrix.mul_sub, ← Matrix.mul_assoc (S⁻¹ * A' * S),
      Matrix.mul_assoc (S⁻¹ * A') S S⁻¹, hSSinv, Matrix.mul_one,
      Matrix.mul_assoc S⁻¹ A', Matrix.mul_assoc S⁻¹ B']
  rw [heq]
  exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left hmem (norm_nonneg _))

/-- Pullback of an algebraic compatibility set certificate `(K_c, P_c)` from normalized
coordinates `x_c = S⁻¹ x` to physical coordinates. -/
theorem isCertificate_alg_pullback {n m T : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsUnit S) {δw : ℝ}
    {X Y : Matrix (Fin n) (Fin T) ℝ} {U : Matrix (Fin m) (Fin T) ℝ}
    {K_c : Matrix (Fin m) (Fin n) ℝ} {P_c : Matrix (Fin n) (Fin n) ℝ}
    (hcert : IsCertificate (algCompatibilitySet (‖S⁻¹‖ * δw) (S⁻¹ * X) (S⁻¹ * Y) U) K_c P_c) :
    IsCertificate (algCompatibilitySet δw X Y U) (K_c * S⁻¹) ((S⁻¹)ᵀ * P_c * S⁻¹) := by
  rw [isCertificate_iff] at hcert ⊢
  refine ⟨posDef_cong_of_isUnit hcert.1 (isUnit_inv_of_isUnit hS), fun ⟨A', B'⟩ hmem ↦ ?_⟩
  exact lyap_pullback_posDef hS
    (hcert.2 (S⁻¹ * A' * S, S⁻¹ * B') (mem_algCompatibilitySet_coordTransform hS hmem))

private lemma orthogonal_transpose_mul {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q * Qᵀ = 1) : Qᵀ * Q = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hQ

private lemma l2OpNorm_orthogonal_mul_left {n : ℕ} {k : Type*} [Fintype k] [DecidableEq k]
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q * Qᵀ = 1) (M : Matrix (Fin n) k ℝ) :
    ‖Qᵀ * M‖ = ‖M‖ := by
  have hQTQ : Qᵀ * Q = 1 := orthogonal_transpose_mul hQ
  have hQ_le : ‖Q‖ ≤ 1 := by
    rw [← Matrix.posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one,
      conjTranspose_eq_transpose_of_trivial, hQTQ, sub_self]
    exact Matrix.PosSemidef.zero
  have hQT_le : ‖Qᵀ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_transpose]
  refine le_antisymm ?_ ?_
  · exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hQT_le)
  · calc ‖M‖ = ‖Q * (Qᵀ * M)‖ := by rw [← Matrix.mul_assoc, hQ, Matrix.one_mul]
      _ ≤ ‖Q‖ * ‖Qᵀ * M‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖Qᵀ * M‖ := mul_le_of_le_one_left (norm_nonneg _) hQ_le

private lemma isRecordMarginFeasible_orthogonal {n T : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q * Qᵀ = 1)
    {X Y : Matrix (Fin n) (Fin T) ℝ} {H : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hfeas : IsRecordMarginFeasible X Y H t) :
    IsRecordMarginFeasible (Qᵀ * X) (Qᵀ * Y) (Qᵀ * H * Q) t := by
  have hQTQ : Qᵀ * Q = 1 := orthogonal_transpose_mul hQ
  rw [isRecordMarginFeasible_iff] at hfeas ⊢
  refine ⟨?_, ?_⟩
  · simpa only [conjTranspose_eq_transpose_of_trivial] using
      hfeas.1.conjTranspose_mul_mul_same Q
  · let D : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := fromBlocks Q 0 0 Q
    have hblk : recordMarginBlock (Qᵀ * X) (Qᵀ * Y) (Qᵀ * H * Q) t =
        Dᴴ * recordMarginBlock X Y H t * D := by
      dsimp [D]
      rw [recordMarginBlock_def, recordMarginBlock_def, conjTranspose_eq_transpose_of_trivial,
        fromBlocks_transpose, transpose_zero, fromBlocks_multiply, fromBlocks_multiply,
        fromBlocks_inj]
      simp [transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
        hQTQ, Matrix.mul_assoc]
    rw [hblk]
    exact hfeas.2.conjTranspose_mul_mul_same D

private lemma recordMargin_orthogonal_left {n T : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q * Qᵀ = 1)
    (X Y : Matrix (Fin n) (Fin T) ℝ) :
    recordMargin (Qᵀ * X) (Qᵀ * Y) = recordMargin X Y := by
  have hQTQ : Qᵀ * Q = 1 := orthogonal_transpose_mul hQ
  have hQ' : Qᵀ * (Qᵀ)ᵀ = 1 := by rwa [transpose_transpose]
  rw [recordMargin_def, recordMargin_def, recordMarginSq_def, recordMarginSq_def]
  congr 2
  ext t
  constructor
  · rintro ⟨H, hH⟩
    refine ⟨Q * H * Qᵀ, ?_⟩
    simpa only [transpose_transpose, ← Matrix.mul_assoc, hQ, Matrix.one_mul] using
      isRecordMarginFeasible_orthogonal hQ' hH
  · rintro ⟨H, hH⟩
    exact ⟨Qᵀ * H * Q, isRecordMarginFeasible_orthogonal hQ hH⟩

private lemma leastSingularValue_orthogonal_left {n T : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q * Qᵀ = 1) (M : Matrix (Fin n) (Fin T) ℝ) :
    Matrix.leastSingularValue (Qᵀ * M) = Matrix.leastSingularValue M := by
  have hQTQ : Qᵀ * Q = 1 := orthogonal_transpose_mul hQ
  by_cases hn : n = 0
  · subst hn
    rw [Matrix.leastSingularValue_of_isEmpty, Matrix.leastSingularValue_of_isEmpty]
  · have : NeZero n := ⟨hn⟩
    have hnorm_Q (R : Matrix (Fin n) (Fin n) ℝ) (hRT : Rᵀ * R = 1) (q : Fin n → ℝ) :
        ‖WithLp.toLp 2 (R *ᵥ q)‖ = ‖WithLp.toLp 2 q‖ := by
      have hsq : l2VecNorm (R *ᵥ q) ^ 2 = l2VecNorm q ^ 2 := by
        rw [l2VecNorm_sq_eq_dotProduct, l2VecNorm_sq_eq_dotProduct]
        calc (R *ᵥ q) ⬝ᵥ (R *ᵥ q)
            = (q ᵥ* Rᵀ) ⬝ᵥ (R *ᵥ q) := by rw [Matrix.vecMul_transpose]
          _ = q ⬝ᵥ Rᵀ *ᵥ (R *ᵥ q) := by rw [← Matrix.dotProduct_mulVec]
          _ = q ⬝ᵥ (Rᵀ * R) *ᵥ q := by rw [Matrix.mulVec_mulVec]
          _ = q ⬝ᵥ q := by rw [hRT, Matrix.one_mulVec]
      have h := (sq_eq_sq₀ (l2VecNorm_nonneg _) (l2VecNorm_nonneg _)).mp hsq
      simpa only [l2VecNorm_def] using h
    have hle : ∀ (R : Matrix (Fin n) (Fin n) ℝ) (N : Matrix (Fin n) (Fin T) ℝ),
        Rᵀ * R = 1 → Matrix.leastSingularValue N ≤ Matrix.leastSingularValue (Rᵀ * N) := by
      intro R N hRT
      rw [Matrix.le_leastSingularValue_iff_forall_mul_norm_le]
      intro q
      rw [transpose_mul, transpose_transpose, ← Matrix.mulVec_mulVec, ← hnorm_Q R hRT q]
      exact Matrix.leastSingularValue_mul_norm_le_norm_transpose_mulVec N (R *ᵥ q)
    refine le_antisymm ?_ (hle Q M hQTQ)
    have hback := hle Qᵀ (Qᵀ * M) (by simpa [transpose_transpose] using hQ)
    simpa only [transpose_transpose, ← Matrix.mul_assoc, hQ, Matrix.one_mul] using hback

private lemma pinv_fromBlocks_orthogonal_left {n m T : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q * Qᵀ = 1)
    (Z : Matrix (Fin n ⊕ Fin m) (Fin T) ℝ) :
    (fromBlocks Qᵀ 0 0 (1 : Matrix (Fin m) (Fin m) ℝ) * Z).pinv =
      Z.pinv * fromBlocks Q 0 0 (1 : Matrix (Fin m) (Fin m) ℝ) := by
  let D : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ := fromBlocks Qᵀ 0 0 1
  have hDT : Dᵀ = fromBlocks Q 0 0 1 := by simp [D, fromBlocks_transpose]
  have hDTD : Dᵀ * D = 1 := by
    rw [hDT]; dsimp [D]; rw [fromBlocks_multiply, ← fromBlocks_one]; simp [hQ]
  rw [← hDT]
  symm
  refine Matrix.IsMoorePenroseInverse.eq_pinv ?_
  rw [Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (D * Z) * (Z.pinv * Dᵀ) * (D * Z)
        = D * (Z * Z.pinv * ((Dᵀ * D) * Z)) := by simp only [Matrix.mul_assoc]
      _ = D * Z := by rw [hDTD, Matrix.one_mul, Matrix.mul_pinv_mul_self]
  · calc (Z.pinv * Dᵀ) * (D * Z) * (Z.pinv * Dᵀ)
        = Z.pinv * ((Dᵀ * D) * Z) * Z.pinv * Dᵀ := by simp only [Matrix.mul_assoc]
      _ = Z.pinv * Dᵀ := by rw [hDTD, Matrix.one_mul, Matrix.pinv_mul_self_mul_pinv]
  · have hH : (Z * Z.pinv)ᵀ = Z * Z.pinv := by
      simpa [conjTranspose_eq_transpose_of_trivial] using (Matrix.isHermitian_mul_pinv Z).eq
    change (D * Z * (Z.pinv * Dᵀ))ᴴ = D * Z * (Z.pinv * Dᵀ)
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul, transpose_mul,
      transpose_transpose]
    calc D * Z.pinvᵀ * (Zᵀ * Dᵀ)
        = D * (Z.pinvᵀ * Zᵀ) * Dᵀ := by simp only [Matrix.mul_assoc]
      _ = D * (Z * Z.pinv)ᵀ * Dᵀ := by rw [transpose_mul]
      _ = D * (Z * Z.pinv) * Dᵀ := by rw [hH]
      _ = D * Z * (Z.pinv * Dᵀ) := by simp only [Matrix.mul_assoc]
  · have heq : (Z.pinv * Dᵀ) * (D * Z) = Z.pinv * Z := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Dᵀ D Z, hDTD, Matrix.one_mul]
    rw [heq]
    exact Matrix.isHermitian_pinv_mul Z

private lemma lsFit_orthogonal_left {n m T : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q * Qᵀ = 1)
    (X Y : Matrix (Fin n) (Fin T) ℝ) (U : Matrix (Fin m) (Fin T) ℝ) :
    ‖lsFitA (Qᵀ * X) (Qᵀ * Y) U‖ = ‖lsFitA X Y U‖ ∧
    lsFitY (Qᵀ * X) (Qᵀ * Y) U = Qᵀ * lsFitY X Y U ∧
    sigmaPerp (Qᵀ * X) U = sigmaPerp X U := by
  let D : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ := fromBlocks Qᵀ 0 0 1
  have hZ : regressorMat (Qᵀ * X) U = D * regressorMat X U := by
    rw [regressorMat_def, regressorMat_def]
    ext (i | i) t <;> simp [D, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hAB : lsFitAB (Qᵀ * X) (Qᵀ * Y) U =
      Qᵀ * lsFitAB X Y U * fromBlocks Q 0 0 (1 : Matrix (Fin m) (Fin m) ℝ) := by
    rw [lsFitAB_def, lsFitAB_def, hZ, pinv_fromBlocks_orthogonal_left hQ]
    simp only [Matrix.mul_assoc]
  have hA : lsFitA (Qᵀ * X) (Qᵀ * Y) U = Qᵀ * lsFitA X Y U * Q := by
    ext i j
    rw [lsFitA_def, Matrix.submatrix_apply, id_eq, hAB]
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₂₁,
      Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, lsFitA_def,
      Matrix.submatrix_apply, id_eq]
  have hA_norm : ‖lsFitA (Qᵀ * X) (Qᵀ * Y) U‖ = ‖lsFitA X Y U‖ := by
    rw [hA, Matrix.mul_assoc Qᵀ, l2OpNorm_orthogonal_mul_left hQ, ← Matrix.l2_opNorm_transpose,
      transpose_mul, l2OpNorm_orthogonal_mul_left hQ, Matrix.l2_opNorm_transpose]
  have hY : lsFitY (Qᵀ * X) (Qᵀ * Y) U = Qᵀ * lsFitY X Y U := by
    have hmul : fromBlocks Q 0 0 (1 : Matrix (Fin m) (Fin m) ℝ) * D = 1 := by
      dsimp [D]; rw [fromBlocks_multiply, ← fromBlocks_one]; simp [hQ]
    rw [lsFitY_def, lsFitY_def, hAB, hZ, Matrix.mul_assoc (Qᵀ * lsFitAB X Y U),
      ← Matrix.mul_assoc (fromBlocks Q 0 0 1) D, hmul, Matrix.one_mul, Matrix.mul_assoc]
  have hσ : sigmaPerp (Qᵀ * X) U = sigmaPerp X U := by
    rw [sigmaPerp_def, sigmaPerp_def, Matrix.mul_assoc]
    exact leastSingularValue_orthogonal_left hQ (X * inputNullProj U)
  exact ⟨hA_norm, hY, hσ⟩

/-- Data-only Cholesky-like factor `S` with `S * Sᵀ = X * Xᵀ` when `X * Xᵀ ≻ 0`, returning
`none` if `X * Xᵀ` is not positive definite. -/
def dataNormFactor {n T : ℕ} (X : Matrix (Fin n) (Fin T) ℝ) :
    Option (Matrix (Fin n) (Fin n) ℝ) :=
  let _ := Classical.dec (X * Xᵀ).PosDef
  if h : (X * Xᵀ).PosDef then
    some h.posSemidef.exists_isLowerTriangular_mul_transpose_self.choose
  else
    none

lemma dataNormFactor_def {n T : ℕ} (X : Matrix (Fin n) (Fin T) ℝ) :
    dataNormFactor X =
      let _ := Classical.dec (X * Xᵀ).PosDef
      if h : (X * Xᵀ).PosDef then
        some h.posSemidef.exists_isLowerTriangular_mul_transpose_self.choose
      else
        none := by rfl

lemma dataNormFactor_spec {n T : ℕ} {X : Matrix (Fin n) (Fin T) ℝ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : dataNormFactor X = some S) :
    IsUnit S ∧ S * Sᵀ = X * Xᵀ := by
  rw [dataNormFactor_def] at hS
  dsimp only at hS
  split_ifs at hS with hpd
  cases hS
  have hspec := hpd.posSemidef.exists_isLowerTriangular_mul_transpose_self.choose_spec
  have hmul :
      hpd.posSemidef.exists_isLowerTriangular_mul_transpose_self.choose *
        hpd.posSemidef.exists_isLowerTriangular_mul_transpose_self.chooseᵀ = X * Xᵀ :=
    hspec.2.2.symm
  have hunit : IsUnit hpd.posSemidef.exists_isLowerTriangular_mul_transpose_self.choose := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hdet
    have hdet0 : (X * Xᵀ).det = 0 := by
      rw [← hmul, Matrix.det_mul, hdet, zero_mul]
    exact hpd.det_pos.ne' hdet0
  exact ⟨hunit, hmul⟩

lemma dataNormFactor_of_posDef {n T : ℕ} {X : Matrix (Fin n) (Fin T) ℝ}
    (hpd : (X * Xᵀ).PosDef) :
    ∃ S, dataNormFactor X = some S ∧ IsUnit S ∧ S * Sᵀ = X * Xᵀ := by
  have heq : dataNormFactor X =
      some hpd.posSemidef.exists_isLowerTriangular_mul_transpose_self.choose := by
    rw [dataNormFactor_def]
    dsimp only
    simp only [hpd, ↓reduceDIte]
  exact ⟨_, heq, dataNormFactor_spec heq⟩

/-- Data-only normalized exact-state certificate procedure: uses only `(x, U, δ_w)`
to normalize `X = prevBlock x` by `S * Sᵀ = X * Xᵀ`, check `‖S⁻¹‖ δ_w < r_rec(S⁻¹ X, S⁻¹ Y)`,
and pull back the resulting certificate `(K_c, P_c)`. -/
def dataNormalizedExactCert {n m T : ℕ} (x : Matrix (Fin n) (Fin (T + 1)) ℝ)
    (U : Matrix (Fin m) (Fin T) ℝ) (δw : ℝ) :
    Option (Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) :=
  let X := prevBlock x
  let Y := nextBlock x
  match dataNormFactor X with
  | none => none
  | some S =>
    let Xc := S⁻¹ * X
    let Yc := S⁻¹ * Y
    let δwc := ‖S⁻¹‖ * δw
    if 0 ≤ δw ∧ δwc < recordMargin Xc Yc then
      let kp := exactRecordCertificate Xc Yc U δwc
      some (kp.1 * S⁻¹, (S⁻¹)ᵀ * kp.2 * S⁻¹)
    else
      none

lemma dataNormalizedExactCert_def {n m T : ℕ} (x : Matrix (Fin n) (Fin (T + 1)) ℝ)
    (U : Matrix (Fin m) (Fin T) ℝ) (δw : ℝ) :
    dataNormalizedExactCert x U δw =
      let X := prevBlock x
      let Y := nextBlock x
      match dataNormFactor X with
      | none => none
      | some S =>
        let Xc := S⁻¹ * X
        let Yc := S⁻¹ * Y
        let δwc := ‖S⁻¹‖ * δw
        if 0 ≤ δw ∧ δwc < recordMargin Xc Yc then
          let kp := exactRecordCertificate Xc Yc U δwc
          some (kp.1 * S⁻¹, (S⁻¹)ᵀ * kp.2 * S⁻¹)
        else
          none := by rfl

/-- Data-only normalized measured-state certificate procedure: uses only `(x̃, U, δ_w, δ_v)`
to normalize `X̃ = prevBlock x̃` by `S * Sᵀ = X̃ X̃ᵀ`, test the normalized measured-state enclosure
margin, and pull back the certificate `(K_c, P_c)`. -/
def dataNormalizedMeasuredCert {n m T : ℕ} (xTilde : Matrix (Fin n) (Fin (T + 1)) ℝ)
    (U : Matrix (Fin m) (Fin T) ℝ) (δw δv : ℝ) :
    Option (Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) :=
  let Xtilde := prevBlock xTilde
  let Ytilde := nextBlock xTilde
  match dataNormFactor Xtilde with
  | none => none
  | some S =>
    let Xc := S⁻¹ * Xtilde
    let Yc := S⁻¹ * Ytilde
    let δwc := ‖S⁻¹‖ * δw
    let δvc := ‖S⁻¹‖ * δv
    let Yhatc := lsFitY Xc Yc U
    let ηc := enclosureRadius δwc δvc Xc Yc U
    if 0 ≤ δw ∧ 0 ≤ δv ∧ δvc < sigmaPerp Xc U ∧ ηc < recordMargin Xc Yhatc then
      let kp := exactRecordCertificate Xc Yhatc U ηc
      some (kp.1 * S⁻¹, (S⁻¹)ᵀ * kp.2 * S⁻¹)
    else
      none

lemma dataNormalizedMeasuredCert_def {n m T : ℕ} (xTilde : Matrix (Fin n) (Fin (T + 1)) ℝ)
    (U : Matrix (Fin m) (Fin T) ℝ) (δw δv : ℝ) :
    dataNormalizedMeasuredCert xTilde U δw δv =
      let Xtilde := prevBlock xTilde
      let Ytilde := nextBlock xTilde
      match dataNormFactor Xtilde with
      | none => none
      | some S =>
        let Xc := S⁻¹ * Xtilde
        let Yc := S⁻¹ * Ytilde
        let δwc := ‖S⁻¹‖ * δw
        let δvc := ‖S⁻¹‖ * δv
        let Yhatc := lsFitY Xc Yc U
        let ηc := enclosureRadius δwc δvc Xc Yc U
        if 0 ≤ δw ∧ 0 ≤ δv ∧ δvc < sigmaPerp Xc U ∧ ηc < recordMargin Xc Yhatc then
          let kp := exactRecordCertificate Xc Yhatc U ηc
          some (kp.1 * S⁻¹, (S⁻¹)ᵀ * kp.2 * S⁻¹)
        else
          none := by rfl

private lemma compatibilitySet_zero_subset_algCompatibilitySet {n m T : ℕ} (δw : ℝ)
    (x : Matrix (Fin n) (Fin (T + 1)) ℝ) (U : Matrix (Fin m) (Fin T) ℝ) :
    compatibilitySet δw 0 x U ⊆ algCompatibilitySet δw (prevBlock x) (nextBlock x) U := by
  rintro ⟨A', B'⟩ hmem
  obtain ⟨x', W', V', _, hdyn, hmeas, hW, hV⟩ := mem_compatibilitySet_iff.mp hmem
  have hV0 : V' = 0 := norm_le_zero_iff.mp hV
  rw [hV0, add_zero] at hmeas
  rw [mem_algCompatibilitySet_iff, show nextBlock x - A' * prevBlock x - B' * U = W' by
    rw [hmeas, hdyn]; abel]
  exact hW

private lemma exists_orthogonal_factor_relation {n : ℕ}
    {S₀ S : Matrix (Fin n) (Fin n) ℝ} (hS₀ : IsUnit S₀) (hS : IsUnit S)
    (hgram : S₀ * S₀ᵀ = S * Sᵀ) :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ, Q * Qᵀ = 1 ∧ S₀⁻¹ = Qᵀ * S⁻¹ := by
  let Q := S⁻¹ * S₀
  have hS_det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  have hS₀_det := (Matrix.isUnit_iff_isUnit_det S₀).mp hS₀
  have hSinv_mul : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS_det
  have hmul_S₀inv : S₀ * S₀⁻¹ = 1 := Matrix.mul_nonsing_inv S₀ hS₀_det
  have hQ : Q * Qᵀ = 1 := by
    calc (S⁻¹ * S₀) * (S⁻¹ * S₀)ᵀ
        = S⁻¹ * (S₀ * S₀ᵀ) * (S⁻¹)ᵀ := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = S⁻¹ * (S * Sᵀ) * (S⁻¹)ᵀ := by rw [hgram]
      _ = (S⁻¹ * S) * (S⁻¹ * S)ᵀ := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hSinv_mul, transpose_one, Matrix.mul_one]
  have hQTQ : Qᵀ * Q = 1 := orthogonal_transpose_mul hQ
  refine ⟨Q, hQ, ?_⟩
  calc S₀⁻¹ = 1 * S₀⁻¹ := (Matrix.one_mul _).symm
    _ = (Qᵀ * Q) * S₀⁻¹ := by rw [hQTQ]
    _ = Qᵀ * (S⁻¹ * (S₀ * S₀⁻¹)) := by dsimp [Q]; simp only [Matrix.mul_assoc]
    _ = Qᵀ * S⁻¹ := by rw [hmul_S₀inv, Matrix.mul_one]

private lemma posDef_of_eq_mul_transpose_of_isUnit {n T : ℕ}
    {X : Matrix (Fin n) (Fin T) ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsUnit S) (hgram : S * Sᵀ = X * Xᵀ) : (X * Xᵀ).PosDef := by
  have hST : IsUnit Sᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det S).mp hS
  have heq : X * Xᵀ = (Sᵀ)ᵀ * (1 : Matrix (Fin n) (Fin n) ℝ) * Sᵀ := by
    rw [transpose_transpose, Matrix.mul_one, hgram]
  exact heq ▸ posDef_cong_of_isUnit Matrix.PosDef.one hST

/-- Soundness of `dataNormalizedExactCert`: whenever it returns `some (K, P)`, `(K, P)` certifies
both `algCompatibilitySet δ_w (prevBlock x) (nextBlock x) U` and `compatibilitySet δ_w 0 x U`. -/
theorem dataNormalizedExactCert_isCertificate {n m T : ℕ} [NeZero n]
    {x : Matrix (Fin n) (Fin (T + 1)) ℝ} {U : Matrix (Fin m) (Fin T) ℝ} {δw : ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hcert : dataNormalizedExactCert x U δw = some (K, P)) :
    IsCertificate (algCompatibilitySet δw (prevBlock x) (nextBlock x) U) K P ∧
    IsCertificate (compatibilitySet δw 0 x U) K P := by
  rw [dataNormalizedExactCert_def] at hcert
  dsimp only at hcert
  cases hfac : dataNormFactor (prevBlock x) with
  | none => rw [hfac] at hcert; cases hcert
  | some S =>
    rw [hfac] at hcert
    dsimp only at hcert
    split_ifs at hcert with hcond
    cases hcert
    obtain ⟨hS_unit, _⟩ := dataNormFactor_spec hfac
    have hnorm_cert := exactRecordCertificate_isCertificate
      (S⁻¹ * prevBlock x) (S⁻¹ * nextBlock x) U
      (mul_nonneg (norm_nonneg _) hcond.1) hcond.2
    have halg := isCertificate_alg_pullback hS_unit hnorm_cert
    exact ⟨halg, halg.mono_subset (compatibilitySet_zero_subset_algCompatibilitySet δw x U)⟩

/-- Completeness of `dataNormalizedExactCert` relative to any invertible data factor `S` with
`S * Sᵀ = prevBlock x * (prevBlock x)ᵀ`: whenever the normalized exact-state test passes, the
data-only procedure succeeds and returns a valid certificate. -/
theorem dataNormalizedExactCert_of_test {n m T : ℕ} [NeZero n]
    {x : Matrix (Fin n) (Fin (T + 1)) ℝ} {U : Matrix (Fin m) (Fin T) ℝ} {δw : ℝ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hδw : 0 ≤ δw) (hS : IsUnit S)
    (hgram : S * Sᵀ = prevBlock x * (prevBlock x)ᵀ)
    (htest : ‖S⁻¹‖ * δw < recordMargin (S⁻¹ * prevBlock x) (S⁻¹ * nextBlock x)) :
    ∃ K P, dataNormalizedExactCert x U δw = some (K, P) ∧
      IsCertificate (algCompatibilitySet δw (prevBlock x) (nextBlock x) U) K P ∧
      IsCertificate (compatibilitySet δw 0 x U) K P := by
  obtain ⟨S₀, hfac, hS₀_unit, hS₀_gram⟩ :=
    dataNormFactor_of_posDef (posDef_of_eq_mul_transpose_of_isUnit hS hgram)
  obtain ⟨Q, hQ, hS₀inv⟩ :=
    exists_orthogonal_factor_relation hS₀_unit hS (hS₀_gram.trans hgram.symm)
  have hnorm_eq : ‖S₀⁻¹‖ = ‖S⁻¹‖ := by
    rw [hS₀inv, l2OpNorm_orthogonal_mul_left hQ]
  have hmargin_eq :
      recordMargin (S₀⁻¹ * prevBlock x) (S₀⁻¹ * nextBlock x) =
        recordMargin (S⁻¹ * prevBlock x) (S⁻¹ * nextBlock x) := by
    rw [hS₀inv, Matrix.mul_assoc, Matrix.mul_assoc]
    exact recordMargin_orthogonal_left hQ _ _
  have hcond : 0 ≤ δw ∧ ‖S₀⁻¹‖ * δw < recordMargin (S₀⁻¹ * prevBlock x) (S₀⁻¹ * nextBlock x) :=
    ⟨hδw, by rw [hnorm_eq, hmargin_eq]; exact htest⟩
  let kp := exactRecordCertificate (S₀⁻¹ * prevBlock x) (S₀⁻¹ * nextBlock x) U (‖S₀⁻¹‖ * δw)
  have hsome : dataNormalizedExactCert x U δw = some (kp.1 * S₀⁻¹, (S₀⁻¹)ᵀ * kp.2 * S₀⁻¹) := by
    rw [dataNormalizedExactCert_def]
    dsimp only
    rw [hfac]
    dsimp only
    exact ite_eq_left_iff.mpr fun h ↦ absurd hcond h
  exact ⟨kp.1 * S₀⁻¹, (S₀⁻¹)ᵀ * kp.2 * S₀⁻¹, hsome,
    dataNormalizedExactCert_isCertificate hsome⟩

/-- Soundness of `dataNormalizedMeasuredCert`: whenever it returns `some (K, P)`, `(K, P)`
certifies `compatibilitySet δ_w δ_v x̃ U`. -/
theorem dataNormalizedMeasuredCert_isCertificate {n m T : ℕ} [NeZero n]
    {xTilde : Matrix (Fin n) (Fin (T + 1)) ℝ} {U : Matrix (Fin m) (Fin T) ℝ} {δw δv : ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hcert : dataNormalizedMeasuredCert xTilde U δw δv = some (K, P)) :
    IsCertificate (compatibilitySet δw δv xTilde U) K P := by
  rw [dataNormalizedMeasuredCert_def] at hcert
  dsimp only at hcert
  cases hfac : dataNormFactor (prevBlock xTilde) with
  | none => rw [hfac] at hcert; cases hcert
  | some S =>
    rw [hfac] at hcert
    dsimp only at hcert
    split_ifs at hcert with hcond
    cases hcert
    obtain ⟨hS_unit, _⟩ := dataNormFactor_spec hfac
    obtain ⟨hδw, hδv, hσ_lt, hη_lt⟩ := hcond
    have hnorm_cert := measured_certificate_of_enclosure_lt_recordMargin
      (xTilde := S⁻¹ * xTilde) (U := U)
      (mul_nonneg (norm_nonneg _) hδw) (mul_nonneg (norm_nonneg _) hδv)
      (by rwa [prevBlock_mul_left])
      (by rwa [prevBlock_mul_left, nextBlock_mul_left])
    exact isCertificate_pullback hS_unit (by
      simpa only [prevBlock_mul_left, nextBlock_mul_left] using hnorm_cert)

/-- Completeness of `dataNormalizedMeasuredCert` relative to any invertible data factor `S` with
`S * Sᵀ = prevBlock x̃ * (prevBlock x̃)ᵀ`: whenever the normalized measured-state test passes, the
data-only procedure succeeds and returns a valid certificate. -/
theorem dataNormalizedMeasuredCert_of_test {n m T : ℕ} [NeZero n]
    {xTilde : Matrix (Fin n) (Fin (T + 1)) ℝ} {U : Matrix (Fin m) (Fin T) ℝ} {δw δv : ℝ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hδw : 0 ≤ δw) (hδv : 0 ≤ δv) (hS : IsUnit S)
    (hgram : S * Sᵀ = prevBlock xTilde * (prevBlock xTilde)ᵀ)
    (hσ_lt : ‖S⁻¹‖ * δv < sigmaPerp (S⁻¹ * prevBlock xTilde) U)
    (hη_lt :
      enclosureRadius (‖S⁻¹‖ * δw) (‖S⁻¹‖ * δv)
          (S⁻¹ * prevBlock xTilde) (S⁻¹ * nextBlock xTilde) U <
        recordMargin (S⁻¹ * prevBlock xTilde)
          (lsFitY (S⁻¹ * prevBlock xTilde) (S⁻¹ * nextBlock xTilde) U)) :
    ∃ K P, dataNormalizedMeasuredCert xTilde U δw δv = some (K, P) ∧
      IsCertificate (compatibilitySet δw δv xTilde U) K P := by
  obtain ⟨S₀, hfac, hS₀_unit, hS₀_gram⟩ :=
    dataNormFactor_of_posDef (posDef_of_eq_mul_transpose_of_isUnit hS hgram)
  obtain ⟨Q, hQ, hS₀inv⟩ :=
    exists_orthogonal_factor_relation hS₀_unit hS (hS₀_gram.trans hgram.symm)
  have hnorm_eq : ‖S₀⁻¹‖ = ‖S⁻¹‖ := by
    rw [hS₀inv, l2OpNorm_orthogonal_mul_left hQ]
  obtain ⟨hA_eq, hY_eq, hσ_eq⟩ :=
    lsFit_orthogonal_left hQ (S⁻¹ * prevBlock xTilde) (S⁻¹ * nextBlock xTilde) U
  have hXc : S₀⁻¹ * prevBlock xTilde = Qᵀ * (S⁻¹ * prevBlock xTilde) := by
    rw [hS₀inv, Matrix.mul_assoc]
  have hYc : S₀⁻¹ * nextBlock xTilde = Qᵀ * (S⁻¹ * nextBlock xTilde) := by
    rw [hS₀inv, Matrix.mul_assoc]
  have hη_eq :
      enclosureRadius (‖S₀⁻¹‖ * δw) (‖S₀⁻¹‖ * δv)
          (S₀⁻¹ * prevBlock xTilde) (S₀⁻¹ * nextBlock xTilde) U =
        enclosureRadius (‖S⁻¹‖ * δw) (‖S⁻¹‖ * δv)
          (S⁻¹ * prevBlock xTilde) (S⁻¹ * nextBlock xTilde) U := by
    rw [enclosureRadius_def, enclosureRadius_def, hnorm_eq, hXc, hYc, hA_eq, hσ_eq]
  have hmargin_eq :
      recordMargin (S₀⁻¹ * prevBlock xTilde)
          (lsFitY (S₀⁻¹ * prevBlock xTilde) (S₀⁻¹ * nextBlock xTilde) U) =
        recordMargin (S⁻¹ * prevBlock xTilde)
          (lsFitY (S⁻¹ * prevBlock xTilde) (S⁻¹ * nextBlock xTilde) U) := by
    rw [hXc, hYc, hY_eq]
    exact recordMargin_orthogonal_left hQ _ _
  have hcond :
      0 ≤ δw ∧ 0 ≤ δv ∧
        ‖S₀⁻¹‖ * δv < sigmaPerp (S₀⁻¹ * prevBlock xTilde) U ∧
        enclosureRadius (‖S₀⁻¹‖ * δw) (‖S₀⁻¹‖ * δv)
          (S₀⁻¹ * prevBlock xTilde) (S₀⁻¹ * nextBlock xTilde) U <
          recordMargin (S₀⁻¹ * prevBlock xTilde)
            (lsFitY (S₀⁻¹ * prevBlock xTilde) (S₀⁻¹ * nextBlock xTilde) U) :=
    ⟨hδw, hδv, by rw [hnorm_eq, hXc, hσ_eq]; exact hσ_lt, by rw [hη_eq, hmargin_eq]; exact hη_lt⟩
  let kp := exactRecordCertificate (S₀⁻¹ * prevBlock xTilde)
    (lsFitY (S₀⁻¹ * prevBlock xTilde) (S₀⁻¹ * nextBlock xTilde) U) U
    (enclosureRadius (‖S₀⁻¹‖ * δw) (‖S₀⁻¹‖ * δv)
      (S₀⁻¹ * prevBlock xTilde) (S₀⁻¹ * nextBlock xTilde) U)
  have hsome : dataNormalizedMeasuredCert xTilde U δw δv =
      some (kp.1 * S₀⁻¹, (S₀⁻¹)ᵀ * kp.2 * S₀⁻¹) := by
    rw [dataNormalizedMeasuredCert_def]
    dsimp only
    rw [hfac]
    dsimp only
    exact ite_eq_left_iff.mpr fun h ↦ absurd hcond h
  exact ⟨kp.1 * S₀⁻¹, (S₀⁻¹)ᵀ * kp.2 * S₀⁻¹, hsome,
    dataNormalizedMeasuredCert_isCertificate hsome⟩

end DataNormalization

end Papers.arxiv_2610_02187
